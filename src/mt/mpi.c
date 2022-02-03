/* Copyright (C) 2013  The PARI group.

This file is part of the PARI/GP package.

PARI/GP is free software; you can redistribute it and/or modify it under the
terms of the GNU General Public License as published by the Free Software
Foundation; either version 2 of the License, or (at your option) any later
version. It is distributed in the hope that it will be useful, but WITHOUT
ANY WARRANTY WHATSOEVER.

Check the License for details. You should have received a copy of it, along
with the package; see the file 'COPYING'. If not, write to the Free Software
Foundation, Inc., 51 Franklin Street, Fifth Floor, Boston, MA 02110-1301 USA. */
#include <mpi.h>
#include "pari.h"
#include "paripriv.h"
#include "../src/language/anal.h"
#include "mt.h"

#define DEBUGLEVEL DEBUGLEVEL_mt

enum PARI_COMM { PARI_COMM_WORLD, PARI_COMM_PARTIAL };

static THREAD MPI_Comm pari_MPI_comm = MPI_COMM_WORLD;
static THREAD int pari_MPI_comm_state= PARI_COMM_WORLD;
static THREAD int pari_MPI_size, pari_MPI_rank;
static THREAD long nbreq = 0;

enum PMPI_cmd { PMPI_close, PMPI_worker, PMPI_worker_off, 
		PMPI_work, PMPI_bundle, PMPI_parisizemax,
                PMPI_parisize, PMPI_precreal, PMPI_primetab,
                PMPI_varpriority, PMPI_eval,
                PMPI_exportadd, PMPI_exportdel};

enum BUNDLE_index {BUNDLE_maxrank=0, BUNDLE_parisizemax=1, BUNDLE_parisize=2, 
		   BUNDLE_precreal=3, BUNDLE_varpriority=4};

#define BUNDLE_SIZE (BUNDLE_varpriority+MAXVARN+2) /* size = max/last BUNDLE_index + ... */

int ldb= 0; // lolo debug to remove 

struct mt_mstate
{
  long n;
  int source;
  long nbint;
  long *workid;
};

static struct mt_mstate pari_mt_data;
static struct mt_mstate *pari_mt;

static void
send_long(long a, long dest)
{
  BLOCK_SIGINT_START
  MPI_Send(&a, 1, MPI_LONG, dest, 0 /* tag */, MPI_COMM_WORLD);
  BLOCK_SIGINT_END
}

static void
send_bcast_long(long a, MPI_Comm comm)
{
  BLOCK_SIGINT_START
  MPI_Bcast(&a, 1, MPI_LONG, 0, comm);
  BLOCK_SIGINT_END
}

static void
send_bcast_long_long(long a, long b, MPI_Comm comm)
{
  long ab[2]= {a, b};
  BLOCK_SIGINT_START
  MPI_Bcast(ab, 2, MPI_LONG, 0, comm);
  BLOCK_SIGINT_END
}
 
static long
recv_bcast_long(MPI_Comm comm)
{
  long a;
  BLOCK_SIGINT_START
  MPI_Bcast(&a, 1, MPI_LONG, 0, comm);
  BLOCK_SIGINT_END
  return a;
}

static long
recv_bcast_long_long(MPI_Comm comm, long *arg)
{
  long ab[2];
  BLOCK_SIGINT_START
  MPI_Bcast(ab, 2, MPI_LONG, 0, comm);
  BLOCK_SIGINT_END
  *arg=ab[1];
  return ab[0];
}
 
static void
send_bcast_vlong(long *a, long n, MPI_Comm comm)
{
  BLOCK_SIGINT_START
  MPI_Bcast(a, n, MPI_LONG, 0, comm);
  BLOCK_SIGINT_END
}

static void
send_vlong(long *a, long n, long dest)
{
  BLOCK_SIGINT_START
  MPI_Send(a, n, MPI_LONG, dest, 0 /* tag */, MPI_COMM_WORLD);
  BLOCK_SIGINT_END
}

static void
send_request(enum PMPI_cmd ecmd, long dest)
{
  send_long((long)ecmd, dest);
}

static void
send_bcast_request(enum PMPI_cmd ecmd, long arg, MPI_Comm comm)
{
  send_bcast_long_long((long)ecmd, arg, comm);
}

static long
recv_bcast_request(MPI_Comm comm, long *arg)
{
  return recv_bcast_long_long(comm, arg);
}

static void
send_GEN(GEN elt, int dest)
{
  pari_sp av = avma;
  int size;
  GEN reloc = copybin_unlink(elt);
  GENbin *buf = copy_bin_canon(mkvec2(elt,reloc));
  size = sizeof(GENbin) + buf->len*sizeof(ulong);
  {
    BLOCK_SIGINT_START
    MPI_Send(buf, size, MPI_CHAR, dest, 0 /* tag */, MPI_COMM_WORLD);
    BLOCK_SIGINT_END
  }
  pari_free(buf); set_avma(av);
}

static void
send_cGEN(GEN elt, int dest, enum PMPI_cmd ecmd)
{
  if (elt)
    {
      pari_sp av = avma;
      int size;
      GEN reloc = copybin_unlink(elt);
      GENbin *buf = copy_bin_canon(mkvec2(elt,reloc));
      size = sizeof(GENbin) + buf->len*sizeof(ulong);
      {
	BLOCK_SIGINT_START
        MPI_Send(buf, size, MPI_CHAR, dest, ecmd /* tag */, MPI_COMM_WORLD);
	BLOCK_SIGINT_END
      }
      pari_free(buf); set_avma(av);
    }
  else
    MPI_Send(NULL, 0, MPI_CHAR, dest, ecmd /* tag */, MPI_COMM_WORLD);
}

static void
send_bcast_GEN(GEN elt, MPI_Comm comm)
{
  pari_sp av = avma;
  int size;
  GEN reloc = copybin_unlink(elt);
  GENbin *buf = copy_bin_canon(mkvec2(elt,reloc));
  size = sizeof(GENbin) + buf->len*sizeof(ulong);
  {
    send_bcast_long(size, comm);
    BLOCK_SIGINT_START
    MPI_Bcast(buf, size, MPI_CHAR, 0, comm);
    BLOCK_SIGINT_END
  }
  pari_free(buf); set_avma(av);
}

MPI_Datatype work_gen;
int lengths[3] = { 1, 1, 10 };

static void
send_request_GEN(enum PMPI_cmd ecmd, GEN elt, int dest)
{
  //send_request(ecmd, dest);
  send_cGEN(elt, dest, ecmd);
}

static void
send_bcast_request_GEN(enum PMPI_cmd ecmd, long arg, GEN elt, MPI_Comm comm)
{
  send_bcast_request(ecmd, arg, comm);
  send_bcast_GEN(elt, comm);
}
 
static void
send_bcast_request_long(enum PMPI_cmd ecmd, long elt, MPI_Comm comm)
{
  send_bcast_request(ecmd, elt, comm);
}

static void
send_bcast_request_vlong(enum PMPI_cmd ecmd, long arg, long *a, long n, MPI_Comm comm)
{
  send_bcast_request(ecmd, arg, MPI_COMM_WORLD); 
  send_bcast_vlong(a, n, comm);
}

static void
recv_bcast_vlong(long *a, long n, MPI_Comm comm)
{
  BLOCK_SIGINT_START
  MPI_Bcast(a, n, MPI_LONG, 0, comm);
  BLOCK_SIGINT_END
}

static long
recvfrom_long(int src)
{
  long a;
  BLOCK_SIGINT_START
  MPI_Recv(&a, 1, MPI_LONG, src, 0, MPI_COMM_WORLD, MPI_STATUS_IGNORE);
  BLOCK_SIGINT_END
  return a;
}

static enum PMPI_cmd
recvfrom_request(int src)
{
  return (enum PMPI_cmd) recvfrom_long(src);
}

static GENbin *
recvstatus_cbuf(int source, MPI_Status *status, enum PMPI_cmd *ecmd)
{
  int size;
  GENbin *buf=NULL;
  MPI_Status mpi_status;
  BLOCK_SIGINT_START
  MPI_Get_count(status, MPI_CHAR, &size);
  if (size) buf = (GENbin *)pari_malloc(size);
  MPI_Recv(buf, size, MPI_CHAR, source, MPI_ANY_TAG,
          MPI_COMM_WORLD, &mpi_status);
  BLOCK_SIGINT_END
  *ecmd=mpi_status.MPI_TAG;
  return buf;
}

static GENbin *
recvstatus_buf(int source, MPI_Status *status)
{
  int size;
  GENbin *buf;
  BLOCK_SIGINT_START

  MPI_Get_count(status, MPI_CHAR, &size);
  buf = (GENbin *)pari_malloc(size);
  MPI_Recv(buf, size, MPI_CHAR, source, 0,
          MPI_COMM_WORLD, MPI_STATUS_IGNORE);
  BLOCK_SIGINT_END
  return buf;
}

static GEN
recvstatus_GEN(int source, MPI_Status *status)
{
  GEN res;
  GENbin *buf = recvstatus_buf(source, status);
  buf->rebase = &shiftaddress_canon;
  res = bin_copy(buf);
  bincopy_relink(gel(res,1),gel(res,2));
  return gel(res,1);
}

static GEN
recvstatus_cGEN(int source, MPI_Status *status, enum PMPI_cmd *ecmd)
{
  GEN res;
  GENbin *buf = recvstatus_cbuf(source, status, ecmd);
  if (buf)
    {
      buf->rebase = &shiftaddress_canon;
      res = bin_copy(buf);
      bincopy_relink(gel(res,1),gel(res,2));
      return gel(res,1);
    }
  return NULL;
}

static void
recvstatus_void(int source, MPI_Status *status)
{
  GENbin *buf = recvstatus_buf(source, status);
  free(buf);
}

static GEN
recvfrom_GEN(int src)
{
  MPI_Status status;
  BLOCK_SIGINT_START
  MPI_Probe(src, 0, MPI_COMM_WORLD, &status);
  BLOCK_SIGINT_END
  return recvstatus_GEN(src, &status);
}

static GEN
recvfrom_cGEN(int src, enum PMPI_cmd *ecmd)
{
  MPI_Status status;
  BLOCK_SIGINT_START
  MPI_Probe(src, MPI_ANY_TAG, MPI_COMM_WORLD, &status);
  BLOCK_SIGINT_END
  *ecmd=status.MPI_TAG;
  return recvstatus_cGEN(src, &status, ecmd);
}

static GEN
recv_bcast_GEN(MPI_Comm comm)
{
  GEN res;
  GENbin *buf;
  long size;
  
  size=recv_bcast_long(comm);
  buf = (GENbin *)pari_malloc(size);
  
  BLOCK_SIGINT_START
  MPI_Bcast(buf, size, MPI_CHAR, 0, comm);
  BLOCK_SIGINT_END
    
  buf->rebase = &shiftaddress_canon;
  res = bin_copy(buf);
  bincopy_relink(gel(res,1),gel(res,2));
  return gel(res,1);
}

static GEN
recvany_GEN(int *source)
{
  MPI_Status status;
  BLOCK_SIGINT_START
  MPI_Probe(MPI_ANY_SOURCE, 0, MPI_COMM_WORLD, &status);
  *source = status.MPI_SOURCE;
  BLOCK_SIGINT_END
  return recvstatus_GEN(*source, &status);
}

static void
recvany_void(int *source)
{
  MPI_Status status;
  BLOCK_SIGINT_START
  MPI_Probe(MPI_ANY_SOURCE, 0, MPI_COMM_WORLD, &status);
  *source = status.MPI_SOURCE;
  BLOCK_SIGINT_END
  recvstatus_void(*source, &status);
}

static jmp_buf child_env;

static void
pari_MPI_child(void)
{
  pari_sp av = avma;
  ulong rsize = 0, vsize = 0;
  GEN worker = NULL, work, done;
  int worker_mode=0;
  long bundle[BUNDLE_SIZE];
  long arg;
  struct gp_context rec;
  pari_mt_nbthreads = 1;
  gp_context_save(&rec);
  if (setjmp(child_env))
  {
    worker_mode=1;
    send_GEN(pari_err_last(), 0);
    gp_context_restore(&rec);
  }
  while (1)
    if (worker_mode) {
      enum PMPI_cmd ecmd;
      if (ldb) pari_warn(warner,"%d rank - waiting for my work \n", pari_MPI_rank);
      work= recvfrom_cGEN(0, &ecmd);
      switch ((char)ecmd)
      {	  
      case PMPI_work:
	if (ldb) pari_warn(warner,"%d rank - got my work\n", pari_MPI_rank);
	done = closure_callgenvec(worker, work);
	send_GEN(done, 0);
	set_avma(av);
	break;
      case PMPI_worker_off:
	if (ldb) pari_warn(warner,"%d rank - work finished\n", pari_MPI_rank);
	worker_mode=0;
	//int compare;
	// TODO
	//MPI_Comm_compare(pari_MPI_comm, MPI_COMM_WORLD, &compare);
	//if (compare==MPI_UNEQUAL) { MPI_Comm_free(&pari_MPI_comm); pari_MPI_comm= MPI_COMM_WORLD; }
	if (pari_MPI_comm_state==PARI_COMM_PARTIAL)
	  {
	    MPI_Comm_free(&pari_MPI_comm);
	    pari_MPI_comm= MPI_COMM_WORLD;
	    pari_MPI_comm_state= PARI_COMM_WORLD;
	  }
	break;
      default:
	pari_warn(warner,"Error: unknown packet received in worker mode (rank %d) %d\n", pari_MPI_rank, ecmd);
	break;
      }
    } else {
      //pari_warn(warner,"%d rank - first ?? wait \n", pari_MPI_rank);
      if (ldb) pari_warn(warner,"%d rank - wait for request bcast on %x (%d)\n", pari_MPI_rank, pari_MPI_comm, pari_MPI_comm_state);
      //pari_warn(warner,"%d rank - yogolo wait \n", pari_MPI_rank);
      enum PMPI_cmd r= recv_bcast_request(pari_MPI_comm, &arg);
      if (ldb) pari_warn(warner,"%d rank - got cmd %d and arg %d \n", pari_MPI_rank, r, arg);

      switch (r)
	{
	case PMPI_worker:
	  worker_mode=1;
	  paristack_setsize(rsize, vsize);
	  gp_context_save(&rec);
	  if (ldb) pari_warn(warner,"%d rank - waiting for worker pack \n", pari_MPI_rank);
	  worker = recv_bcast_GEN(pari_MPI_comm);
	  if (ldb) pari_warn(warner,"%d rank - got worker pack \n", pari_MPI_rank);
	  av = avma;	  
	  if (pari_MPI_comm_state==PARI_COMM_PARTIAL)
	    {
	      MPI_Comm_free(&pari_MPI_comm);
	      pari_MPI_comm= MPI_COMM_WORLD; 
	      pari_MPI_comm_state= PARI_COMM_WORLD;
	    }	 
	  break;
	case PMPI_bundle:
	  {
	    long maxrank= arg;
	    if (maxrank) 
	      { /* a smaller communicator is needed for following bcasts */
		if (ldb) pari_warn(warner,"%d rank - split to %d. maxrank:%d\n", pari_MPI_rank, (pari_MPI_rank<=maxrank)?0:1, maxrank);
		MPI_Comm_split(MPI_COMM_WORLD, (pari_MPI_rank<=maxrank)?0:1, pari_MPI_rank, &pari_MPI_comm);
		pari_MPI_comm_state= PARI_COMM_PARTIAL;	       
	      }

	    if (!maxrank || (pari_MPI_rank<=maxrank))
	      { /* we are selected to work */
		if (ldb) pari_warn(warner,"%d rank - wait for bcast bundle on comm %x\n", pari_MPI_rank, pari_MPI_comm);
		recv_bcast_vlong(bundle, BUNDLE_SIZE, pari_MPI_comm);
		if (ldb) pari_warn(warner,"%d rank - got bundle\n", pari_MPI_rank);
		if (ldb) pari_warn(warner,"rank %d: maxrank:%d\n", pari_MPI_rank, maxrank);
		vsize = bundle[BUNDLE_parisizemax];
		rsize = bundle[BUNDLE_parisize];
		precreal = bundle[BUNDLE_precreal];
		memcpy(varpriority-1,&bundle[BUNDLE_varpriority],MAXVARN+2);	     
	      }
	    else if (maxrank) 
	      { /* we are not selected to work */
		if (ldb) pari_warn(warner,"%d rank - not selected...\n", pari_MPI_rank);
		MPI_Comm_free(&pari_MPI_comm); 
		pari_MPI_comm= MPI_COMM_WORLD;
		pari_MPI_comm_state= PARI_COMM_WORLD;
	      }
	  }
	  break;
	case PMPI_parisizemax:
	  vsize = recv_bcast_long(MPI_COMM_WORLD);
	  break;
	case PMPI_parisize:
	  rsize = recv_bcast_long(MPI_COMM_WORLD);
	  break;
	case PMPI_precreal:
	  precreal = recv_bcast_long(MPI_COMM_WORLD);
	  break;
	case PMPI_varpriority:
	  recv_bcast_vlong(varpriority-1,MAXVARN+2, MPI_COMM_WORLD);
	  break;
	case PMPI_primetab:
	  {
	    if (ldb) pari_warn(warner,"%d rank - got primetab\n", pari_MPI_rank);
	    pari_sp ltop = avma;
	    GEN tab = recv_bcast_GEN(pari_MPI_comm);
	    if (!gequal(tab, primetab))
	      {
		long i, l = lg(tab);
		GEN old = primetab, t = cgetg_block(l, t_VEC);
		for (i = 1; i < l; i++) gel(t,i) = gclone(gel(tab,i));
		primetab = t;
		gunclone_deep(old);
	      }
	    set_avma(ltop);
	  }
	  break;
	case PMPI_eval:
	  (void) closure_evalgen(recv_bcast_GEN(pari_MPI_comm));
	  set_avma(av);
	  break;
	case PMPI_exportadd:
        {
	  if (ldb) pari_warn(warner,"%d rank - export add\n", pari_MPI_rank);
	  GEN str = recv_bcast_GEN(pari_MPI_comm);
	  GEN val = recv_bcast_GEN(pari_MPI_comm);
	  entree *ep = fetch_entry(GSTR(str));
	  export_add(ep->name, val);
	  set_avma(av);
	  break;
	}
	case PMPI_exportdel:
	{
	  GEN str = recv_bcast_GEN(MPI_COMM_WORLD);
	  entree *ep = fetch_entry(GSTR(str));
	  export_del(ep->name);
	  set_avma(av);
	  break;
	}
	case PMPI_close:
	  MPI_Barrier(MPI_COMM_WORLD);
	  MPI_Finalize();
	  exit(0);
	  break;
	}
    }
}

void
mt_err_recover(long er)
{
  if (pari_MPI_rank) longjmp(child_env,er);
  else mtsingle_err_recover(er);
}
void mt_sigint_block(void) { }
void mt_sigint_unblock(void) { }
void mt_sigint(void) {}

int
mt_is_parallel(void)
{
  return !!pari_mt;
}

int
mt_is_thread(void)
{
  return pari_MPI_rank ? 1 : mtsingle_is_thread();
}

long
mt_nbthreads(void)
{
  return pari_mt || pari_MPI_rank || pari_MPI_size <= 2 ? 1: pari_mt_nbthreads;
}

void
mt_export_add(const char *str, GEN val)
{
  pari_sp av = avma;
  GEN s;
  if (pari_mt || pari_MPI_rank)
    pari_err(e_MISC,"export not allowed during parallel sections");
  export_add(str, val);
  s = strtoGENstr(str);
  if (ldb) pari_warn(warner,"%d rank master - bcast export add on (%d)\n", pari_MPI_rank, pari_MPI_comm_state);
  send_bcast_request(PMPI_exportadd, 0, pari_MPI_comm);
  send_bcast_GEN(s, pari_MPI_comm);
  send_bcast_GEN(val, pari_MPI_comm);
  set_avma(av);
}

void
mt_export_del(const char *str)
{
  pari_sp av = avma;
  GEN s;
  if (pari_MPI_rank)
    pari_err(e_MISC,"unexport not allowed during parallel sections");
  export_del(str);
  s = strtoGENstr(str);
  send_bcast_request_GEN(PMPI_exportdel, 0, s, MPI_COMM_WORLD);
  set_avma(av);
}

void
mt_broadcast(GEN code)
{
  if (!pari_MPI_rank && !pari_mt)
    send_bcast_request_GEN(PMPI_eval, 0, code, MPI_COMM_WORLD);
}

void
pari_mt_init(void)
{
  int res = MPI_Init(0, NULL);
  if (res == MPI_SUCCESS)
  {
    MPI_Comm_size(MPI_COMM_WORLD, &pari_MPI_size);
    MPI_Comm_rank(MPI_COMM_WORLD, &pari_MPI_rank);
    if (pari_MPI_rank) pari_MPI_child();
#ifdef _IOFBF
  /* HACK: most MPI implementation does not handle stdin well.
  stdinsize is sufficient for the largest test file to fit */
  setvbuf(stdin,pari_malloc(128*1024),_IOFBF,128*1024);
#endif
    if (!pari_mt_nbthreads)
      pari_mt_nbthreads = maxss(1, pari_MPI_size-1);
  }
  else
  {
    pari_MPI_size = 0;
    pari_MPI_rank = 0;
    pari_mt_nbthreads = 1;
  }
  pari_mt = NULL;
}

void
pari_mt_close(void)
{
  if (!pari_MPI_rank)
    send_bcast_request(PMPI_close, 0, MPI_COMM_WORLD);
  MPI_Barrier(MPI_COMM_WORLD);
  MPI_Finalize();
}

static GEN
mtmpi_queue_get(struct mt_state *junk, long *workid, long *pending)
{
  struct mt_mstate *mt = pari_mt;
  GEN done;
  (void) junk;
  if (mt->nbint<=mt->n) { mt->source=mt->nbint; *pending = nbreq; return NULL; }
  if (ldb) pari_warn(warner,"%d rank master waiting for anwser...\n", pari_MPI_rank);
  done = recvany_GEN(&mt->source);
  if (ldb) pari_warn(warner,"%d rank master got done from %d\n", pari_MPI_rank, mt->source);
  nbreq--; *pending = nbreq;
  if (workid) *workid = mt->workid[mt->source];
  if (typ(done) == t_ERROR)
  {
    if (err_get_num(done)==e_STACK)
      pari_err(e_STACKTHREAD);
    else
      pari_err(0,done);
  }
  return done;
}

static void
mtmpi_queue_submit(struct mt_state *junk, long workid, GEN work)
{
  struct mt_mstate *mt = pari_mt;
  (void) junk;
  if (!work) { mt->nbint=mt->n+1; return; }
  if (mt->nbint<=mt->n) mt->nbint++;
  nbreq++;
  mt->workid[mt->source] = workid;
  if (ldb) pari_warn(warner,"%d rank master - send work to %d\n", pari_MPI_rank, mt->source);
  send_request_GEN(PMPI_work, work, mt->source);
}

void
mt_queue_reset(void)
{
  struct mt_mstate *mt = pari_mt;
  long i;

  if (ldb) pari_warn(warner,"%d rank master : RESET !!! \n", pari_MPI_rank);

  if (DEBUGLEVEL>0 && nbreq)
    pari_warn(warner,"%ld discarded threads (MPI)",nbreq);
  for(  ;nbreq>0;  nbreq--) recvany_void(&mt->source);

  //for (i=1; i <= pari_MPI_size-1; i++)
  for (i=1; i <= mt->n; i++)
    send_cGEN(NULL, i, PMPI_worker_off);

  //int compare;
  //MPI_Comm_compare(pari_MPI_comm, MPI_COMM_WORLD, &compare);
  //if (compare==MPI_UNEQUAL) { MPI_Comm_free(&pari_MPI_comm); pari_MPI_comm= MPI_COMM_WORLD; }
  if (pari_MPI_comm_state==PARI_COMM_PARTIAL)
    {
      MPI_Comm_free(&pari_MPI_comm);
      pari_MPI_comm= MPI_COMM_WORLD; 
      pari_MPI_comm_state= PARI_COMM_WORLD;
    }
  pari_free(mt->workid);
  pari_mt = NULL;
}

void
mt_queue_start_lim(struct pari_mt *pt, GEN worker, long lim)
{
  if (lim==0) lim = pari_mt_nbthreads;
  else        lim = minss(pari_mt_nbthreads, lim);
  if (pari_MPI_rank) /* worker */
    mtsequential_queue_start(pt, worker);
  else if (pari_mt || pari_MPI_size <= 2 || lim <= 1)
    mtsingle_queue_start(pt, worker);
  else
  { /* master */
    struct mt_mstate *mt = &pari_mt_data;
    long n = minss(lim, pari_MPI_size-1);
    long mtparisize = GP_DATA->threadsize? GP_DATA->threadsize: pari_mainstack->rsize;
    long mtparisizemax = GP_DATA->threadsizemax;
    pari_mt = mt;
    mt->workid = (long*) pari_malloc(sizeof(long)*(n+1));
    long maxrank= (n<pari_MPI_size-1)?n:0;
    long bundle[BUNDLE_SIZE];
    bundle[BUNDLE_maxrank]= maxrank;
    bundle[BUNDLE_parisize]=mtparisize; 
    bundle[BUNDLE_parisizemax]=mtparisizemax; 
    bundle[BUNDLE_precreal]=get_localbitprec();
    memcpy(bundle+BUNDLE_varpriority,varpriority-1,MAXVARN+2);

    if (ldb) pari_warn(warner,"%d master rank : send request bunlde with maxrank %d\n", pari_MPI_rank, maxrank);
    send_bcast_request(PMPI_bundle, maxrank, MPI_COMM_WORLD);

    /* create communicator if needed */
    if (maxrank)
      {
	//int compare;
	//MPI_Comm_compare(pari_MPI_comm, MPI_COMM_COMPARE, &compare);
	//if (compare==MPI_UNEQUAL) { MPI_Comm_free(&pari_MPI_comm); }
	if (ldb) pari_warn(warner,"%d rank master : split to 0. lim=%d, n=%d pari_MPI_size-1=%d\n", pari_MPI_rank, lim, n, pari_MPI_size-1);
	MPI_Comm_split(MPI_COMM_WORLD, 0, pari_MPI_rank, &pari_MPI_comm);
      }
    else
      { // TODO free previous if not reused ?
	if (ldb) pari_warn(warner,"%d rank master : no split. lim=%d, n=%d\n", pari_MPI_rank, lim, n);
	pari_MPI_comm= MPI_COMM_WORLD;
      }
    if (ldb) pari_warn(warner,"%d master rank : send remaining bundle, primetab, worker \n", pari_MPI_rank);
    send_bcast_vlong(bundle, BUNDLE_SIZE, pari_MPI_comm);

    send_bcast_request_GEN(PMPI_primetab, 0, primetab, pari_MPI_comm);
    send_bcast_request_GEN(PMPI_worker, 0, worker, pari_MPI_comm);
    mt->n = n;
    mt->nbint = 1;
    mt->source = 1;
    pt->get=&mtmpi_queue_get;
    pt->submit=&mtmpi_queue_submit;
    pt->end=&mt_queue_reset;
  }
}
