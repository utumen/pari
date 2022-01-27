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

static THREAD int pari_MPI_size, pari_MPI_rank;
static THREAD long nbreq = 0;

enum PMPI_cmd { PMPI_close, PMPI_worker, PMPI_worker_off, 
		PMPI_work, PMPI_bundle, PMPI_parisizemax,
                PMPI_parisize, PMPI_precreal, PMPI_primetab,
                PMPI_varpriority, PMPI_eval,
                PMPI_exportadd, PMPI_exportdel};

enum BUNDLE_index {BUNDLE_parisizemax=0, BUNDLE_parisize=1, BUNDLE_precreal=2, BUNDLE_varpriority=3};
#define BUNDLE_SIZE (BUNDLE_varpriority+MAXVARN+2)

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
  MPI_Send(&a, 1, MPI_LONG, dest, 0, MPI_COMM_WORLD);
  BLOCK_SIGINT_END
}

static void
send_bcast_long(long a)
{
  BLOCK_SIGINT_START
  MPI_Bcast(&a, 1, MPI_LONG, 0, MPI_COMM_WORLD);
  BLOCK_SIGINT_END
}
 
static long
recv_bcast_long(void)
{
  long a;
  BLOCK_SIGINT_START
  MPI_Bcast(&a, 1, MPI_LONG, 0, MPI_COMM_WORLD);
  BLOCK_SIGINT_END
  return a;
}
 
static void
send_bcast_vlong(long *a, long n)
{
  BLOCK_SIGINT_START
  MPI_Bcast(a, n, MPI_LONG, 0, MPI_COMM_WORLD);
  BLOCK_SIGINT_END
}

static void
send_vlong(long *a, long n, long dest)
{
  BLOCK_SIGINT_START
  MPI_Send(a, n, MPI_LONG, dest, 0, MPI_COMM_WORLD);
  BLOCK_SIGINT_END
}

static void
send_request(enum PMPI_cmd ecmd, long dest)
{
  send_long((long)ecmd, dest);
}

static void
send_bcast_request(enum PMPI_cmd ecmd)
{
  send_bcast_long((long)ecmd);
}

static long
recv_bcast_request(void)
{
  return recv_bcast_long();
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
    MPI_Send(buf, size, MPI_CHAR, dest, 0, MPI_COMM_WORLD);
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
      char *cbuf=pari_malloc(size+1);
      cbuf[0]= ecmd;
      memcpy(cbuf+1, buf, size);
      {
	BLOCK_SIGINT_START
	MPI_Send(cbuf, size+1, MPI_CHAR, dest, 0, MPI_COMM_WORLD);
	BLOCK_SIGINT_END
      }
      pari_free(buf); pari_free(cbuf); set_avma(av);
    }
  else
    MPI_Send((char*)&ecmd, 1, MPI_CHAR, dest, 0, MPI_COMM_WORLD);
}

static void
send_bcast_GEN(GEN elt)
{
  pari_sp av = avma;
  int size;
  GEN reloc = copybin_unlink(elt);
  GENbin *buf = copy_bin_canon(mkvec2(elt,reloc));
  size = sizeof(GENbin) + buf->len*sizeof(ulong);
  {
    send_bcast_long(size);
    BLOCK_SIGINT_START
    MPI_Bcast(buf, size, MPI_CHAR, 0, MPI_COMM_WORLD);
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
send_bcast_request_GEN(enum PMPI_cmd ecmd, GEN elt)
{
  send_bcast_request(ecmd);
  send_bcast_GEN(elt);
}
 
static void
send_bcast_request_long(enum PMPI_cmd ecmd, long elt)
{
  send_bcast_request(ecmd);
  send_bcast_long(elt);
}

static void
send_bcast_request_vlong(enum PMPI_cmd ecmd, long *a, long n)
{
  send_bcast_request(ecmd);
  send_bcast_vlong(a, n);
}

static void
recv_bcast_vlong(long *a, long n)
{
  BLOCK_SIGINT_START
  MPI_Bcast(a, n, MPI_LONG, 0, MPI_COMM_WORLD);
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
  GENbin *cbuf;
  BLOCK_SIGINT_START
  MPI_Get_count(status, MPI_CHAR, &size);
  cbuf = (GENbin *)pari_malloc(size);
  MPI_Recv(cbuf, size, MPI_CHAR, source, 0/* tag */,
          MPI_COMM_WORLD, MPI_STATUS_IGNORE);
  BLOCK_SIGINT_END
  *ecmd=*((char*)cbuf);
  size--;
  if (size)
    {
      GENbin *buf = (GENbin *)pari_malloc(size);
      memcpy(buf, cbuf+1, size);
      pari_free(cbuf);
      return buf;
    }
  return NULL;
}

static GENbin *
recvstatus_buf(int source, MPI_Status *status)
{
  int size;
  GENbin *buf;
  BLOCK_SIGINT_START

  MPI_Get_count(status, MPI_CHAR, &size);
  buf = (GENbin *)pari_malloc(size);
  MPI_Recv(buf, size, MPI_CHAR, source, 0/* tag */,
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
  MPI_Probe(src, 0, MPI_COMM_WORLD, &status);
  BLOCK_SIGINT_END
  return recvstatus_cGEN(src, &status, ecmd);
}

static GEN
recv_bcast_GEN(void)
{
  GEN res;
  GENbin *buf;
  long size;
  
  size=recv_bcast_long();
  buf = (GENbin *)pari_malloc(size);
  
  BLOCK_SIGINT_START
  MPI_Bcast(buf, size, MPI_CHAR, 0, MPI_COMM_WORLD);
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
  MPI_Probe(MPI_ANY_SOURCE, 0 /* tag */, MPI_COMM_WORLD, &status);
  *source = status.MPI_SOURCE;
  BLOCK_SIGINT_END
  return recvstatus_GEN(*source, &status);
}

static void
recvany_void(int *source)
{
  MPI_Status status;
  BLOCK_SIGINT_START
  MPI_Probe(MPI_ANY_SOURCE, 0 /* tag */, MPI_COMM_WORLD, &status);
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
      work= recvfrom_cGEN(0, &ecmd);
      switch (ecmd)
      {	  
      case PMPI_work:
	done = closure_callgenvec(worker, work);
	send_GEN(done, 0);
	set_avma(av);
	break;
      case PMPI_worker_off:
	worker_mode=0;
	break;
      default:
	pari_warn(warner,"Error: unknown packe received in worker mode (rank %d)\n", pari_MPI_rank);
	break;
      }
    } else {
      switch (recv_bcast_request())
	{
	case PMPI_worker:
	  worker_mode=1;
	  paristack_setsize(rsize, vsize);
	  gp_context_save(&rec);
	  worker = recv_bcast_GEN();
	  av = avma;
	  break;
	case PMPI_bundle:
	  recv_bcast_vlong(bundle, BUNDLE_SIZE);
	  vsize = bundle[BUNDLE_parisizemax];
	  rsize = bundle[BUNDLE_parisize];
	  precreal = bundle[BUNDLE_precreal];
	  memcpy(varpriority-1,&bundle[BUNDLE_varpriority],MAXVARN+2);
	  break;
	case PMPI_parisizemax:
	  vsize = recv_bcast_long();
	  break;
	case PMPI_parisize:
	  rsize = recv_bcast_long();
	  break;
	case PMPI_precreal:
	  precreal = recv_bcast_long();
	  break;
	case PMPI_varpriority:
	  recv_bcast_vlong(varpriority-1,MAXVARN+2);
	  break;
	case PMPI_primetab:
	  {
	    pari_sp ltop = avma;
	    GEN tab = recv_bcast_GEN();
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
	  (void) closure_evalgen(recv_bcast_GEN());
	  set_avma(av);
	  break;
	case PMPI_exportadd:
        {
	  GEN str = recv_bcast_GEN();
	  GEN val = recv_bcast_GEN();
	  entree *ep = fetch_entry(GSTR(str));
	  export_add(ep->name, val);
	  set_avma(av);
	  break;
	}
	case PMPI_exportdel:
	{
	  GEN str = recv_bcast_GEN();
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
  send_bcast_request(PMPI_exportadd);
  send_bcast_GEN(s);
  send_bcast_GEN(val);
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
  send_bcast_request_GEN(PMPI_exportdel, s);
  set_avma(av);
}

void
mt_broadcast(GEN code)
{
  if (!pari_MPI_rank && !pari_mt)
    send_bcast_request_GEN(PMPI_eval, code);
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
    send_bcast_request(PMPI_close);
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
  done = recvany_GEN(&mt->source);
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
  send_request_GEN(PMPI_work, work, mt->source);
}

void
mt_queue_reset(void)
{
  struct mt_mstate *mt = pari_mt;
  long i;

  if (DEBUGLEVEL>0 && nbreq)
    pari_warn(warner,"%ld discarded threads (MPI)",nbreq);
  for(  ;nbreq>0;  nbreq--) recvany_void(&mt->source);

  for (i=1; i <= pari_MPI_size-1; i++)
    send_cGEN(NULL, i, PMPI_worker_off);

  pari_free(mt->workid);
  pari_mt = NULL;
}

void
mt_queue_start_lim(struct pari_mt *pt, GEN worker, long lim)
{
  if (lim==0) lim = pari_mt_nbthreads;
  else        lim = minss(pari_mt_nbthreads, lim);
  if (pari_MPI_rank)
    mtsequential_queue_start(pt, worker);
  else if (pari_mt || pari_MPI_size <= 2 || lim <= 1)
    mtsingle_queue_start(pt, worker);
  else
  {
    struct mt_mstate *mt = &pari_mt_data;
    long n = minss(lim, pari_MPI_size-1);
    long mtparisize = GP_DATA->threadsize? GP_DATA->threadsize: pari_mainstack->rsize;
    long mtparisizemax = GP_DATA->threadsizemax;
    pari_mt = mt;
    mt->workid = (long*) pari_malloc(sizeof(long)*(n+1));
    long bundle[BUNDLE_SIZE];
    bundle[BUNDLE_parisize]=mtparisize; 
    bundle[BUNDLE_parisizemax]=mtparisizemax; 
    bundle[BUNDLE_precreal]=get_localbitprec();
    memcpy(bundle+BUNDLE_varpriority,varpriority-1,MAXVARN+2);
    send_bcast_request_vlong(PMPI_bundle, bundle, BUNDLE_SIZE);

    send_bcast_request_GEN(PMPI_primetab, primetab);
    send_bcast_request_GEN(PMPI_worker, worker);
    mt->n = n;
    mt->nbint = 1;
    mt->source = 1;
    pt->get=&mtmpi_queue_get;
    pt->submit=&mtmpi_queue_submit;
    pt->end=&mt_queue_reset;
  }
}
