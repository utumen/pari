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

#define USE_ISEND 1

static THREAD int pari_MPI_size, pari_MPI_rank;
static THREAD long nbreq = 0;

enum PMPI_cmd { PMPI_close, PMPI_worker, PMPI_worker_mode_on, PMPI_worker_mode_off, PMPI_work, PMPI_parisizemax,
                PMPI_parisize, PMPI_precreal, PMPI_primetab,
                PMPI_varpriority, PMPI_eval,
                PMPI_exportadd, PMPI_exportdel};

struct mt_mstate
{
  long n;
  int source;
  long nbint;
  long *workid;
  MPI_Request *req1;
  MPI_Request *req2;
  char **buf1;
  char **buf2;
  long *buf1size;
  long *buf2size;
  int max_n;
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
sendi_long(long a, long dest, MPI_Request *r, char **pbuf, long *bufsize)
{
  //pari_warn(warner,"sendi long to %d\n",dest);
  (*pbuf)=a;
  (*bufsize)= 0;
  BLOCK_SIGINT_START
  MPI_Isend(pbuf, 1, MPI_LONG, dest, 0, MPI_COMM_WORLD, r);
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
send_vlong(long *a, long n, long dest)
{
  BLOCK_SIGINT_START
  MPI_Send(a, n, MPI_LONG, dest, 0, MPI_COMM_WORLD);
  BLOCK_SIGINT_END
}

static void
send_bcast_vlong(long *a, long n)
{
  BLOCK_SIGINT_START
  MPI_Bcast(a, n, MPI_LONG, 0, MPI_COMM_WORLD);
  BLOCK_SIGINT_END
}

static void
send_request(enum PMPI_cmd ecmd, long dest)
{
  send_long((long)ecmd, dest);
}

static void
sendi_request(enum PMPI_cmd ecmd, long dest, MPI_Request *r, char **buf, long *bufsize)
{
  //pari_warn(warner,"sendi request to %d\n",dest);
  sendi_long((long)ecmd, dest, r, buf, bufsize);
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
sendi_GEN(GEN elt, int dest, MPI_Request *r, char **pbuf, long *bufsize)
{
  pari_sp av = avma;
  int size;
  GEN reloc = copybin_unlink(elt);
  GENbin *buf = copy_bin_canon(mkvec2(elt,reloc));
  size = sizeof(GENbin) + buf->len*sizeof(ulong);
  //pari_warn(warner,"sendi GEN to %d\n",dest);
  {
    BLOCK_SIGINT_START
      MPI_Isend(buf, size, MPI_CHAR, dest, 0, MPI_COMM_WORLD, r);
    BLOCK_SIGINT_END
      }
  if (*bufsize) { pari_free(*pbuf); } /* free previous buffer - could we reuse it above if large enough ? */
  (*pbuf)=buf;
  (*bufsize)= size;
  set_avma(av);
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
      /* pari_warn(warner,"bcast GEN in\n"); */
    MPI_Bcast(buf, size, MPI_CHAR, 0, MPI_COMM_WORLD);
    BLOCK_SIGINT_END
  }
  pari_free(buf); set_avma(av);
}

static void
send_request_GEN(enum PMPI_cmd ecmd, GEN elt, int dest)
{
  send_request(ecmd, dest);
  send_GEN(elt, dest);
}

static void
sendi_request_GEN(enum PMPI_cmd ecmd, GEN elt, int dest,
		  MPI_Request *r1, MPI_Request *r2,
		  char **buf1, char **buf2,
		  long *buf1size, long *buf2size)
{
  //pari_warn(warner,"buffer sendi GEN %x to %d\n",buf1,dest);
  sendi_request(ecmd, dest, r1, buf1, buf1size);
  sendi_GEN(elt, dest, r2, buf2, buf2size);
}

static void
send_bcast_request_GEN(enum PMPI_cmd ecmd, GEN elt)
{
  send_bcast_request(ecmd);
  send_bcast_GEN(elt);
}

static void
send_request_long(enum PMPI_cmd ecmd, long elt, int dest)
{
  send_request(ecmd, dest);
  send_long(elt, dest);
}

static void
send_bcast_request_long(enum PMPI_cmd ecmd, long elt)
{
  send_bcast_request(ecmd);
  send_bcast_long(elt);
}

static void
send_request_vlong(enum PMPI_cmd ecmd, long *a, long n, int dest)
{
  send_request(ecmd, dest);
  send_vlong(a, n, dest);
}

static void
send_bcast_request_vlong(enum PMPI_cmd ecmd, long *a, long n)
{
  send_bcast_request(ecmd);
  send_bcast_vlong(a, n);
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

static void
recvfrom_vlong(long *a, long n, int src)
{
  BLOCK_SIGINT_START
  MPI_Recv(a, n, MPI_LONG, src, 0, MPI_COMM_WORLD, MPI_STATUS_IGNORE);
  BLOCK_SIGINT_END
}

static void
recv_bcast_vlong(long *a, long n)
{
  BLOCK_SIGINT_START
  MPI_Bcast(a, n, MPI_LONG, 0, MPI_COMM_WORLD);
  BLOCK_SIGINT_END
}

static enum PMPI_cmd
recvfrom_request(int src)
{
  return (enum PMPI_cmd) recvfrom_long(src);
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
recv_bcast_GEN(void)
{
  MPI_Status status;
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
  struct gp_context rec;
  pari_mt_nbthreads = 1;
  gp_context_save(&rec);
  if (setjmp(child_env))
    {
      //pari_warn(warner,"worker SETJUMP %d \n", pari_MPI_rank);
      worker_mode=1;
      send_GEN(pari_err_last(), 0);
      gp_context_restore(&rec);
    }
  
  while (1)
    /*switch (recvfrom_request(0))*/
    if (worker_mode) 
      {
	//pari_warn(warner,"worker MODE %d WAITING \n", pari_MPI_rank);
	switch (recvfrom_request(0))
	  {	  
	  case PMPI_work:
	    /*pari_warn(warner,"rank receive work %d work\n", pari_MPI_rank);*/
	    work = recvfrom_GEN(0);
	    done = closure_callgenvec(worker, work);
	    /*pari_warn(warner,"rank receive work %d work sending DONE\n", pari_MPI_rank);*/
	    send_GEN(done, 0);
	    /*pari_warn(warner,"rank receive work %d work SENT DONE\n", pari_MPI_rank);*/
	    set_avma(av);
	    break;
	  case PMPI_worker_mode_off:
	    //pari_warn(warner,"worker mode end %d \n", pari_MPI_rank); 
	    worker_mode=0;
	    break;
	  default:
	    /*pari_warn(warner,"unnown error rank receive work %d work\n", pari_MPI_rank);*/
	    break;
	  }
      } else {
      switch (recv_bcast_request())
	{
	case PMPI_worker:
	  /*pari_warn(warner,"rank B receive export %d worker\n", pari_MPI_rank);*/
	  paristack_setsize(rsize, vsize);
	  gp_context_save(&rec);
	  worker = recv_bcast_GEN();
	  av = avma;
	  /*pari_warn(warner,"worker B received %d \n", pari_MPI_rank);*/
	  break;
	case PMPI_worker_mode_on:
	  /*pari_warn(warner,"worker MODE %d MODE \n", pari_MPI_rank);*/
	  worker_mode=1;
	  /* pari_warn(warner,"worker mode exited %d exited \n", pari_MPI_rank);*/
	  break;
	case PMPI_parisizemax:
	  /* pari_warn(warner,"rank receive export %d sizemax\n", pari_MPI_rank); */
	  vsize = recv_bcast_long();
	  break;
	case PMPI_parisize:
	  /* pari_warn(warner,"rank receive export %d size\n", pari_MPI_rank);*/
	  rsize = recv_bcast_long();
	  break;
	case PMPI_precreal:
	  /* pari_warn(warner,"rank receive export %d precreal\n", pari_MPI_rank); */
	  precreal = recv_bcast_long();
	  break;
	case PMPI_primetab:
	  {
	    /* pari_warn(warner,"rank receive export %d primetab\n", pari_MPI_rank); */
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
	  /* pari_warn(warner,"rank receive export %d eval\n", pari_MPI_rank); */
	  (void) closure_evalgen(recv_bcast_GEN());
	  set_avma(av);
	  break;
	case PMPI_varpriority:
	  /* pari_warn(warner,"rank receive export %d varprio\n", pari_MPI_rank); */
	  recv_bcast_vlong(varpriority-1,MAXVARN+2);
	  break;
	case PMPI_exportadd:
	  {
	    /* pari_warn(warner,"rank receive export %d\n", pari_MPI_rank); */
	    GEN str = recv_bcast_GEN();
	    GEN val = recv_bcast_GEN();
	    entree *ep = fetch_entry(GSTR(str));
	    export_add(ep->name, val);
	    set_avma(av);
	    break;
	  }
	case PMPI_exportdel:
	  {
	    /* pari_warn(warner,"rank receive export %d del\n", pari_MPI_rank); */
	    GEN str = recv_bcast_GEN();
	    entree *ep = fetch_entry(GSTR(str));
	    export_del(ep->name);
	    set_avma(av);
	    break;
	  }
	case PMPI_close:
	  /* pari_warn(warner,"rank receive export %d close\n", pari_MPI_rank); */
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
  long i, n = pari_MPI_size-1;
  GEN s;
  if (pari_mt || pari_MPI_rank)
    pari_err(e_MISC,"export not allowed during parallel sections");
  export_add(str, val);
  s = strtoGENstr(str);

  send_bcast_request(PMPI_exportadd);
  send_bcast_GEN(s);
  send_bcast_GEN(val);
  
  /*
  for (i=1; i <= n; i++)
  {
    send_request(PMPI_exportadd, i);
    send_GEN(s, i);
    send_GEN(val, i);
  }
  */
  set_avma(av);
}

void
mt_export_del(const char *str)
{
  pari_sp av = avma;
  long i, n = pari_MPI_size-1;
  GEN s;
  if (pari_MPI_rank)
    pari_err(e_MISC,"unexport not allowed during parallel sections");
  export_del(str);
  s = strtoGENstr(str);
  send_bcast_request_GEN(PMPI_exportdel, s);
  /*
    for (i=1; i <= n; i++)
    send_request_GEN(PMPI_exportdel, s, i);
  */
  set_avma(av);
}

void
mt_broadcast(GEN code)
{
  long i;
  if (!pari_MPI_rank && !pari_mt)
    /*
      for (i=1;i<pari_MPI_size;i++)
      send_request_GEN(PMPI_eval, code, i);
    */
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
  long i;
  if (!pari_MPI_rank)
    for (i = 1; i < pari_MPI_size; i++)
      send_bcast_request(PMPI_close);
  MPI_Barrier(MPI_COMM_WORLD);
  MPI_Finalize();
}

static GEN
mtmpi_queue_get(struct mt_state *junk, long *workid, long *pending)
{
  struct mt_mstate *mt = pari_mt;
  GEN done;
  int index_count, i;
  int indices[pari_MPI_size];
  (void) junk;
  if (mt->nbint<=mt->n) { mt->source=mt->nbint; *pending = nbreq; return NULL; }

  if (USE_ISEND)
    {
      //pari_warn(warner,"testsome1 %d \n",*workid);
      //MPI_Testsome(pari_MPI_size-1, &(mt->req1[1]), &index_count, indices, MPI_STATUSES_IGNORE);
      MPI_Testsome(mt->max_n, &(mt->req1[1]), &index_count, indices, MPI_STATUSES_IGNORE);
      for(i = 0; i < index_count; i++)
	{
	  //pari_warn(warner,"testsome1 finished %d \n",indices[i]);
	  if (mt->buf1size[indices[i]]) { 
	    pari_warn(warner,"testsome1 free %x idx %d \n",mt->buf1[indices[i]], indices[i]); 
	    pari_free(mt->buf1[indices[i]]); mt->buf1size[indices[i]]= 0; }
	}
      
      //pari_warn(warner,"testsome2 %d \n",*workid);
      //MPI_Testsome(pari_MPI_size-1, &(mt->req2[1]), &index_count, indices, MPI_STATUSES_IGNORE);
      MPI_Testsome(mt->max_n, &(mt->req2[1]), &index_count, indices, MPI_STATUSES_IGNORE);
      for(i = 0; i < index_count; i++)
	{
	  //pari_warn(warner,"testsome2 finished %d \n",indices[i]); 
	  if (mt->buf2size[indices[i]]) { 
	    //pari_warn(warner,"testsome2 free %x idx %d \n",mt->buf2[indices[i]], indices[i]); 
	    pari_free(mt->buf2[indices[i]]); mt->buf2size[indices[i]]= 0; }
	}
      //pari_warn(warner,"testsome3 %d \n",*workid);
    }
  
  done = recvany_GEN(&mt->source);
  //pari_warn(warner,"recv done for  %d \n",mt->source);
  if (USE_ISEND)
    {
      MPI_Wait(&(mt->req1[mt->source]),MPI_STATUS_IGNORE);
      MPI_Wait(&(mt->req2[mt->source]),MPI_STATUS_IGNORE);
    }
  /* pari_warn(warner,"buffer free GEN %x \n",(char *)(mt->buf2[mt->source]));*/
  /* pari_free(mt->buf2[mt->source]);*/
  /* pari_free(mt->buf2[mt->source]);*/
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
  /*pari_warn(warner,"sendi req GEN %d \n",mt->source);*/
  
  if (USE_ISEND)
    {
      sendi_request_GEN(PMPI_work, work, mt->source, 
			&(mt->req1[mt->source]), &(mt->req2[mt->source]),
			&(mt->buf1[mt->source]), &(mt->buf2[mt->source]),
			&(mt->buf1size[mt->source]), &(mt->buf2size[mt->source]));
    }
  else
    send_request_GEN(PMPI_work, work, mt->source);
}
  
void
mt_queue_reset(void)
{
  struct mt_mstate *mt = pari_mt;
  long i;

  //pari_warn(warner,"QUEUE RESET\n");
  
  // lolo debug
  for(  ;nbreq>0;  nbreq--) 
    {
      recvany_void(&mt->source);
      //pari_warn(warner,"%ld discarded threads (MPI) from %d",nbreq,mt->source);
    }

  if (DEBUGLEVEL>0 && nbreq)
    pari_warn(warner,"%ld discarded threads (MPI)",nbreq);
  for(  ;nbreq>0;  nbreq--) recvany_void(&mt->source);
  
  
  for (i=1; i <= pari_MPI_size-1; i++)
    {
      //pari_warn(warner,"send worker off to %d\n",i);
      send_request(PMPI_worker_mode_off, i);
      if (USE_ISEND)
	{
	  if (mt->buf1size[i])
	    pari_free(mt->buf1[i]);
	  if (mt->buf2size[i])
	    pari_free(mt->buf2[i]);
	}
    }

  if (USE_ISEND)
    {
      pari_free(mt->req1);
      pari_free(mt->req2);
      pari_free(mt->buf1);
      pari_free(mt->buf2);
      pari_free(mt->buf1size);
      pari_free(mt->buf2size);
    }
  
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
    long i, n = minss(lim, pari_MPI_size-1);
    long mtparisize = GP_DATA->threadsize? GP_DATA->threadsize: pari_mainstack->rsize;
    long mtparisizemax = GP_DATA->threadsizemax;
    long nn= pari_MPI_size; /* too big, but need real size of pool in reset function... */
    pari_mt = mt;
    mt->max_n=n;
    mt->workid = (long*) pari_malloc(sizeof(long)*(n+1));
    mt->req1 = (MPI_Request*) pari_malloc(sizeof(MPI_Request)*(nn+1));
    mt->req2 = (MPI_Request*) pari_malloc(sizeof(MPI_Request)*(nn+1));
    mt->buf1 = (char **) pari_malloc(sizeof(char *)*(nn+1));
    mt->buf1size = (long *) pari_malloc(sizeof(long)*(nn+1));
    /*pari_warn(warner,"MEGA buffer address GEN %x\n",mt->buf1);*/
    mt->buf2 = (char **) pari_malloc(sizeof(char *)*(nn+1));
    mt->buf2size = (long *) pari_malloc(sizeof(long)*(nn+1));
    for (i=0; i <= nn; i++)
      {
	mt->buf1size[i]=0;
	mt->buf2size[i]=0;
      }
    
    send_bcast_request_long(PMPI_parisize, mtparisize);
    send_bcast_request_long(PMPI_parisizemax, mtparisizemax);
    send_bcast_request_long(PMPI_precreal, get_localbitprec());
    send_bcast_request_vlong(PMPI_varpriority,varpriority-1,MAXVARN+2);
    send_bcast_request_GEN(PMPI_primetab, primetab);
    send_bcast_request_GEN(PMPI_worker, worker);
    send_bcast_request(PMPI_worker_mode_on); /* problématique si moins de threads concernés... BUG ?? */

    mt->n = n;
    mt->nbint = 1;
    mt->source = 1;
    pt->get=&mtmpi_queue_get;
    pt->submit=&mtmpi_queue_submit;
    pt->end=&mt_queue_reset;
  }
}
