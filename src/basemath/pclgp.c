/* Copyright (C) 2000, 2012  The PARI group.

This file is part of the PARI/GP package.

PARI/GP is free software; you can redistribute it and/or modify it under the
terms of the GNU General Public License as published by the Free Software
Foundation. It is distributed in the hope that it will be useful, but WITHOUT
ANY WARRANTY WHATSOEVER.

Check the License for details. You should have received a copy of it, along
with the package; see the file 'COPYING'. If not, write to the Free Software
Foundation, Inc., 51 Franklin Street, Fifth Floor, Boston, MA 02110-1301 USA. */

/*
*       2018.2.23-2018.2.25 by Takashi Fukuda
*       2018.3.9-2018.3.10 : long p  --> t_INT p
*
*       GEN pclgp0(GEN p, long f, long *A, long flag)   A is terminated by 0.
*       GEN pclgp1(GEN p, long f, long *A, long flag)   A is terminated by 0.
*       void pr_clgp(GEN z) : print informations included in z.
*
*       G=(Z/fZ)^*, H is a subgroup of G given by generators or elements.
*       pclgp0: H=<A[0],A[1],...,A[r-1]>, A[r]=0
*       pclgp1: H={A[0],A[1],...,A[r-1]}, A[r]=0
*       In pclgp1(), A must be sorted by ascending order.
*       F : the subfield of Q(zeta_f) corresponding to H.
*
*       pclgp[01]() tries to compute p-part of the ideal class group of F
*       by handling all cyclic subfields K of F.
*       If (flag&1)!=0, then output informations on F.
*       If (flag&2)!=0, then output informations on K.
*
*       pclgp[01]() returns t_VEC z which has the following informations.
*       z[0] : type and length of z
*       z[1] : pointer to informations on F
*       z[2],...,z[lg(z)-1] : pointer to informations on K
*
*       When y=(GEN)z[1], then
*       y[1] : t_INT, the prime number p.
*       y[2] : t_INT, the degree n of F.
*       y[3] : t_INT, the conductor e of F, which may be different from f.
*       y[4] : t_VECSMALL, the structure of Galois group G(F/Q).
*               If x=(GEN)y[4], then r=lg(x)-2 is the rank of G(F/Q) and
*               x[1]=q1,x[2]=q2,...,x[r]=qr,x[r+1]=0 which means
*               G(F/Q)=Z/q1Z*Z/q2Z*...*Z/qrZ, qr | ... q2 | q1.
*       y[5] : t_VECSMALL, generators of G(F/Q).
*               If x=(GEN)y[5], then r=lg(x)-2 is the rank of G(F/Q) and
*               x[1]=s1,x[2]=s2,...,x[r]=sr,x[r+1]=0 which means
*               G(F/Q)=<s1>*<s2>*...*<sr>, |<si>|=qi.
*       y[6] : t_INT, the number of non-trivial cyclic subfields of F.
*       y[7] : t_INT, the number m of representatives of Q_p conjugacy classes
*              of absolutely irreducible characters of G(F/Q) except for
*              the trivial character. Namely, A(F) decomposes into m
*              direct factors.
*       y[8] : t_VECSMALL, the subgroup H of (Z/eZ)^* corresponding to F,
*              which may be different from the subgroup you gave.
*               If x=(GEN)y[8] and h=lg(x)-1=phi(e)/n, then
*               H={x[1],x[2], ... ,x[h]}.
*              Since H is sorted by ascending order,
*              F is real if and on only if x[h]==e-1.
*              Note that x[h]=(long)gmael(y,8,h)=(long)gmael3(z,1,8,h).
*       y[9] : NULL
*
*       When y=(GEN)z[i] (2<=i<=lg(z)-1), then
*       y[1] : t_INT, the degree n of K.
*       y[2] : t_INT, the conductor e of K.
*       y[3] : t_INT, a generator s of G(K/Q).
*               The order of s in (Z/eZ)^* is not always equal to n.
*       y[4] : t_INT, the degree [Q_p(zeta_n):Q_p],
*               namely minimal positive integer d s.t. p^d=1 (mod n)
*       y[5] : t_INT, j which means psi=chi^j, where
*               chi is the generator of the character group of G(K/Q)
*               defined by chi(s)=zeta_n^(-1).
*       y[6] : t_INT, k which means |A_{K,psi}|=p^{k*d}, where
*               A_{K,psi} is the p-part of e_psi component of the
*               ideal class group of K.
*       y[7] : t_INT, t
*               t=1 <==> k is the exact value
*               t=0 <==> k is a conjectural value
*       y[8] : t_VECSMALL, the subgroup H of (Z/eZ)^* corresponding to K.
*               If x=(GEN)y[8] and h=lg(x)-1=phi(e)/n, then
*               H={x[1],x[2], ... ,x[h]}.
*              Since H is sorted by ascending order,
*              K is real if and on only if x[h]==e-1.
*              Note that x[h]=(long)gmael(y,8,h)=(long)gmael3(z,i,8,h).
*       y[9] : t_POL, a minimal polynomial of zeta_n over Q_p computed mod p.
*               If x=(GEN)y[9], then d=lg(x)-3=itos((GEN)y[4]) and
*               minimal polynomial is x[2]+x[3]*X+...+x[d+2]*X^d
*             Differently from the complex number field, we can not specify
*             an n-th root of unity zeta_n in an algebraic closure of Q_p
*             in general. So we fix it by specifying one of minimal polynomials
*             over Q_p and argue with it.
*
*       K=Q is excluded.
*       Namely lg(z)-2 is the number of representatives of Q_p-conjugacy
*       classes of absulutely irreducible characters of G(F/Q) into
*       an algebraic closure of Q_p except for the trivial character.
*       From the return value of pclgp[01](), we can determine
*       1. a conjectural value of p-part of the class number of F.
*       But we sometimes succeed in determine
*       2. the excact value of p-part of the class number of F.
*       3. a conjectural structure of p-part of the ideal class group of F.
*       4. the exact structure of p-part of the ideal class group of F.
*
*       Namely,
*       If all y[7]==1, then we are in the case 2.
*       If all y[6]<=1, then we are in the case 3.
*       If all y[7]==1 and all y[6]<=1, then we are in the case 4.
*/

#include "pari.h"

#define DEG             0
#define CND             1
#define GENK            2
#define DUP             3
#define CNJ             4
#define BND             5
#define SGN             6
#define SUB             7
#define POL             8
#define COL_CLGP        (POL+1)

#define PROB            0
#define EXACT           1
#define NUM_EL          20

/*      PARI functions
*       long itos(GEN x)
*       ulong itou(GEN x)
*       GEN stoi(long s)
*       GEN utoi(ulong s)
*       ulong Fl_mul(ulong x, ulong y, ulong m)         (x*y)%m
*       ulong Fl_sub(ulong x, ulong y, ulong m)         (x-y)%m
*       ulong Fl_powu(ulong x, ulong n, ulong m)        (x^n)%m
*       ulong Fl_inv(ulong x, ulong m)                  x^(-1) mod m
*       GEN powii(GEN x,GEN y)
*       GEN powiu(GEN x,ulong y)
*       GEN powuu(ulong x,ulong y)
*       GEN muliu(ulong x,ulong y)
*       GEN diviiexact(GEN x,GEN p)
*       GEN diviuexact(GEN x,ulong p)
*       int dvdii(GEN x,GEN y)  : return 1 if x%y=0, otherwise return 0
*       int dvdiu(GEN x,ulong y)
*       int dvdui(long x,GEN y)
*       ulong umodiu(GEN x,ulong y) : x%y
*       ulong umodui(ulong x,GEN y) : x%y
*       int equalis(GEN x, long y) : return 1 if x==y, otherwise return 0
*       GEN Fp_red(GEN a,GEN m)
*       GEN Fp_neg(GEN a,GEN m)
*       GEN Fp_add(GEN a,GEN b,GEN m)
*       GEN Fp_mul(GEN a,GEN b,GEN m)
*       GEN Fp_mulu(GEN a,ulong b,GEN m)
*       GEN Fp_powu(GEN a,ulong n,GEN m)
*       GEN FpX_mul(GEN x,GEN y,GEN m)
*       GEN FpX_rem(GEN x,GEN y,GEN m)
*/

#define smmlt(x,y,m)    Fl_mul(x,y,m)
#define mmlt(x,y,m)     Fl_mul((x)%m,(y)%m,m)
#define minv(x,m)       Fl_inv((x)%m,m)

typedef unsigned long ulong;

static long OrderG,OrderH,NumConj,ConjPos;
static long DegF,CondF,RankF,NumCycFld,start_pow,max_pow;
static long *G,*H,*H0,*HF,*MinPol,*C,*T,*Chi,*Gen,*Deg;
static long (*CLGP)[COL_CLGP];
static GEN GMinPol,*GC,*GT,PriPowMax;
static struct { unsigned p : 1;         /* 1 if p^max_pow>2^64 */
                unsigned f : 1;} _flag; /* 1 if f>2^32 */

static ulong Fp_muliuu(GEN x, ulong y, ulong m)
{    return(umodiu(muliu(x,y),m));}

static ulong madd(ulong x,ulong y,ulong m)
{    x%=m;y%=m;
     if(x>=m-y) return(x+y-m);
     else return(x+y);}

static ulong msbt(ulong x,ulong y,ulong m)
{    x%=m;y%=m;
     if(x>=y) return(x-y);
     else return(x-y+m);}

static ulong mneg(ulong x,ulong m)
{    x%=m;
     if(x==0) return(0);
     else return(m-x);}

#if 0
static ulong minv(ulong x,ulong m)
{    return(Fl_inv(x%m,m));}

static ulong mmlt(ulong x,ulong y,ulong m)
{    return(Fl_mul(x%m,y%m,m));}

static ulong smmlt(ulong x,ulong y,ulong m)
{    return(Fl_mul(x,y,m));}
#endif

static ulong mpow(ulong x,ulong n,ulong m)
{    ulong y;
     x%=m;
     if(n==0) return(1);
     for(y=1;n;n>>=1)
        {if(n&1) y=Fl_mul(y,x,m);
         x=Fl_mul(x,x,m);}
     return(y);}

static ulong spow(ulong x,ulong n)
{    ulong y;
     if(n==0) return(1);
     for(y=1;n;n>>=1)
        {if(n&1) y*=x;
         x*=x;}
     return(y);}

static void _pr_poly(long *c,long n)
{    long i,cef,C;
     for(i=0;i<=n;i++)
        {cef=c[i];C=labs(cef);
         if(i==0)
           {if(C!=0) pari_printf("%s%ld",(cef>0)?"":"-",C);}
         else if(i==1)
           {if(C==1) pari_printf("%sx",(cef>0)?"+":"-");
            else if(C!=0) pari_printf("%s%ld*x",(cef>0)?"+":"-",C);}
         else
           {if(C==1) pari_printf("%sx^%ld",(cef>0)?"+":"-",i);
            else if(C!=0) pari_printf("%s%ld*x^%ld",(cef>0)?"+":"-",C,i);}}}

static void pr_poly(long *c,long n)
{    _pr_poly(c,n);pari_printf("\r\n");}

static void pr_pol(long *c)
{    pr_poly(c+1,c[0]);}

static void pr_group(long *G)
{    long i,flag_first;
     flag_first=1;
     for(i=0;G[i];i++)
        {pari_printf("%s%ld",flag_first?"(":",",G[i]);
         flag_first=0;}
     if(i==0) pari_printf("(1)\r\n");
     else pari_printf(")\r\n");}

static long gcd(long a,long b)
{    long r;
     if(a<0) a=-a;
     if(b<0) b=-b;
     while(r=a%b) {a=b;b=r;}
     return(b);}

static long expnt(long x,long p)
{    long n;
     for(n=0;x%p==0;n++) x/=p;
     return(n);}

static long expnt_l(GEN x,GEN p)
{    long n;
     for(n=0;dvdii(x,p);n++) x=diviiexact(x,p);
     return(n);}

static void swap(long *C,long i,long j)
{    long t;
     t=C[i];C[i]=C[j];C[j]=t;}

static void myqsort(long *C,long left,long right)
{    long i,last;
     if(left>=right) return;
     swap(C,left,(left+right)>>1);
     last=left;
     for(i=last+1;i<=right;i++)
        if(C[left]>C[i]) swap(C,++last,i);
     swap(C,left,last);
     myqsort(C,left,last-1);
     myqsort(C,last+1,right);}

static void mysort(long *C,long n)
{    myqsort(C,0,n-1);}

static long binsearch(long *C, long n, long x)
{    long low,mid,high,diff;
     low=0;high=n-1;
     while(low<=high)
        {mid=(low+high)>>1;
         if((diff=x-C[mid])<0) high=mid-1;
         else if(diff>0) low=mid+1;
         else return(mid);}
     return(-1);}

static long proot_u(long n)
{    long x,ltop;GEN z;
     ltop=avma;
     z=znprimroot(utoi(n));
     x=itos((GEN)z[2]);
     avma=ltop;
     return(x);}

static GEN proot_i(GEN n)
{    GEN z;
     z=znprimroot(n);
     return((GEN)z[2]);}

/*
*       dx=X[0], X(T)=X[1]+X[2]*T+...+X[dx+1]*T^dx
*       dy=Y[0], Y(T)=Y[1]+Y[2]*T+...+Y[dx+1]*T^dy
*
*       X <-- (X mod Y) mod m
*       return dx, the degree of X
*       dx<0 <===> X=0
*
*       caution : dx may be < dy.
*/
static long polmod(long *X,long *Y,long m)
{    long i,d,x,y,dx,dy;
     dx=X[0];dy=Y[0];
     for(i=0;i<=dx;i++) X[i+1]%=m;
     for(d=dx;d>=dy;d--)
        {x=X[d+1];
         for(i=0;i<=dy;i++) /* X[d+1-i]=(X[d+1-i]-x*Y[dy+1-i])%m;} */
            X[d+1-i]=msbt(X[d+1-i],mmlt(x,Y[dy+1-i],m),m);}
     for(d=(dx<dy)?dx:dy-1;d>=0;d--) if(X[d+1]) break;
     return(X[0]=d);}

static long polmlt(long *X,long *Y,long *Z,long m)
{    long i,j,dx,dy,dz,*X2;
     dy=Y[0];dz=Z[0];dx=dy+dz;
     X2=pari_calloc(sizeof(long)*(dx+2));
     for(i=0;i<=dy;i++) for(j=0;j<=dz;j++)
         X2[i+j+1]=madd(X2[i+j+1],mmlt(Y[i+1],Z[j+1],m),m);
     for(;dx>=0;dx--) if(X2[dx+1]) break;
     X2[0]=dx;memcpy(X,X2,sizeof(long)*(dx+2));
     pari_free(X2);
     return(dx);}

/*
*       If n=p0^e0*p1^e1*...*pr^er, then
*       P[i]=pi, E[i]=ei
*       return r+1.
*/
static long factorint4(ulong n, ulong *P, ulong *E)
{    long i,r,ltop;GEN z,p,e;
     ltop=avma;
     z=utoi(n);
     z=factorint(utoi(n),0);
     p=(GEN)z[1];e=(GEN)z[2];r=lg(p)-1;
     for(i=0;i<r;i++)
        {P[i]=itou((GEN)*++p);E[i]=itou((GEN)*++e);}
     avma=ltop;
     return(r);}

static ulong phi(ulong n)
{    long i,r,x,P[30],E[30];
     r=factorint4(n,P,E);
     x=1;
     for(i=0;i<r;i++) x*=(P[i]-1)*spow(P[i],E[i]-1);
     return(x);}

/*
*       the number of divisors of n
*/
static ulong sigma(ulong n)
{    long i,r,x,P[30],E[30];
     r=factorint4(n,P,E);
     x=1;
     for(i=0;i<r;i++) x*=(E[i]+1);
     return(x);}

static void factorization(ulong n)
{    long i,r,flag_first,P[30],E[30];
     r=factorint4(n,P,E);flag_first=0;
     for(i=0;i<r;i++)
        {if(flag_first==0) flag_first=1;
         else pari_printf("*");
         if(E[i]==1) pari_printf("%ld",P[i]);
         else pari_printf("%ld^%ld",P[i],E[i]);}}

/*
*       return the minimun n>=1 s.t. x^n=1 (mod f).
*/
static ulong order_f_x(ulong f,ulong x)
{    ulong n,y;
     n=1;x%=f;
     for(y=x;y!=1;y=smmlt(y,x,f)) n++;
     return(n);}

static ulong order_f_z(ulong f,GEN z)
{    ulong n,x,y;
     n=1;x=umodiu(z,f);
     for(y=x;y!=1;y=smmlt(y,x,f)) n++;
     return(n);}

/*
*       return the minimun n>=1 s.t. x^n in H
*       H must be sorted by ascending order.
*       H is a subgroup of (Z/fZ)^*, h=|H|
*/
static long order_H_x(long *H,long h,long f,long x)
{    long n,y;
     n=1;
     for(y=x;binsearch(H,h,y)<0;y=smmlt(y,x,f)) n++;
     return(n);}

/*
*       factor n-th cyclotomic polynomial mod p^r and
*       substitute a minimal polunomial of zeta_n over Q_p to C
*/
static void set_minpol_s(long *C,ulong n,ulong p,ulong r)
{    long i,deg,e,pn1,pn,ltop;GEN z,f,pol;
     if((p-1)%n==0)
        {pn1=spow(p,max_pow-1);pn=p*pn1;
         C[0]=1;C[1]=pn-mpow(proot_u(p),(p-1)*pn1/n,pn);C[2]=1;
         return;}
     ltop=avma;
     z=factorpadic(polcyclo(n,0),utoi(p),r);
     f=(GEN)z[1];f++;pol=(GEN)*f;
     C[0]=deg=degree(pol);
     for(i=0;i<=deg;i++)
        {z=(GEN)pol[i+2];
         C[i+1]=itos((GEN)z[4]);
         if((e=valp(z))>0) C[i+1]*=spow(p,e);}
     avma=ltop;}

/*
*       For a large p, chi != Teichmuller.
*       But we add a routine to handle Teichmuller.
*/
static GEN set_minpol_l(ulong n,GEN p,ulong r)
{    long i,d,e;GEN z,f,pol,p1,pn1,pn;
     if(umodiu(p,n)==1)
        {p1=subiu(p,1);pn1=diviuexact(mulii(powiu(p,max_pow-1),p1),n);
         pn=powiu(p,max_pow);d=1;
         z=cgetg(d+3,t_POL);
         z[1]=evalsigne(1) | evallgefint(d+3);
         z[2]=(long)Fp_neg(Fp_pow(proot_i(p),pn1,pn),pn);
         z[3]=(long)utoi(1);
         return(z);}
     z=factorpadic(polcyclo(n,0),p,r);
     f=(GEN)z[1];f++;pol=(GEN)*f;
     d=degree(pol);
     z=cgetg(d+3,t_POL);
     z[1]=evalsigne(1) | evallgefint(d+3);
     for(i=0;i<=d;i++) z[i+2]=(long)padic_to_Q((GEN)pol[i+2]);
     return(z);}

static long set_G(long *G,long f)
{    long i,n;
     for(n=0,i=1;i<f;i++) if(gcd(i,f)==1) {G[i]=1;n++;}
     return(n);}

static void tran_H_G(long *H,long *G,long f)
{    long i,j;
     j=0;
     for(i=1;i<f;i++) if(G[i]) H[j++]=i;}

static long card_H(long *G,long f)
{    long i,n;
     for(n=0,i=1;i<f;i++) if(G[i]) n++;
     return(n);}

static long set_H1(long f,long x)
{    long h,y,*G;
     G=pari_calloc(sizeof(long)*f);
     G[1]=G[x]=1;
     for(y=x;y!=1;y=smmlt(y,x,f)) G[y]=1;
     h=card_H(G,f);
     H0=pari_calloc(sizeof(long)*(h+1));
     tran_H_G(H0,G,f);
     pari_free(G);
     return(h);}

static long set_H2(long f,long a0,long a1)
{    long i,j,h,h0,h1,x0,x1,*G;
     G=pari_calloc(sizeof(long)*f);
     h0=order_f_x(f,a0);
     h1=order_f_x(f,a1);
     for(x0=1,i=0;i<h0;i++,x0=smmlt(x0,a0,f))
        for(x1=1,j=0;j<h1;j++,x1=smmlt(x1,a1,f)) G[smmlt(x0,x1,f)]=1;
     h=card_H(G,f);
     H0=pari_calloc(sizeof(long)*(h+1));
     tran_H_G(H0,G,f);
     pari_free(G);
     return(h);}

static long set_H(long f, long *A)
{    long i,j,n,h,h1,x,y,*G,*H1;
     for(n=0;A[n];n++)
        {A[n]%=f;
         if(A[n]<0) A[n]+=f;}
     if(n==1) return(set_H1(f,A[0]));
     else if(n==2) return(set_H2(f,A[0],A[1]));

     G=pari_calloc(sizeof(long)*f);
     x=A[0];G[1]=G[x]=1;
     for(y=x;y!=1;y=smmlt(y,x,f)) G[y]=1;
     h=card_H(G,f);
     H0=pari_calloc(sizeof(long)*(h+1));
     tran_H_G(H0,G,f);

     for(i=1;i<n;i++)
        {x=A[i];
         for(y=x;y!=1;y=smmlt(y,x,f)) for(j=0;j<h;j++) G[smmlt(y,H0[j],f)]=1;
         h=card_H(G,f);
         H1=pari_calloc(sizeof(long)*(h+1));    /* h --> h+1, 2018.3.9 */
         tran_H_G(H1,G,f);pari_free(H0);H0=H1;}
     pari_free(G);
     return(h);}

static long srh_1(long *H,long h,long f)
{    if(H[h-1]==f-1) return(1);
     else return(0);}

static long set_HE(long *G,long f,long *HE,long e)
{    long i,j;
     for(i=j=0;i<f;i++) if(G[i] && i%e==1) HE[j++]=i;
     return(j);}

/*
*       HE and H are subgroups of (Z/fZ)^* sorted by ascending order.
*       he=|HE|, h=|H|.
*       return 1 if HE is contained in H, otherwise return 0.
*/
static long is_subgroup(long *HE,long he,long *H,long h)
{    long i,j;
     if(h%he) return(0);
     for(i=j=0;i<he;i++)
        {for(;j<h;j++) if(HE[i]==H[j]) break;
         if(j==h) return(0);}
     return(1);}

/*
*       return the conductor of the fixed field K of H subset (Z/fZ)^*
*       Namely, return the minimun e>=1 s.t. K is contained in Q(zeta_e).
*/
static long cond_f_H(long *G,long f,long *H,long h)
{    long e,n,he,*HE;
     HE=pari_calloc(sizeof(long)*phi(f));
     n=phi(f)/h;
     for(e=n+1;e<f;e++)         /* n | phi(e). So we start e=n+1 */
        {if(f%e) continue;
         he=phi(f)/phi(e);
         if(h%he) continue;
         if(set_HE(G,f,HE,e)!=he) pari_err(e_MISC,"set_HE(G,f,HE,e)!=he\r\n");
         if(is_subgroup(HE,he,H,h)) break;}
     pari_free(HE);
     return(e);}

static void set_G_H(long *G,long f,long *H,long h,long x)
{    long i;
     for(i=0;i<h;i++) G[smmlt(x,H[i],f)]=0;}

static long srh_G(long *G,long f)
{    long i;
     for(i=1;i<f;i++) if(G[i]) return(i);
     return(0);}

/*
*       H is a subgroup of G=(Z/fZ)^*.
*       substitue representatives of G/H into Coset.
*       always Coset[0]=1, which will be ignored.
*       H does not need to be sorted.
*       Coset is automatically sorted by ascending order.
*/
static void get_coset(long *Coset,long f,long *H,long h)
{    long i,x,*G;
     G=pari_calloc(sizeof(long)*f);
     set_G(G,f);
     for(i=0;x=srh_G(G,f);i++)
        {Coset[i]=x;
         set_G_H(G,f,H,h,x);}
     pari_free(G);}

/*
*       return (x,n) s.t. n=|<xH>| in G/H is maximal, where G=(Z/fZ)^*.
*/
static long srh_max_order(long *gen,long f,long *H,long h)
{    long i,y,x,x_max,max,coset,*C;
     coset=phi(f)/h;x_max=0;max=1;
     if(coset==1) goto END;
     C=pari_calloc(sizeof(long)*coset);
     get_coset(C,f,H,h);
     for(i=0;i<coset;i++)
        {x=C[i];
         y=(h==1)?order_f_x(f,x):order_H_x(H,h,f,x);
         if(y==coset) {x_max=x;max=y;break;}    /* G/H is cyclic */
         else if(max<y) {x_max=x;max=y;}}
     pari_free(C);
END: gen[0]=x_max;gen[1]=max;
     return(x_max);}

/*
*       H subset H1 subset G=(Z/fZ)^*
*       receive x s.t. |<xH1>|=n in G/H1
*       and return y s.t. |<yH>|=n in G/H, y in xH1.
*/
static long conv_min_order(long f,long *H1,long h1,long *H,long h,long x,long n)
{    long i,y;
     for(i=0;i<h1;i++)
        {y=smmlt(x,H1[i],f);
         if(order_H_x(H,h,f,y)==n) return(y);}
     pari_err(e_MISC,"failed to determine the Galois group structure\r\n");}

/*
*       H1 needs to be sorted.
*/
static void set_newH(long *H1,long f,long *H,long h,long x,long n)
{    long i,j,y;
     for(i=0;i<n;i++)
        {y=mpow(x,i,f);
         for(j=0;j<h;j++) H1[i*h+j]=smmlt(y,H[j],f);}
     mysort(H1,h*n);}

/*
*       receive an abelan group G=(q0,q1,q2,...,qr)
*       and find all subgroups H of G s.t. G/H is cyclic.
*       qr | ... q2 | q1 | q0, q=|G|=q0*q1*...*qr
*
*       When H={a1,a2,...,an}, then
*       Sub[i]:n,a1,a2,...,an
*
*       We run all the character chi of G, and get H=Ker(chi).
*       We exclude H=G. So we will have q-1 subgroups.
*       Of course, these subgroups may be overlapped, we need to
*       exclude duplications later.
*
*/
static void rep_to_ele_1(long **Sub,long n_f,long *Deg,long *Gen,long f)
{    long i,d,j,j0,q0,g0,n;
     for(n=0;n<n_f;n++)
        {d=Sub[n][0];
         for(i=1;i<=d;i++)  Sub[n][i]=mpow(Gen[0],Sub[n][i],f);}}

static void get_factor_1(long **Sub,long *G)
{    long i,i0,j,j0,q;
     q=G[0];
     i=0;
     for(i0=1;i0<q;i0++)
        {if(q%i0) continue;
         j=0;
         for(j0=0;j0<q;j0++)
            {if((i0*j0)%q==0) Sub[i][++j]=j0;}
         Sub[i][0]=j;i++;}}

static void rep_to_ele_2(long **Sub,long n_f,long *Deg,long *Gen,long f)
{    long i,d,j,j0,j1,q0,q1,n;
     q0=Deg[0];q1=Deg[1];
     for(n=0;n<n_f;n++)
        {d=Sub[n][0];
         for(i=1;i<=d;i++)
            {j=Sub[n][i];       /* j=j0*q1+j1 */
             j1=j%q1;
             j0=(j-j1)/q1;
             Sub[n][i]=smmlt(mpow(Gen[0],j0,f),mpow(Gen[1],j1,f),f);}}}

static void get_factor_2(long **Sub,long *G)
{    long i,i0,i1,j0,j,j1,q0,q1,e0,e1,n;
     q0=G[0];q1=G[1];
     e0=q0/q0;e1=q0/q1;
     i=0;
     for(i0=0;i0<q0;i0++)
        {if(i0 && q0%i0) continue;
         for(i1=0;i1<q1;i1++)
            {if(i0+i1==0) continue;
             j=0;
             for(j0=0;j0<q0;j0++)
             for(j1=0;j1<q1;j1++)
                {if((i0*j0*e0+i1*j1*e1)%q0==0) Sub[i][++j]=j0*q1+j1;}
             Sub[i][0]=j;i++;}}}

static void rep_to_ele_3(long **Sub,long n_f,long *Deg,long *Gen,long f)
{    long i,d,j,j0,j1,j2,q0,q1,q2,n,x;
     q0=Deg[0];q1=Deg[1];q2=Deg[2];
     for(n=0;n<n_f;n++)
        {d=Sub[n][0];
         for(i=1;i<=d;i++)
            {j=Sub[n][i];       /* j=j0*q1*q2+j1*q2+j2 */
             j2=j%q2;
             j1=((j-j2)/q2)%q1;
             j0=(j-j1*q2-j2)/(q1*q2);
             x=smmlt(mpow(Gen[0],j0,f),mpow(Gen[1],j1,f),f);
             Sub[n][i]=smmlt(x,mpow(Gen[2],j2,f),f);}}}

static void get_factor_3(long **Sub,long *G)
{    long i,i0,i1,i2,j0,j,j1,j2,q0,q1,q2,e0,e1,e2,n;
     q0=G[0];q1=G[1];q2=G[2];
     e0=q0/q0;e1=q0/q1;e2=q0/q2;
     i=0;
     for(i0=0;i0<q0;i0++)
        {if(i0 && q0%i0) continue;
         for(i1=0;i1<q1;i1++)
         for(i2=0;i2<q2;i2++)
            {if(i0+i1+i2==0) continue;
             j=0;
             for(j0=0;j0<q0;j0++)
             for(j1=0;j1<q1;j1++)
             for(j2=0;j2<q2;j2++)
                {if((i0*j0*e0+i1*j1*e1+i2*j2*e2)%q0==0)
                    Sub[i][++j]=j0*q1*q2+j1*q2+j2;}
             Sub[i][0]=j;i++;}}}

static void rep_to_ele_4(long **Sub,long n_f,long *Deg,long *Gen,long f)
{    long i,d,j,j0,j1,j2,j3,q0,q1,q2,q3,g0,g1,g2,g3,n,x;
     q0=Deg[0];q1=Deg[1];q2=Deg[2];q3=Deg[3];
     for(n=0;n<n_f;n++)
        {d=Sub[n][0];
         for(i=1;i<=d;i++)
            {j=Sub[n][i];       /* j=j0*q1*q2*q3+j1*q2*q3+j2*q3+j3 */
             j3=j%q3;
             j2=((j-j3)/q3)%q2;
             j1=((j-j2*q3-j3)/(q2*q3))%q1;
             j0=(j-j1*q2*q3-j2*q3-j3)/(q1*q2*q3);
             g0=mpow(Gen[0],j0,f);
             g1=mpow(Gen[1],j1,f);
             g2=mpow(Gen[2],j2,f);
             g3=mpow(Gen[3],j3,f);
             x=smmlt(g0,g1,f);x=smmlt(x,g2,f);x=smmlt(x,g3,f);
             Sub[n][i]=x;}}}

static void get_factor_4(long **Sub,long *G)
{    long i,i0,i1,i2,i3,j0,j,j1,j2,j3,q0,q1,q2,q3,e0,e1,e2,e3,n;
     q0=G[0];q1=G[1];q2=G[2];q3=G[3];
     e0=q0/q0;e1=q0/q1;e2=q0/q2;e3=q0/q3;
     i=0;
     for(i0=0;i0<q0;i0++)
        {if(i0 && q0%i0) continue;
         for(i1=0;i1<q1;i1++)
         for(i2=0;i2<q2;i2++)
         for(i3=0;i3<q3;i3++)
            {if(i0+i1+i2+i3==0) continue;
             j=0;
             for(j0=0;j0<q0;j0++)
             for(j1=0;j1<q1;j1++)
             for(j2=0;j2<q2;j2++)
             for(j3=0;j3<q3;j3++)
                {if((i0*j0*e0+i1*j1*e1+i2*j2*e2+i3*j3*e3)%q0==0)
                    Sub[i][++j]=j0*q1*q2*q3+j1*q2*q3+j2*q3+j3;}
             Sub[i][0]=j;i++;}}}

static void tran_ij(long *I,long *q,long r,long k)
{    long i;
     for(i=r-1;i>=0;i--)
        {I[i]=k%q[i];k=(k-I[i])/q[i];}}

/*
*       Q:q1,q2,...,qr  G=(q1,q2,...,qr), qr | ... q2 | q1
*       Gen:s1,s2,...,sr  |<s1>|=q1, |<s2>|=q2, ...
*       Sub[n]:d,a_1,a_2,...,a_d
*       H={a_1,a_2,...,a_d}, |H|=d, G/H:cyclic
*/
static void get_factor_r(long **Sub,long *Q)
{    long i,j,r,k1,k2,l,q,x,*I,*J,*E;
     for(q=1,r=0;Q[r];r++) q*=Q[r];     /* q=|G|, r=rank(G) */
     E=pari_calloc(sizeof(long)*r);
     I=pari_calloc(sizeof(long)*r);
     J=pari_calloc(sizeof(long)*r);
     for(i=0;i<r;i++) E[i]=Q[0]/Q[i];
     k1=0;
     for(i=1;i<q;i++)
        {tran_ij(I,Q,r,i);
         if(I[0] && Q[0]%I[0]) continue;
         k2=0;
         for(j=0;j<q;j++)
            {tran_ij(J,Q,r,j);
             x=0;
             for(l=0;l<r;l++) x+=I[l]*J[l]*E[l];
             if(x%Q[0]==0) Sub[k1][++k2]=j;}
         Sub[k1][0]=k2;k1++;}
     pari_free(J);pari_free(I);pari_free(E);}

static void rep_to_ele_r(long **Sub,long n_f,long *Q,long *Gen,long f,long r)
{    long i,j,d,n,x,*J;
     J=pari_calloc(sizeof(long)*r);
     for(n=0;n<n_f;n++)
        {d=Sub[n][0];   /* d=|H| */
         for(i=1;i<=d;i++)
            {tran_ij(J,Q,r,Sub[n][i]);
             x=1;
             for(j=0;j<r;j++) x=smmlt(x,mpow(Gen[j],J[j],f),f);
             Sub[n][i]=x;}}
     pari_free(J);}

static long cmparray(long *A1,long *A2)
{    long i,n;
     if(A1[0]!=A2[0]) return(1);
     n=A1[0];
     for(i=1;i<=n;i++) if(A1[i]!=A2[i]) return(1);
     return(0);}

/*
*       return 1 if A[j] is contained in A[0]-A[i-1].
*       otherwise return 0.
*/
static long include(long **A,long i,long j)
{    int k;
     for(k=0;k<i;k++) if(cmparray(A[k],A[j])==0) return(1);
     return(0);}

static void set_HD2(long *HD,long *S,long *H,long h,long f)
{    long i,j,d;
     d=S[0];
     for(i=0;i<d;i++) for(j=0;j<h;j++) HD[i*h+j]=smmlt(S[i+1],H[j],f);
     mysort(HD,d*h);}

static void set_CLGP(long (*A)[COL_CLGP], long n)
{    long i;
     for(i=0;i<n;i++) A[i][BND]=-1;}

static long next_x(long f,long x)
{    long y;
     while(gcd(f,++x)>1);
     return(x);}

/*
*       H subset G=(Z/fZ)^*
*       return an element of G whose order in G/H is n.
*       H must be sorted.
*/
static long srh_gen_H(long *H,long h,long f,long n)
{    long x;
     for(x=1;x<f && order_H_x(H,h,f,x)!=n;x=next_x(f,x));
     return((x>f)?-1:x);}

/*
*       HE is automatically sorted.
*/
static void HD_to_HE(long *HD,long hd,long *HE,long e)
{    long i,j,*G;
     G=pari_calloc(sizeof(long)*e);
     for(i=0;i<hd;i++) G[HD[i]%e]=1;
     for(i=j=0;i<e;i++) if(G[i]) HE[j++]=i;
     pari_free(G);}

static long find_T(long n)
{    long i;
     for(i=0;i<n;i++) if(T[i]<0) return(i);
     return(-1);}

static long find_GT(long n)
{    long i;
     for(i=0;i<n;i++) if(signe(GT[i])<0) return(i);
     return(-1);}

static long get_T(long k,long p,long d,long n)
{    long i,x,y;
     memset(C,0,sizeof(long)*(n+1));
     for(i=0;i<d;i++) {C[k+1]+=1;k=smmlt(k,p,n);}
     for(i=n-1;i>=0;i--) if(C[i+1]) break;
     C[0]=i;
     x=polmod(C,MinPol,spow(p,max_pow));
     if(x<0) y=0;
     else if(x==0) y=C[1];
     else pari_err(e_MISC,"get_T failed\r\n");
     return(y);}

static GEN get_GT(long k,GEN p,long d,long n)
{    long i,ded;GEN C,y,z;
     C=cgetg(n+2,t_POL);
     for(i=0;i<n;i++) C[i+2]=(long)utoi(0);
     for(i=0;i<d;i++) {C[k+2]=(long)addiu((GEN)C[k+2],1);k=Fp_muliuu(p,k,n);}
     for(i=n-1;i>=0;i--) if(signe((GEN)C[i+2])>0) break;
     C[0] = evaltyp(t_POL) | evallg(i+3);
     C[1] = evalsigne(1) | evallgefint(i+3);
     z=FpX_rem(C,GMinPol,PriPowMax);ded=degree(z);
     if(ded<0) y=gen_0;
     else if(ded==0) y=(GEN)z[2];
     else pari_err(e_MISC,"get_GT failed\r\n");
     return(y);}

static void set_T(long k,long p,long d,long n)
{    long i,x;
     x=T[k];
     for(i=1;i<d;i++) {k=smmlt(k,p,n);T[k]=x;}}

static void set_GT(long k,GEN p,long d,long n)
{    long i;GEN x;
     x=GT[k];
     for(i=1;i<d;i++) {k=Fp_muliuu(p,k,n);GT[k]=x;}}

/*
*       set e_{chi^i} in Z_p mod p^max_pow
*/
static void set_trace_s(long n, long p)
{    long i,k,d;
     d=order_f_x(n,p);
     for(i=0;i<n;i++) T[i]=-1;
     T[0]=d;T[1]=spow(p,max_pow)-MinPol[d];set_T(1,p,d,n);
     while((k=find_T(n))>=0)
        {T[k]=get_T(k,p,d,n);set_T(k,p,d,n);}}

static void set_trace_l(long n, GEN p)
{    long i,k,d;
     d=order_f_z(n,p);
     for(i=0;i<n;i++) GT[i]=stoi(-1);
     GT[0]=stoi(d);
     GT[1]=subii(powiu(p,max_pow),(GEN)GMinPol[d+1]);
     set_GT(1,p,d,n);
     while((k=find_GT(n))>=0)
        {GT[k]=get_GT(k,p,d,n);set_GT(k,p,d,n);}}

static void set_trace(long n, GEN p)
{    if(_flag.p) set_trace_l(n,p);
     else set_trace_s(n,itou(p));}

/*
*       return 1 if an upper bound was found, otherwise return 0.
*/
static long cyc_real_ss(long p,long f,long n,long j,long k,long pow,long el,long *H,long h,long g)
{    long i,m,z,g_el,si,x,x0,y,pn;
     CLGP[k][DEG]=n;
     CLGP[k][CND]=f;
     CLGP[k][GENK]=g;
     CLGP[k][DUP]=order_f_x(n,p);
     CLGP[k][CNJ]=j;
     CLGP[k][SUB]=(long)H;
     CLGP[k][POL]=(long)MinPol;
     pn=spow(p,pow);
     g_el=proot_u(el);z=mpow(g_el,(el-1)/f,el);
     x=1;
     for(i=0;i<n;i++)
        {si=mpow(g,i,f);x0=1;
         for(m=0;m<h;m++)
            {y=smmlt(H[m],si,f);
             x0=smmlt(x0,mpow(z,y,el)-1,el);}
         x=smmlt(x,mpow(x0,T[smmlt(i,j,n)],el),el);}
     x=mpow(x,(el-1)/pn,el);
     if(x!=1)
        {CLGP[k][BND]=pow-1;
         CLGP[k][SGN]=(pow==1)?EXACT:PROB;}
     return((x!=1)?1:0);}

static long cyc_real_sl(long p,long f,long n,long j,long k,long pow,GEN el,long *H,long h,long g)
{    int eq;long i,m,si,y,pn;GEN g_el,t,z,x,x0,el1,elf,elp;
     CLGP[k][DEG]=n;
     CLGP[k][CND]=f;
     CLGP[k][GENK]=g;
     CLGP[k][DUP]=order_f_x(n,p);
     CLGP[k][CNJ]=j;
     CLGP[k][SUB]=(long)H;
     CLGP[k][POL]=(long)GMinPol;
        /* elf=(el-1)/f, elp=(el-1)/pn, z=(g_el^elf)%el */
     pn=spow(p,pow);
     g_el=proot_i(el);el1=subiu(el,1);
     elf=diviuexact(el1,f);elp=diviuexact(el1,pn);z=Fp_pow(g_el,elf,el);
     x=utoi(1);
     /*
     *          Since double for() loop has phi(f) iterations,
     *          PARI stack may overflow.
     */
     for(i=0;i<n;i++)
        {si=mpow(g,i,f);x0=utoi(1);
         for(m=0;m<h;m++)
            {y=smmlt(H[m],si,f);
             t=subiu(Fp_powu(z,y,el),1);                /* t=(z^y)%el-1 */
             x0=Fp_mul(x0,t,el);}                       /* x0=(x0*(z^y-1))%el */
         t=Fp_powu(x0,T[smmlt(i,j,n)],el);      /* t=(x0^T[(i*j)%n])%el */
         x=Fp_mul(x,t,el);}                     /* x=(x*t)%el */
     x=Fp_pow(x,elp,el);        /* x=mpow(x,(el-1)/pn,el) */
     if((eq=equalis(x,1))==0) /* x!=1 */
        {CLGP[k][BND]=pow-1;
         CLGP[k][SGN]=(pow==1)?EXACT:PROB;}
     return(eq?0:1);}

static long cyc_real_ll(GEN p,long f,long n,long j,long k,long pow,GEN el,long *H,long h,long g)
{
  GEN g_el,z,x,pn,el1,elf,elp;
  long i,m;
  int eq;
  pari_sp av0 = avma, av;
  CLGP[k][DEG]=n;
  CLGP[k][CND]=f;
  CLGP[k][GENK]=g;
  CLGP[k][DUP]=order_f_z(n,p);
  CLGP[k][CNJ]=j;
  CLGP[k][SUB]=(long)H;
  CLGP[k][POL]=(long)GMinPol;
     /* elf=(el-1)/f, elp=(el-1)/pn, z=(g_el^elf)%el */
  pn = powiu(p,pow);
  g_el = proot_i(el);
  el1 = subiu(el,1);
  elf = diviuexact(el1,f);
  elp = diviiexact(el1,pn);
  z = Fp_pow(g_el,elf,el);
  av = avma; x = gen_1;
  for (i=0; i < n; i++)
  {
    long si = mpow(g,i,f);
    GEN t, x0 = gen_1;
    for(m=0;m<h;m++)
    {
      long y = smmlt(H[m],si,f);
      x0 = Fp_mul(x0, subiu(Fp_powu(z,y,el),1), el); /* x0=(x0*(z^y-1))%el */
    }
    t = Fp_pow(x0,GT[smmlt(i,j,n)],el);      /* t=(x0^T[(i*j)%n])%el */
    x = Fp_mul(x,t,el);                      /* x=(x*t)%el */
    x = gerepileuptoleaf(av, x);
  }
  x = Fp_pow(x,elp,el);        /* x=mpow(x,(el-1)/pn,el) */
  avma = av0;
  if (equali1(x)) return 0;
  CLGP[k][BND]=pow-1;
  CLGP[k][SGN]=(pow==1)?EXACT:PROB;
  return 1;
}

static long srh_x(long *T,long n,long x)
{    for(;x<n;x++) if(T[x]==0) break;
     return((x<n)?x:-1);}

static void pclgp_cyc_real(GEN p,long f,long *H,long h,long n,long g)
{    long i,j,x,y,d,pow,n_el,n_conj,n_done,*C,*T;GEN el,fpn;
     d=order_f_z(n,p);n_conj=phi(n)/d;n_done=0;
     T=pari_calloc(sizeof(long)*n);
     C=pari_calloc(sizeof(long)*n_conj);
     for(i=0,x=1;x>=0;x=srh_x(T,n,x))
        {if(gcd(x,n)==1) C[i++]=x;
         for(j=0,y=x;j<d;j++) T[y=Fp_muliuu(p,y,n)]=1;}
     for(pow=1;pow<=max_pow;pow++)
        {fpn=muliu(powiu(p,pow),f);el=addiu(fpn,1); /* fpn=p^pow*f, el=fpn+1 */
         for(n_el=0;n_el<NUM_EL;el=addii(el,fpn))       /* el+=fpn */
            {if(isprime(el)==0) continue;
             n_el++;
             for(i=0;i<n_conj;i++)
                {if(CLGP[ConjPos+i][BND]>=0) continue;
                 if(_flag.p)                    /* p^max_pow is not 1-word */
                   x=cyc_real_ll(p,f,n,C[i],ConjPos+i,pow,el,H,h,g);
                 else if(lgefint(el)>3)         /* el is not 1-word */
                   x=cyc_real_sl(itou(p),f,n,C[i],ConjPos+i,pow,el,H,h,g);
                 else                           /* el is 1-word */
                   x=cyc_real_ss(itou(p),f,n,C[i],ConjPos+i,pow,itou(el),H,h,g);
                 n_done+=x;
                 if(n_done==n_conj) goto END;}}}
END: ConjPos+=n_conj;
     pari_free(C);pari_free(T);}

/*
*       aH=g^iH ==> chi(a)=zeta_n^(-i)
*       Chi[g^iH]=i
*/
static void set_chi(long *Chi,long *H,long h,long f,long n,long g)
{    long i,j,x;
     for(i=0;i<f;i++) Chi[i]=-1;
     for(i=0;i<n;i++)
        {x=mpow(g,i,f);
         for(j=0;j<h;j++) Chi[smmlt(x,H[j],f)]=i;}}

/*
*       f<2^32 && p^max_pow<2^64
*/
static long set_ber_ss(long *B,long f,long d,long j)
{    long i;
     for(i=1;i<f;i++) if(Chi[i]>=0) B[(Chi[i]*j)%d+1]+=i;
     for(i=d-1;i>=0;i--) if(B[i+1]) break;
     return(B[0]=i);}

/*
*       f<2^32 && p^max_pow>2^64
*/
static GEN set_ber_sl(long f,long d,long j)
{    long i,deg,*B;GEN z;
     B=pari_calloc(sizeof(long)*(d+1));
     deg=set_ber_ss(B,f,d,j);
     z=cgetg(deg+3,t_POL);
     for(i=0;i<=deg;i++) z[i+2]=(long)utoi(B[i+1]);
     z[1] = evalsigne(1) | evallgefint(deg+3);
     pari_free(B);
     return(z);}

/*
*       f>2^32 && p^max_pow>2^64
*/
static GEN set_ber_ll(long f,long d,long j)
{
  pari_sp av = avma;
  long i;
  GEN z = cgetg(d+2,t_POL);
  z[1] = evalsigne(1) | evalvarn(0);
  for (i=0; i<d; i++) gel(z,i+2) = gen_0;
  for (i=1; i<f; i++)
    if (Chi[i] >= 0)
    {
      long n = (Chi[i]*j)%d + 2;
      gel(z,n) = addiu(gel(z,n), i);
      if (gc_needed(av,1))
      {
        if (DEBUGMEM>1) pari_warn(warnmem,"set_ber: i = %ld/%ld", i,f);
        z = gerepilecopy(av, z);
      }
    }
  return gerepilecopy(av, normalizepol(z));
}

/*
*       B=B[1]+B[2]*zeta_d+...+B[n+1]*zeta_d^n, n=B[0]
*       conj(B)=B[1]+B[2]*zeta_d^p+...+B[n+1]*zeta_d^(n*p)
*/
static void conj_ber(long *B,long d,long p,long pn)
{    long i,*B2;
     B2=pari_calloc(sizeof(long)*(d+1));
     for(i=0;i<=B[0];i++) B2[(i*p)%d+1]=B[i+1];
     for(i=d-1;i>=0;i--) if(B2[i+1]) break;
     B2[0]=i;
     polmod(B2,MinPol,pn);
     memcpy(B,B2,sizeof(long)*(d+1));
     pari_free(B2);}

static GEN conj_ber_l(GEN B,long d,GEN p,GEN pn)
{    long i,dB;GEN z;
     z=cgetg(d+2,t_POL);
     for(i=0;i<d;i++) z[i+2]=(long)gen_0;
     dB=degree(B);
     for(i=0;i<=dB;i++) z[Fp_muliuu(p,i,d)+2]=B[i+2];
     for(i=d-1;i>=0;i--) if(signe((GEN)z[i+2])) break;
     z[0] = evaltyp(t_POL) | evallg(i+3);
     z[1] = evalsigne(1) | evallgefint(i+3);
     z=FpX_rem(z,GMinPol,pn);
     return(z);}

static void norm_ber(long *X,long *B,long d,long p,long pow)
{    long i,pn,e;
     e=order_f_x(d,p);pn=spow(p,pow);
     memcpy(X,B,sizeof(long)*(d+1));
     for(i=1;i<e;i++)
        {conj_ber(B,d,p,pn);polmlt(X,X,B,pn);polmod(X,MinPol,pn);}}

static GEN
norm_ber_l(GEN B, long d, GEN p, long pow)
{
  long i, e = order_f_z(d,p);
  GEN X = B, pn = powiu(p,pow);
  long vN = Z_pval(ZpX_reduced_resultant(GMinPol, B, p, pn), p);
  for (i=1; i<e; i++)
  {
    B = conj_ber_l(B, d, p, pn);
    X = FpX_mul(X, B, pn);
    X = FpX_rem(X, GMinPol, pn);
  }
  if ((degpol(X) < 0 && vN < pow) || degpol(X) == 0 && vN != Z_pval(gel(X,2),p))
    pari_err_BUG("norm_ber_l");
  return X;
}

/*
*       return 1 if an upper bound was found, otherwise return 0.
*       set chi-part to be (1) if chi is Teichmuller character.
*       B_{1,omega^(-1)} is not p-adic integer.
*/
static long cyc_imag_s(long p,long f,long n,long j,long k,long pow,long g,long *H)
{    long i,h,m,z,g_el,si,x,x0,y,pn,d,exp_f,*B,*X;
     /* pari_printf("cyc_imag_s:%d %d %d %d %d %d\r\n",p,f,n,d,k,pow); */
     d=order_f_x(n,p);
     CLGP[k][DEG]=n;
     CLGP[k][CND]=f;
     CLGP[k][GENK]=g;
     CLGP[k][DUP]=d;
     CLGP[k][CNJ]=j;
     CLGP[k][SUB]=(long)H;
     CLGP[k][POL]=(long)MinPol;
     if(f==p && n==p-1)
        {long y,z;
         y=mneg(MinPol[1],p);z=smmlt(Chi[g],j,n);z=mpow(y,z,p);z=minv(z,p);
         if(g%p==z) {x=0;goto END;}}
     B=pari_calloc(sizeof(long)*(n+1));
     X=pari_calloc(sizeof(long)*2*n);
     pn=spow(p,pow);
     set_ber_ss(B,f,n,j);polmod(B,MinPol,pn);
     if(f%p==0)
       {for(i=0;i<=B[0];i++)
           {if(B[i+1]%p==0) B[i+1]/=p;
            else pari_err(e_MISC,"failed to set Bernoulli number.");}
        pow--;}
     if(B[0]<0) {pari_free(X);pari_free(B);return(0);}  /* B=0 (mod p^pow) */
     norm_ber(X,B,n,p,pow);     /* take norm even if B is a constant */
     x=X[0];y=X[1];
     pari_free(X);pari_free(B);
     if(x>0) pari_err(e_MISC,"faild to compute norm of Bernoulli number.\r\n");
     else if(x<0) return(0);
     x=expnt(y,p);
     if(x%d)
        pari_err(e_MISC,"something wrong in computing Bernoulli number.\r\n");
     else
        x/=d;
     if(x>=pow) return(0);
END: CLGP[k][BND]=x;
     CLGP[k][SGN]=EXACT;
     return(1);}

/*
*       If p is large, then Teichmuller never appear and p does not divide f.
*       But we add a code for Teichmuller and f%p==0 to test a program.
*/
static long cyc_imag_l(GEN p,long f,long n,long j,long k,long pow,long g,long *H)
{    long i,h,m,z,x,d,deg,exp_f;GEN y,pn,B,X;
     /* pari_printf("cyc_imag_l:%d %d %d %d %d %d\r\n",p,f,n,d,k,pow); */
     d=order_f_z(n,p);
     CLGP[k][DEG]=n;
     CLGP[k][CND]=f;
     CLGP[k][GENK]=g;
     CLGP[k][DUP]=d;
     CLGP[k][CNJ]=j;
     CLGP[k][SUB]=(long)H;
     CLGP[k][POL]=(long)GMinPol;
     if(equalis(p,f)==1 && equalis(p,n+1)==1)   /* may be Teichmuller */
        {GEN y,z;
         y=Fp_neg((GEN)GMinPol[2],p);z=Fp_powu(y,smmlt(Chi[g],j,n),p);
         z=Fp_inv(z,p);
         if(equalis(z,umodui(g,p))==1) {x=0;goto END;}}
     pn=powiu(p,pow);
     B=_flag.f?set_ber_ll(f,n,j):set_ber_sl(f,n,j);
     B=FpX_rem(B,GMinPol,pn);
     if(dvdui(f,p))     /* same as umodui(f,p)==0 */
        {deg=degree(B);
         for(i=0;i<=deg;i++)
            {if(dvdii((GEN)B[i+2],p)==1) B[i+2]=(long)diviiexact((GEN)B[i+2],p);
             else pari_err(e_MISC,"failed to set Bernoulli number.");}
         pow--;}
     if(degree(B)<0) return(0);         /* B=0 (mod p^pow) */
     X=norm_ber_l(B,n,p,pow);   /* take norm even if B is a constant */
     deg=degree(X);y=(GEN)X[2];
     if(deg>0) pari_err(e_MISC,"faild to compute norm of Bernoulli number.\r\n");
     else if(deg<0) return(0);
     x=expnt_l(y,p);
     if(x%d)
        pari_err(e_MISC,"something wrong in computing Bernoulli number.\r\n");
     else
        x/=d;
     if(x>=pow) return(0);
END: CLGP[k][BND]=x;
     CLGP[k][SGN]=EXACT;
     return(1);}

/*
*       handle representatives of all injective characters.
*       d=[Q_p(zeta_n):Q_p]
*/
pclgp_cyc_imag(GEN p,long f,long *H,long h,long n,long g)
{    long i,j,d,pow,x,y,n_conj,n_done,*C,*T;
     d=order_f_z(n,p);n_conj=phi(n)/d;n_done=0;
     Chi=pari_calloc(sizeof(long)*f);
     T=pari_calloc(sizeof(long)*n);
     C=pari_calloc(sizeof(long)*n_conj);
     set_chi(Chi,H,h,f,n,g);
     for(i=0,x=1;x>=0;x=srh_x(T,n,x))
        {if(gcd(x,n)==1) C[i++]=x;
         for(j=0,y=x;j<d;j++) T[y=Fp_muliuu(p,y,n)]=1;}
     for(pow=start_pow;pow<=max_pow;pow++)
        {for(i=0;i<n_conj;i++)
            {if(CLGP[ConjPos+i][BND]>=0) continue;
             if(_flag.p)
                x=cyc_imag_l(p,f,n,C[i],ConjPos+i,pow,g,H);
             else
                x=cyc_imag_s(itou(p),f,n,C[i],ConjPos+i,pow,g,H);
             n_done+=x;
             if(n_done==n_conj) goto END;}}
END: ConjPos+=n_conj;
     /* pari_printf("%d/%d\r\n",ConjPos,NumConj); */
     pari_free(C);pari_free(T);pari_free(Chi);}

/*
*       H ¢¾ G=(Z/fZ)^*, F<-->H, deg(F)=n, G/H=<g>, s=0,1<-->F:imag,real
*       d=[Q_p(¦Æ_n):Q_p]
*/
pclgp_cyc(GEN p,long f,long *H,long h,long n,long g,long s)
{    long i,d;
     d=order_f_z(n,p);
     if(_flag.p==0)
        {T=pari_calloc(sizeof(long)*n);
         C=pari_calloc(sizeof(long)*(n+1));}
     else
         GT=pari_calloc(sizeof(GEN)*n);
     set_trace(n,p);
     if(s) pclgp_cyc_real(p,f,H,h,n,g);
     else pclgp_cyc_imag(p,f,H,h,n,g);
     if(_flag.p==0) {pari_free(C);pari_free(T);}
     else pari_free(GT);}

static GEN ary2pol(long *C,GEN p)
{    long i,d,pp;GEN z;
     if(_flag.p) d=degree((GEN)C);
     else {d=C[0];pp=itou(p);}
     z=cgetg(d+3,t_POL);
     z[1]=evalsigne(1) | evallgefint(d+3);
     if(_flag.p)
        for(i=0;i<=d;i++) z[i+2]=(long)Fp_red((GEN)C[i+2],p);
     else
        for(i=0;i<=d;i++) z[i+2]=(long)utoi(C[i+1]%pp);
     return(z);}

static GEN ary2vec(long *C,long n)
{    int i;GEN z;
     z=cgetg(n+1,t_VECSMALL);
     for(i=0;i<n;i++) z[i+1]=C[i];
     /*
     for(i=0;i<n;i++) z[i+1]=(long)utoi(C[i]);
     */
     return(z);}

static GEN CLGP_to_GEN(long (*A)[COL_CLGP], GEN p)
{    long i,j,n;GEN y,z;
     n=NumConj;
     z=cgetg(n+2,t_VEC);
     for(i=0;i<=n;i++) z[i+1]=(long)cgetg(COL_CLGP+1,t_VEC);
         y=(GEN)z[1];
         y[1]=(long)p;
         y[2]=(long)utoi(DegF);
         y[3]=(long)utoi(CondF);
         y[4]=(long)ary2vec(Deg,RankF+1);
         y[5]=(long)ary2vec(Gen,RankF+1);
         y[6]=(long)utoi(NumCycFld);
         y[7]=(long)utoi(NumConj);
         y[8]=(long)ary2vec(HF,phi(CondF)/DegF);
         y[9]=(long)NULL;
     for(i=0;i<n;i++)
        {y=(GEN)z[i+2];
         y[DEG+1]=(long)utoi(A[i][DEG]);
         y[CND+1]=(long)utoi(A[i][CND]);
         y[GENK+1]=(long)utoi(A[i][GENK]);
         y[DUP+1]=(long)utoi(A[i][DUP]);
         y[CNJ+1]=(long)utoi(A[i][CNJ]);
         y[BND+1]=(long)stoi(A[i][BND]);
         y[SGN+1]=(long)utoi(A[i][SGN]);
         y[SUB+1]=(long)ary2vec((long *)A[i][SUB],phi(A[i][CND])/A[i][DEG]);
         y[POL+1]=(long)ary2pol((long *)A[i][POL],p);}
     return(z);}

/*
*       The computation is fast when p^n and el=1+k*f*p^n are less than 2^64
*       for start_pow <= n <= max_pow.
*       If f>2^32, then the computation does not stop in a resonable time.
*       Hence we assume f<2^32 and set max_pow so that the above conditions
*       are probably satisfied.
*       We believe max_pow>=3 is enough when f%p=0 and max_pow>=2 is
*       enough for other case because we expect that p^2 does not divide
*       |A_{K,psi}| for a large p.
*       Of course, max_pow should be setted according as p and f.
*       This is a task in future.
*/
static void set_p_f(GEN p, ulong f)
{    ulong bit;
     bit=(sizeof(long)<<2);
     if(equalis(p,3)) {start_pow=5;max_pow=20;}
     else if(equalis(p,5)) {start_pow=5;max_pow=13;}
     else if(equalis(p,7)) {start_pow=5;max_pow=11;}
     else if(equalis(p,11)) {start_pow=5;max_pow=9;}
     else if(equalis(p,13)) {start_pow=5;max_pow=8;}
     else if(cmpis(p,400)<0) {start_pow=5;max_pow=7;}
     else if(cmpis(p,5000)<0) {start_pow=3;max_pow=5;}
     else if(cmpis(p,50000)<0) {start_pow=2;max_pow=4;}
     else if(cmpis(p,2000000)<0) {start_pow=2;max_pow=3;}
     else {start_pow=2;max_pow=2;}
     if(dvdui(f,p) && max_pow==2) max_pow++;
     PriPowMax=powiu(p,max_pow);
     _flag.p=(lgefint(PriPowMax)>3)?1:0;        /* use set_minpol_l() if 1 */
     _flag.f=(f<(1L<<bit))?0:1;
     /* _flag.p=1;_flag.f=0; */}

/*
*       This is a debugging routine for pr_clgp()
*/
static void pr_CLGP(long (*A)[COL_CLGP],long n,long p)
{    long i,j,d,flag_first,pow,flag_exact,flag_done,flag_group;
     flag_exact=flag_group=1;pow=0;
     for(i=0;i<NumConj;i++)
        {if(CLGP[i][BND]<0) {flag_done=0;break;}
         else flag_done=1;
         if(CLGP[i][SGN]==PROB) flag_exact=0;
         if(CLGP[i][BND]>1) flag_group=0;
         pow+=CLGP[i][BND];}

     flag_first=1;
     if(flag_done==0)
        pari_err(e_MISC,"This is a very interesting example.\r\nWe could not find an upper bound of the class number.\r\n");
     /*
     *  A[i][BND]=0
     */
     else if(pow==0)
         pari_printf("%d-part of class group is (1)\r\n",p);
     /*
     *  A[i][BND]=0,1
     */
     else if(flag_group==1)
        {pari_printf("%d-part of the class group is %s ",
                p,flag_exact?"exactly":"probably");
         for(i=0;i<n;i++)
            {if(A[i][BND]==0) continue;
             d=A[i][DUP];
             for(j=0;j<d;j++)
                {if(flag_first) {pari_printf("(");flag_first=0;}
                 else pari_printf(",");
                 pari_printf("%d",p);}}
         pari_printf(")\r\n");}
     /*
     *  A[i][BND]=0,1,2,...
     */
     else
        {pow=0;
         for(i=0;i<n;i++) if(A[i][BND]) pow+=A[i][DUP]*A[i][BND];
         pari_printf("%d-part of the class number is %s %d^%d\r\n",
                p,flag_exact?"exactly":"probably",p,pow);}}

static long K_is_real(GEN y)
{    long n,e,h;
     n=itos(gel(y,DEG+1));
     e=itos(gel(y,CND+1));
     h=phi(e)/n;
     return(((long)gmael(y,SUB+1,h)==e-1)?1:0);}

static long K_is_imag(GEN y)
{    long n,e,h;
     n=itos(gel(y,DEG+1));
     e=itos(gel(y,CND+1));
     h=phi(e)/n;
     return(((long)gmael(y,SUB+1,h)!=e-1)?1:0);}

/*
*       flag=0 ==> output plus part
*       flag=1 ==> output minus part
*/
void _pr_clgp(GEN z,long flag)
{    long i,j,d,n_conj,f_first,pow,f_exact,f_done,f_group;GEN p;
     pari_printf("%s",flag?"minus part: ":"plus part: ");pari_flush();
     p=gmael(z,1,1);n_conj=lg(z)-2;
     f_exact=f_group=f_done=1;pow=0;
     for(i=0;i<n_conj;i++)
        {if((flag==0 && K_is_imag(gel(z,i+2)))||
            (flag==1 && K_is_real(gel(z,i+2)))) continue;
         if(itos(gmael(z,i+2,BND+1))<0) {f_done=0;break;}
         if(itos(gmael(z,i+2,SGN+1))==PROB) f_exact=0;
         if(itos(gmael(z,i+2,BND+1))>1) f_group=0;
         pow+=itos(gmael(z,i+2,BND+1));}

     f_first=1;
     if(f_done==0)
        pari_err(e_MISC,"This is a very interesting example. We could not find an upper bound of the class number.\r\n");
     /*
     *  A[i][BND]=0
     */
     else if(pow==0)
         pari_printf("%Pd-part of class group is (1)\r\n",p);
     /*
     *  A[i][BND]=0,1
     */
     else if(f_group==1)
        {pari_printf("%Pd-part of the class group is %s ",
                p,f_exact?"exactly":"probably");
         for(i=0;i<n_conj;i++)
            {if((flag==0 && K_is_imag(gel(z,i+2)))||
                (flag==1 && K_is_real(gel(z,i+2)))) continue;
             if(itos(gmael(z,i+2,BND+1))==0) continue;
             d=itos(gmael(z,i+2,DUP+1));
             for(j=0;j<d;j++)
                {if(f_first) {pari_printf("(");f_first=0;}
                 else pari_printf(",");
                 pari_printf("%Pd",p);}}
         pari_printf(")\r\n");}
     /*
     *  A[i][BND]=0,1,2,...
     */
     else
        {pow=0;
         for(i=0;i<n_conj;i++)
            {if((flag==0 && K_is_imag(gel(z,i+2)))||
                (flag==1 && K_is_real(gel(z,i+2)))) continue;
             if(itos(gmael(z,i+2,BND+1)))
               pow+=itos(gmael(z,i+2,DUP+1))*itos(gmael(z,i+2,BND+1));}
         pari_printf("%Pd-part of the class number is %s %Pd^%d\r\n",
                p,f_exact?"exactly":"probably",p,pow);}}

void pr_clgp(GEN z)
{    long deg,cond,n_K,n_conj,*gr,h,s;
     if(z==NULL) {pari_printf("F=Q\r\n");return;}
     deg=itos(gmael(z,1,2));
     cond=itos(gmael(z,1,3));
     gr=gmael(z,1,4)+1;
     n_K=itos(gmael(z,1,6));
     n_conj=itos(gmael(z,1,7));
     h=phi(cond)/deg;
     s=((long)gmael3(z,1,8,h)==(cond-1));
     pari_printf("F is %s abelian field, deg(F)=%ld, cond(F)=",
                s?"a real":"an imaginary",deg);
     factorization(cond);
     pari_printf(", G(F/Q)=");pr_group(gr);
     pari_printf("F has %ld cyclic subfield%s except for Q.\r\n",
                     n_K,n_K>1?"s":"");
     pari_printf("A(F) is decomposed into %ld direct factors.\r\n",n_conj);
     _pr_clgp(z,0);_pr_clgp(z,1);}

static void check_sub(long **S,long n)
{    int i,j;
     for(i=0;i<n;i++) for(j=i+1;j<n;j++)
     if(cmparray(S[i],S[j])==0) pari_printf("S[%ld]=S[%ld]\r\n",i,j);}

GEN pclgp1(GEN p, long f, long *H0, long flag)
{    long i,j,n,x,y,d,s,e,n_f,n_g,q,h,hF,h1,h2,hd,he,gen;
     long *H1,*H2,**HD,**HE,**Sub,gen2[2],**MinPols;GEN z;GEN *GMinPols;
     if(equalis(p,2) || isprime(p)==0)
        pari_err(e_MISC,"p=%Pd is not odd prime\r\n",p);
     set_p_f(p,f);
     G=pari_calloc(sizeof(long)*f);
     OrderG=set_G(G,f);
     for(h=0;H0[h];h++);
     OrderH=h;
     H=pari_calloc(sizeof(long)*h);memcpy(H,H0,sizeof(long)*h);
     if(OrderG==OrderH)
        {if(flag&1) pari_printf("F=Q\r\n");
         z=NULL;goto END;}
     DegF=OrderG/OrderH;
     if(dvdsi(DegF,p)) pari_err(e_MISC,"p=%Pd divides [F:Q]=%ld\r\n",p,DegF);
     s=srh_1(H,h,f);
     if(flag&1)
        {pari_printf("F is %s abelian field, deg(F)=%ld, ",
                        s?"a real":"an imaginary",DegF);
         pari_flush();}
     f=CondF=cond_f_H(G,f,H,h);                 /* new f */
     hF=phi(CondF)/DegF;                        /* new h */
     HF=pari_calloc(sizeof(long)*hF);
     HD_to_HE(H,h,HF,CondF);                    /* save H to HF */
     h=OrderH=hF;
     if(flag&1)
        {pari_printf("cond(F)=");
         factorization(CondF);
         pari_printf(", ");pari_flush();}

     /*
     *          Now we work with new f,G,h,H
     */
     pari_free(H);pari_free(G);
     G=pari_calloc(sizeof(long)*f);
     H=pari_calloc(sizeof(long)*h);
     OrderG=set_G(G,f);
     memcpy(H,HF,sizeof(long)*h);

     Gen=pari_calloc(sizeof(long)*30);
     Deg=pari_calloc(sizeof(long)*30);

     /*
     *          group structure and generators
     *          G/H=<a1><a2>...<ar>, q1=|<a1>|, q2=|<a2>|,...
     *          qr | ... q2 | q1
     */
     h1=h;H1=pari_calloc(sizeof(long)*h1);memcpy(H1,H,sizeof(long)*h);
     for(RankF=0;srh_max_order(gen2,f,H1,h1);RankF++)
        {x=gen2[0];n=gen2[1];
         x=conv_min_order(f,H1,h1,H,h,x,n);
         Gen[RankF]=x;
         Deg[RankF]=n;
         h2=h1*n;H2=pari_calloc(sizeof(long)*h2);
         set_newH(H2,f,H1,h1,x,n);
         pari_free(H1);H1=H2;h1=h2;}
     pari_free(H1);
     Gen[RankF]=Deg[RankF]=0;
     if(flag&1) {pari_printf("G(F/Q)=");pr_group(Deg);}

     /*
     *          find all H1 s.t. H subset H1 subset G, G/H1:cyclic
     *          as kernel of characters of G/H.
     *          H1=G is excluded.
     */
     q=Deg[0];n_g=sigma(Deg[0]);
     for(i=1;i<RankF;i++) {q*=Deg[i];n_g*=Deg[i];}
     n_g--;
     Sub=pari_calloc(sizeof(long *)*n_g);
     for(i=0;i<n_g;i++) Sub[i]=pari_calloc(sizeof(long)*(q+1));
     if(RankF==1)
        get_factor_1(Sub,Deg);
     else if(RankF==2)
        get_factor_2(Sub,Deg);
     else if(RankF==3)
        get_factor_3(Sub,Deg);
     /*
     else if(RankF==4)
        get_factor_4(Sub,Deg);
     */
     else
        get_factor_r(Sub,Deg);

     /*
     *          exclude duplications
     */
     n_f=0;
     for(j=0;j<n_g;j++)
        {if(include(Sub,n_f,j)) continue;
         memmove(Sub[n_f++],Sub[j],sizeof(long)*(Sub[j][0]+1));}
     if(flag&1)
        pari_printf("F has %ld cyclic subfield%s except for Q.\r\n",
                        n_f,n_f>1?"s":"");
     /* check_sub(Sub,n_f); */

     NumCycFld=n_f;NumConj=0;
     for(i=0;i<n_f;i++)
        {d=DegF/Sub[i][0];NumConj+=phi(d)/order_f_z(d,p);}
     if(flag&1)
        pari_printf("A(F) is decomposed into %ld direct factors.\r\n",NumConj);

     /*
     *          from elt. rep. to element
     */
     if(RankF==1)
        rep_to_ele_1(Sub,n_f,Deg,Gen,f);
     else if(RankF==2)
        rep_to_ele_2(Sub,n_f,Deg,Gen,f);
     else if(RankF==3)
        rep_to_ele_3(Sub,n_f,Deg,Gen,f);
     /*
     else if(RankF==4)
        rep_to_ele_4(Sub,n_f,Deg,Gen,f);
     */
     else
        rep_to_ele_r(Sub,n_f,Deg,Gen,f,RankF);
     HD=pari_calloc(sizeof(long *)*n_f);
     HE=pari_calloc(sizeof(long *)*n_f);
     if(_flag.p)
        GMinPols=pari_calloc(sizeof(GEN)*n_f);
     else
        MinPols=pari_calloc(sizeof(long *)*n_f);
     /*
     *          set a minimal polynomial of zeta_d over Q_p, where d=[K:Q].
     */
     for(i=0;i<n_f;i++)
        {HD[i]=pari_calloc(sizeof(long)*Sub[i][0]*OrderH);
         set_HD2(HD[i],Sub[i],H,OrderH,f);
         d=DegF/Sub[i][0];
         if(_flag.p)
           {GMinPols[i]=set_minpol_l(d,p,max_pow);}
         else
           {MinPols[i]=pari_calloc(sizeof(long)*(d+2));
            set_minpol_s(MinPols[i],d,itou(p),max_pow);}}
     CLGP=pari_calloc(sizeof(long)*COL_CLGP*NumConj);
     set_CLGP(CLGP,NumConj);

     /*
     *          find conductor e of cyclic subfield K and set
     *          the subgroup HE of (Z/eZ)^* corresponding to K.
     */
     ConjPos=0;
     for(i=0;i<n_f;i++)
        {hd=Sub[i][0]*OrderH;
         if(_flag.p==0) MinPol=MinPols[i];
         else GMinPol=GMinPols[i];
         d=DegF/Sub[i][0];e=cond_f_H(G,f,HD[i],hd);
         he=phi(e)/d;
         HE[i]=pari_calloc(sizeof(long)*he);
         HD_to_HE(HD[i],hd,HE[i],e);
         y=srh_1(HE[i],he,e);
         if((gen=srh_gen_H(HE[i],he,e,d))<0)
                pari_err(e_MISC,"failed to find a generator\r\n");
         if(flag&2)
            pari_printf("  handling %s cyclic subfield K, deg(K)=%ld, cond(K)=%ld\r\n",
                        y?"a real":"an imaginary",d,e);
         pclgp_cyc(p,e,HE[i],he,d,gen,y);}
     /* pr_CLGP(CLGP,NumConj,p); */
     z=CLGP_to_GEN(CLGP,p);

     pari_free(CLGP);
     if(_flag.p)
        {/* for(i=0;i<n_f;i++) pari_free(GMinPols[i]); */
         pari_free(GMinPols);}
     else
        {for(i=0;i<n_f;i++) pari_free(MinPols[i]);
         pari_free(MinPols);}
     for(i=0;i<n_f;i++) pari_free(HE[i]);
     pari_free(HE);
     for(i=0;i<n_f;i++) pari_free(HD[i]);
     pari_free(HD);
     for(i=0;i<n_g;i++) pari_free(Sub[i]);
     pari_free(Sub);
     pari_free(Deg);pari_free(Gen);pari_free(HF);
END :pari_free(H);pari_free(G);return(z);}

GEN pclgp0(GEN p, long f, long *A,long flag)
{    long i;GEN z;
     for(i=0;A[i];i++)
        if(gcd(f,A[i])>1) pari_err(e_MISC,"gcd(%ld,%ld)>1\r\n",f,A[i]);
     set_H(f,A);
     z=pclgp1(p,f,H0,flag);
     pari_free(H0);return(z);}

#if 0
/*
*       z is a t_VEC with t_PADIC coefficients
*/
static long scan_prec(GEN z)
{    long i,d,prec,prec_new;
     d=degree(z);prec=0;
     for(i=0;i<=d;i++)
        {prec_new=precp((GEN)z[i+2]);
         if(prec<prec_new) prec=prec_new;}
     return(prec);}

static GEN PADIC_to_INTMOD(GEN x,long prec)
{    GEN p,pn,y,z;long i,lx,lpn;
     p=(GEN)x[2];pn=powiu(p,prec);lpn=lgefint(pn)-2;
     x=padic_to_Q(x);lx=lgefint(x)-2;
     z=cgetg(3,t_INTMOD);
     z[1]=(long)cgeti(lpn+2);
     z[2]=(long)cgeti(lpn+2);

     y=(GEN)z[1];
     y[1]=lx?(evalsigne(1)|evallgefint(lx+2)):(evalsigne(0)|evallgefint(lx+2));
     for(i=0;i<lx;i++) y[i+2]=x[i+2];

     y=(GEN)z[2];
     y[1]=evalsigne(1)|evallgefint(lpn+2);
     for(i=0;i<lpn;i++) y[i+2]=pn[i+2];}

INLINE GEN
cgetg(long x, long y)
{
  GEN z = new_chunk((size_t)x);
  z[0] = evaltyp(y) | evallg(x);
  return z;
}
INLINE GEN
cgeti(long x)
{
  GEN z = new_chunk((size_t)x);
  z[0] = evaltyp(t_INT) | evallg(x);
  return z;
}
#endif

GEN
pclgpsubcyclo(GEN p, GEN f, GEN H, long flag)
{
  if (typ(H) != t_VECSMALL) H = gtovecsmall(H);
  H = vecsmall_append(H, 0);
  return pclgp0(p, itos(f), H+1, flag);
}
