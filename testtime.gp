sig=[-3,-2,-1,0,1,2,3,-1/2,1/4,1/2,3/4,3/2];
imv=vector(11,i,10^(i-1));im=concat(concat(0,imv),-imv);
w=vecsort(apply(abs,im),,1);im=vector(#im,i,im[w[i]]);
vs=[];for(i=1,#im,b=im[i];for(j=1,#sig,a=sig[j];vs=concat(vs,a+I*b)));
vcond=[0,1,-4,5,-8,12,101,-103,120,1001];
\p134
read("RES3");
\p115
tst(algo)=my(f,s,t1,t2,res,err);for(ic=1,#vcond,f=vcond[ic];for(i=1,#vs,s=vs[i];if((f==0||f==1)&&s==1,next());t1=getwalltime();res=lfunlarge(f,s,algo);t2=getwalltime();ret=RES[ic][i];if(!ret,if(res,print([f,s],": ",t2-t1,"error"),print([f,s],": ",t2-t1," -oo")),err=exponent((res-ret)/ret);print([f,s],": ",t2-t1," ",if(err==-oo,0,err+384)))));

isok(res,ret)=return(if(!ret,exponent(res),if(res==ret,-oo,exponent(res-ret)-exponent(ret))));

test(ic,is,algo)=my(f=vcond[ic],s=vs[is],A,t1,t,er);t1=getwalltime();A=alarm(30,iferr(lfunlarge(f,s,algo),E,E));t=getwalltime()-t1;if(type(A)=="t_ERROR",return(oo),er=isok(A,RES[ic][is]);if(er>-378,return(10^6+er),return(t)));

isinvec(V,a)=for(i=1,#V,if(V[i]==a,return(i)));0;

/* EM,ZFAB,RSAB,ZFNAB,LF,RSST */
testall(ic,is,algs=[0,1,2,3,4,5])=
{
  my(r0=oo,r1=oo,r2=oo,r3=oo,r4=oo,r5=oo);
  if(isinvec(algs,0),r0=test(ic,is,"EM"));
  if(isinvec(algs,1),r1=test(ic,is,"ZFAB"));
  if(isinvec(algs,2),r2=test(ic,is,"RSAB"));
  if(isinvec(algs,3),r3=test(ic,is,"ZFNAB"));
  if(isinvec(algs,4),r4=test(ic,is,"LF"));
  if(isinvec(algs,5),r5=test(ic,is,"RSST"));
  [r0,r1,r2,r3,r4,r5];
}

/* Conclusion: at 115D
   for f = 0 or 1:
   |im(s)|<350: LF (200 at 38D, 450 at 346D);
   |im(s)|<4*10^5: EM (2*10^4 at 38D, 4*10^6 at 346D);
   |im(s)|>4*10^5: RS for f = 0, RSST for f = 1.
   for f = -4: */
