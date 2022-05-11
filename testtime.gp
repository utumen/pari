sig=[-3,-2,-1,0,1,2,3,-1/2,1/4,1/2,3/4,3/2];
imv=vector(11,i,10^(i-1));im=concat(concat(0,imv),-imv);
w=vecsort(apply(abs,im),,1);im=vector(#im,i,im[w[i]]);
vs=[];for(i=1,#im,b=im[i];for(j=1,#sig,a=sig[j];vs=concat(vs,a+I*b)));
vcond=[0,1,-4,5,-8,12,101,-103,120,1001,1009,-10007];
\p115
tst(algo)=for(ic=1,#vcond,f=vcond[ic];for(i=1,#vs,s=vs[i];if((f==0||f==1)&&s==1,next());t1=getwalltime();lfunlarge(f,s,algo);t2=getwalltime();print([f,s],": ",t2-t1)));
