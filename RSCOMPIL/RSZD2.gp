build_n0_r0(s,md:small)=my(r0=sqrt(s*md/(2*Pi*I)));[floor(real(r0)-imag(r0)),r0];
double_exp_residue_pos_h0(sel,k:small)=
{ my([n0,r0,al,eps,h]=sel,t=(n0+k-r0)/(al*eps));asinh(t)/h; }
phi_hat(x)=
{ my(y=if(imag(x)>0,+1/(1-exp(-2*Pi*I*x)),-1/(1-exp(2*Pi*I*x))));y; }
phi_hat_h0(sel,m:small)=phi_hat(double_exp_residue_pos_h0(sel,m));

xchar(chi,n:small)=chi[n%(#chi)+1];

wd(chi,x)=
{ my(md:small=(#chi):small,e=chi[md],z=exp(-Pi*I/md),y);
  if(md%2,
    y=sum(k:small=1,(md-1)/2,my(kx=xchar(chi,k));if(kx,kx*z^((k*k)%(2*md))*(1/sin(Pi*(x-k)/md)+e/sin(Pi*(x+k)/md)),0)),
    y=sum(k0:small=0,md\4-1,my(k=2*k0+1,kx=xchar(chi,k));if(kx,kx*z^((k*k)%(2*md))*(cotan(Pi*(x-k)/md)+e*cotan(Pi*(x+k)/md)),0)));
  return(y/(2*md*I));
}

verify_character_is_primitive(chi)=
{ my(md:small=(#chi):small,z=exp(-2*Pi*I/md),pz=powers(z,md-1),cd,abs_diff);
  if(md==1,return(1));
  cd=sum(n:small=1,md,xchar(chi,n)*pz[n%md+1]);
  abs_diff=0;
  for(j:small=1,md+1,
    my(sum_val=sum(n=1,md,xchar(chi,n)*pz[(j*n)%md+1]));
    my(expected_val=cd*conj(xchar(chi,j)));
    abs_diff=max(abs(sum_val-expected_val),abs_diff));
  if(abs_diff&&getlocalbitprec()-1+log(abs_diff)/log(2)<0,return(0),return(1));
}

series_h0(n0:small,s,chi)=if(#chi==1,dirpowerssum(n0,-s),dirpowerssum(n0,-s,k->xchar(chi,k)));
series_residues_h0(sel,s,chi)=
{ my(n0:small=(sel.n0):small,num_of_poles:small=(sel.np):small,val=0.);
  for(k:small=-num_of_poles+1,num_of_poles+1,
    if(n0+k>0,val+=phi_hat_h0(sel,k)*xchar(chi,n0+k)*(n0+k)^(-s)));
  val; }

integrand_h0(sel,s,chi,x)=
{
  my(md:small=(#chi):small,[n0,r0,al,eps]=sel,zn=r0+al*eps*(x-1/x)/2);
  if(md==1,
    (al*eps*I*(x+1/x)/4)*exp(I*Pi*zn*zn)*zn^(-s)/sin(Pi*zn),
   -(al*eps*(x+1/x)/2)*exp(I*Pi*zn*zn/md)*zn^(-s)*wd(chi,zn)); }

integral_h0(sel,s,chi)=
{ my(lin_grid=sel.lin);
  sel.h*parsum(j:small=1,#lin_grid,integrand_h0(sel,s,chi,lin_grid[j])); }

mylog(x)=if(!x,-10^20,log(x)/log(2));

solver(fun,a,b,B)=
{ my(eps0=5-getlocalbitprec(),c,fa,fb,fc,N:small=1);
  if(a>b,c=a;a=b;b=c);
  fa=mylog(abs(fun(exp(a))))+B;fb=mylog(abs(fun(exp(b))))+B;
  if(fa*fb>0,error("same sign in solver"));
  while(N<=500,
    c=(a+b)/2;fc=mylog(abs(fun(exp(c))))+B;
    if(exponent(fc)<=eps0||exponent(b-a)<=eps0,return(c));
    N++;if(sign(fc)==sign(fa),a=c;fa=fc,b=c;fb=fc));
  error("solver fails"); }

findq(fun,lq,B:small)=
{ my(q_est=asinh(lq),q_low=4*q_est/5,q_hi=3*q_est/2,q_right,q_left);
  my(e_low=exp(q_low),e_hi=exp(q_hi),low_val,high_val);
  low_val=mylog(abs(fun(e_low)))+B;high_val=mylog(abs(fun(e_hi)))+B;
  q_right=if(low_val*high_val<0,solver(fun,q_low,q_hi,B),q_est);
  low_val=mylog(abs(fun(1/e_low)))+B;high_val=mylog(abs(fun(1/e_hi)))+B;
  q_left=if(low_val*high_val<0,-solver(fun,-q_low,-q_hi,B),q_est);
  return(bitprecision(max(q_right,q_left),B)); }

set_q_value(sel,s,chi)=
{ my(B=getlocalbitprec():small,al=sel.al,md:small=(#chi):small,lq,fun0);
  localbitprec(64);
  lq=sqrt(B/Pi/2*md*log(2))/al;
  fun0=(x->integrand_h0(sel,s,chi,x));
  findq(fun0,lq,B); }

setlin_grid_exp(q,m:small)=
{ my(step=2*q/(m-1),vex=powers(exp(step),(m-1)\2),w=vector(m));
  w[(m+1)\2]=1;
  for(i:small=(m+3)\2,m,
    my(t1=vex[i-(m-1)\2]);w[i]=t1;w[m+1-i]=1/t1);
  w; }

set_m_and_h_values(q)=
{ my(B=getlocalbitprec():small,h=Pi^2/(4*B*log(2)),m=2*floor(q/h):small+1);
  [m,2*q/(m-1)]; }

init(s,chi,al=0,num_of_poles=1)=
{ my(eps=exp(I*Pi/4),[n0,r0]=build_n0_r0(s,#chi));
  if(!al,al=if(abs(imag(s))<100,1/4,1));
  if(!verify_character_is_primitive(chi),error("nonprimitive chi"));
  my(q=set_q_value([n0,r0,al,eps],s,chi));
  my([m,h]=set_m_and_h_values(q),lin_grid=setlin_grid_exp(q,m));
  return([n0,r0,al,eps,h,lin_grid,num_of_poles]); }

sel.n0=sel[1];
sel.al=sel[3];
sel.h=sel[5];
sel.lin=sel[6];
sel.np=sel[7];

total_value(sel,s,chi)=
{ my(series_and_residues_h0=series_h0(sel.n0,s,chi)-series_residues_h0(sel,s,chi));
  my(val_our=integral_h0(sel,s,chi)+series_and_residues_h0);
  return(val_our); }

xpquo(s,chi)=
{ my(md:small=(#chi):small,cd,a,rho,z=exp(-2*Pi*I/md),pz=powers(z,md-1),cs);
  if(md==1,return(Pi^(s-1/2)*exp(lngamma((1-s)/2)-lngamma(s/2))));
  cd=sum(n:small=0,md-1,xchar(chi,n)*pz[n+1]);
  a=(1-chi[md])/2;rho=I^(-a/2)/sqrt(cd)*md^(1/4);
  cs=1-conj(s);
  conj(rho*(md/Pi)^(cs/2))/(rho*(md/Pi)^(s/2))*exp(conj(lngamma((cs+a)/2))-lngamma((s+a)/2));
}

dirichlet_ours(sel,s,chi)=
{ my(cs=1-conj(s),sum1=total_value(sel,s,chi),sum2,pre_fac=xpquo(s,chi));
  sum2=if(real(s)==1/2&&conj(chi)==chi,sum1,total_value(sel,cs,chi));
  return(sum1+pre_fac*conj(sum2)); }

/* chi=[chi(0),chi(1),...,chi(md-1)] */
RZchi(s,chi,al=0,num_of_poles=1)=
{ my(B=getlocalbitprec():small,val,sel,NB);
  if(imag(s)>=0,
    if(exponent(s-round(real(s)))<-B,
      NB=2*B+32;s=bitprecision(s,NB)+2^(-B-1),
      NB=B+64;s=bitprecision(s,NB));
    localbitprec(NB);
    chi=bitprecision(chi,NB);
    sel=init(s,chi,al,num_of_poles);
    val=bitprecision(dirichlet_ours(sel,s,chi),B),
    val=conj(RZchi(conj(s),conj(chi),al,num_of_poles)));
  return(val); }
