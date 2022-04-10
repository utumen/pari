build_n0_r0(s,md)=my(r0=sqrt(s*md/(2*Pi*I)));[floor(real(r0)-imag(r0)),r0];
double_exp_residue_pos_h0(selsm,k)=
{
  my([n0,r0,al,eps]=selsm,t=(n0+k-r0)/(al*eps));
  asinh(t);
}
phi_hat(h,x)=
{ my(y);
  if(imag(x)>0,
    y=+1/(1-exp(-2*Pi*I*x/h)),
    y=-1/(1-exp(2*Pi*I*x/h)));
  y;
}
phi_hat_h0(selsm,m)=
{
  my(xp=double_exp_residue_pos_h0(selsm,m));
  phi_hat(selsm.h,xp);
}

xchar(chi,n)=chi[n%(#chi)+1];

xp(s,chi)=
{
  my(md=#chi,cd,a,rho,y,z=exp(-2*Pi*I/md),pz=powers(z,md-1));
  cd=sum(n=0,md-1,xchar(chi,n)*pz[n+1]);
  a=(1-chi[md])/2;
  rho=I^(-a/2)/sqrt(cd)*md^(1/4);
  return(rho*(md/Pi)^(s/2)*gamma((s+a)/2));
}
cosec(x)=1/sin(x);

wd(chi,x)=
{
  my(md=#chi,y);
  if(md%2,
    y=1/(2*md*I)*sum(k=1,md,xchar(chi,k)*exp(-Pi*I*k*k/md)*cosec(Pi*(x-k)/md)),
    y=1/(2*md*I)*sum(k=1,md,xchar(chi,k)*exp(-Pi*I*k*k/md)*cotan(Pi*(x-k)/md)));
  return(y);
}

verify_character_is_primitive(chi)=
{
  my(md=#chi,z=exp(-2*Pi*I/md),pz=powers(z,md-1),cd,abs_diff);
  cd=sum(n=1,md,xchar(chi,n)*pz[n%md+1]);
  abs_diff=0;
  for(j=1,md+1,
    my(sum_val=sum(n=1,md,xchar(chi,n)*pz[(j*n)%md+1]));
    my(expected_val=cd*conj(xchar(chi,j)));
    abs_diff=max(abs(sum_val-expected_val),abs_diff));
  if(abs_diff&&getlocalbitprec()-1+log(abs_diff)/log(2)<0,return(0),return(1));
}


series_h0(n0,s,chi)=dirpowerssum(n0,-s,k->xchar(chi,k));
series_residues_h0(num_of_poles,selsm,s,chi)=
{
  my(n0=selsm.n0,val=0.);
  for(k=-num_of_poles+1,num_of_poles+1,
    if(n0+k>0,val+=phi_hat_h0(selsm,k)*xchar(chi,n0+k)*(n0+k)^(-s)));
  val;
}

integrand_h0(selsm,s,chi,x)=
{
  my(md=#chi);
  my([n0,r0,al,eps]=selsm,zn=r0+al*eps*sinh(x),en=exp(I*Pi*zn),y);
  y=-(al*eps*cosh(x))*exp(I*Pi*zn*zn/md)*zn^(-s)*wd(chi,zn);
  return(y);
}

integral_h0(lin_grid,selsm,s,chi)=
{
  selsm.h*sum(j=1,#lin_grid,integrand_h0(selsm,s,chi,lin_grid[j]));
}

mylog(x)=if(!x,-10^20,log(x));
             
set_q_value(selsm,s,chi)=
{
  my(B=getlocalbitprec(),q_est,low_val,high_val,q_right,q_left);
  my(al=selsm.al,md=#chi);
  localbitprec(64);
  q_est=asinh(sqrt(B/Pi/2*md*log(2))/al);
  low_val=mylog(abs(integrand_h0(selsm,s,chi,0.8*q_est)))/log(2)+B;
  high_val=mylog(abs(integrand_h0(selsm,s,chi,1.5*q_est)))/log(2)+B;
  if(low_val*high_val<0,
    q_right=solve(q=0.8*q_est,1.5*q_est,mylog(abs(integrand_h0(selsm,s,chi,q)))/log(2)+B),
    q_right=q_est);
  low_val=mylog(abs(integrand_h0(selsm,s,chi,-0.8*q_est)))/log(2)+B;
  high_val=mylog(abs(integrand_h0(selsm,s,chi,-1.5*q_est)))/log(2)+B;
  if(low_val*high_val<0,
    q_left=solve(q=0.8*q_est,1.5*q_est,mylog(abs(integrand_h0(selsm,s,chi,-q)))/log(2)+B),
    q_left=q_est);
  return(bitprecision(max(q_right,q_left),B));
}

total_value(sel,s,chi)=
{
  my([selsm,lin_grid,num_of_poles]=sel);  
  my(series_and_residues_h0=series_h0(selsm.n0,s,chi)-series_residues_h0(num_of_poles,selsm,s,chi));
  my(val_our=integral_h0(lin_grid,selsm,s,chi)+series_and_residues_h0);
  return(val_our);
}

dirichlet_ours(sel,s,chi)=
{
  my(cs=1-conj(s),dirichlet_val);
  my(sum1=total_value(sel,s,chi),sum2);
  sum2=total_value(sel,cs,chi);
  my(pre_fac=conj(xp(cs,chi))/xp(s,chi));
  return(sum1+pre_fac*conj(sum2));
}

/* chi=[chi(0),chi(1),...,chi(md-1)] */
RZchi(s,chi,al=1,num_of_poles=1)=
{
  my(B=getlocalbitprec(),val,sel);
  localbitprec(B+64);
  if(imag(s)>0,
    sel=init(s,chi,al,num_of_poles);
    val=dirichlet_ours(sel,s,chi),
    my(md=#chi,a=(1-chi[md])/2,pre_fac_1,pre_fac_2,sum0,eX);
    my(zn=exp(2*Pi*I/md),pzn=powers(zn,md));
    pre_fac_1=(md/Pi)^((s+a)/2)*gamma((s+a)/2);
    pre_fac_2=(md/Pi)^((1-s+a)/2)*gamma((1-s+a)/2);
    sum0=sum(k=0,md,chi[k%md+1]*pzn[k+1]);
    eX=sum0/I^a/sqrt(md);
    sel=init(1-s,conj(chi),al,num_of_poles);
    val=eX*pre_fac_2/pre_fac_1*dirichlet_ours(sel,1-s,conj(chi)));
  return(bitprecision(val,B));
}

setlin_grid(q,m)=
{
  my(step=2*q/(m-1));
  vector(m,i,(i-1)*step-q);
}

set_m_and_h_values(q)=
{
  my(B=getlocalbitprec());
  my(h=Pi^2/(4*B*log(2)));
  my(m=2*floor(q/h)+1);
  return([m,2.*q/(m-1)]);
}

init(s,chi,al=0,num_of_poles=1)=
{
  my(eps=exp(I*Pi/4),[n0,r0]=build_n0_r0(s,#chi));
  if(!al,al=if(abs(imag(s))<100,0.25,1));
  if(!verify_character_is_primitive(chi),error("nonprimitive chi"));
  my(q=set_q_value([n0,r0,al,eps],s,chi));
  my([m,h]=set_m_and_h_values(q),lin_grid=setlin_grid(q,m));
  return([[n0,r0,al,eps,h],lin_grid,num_of_poles]);
}

selsm.n0=selsm[1];
selsm.al=selsm[3];
selsm.h=selsm[5];
