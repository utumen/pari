build_n0_r0(s)=my(r0=sqrt(s/(2*Pi*I)));[floor(real(r0)-imag(r0)),r0];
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

series_h0(n0,s)=dirpowerssum(n0,-s);
series_residues_h0(num_of_poles,selsm,s)=
{
  my(n0=selsm.n0,val=0.);
  for(k=-num_of_poles+1,num_of_poles+1,
    if(n0+k>0,val+=phi_hat_h0(selsm,k)*(n0+k)^(-s)));
  val;
}

integrand_h0(selsm,s,x)=
{
  my([n0,r0,al,eps]=selsm,zn=r0+al*eps*sinh(x),en=exp(I*Pi*zn),y);
  y=-(al*eps*cosh(x))*exp(I*Pi*zn*zn)*zn^(-s)/(en-1/en);
  return(y);
}

integral_h0(lin_grid,selsm,s)=
{
  selsm.h*sum(j=1,#lin_grid,integrand_h0(selsm,s,lin_grid[j]));
}

set_q_value(selsm,s)=
{
  my(B=getlocalbitprec(),q_est,low_val,high_val,q_right,q_left);
  my(al=selsm.al);
  localbitprec(64);
  q_est=asinh(sqrt(B/Pi/2*log(2))/al);
  low_val=log(abs(integrand_h0(selsm,s,0.8*q_est)))/log(2)+B;
  high_val=log(abs(integrand_h0(selsm,s,1.5*q_est)))/log(2)+B;
  if(low_val*high_val<0,
    q_right=solve(q=0.8*q_est,1.5*q_est,log(abs(integrand_h0(selsm,s,q)))/log(2)+B),
    q_right=q_est);
  low_val=log(abs(integrand_h0(selsm,s,-0.8*q_est)))/log(2)+B;
  high_val=log(abs(integrand_h0(selsm,s,-1.5*q_est)))/log(2)+B;
  if(low_val*high_val<0,
    q_left=solve(q=0.8*q_est,1.5*q_est,log(abs(integrand_h0(selsm,s,-q)))/log(2)+B),
    q_left=q_est);
  return(bitprecision(max(q_right,q_left),B));
}

total_value(sel,s)=
{
  my([selsm,lin_grid,num_of_poles]=sel);  
  my(series_and_residues_h0=series_h0(selsm.n0,s)-series_residues_h0(num_of_poles,selsm,s));
  my(val_our=integral_h0(lin_grid,selsm,s)+series_and_residues_h0);
  return(val_our);
}

riemann_ours(sel,s)=
{
  my(sum1=total_value(sel,s),sum2);
  sum2=if(real(s)==1/2,sum1,total_value(sel,1-conj(s)));
  my(pre_fac=Pi^(s-1/2)*gamma((1-s)/2)/gamma(s/2),zeta_ours);
  zeta_ours=sum1+pre_fac*conj(sum2);
  return(zeta_ours);
}

RZ(s,al=1,num_of_poles=1)=
{
  my(B=getlocalbitprec(),val,sel);
  localbitprec(B+64);
  if(imag(s)>0,
    sel=init(s,al,num_of_poles);
    val=riemann_ours(sel,s),
    my(pre_fac=Pi^(-(1-s)/2)*gamma((1-s)/2)/(Pi^(-s/2)*gamma(s/2)));
    sel=init(1-s,al,num_of_poles);
    val=pre_fac*riemann_ours(sel,1-s));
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

init(s,al=0,num_of_poles=1)=
{
  my(eps=exp(I*Pi/4),[n0,r0]=build_n0_r0(s));
  if(!al,al=if(abs(imag(s))<100,0.25,1));
  my(q=set_q_value([n0,r0,al,eps],s));
  my([m,h]=set_m_and_h_values(q),lin_grid=setlin_grid(q,m));
  return([[n0,r0,al,eps,h],lin_grid,num_of_poles]);
}

selsm.n0=selsm[1];
selsm.al=selsm[3];
selsm.h=selsm[5];
