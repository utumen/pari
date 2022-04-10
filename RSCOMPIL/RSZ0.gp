build_n0_r0(s)=my(r0=sqrt(s/(2*Pi*I)));[floor(real(r0)-imag(r0)),r0];
double_exp_residue_pos_h0(selsm,k:small)=
{ my([n0,r0,al,eps,h]=selsm,t=(n0+k-r0)/(al*eps));asinh(t)/h; }
phi_hat(x)=
{ my(y=if(imag(x)>0,+1/(1-exp(-2*Pi*I*x)),-1/(1-exp(2*Pi*I*x))));y; }
phi_hat_h0(selsm,m:small)=phi_hat(double_exp_residue_pos_h0(selsm,m));
series_h0(n0:small,s)=dirpowerssum(n0,-s);
series_residues_h0(num_of_poles:small,selsm,s)=
{ my(n0=(selsm.n0):small,val=0.);
  for(k:small=-num_of_poles+1,num_of_poles+1,
    if(n0+k>0,val+=phi_hat_h0(selsm,k)*(n0+k)^(-s)));
  val;
}

integrand_h0(selsm,s,x)=
{ my([n0,r0,al,eps]=selsm,zn=r0+al*eps*(x-1/x)/2);
  (al*eps*I*(x+1/x)/4)*exp(I*Pi*zn*zn)*zn^(-s)/sin(Pi*zn); }

integral_h0(lin_grid,selsm,s)=
{ selsm.h*parsum(j:small=1,#lin_grid,integrand_h0(selsm,s,lin_grid[j])); }

set_q_value(selsm,s)=
{
  my(B=getlocalbitprec():small,q_est,low_val,high_val,q_right,q_left);
  my(al=selsm.al,e_low,e_hi,q_low,q_hi);
  localbitprec(64);
  q_est=asinh(sqrt(B/Pi/2*log(2))/al);
  q_low=4*q_est/5;q_hi=3*q_est/2;
  e_low=exp(q_low);e_hi=exp(q_hi);
  low_val=log(abs(integrand_h0(selsm,s,e_low)))/log(2)+B;
  high_val=log(abs(integrand_h0(selsm,s,e_hi)))/log(2)+B;
  if(low_val*high_val<0,
    q_right=solve(q=q_low,q_hi,log(abs(integrand_h0(selsm,s,exp(q))))/log(2)+B),
    q_right=q_est);
  low_val=log(abs(integrand_h0(selsm,s,1/e_low)))/log(2)+B;
  high_val=log(abs(integrand_h0(selsm,s,1/e_hi)))/log(2)+B;
  if(low_val*high_val<0,
    q_left=solve(q=q_low,q_hi,log(abs(integrand_h0(selsm,s,exp(-q))))/log(2)+B),
    q_left=q_est);
  return(bitprecision(max(q_right,q_left),B));
}

setlin_grid_exp(q,m:small)=
{ my(step=2*q/(m-1),vex=powers(exp(step),(m-1)\2),w=vector(m));
  w[(m+1)\2]=1;
  for(i:small=(m+3)\2,m,
    my(t1=vex[i-(m-1)\2]);w[i]=t1;w[m+1-i]=1/t1);
  w;
}

set_m_and_h_values(q)=
{ my(B=getlocalbitprec():small,h=Pi^2/(4*B*log(2)),m=2*floor(q/h):small+1);
  [m,2*q/(m-1)]; }

init(s,al=0,num_of_poles=1)=
{
  my(eps=exp(I*Pi/4),[n0,r0]=build_n0_r0(s));
  if(!al,al=if(abs(imag(s))<100,0.25,1));
  my(q=set_q_value([n0,r0,al,eps],s));
  my([m,h]=set_m_and_h_values(q),lin_grid=setlin_grid_exp(q,m));
  return([[n0,r0,al,eps,h],lin_grid,num_of_poles]);
}

selsm.n0=selsm[1];
selsm.al=selsm[3];
selsm.h=selsm[5];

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
  my(pre_fac=Pi^(s-1/2)*exp(lngamma((1-s)/2)-lngamma(s/2)),zeta_ours);
  zeta_ours=sum1+pre_fac*conj(sum2);
  return(zeta_ours);
}

RZ(s,al=1,num_of_poles=1)=
{
  my(B=getlocalbitprec():small,val,sel);
  localbitprec(B+64);
  if(imag(s)>0,
    sel=init(s,al,num_of_poles);
    val=riemann_ours(sel,s),
    val=conj(RZ(conj(s),al,num_of_poles)));
  return(bitprecision(val,B));
}
