build_root_h0(s)=sqrt(s/(2*Pi*I));
build_n0(s)=my(w0=build_root_h0(s));floor(real(w0)-imag(w0));
double_exp_residue_pos_h0(n0,r0,al,eps,k)=
{
  my(t=(n0+k-r0)/(al*eps)); asinh(t); }
phi_hat(h,x)=
{ my(y);
  if(imag(x)>0,
    y=+1/(1-exp(-2*Pi*I*x/h)),
    y=-1/(1-exp(2*Pi*I*x/h)));
  y;
}
phi_hat_h0(n0,r0,al,eps,h,m)=
{ my(xp=double_exp_residue_pos_h0(n0,r0,al,eps,m));
  phi_hat(h,xp);
}

series_h0(n0,s)=dirpowerssum(n0,-s);
series_residues_h0(num_of_poles,n0,r0,al,eps,h,s)=
{
  my(val=0.);
  for(k=-num_of_poles+1,num_of_poles+1,
    if(n0+k>0,val+=phi_hat_h0(n0,r0,al,eps,h,k)*(n0+k)^(-s)));
  val;
}

integrand_h0(r0,al,eps,s,x)=
{
  my(zn=r0+al*eps*sinh(x),en=exp(I*Pi*zn),y);
  y=-(al*eps*cosh(x))*exp(I*Pi*zn*zn)*zn^(-s)/(en-1/en);
  return(y);
}

integral_h0(lin_grid,h,r0,al,eps,s)=
{
  my(sum0=0.);
  for(j=1,#lin_grid,
    sum0+=integrand_h0(r0,al,eps,s,lin_grid[j]));
  h*sum0;
}

set_q_value(r0,al,eps,s)=
{
  my(B=getlocalbitprec(),q_est,low_val,high_val,q_right,q_left);
  localbitprec(64);
  q_est=asinh(sqrt(B/Pi/2*log(2))/al);
  low_val=log(abs(integrand_h0(r0,al,eps,s,0.8*q_est)))/log(2)+B;
  high_val=log(abs(integrand_h0(r0,al,eps,s,1.5*q_est)))/log(2)+B;
  if(low_val*high_val<0,
    q_right=solve(q=0.8*q_est,1.5*q_est,log(abs(integrand_h0(r0,al,eps,s,q)))/log(2)+B),
    q_right=q_est);
  low_val=log(abs(integrand_h0(r0,al,eps,s,-0.8*q_est)))/log(2)+B;
  high_val=log(abs(integrand_h0(r0,al,eps,s,-1.5*q_est)))/log(2)+B;
  if(low_val*high_val<0,
    q_left=solve(q=0.8*q_est,1.5*q_est,log(abs(integrand_h0(r0,al,eps,s,-q)))/log(2)+B),
    q_left=q_est);
  return(bitprecision(max(q_right,q_left), B));
}

total_value(sel,s)=
{
  my([al,n0,r0,eps,h,q,m,lin_grid,num_of_poles]=sel);  
  my(series_and_residues_h0=series_h0(n0,s)-series_residues_h0(num_of_poles,n0,r0,al,eps,h,s));
  my(val_our=integral_h0(lin_grid,h,r0,al,eps,s)+series_and_residues_h0);
  return(val_our);
}

riemann_ours(sel,s)=
{
  my([al,n0,r0,eps,h,q,m,lin_grid,num_of_poles]=sel);
  my(sum1=total_value(sel,s),sum2=total_value(sel,1-conj(s)));
  my(pre_fac=Pi^(s-1/2)*gamma((1-s)/2)/gamma(s/2),zeta_ours);
  zeta_ours=sum1+pre_fac*conj(sum2);
  return(zeta_ours);
}

RZ(s,al=1,num_of_poles=1)=
{
  my(val,sel);
  if(imag(s)>0,
    sel=init(s,al,num_of_poles);
    val=riemann_ours(sel,s),
    my(pre_fac=Pi^(-(1-s)/2)*gamma((1-s)/2)/(Pi^(-s/2)*gamma(s/2)));
    sel=init(1-s,al,num_of_poles);
    val=pre_fac*riemann_ours(sel,s));
  return(val);
}

setlin_grid(q,m)=
{
  vector(m,i,(i-1)*(2*q/(m-1))-q);
}

set_m_and_h_values(q)=
{
  my(B=getlocalbitprec());
  my(h=Pi^2/(4*B*log(2)));
  my(m=2*floor(q/h)+1);
  return([m,2.*q/(m-1)]);
}

init(s,al=1,num_of_poles=1)=
{
  my(eps=exp(I*Pi/4));
  my(n0=build_n0(s),r0=build_root_h0(s));
  my(q=set_q_value(r0,al,eps,s));
  my([m,h]=set_m_and_h_values(q),lin_grid=setlin_grid(q,m));
  return([al,n0,r0,eps,h,q,m,lin_grid,num_of_poles]);
}

sel.al=sel[1];
sel.n0=sel[2];
sel.r0=sel[3];
sel.eps=sel[4];
sel.h=sel[5];
sel.q=sel[6];
sel.m=sel[7];
sel.lin_grid=sel[8];
sel.num_of_poles=sel[9];
