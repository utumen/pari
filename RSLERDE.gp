build_n0_r0(s,a,lam)=
{ my(c=(lam+a)/2,w0=c+sqrt(c*c-s/(2*Pi*I)),n0);
/*   [floor(real(r0)+imag(r0)-a),r0]; } */
  n0=floor(real(w0)+imag(w0)-a);[n0,(n0+a)+1/2]; }
build_n1_r1(s,a,lam)=
{ my(c=(lam+a)/2,w1=-c-sqrt(c*c+(1-s)/(2*Pi*I)),n1);
/*  [-floor(real(r1)-imag(r1)+lam),r1]; } */
  n1=-floor(real(w1)-imag(w1)+lam);[n1,min(-lam/2,-(n1+lam)+1/2)]; }
build_n2_r2(s,a,lam)=
{ my(c=(lam+a)/2,w2=-c+sqrt(c*c+(1-s)/(2*Pi*I)),n2);
/*  [floor(real(r2)-imag(r2)+lam),r2]; } */
  n2=floor(real(w2)-imag(w2)+lam);[n2,max((1-lam)/2,(n2-lam)+1/2)]; }

double_exp_residue_pos_h0(selsm0,a,lam,k)=
{ my([n0,r0,al,eps]=selsm0,t=(n0+a+k-r0)/(al/eps));asinh(t);}
double_exp_residue_pos_h1(selsm1,a,lam,k)=
{ my([n1,r1,al,eps]=selsm1,t=(-n1-lam+k-r1)/(al*eps));asinh(t);}
double_exp_residue_pos_h2(selsm2,a,lam,k)=
{ my([n2,r2,al,eps]=selsm2,t=(n2-lam+k-r2)/(al*eps));asinh(t);}
phi_hat(h,x)=
{ my(y=if(imag(x)>0,+1/(1-exp(-2*Pi*I*x/h)),-1/(1-exp(2*Pi*I*x/h))));y;}
phi_hat_h0(selsm0,a,lam,m)=
{ my(xp=double_exp_residue_pos_h0(selsm0,a,lam,m));phi_hat(selsm0.h,xp);}
phi_hat_h1(selsm1,a,lam,m)=
{ my(xp=double_exp_residue_pos_h1(selsm1,a,lam,m));phi_hat(selsm1.h,xp);}
phi_hat_h2(selsm2,a,lam,m)=
{ my(xp=double_exp_residue_pos_h2(selsm2,a,lam,m));phi_hat(selsm2.h,xp);}

series_h0(n0,s,a,lam)=
{ sum(k=floor(-real(a)):small+1,n0,exp(2*Pi*I*lam*k)*(k+a)^(-s)); }
series_h1(n1,s,a,lam)=
{ my(sum1,pre_factor);
  sum1=sum(k=floor(-real(lam)):small+1,n1-1,exp(-2*Pi*I*a*k)*(k+lam)^(s-1));
  pre_factor=exp(-2*Pi*I*a*lam)*gamma(1-s)/(2*Pi)^(1-s)*exp(Pi*I/2*(1-s));
  return(pre_factor*sum1);}
series_h2(n2,s,a,lam)=
{ my(sum2,pre_factor);
  sum2=sum(k=if(lam==1,2,1),n2,exp(2*Pi*I*a*k)*(k-lam)^(s-1));
  pre_factor=exp(-2*Pi*I*a*lam)*gamma(1-s)/(2*Pi)^(1-s)*exp(-Pi*I/2*(1-s));
  return(pre_factor*sum2);}
  
series_residues_h0(num_of_poles,selsm0,s,a,lam)=
{ my(n0=selsm0.n0,val=0.);
  for(k=-num_of_poles+1,num_of_poles,
    if(real(n0+k+a)>0,val+=phi_hat_h0(selsm0,a,lam,k)*exp(2*Pi*I*lam*(n0+k))*(n0+k+a)^(-s)));
  return(val);
}
series_residues_h1(num_of_poles,selsm1,s,a,lam)=
{ my(n1=selsm1.n0,val=0.,pre_factor);
  for(k=-num_of_poles+1,num_of_poles,
    if(real(n1+k+lam)>0,val+=phi_hat_h1(selsm1,a,lam,k)*exp(-2*Pi*I*a*(n1+k))*(n1+k+lam)^(s-1)));
  pre_factor=exp(-2*Pi*I*a*lam)*gamma(1-s)/(2*Pi)^(1-s)*exp(Pi*I/2*(1-s));
  return(pre_factor*val);
}
series_residues_h2(num_of_poles,selsm2,s,a,lam)=
{ my(n2=selsm2.n0,val=0.,pre_factor);
  for(k=-num_of_poles+1,num_of_poles,
    if(real(n2+k-lam)>0,val-=phi_hat_h2(selsm2,a,lam,k)*exp(2*Pi*I*a*(n2+k))*(n2+k-lam)^(s-1)));
  pre_factor=exp(-2*Pi*I*a*lam)*gamma(1-s)/(2*Pi)^(1-s)*exp(-Pi*I/2*(1-s));
  return(pre_factor*val);
}

integrand_h0(selsm0,s,a,lam,x)=
{
  my([n0,r0,al,eps]=selsm0,zn=r0+al/eps*sinh(x),y);
  y=(al/eps*cosh(x))*exp(-I*Pi*zn*zn+2*I*Pi*(a+lam)*zn)*zn^(-s)/(exp(-2*Pi*I*a+I*Pi*zn)-exp(-I*Pi*zn));
  return(y);
}
integrand_h1(selsm1,s,a,lam,x)=
{
  my([n1,r1,al,eps]=selsm1,zn=r1+al*eps*sinh(x),y);
  y=(al*eps*cosh(x))*exp(I*Pi*zn*zn+2*I*Pi*(a+lam)*zn)*zn^(s-1)/(exp(2*Pi*I*lam+I*Pi*zn)-exp(-I*Pi*zn));
  if(arg(zn)>Pi/4,y*=exp(2*Pi*I*(1-s)));
  return(y);
}
integrand_h2(selsm2,s,a,lam,x)=
{
  my([n2,r2,al,eps]=selsm2,zn=r2+al*eps*sinh(x),y);
  y=(al*eps*cosh(x))*exp(I*Pi*zn*zn+2*I*Pi*(a+lam)*zn)*zn^(s-1)/(exp(2*Pi*I*lam+I*Pi*zn)-exp(-I*Pi*zn));
  if(arg(zn)>Pi/4,y*=exp(2*Pi*I*(1-s)));  
  return(y);
}

integral_h0(lin_grid,selsm0,s,a,lam)=
{ my(sum0=sum(j=1,#lin_grid,integrand_h0(selsm0,s,a,lam,lin_grid[j])));
  selsm0.h*sum0*exp(-I*Pi*a*(1+a+2*lam));}
integral_h1(lin_grid,selsm1,s,a,lam)=
{ my(sum1=sum(j=1,#lin_grid,integrand_h1(selsm1,s,a,lam,lin_grid[j])));
  selsm1.h*sum1*exp(I*Pi*lam*(lam+1)-Pi*I/2*(1-s))*gamma(1-s)/(2*Pi)^(1-s);}
integral_h2(lin_grid,selsm2,s,a,lam)=
{ my(sum2=sum(j=1,#lin_grid,integrand_h2(selsm2,s,a,lam,lin_grid[j])));
  -selsm2.h*sum2*exp(I*Pi*lam*(lam+1)-Pi*I/2*(1-s))*gamma(1-s)/(2*Pi)^(1-s);}

set_q_value(selsm0,selsm1,selsm2,s,a,lam)=
{
  my(B=getlocalbitprec(),q_est,low_val,high_val,q_right,q_left);
  my(al=selsm0.al,q_h0,q_h1,q_h2);
  localbitprec(64);
  q_est=asinh(sqrt(B/Pi/2*log(2))*al);
  low_val=log(abs(integrand_h0(selsm0,s,a,lam,0.8*q_est)))/log(2)+B;
  high_val=log(abs(integrand_h0(selsm0,s,a,lam,1.5*q_est)))/log(2)+B;
  if(low_val*high_val<0,
    q_right=solve(q=0.8*q_est,1.5*q_est,log(abs(integrand_h0(selsm0,s,a,lam,q)))/log(2)+B),
    q_right=q_est);
  low_val=log(abs(integrand_h0(selsm0,s,a,lam,-0.8*q_est)))/log(2)+B;
  high_val=log(abs(integrand_h0(selsm0,s,a,lam,-1.5*q_est)))/log(2)+B;
  if(low_val*high_val<0,
    q_left=solve(q=0.8*q_est,1.5*q_est,log(abs(integrand_h0(selsm0,s,a,lam,-q)))/log(2)+B),
    q_left=q_est);
  q_h0=bitprecision(max(q_right,q_left),B);
  q_est=asinh(sqrt(B/Pi/2*log(2))/al);
  low_val=log(abs(integrand_h1(selsm1,s,a,lam,0.8*q_est)))/log(2)+B;
  high_val=log(abs(integrand_h1(selsm1,s,a,lam,1.5*q_est)))/log(2)+B;
  if(low_val*high_val<0,
    q_right=solve(q=0.8*q_est,1.5*q_est,log(abs(integrand_h1(selsm1,s,a,lam,q)))/log(2)+B),
    q_right=q_est);
  low_val=log(abs(integrand_h1(selsm1,s,a,lam,-0.8*q_est)))/log(2)+B;
  high_val=log(abs(integrand_h1(selsm1,s,a,lam,-1.5*q_est)))/log(2)+B;
  if(low_val*high_val<0,
    q_left=solve(q=0.8*q_est,1.5*q_est,log(abs(integrand_h1(selsm1,s,a,lam,-q)))/log(2)+B),
    q_left=q_est);
  q_h1=bitprecision(max(q_right,q_left),B);
  q_est=asinh(sqrt(B/Pi/2*log(2))/al);
  low_val=log(abs(integrand_h2(selsm2,s,a,lam,0.8*q_est)))/log(2)+B;
  high_val=log(abs(integrand_h2(selsm2,s,a,lam,1.5*q_est)))/log(2)+B;
  if(low_val*high_val<0,
    q_right=solve(q=0.8*q_est,1.5*q_est,log(abs(integrand_h2(selsm2,s,a,lam,q)))/log(2)+B),
    q_right=q_est);
  low_val=log(abs(integrand_h2(selsm2,s,a,lam,-0.8*q_est)))/log(2)+B;
  high_val=log(abs(integrand_h2(selsm2,s,a,lam,-1.5*q_est)))/log(2)+B;
  if(low_val*high_val<0,
    q_left=solve(q=0.8*q_est,1.5*q_est,log(abs(integrand_h2(selsm2,s,a,lam,-q)))/log(2)+B),
    q_left=q_est);
  q_h2=bitprecision(max(q_right,q_left),B);
  return(vecmax([q_h0,q_h1,q_h2]));
}

lerch_ours(sel,s,a,lam)=
{
  my([selsm0,selsm1,selsm2,lin_grid,num_of_poles]=sel);  
  my(series_and_residues_h0=series_h0(selsm0.n0,s,a,lam)+series_residues_h0(num_of_poles,selsm0,s,a,lam));
  my(val_h0=integral_h0(lin_grid,selsm0,s,a,lam)+series_and_residues_h0);
  my(series_and_residues_h1=series_h1(selsm1.n0,s,a,lam)+series_residues_h1(num_of_poles,selsm1,s,a,lam));
  my(val_h1=integral_h1(lin_grid,selsm1,s,a,lam)+series_and_residues_h1);
/*  print("ssh1 = ", series_h1(selsm1.n0,s,a,lam));
  print("srh1 = ", series_residues_h1(num_of_poles,selsm1,s,a,lam));
  print("ih1 = ", integral_h1(lin_grid,selsm1,s,a,lam)); */
  my(series_and_residues_h2=series_h2(selsm2.n0,s,a,lam)+series_residues_h2(num_of_poles,selsm2,s,a,lam));
  my(val_h2=integral_h2(lin_grid,selsm2,s,a,lam)+series_and_residues_h2);
  return(val_h0+val_h1+val_h2);
}

RZlerch(s,a,lam,al=1,num_of_poles=1)=
{
  my(B=getlocalbitprec(),val,sel);
  localbitprec(B+64);
  if(imag(s)<0,
    sel=init(s,a,lam,al,num_of_poles);
    val=lerch_ours(sel,s,a,lam),
    my(sel1,sel2,pre_fac,pre_fac_1,pre_fac_2,val_1,val_2);
    sel1=init(1-s,lam,1-a,al,num_of_poles);
    sel2=init(1-s,1-lam,a,al,num_of_poles);
    pre_fac=(2*Pi)^(-(1-s))*gamma(1-s);
    pre_fac_1=exp(Pi*I/2*(1-s)-2*Pi*I*a*lam);
    pre_fac_2=exp(-Pi*I/2*(1-s)+2*Pi*I*a*(1-lam));
    val_1=lerch_ours(sel1,1-s,lam,1-a);
    val_2=lerch_ours(sel2,1-s,1-lam,a);
    val=pre_fac*(pre_fac_1*val_1+pre_fac_2*val_2));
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
  return([m,2*q/(m-1)]);
}

init(s,a,lam,al=0,num_of_poles=1)=
{
  my(eps=exp(I*Pi/4),[n0,r0]=build_n0_r0(s,a,lam));
  my([n1,r1]=build_n1_r1(s,a,lam),[n2,r2]=build_n2_r2(s,a,lam));
  if(!al,al=if(abs(imag(s))<100,1/4,1));
  my(q=set_q_value([n0,r0,al,eps],[n1,r1,al,eps],[n2,r2,al,eps],s,a,lam));
  my([m,h]=set_m_and_h_values(q),lin_grid=setlin_grid(q,m));
  return([[n0,r0,al,eps,h],[n1,r1,al,eps,h],[n2,r2,al,eps,h],lin_grid,num_of_poles]);
}

selsm.n0=selsm[1];
selsm.al=selsm[3];
selsm.h=selsm[5];


RZhurwitz(s,a)=RZlerch(s,a,0,1,1);

RZdirichlet(s,chi)=
{
  my(m=#chi);
  m^(-s)*sum(k=1,m+1,chi[k%m+1]*RZhurwitz(s,k/m));
}

RZzeta(s)=RZlerch(s,0,0,1,1);

