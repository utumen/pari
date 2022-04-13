build_n0_r0(s,a,lam)=
{ my(c=(lam+a)/2,w0=c+sqrt(c*c-s/(2*Pi*I)),n0);
  [floor(real(w0)+imag(w0)-a),w0]; }
/*  n0=floor(real(w0)+imag(w0)-a);[n0,(n0+a)+1/2]; } */
build_n1_r1(s,a,lam)=
{ my(c=(lam+a)/2,w1=-c-sqrt(c*c+(1-s)/(2*Pi*I)),n1);
  [-floor(real(w1)-imag(w1)+lam),w1]; }
/*  n1=-floor(real(w1)-imag(w1)+lam);[n1,min(-lam/2,-(n1+lam)+1/2)]; } */
build_n2_r2(s,a,lam)=
{ my(c=(lam+a)/2,w2=-c+sqrt(c*c+(1-s)/(2*Pi*I)),n2);
  [floor(real(w2)-imag(w2)+lam),w2]; }
/*  n2=floor(real(w2)-imag(w2)+lam);[n2,max((1-lam)/2,(n2-lam)+1/2)]; } */

double_exp_residue_pos_h0(selsm0,k)=
{ my([n0,r0,ale,a,h]=selsm0,t=(n0+a+k-r0)/ale);asinh(t)/h; }
double_exp_residue_pos_h1(selsm1,k)=
{ my([n1,r1,ale,lam,h]=selsm1,t=(-n1-lam-k-r1)/ale);asinh(t)/h; }
double_exp_residue_pos_h2(selsm2,k)=
{ my([n2,r2,ale,lam,h]=selsm2,t=(n2-lam+k-r2)/ale);asinh(t)/h; }
phi_hat(x)=
{ my(y=if(imag(x)>0,+1/(1-exp(-2*Pi*I*x)),-1/(1-exp(2*Pi*I*x))));y; }
phi_hat_h0(selsm0,m)=phi_hat(double_exp_residue_pos_h0(selsm0,m));
phi_hat_h1(selsm1,m)=phi_hat(double_exp_residue_pos_h1(selsm1,m));
phi_hat_h2(selsm2,m)=phi_hat(double_exp_residue_pos_h2(selsm2,m));
/* gamma(s)*exp(-Pi*I/2*s) */
gaminus(s)=
{ my(B=getlocalbitprec(),is=imag(s));
  if(is<-5*B,return(0));  
  localbitprec(B+max(0,2+exponent(is)));
  bitprecision(exp(lngamma(s)-Pi*I/2*s),B);
}
/* gamma(s)*exp(Pi*I/2*s) */
gaplus(s)=
{ my(B=getlocalbitprec(),is=imag(s));
  if(is>5*B,return(0));
  localbitprec(B+max(0,2+exponent(is)));
  bitprecision(exp(lngamma(s)+Pi*I/2*s),B);
}
series_h0(n0,s,a,lam)=
{ parsum(k=0,n0,exp(2*Pi*I*lam*k)*(k+a)^(-s)); }
series_h1(n1,s,a,lam)=
{ my(sum1,pre_factor);
  pre_factor=gaplus(1-s)*exp(-2*Pi*I*a*lam)/(2*Pi)^(1-s);
  if(!pre_factor,return(0));
  sum1=parsum(k=if(!lam,1,0),n1-1,exp(-2*Pi*I*a*k)*(k+lam)^(s-1));
  return(pre_factor*sum1);}
series_h2(n2,s,a,lam)=
{ my(sum2,pre_factor);
  pre_factor=gaminus(1-s)*exp(-2*Pi*I*a*lam)/(2*Pi)^(1-s);
  if(!pre_factor,return(0));
  sum2=parsum(k=1,n2,exp(2*Pi*I*a*k)*(k-lam)^(s-1));
  return(pre_factor*sum2);}
  
series_residues_h0(num_of_poles,selsm0,s,a,lam)=
{ my(n0=selsm0.n0,val=0.);
  for(k=-num_of_poles+1,num_of_poles,
    if(real(n0+k+a)>0,val+=phi_hat_h0(selsm0,k)*exp(2*Pi*I*lam*(n0+k))*(n0+k+a)^(-s)));
  return(val);
}
series_residues_h1(num_of_poles,selsm1,s,a,lam)=
{ my(n1=selsm1.n0,val=0.,pre_factor);
  pre_factor=gaplus(1-s)*exp(-2*Pi*I*a*lam)/(2*Pi)^(1-s);
  if(!pre_factor,return(0));
  for(k=-num_of_poles,num_of_poles-1,
    if(real(n1+k+lam)>0,val+=phi_hat_h1(selsm1,k)*exp(-2*Pi*I*a*(n1+k))*(n1+k+lam)^(s-1)));
  return(pre_factor*val);
}
series_residues_h2(num_of_poles,selsm2,s,a,lam)=
{ my(n2=selsm2.n0,val=0.,pre_factor);
  pre_factor=gaminus(1-s)*exp(-2*Pi*I*a*lam)/(2*Pi)^(1-s);
  if(!pre_factor,return(0));
  for(k=-num_of_poles+1,num_of_poles,
    if(real(n2+k-lam)>0,val-=phi_hat_h2(selsm2,k)*exp(2*Pi*I*a*(n2+k))*(n2+k-lam)^(s-1)));
  return(pre_factor*val);
}

integrand_h0(selsm0,s,alam,x)=
{
  my([n0,r0,ale,a]=selsm0,zn=r0+ale*(x-1/x)/2,y);
  y=(ale*(x+1/x)/2)*exp(-I*Pi*zn*zn+2*I*Pi*alam*zn)*zn^(-s)/(exp(-2*Pi*I*a+I*Pi*zn)-exp(-I*Pi*zn));
  return(y);
}
integrand_h0_old(selsm0,s,alam,x)=
{
  my([n0,r0,ale,a]=selsm0,zn=r0+ale*sinh(x),y);
  y=(ale*cosh(x))*exp(-I*Pi*zn*zn+2*I*Pi*alam*zn)*zn^(-s)/(exp(-2*Pi*I*a+I*Pi*zn)-exp(-I*Pi*zn));
  return(y);
}
integrand_h1(selsm1,s,alam,x)=
{
  my([n1,r1,ale,lam]=selsm1,zn=r1+ale*(x-1/x)/2,y);
  y=(ale*(x+1/x)/2)*exp(I*Pi*zn*zn+2*I*Pi*alam*zn)*zn^(s-1)/(exp(2*Pi*I*lam+I*Pi*zn)-exp(-I*Pi*zn));
  if(arg(zn)>Pi/4,y*=exp(2*Pi*I*(1-s)));
  return(y);
}
integrand_h1_old(selsm1,s,alam,x)=
{
  my([n1,r1,ale,lam]=selsm1,zn=r1+ale*sinh(x),y);
  y=(ale*cosh(x))*exp(I*Pi*zn*zn+2*I*Pi*alam*zn)*zn^(s-1)/(exp(2*Pi*I*lam+I*Pi*zn)-exp(-I*Pi*zn));
  if(arg(zn)>Pi/4,y*=exp(2*Pi*I*(1-s)));
  return(y);
}
integrand_h2(selsm2,s,alam,x)=
{
  my([n2,r2,ale,lam]=selsm2,zn=r2+ale*(x-1/x)/2,y);
  y=(ale*(x+1/x)/2)*exp(I*Pi*zn*zn+2*I*Pi*alam*zn)*zn^(s-1)/(exp(2*Pi*I*lam+I*Pi*zn)-exp(-I*Pi*zn));
  if(arg(zn)>Pi/4,y*=exp(2*Pi*I*(1-s)));  
  return(y);
}
integrand_h2_old(selsm2,s,alam,x)=
{
  my([n2,r2,ale,lam]=selsm2,zn=r2+ale*sinh(x),y);
  y=(ale*cosh(x))*exp(I*Pi*zn*zn+2*I*Pi*alam*zn)*zn^(s-1)/(exp(2*Pi*I*lam+I*Pi*zn)-exp(-I*Pi*zn));
  if(arg(zn)>Pi/4,y*=exp(2*Pi*I*(1-s)));  
  return(y);
}

integral_h0(lin_grid,selsm0,s,a,lam)=
{ my(sum0=sum(j=1,#lin_grid,integrand_h0(selsm0,s,a+lam,lin_grid[j])));
  selsm0.h*sum0*exp(-I*Pi*a*(1+a+2*lam));}
integral_h0_old(lin_grid_old,selsm0,s,a,lam)=
{ my(sum0=sum(j=1,#lin_grid_old,integrand_h0_old(selsm0,s,a+lam,lin_grid_old[j])));
  selsm0.h*sum0*exp(-I*Pi*a*(1+a+2*lam));}

integral_h1(lin_grid,selsm1,s,a,lam)=
{ my(ga=gaminus(1-s),sum1);
  if(!ga,return(0));
  sum1=sum(j=1,#lin_grid,integrand_h1(selsm1,s,a+lam,lin_grid[j]));
  if(!sum1,return(0));
  selsm1.h*sum1*ga*exp(I*Pi*lam*(lam+1))/(2*Pi)^(1-s);}
integral_h1_old(lin_grid_old,selsm1,s,a,lam)=
{ my(ga=gaminus(1-s),sum1);
  if(!ga,return(0));
  sum1=sum(j=1,#lin_grid_old,integrand_h1_old(selsm1,s,a+lam,lin_grid_old[j]));
  if(!sum1,return(0));
  selsm1.h*sum1*ga*exp(I*Pi*lam*(lam+1))/(2*Pi)^(1-s);}

integral_h2(lin_grid,selsm2,s,a,lam)=
{ my(ga=gaminus(1-s),sum2);
  if(!ga,return(0));
  sum2=sum(j=1,#lin_grid,integrand_h2(selsm2,s,a+lam,lin_grid[j]));
  -selsm2.h*sum2*ga*exp(I*Pi*lam*(lam+1))/(2*Pi)^(1-s);}
integral_h2_old(lin_grid_old,selsm2,s,a,lam)=
{ my(ga=gaminus(1-s),sum2);
  if(!ga,return(0));
  sum2=sum(j=1,#lin_grid_old,integrand_h2_old(selsm2,s,a+lam,lin_grid_old[j]));
  -selsm2.h*sum2*ga*exp(I*Pi*lam*(lam+1))/(2*Pi)^(1-s);}

set_q_value(selsm0,selsm1,selsm2,s,a,lam,al)=
{
  my(B=getlocalbitprec(),q_est,low_val,high_val,q_right,q_left);
  my(q_h0,q_h1,q_h2,alam=a+lam);
  localbitprec(64);
  q_est=asinh(sqrt(B/Pi/2*log(2))*al);
  low_val=log(abs(integrand_h0(selsm0,s,alam,0.8*q_est)))/log(2)+B;
  high_val=log(abs(integrand_h0(selsm0,s,alam,1.5*q_est)))/log(2)+B;
  if(low_val*high_val<0,
    q_right=solve(q=0.8*q_est,1.5*q_est,log(abs(integrand_h0(selsm0,s,alam,q)))/log(2)+B),
    q_right=q_est);
  low_val=log(abs(integrand_h0(selsm0,s,alam,-0.8*q_est)))/log(2)+B;
  high_val=log(abs(integrand_h0(selsm0,s,alam,-1.5*q_est)))/log(2)+B;
  if(low_val*high_val<0,
    q_left=solve(q=0.8*q_est,1.5*q_est,log(abs(integrand_h0(selsm0,s,alam,-q)))/log(2)+B),
    q_left=q_est);
  q_h0=bitprecision(max(q_right,q_left),B);
  q_est=asinh(sqrt(B/Pi/2*log(2))/al);
  low_val=log(abs(integrand_h1(selsm1,s,alam,0.8*q_est)))/log(2)+B;
  high_val=log(abs(integrand_h1(selsm1,s,alam,1.5*q_est)))/log(2)+B;
  if(low_val*high_val<0,
    q_right=solve(q=0.8*q_est,1.5*q_est,log(abs(integrand_h1(selsm1,s,alam,q)))/log(2)+B),
    q_right=q_est);
  low_val=log(abs(integrand_h1(selsm1,s,alam,-0.8*q_est)))/log(2)+B;
  high_val=log(abs(integrand_h1(selsm1,s,alam,-1.5*q_est)))/log(2)+B;
  if(low_val*high_val<0,
    q_left=solve(q=0.8*q_est,1.5*q_est,log(abs(integrand_h1(selsm1,s,alam,-q)))/log(2)+B),
    q_left=q_est);
  q_h1=bitprecision(max(q_right,q_left),B);
  q_est=asinh(sqrt(B/Pi/2*log(2))/al);
  low_val=log(abs(integrand_h2(selsm2,s,alam,0.8*q_est)))/log(2)+B;
  high_val=log(abs(integrand_h2(selsm2,s,alam,1.5*q_est)))/log(2)+B;
  if(low_val*high_val<0,
    q_right=solve(q=0.8*q_est,1.5*q_est,log(abs(integrand_h2(selsm2,s,alam,q)))/log(2)+B),
    q_right=q_est);
  low_val=log(abs(integrand_h2(selsm2,s,alam,-0.8*q_est)))/log(2)+B;
  high_val=log(abs(integrand_h2(selsm2,s,alam,-1.5*q_est)))/log(2)+B;
  if(low_val*high_val<0,
    q_left=solve(q=0.8*q_est,1.5*q_est,log(abs(integrand_h2(selsm2,s,alam,-q)))/log(2)+B),
    q_left=q_est);
  q_h2=bitprecision(max(q_right,q_left),B);
  return(vecmax([q_h0,q_h1,q_h2]));
}

setlin_grid(q,m)=my(step=2*q/(m-1));vector(m,i,(i-1)*step-q);

setlin_grid_exp(q,m)=
{ my(step=2*q/(m-1),vex=powers(exp(step),(m-1)\2),w=vector(m));
  w[(m+1)\2]=1;
  for(i=(m+3)\2,m,
    my(t1=vex[i-(m-1)\2]);w[i]=t1;w[m+1-i]=1/t1);
  w;
}

set_m_and_h_values(q)=
{ my(B=getlocalbitprec(),h=Pi^2/(4*B*log(2)),m=2*floor(q/h)+1);
  [m,2*q/(m-1)]; }

init(s,a,lam,al=0,num_of_poles=1)=
{
  my(eps=exp(I*Pi/4),[n0,r0]=build_n0_r0(s,a,lam));
  my([n1,r1]=build_n1_r1(s,a,lam),[n2,r2]=build_n2_r2(s,a,lam));
  if(!al,al=if(abs(imag(s))<100,1/4,1));
  my(q=set_q_value([n0,r0,al/eps,a],[n1,r1,al*eps,lam],[n2,r2,al*eps,lam],s,a,lam,al));
  my([m,h]=set_m_and_h_values(q),lin_grid=setlin_grid_exp(q,m));
/*  my([m,h]=set_m_and_h_values(q),lin_grid=setlin_grid(q,m)); */
  return([[n0,r0,al/eps,a,h],[n1,r1,al*eps,lam,h],[n2,r2,al*eps,lam,h],lin_grid,num_of_poles,setlin_grid(q,m)]);
}

selsm.n0=selsm[1];
selsm.h=selsm[5];

lerch_ours(sel,s,a,lam)=
{
  my([selsm0,selsm1,selsm2,lin_grid,num_of_poles,linold]=sel);  
  my(series_and_residues_h0=series_h0(selsm0.n0,s,a,lam)+series_residues_h0(num_of_poles,selsm0,s,a,lam));
  my(val_h0=integral_h0(lin_grid,selsm0,s,a,lam)+series_and_residues_h0);
  my(val_h0_old=integral_h0_old(linold,selsm0,s,a,lam)+series_and_residues_h0);
print(series_and_residues_h0);
  print("d0 = ",val_h0_old-val_h0);
  my(series_and_residues_h1=series_h1(selsm1.n0,s,a,lam)+series_residues_h1(num_of_poles,selsm1,s,a,lam));
  my(val_h1=integral_h1(lin_grid,selsm1,s,a,lam)+series_and_residues_h1);
  my(val_h1_old=integral_h1_old(linold,selsm1,s,a,lam)+series_and_residues_h1);
  print("d1 = ",val_h1_old-val_h1);
  my(series_and_residues_h2=series_h2(selsm2.n0,s,a,lam)+series_residues_h2(num_of_poles,selsm2,s,a,lam));
  my(val_h2=integral_h2(lin_grid,selsm2,s,a,lam)+series_and_residues_h2);
  my(val_h2_old=integral_h2_old(linold,selsm2,s,a,lam)+series_and_residues_h2);
  print("d2 = ",val_h2_old-val_h2);  
  return(val_h0_old+val_h1_old+val_h2_old);
}

RZlerch(s,a,lam,al=1,num_of_poles=1)=
{
  my(B=getlocalbitprec(),NB=B+64,val,sel);
  if(imag(a)||imag(lam),error("a or lam nonreal not yet implemented"));
  if(a<=0,return(exp(2*Pi*I*lam)*RZlerch(s,a+1,lam)+a^(-s)));
  if(a>1,return(exp(-2*Pi*I*lam)*(RZlerch(s,a-1,lam)-(a-1)^(-s))));
  if(imag(s)<0,
    localbitprec(NB);
    a=bitprecision(a,NB);lam=bitprecision(frac(lam),NB);
    s=bitprecision(s,NB);
    sel=init(s,a,lam,al,num_of_poles);
    val=lerch_ours(sel,s,a,lam),
    val=conj(RZlerch(conj(s),a,frac(-lam),al,num_of_poles)));
  return(bitprecision(val,B));
}

RZhurwitz(s,a)=RZlerch(s,a,0,1,1);

RZdirichlet(s,chi)=
{
  my(m=#chi);
  m^(-s)*sum(k=1,m+1,chi[k%m+1]*RZhurwitz(s,k/m));
}

RZzeta(s)=RZlerch(s,0,0,1,1);

