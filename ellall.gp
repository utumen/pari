ellKp(k)=ellK(sqrt(1-k^2));
ellnome(k)=exp(-Pi*ellKp(k)/ellK(k));
/* gives sn,cn,dn */

clear(x)=
{ my(B=getlocalbitprec());
  return(if(exponent(imag(x))<20-B,real(x),x)); }
  
theta1(q,z)=
{ my(S,tau=log(q)/(I*Pi),r,taup);
  S=1;
  while(imag(tau)<1/2,
   r=floor(real(tau)+1/2);
   z-=r;S*=exp(r*I*Pi/4);
   taup=-1/tau;S*=-I*exp(I*taup*z^2/Pi)/sqrt(-I*tau);
   z*=taup;tau=taup
  );
  clear(S*theta(exp(Pi*I*tau),z)); }

theta2(q,z)=theta1(q,z+Pi/2);
theta3(q,z)=
{ my(tau=log(q)/(I*Pi));
  clear(exp(I*(z+Pi*tau/4))*theta2(q,z+Pi*tau/2)); }
theta4(q,z)=theta3(q,z+Pi/2);

elljacobi(z,k)=
{
  my(zet=Pi/2*z/ellK(k),q=ellnome(k));
  my(T1=theta1(q,zet),T2=theta2(q,zet),T3=theta3(q,zet),T4=theta4(q,zet));
  my(Z2=theta2(q,0),Z3=theta3(q,0),Z4=theta4(q,0));
  [Z3/Z2*T1/T4,Z4/Z2*T2/T4,Z4/Z3*T3/T4];
}

ellsn(z,k)=elljacobi(z,k)[1];
ellns(z,k)=1/elljacobi(z,k)[1];
ellcn(z,k)=elljacobi(z,k)[2];
ellnc(z,k)=1/elljacobi(z,k)[2];
elldn(z,k)=elljacobi(z,k)[3];
ellnd(z,k)=1/elljacobi(z,k)[3];
ellsd(z,k)=my([S,C,D]=elljacobi(z,k));S/D;
ellds(z,k)=my([S,C,D]=elljacobi(z,k));D/S;
ellcd(z,k)=my([S,C,D]=elljacobi(z,k));C/D;
elldc(z,k)=my([S,C,D]=elljacobi(z,k));D/C;
ellsc(z,k)=my([S,C,D]=elljacobi(z,k));S/C;
ellcs(z,k)=my([S,C,D]=elljacobi(z,k));C/S;

/*
 Comment: elleps can be define in terms of theta functions and their
 derivatives. Can ellam also ?
 ellam can be defined with an arcsin. Can elleps also ?
 */
