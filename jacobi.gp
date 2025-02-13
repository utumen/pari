install(thetaprime,GGLDGp);
ellnome(k)=exp(-Pi*ellK(sqrt(1-k^2))/ellK(k));
elltau(k)=(I/2)*ellK(sqrt(1-k^2))/ellK(k);
ellnominv(q)=
{ my(tau=log(q)/(2*Pi*I),T=thetanull(tau,0));
  (T[3]/T[1])^2; }
elleps_i(z,k,fl)=
{ my(tau=elltau(k),Z32=thetanull(tau,3)^2,ksi=z/Z32);
  my(T4=theta(ksi,tau,4),T4D=thetaprime(ksi,tau,1,4));
  my(ZJ=T4D/(Z32*T4));if(!fl,return(ZJ));
  ZJ+z*ellE(k)/ellK(k); }
elleps(z,k)=elleps_i(z,k,1);
ellzetajac(z,k)=elleps_i(z,k,0);
ellam(z,k)=
{ my(K2=2*ellK(k),r=floor((K+real(z))/K2));
  my(tmp=elljacobi(z-r*K2,k));
  arg(tmp[2]+I*tmp[1])+Pi*r; }
ellcoam(z,k)=ellam(ellK(k)-z,k);
ellsn(z,k)=elljacobi(z,k)[1];
ellns(z,k)=1/elljacobi(z,k)[1];
ellcn(z,k)=elljacobi(z,k)[2];
ellnc(z,k)=1/elljacobi(z,k)[2];
elldn(z,k)=elljacobi(z,k)[3];
ellnd(z,k)=1/elljacobi(z,k)[3];
ellsd(z,k)=my(J=elljacobi(z,k));J[1]/J[3];
ellds(z,k)=my(J=elljacobi(z,k));J[3]/J[1];
ellcd(z,k)=my(J=elljacobi(z,k));J[2]/J[3];
elldc(z,k)=my(J=elljacobi(z,k));J[3]/J[2];
ellsc(z,k)=my(J=elljacobi(z,k));J[1]/J[2];
ellcs(z,k)=my(J=elljacobi(z,k));J[2]/J[1];
