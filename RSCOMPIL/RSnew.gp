ph(t)=t-1-log(t);
par(t)=my(B=getlocalbitprec());I*t+if(exponent(t)>-B/4,t*cotan(t),1-t^2/3-t^4/45);
sq(s,t)=sqrt(Pi*s*t/(2*I));
M(s)=floor(real(sqrt(s/(2*Pi*I))));
f(s)=exp(s/2)*(2*Pi*I/s)^(s/2);
igr(s,t)=exp(s/2*ph(t))/t*sq(s,t)/sin(sq(s,t));
di(t)=my(B=getlocalbitprec(),c);I+if(exponent(t)>-B/3,c=cotan(t);c-t*(1+c*c),-2/3*t-4/45*t^3);
igr2(s,t)=igr(s,par(t))*di(t);
J(s,m)=my(tab=intnuminit(0,1,m));intnum(t=-0.2,0,igr2(s,t),tab)+intnum(t=0,0.2,igr2(s,t),tab);
q(s,m)=my(N=M(s));sum(n=1,N,n^(-s))-f(s)/(4*I*Pi)*J(s,m);
g(s)=-s/2*log(Pi)+lngamma(s/2);
ch(s)=exp(g(1-s)-g(s));
Z(s,m=8)=my(S=q(s,m),S1=if(real(s)==1/2,S,q(1-conj(s))));S+ch(s)*conj(S1);

rec(t,U)=my(c=cotan(t));t-(log(t/sin(t))+1-t*c-U)/(1/t-2*c+t*(1+c^2));
v(t)=log(t/sin(t))+1-t*cotan(t);
find(u)=my(U=u^2,t=Pi*(1-1/U));for(i=1,20,t=rec(t,U));t;
