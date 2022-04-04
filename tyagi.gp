chis(s) =
{ my(B = getlocalbitprec(), T = imag(s), G);

  localbitprec(32);
  localbitprec(B + exponent(T * (log(T) - 1)));
  G = lngamma((1 - s) / 2) - lngamma(s / 2);
  localbitprec(B + 32);
  return (exp((s - 1/2) * log(Pi) + G));
}

phiL(h,z0)=(z->-1/(1-exp(2*Pi*I*(z-z0)/h)));
                          
I0(s,al=1,L1=10)=
{
  my(B=getlocalbitprec(),A=B*log(2),h=Pi^2/(4*A),eps=exp(Pi*I/4));
  my(r=sqrt(s/(2*Pi*I)),N=floor(real(r)-imag(r)));
  my(z=(x->N+1/2+al*eps*sinh(x)));
  al*eps*h*sum(n=-L1,L1,my(zn=z(n*h),exzn=exp(I*Pi*zn));exp(I*Pi*zn^2)*zn^(-s)*cosh(n*h)/(exzn-1/exzn));
}

zetaRS(s)=I0(s)+chi(s)*conj(I0(1-conj(s)));
                                
