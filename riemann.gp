/* Riemann--Siegel for a primitive quadratic character (D/.). */
/* The heuristics are the increase in lim and the value of the 
   working accuracy NEWB. */

WARN = 1;

install(gsincos,"vG&&p");
install(RgX_unscale,"GG");

cot4(x,k,m)=
{ my(s,c);
  gsincos(x,s,c);
  if(m%2,my(si=2/s,ci=2/c);return(si+(-1)^((k-m)/2)*ci));
  return(if((k-m)%4==0,4*c/s,4/s));
}

mygauss(D, k, vm) =
{ my(m = abs(D),R);
  R=exp(Pi*I*k^2/(8*m))*sum(n=1,m,kronecker(D,n)*vm[(n*(n-k))%(2*m)+1],0);
  return(if(exponent(R)<-30,0,R));
}

RSold(D, s, newlim = 0, stop = 0) =
{
  my(B = getlocalbitprec(), NEWB, BDEN, sig, t, m = abs(D), a, N, u, m2pi);
  my(S1, S2, T1, T2, F2, F3, pol, G, vecpk, scal, ind, need, kinit);
  my(vecco, vecher, vck, veca, vt1, vt2, ef2, vsq, vm, lim, emin, tmp);
  localbitprec(32); tv=getwalltime();
  if (newlim, lim = newlim,
    lim = 1 + max(2,ceil(2*B*log(2)/log(imag(s)/(2*Pi*m)))));
  if (stop, print("lim = ",lim));
  if (m > 10, my(sq = sqrtint(m)); lim += (sq * lim) \ (B - sq) + 1);
  lim += 3;
  NEWB = B + 6 * lim * log(lim) + 32;
  localbitprec(NEWB);
  tmp = 2 * (sqrt(imag(s)/(2*Pi*m))-m/4);
  tmp = abs(tmp-round(tmp));if(stop, print("etmp = ", -exponent(tmp)));
  BDEN = B + exponent(tmp);
  if(BDEN < 12,error("Riemann--Siegel too close to a singular value"));
  NEWB -= lim * exponent(tmp); NEWB *= B / BDEN;
  if (stop, print("NEWB = ", NEWB));
  localbitprec(NEWB); s = bitprecision(s, NEWB);
  sig = real(s); t = imag(s);
  m2pi = 2*Pi*m; a = sqrt(t / m2pi); N = m*round(a);
  u = m * (a + 'x + O('x^(3*lim + 1)));
  F2 = exp((I*t - s*log(m*t/(2*Pi)))/2);
  F3 = (-1)^N/2*(1+I*if(m%2,tan(2*Pi*u),-cotan(2*Pi*u)));
  vt1 = parvector(m,n,my(g=kronecker(D,n));if(g,g*exp((2*Pi*I/m)*((u-N-n)^2-n^2/2)),0));
  T1 = F3*vecsum(vt1); if(stop,tv2=getwalltime();print("time T1 = ",tv2-tv);tv=tv2);
  kinit = 2-(m%2);
  vm = rootsof1(2*m);
  vt2 = parvector(m,j,my(k=kinit+2*j-2,g=mygauss(D,k,vm));if(g,g*cot4(kinit*Pi/m*(u-k/4),k,m),0));
  T2 = vecsum(vt2)*I/(8*m); pol = T1 + T2;
  if(stop,tv2=getwalltime();print("time T2 = ",tv2-tv);gettime());
  G = exp(sig*(-'x+'x^2/2)+(sig+m2pi*I*'z^2/'x^2)*sum(j=3,lim+2,(-1)^j*'x^j/j,O('x^(lim+3))));
  G = subst(G,'x,'z*'x); vecpk = Vec(G);
  if(stop,print("time G = ",gettime()));
  scal = sqrt(m2pi/2)*(1-I);
  ef2 = B + exponent(F2);
  vsq = powers(1/scal,3*lim); veca = powers(1/a, lim-1);
  if(stop,print("time vsqveca = ",gettime());tv=getwalltime());
  vecco = parvector(3*lim+1,r,vsq[r]*polcoef(pol,r-1)*(r-1)!);
  if(stop,tv2=getwalltime();print("time vecco = ",tv2-tv);tv=tv2);
/*  vecher = parvector(3*lim+1,r,subst(polhermite(r-1),'x,scal*'z)); */
  vecher = parvector(3*lim+1,r,RgX_unscale(polhermite(r-1,'z),scal));
  if(stop,tv2=getwalltime();print("time vecher = ",tv2-tv);tv=tv2);
  vck = parvector(lim,j,bou(j-1,vecpk,vsq,vecco,vecher,veca));
  if(stop,print("time finbou = ",getwalltime()-tv));
  emin = vecmax(apply(z->exponent(z)+ef2,vck[lim-2..lim]));
  print("emin = ", emin);
  if (emin > 3*B/4,
    print(emin, " bits lost"); error("imag(s) too small for Riemann-Siegel"));
  if (WARN && emin>5,
    print("warning: ", emin, " bits lost; [lim,need,B,NEWB] = ",[lim,(emin*lim)\(B-emin)+1,B,ceil(NEWB)]));
  S2 = vecsum(vck[1..lim-3]);
  if (stop, return(F2*S2));
  localbitprec(B + 32);
  tv2 = getwalltime();
  print("time S = ", tv2 - tv); gettime();
  S1 = if(D == 1, dirpowerssum(N, -s),
           dirpowerssum(N, -s, n -> kronecker(D, n))); 
  print("time dirpow = ", gettime());
  return (S1+F2*S2);
}

RS(D, s, newlim = 0, stop = 0) =
{
  my(B = getlocalbitprec(), NEWB, BDEN, sig, t, m = abs(D), a, N, u, m2pi);
  my(S1, S2, T1, T2, F2, F3, pol, G, vecpk, scal, ind, need, kinit);
  my(vecco, vecher, vck, veca, vt1, vt2, ef2, vsq, vm, lim, emin, eminnew, tmp);
  localbitprec(32); tv=getwalltime();
  if (newlim, lim = newlim,
    lim = 1 + max(2,ceil(2*B*log(2)/log(imag(s)/(2*Pi*m)))));
  if (stop, print("lim = ",lim));
  if (m > 10, my(sq = sqrtint(m)); lim += (sq * lim) \ (B - sq) + 1);
  lim += 3;
  NEWB = B + 3 * lim * log(lim) + 32;
  NEWB /= 1.5; emin = 100;
 while (1,
  NEWB *= 1.5;          
  localbitprec(NEWB);
  tmp = 2 * (sqrt(imag(s)/(2*Pi*m))-m/4);
  tmp = abs(tmp-round(tmp));if(stop, print("etmp = ", -exponent(tmp)));
  BDEN = B + exponent(tmp);
  if(BDEN < 12,error("Riemann--Siegel too close to a singular value"));
  NEWB -= lim * exponent(tmp); NEWB *= B / BDEN;
  if (stop, print("NEWB = ", NEWB));
  localbitprec(NEWB); s = bitprecision(s, NEWB);
  sig = real(s); t = imag(s);
  m2pi = 2*Pi*m; a = sqrt(t / m2pi); N = m*round(a);
  u = m * (a + 'x + O('x^(3*lim + 1)));
  F2 = exp((I*t - s*log(m*t/(2*Pi)))/2);
  F3 = (-1)^N/2*(1+I*if(m%2,tan(2*Pi*u),-cotan(2*Pi*u)));
  vt1 = parvector(m,n,my(g=kronecker(D,n));if(g,g*exp((2*Pi*I/m)*((u-N-n)^2-n^2/2)),0));
  T1 = F3*vecsum(vt1); if(stop,tv2=getwalltime();print("time T1 = ",tv2-tv);tv=tv2);
  kinit = 2-(m%2);
  vm = rootsof1(2*m);
  vt2 = parvector(m,j,my(k=kinit+2*j-2,g=mygauss(D,k,vm));if(g,g*cot4(kinit*Pi/m*(u-k/4),k,m),0));
  T2 = vecsum(vt2)*I/(8*m); pol = T1 + T2;
  if(stop,tv2=getwalltime();print("time T2 = ",tv2-tv);gettime());
  G = exp(sig*(-'x+'x^2/2)+(sig+m2pi*I*'z^2/'x^2)*sum(j=3,lim+2,(-1)^j*'x^j/j,O('x^(lim+3))));
  G = subst(G,'x,'z*'x); vecpk = Vec(G);
  if(stop,print("time G = ",gettime()));
  scal = sqrt(m2pi/2)*(1-I);
  ef2 = B + exponent(F2);
  vsq = powers(1/scal,3*lim); veca = powers(1/a, lim-1);
  if(stop,print("time vsqveca = ",gettime());tv=getwalltime());
  vecco = parvector(3*lim+1,r,vsq[r]*polcoef(pol,r-1)*(r-1)!);
  if(stop,tv2=getwalltime();print("time vecco = ",tv2-tv);tv=tv2);
  vecher = parvector(3*lim+1,r,RgX_unscale(polhermite(r-1,'z),scal));
  if(stop,tv2=getwalltime();print("time vecher = ",tv2-tv);tv=tv2);
  vck = parvector(lim,j,bou(j-1,vecpk,vsq,vecco,vecher,veca));
  if(stop,print("time finbou = ",getwalltime()-tv));
  eminnew = vecmax(apply(z->exponent(z)+ef2,vck[lim-2..lim]));
  if (stop, print("emin = ", eminnew));
  if (emin < 5, break());
  if (eminnew < emin,
    emin = eminnew,
    lim += 5; NEWB = B + 3 * lim * log(lim) + 32;
    NEWB /= 1.5; emin = 100;
  )
 );
  S2 = vecsum(vck[1..lim-3]);
  if (stop, return(F2*S2));
  localbitprec(B + 32);
  tv2 = getwalltime();
  print("time S = ", tv2 - tv); gettime();
  S1 = if(D == 1, dirpowerssum(N, -s),
           dirpowerssum(N, -s, n -> kronecker(D, n))); 
  print("time dirpow = ", gettime());
  return (S1+F2*S2);
}

chis(s, m, e) =
{
  my(T = imag(s), B = getlocalbitprec(), S, NEWB);
  localbitprec(32);
  NEWB = B + log(T * (log(T) - 1)) / log(2);
  localbitprec(NEWB); s = bitprecision(s, NEWB);
  S = lngamma((1 + e - s) / 2) - lngamma((e + s) / 2);
  S += (s - 1 / 2) * log(Pi / m);
  return (bitprecision(exp(S), B));
}

lfunRSgp(D, s) =
{ 
  my(m = abs(D), e = if (D > 0, 0, 1), ga, R, fa);
  fa = chis(s, m, e); R = RS(D, s);
  R = R + fa*conj(if(real(s)!=1/2,RS(D,1-conj(s)),R));
  return (R);
}

lfunhardyRSgp(D, t) =
{
  my(e = if (D > 0, 0, 1), E = (e - 1/2)/4, z = 1/2 + I*t);
  my(m = abs(D), tmp = (z/2)*log(m/Pi)+lngamma((z+e)/2));
  return (exp((t/2)*atan(2*t)-E*log(norm(z))+real(tmp))*real(exp(I*imag(tmp))*lfunRSgp(D, z)));
}

lfunzerosRSgp(D, Tmin, Tmax, divz = 8) =
{
  my(m = abs(D), C = 1 + 2 * log(max(1, 2*m/Pi)), num = 2*Pi/divz);
  my(T = Tmin, T0, s = sign(lfunhardyRSgp(D, T)), w = List([]));
  T0 = T;
  while (T < Tmax,
    T = min(T + num / (log(max(1, T/(2*Pi))) + C), Tmax);
    if (s == sign(lfunhardyRSgp(D, T)), next());      
    listput(~w, solve(t = T0, T, lfunhardyRSgp(D, t)));
    s = -s; T0 = T);      
  return (Vec(w));
}

bou(k,vecpk,vsq,vecco,vecher,veca)=
{
  my(pk=vecpk[k+1],Ck=0);
  for(j=0,(3*k)\2,
    my(jc=3*k-2*j,djk=polcoef(pk,jc)*(vsq[jc+1]>>jc));
    Ck+=djk*vecco[jc+1]; pk-=djk*vecher[jc+1];
  );/* if(k<=3,print([k,Ck])); */
  return (Ck*veca[k+1]);
}

vreshard(m)=
{
  localbitprec(1024);
  vector(20,k,1/2+2*Pi*I*m*(round(sqrt(10^k/(2*Pi*m)))+1/2)^2);
}

vreseasy(m)=
{
  localbitprec(1024);
  vector(20,k,1/2+2*Pi*I*m*(round(sqrt(10^k/(2*Pi*m)))^2));
}

vresmid(m)=
{
  localbitprec(1024);
  vector(20,k,1/2+2*Pi*I*m*(round(sqrt(10^k/(2*Pi*m)))+1/4)^2);
}

