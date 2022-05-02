refine(L) =
{ my(ll = #L, LN = vector(2 * ll - 1));
  for (i = 1, ll - 1, LN[2 * i - 1] = L[i]; LN[2 * i] = (L[i] + L[i + 1]) / 2);
  LN[2 * ll - 1] = L[ll];
  return (LN);
}

ingadapt(f, L) =
{ my(B = getlocalbitprec(), Rold = 0, Rnew, ct = 0);
  my(tab = intnumgaussinit((B >> 1) + 60));
  while(ct < 10,
    Rnew = sum(i = 1, #L - 1, intnumgauss(t = L[i], L[i + 1], f(t), tab));
    if (ct && exponent(Rnew - Rold) - exponent(Rnew) < 10 - B, return(Rnew));
    ct++; Rold = Rnew; L = refine(L));
  error("too many iterations in ingadapt");  
}

innadapt(f, a, b) =
{ my(tab = intnuminit(0, b), B=getlocalbitprec(), Rold, Rnew, m = 0);
  Rold = intnum(t = a, b, f(t), tab);
  while(m < 10,
    m++; tab = intnuminit(0, b, m); Rnew = intnum(t = a, b, f(t), tab);
    if (exponent(Rnew - Rold) - exponent(Rnew) < 10 - B, return(Rnew));
    Rold = Rnew);
  error("too many iterations in innadapt");
}

lerch(z, s, a) =
{
  my (B = getlocalbitprec(), MB = 3 - B, NB, g, h, L, Is, J, rs);
  my (isreal, residue, left, right, top, c, w);
  if (exponent(z) < MB, return (a^(-s)));
  if (exponent(z - 1) < MB, return (zetahurwitz(s, a)));
  if (abs(z) < 0.9, return (suminf(n = 0, z^n * (n + a)^(-s))));
  if (real(a) < 2, return (z * lerch(z, s, a + 1) + a^(-s)));
  NB = ceil(B + Pi*abs(imag(s))); localbitprec(NB);
  z = bitprecision(z, NB); s = bitprecision(s, NB); a = bitprecision(a, NB);
  g = (t -> t^(s - 1) * exp(-a * t) / (1 - z * exp(-t)));
  h = (t -> (-t)^(s - 1) * exp(-a * t) / (1 - z * exp(-t)));
  L = log(z); rs = round(real(s));
  if (exponent(s - rs) < MB && rs >= 1,
     if (abs(imag(L)) < 1/4 && real(L) >= 0,
        Is = if (imag(z) <= 0, I, -I);
        J = ingadapt(g, [0, Is, Is + abs(L) + 1, abs(L) + 1]) +
            innadapt(g, abs(L) + 1, [oo, real(a)]),
        J = innadapt(g, 0, [oo, real(a)]));
     return (J / gamma(s));
  );
  if (real(L) < -1/2,
     residue = 0; c = min(abs(real(L))/ 2, 1);
     left = right = top = c,
     if (abs(imag(L)) > 1/2,
        residue = 0; c = min(abs(imag(L))/ 2, 1);
        left = right = top = c,
        residue = (-L)^s / L / z^a;
        left = max(0, -real(L)) + 1;
        top = abs(imag(L)) + 1; right = abs(L) + 1));
  isreal = (exponent(imag(z)) < MB && real(z) < 1 && exponent(imag(s)) < MB && exponent(imag(a)) < MB && real(a) > 0);
  w = exp(Pi * I *(s - 1));
  J = 0;
  if (isreal,
    J += 2 * I * imag(ingadapt(g, [right, right + top * I, -left + top * I]) / w);
    J += 2 * I * imag(ingadapt(h, [-left + top * I, -left]));
    J += innadapt(g, right, [oo, real(a)]) * (w - 1 / w),
    J += ingadapt(g, [right, right + top * I, -left + top * I]) / w;
    J += ingadapt(h, [-left + top * I, -left - top * I]);
    J += ingadapt(g, [-left - top * I, right - top * I, right]) * w;
    J += innadapt(g, right, [oo, real(a)]) * (w - 1 / w));
  return (-gamma(1 - s) * (J / (2 * Pi * I) + residue));
}

lerchzeta2(s, a, lam)=lerch(exp(2*Pi*I*lam), s, a);

/*
 lerch(z,-k,a)=
 -1/(z-1)*sum(q=0,k,(z/(z-1))^q*sum(j=0,q,(-1)^j*(j+a)^k*binomial(q,j)))
 zetahurwitz(-k,a)=-B(k+1,a)/(k+1)
*/
