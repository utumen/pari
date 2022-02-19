lerch(z, s, a) =
{
  my (B = getlocalbitprec(), g, h, L, Is, J, rs);
  my (isreal, residue, left, right, top, c, w, tabg, tabi);
  if (exponent(z) < -B, return (a^(-s)));
  if (exponent(z - 1) < -B, return (zetahurwitz(s, a)));
  if (real(a) < 2, return (z * lerch(z, s, a + 1) + a^(-s)));
  if (abs(z) < 0.9, return (suminf(n = 0, z^n * (n + a)^(-s))));
  tabg = intnumgaussinit(); tabi = intnuminit(0, [oo, real(a)]);
  g = (t -> t^(s - 1) * exp(-a * t) / (1 - z * exp(-t)));
  h = (t -> (-t)^(s - 1) * exp(-a * t) / (1 - z * exp(-t)));
  L = log(z); rs = round(real(s));
  if (exponent(s - rs) < -B && rs >= 1,
     if (abs(imag(L)) < 0.25 && real(L) >= 0,
        Is = if (imag(z) <= 0.0, I, -I);
        J = intnumgauss(t = 0, Is, g(t), tabg) +
            intnumgauss(t = Is, Is + abs(L) + 1, g(t), tabg) +
            intnumgauss(t = Is + abs(L) + 1, abs(L) + 1, g(t), tabg) +
            intnum(t = abs(L) + 1, [oo, real(a)], g(t), tabi),
        J = intnum(t = 0, [oo, real(a)], g(t), tabi));
     return (J * gamma(s));
  );
  if (real(L) < -0.5,
     residue = 0; c = min(abs(real(L))/ 2, 1);
     left = right = top = c,
     if (abs(imag(L)) > 0.5,
        residue = 0; c = min(abs(imag(L))/ 2, 1);
        left = right = top = c,
        residue = (-L)^s / L / z^a;
        left = max(0, -real(L)) + 1;
        top = abs(imag(L)) + 1; right = abs(L) + 1));
  isreal = (exponent(imag(z)) < -B && real(z) < 1 && exponent(imag(s)) < -B && exponent(imag(a)) < -B && real(a) > 0);
  w = (-1)^(s - 1);
  J = 0;
  if (isreal,
    J += 2 * I * imag(intnumgauss(t = right, right + top * I, g(t), tabg) / w);
    J += 2 * I * imag(intnumgauss(t = right + top * I, -left + top * I, g(t), tabg) / w);
    J += 2 * I * imag(intnumgauss(t = -left + top * I, -left, h(t), tabg));
    J += intnum(t = right, [oo, real(a)], g(t), tabi) * (w - 1 / w),
    J += intnumgauss(t = right, right + top * I, g(t), tabg) / w;
    J += intnumgauss(t = right + top *I, -left + top * I, g(t), tabg) / w;
    J += intnumgauss(t = -left + top * I, -left - top * I, h(t), tabg);
    J += intnumgauss(t = -left - top * I, right - top * I, g(t), tabg) * w;
    J += intnumgauss(t = right - top * I, right, g(t), tabg) * w;
    J += intnum(t = right, [oo, real(a)], g(t), tabi) * (w - 1 / w));
  J = J / (2 * Pi * I) + residue;
  J = -gamma(1 - s) * J;
  return (J);
}

           
lerch2(z, s, a) =
{
  my (B = getlocalbitprec(), g, h, L, Is, J, rs);
  my (isreal, residue, left, right, top, c, w, tabg, tabi);
  if (exponent(z) < -B, return (a^(-s)));
  if (exponent(z - 1) < -B, return (zetahurwitz(s, a)));
  if (real(a) < 2, return (z * lerch2(z, s, a + 1) + a^(-s)));
  if (abs(z) < 0.9, return (suminf(n = 0, z^n * (n + a)^(-s))));
  tabg = intnuminit(0, 1); tabi = intnuminit(0, [oo, real(a)]);
  g = (t -> t^(s - 1) * exp(-a * t) / (1 - z * exp(-t)));
  h = (t -> (-t)^(s - 1) * exp(-a * t) / (1 - z * exp(-t)));
  L = log(z); rs = round(real(s));
  if (exponent(s - rs) < -B && rs >= 1,
     if (abs(imag(L)) < 0.25 && real(L) >= 0,
        Is = if (imag(z) <= 0.0, I, -I);
        J = intnum(t = 0, Is, g(t), tabg) +
            intnum(t = Is, Is + abs(L) + 1, g(t), tabg) +
            intnum(t = Is + abs(L) + 1, abs(L) + 1, g(t), tabg) +
            intnum(t = abs(L) + 1, [oo, real(a)], g(t), tabi),
        J = intnum(t = 0, [oo, real(a)], g(t), tabi));
     return (J * gamma(s));
  );
  if (real(L) < -0.5,
     residue = 0; c = min(abs(real(L))/ 2, 1);
     left = right = top = c,
     if (abs(imag(L)) > 0.5,
        residue = 0; c = min(abs(imag(L))/ 2, 1);
        left = right = top = c,
        residue = (-L)^s / L / z^a;
        left = max(0, -real(L)) + 1;
        top = abs(imag(L)) + 1; right = abs(L) + 1));
  isreal = (exponent(imag(z)) < -B && real(z) < 1 && exponent(imag(s)) < -B && exponent(imag(a)) < -B && real(a) > 0);
  w = (-1)^(s - 1);
  J = 0;
  if (isreal,
    J += 2 * I * imag(intnum(t = right, right + top * I, g(t), tabg) / w);
    J += 2 * I * imag(intnum(t = right + top * I, -left + top * I, g(t), tabg) / w);
    J += 2 * I * imag(intnum(t = -left + top * I, -left, h(t), tabg));
    J += intnum(t = right, [oo, real(a)], g(t), tabi) * (w - 1 / w),
    J += intnum(t = right, right + top * I, g(t), tabg) / w;
    J += intnum(t = right + top *I, -left + top * I, g(t), tabg) / w;
    J += intnum(t = -left + top * I, -left - top * I, h(t), tabg);
    J += intnum(t = -left - top * I, right - top * I, g(t), tabg) * w;
    J += intnum(t = right - top * I, right, g(t), tabg) * w;
    J += intnum(t = right, [oo, real(a)], g(t), tabi) * (w - 1 / w));
  J = J / (2 * Pi * I) + residue;
  J = -gamma(1 - s) * J;
  return (J);
}

           
