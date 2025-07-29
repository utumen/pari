
#if 0
static GEN
enumvec(GEN B, GEN A, long prec)
{
  pari_sp av;
  long i, j, k, n, L, ct;
  GEN u, bx, n2bx, x, l, S;
  n = lg(gel(B, 1)) - 1;
  u = matid(n);
  bx = cgetg(n+1, t_VEC);
  for (i = 1; i <= n; i++)
  {
    GEN s = gen_0;
    for (j = 1; j <= i - 1; j++)
      gcoeff(u, i, j) = gadd(gdiv(gmul(shallowtrans(gel(B, i)), gel(bx, j)), gnorml2(gel(bx, j))), real_0(prec));
    for (j = 1; j <= i - 1; j++)
      s = gadd(s, gmul(gcoeff(u, i, j), gel(bx, j)));
    gel(bx, i) = gsub(gel(B, i), s);
  }
  n2bx = cgetg(n+1, t_VEC);
  for (j = 1; j <= n; j++) gel(n2bx, j) = gnorml2(gel(bx, j));
  x = zero_Flv(n); l = zerovec(n); k = 1; L = 1000;
  S = zerovec(L); ct = 0;
  av = avma;
  while (k <= n)
  {
    GEN t = gen_0, v, v2;
    for (j = k + 1; j <= n; j++)
      t = gadd(t, gmulsg(x[j], gcoeff(u, j, k)));
    gel(l, k) = gmul(gsqr(gaddsg(x[k], t)), gel(n2bx, k));
    if ((k == 1) && (gcmp(vecsum(l), A) <= 0))
    {
      v = zerovec(n);
      for (j = 1; j <= n; j++)
        v = gadd(v, gmulsg(x[j], shallowtrans(gel(B, j))));
      ct++; gel(S, ct) = v;
      if (ct == L)
      {
        GEN S1;
        L*=2; S1 = zerovec(L);
        for (j = 1; j <= ct; j++) gel(S1, j) = gel(S, j);
        S = S1;
      }
      x[1]++;
    }
    v = myvecsum(l, k);
    if ((k != 1) && (gcmp(v, A) <= 0))
    {
      pari_sp av3 = avma;
      k--; t = gen_0;
      for (j = k + 1; j <= n; j++)
        t = gadd(t, gmulsg(x[j], gcoeff(u, j, k)));
      v2 = k < n ? myvecsum(l, k+1) : gen_0;
      x[k] = itos(gceil(gsub(gneg(t), gsqrt(gdiv(gsub(A, v2), gel(n2bx, k)), prec))));
      set_avma(av3);
    }
    if (gcmp(v, A) > 0)
    {
      k++; if (k > n) break;
      x[k]++;
    }
    if (gc_needed(av, 1)) gc_all(av, 3, &x, &l, &S);
  }
  setlg(S, ct + 1);
  return S;
}

GEN
polredjoux(GEN f, GEN Bfg, GEN c, long fl, long prec)
{
  pari_sp av = avma, av2;
  GEN K, KN, b, bestT, sqrt2 = gsqrt(gen_2, prec), best = powuu(10, 100);
  GEN r1r2, Zk, E, nbig, tmp;
  double Bound;
  long r1, r2, n, k, k1, k2, i, Bf = Bfg ? itos(Bfg): 0;
  long DEBUG = fl&3L, DEBB = fl&4L;
  K = nfinit(mkvec2(f, stoi(1000000)), prec);
  if (!gequal1(pollead(f, -1))) K = gel(K, 1);
  r1r2 = member_sign(K); r1 = itos(gel(r1r2, 1)); r2 = itos(gel(r1r2, 2));
  n = r1 + 2*r2; nbig = gmulgs(sstoQ(11, 10), n); Zk = member_zk(K);
  E = cgetg(n + 1, t_VEC);
  for (i = 1; i <= n; i++)
    gel(E, i) = nfeltembed(K, gel(Zk, i), NULL, prec);  
  KN = mkvec3(stoi(r1), stoi(r2), E);
  Bound = Bf + n + 0.5*log(n + 1.)/rtodbl(glog(c, prec));
  if (DEBUG) pari_printf("Initial bound = %lf\n", Bound);
  bestT = gen_0; k = 0;
  while (k < Bound)
  {
    b = zero_Flv(n);
    k2 = r2 > 0 ? k/2 : 0;
    k1 = k - 2*k2; b[1] = k1;
    if (r2 > 0) { b[r1 + 1] = k2; b[(r1 + 1) + r2] = k2; }
    if (DEBB) pari_printf("%Ps: %Ps\n", mkvecsmall3(k, k1, k2), b);
    av2 = avma;
    while (1)
    {
      GEN B, S, data;
      B = gmul(weighted_lattice(n, KN, b, c, prec), real_1(prec));
      S = enumvec(B, nbig, prec);
      data = mkvec4(mkvecsmall2(r1, r2), b, c, sqrt2);
      if (DEBUG == 3) pari_printf("%ld ", lg(S) - 1);
      for (i = 1; i < lg(S); i++)
      {
        GEN TN = treats(gel(S, i), data, prec);
        if (TN && gcmp(gel(TN, 2), best) < 0)
        {
          best = gel(TN, 2); bestT = gel(TN, 1);
          if (DEBUG) pari_printf("\t%Ps %Ps\n", b, bestT);
        }
      }
      tmp = nextb(b, r1, r2, k, k1, k2);
      b = gel(tmp, 1); k1 = itos(gel(tmp, 2)); k2 = itos(gel(tmp, 3));
      if (DEBB) pari_printf("%Ps: %Ps\n", mkvecsmall3(k, k1, k2), b);
      if (gequal(b, mkvecsmall(-1))) break;
      if (gc_needed(av2, 1)) gc_all(av2, 3, &b, &best, &bestT);
    }
    k++; if (r1 == 0) k++;
    if (DEBUG) pari_printf("k = %ld\n", k);
  }
  if (polisirreducible(bestT)) return gc_GEN(av, bestT);
  return gc_INT(av, gen_0);
}
#endif

GEN
polredjouxold(GEN f, GEN Bfg, GEN c, long fl, long prec)
{
  pari_sp av = avma, av2;
  GEN K, KN, b, bestT, sqrt2 = gsqrt(gen_2, prec), best = powuu(10, 100);
  GEN r1r2, Zk, E, nbig, tmp;
  double Bound;
  long r1, r2, n, k, k1, k2, i, Bf = Bfg ? itos(Bfg): 0;
  long DEBUG = fl&3L, DEBB = fl&4L;
  K = nfinit(mkvec2(f, stoi(1000000)), prec);
  if (!gequal1(pollead(f, -1))) K = gel(K, 1);
  r1r2 = member_sign(K); r1 = itos(gel(r1r2, 1)); r2 = itos(gel(r1r2, 2));
  n = r1 + 2*r2; nbig = gmulgs(sstoQ(11, 10), n); Zk = member_zk(K);
  E = cgetg(n + 1, t_VEC);
  for (i = 1; i <= n; i++)
    gel(E, i) = nfeltembed(K, gel(Zk, i), NULL, prec);  
  KN = mkvec3(stoi(r1), stoi(r2), E);
  Bound = Bf + n + 0.5*log(n + 1.)/rtodbl(glog(c, prec));
  if (DEBUG) pari_printf("Initial bound = %lf\n", Bound);
  bestT = gen_0; k = 0;
  while (k < Bound)
  {
    b = zero_Flv(n);
    k2 = r2 > 0 ? k/2 : 0;
    k1 = k - 2*k2; b[1] = k1;
    if (r2 > 0) { b[r1 + 1] = k2; b[(r1 + 1) + r2] = k2; }
    if (DEBB) pari_printf("%Ps: %Ps\n", mkvecsmall3(k, k1, k2), b);
    av2 = avma;
    while (1)
    {
      GEN B, data, TN;
      B = gmul(weighted_lattice(n, KN, b, c, prec), real_1(prec));
      data = mkvec4(mkvecsmall2(r1, r2), b, c, sqrt2);
      TN = enumvec(B, nbig, data, prec);
      if (TN && gcmp(gel(TN, 2), best) < 0)
      {
        best = gel(TN, 2); bestT = gel(TN, 1);
        if (DEBUG) pari_printf("\t%Ps %Ps\n", b, bestT);
      }
      tmp = nextb(b, r1, r2, k, k1, k2);
      b = gel(tmp, 1); k1 = itos(gel(tmp, 2)); k2 = itos(gel(tmp, 3));
      if (DEBB) pari_printf("%Ps: %Ps\n", mkvecsmall3(k, k1, k2), b);
      if (gequal(b, mkvecsmall(-1))) break;
      if (gc_needed(av2, 1)) gc_all(av2, 3, &b, &best, &bestT);
    }
    k++; if (r1 == 0) k++;
    if (DEBUG) pari_printf("k = %ld\n", k);
  }
  if (polisirreducible(bestT)) return gc_GEN(av, bestT);
  return gc_INT(av, gen_0);
}

GEN
treatk(long k, GEN r1r2fls, GEN KNcns, GEN best, long prec)
{
  pari_sp av = avma, av2;
  GEN KN = gel(KNcns, 1), c = gel(KNcns, 2), nbig = gel(KNcns, 3);
  GEN sqrt2 = gel(KNcns, 4), b, bestT = NULL;
  long r1 = r1r2fls[1], r2 = r1r2fls[2], n = r1 + 2*r2;
  long DEBUG = r1r2fls[3], DEBB = r1r2fls[4];
  long k2 = r2 > 0 ? k/2 : 0, k1 = k - 2*k2;
  if (DEBUG) pari_printf("k = %ld\n", k);
  b = zero_Flv(n); b[1] = k1;
  if (r2 > 0) { b[r1 + 1] = k2; b[(r1 + 1) + r2] = k2; }
  if (DEBB) pari_printf("%Ps: %Ps\n", mkvecsmall3(k, k1, k2), b);
  av2 = avma;
  while (1)
  {
    GEN B, data, TN, tmp;
    B = gmul(weighted_lattice(n, KN, b, c, prec), real_1(prec));
    data = mkvec4(mkvecsmall2(r1, r2), b, c, sqrt2);
    TN = enumvec(B, nbig, data, prec);
    if (TN && gcmp(gel(TN, 2), best) < 0)
    {
      best = gel(TN, 2); bestT = gel(TN, 1);
      if (DEBUG) pari_printf("\t%Ps %Ps\n", b, bestT);
    }
    tmp = nextb(b, r1, r2, k, k1, k2);
    b = gel(tmp, 1); k1 = itos(gel(tmp, 2)); k2 = itos(gel(tmp, 3));
    if (DEBB) pari_printf("%Ps: %Ps\n", mkvecsmall3(k, k1, k2), b);
    if (gequal(b, mkvecsmall(-1))) break;
    if (gc_needed(av2, 1)) gc_all(av2, 3 - !bestT, &b, &best, &bestT);
  }
  if (bestT) return gc_GEN(av, mkvec2(bestT, best));
  set_avma(av); return NULL;
}

GEN
treatknew(long k, GEN r1r2fls, GEN KNcns, GEN best, long prec)
{
  pari_sp av = avma, av2;
  GEN KN = gel(KNcns, 1), c = gel(KNcns, 2), nbig = gel(KNcns, 3);
  GEN sqrt2 = gel(KNcns, 4), bestT = NULL, ALLb;
  long r1 = r1r2fls[1], r2 = r1r2fls[2], n = r1 + 2*r2, i;
  long DEBUG = r1r2fls[3];
  if (DEBUG) pari_printf("k = %ld\n", k);
  ALLb = makeb(r1, r2, k);
  av2 = avma;
  for (i = 1; i < lg(ALLb) - 1; i++)
  {
    GEN b = gel(ALLb, i), B, data, TN;
    B = gmul(weighted_lattice(n, KN, b, c, prec), real_1(prec));
    data = mkvec4(mkvecsmall2(r1, r2), b, c, sqrt2);
    TN = enumvec(B, nbig, data, prec);
    if (TN && gcmp(gel(TN, 2), best) < 0)
    {
      best = gel(TN, 2); bestT = gel(TN, 1);
      if (DEBUG) pari_printf("\t%Ps %Ps\n", b, bestT);
    }
    if (gc_needed(av2, 1)) gc_all(av2, 2 - !bestT, &best, &bestT);
  }
  if (bestT) return gc_GEN(av, mkvec2(bestT, best));
  set_avma(av); return NULL;
}

