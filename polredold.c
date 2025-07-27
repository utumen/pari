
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
