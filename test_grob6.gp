\\ test_fglm.gp
fglm_test(V, ord_from, ord_to, p) = {
  my(G_from = groebner(V, ord_from, p));
  my(G_to   = groebner(V, ord_to,   p));
  my(G_fglm = ideal_fglm(G_from, ord_from, ord_to, p));
  if (!gb_bases_equal(G_fglm, G_to, ord_to, p),
    printf("FAIL: V=%Ps  ord %d->%d  p=%d\n", V, ord_from, ord_to, p);
    printf("  direct: %Ps\n", G_to);
    printf("  fglm:   %Ps\n", G_fglm)
  ,
    printf("ok: %d vars, deg=%d, p=%d\n",
           #variables(V), ideal_degree(G_from, ord_from, p), p)
  );
}

\\ Your example
fglm_test([x*y+y*z-z^2, x*z+y-z^2, x-z^2+z], 2, 0, 0);

\\ Simple 2-variable cases
fglm_test([x^2-1, y^2-1], 2, 0, 0);
fglm_test([x^2+y^2-1, x*y], 2, 0, 0);

\\ Finite field
fglm_test([x^2-1, y^2-1], 2, 0, 7);
fglm_test([x*y+y*z-z^2, x*z+y-z^2, x-z^2+z], 2, 0, 7);

\\ Higher degree / more variables
fglm_test([w+x+y+z, w*x+x*y+y*z+z*w, w*x*y+x*y*z+y*z*w+z*w*x, w*x*y*z-1], 2, 0, 0);

\\ Multiplicity
fglm_test([(x-1)^2*(x+1), (y-1)^3], 2, 0, 0);
