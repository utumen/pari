\\ 1. Katsura-n
katsura(n) = {
  my(u = vector(n + 1, i, eval(Str("u", i-1))));
  my(polys = List(), get_u(k) = u[abs(k) + 1]);
  for(i = 0, n - 1,
    my(eq = -get_u(i));
    for(j = -n, n, if(abs(i-j) <= n, eq += get_u(j) * get_u(i-j)));
    listput(polys, eq);
  );
  listput(polys, u[1] + 2*sum(i=2, n+1, u[i]) - 1);
  Vec(polys);
}

eco2(n) = {
  my(u = vector(n, i, eval(Str("u", i))));
  my(polys = List());
  
  \\ Eq 1: Product of all
  listput(polys, prod(i=1, n, u[i]) - 1);

  \\ Eqs 2 to n
  for(i = 1, n - 1,
    my(eq = u[i]);
    my(current_prod = u[i]);
    
    for(j = i + 1, n,
      current_prod *= u[j];
      eq += current_prod;
    );
    
    eq -= (i + 1);
    listput(polys, eq);
  );

  return(Vec(polys));
}
         
\\ 2. ECO-n
eco(n) = {
  my(u = vector(n, i, eval(Str("u", i))));
  my(polys = List());
  listput(polys, prod(i=1, n, u[i]) - 1);
  for(i = 1, n - 1,
    my(eq = u[i]);
    if(i < n-1, for(j = i + 1, n - 1, eq += u[i] * prod(k = i + 1, j, u[k])));
    eq += u[i] * prod(k = i + 1, n, u[k]) - (i + 1);
    listput(polys, eq);
  );
  Vec(polys);
}

\\ 3. Cyclic-n
cyclic(n) = {
  my(u = vector(n, i, eval(Str("u", i))));
  my(polys = List());
  for(k = 1, n - 1,
    my(eq = 0);
    for(i = 1, n,
      my(term = 1);
      for(j = 0, k - 1, term *= u[(i + j - 1) % n + 1]);
      eq += term;
    );
    listput(polys, eq);
  );
  listput(polys, prod(i = 1, n, u[i]) - 1);
  Vec(polys);
}
            
\\ Function to generate the ECO-n benchmark system
\\ n: number of variables/equations
econ_bench(n) = {
    local(vars, eqns, s);
    
    \\ Define variables x1, x2, ..., xn
    vars = vector(n, i, varstr("x", i));
    eqns = List();
    
    \\ Standard ECO-n formulation (often used in POSSO/FRISCO benchmarks)
    \\ Equation 1 to n-1: Sums with decreasing complexity
    for(k=1, n-1,
        s = 0;
        for(i=1, n-k,
            s += vars[i] * vars[i+k];
        );
        \\ Add trailing terms or constants based on the specific ECO variant
        \\ This version follows the standard 'Economic' benchmark structure:
        listput(eqns, s + vars[n-k+1] - 1);
    );
    
    \\ The final equation is usually the product or a large sum
    s = 1;
    for(i=1, n, s *= vars[i]);
    listput(eqns, s - 1);
    
    return(Vec(eqns));
}

\\ Example: Generate ECO-3
print("ECO-3 System:");
print(econ_bench(3));

\\ To test the complexity, you can use the built-in ideal functions if using 
\\ a GP version with experimental GB support, or export to Singular/Macaulay2.
