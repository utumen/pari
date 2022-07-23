/* When a(n), b(n) depend on the parity of n:
   a=(n->[aeven(n),aodd(n)]), where aeven(n)=a(2*n) for n>=0,
   aodd(n)=a(2*n+1) for n>=0, similarly for b */

/* exp(z): F=2, E, case 1 */
E1(z)=
{ my(a,b);
  a=(n->if(n==0,1,if(n==1,2-z,4*n-2)));
  b=(n->if(n==0,2*z,z^2));
  [a,b]; }
doe1lim()=my([a,b]=E1(3/5));cflimit(a,b)-exp(3/5);
doe1type()=my([a,b]=E1(3/5));cftype(a,b);
doe1asymp(code)=my([a,b]=E1(3/5));cfasymp(a,b,code);

/* a0_F_1(a;z)/0_F_1(a+1;z): F=2, E, P, case 1 */
E2(aa,z)=
{ my(a,b);
  a=(n->n+aa);
  b=(n->z);
  [a,b]; }
doe2lim()=my(aa=3/5,z=2/3,[a,b]=E2(aa,z));cflimit(a,b)-aa*hypergeom([],aa,z)/hypergeom([],aa+1,z);
doe2type()=my(aa=3/5,z=2/3,[a,b]=E2(aa,z));cftype(a,b);
doe2asymp(code)=my(aa=3/5,z=2/3,[a,b]=E2(aa,z));cfasymp(a,b,code);

/* zI_{b/a-1}(2z/a)/I_{b/a}(2z/a): F=2, E, P, case 1 */
E21(aa,bb,z)=
{ my(a,b);
  a=(n->n*aa+bb);
  b=(n->z^2);
  [a,b]; }
doe21lim()=my(aa=3/5,bb=2/7,z=2/3,[a,b]=E21(aa,bb,z));cflimit(a,b)-z*besseli(bb/aa-1,2*z/aa)/besseli(bb/aa,2*z/aa);
doe21type()=my(aa=3/5,bb=2/7,z=2/3,[a,b]=E21(aa,bb,z));cftype(a,b);
doe21asymp(code)=my(aa=3/5,bb=2/7,z=2/3,[a,b]=E21(aa,bb,z));cfasymp(a,b,code);

/* 1_F_1(a+1;b+1;z)/1_F_1(a;b;z): F = 1, E, P, case 2 */
E31(aa,bb,z)=
{ my(a,b);
  a=(n->if(n==0,0,bb-z+n-1));
  b=(n->if(n==0,bb,(aa+n)*z));
  [a,b]; }
doe31lim()=my(aa=3/5,bb=2/7,z=2/3,[a,b]=E31(aa,bb,z));cflimit(a,b)-hypergeom(aa+1,bb+1,z)/hypergeom(aa,bb,z);
doe31type()=my(aa=3/5,bb=2/7,z=2/3,[a,b]=E31(aa,bb,z));cftype(a,b);
doe31asymp(code)=my(aa=3/5,bb=2/7,z=2/3,[a,b]=E31(aa,bb,z));cfasymp(a,b,code);

/* 1_F_1(a+1;b+1;z)/1_F_1(a;b;z) */
E32(aa,bb,z)=
{ my(a,b);
  a=(n->if(n==0,[0,bb],[bb+2*n-1,bb+2*n]));
  b=(n->if(n==0,[bb,(aa-bb)*z],[(aa+n)*z,(aa-bb-n)*z]));
  [a,b]; }
doe32lim()=my(aa=3/5,bb=2/7,z=2/3,[a,b]=E32(aa,bb,z));cflimit(a,b)-hypergeom(aa+1,bb+1,z)/hypergeom(aa,bb,z);
doe32type()=my(aa=3/5,bb=2/7,z=2/3,[a,b]=E32(aa,bb,z));cftype(a,b);
doe32asymp(code)=my(aa=3/5,bb=2/7,z=2/3,[a,b]=E32(aa,bb,z));cfasymp(a,b,code);

/* e^z\G(c+1)/z^c-1_F_1(1;c+1;z): E = 1, D, case 7 */
E33(c,z)=
{ my(a,b);
  a=(n->if(n==0,0,z-c+2*n-1));
  b=(n->if(n==0,c,-n*(n-c)));
  [a,b]; }
doe33lim()=my(c=3/5,z=2/3,[a,b]=E33(c,z));cflimit(a,b)-(exp(z)*gamma(c+1)/z^c-hypergeom(1,c+1,z));
doe33type()=my(c=3/5,z=2/3,[a,b]=E33(c,z));cftype(a,b);
doe33asymp(code)=my(c=3/5,z=2/3,[a,b]=E33(c,z));cfasymp(a,b,code,50);

/* 2_F_0(a,b;z)/2_F_0(a,b+1;z); need z<0: E = 1, D, case 7 */
E4(aa,bb,z)=
{ my(a,b);
  a=(n->if(n==0,1,if(n==1,(bb+1)*z-1,(aa+bb+2*n-1)*z-1)));
  b=(n->if(n==0,aa*z,-(aa+n)*(bb+n)*z^2));
  [a,b]; }
doe4lim()=my(aa=3/5,bb=2/7,z=-2/3,[a,b]=E4(aa,bb,z));cflimit(a,b)-hypergeom([aa,bb],[],z)/hypergeom([aa,bb+1],[],z);
doe4type()=my(aa=3/5,bb=2/7,z=-2/3,[a,b]=E4(aa,bb,z));cftype(a,b);
doe4asymp(code)=my(aa=3/5,bb=2/7,z=-2/3,[a,b]=E4(aa,bb,z));cfasymp(a,b,code,30);

/* \G(s,x)/(x^se^(-x)): E = 1, D, case 7 */
E41(s,x)=
{ my(a,b);
  a=(n->if(n==0,0,x-s+2*n-1));
  b=(n->if(n==0,1,-n*(n-s)));
  [a,b]; }
doe41lim()=my(s=5/4,x=4/3,[a,b]=E41(s,x));cflimit(a,b)-incgam(s,x)/(x^s*exp(-x));
doe41type()=my(s=5/4,x=4/3,[a,b]=E41(s,x));cftype(a,b);
doe41asymp(code)=my(s=5/4,x=4/3,[a,b]=E41(s,x));cfasymp(a,b,,30);

/* sqrt(\pi)/2 erfc(x)/(xe^(-x^2)): E = 1, D, case 7 */
E42(x)=
{ my(a,b);
  a=(n->if(n==0,0,2*x^2+4*n-3));
  b=(n->if(n==0,1,-(2*n-1)*2*n));
  [a,b]; }
doe42lim()=my(x=4/3,[a,b]=E42(x));cflimit(a,b)-sqrt(Pi)/2*erfc(x)/(x*exp(-x^2));
doe42type()=my(x=4/3,[a,b]=E42(x));cftype(a,b);
doe42asymp(code)=my(x=4/3,[a,b]=E42(x));cfasymp(a,b,code,30);

/* sqrt(\pi)/2 erfc(x)/e^(-x^2): E = -1, D, case 3 */
E5(x)=
{ my(a,b);
  a=(n->if(n==0,0,2*x));
  b=(n->if(n==0,1,2*n));
  [a,b]; }
doe5lim()=my(x=4/3,[a,b]=E5(x));cflimit(a,b)-sqrt(Pi)/2*erfc(x)/exp(-x^2);
doe5type()=my(x=4/3,[a,b]=E5(x));cftype(a,b);
doe5asymp(code)=my(x=4/3,[a,b]=E5(x));cfasymp(a,b,,40);

/* c2_F_1(a,b;c;z)/2_F_1(a,b+1;c+1;z); need z<1 */
E61(aa,bb,c,z)=
{ my(a,b);
  a=(n->[c+2*n,c+2*n+1]);
  b=(n->-z*[(aa+n)*(c-bb+n),(bb+n+1)*(c-aa+n+1)]);
  [a,b]; }
doe61lim()=my(aa=3/5,bb=2/7,c=3/2,z=1/2,[a,b]=E61(aa,bb,c,z));cflimit(a,b)-c*hypergeom([aa,bb],c,z)/hypergeom([aa,bb+1],c+1,z);
doe61type()=my(aa=3/5,bb=2/7,c=3/2,z=1/2,[a,b]=E61(aa,bb,c,z));cftype(a,b);
doe61asymp(code)=my(aa=3/5,bb=2/7,c=3/2,z=1/2,[a,b]=E61(aa,bb,c,z));cfasymp(a,b,code);

/* c2_F_1(a,b;c;1)/2_F_1(a,b+1;c+1;1); need c>a+b */
E62(aa,bb,c)=
{ my(a,b);
  a=(n->[c+2*n,c+2*n+1]);
  b=(n->-[(aa+n)*(c-bb+n),(bb+n+1)*(c-aa+n+1)]);
  [a,b]; }
doe62lim()=my(aa=3/5,bb=2/7,c=aa+bb+1/2,[a,b]=E62(aa,bb,c));cflimit(a,b)-c*hypergeom([aa,bb],c,1)/hypergeom([aa,bb+1],c+1,1);
doe62type()=my(aa=3/5,bb=2/7,c=aa+bb+1/2,[a,b]=E62(aa,bb,c));cftype(a,b);
doe62asymp(code)=my(aa=3/5,bb=2/7,c=aa+bb+1/2,[a,b]=E62(aa,bb,c));cfasymp(a,b,code);

/*  c2_F_1(a,b;c;z)/2_F_1(a,b+1;c+1;z); need z>-1, z\ne1: E, P, case 6 */
E65(aa,bb,c,z)=
{ my(a,b);
  a=(n->c+n+(bb-aa+1+n)*z);
  b=(n->-(bb+1+n)*(c-aa+1+n)*z);
  [a,b]; }
doe65lim()=my(aa=3/5,bb=2/7,c=1/2,z=2/3,[a,b]=E65(aa,bb,c,z));cflimit(a,b)-c*hypergeom([aa,bb],c,z)/hypergeom([aa,bb+1],c+1,z);
doe65type()=my(aa=3/5,bb=2/7,c=1/2,z=2/3,[a,b]=E65(aa,bb,c,z));cftype(a,b);
doe65asymp(code)=my(aa=3/5,bb=2/7,c=1/2,z=2/3,[a,b]=E65(aa,bb,c,z));cfasymp(a,b,code,30);

/*  c2_F_1(a,b;c;1)/2_F_1(a,b+1;c+1;1); need c>a+b: E = 1, P, case 8 */
E66(aa,bb,c)=
{ my(a,b);
  a=(n->c+n+(bb-aa+1+n));
  b=(n->-(bb+1+n)*(c-aa+1+n));
  [a,b]; }
doe66lim()=my(aa=3/5,bb=2/7,c=aa+bb+1/2,[a,b]=E66(aa,bb,c));cflimit(a,b)-c*hypergeom([aa,bb],c,1)/hypergeom([aa,bb+1],c+1,1);
doe66type()=my(aa=3/5,bb=2/7,c=aa+bb+1/2,[a,b]=E66(aa,bb,c));cftype(a,b);
doe66asymp(code)=my(aa=3/5,bb=2/7,c=aa+bb+1/2,[a,b]=E66(aa,bb,c));cfasymp(a,b,code);
  
/*  c2_F_1(a,b;c;z)/2_F_1(a+1,b+1;c+1;z); need z<1/2: E, P, case 6 */
E67(aa,bb,c,z)=
{ my(a,b);
  a=(n->c+n-(aa+bb+2*n+1)*z);
  b=(n->(aa+n+1)*(bb+n+1)*(z-z^2));
  [a,b]; }
doe67lim()=my(aa=3/5,bb=2/7,c=5/8,z=1/4,[a,b]=E67(aa,bb,c,z));cflimit(a,b)-c*hypergeom([aa,bb],c,z)/hypergeom([aa+1,bb+1],c+1,z);
doe67type()=my(aa=3/5,bb=2/7,c=5/8,z=1/4,[a,b]=E67(aa,bb,c,z));cftype(a,b);
doe67asymp(code)=my(aa=3/5,bb=2/7,c=5/8,z=1/4,[a,b]=E67(aa,bb,c,z));cfasymp(a,b,code);

/* atan(z): E, case 6 */
E71(z)=
{ my(a,b);
  a=(n->if(n==0,0,2*n-1));
  b=(n->if(n==0,z,n^2*z^2));
  [a,b]; }
doe71lim()=my(z=7/4,[a,b]=E71(z));cflimit(a,b)-atan(z);
doe71type()=my(z=7/4,[a,b]=E71(z));cftype(a,b);
doe71asymp(code)=my(z=7/4,[a,b]=E71(z));cfasymp(a,b,code);

/* atanh(z); need |z|<1: E, case 6 */
E72(z)=
{ my(a,b);
  a=(n->if(n==0,0,2*n-1));
  b=(n->if(n==0,z,-n^2*z^2));
  [a,b]; }
doe72lim()=my(z=3/4,[a,b]=E72(z));cflimit(a,b)-atanh(z);
doe72type()=my(z=3/4,[a,b]=E72(z));cftype(a,b);
doe72asymp(code)=my(z=3/4,[a,b]=E72(z));cfasymp(a,b,code);

/* \G^2((x+1)/4)/\G^2((x+3)/4): E = -1, P, case 4 */
E8(x)=
{ my(a,b);
  a=(n->if(n==0,0,if(n==1,x,2*x)));
  b=(n->if(n==0,4,(2*n-1)^2));
  [a,b]; }
doe8lim()=my(x=3/2,[a,b]=E8(x));cflimit(a,b)-(gamma((x+1)/4)/gamma((x+3)/4))^2;
doe8type()=my(x=3/2,[a,b]=E8(x));cftype(a,b);
doe8asymp(code)=my(x=3/2,[a,b]=E8(x));cfasymp(a,b,code);

/* 4\G^2((x+3)/4)/\G^2((x+1)/4): E, case 6 */
E81(x)=
{ my(a,b);
  a=(n->[x+4*n,x+4*n+2]);
  b=(n->[(2*n+1)^2,(x+2*n+1)^2]);
  [a,b]; }
doe81lim()=my(x=3/2,[a,b]=E81(x));cflimit(a,b)-4*(gamma((x+3)/4)/gamma((x+1)/4))^2;
doe81type()=my(x=3/2,[a,b]=E81(x));cftype(a,b);
doe81asymp(code)=my(x=3/2,[a,b]=E81(x));cfasymp(a,b,code);

/* Special Jacobi polynomials: E, case 6 */
E91(aa)=
{ my(a,b);
  a=(n->if(n==0,aa/(aa+1),(aa^2+(2*n-1)*aa+2*n^2)/((aa+2*n-1)*(aa+2*n+1))));
  b=(n->if(n==0,1,n^2*(aa+n-1)^2/((aa+2*n-2)*(aa+2*n-1)^2*(aa+2*n))));
  [a,b]; }
doe91lim()=my(aa=1/2,[a,b]=E91(aa));cflimit(a,b);
doe91type()=my(aa=1/2,[a,b]=E91(aa));cftype(a,b);
doe91asymp(code)=my(aa=1/2,[a,b]=E91(aa));cfasymp(a,b,code);

/* 1/\cosh(\pi x): E, P, case 6 */
E92()=
{ my(a,b);
  a=(n->if(n==0,1/4,2*n^2+n+1/4));
  b=(n->if(n==0,1,n^2*(2*n-1)^2/4));
  [a,b]; }
doe92lim()=my([a,b]=E92());cflimit(a,b);
doe92type()=my([a,b]=E92());cftype(a,b);
doe92asymp(code)=my([a,b]=E92());cfasymp(a,b,code);

/* zeta(k): E = 1, P, case 8 */
E10(k)=
{ my(a,b);
  a=(n->if(n==0,0,n^k+(n-1)^k));
  b=(n->if(n==0,1,-n^(2*k)));
  [a,b]; }
doe10lim()=my(k=3,[a,b]=E10(k));cflimit(a,b)-zeta(k);
doe10type()=my(k=3,[a,b]=E10(k));cftype(a,b);
doe10asymp(code)=my(k=3,[a,b]=E10(k));cfasymp(a,b,code);

/* (1-1/2^(k-1))*zeta(k): E = -1, P, case 4 */
E11(k)=
{ my(a,b);
  a=(n->if(n==0,0,n^k-(n-1)^k));
  b=(n->if(n==0,1,n^(2*k)));
  [a,b]; }
doe11lim()=my(k=3,[a,b]=E11(k));cflimit(a,b)-zeta(k)*(1-1/2^(k-1));
doe11type()=my(k=3,[a,b]=E11(k));cftype(a,b);
doe11asymp(code)=my(k=3,[a,b]=E11(k));cfasymp(a,b,code);

/* zeta(2) Apery: E, case 6 */
E122()=
{ my(a,b);
  a=(n->if(n==0,0,11*n^2-11*n+3));
  b=(n->if(n==0,5,n^4));
  [a,b]; }
doe122lim()=my([a,b]=E122());cflimit(a,b)-zeta(2);
doe122type()=my([a,b]=E122());cftype(a,b);
doe122asymp(code)=my([a,b]=E122());cfasymp(a,b,code);

/* zeta(3) Apery: E, case 6 */
E123()=
{ my(a,b);
  a=(n->if(n==0,0,34*n^3-51*n^2+27*n-5));
  b=(n->if(n==0,6,-n^6));
  [a,b]; }
doe123lim()=my([a,b]=E123());cflimit(a,b)-zeta(3);
doe123type()=my([a,b]=E123());cftype(a,b);
doe123asymp(code)=my([a,b]=E123());cfasymp(a,b,code);

/* zeta(4) Rhin-Cohen: E, case 6 */
E124()=
{ my(a,b);
  a=(n->if(n==0,0,3*(2*n-1)*(45*n^4-90*n^3+72*n^2-27*n+4)));
  b=(n->if(n==0,13,3*(9*n^2-1)*n^8));
  [a,b]; }
doe124lim()=my([a,b]=E124());cflimit(a,b)-zeta(4);
doe124type()=my([a,b]=E124());cftype(a,b);
doe124asymp(code)=my([a,b]=E124());cfasymp(a,b,code);

/* zeta(2), CB: E, case 6 */
E131()=
{ my(a,b);
  a=(n->if(n==0,0,7*n^2-7*n+2));
  b=(n->if(n==0,4,8*n^4));
  [a,b]; }
doe131lim()=my([a,b]=E131());cflimit(a,b)-zeta(2);
doe131type()=my([a,b]=E131());cftype(a,b);
doe131asymp(code)=my([a,b]=E131());cfasymp(a,b,code);

/* L(\chi_{-3},2), CB: E, case 6 */
E132()=
{ my(a,b);
  a=(n->if(n==0,0,10*n^2-10*n+3));
  b=(n->if(n==0,2,-9*n^4));
  [a,b]; }
doe132lim()=my([a,b]=E132());cflimit(a,b)-lfun(-3,2);
doe132type()=my([a,b]=E132());cftype(a,b);
doe132asymp(code)=my([a,b]=E132());cfasymp(a,b,code);

/* L(\chi_{-4,2})=G, CB: E, case 6 */
E133()=
{ my(a,b);
  a=(n->if(n==0,0,3*n^2-3*n+1));
  b=(n->if(n==0,1/2,-2*n^4));
  [a,b]; }
doe133lim()=my([a,b]=E133());cflimit(a,b)-lfun(-4,2);
doe133type()=my([a,b]=E133());cftype(a,b);
doe133asymp(code)=my([a,b]=E133());cfasymp(a,b,code,20);

/* L(\chi_{-3},2), CB: E, case 6 */
E134()=
{ my(a,b);
  a=(n->if(n==0,0,10*n^2-10*n+3));
  b=(n->if(n==0,2,-9*n^4));
  [a,b]; }
doe134lim()=my([a,b]=E134());cflimit(a,b)-lfun(-3,2);
doe134type()=my([a,b]=E134());cftype(a,b);
doe134asymp(code)=my([a,b]=E134());cfasymp(a,b,code);


/* \Pi^3\sqrt{3}, CB: E, case 6 */
E135()=
{ my(a,b);
  a=(n->if(n==0,0,6*n^3-9*n^2+5*n-1));
  b=(n->if(n==0,243/4,3*n^6));
  [a,b]; }
doe135lim()=my([a,b]=E135());cflimit(a,b)-Pi^3*sqrt(3);
doe135type()=my([a,b]=E135());cftype(a,b);
doe135asymp(code)=my([a,b]=E135());cfasymp(a,b,code);

/* zeta(3), CB: E, case 6 */
E136()=
{ my(a,b);
  a=(n->if(n==0,0,10*n^3-15*n^2+9*n-2));
  b=(n->if(n==0,12/7,-16*n^6));
  [a,b]; }
doe136lim()=my([a,b]=E136());cflimit(a,b)-zeta(3);
doe136type()=my([a,b]=E136());cftype(a,b);
doe136asymp(code)=my([a,b]=E136());cfasymp(a,b,code);


/* zeta(3), CB: E, case 6 */
E136()=
{ my(a,b);
  a=(n->if(n==0,0,6*n^3-9*n^2+5*n-1));
  b=(n->if(n==0,8/7,-n^6));
  [a,b]; }
doe136lim()=my([a,b]=E136());cflimit(a,b)-zeta(3);
doe136type()=my([a,b]=E136());cftype(a,b);
doe136asymp(code)=my([a,b]=E136());cfasymp(a,b,code);

/* zeta(2), CB: E, case 6 */
E137()=
{ my(a,b);
  a=(n->if(n==0,0,26*n^3-39*n^2+21*n-4));
  b=(n->if(n==0,7,3*n^4*(9*n^2-1)));
  [a,b]; }
doe137lim()=my([a,b]=E137());cflimit(a,b)-zeta(2);
doe137type()=my([a,b]=E137());cftype(a,b);
doe137asymp(code)=my([a,b]=E137());cfasymp(a,b,code);


doalllim(B)=localbitprec(B);[doe1lim(),doe2lim(),doe21lim(),doe31lim(),doe32lim(),doe33lim(),doe4lim(),doe41lim(),doe42lim(),doe5lim(),doe61lim(),doe62lim(),doe65lim(),doe66lim(),doe67lim(),doe71lim(),doe72lim(),doe8lim(),doe81lim(),doe91lim(),doe92lim(),doe10lim(),doe11lim(),doe122lim(),doe123lim(),doe124lim()];
doalltype()=[doe1type(),doe2type(),doe21type(),doe31type(),doe32type(),doe33type(),doe4type(),doe41type(),doe42type(),doe5type(),doe61type(),doe62type(),doe65type(),doe66type(),doe67type(),doe71type(),doe72type(),doe8type(),doe81type(),doe91type(),doe92type(),doe10type(),doe11type(),doe122type(),doe123type(),doe124type()];
doallasymp(B,code)=localbitprec(B);[doe1asymp(code),doe2asymp(code),doe21asymp(code),doe31asymp(code),doe32asymp(code),doe33asymp(code),doe4asymp(code),doe41asymp(code),doe42asymp(code),doe5asymp(code),doe61asymp(code),doe62asymp(code),doe65asymp(code),doe66asymp(code),doe67asymp(code),doe71asymp(code),doe72asymp(code),doe8asymp(code),doe81asymp(code),doe91asymp(code),doe92asymp(code),doe10asymp(code),doe11asymp(code),doe122asymp(code),doe123asymp(code),doe124asymp(code)];

doall2lim(B)=localbitprec(B);[doe131lim(),doe132lim(),doe133lim(),doe134lim(),doe135lim(),doe136lim(),doe137lim()];
doall2type()=[doe131type(),doe132type(),doe133type(),doe134type(),doe135type(),doe136type(),doe137type()];
doall2asymp(B,code)=localbitprec(B);[doe131asymp(code),doe132asymp(code),doe133asymp(code),doe134asymp(code),doe135asymp(code),doe136asymp(code),doe137asymp(code)];

vlist=["E1","E2","E21","E31","E32","E33","E4","E41","E42","E5","E61","E62","E65","E66","E67","E71","E72","E8","E81","E91","E92","E10","E11","E122","E123","E124"];
tlist=[FE1,FEP1,FEP1,FEP2,FEP1,ED7,ED7,ED7,ED7,ED3,E6,P8,EP6,P8,EP6,E6,E6,P4,E6,E6,EP6,P8,P4,E6,E6,E6];
