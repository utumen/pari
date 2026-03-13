J1=picsetprec(J2,1);
g0 = G[1];
P13=pictorspairinginit(J1,13);
Ph=picmul(J1,G[1],29);
Ph2=picmul(J1,G[1],13);
{while(1,
  WP = picrand(J1);
  ph = pictorspairing(J1,P13,Ph,WP);
  if(ph,break);
);}

Jlog(X)=
{
  my(m,W);
  m = centerlift(pictorspairing(J1,P13,picmul(J1,X,29),WP));
  m = centerlift(m/ph);
  W = picmul(J1,g0,m);
  for(n=0,28,
    if(piceq(J1,X,W),return(centerlift(Mod(m+13*n,NJ))));
    W = picadd(J1,W,Ph2);
  );
  error("dlog failed in J1");
}

Jlog1(X)=
{
  my(W=g0);
  if(piciszero(J1,X),return(0));
  for(n=1,NJ,
    if(piceq(J1,X,W),return(n));
    W = picadd(J1,W,g0);
  );
  error("dlog failed in J1");
}

p1trick(u)=(p-1)*centerlift(Mod(u,p*NJ)/(p-1));

PJcoord(PJ,X,m,n)=
{
  my(Wu,Wv,u,v,Y);
  /*m = Jlog(X[1]);
  n = Jlog(X[2]);
  [m,n] = apply(x->centerlift(Mod(x,NJ)),[m,n]);*/
  Wu = picsub(J2,X[1],picmul(J2,g0,m));
  Wv = picsub(J2,X[2],picmul(J2,g0,n));
  u = pictgrev(TJ,Wu);
  v = pictgrev(TJ,Wv);
  \\u*=(1-p); v*=(1-p);
  u = BG*u; u[1] += m;
  v = BG*v; v[1] += n;
  \\u = p1trick(u); v = p1trick(v);
  print("u=",u);
  print("v=",v);
  if(piceq(J2,X[1],piclc(J2,u,G))==0,error("Wrong u"));
  if(piceq(J2,X[2],piclc(J2,v,G))==0,error("Wrong v"));
  Y = poincareblc(PJ,PG,u,v);
  poincarecompare(PJ,Y,X);
}

