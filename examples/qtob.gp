install("bnfquad","Gp")
install("mkbnfinit","GGGGGGb");

qfbtologunit(q)=
{
  my(b=component(q,2),d=q.disc);
  log((-b+sqrt(d))/(-b-sqrt(d)));
}

qfbtoalg(nf, r, q)=
{
  my([Q,M]=qfbredsl2(q),b=component(Q,2),d=Q.disc);
  my([u,v]=M^-1*[1,0]~);
  nfalgtobasis(nf, u+v*(b + r)/2);
}

qfbfactorback(D,P,E)=
{
  my(Q=qfbprimeform(D,1));
  for(i=1,#P,
    Q = qfbcompraw(Q, qfbpowraw(qfbprimeform(D,P[i]),E[i]));
  );
  Q;
}

qfbtoid(nf,r,Q)=
{
  my([a,b,c]=Vec(Q));
  idealhnf(nf,a,(-b+r)/2);
}

ptoid(nf, r, D, p)= idealfactor(nf,qfbtoid(nf,r,qfbprimeform(D,p)))[1,1];

qnf(pol)=
{
  my(nf=nfinit(pol),D=nf.disc,[W,B,P]=bnfquad(D),n=#W,r);
  nfeltissquare(nf,D,&r);
  my(v1=vectorv(   n,i,qfbtoalg(nf,r,qfbfactorback(D,P[1..n],W[,i]))));
  my(v2=vectorv(#P-n,i,qfbtoalg(nf,r,qfbfactorback(D,concat(Vec(P)[1..n],P[i+n]),concat(B[,i],1)))));
  my(S=concat(v1,v2));
  my(pr=[ptoid(nf,r,D,p)|p<-P]);
  my(SUnits=[S, [;], matid(#P), vecmax(P)]);
  mkbnfinit(nf,W,B,matrix(1,#S),pr,SUnits);
}
check(Q)=
{
  if(type(Q)=="t_POL",Q=qnf(Q));
  my(bnf=bnfinit(Q.nf,1));
  my(M=Mat(vector(#bnf.gen,i,bnfisprincipal(Q,bnf.gen[i],0))));
  forprime(p=3,10000,
    if(kronecker(Q.disc,p)==-1,next());
    my(id=idealprimedec(Q,p)[1]);
    my(e1=bnfisprincipal(Q,id,0));
    my(e=bnfisprincipal(Q,id,4));
    if(!e[1]&&#e[2]==2 && p!=nfeltnorm(Q,e[2]), error(Q.pol));
    my(e2=M*bnfisprincipal(bnf,id,0));
    my(er=vectorv(#e2,i,e2[i]%bnf.cyc[i]));
    if(e1!=er,error(Q.pol);printsep(":",p,e1,er)));
}
test()=forsquarefree(d=4,1000, check(x^2+d[1]))
Q=qnf(x^2+3321607);
