install("bnfquad","Gp")
install("mkbnfinit","GGGGGGb");

qfbtologunit(q)=
{
  my(b=component(q,2),d=q.disc);
  log((-b+sqrt(d))/(-b-sqrt(d)));
}

qfbtologunit(q)=
{
  my([Q,M]=qfbredsl2(q),b=component(Q,2),d=Q.disc);
  2*I*imag(log([1,(b+sqrt(d))/2]*M^-1*[1,0]~));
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
  my(nf=nfinit(pol),D=nf.disc,[W,B,P]=bnfquad(D),n=#W,A);
  nfeltissquare(nf,D,&r);
  my(v1=vector(   n,i,qfbtologunit(qfbfactorback(D,P[1..n],W[,i]))));
  my(v2=vector(#P-n,i,qfbtologunit(qfbfactorback(D,concat(Vec(P)[1..n],P[i+n]),concat(B[,i],1)))));
  A=Mat(concat(v1,v2));
  P=[ptoid(nf,r,D,p)|p<-P];
  mkbnfinit(nf,W,B,[;],A,P);
}
check(Q)=
{
  if(type(Q)=="t_POL",Q=qnf(Q));
  bnf=bnfinit(Q.nf);
  M=Mat(vector(#bnf.gen,i,bnfisprincipal(Q,bnf.gen[i],0)));
  forprime(p=3,1000,
    if(kronecker(Q.disc,p)==-1,next());
    my(id=idealprimedec(Q,p)[1]);
    my(e=bnfisprincipal(Q,id,1));
    printsep(":",p,e,if(#e[2]==2,nfeltnorm(Q,e[2])));
    my(e1=bnfisprincipal(Q,id,0));
    my(e2=M*bnfisprincipal(bnf,id,0));
    my(er=vectorv(#e2,i,e2[i]%bnf.cyc[i]));
    if(e1!=er,error(P);printsep(":",p,e1,er)));
}
test()=forsquarefree(d=4,1000, check(x^2+d[1]))
Q=qnf(x^2+3321607);
