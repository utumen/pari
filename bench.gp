V=[0,0,0;4.2,0,0;0,3.1,0;0,0,2.7];sumsimplex(100*V~,p->[p,norml2(p),1])
/* 3.942, 393, [[623756344, 459622376, 399935069], 205635345549, 5941222] */
dodiag(N,mul=1)=
{ setrand(1);
  my(d=vector(N,i,random(50)/10),M=matdiagonal(d));
  my(W=concat(vectorv(N),M));
  sumsimplex(mul*W,p->[p,norml2(p),1]); }

dodiag(7,5)
dodiag(7,10)
dodiag(9,5)


