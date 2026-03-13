\\ Intersection/Z

nPts=#generators;
deg1root(f)=-polcoef(f,0)/polcoef(f,1);
jPts = apply(P->deg1root(P[1]),generators);
MCorrZ=matrix(nPts,nPts,i,j,1);
MCorrZ[4,6]=MCorrZ[6,4]=2;
MCorrZ[1,5]=MCorrZ[5,1]=2;
MCorrZ[3,5]=MCorrZ[5,3]=3;
for(i=1,nPts,for(j=1,nPts,if(i==j,next);MCorrZ[i,j]*=N^valuation(jPts[i]-jPts[j],N)));

Poincare4Z(a,b,c,d)=
{
  my(X,s);
  X = ModPoincarePush4M(PJ,MHeeg[a],MHeeg[b],MHeeg[c],MHeeg[d]);
  s = MCorrZ[a,d]*MCorrZ[b,c]/(MCorrZ[a,c]*MCorrZ[b,d]);
  s = liftint(Mod(s,pe));
  X[3] *= s;
  X;
}

\\ {gi,gj}

GetAltG(m)=
{
  my(i,j,A,B,K,K1,K2,a,b,u,v,g);
  [i,j] = LG[m];
  A = matconcat([GPi,WPi[i,],WPi[j,]]~);
  B = vector(rJ+2,k,0)~;
  B[m] = -1;
  A = matconcat([A,B]);
  K = matkerint(A);
  [a,b] = K[nPts,];
  [u,v,g] = gcdext(a,b);
  u/=g;v/=g; /* au+bv=1 */
  [K1,K2] = Vec(K[1..nPts-1,]);
  [u*K1+v*K2,b*K1-a*K2];
}
PZG(i,j,test)=
{
  my(a,b,c,d,L,C);
  [a,b]=LG[i];
  if(j!=i,
    [c,d]=LG[j];
    return(Poincare4Z(a,b,c,d));
  );
  L = GetAltG(i);
  L = L[1] + test*L[2];
  if(a==nPts||b==nPts,
    while(1,
      d=1+random(nPts);
      if(d!=a&&d!=b,break)
    )
  ,
    d=nPts;
  );
  print("PZG: d=",d);
  C = select(c->c!=d&&L[c],[1..nPts-1]);
  poincarerlc(PJ,vecextract(L,C),apply(c->Poincare4Z(a,b,c,d),C));
}
export(nPts,LG,GPi,WPi,MHeeg,MCorrZ,T,pe,p,e,rJ,PJ);
export(GetAltG);
export(PZG);
export(Poincare4Z);
print("Computing PG/Z");
PG = Parmatrix(rJ,rJ,(i,j)->PZG(i,j,0));
