lfunpol(P,s,algo)=
{
  my(bnf=bnfinit(y),[cond,bnr,sub]=rnfconductor(bnf,P));
  my(LC=bnrchar(bnr,sub));
  prod(i=1,#LC,lfunlarge([bnr,LC[i]],s,algo));
}

