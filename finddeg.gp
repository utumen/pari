isper1(V)=
{
  my([clos,a,b]=V);
  if(type(a)=="t_CLOSURE"||type(b)=="t_CLOSURE",return(0));
  my(an=a[#a],bn=b[#b]);
  if(type(an)=="t_VEC"||type(bn)=="t_VEC",return(0));
  return([poldegree(an,'n),poldegree(bn,'n)]);
}

finddeg(da,db)=
{
  W=[];
  for(i=1,#DICO,
    degs=isper1(DICO[i]);
    if(degs&&degs==[da,db],W=concat(W,i)));
  W;
}

        
