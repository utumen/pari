isper1(V)=
{
  my([clos,a,b]=V);
  if(type(a)=="t_CLOSURE"||type(b)=="t_CLOSURE",return(0));
  my(an=a[#a],bn=b[#b]);
  if(type(an)=="t_VEC"||type(bn)=="t_VEC",return(0));
  return([poldegree(an,'n),poldegree(bn,'n)]);
}

isper2(V)=
{
  my([clos,a,b]=V);
  if(type(a)=="t_CLOSURE"||type(b)=="t_CLOSURE",return(0));
  my(an=a[#a],bn=b[#b]);
  if(type(an)=="t_VEC",
    if(#an==1,error("length 1 ??"));
    if(#an>2,return(0));
    if(subst(an[1],'n,'n+1/2)==an[2],return(1)));
  if(type(bn)=="t_VEC",
    if(#bn==1,error("length 1 ??"));
    if(#bn>2,return(0));
    if(subst(bn[1],'n,'n+1/2)==bn[2],return(2)));
  return(0);
}

finddeg(da,db)=
{
  W=[];
  for(i=1,#DICO,
    degs=isper1(DICO[i]);
    if(degs&&degs==[da,db],W=concat(W,i)));
  W;
}

        
