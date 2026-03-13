\\ Install functions

install("JacEmbed","GG");
install("ZqT_embed","GG");
install("PicRetract","GGGGDGD0,L,");
install("ZqT_retract","GGL");
install("Zq_embed_init","GGGL");
install("Fq_mul","GGGG");
install("ZpXQ_inv","GGGL");
install("ZpXQ_div","GGGGGL");
install("ZpX_ZpXQ_liftroot","GGGGL");
install("ModPicPushMDiv","GG");

install("gpModCrvParam","GGG","modcrvparam");
install("ModCrvParamInit","GG","modcrvparaminit");
install("ModCrvParam_def_param","lGGG");
install("ModCrvMPtEqVal","lGGG");

install("ModCrvPtEvalUpTo","GGL");
install("ModPoincarePush4M","GGGGGDG");
install("ModPic_tDx","GGGGL");

setdebug("pic",1);

Parmatrix(m,n,f)=
{
  my(V);
  V = parvector(m*n,k,f((k-1)\n+1,(k-1)%n+1));
  matrix(m,n,i,j,V[n*(i-1)+(j-1)+1]);
}

poincareblc(PJ,M,u,v)=
{
  my(x);
  x = parvector(#u,i,poincarerlc(PJ,v,M[i,]));
  poincarellc(PJ,u,x);
}

\\ Read data files

nDiscs=10;
\\read("MaximalOrderPoints.out");
Version="_0312.out";
read(Str("jbtildedata_pts",Version));
read(Str("jbtildedata_basept",Version));
read(Str("jbtildedata_T2ofb",Version));
read(Str("jbtildedata_T3ofb",Version));
read(Str("jbtildedata_T7ofb",Version));
read(Str("jbtildedata_T2diagonal",Version));
read(Str("jbtildedata_T3diagonal",Version));
\\read(Str("jbtildedata_T7diagonal",Version));

uAll=vector(nDiscs);
T2uAll=vector(nDiscs);
T3uAll=vector(nDiscs);
T7uAll=vector(nDiscs);
{
for(i=1,nDiscs,
  read(Str("jbtildedata_udeformations_disc",i,Version));
  uAll[i]=u_deformations;
  read(Str("jbtildedata_T2ofu_disc",i,Version));
  T2uAll[i]=T2ofu;
  read(Str("jbtildedata_T3ofu_disc",i,Version));
  T3uAll[i]=T3ofu;
  read(Str("jbtildedata_T7ofu_disc",i,Version));
  T7uAll[i]=T7ofu;
);
}

