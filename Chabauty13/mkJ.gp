\\ Construct embedding and Jacobians

rJ=3;
e=7;
pe = p^e;

T=liftall(ffinit(p,12,'t));
emb=Zq_embed_init(T,genpoly,p,e);
zN=ZqT_retract(emb,mu,0);
Je=modpicinit(N,-2,p,[T,zN],e);
JeBig=JacEmbed(Je,emb)[1];

\\ Construct Poincaré
e2=3;
J2 = picsetprec(Je,e2);
PJ = poincareinit(J2);
