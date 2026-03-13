ModCrvDivEvalUpTo(J,D,n)=
{
  my(E=D,m);
  m = #D~;
  for(i=1,m,E[i,1]=ModCrvPtEvalUpTo(J,D[i,1],n));
  E;
}

export(emb,ModCrvDivEvalUpTo,JeBig,nDiscs);

MHeeg = ZqT_retract(emb,parapply(P->ModCrvPtEvalUpTo(JeBig,P,4),generators),1);

Mb = ZqT_retract(emb,ModCrvPtEvalUpTo(JeBig,b,4),1);
/*MT2b = ZqT_retract(emb,ModCrvDivEvalUpTo(JeBig,T2ofb,4),1);
MT3b = ZqT_retract(emb,ModCrvDivEvalUpTo(JeBig,T3ofb,4),1);
MT7b = ZqT_retract(emb,ModCrvDivEvalUpTo(JeBig,T7ofb,4),1);*/
[MT2b,MT3b,MT7b,MT2diag,MT3diag] = parapply(x->ZqT_retract(emb,ModCrvDivEvalUpTo(JeBig,x,4),1),[T2ofb,T3ofb,T7ofb,DiagonalT2,DiagonalT3]);

/*MT2diag = ZqT_retract(emb,ModCrvDivEvalUpTo(JeBig,DiagonalT2,4),1);
MT3diag = ZqT_retract(emb,ModCrvDivEvalUpTo(JeBig,DiagonalT3,4),1);*/
\\MT7diag = ZqT_retract(emb,ModCrvDivEvalUpTo(JeBig,DiagonalT7,4),1);

MuAll = ZqT_retract(emb,parapply(x->apply(u->ModCrvPtEvalUpTo(JeBig,u,4),x),uAll),1);
MT2uAll = ZqT_retract(emb,parapply(x->apply(u->ModCrvDivEvalUpTo(JeBig,u,4),x),T2uAll),1);
MT3uAll = ZqT_retract(emb,parapply(x->apply(u->ModCrvDivEvalUpTo(JeBig,u,4),x),T3uAll),1);
\\MT7uAll = ZqT_retract(emb,parapply(x->apply(u->ModCrvDivEvalUpTo(JeBig,u,4),x),T7uAll),1);

DiscVals=vector(nDiscs,i,ModCrvMPtEqVal(Je,MuAll[i][1][1],MuAll[i][2][1]));
