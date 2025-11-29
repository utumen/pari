install(etaquoall,"LGD0,L,");
install(etaquoextract,LGGL);
install(etaquolist,"LGD0,L,G");
install(allchigp,"LG",allchi);
etaquotoser(v,L,lim=16)=
{ my(S=1);
  for(i=1,#v,S*=eta(x^L[i]+O(x^lim))^v[i]);
  return(S*x^(sum(i=1,#v,v[i]*L[i])/24)+O(x^lim)); }
  
