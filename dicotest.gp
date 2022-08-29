V=readvec("dicocuyt.gp");
W=vector(#V);for(i=1,#V,my(v=V[i]);if(type(v)=="t_VEC",W[i]=concat(v[1],[cfconvert(v)])));
test1(w,v0='z)=my(r=cflimit(cfsubst(w[2],v0,2/5)),s=w[1](2/5));[r-s,cftype(w[2])];
test1big(w,v0='z)=my(r=cflimit(cfsubst(w[2],v0,12/5)),s=w[1](12/5));[r-s,cftype(w[2])];
test2(w,v0='nu,v1='z)=my(r=cflimit(cfsubst(cfsubst(w[2],v0,1/3),v1,2/5)),s=w[1](1/3,2/5));[r-s,cftype(w[2])];
test2big(w,v0='nu,v1='z)=my(r=cflimit(cfsubst(cfsubst(w[2],v0,1/3),v1,7/5)),s=w[1](1/3,7/5));[r-s,cftype(w[2])];
test3(w,v0='a,v1='b,v2='z)=my(r=cflimit(cfsubst(cfsubst(cfsubst(w[2],v0,1/7),v1,1/6),v2,2/3)),s=w[1](1/7,1/6,2/3));[r-s,cftype(w[2])];
test3small(w,v0='a,v1='b,v2='z)=my(r=cflimit(cfsubst(cfsubst(cfsubst(w[2],v0,1/7),v1,1/6),v2,-2/3)),s=w[1](1/7,1/6,-2/3));[r-s,cftype(w[2])];
test4(w,v0='a,v1='b,v2='c,v3='z)=my(r=cflimit(cfsubst(cfsubst(cfsubst(cfsubst(w[2],v0,1/7),v1,1/6),v2,1/5),v3,2/3)),s=w[1](1/7,1/6,1/5,2/3));[r-s,cftype(w[2])];
test4big(w,v0='a,v1='b,v2='c,v3='z)=my(r=cflimit(cfsubst(cfsubst(cfsubst(cfsubst(w[2],v0,1/7),v1,1/6),v2,1/5),v3,8/3)),s=w[1](1/7,1/6,1/5,8/3));[r-s,cftype(w[2])];
test4small(w,v0='a,v1='b,v2='c,v3='z)=my(r=cflimit(cfsubst(cfsubst(cfsubst(cfsubst(w[2],v0,1/7),v1,1/6),v2,1/5),v3,-2/3)),s=w[1](1/7,1/6,1/5,-2/3));[r-s,cftype(w[2])];
test5(w,v0='a,v1='b,v2='c,v3='d,v4='e)=my(r=cflimit(cfsubst(cfsubst(cfsubst(cfsubst(cfsubst(w[2],v0,1/7),v1,1/6),v2,1/5),v3,17/4),v4,743/1680)),s=w[1](1/7,1/6,1/5,17/4,743/1680));[r-s,cftype(w[2])];
simple(v)=w=concat(v[1],[cfconvert(v)]);r=cflimit(w[2]);s=w[1]();[r-s,cftype(w[2])];
\l dicoresnew.gp
