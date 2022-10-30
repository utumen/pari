\r mydico.gp
test0(w)=my(r=cflimit(w),s=w[1]());r-s;
test1(w,v0='z)=my(r=cflimit(cfsubst(w,v0,3/4)),s=w[1](3/4));r-s;
test1big(w,v0='z)=my(r=cflimit(cfsubst(w,v0,13/4)),s=w[1](13/4));r-s;
test2(w,v0='nu,v1='z)=my(r=cflimit(cfsubst(cfsubst(w,v0,1/3),v1,3/4)),s=w[1](1/3,3/4));r-s;
test2big(w,v0='nu,v1='z)=my(r=cflimit(cfsubst(cfsubst(w,v0,1/3),v1,7/5)),s=w[1](1/3,7/5));r-s;
test3(w,v0='a,v1='b,v2='z)=my(r=cflimit(cfsubst(cfsubst(cfsubst(w,v0,1/7),v1,1/6),v2,2/3)),s=w[1](1/7,1/6,2/3));r-s;
test3small(w,v0='a,v1='b,v2='z)=my(r=cflimit(cfsubst(cfsubst(cfsubst(w,v0,1/7),v1,1/6),v2,-2/3)),s=w[1](1/7,1/6,-2/3));r-s;
