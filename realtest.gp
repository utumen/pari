install(real2toreal1,G)
install(real1toreal2,G)
install(real2_mul2_ip,G)
install(real2_div2_ip,G)
install(real2_mulrr,GG)
install(real2_rtor,GL)
install(real2_cmprr,iGG)

install("mantissa_real","Gf","mantissa")
install("gexpo","lG")

test1()=
{
  for(i=-100,100,
    my(r=2^i*Pi,s=real2toreal1(real1toreal2(r)));
    if(s===r,,print(i,":",r/s))
  );
}

test2()=
{
  for(i=-100,100,
    my(r=2^i*Pi,s=real2toreal1(real2_mul2_ip(real1toreal2(r))));
    if(s===2*r,,print(i,":",2*r/s))
  );
}

test3()=
{
  for(i=-100,100,
    my(r=2^i*Pi,s=real2toreal1(real2_div2_ip(real1toreal2(r))));
    if(s===r/2,,print(i,":",r/2/s))
  );
}

test4()=
{
  for(i=-100,100,
    my(r=real2toreal1(real2_mulrr(real1toreal2(Pi),real1toreal2(Pi*2^i)))/(2^i*Pi^2)-1);
    if(r,print(i,":",r));
  );
}

test5()=
{
  forstep(p=19,200,19,
    forstep(q=19,200,19,
      my(a=precision(5./8,p),b=precision(13./16,q));
      my(r=real2toreal1(real2_mulrr(real1toreal2(a),real1toreal2(b)))/(a*b)-1);
      if(r,print(p,":",q,":",r))
  ));
}

test6()=
{
  forstep(p=19,200,19,
    forstep(q=19,200,19,
      my(a=precision(5./8,p),b=precision(13./16,q),ab=a*b);
      my(aa=real2_rtor(real1toreal2(a),p),bb=real2_rtor(real1toreal2(b),q));
      my(abab=real2_rtor(real1toreal2(ab),min(p,q)));
      my(r=real2toreal1(real2_mulrr(aa,bb))/real2toreal1(abab)-1);
      if(r,print(p,":",q,":",r));
  ));
}

test7()=
{
  forstep(p=19,200,19,
    forstep(q=19,200,19,
      my(a=precision(5./8,p),b=precision(13./16,q));
      my(aa=real2_rtor(real1toreal2(a),p),bb=real2_rtor(real1toreal2(b),q));
      my(r=real2_cmprr(aa,bb),r1=real2_cmprr(bb,aa));
      if(r>=0 || r1<=0,error(p,":",q,":",r));
  ));
}

testall()=
{
  print("test 1"); test1();
  print("test 2"); test2();
  print("test 3"); test3();
  print("test 4"); test4();
  print("test 5"); test5();
  print("test 6"); test6();
  print("test 7"); test7();
}
