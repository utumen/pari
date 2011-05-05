install(real2toreal1,G)
install(real1toreal2,G)
install(real2_mul2_ip,G)
install(real2_div2_ip,G)
install(real2_mulrr,GG)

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
    print(i,":",real2toreal1(real2_mulrr(real1toreal2(Pi),real1toreal2(Pi*2^i)))/(2^i*Pi^2)-1)
  );
}

test5()=
{
  forstep(p=19,200,19,
    forstep(q=19,200,19,
      my(a=precision(5./8,p),b=precision(13./16,q));
      print(p,":",q,":",real2toreal1(real2_mulrr(real1toreal2(a),real1toreal2(b)))/(a*b)-1)
  ));
}
