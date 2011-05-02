install(real2toreal1,G)
install(real1toreal2,G)
install(real2_mul2_ip,G)
install(real2_div2_ip,G)

install("mantissa_real","Gf","mantissa")
install("gexpo","lG")

test1()=
{
  for(i=-100,100,my(r=2^i*Pi,s=real2toreal1(real1toreal2(r)));if(s===r,,print(i,":",r/s)))
}

test2()=
{
  for(i=-100,100,my(r=2^i*Pi,s=real2toreal1(real2_mul2_ip(real1toreal2(r))));if(s===2*r,,print(i,":",2*r/s)))
}

test3()=
{
  for(i=-100,100,my(r=2^i*Pi,s=real2toreal1(real2_div2_ip(real1toreal2(r))));if(s===r/2,,print(i,":",r/2/s)))
}
