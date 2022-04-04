build_root_h0(s)=sqrt(s/(2*Pi*I));
build_n0(s)=my(w0=build_root_h0(s));floor(real(w0)-imag(w0));

init(s,al=1,np=1)
{
  my(eps=exp(I*Pi/4));
  my(n0=build_n0(s),r0=build_root_h0(s));
