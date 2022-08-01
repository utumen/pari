install(get_Fl_red,uU)
install(Fl_mul1,uUUUU)
install(Fl_mul2,uUUUU)
install(Fl_mul3,uUUUU)
install(Fl_mul4,uUUUU)
install(Fl_sqr1,uUUU)
install(Fl_sqr2,uUUU)
install(Fl_sqr3,uUUU)
<<<<<<< HEAD
install(Fl_sqr4,uUUU)
=======
install(Fl_sqr4,uUU)
Blim = if (sizebyte(0)==16, 32, 16);
>>>>>>> handle 32/64 bits

handle(B, v) =
{ my(w = vecsort(v,,1), [a,b,c] = w);
  printf("%Ps: %Ps: %Ps: %.2f, %.2f\n", B, v, Vec(w),
         v[b]/v[a]*1., v[c]/v[a]*1.);
}
domul(B) = 
{
  p=randomprime([2^(B-1),2^B]);
  pi=get_Fl_red(p);
  a=random([p\2,p-1]);
  b=random([p\2,p-1]); t = oo;
  gettime();
  for (i=1,10^7,);
  t0 = gettime();
  if (B < Blim,
    for(i=1,10^7,Fl_mul1(a,b,p,pi));
    t=gettime()-t0;
  );
  for(i=1,10^7,Fl_mul2(a,b,p,pi));
  t2=gettime()-t0;
  for(i=1,10^7,Fl_mul3(a,b,p,pi));
  t3=gettime()-t0;
  for(i=1,10^7,Fl_mul4(a,b,p,pi));
  t4=gettime()-t0; handle(B, [t,t2,t3,t4]);
}
dosqr(B) = 
{
  p=randomprime([2^(B-1),2^B]);
  pi=get_Fl_red(p);
  a=random([p\2,p-1]);
  b=random([p\2,p-1]); t = oo;
  gettime();
  for (i=1,10^7,);
  t0 = gettime();
  if (B < Blim,
    for(i=1,10^7,Fl_sqr1(a,p,pi));
    t=gettime()-t0;
  );
  for(i=1,10^7,Fl_sqr2(a,p,pi));
  t2=gettime()-t0;
  for(i=1,10^7,Fl_sqr3(a,p,pi));
  t3=gettime()-t0;
  for(i=1,10^7,Fl_sqr4(a,p,pi));
  t4=gettime()-t0; handle(B, [t,t2,t3,t4]);
}
default(timer,0);
for (i=4, 2*Blim, domul(i));
print()
for (i=4, 2*Blim, dosqr(i));
