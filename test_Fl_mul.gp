install(get_Fl_red,uU)
install(Fl_mul1,uUUU)
install(Fl_mul2,uUUU)
install(Fl_mul3,uUUUU)
install(Fl_mul4,uUUUU)
install(Fl_sqr1,uUU)
install(Fl_sqr2,uUU)
install(Fl_sqr3,uUUU)
install(Fl_sqr4,uUUU)

domul(B) = 
{
p=randomprime([2^(B-1),2^B]);
pi=get_Fl_red(p);
a=random(p);
b=random(p); t = oo;
gettime();
if (B < 32,
  for(i=1,10^7,Fl_mul1(a,b,p));
  t=gettime();
);
for(i=1,10^7,Fl_mul2(a,b,p));
t2=gettime();
for(i=1,10^7,Fl_mul3(a,b,p,pi));
t3=gettime();
for(i=1,10^7,Fl_mul4(a,b,p,pi));
t4=gettime();
 v = [t,t2,t3,t4]; w = vecsort(v,,1); print(B, ": ", v, ": ", w, ": ", p);
}

default(timer,0);
for (i=4, 64, domul(i));

dosqr(B) = 
{
p=randomprime([2^(B-1),2^B]);
pi=get_Fl_red(p);
a=random(p);
b=random(p); t = oo;
gettime();
if (B < 32,
  for(i=1,10^7,Fl_sqr1(a,p));
  t=gettime();
);
for(i=1,10^7,Fl_sqr2(a,p));
t2=gettime();
for(i=1,10^7,Fl_sqr3(a,p,pi));
t3=gettime();
for(i=1,10^7,Fl_sqr4(a,p,pi));
t4=gettime();
 v = [t,t2,t3,t4]; w = vecsort(v,,1); print(B, ": ", v, ": ", w, ": ", p);
}
for (i=4, 64, dosqr(i));
