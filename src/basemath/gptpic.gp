t;a;
install("gvar","lG");
print1(a);
print1(" ");
print(gvar(a));
print1(t);
print1(" ");
print(gvar(t));
p=7;e=6;pe=p^e;h=5;T=a^4+a+1;
RandZqXn()=Pol(vector(h,i,random(pe*T)),t);
install("ZqXn_0","ULL");
install("ZqXn_1","ULL");
install("ZqXn_scalar","GULL");
install("ZqXn_setprec","GUL");
install("ZqXn_add","GG");
install("ZqXn_sub","GG");
install("ZqXn_mul","GGGG");
install("ZqXn_inv","GGGGL");
install("ZqXn_div","GGGGGL");
install("ZqXnM_mul","GGGG");
install("ZqXnM_inv","GGGGL");
A=matrix(3,3,i,j,RandZqXn());


