P0(x)=10*x^2+16*x+13/2;
P1(x)=10*x^2+24*x+29/2;
Q0(x)=-16*(x+1)^4;
Q1(x)=(2*x+3)^4/4;
a=(n->if(n==0,[1,7],[P1(n-1),P0(n)]));
b=(n->if(n==0,[-1/2,Q0(0)],[Q1(n-1),Q0(n)]));
ab=[a,b];cflimit(ab)-Catalan;
cfasymp(ab)
