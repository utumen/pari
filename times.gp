times3(D,T,b)=
{
  default(realbitprecision,b);
  t1=getwalltime();
  lfunlarge(D,1/2+T*I,"EM");
  t2=getwalltime();r1=t2-t1;t1=t2;
  lfunlarge(D,1/2+T*I,"ZF");
  t2=getwalltime();r2=t2-t1;t1=t2;
  lfunlarge(D,1/2+T*I,"ZFN");
  t2=getwalltime();r2N=t2-t1;t1=t2;
  lfunlarge(D,1/2+T*I,"RS");
  t2=getwalltime();r3=t2-t1;t1=t2;
  [r1,r2,r2N,r3];
}

times2(D,T,b)=
{
  default(realbitprecision,b);
  t1=getwalltime();
  lfunlarge(D,1/2+T*I,"ZF");
  t2=getwalltime();r2=t2-t1;t1=t2;
  lfunlarge(D,1/2+T*I,"ZFN");
  t2=getwalltime();r2N=t2-t1;t1=t2;
  lfunlarge(D,1/2+T*I,"RS");
  t2=getwalltime();r3=t2-t1;t1=t2;
  [r2,r2N,r3];
}

timesRS(D,T,b)=
{
  default(realbitprecision,b);
  t1=getwalltime();
  lfunlarge(D,1/2+T*I,"RS");
  t2=getwalltime();r3=t2-t1;t1=t2;
  [r3];
}

timesZF(D,T,b)=
{
  default(realbitprecision,b);
  t1=getwalltime();
  lfunlarge(D,1/2+T*I,"ZF");
  t2=getwalltime();r3=t2-t1;t1=t2;
  [r3];
}

timesZFN(D,T,b)=
{
  default(realbitprecision,b);
  t1=getwalltime();
  lfunlarge(D,1/2+T*I,"ZFN");
  t2=getwalltime();r3=t2-t1;t1=t2;
  [r3];
}

times0(T,b)=
{
  default(realbitprecision,b);
  t1=getwalltime();
  lfunlarge(,1/2+T*I,"RS");
  t2=getwalltime();r1=t2-t1;t1=t2;
  lfunlarge(0,1/2+T*I,"RS");
  t2=getwalltime();r2=t2-t1;t1=t2;
  lfunlarge(1,1/2+T*I,"RS");
  t2=getwalltime();r3=t2-t1;t1=t2;
  [r1,r2,r3];
}



  
