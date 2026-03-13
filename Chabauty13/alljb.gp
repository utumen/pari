read("LoadData.gp");
read("mkJ.gp");
read("ConvertData.gp");
read("MW.gp");
read("magic.gp");
read("jbcode.gp");
read("dlog.gp");
read("PZ.gp");

QuadMap(disc)=
{
	my(X,mX,nX,S);
	X=vector(5,i,jb(disc,i));
	[mX,nX]=apply(Jlog,X[1][1..2]);
	S=apply(x->PJcoord(PJ,x,mX,nX),X);
}
