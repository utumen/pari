/* Copyright (C) 2020  The PARI group.

This file is part of the PARI/GP package.

PARI/GP is free software; you can redistribute it and/or modify it under the
terms of the GNU General Public License as published by the Free Software
Foundation. It is distributed in the hope that it will be useful, but WITHOUT
ANY WARRANTY WHATSOEVER.

Check the License for details. You should have received a copy of it, along
with the package; see the file 'COPYING'. If not, write to the Free Software
Foundation, Inc., 51 Franklin Street, Fifth Floor, Boston, MA 02110-1301 USA. */

#include <gmp.h>
#include "pari.h"
#include "paripriv.h"

/**********************************************************************/
/*                           Atan algo 1                              */
/**********************************************************************/

static GEN
atanalgo1(GEN X, long N, long prec)
{
  const long VK[300] = {294362129962575675, 294362129962575675, 294362129962575675, 294362129962575675, 294362129962575675, 294362129962575675, 294362129962575675, 294362129962575675, 294362129962575675, 294362129962575675, 294362129962575675, 294362129962575675, 294362129962575675, 294362129962575675, 294362129962575675, 294362129962575675, 294362129962575675, 294362129962575675, 294362129962575675, 294362129962575675, 294362129962575675, 294362129962575675, 294362129962575675, 1407036509309335905, 1407036509309335905, 1407036509309335905, 1407036509309335905, 1407036509309335905, 1407036509309335905, 1407036509309335905, 1407036509309335905, 1407036509309335905, 1407036509309335905, 1407036509309335905, 1407036509309335905, 3022612147966586175, 3022612147966586175, 3022612147966586175, 3022612147966586175, 3022612147966586175, 3022612147966586175, 3022612147966586175, 3022612147966586175, 3022612147966586175, 3022612147966586175, 3022612147966586175, 888711635407604085, 888711635407604085, 888711635407604085, 888711635407604085, 888711635407604085, 888711635407604085, 888711635407604085, 888711635407604085, 888711635407604085, 888711635407604085, 122543567448427125, 122543567448427125, 122543567448427125, 122543567448427125, 122543567448427125, 122543567448427125, 122543567448427125, 122543567448427125, 122543567448427125, 9105593835673139805, 9105593835673139805, 9105593835673139805, 9105593835673139805, 9105593835673139805, 9105593835673139805, 9105593835673139805, 9105593835673139805, 9105593835673139805, 9105593835673139805, 1436475539060138115, 1436475539060138115, 1436475539060138115, 1436475539060138115, 1436475539060138115, 1436475539060138115, 1436475539060138115, 1436475539060138115, 1436475539060138115, 3774697412216237325, 3774697412216237325, 3774697412216237325, 3774697412216237325, 3774697412216237325, 3774697412216237325, 3774697412216237325, 3774697412216237325, 3774697412216237325, 6450591601139650965, 6450591601139650965, 6450591601139650965, 6450591601139650965, 6450591601139650965, 6450591601139650965, 6450591601139650965, 6450591601139650965, 6450591601139650965, 90502868863960245, 90502868863960245, 90502868863960245, 90502868863960245, 90502868863960245, 90502868863960245, 90502868863960245, 90502868863960245, 486055093427078175, 486055093427078175, 486055093427078175, 486055093427078175, 486055093427078175, 486055093427078175, 486055093427078175, 486055093427078175, 1394001239405486985, 1394001239405486985, 1394001239405486985, 1394001239405486985, 1394001239405486985, 1394001239405486985, 1394001239405486985, 1394001239405486985, 463483701161091765, 463483701161091765, 463483701161091765, 463483701161091765, 463483701161091765, 463483701161091765, 463483701161091765, 463483701161091765, 39617398074679425, 39617398074679425, 39617398074679425, 39617398074679425, 39617398074679425, 39617398074679425, 39617398074679425, 1110548668839482565, 1110548668839482565, 1110548668839482565, 1110548668839482565, 1110548668839482565, 1110548668839482565, 1110548668839482565, 1110548668839482565, 81793000651633635, 81793000651633635, 81793000651633635, 81793000651633635, 81793000651633635, 81793000651633635, 81793000651633635, 2441355314710036725, 2441355314710036725, 2441355314710036725, 2441355314710036725, 2441355314710036725, 2441355314710036725, 2441355314710036725, 2441355314710036725, 7729861911853563405, 7729861911853563405, 7729861911853563405, 7729861911853563405, 7729861911853563405, 7729861911853563405, 7729861911853563405, 7729861911853563405, 5234007283388477685, 5234007283388477685, 5234007283388477685, 5234007283388477685, 5234007283388477685, 5234007283388477685, 5234007283388477685, 5234007283388477685, 7469656266066427125, 7469656266066427125, 7469656266066427125, 7469656266066427125, 7469656266066427125, 7469656266066427125, 7469656266066427125, 7469656266066427125, 402813809570337165, 402813809570337165, 402813809570337165, 402813809570337165, 402813809570337165, 402813809570337165, 402813809570337165, 517914380510090655, 517914380510090655, 517914380510090655, 517914380510090655, 517914380510090655, 517914380510090655, 517914380510090655, 44008468151872455, 44008468151872455, 44008468151872455, 44008468151872455, 44008468151872455, 44008468151872455, 44008468151872455, 834577359361220475, 834577359361220475, 834577359361220475, 834577359361220475, 834577359361220475, 834577359361220475, 834577359361220475, 209427726494050785, 209427726494050785, 209427726494050785, 209427726494050785, 209427726494050785, 209427726494050785, 209427726494050785, 434836889889567165, 434836889889567165, 434836889889567165, 434836889889567165, 434836889889567165, 434836889889567165, 434836889889567165, 1614304233590417985, 1614304233590417985, 1614304233590417985, 1614304233590417985, 1614304233590417985, 1614304233590417985, 1614304233590417985, 397026184368115575, 397026184368115575, 397026184368115575, 397026184368115575, 397026184368115575, 397026184368115575, 397026184368115575, 808899599224910655, 808899599224910655, 808899599224910655, 808899599224910655, 808899599224910655, 808899599224910655, 808899599224910655, 589982785610125635, 589982785610125635, 589982785610125635, 589982785610125635, 589982785610125635, 589982785610125635, 589982785610125635, 3566988006147483225, 3566988006147483225, 3566988006147483225, 3566988006147483225, 3566988006147483225, 3566988006147483225, 3566988006147483225, 1430517411815797305, 1430517411815797305, 1430517411815797305, 1430517411815797305, 1430517411815797305, 1430517411815797305, 1430517411815797305, 1027755530494712145, 1027755530494712145, 1027755530494712145, 1027755530494712145, 1027755530494712145, 1027755530494712145, 1027755530494712145, 6125502065280052455, 6125502065280052455, 6125502065280052455, 6125502065280052455, 6125502065280052455, 6125502065280052455, 6125502065280052455, 484690918985848575, 484690918985848575, 484690918985848575, 484690918985848575, 484690918985848575, 484690918985848575, 484690918985848575, 8593942326061076355, 8593942326061076355, 8593942326061076355, 8593942326061076355, 8593942326061076355, 8593942326061076355, 8593942326061076355};
  const long UK[300] = {294362129962575675, 98120709987525225, 58872425992515135, 42051732851796525, 32706903329175075, 26760193632961425, 22643240766351975, 19624141997505045, 17315419409563275, 15492743682240825, 14017244283932175, 12798353476633725, 11774485198503027, 10902301109725025, 10150418274571575, 9495552579437925, 8920064544320475, 8410346570359305, 7955733242231775, 7547746922117325, 7179564145428675, 6845630929362225, 6541380665835015, 29936947006581615, 28715030802231345, 27588951162928155, 26547858666213885, 25582481987442471, 24684851040514665, 23848076428971795, 23066172283759605, 22333912846179935, 21646715527835937, 21000544915064715, 20391833468251245, 42572002084036425, 41405645862555975, 40301495306221149, 39254703220345275, 38260913265399825, 37316199357612175, 36417013830922725, 35560142917253955, 34742668367432025, 33961934246815575, 33215518109522925, 9556039090404345, 9354859320080043, 9161975622758805, 8976885206137415, 8799125103045585, 8628268304928195, 8463920337215277, 8305716218762655, 8153317756033065, 8006411129798235, 1084456349101125, 1065596238681975, 1047380918362625, 1029777877717875, 1012756755772125, 996289166247375, 980348539587417, 964909979908875, 949950135259125, 69508349890634655, 68463111546414585, 67448843227208443, 66464188581555765, 65507869321389495, 64578679685625105, 63675481368343635, 62797198866711309, 61942815208660815, 61111368024651945, 9513083040133365, 9388729013464955, 9267584122968633, 9149525726497695, 9034437352579485, 8922208317143715, 8812733368467105, 8705912357940231, 8601649934491845, 22335487646249925, 22074253872609575, 21819060186221025, 21569699498378499, 21325974080317725, 21087695040314175, 20854681835448825, 20626761815389275, 20403769795763445, 34495142252083695, 34130114291744185, 33772730896019115, 33422754410050005, 33079956928921287, 32744119802739345, 32415033171556035, 32092495528057965, 31776313306106655, 441477409092489, 437211926879035, 433028080688805, 428923549118295, 424896097952865, 420943576111443, 417063911815485, 413255108967855, 2199344314149675, 2179619253036225, 2160244859675903, 2141211865317525, 2122511325009075, 2104134603580425, 2086073362347975, 2068319546498205, 5881861769643405, 5832641169060615, 5784237507906585, 5736630614837395, 5689800977165253, 5643729714192255, 5598398551829265, 5553789798428235, 1831951387988505, 1817583141808203, 1803438525918645, 1789512359695335, 1775799621306865, 1762295441677155, 1748995098721101, 1735894011839295, 147276572768325, 146189660792175, 145118674266225, 144063265726107, 143023097742525, 141997842561575, 140987181760425, 3924200243249055, 3896661995928009, 3869507556931995, 3842728957922085, 3816318449620215, 3790268494332705, 3764571758777907, 3739221107203645, 273555186125865, 271737543693135, 269943896540045, 268173772628307, 266426712220305, 264702267481015, 263000002095285, 7799857235495325, 7750334332412815, 7701436324006425, 7653151456771275, 7605468270124725, 7558375587337575, 7511862506800113, 7465918393608675, 23495021008673445, 23353057135509255, 23212798534094785, 23074214662249443, 22937275702829565, 22801952542340895, 22668216750303705, 22536040559339835, 15171035604024573, 15083594476623855, 14997155539795065, 14911701662075435, 14827216100250645, 14743682488418247, 14661084827418705, 14579407474619715, 20691568604062125, 20577565471257375, 20464811687853225, 20353286828518875, 20242970910749125, 20133844382928375, 20025888112778625, 19919083376177139, 1068471643422645, 1062833270634135, 1057254093360465, 1051733184256755, 1046269635247629, 1040862557029295, 1035511078586985, 1324589208465705, 1317848296463335, 1311175646860989, 1304570227985115, 1298031028847345, 1291557058628655, 1285147346178885, 108662884325611, 108128914378065, 107600166630495, 107076564846405, 106558034266035, 106044501570777, 105535894848615, 1991831406590025, 1982369024610975, 1972996121421325, 1963711433791107, 1954513722157425, 1945401770072775, 1936374383668725, 483666804836145, 481443049411611, 479239648727805, 477056324587815, 474892803841385, 472748818270995, 470624104481013, 972789462840195, 968456324921085, 964161618380415, 959904834193305, 955685472284763, 951503041333845, 947357058582935, 3501744541410885, 3486618215098095, 3471622007721329, 3456754247516955, 3442013291237565, 3427397523546535, 3412905356427945, 835844598669717, 832340009157475, 828864685528425, 825418262719575, 822000381714525, 818610689418795, 815248838538225, 1654191409457895, 1647453358910205, 1640769978143835, 1634140604494769, 1627564585965615, 1621041281011845, 1614570058333155, 1172928003201045, 1168282743782427, 1163674133353305, 1159101739902015, 1154565138180285, 1150063909571395, 1145597641961409, 6899396530265925, 6872809260399775, 6846426115446225, 6820244753628075, 6794262868852349, 6768478190033175, 6742888480430025, 2694006425265155, 2683897583144085, 2673864321151023, 2663905794815265, 2654021172199995, 2644209633670605, 2634470371668135, 1885789964210481, 1878894936919035, 1872050146620605, 1865255046269895, 1858509096735465, 1851811766657139, 1845162532306485, 10957964338604745, 10918898512085655, 10880110240284285, 10841596575716907, 10803354612486865, 10765381485553695, 10727674370017605, 845882930167275, 842940728671041, 840018923718975, 837117303947925, 834235660905075, 831373788998025, 828531485445895, 14640446892778665, 14590734000103695, 14541357573707405, 14492314209209235, 14443600548001809, 14395213276484215, 14347149125310645};
  long m = (long)ceil(sqrt((double)N) / 2) << 1, k, tmp;
  GEN T = cgetg(m + 1, t_VEC), S = real_0(prec);
  if (typ(X) != t_REAL) pari_err(e_MISC, "should not be here");
  gel(T, 1) = sqrr(X); gel(T, 2) = sqrr(gel(T, 1));
  for (k = 4; k <= m; k += 2)
  {
    long k2 = k >> 1;
    gel(T, k - 1) = mulrr(gel(T, k2), gel(T, k2 - 1));
    gel(T, k) = sqrr(gel(T, k2));
  }
  for (k = N - 1; k >= 0; k--)
  {
    if (VK[k + 1] != VK[k] && k < N - 1)
    {
      if (!(k & 1L)) S = addsr(VK[k + 1], S);
      S = mulsr(VK[k], S);
      S = divrs(S, VK[k + 1]);
      if (!(k & 1L)) S = subrs(S, VK[k]);
    }
    tmp = k & 1L ? -UK[k] : UK[k];
    if (!(k % m))
    {
      S = addsr(tmp, S);
      if (k) S = mulrr(S, gel(T, m));
    }
    else S = addrr(S, mulsr(tmp, gel(T, k % m)));
  }
  S = divrs(S, VK[0]);
  return mulrr(X, S);
}

GEN
atanarbspec(GEN x, long bit)
{
  pari_sp ltop = avma;
  GEN X2, Y;
  long e = expo(x) + 1, w, r, N, prec = nbits2prec(bit);
  if (e < -bit / 2 - 2) return x;
  w = bit - minss(0, e) + 4;
  if (w > 4608) return gatan(x, prec);
  r = -e;
  N = (w + r - 1) / (r << 1);
  switch (N)
  {
    case 0: Y = real_0(prec); break;
    case 1: Y = x; break;
    case 2: Y = mulrr(x, subsr(1, divrs(sqrr(x), 3))); break;
    case 3: X2 = sqrr(x); Y = divrs(mulrr(x, addrs(mulrr(X2, subrs(mulsr(3, X2), 5)), 15)), 15); break;
    case 4: X2 = negr(sqrr(x)); Y = divrs(mulrr(x, addsr(105, mulrr(X2, addsr(35, mulrr(X2, addsr(21, mulsr(15, X2))))))), 105); break;
    default: Y = atanalgo1(x, N, prec); break;
  }
  return gerepileupto(ltop, Y);
}

GEN
atanhalgo1prec(GEN x, long N, long prec)
{ return gen_0; }

GEN
atanhspec(GEN x, long bit)
{
  pari_sp ltop = avma;
  GEN X2, Y;
  long e, w, r, N, prec = nbits2prec(bit);
  if (typ(x) != t_REAL) x = gtofp(x, prec);
  e = expo(x) + 1; if (e < -bit / 2 - 2) return x;
  w = bit - minss(0, e) + 4;
  if (w > 4608) return gatan(x, prec);
  r = -e;
  N = (w + r - 1) / (r << 1);
  if (N >= 5) return gatanh(x, prec);
  switch (N)
  {
    case 0: Y = real_0(prec); break;
    case 1: Y = x; break;
    case 2: Y = mulrr(x, addsr(1, divrs(sqrr(x), 3))); break;
    case 3: X2 = sqrr(x); Y = divrs(mulrr(x, addrs(mulrr(X2, addrs(mulsr(3, X2), 5)), 15)), 15); break;
    case 4: X2 = sqrr(x); Y = divrs(mulrr(x, addsr(105, mulrr(X2, addsr(35, mulrr(X2, addsr(21, mulsr(15, X2))))))), 105); output(X2); break;
    default: Y = atanhalgo1prec(x, N, prec); break;
  }
  return gerepileupto(ltop, Y);
}

/* For now computation at 128 bits. */

GEN
logr(GEN x, GEN L2, GEN tab1, GEN tab2)
{
  pari_sp ltop = avma;
  GEN S = real_0(4), y, z;
  long e, i;
  if (typ(x) != t_REAL) x = gtofp(x, 4);
  if (signe(x) <= 0) pari_err(e_MISC, "x <= 0 in logr");
  e = expo(x); if (e > 0) { x = shiftr(x, -e); S = mulsr(e, L2); }
  x = subrs(x, 1);
  y = shiftr(x, 11); i = itos(floorr(y));
  if (i) { x = divrs(subrs(y, i), 2048 + i); S = addrr(S, gel(tab1, i)); }
  y = shiftr(x, 22); i = itos(floorr(y));
  if (i) { x = divrs(subrs(y, i), 4194304 + i); S = addrr(S, gel(tab2, i)); }
  z = atanhspec(divrr(x, addsr(2, x)), 128);
  return gerepileupto(ltop, addrr(S, shiftr(z, 1)));
}

/* Same in fixed precision 128. */
/* atanh = (x/15)(15 + 5*x^2 + 3*x^4) */
/* cos = (1/720)(720-360*x^2+30*x^4-x^6) */
/* sin = (x/120)(120-20*x^2+x^4) */
/* VATB128 = 2^128*[1,2,5,15] */
/* VCSB128 = 2^128*[1,2,20,30,120,360,720] */


GEN
atanhspecfix(GEN x, GEN VATB128)
{
  pari_sp ltop = avma;
  GEN X2, Y = gen_0;
  long e, w, r, N;
  e = expi(x) - 127; if (e < -66) return x;
  w = 132 - e; /* Note: e <= 0 */
  r = -e; N = (w + r - 1) / (r << 1);
  switch (N)
  {
    case 0: break;
    case 1: Y = x; break;
    case 2: X2 = shifti(sqri(x), -128);
      Y = shifti(mulii(x, addii(gel(VATB128, 1), divis(X2, 3))), -128); break;
    case 3: X2 = shifti(sqri(x), -128);
      Y = addii(mulsi(3, X2), gel(VATB128, 3));
      Y = addii(shifti(mulii(X2, Y), -128), gel(VATB128, 4));
      Y = shifti(divis(mulii(x, Y), 15), -128); break;
    default: pari_err(e_MISC, "should not be here in atanhspecfix");
  }
  return gerepileupto(ltop, Y);
}

GEN
logr128(GEN x, GEN VATB128, GEN L2, GEN tab1, GEN tab2)
{
  pari_sp ltop = avma;
  GEN S = gen_0, y, z, gi;
  long e, i;
  x = gtofp(x, 4);
  if (signe(x) <= 0) pari_err(e_MISC, "x <= 0 in logr128");
  e = expo(x); if (e > 0) { x = shiftr(x, -e); S = mulsi(e, L2); }
  x = floorr(shiftr(subrs(x, 1), 128));
  y = shifti(x, 11); gi = shifti(y, -128); i = itos(gi);
  if (i)
  {
    x = divis(subii(y, shifti(gi, 128)), 2048 + i);
    S = addii(S, gel(tab1, i));
  }
  y = shifti(x, 22); gi = shifti(y, -128); i = itos(gi);
  if (i)
  {
    x = divis(subii(y, shifti(gi, 128)), 4194304 + i);
    S = addii(S, gel(tab2, i));
  }
  z = atanhspecfix(divii(shifti(x, 128), addii(x, gel(VATB128, 2))), VATB128);
  S = shiftr(gtofp(addii(S, shifti(z, 1)), 4), -128);
  return gerepileupto(ltop, S);
}

GEN
atanarb(GEN x, long bit)
{
  pari_sp ltop = avma;
  GEN X, X1, X2, Y, tab1, tab2;
  long prec = nbits2prec(bit), s, e, w, n, N, p1, p2, r1, r3, r;
  if (typ(x) != t_REAL) x = gtofp(x, prec);
  if (typ(x) != t_REAL) pari_err(e_MISC, "x must be real in atanarb");
  tab1 = const_vec(256, real_0(prec)); tab2 = const_vec(32, real_0(prec));
  s = signe(x); e = expo(x) + 1;
  if (e < -bit / 2 - 2 || s == 0) return x;
  if (e > bit + 2) return s > 0 ? Pi2n(-1, prec) : negr(Pi2n(-1, prec));
  if (s < 0) x = negr(x);
  if (gequal1(x)) return s > 0 ? Pi2n(-2, prec) : negr(Pi2n(-2, prec));
  w = bit - minss(0, e) + 4;
  if (w > 4608) return gatan(x, prec);
  n = (w + 63) >> 6;
  X = cmprs(x, 1) < 0 ? x : invr(x);
  if (w <= 512) { r1 = 8; r3 = 8; } else { r1 = 5; r3 = 10; }
  X1 = shiftr(X, r1); p1 = itos(floorr(X1));
  if (p1) X = divrr(subrs(X1, p1), addsr(1 << r1, mulsr(p1, X)));
  X2 = shiftr(X, r3); p2 = itos(floorr(X2));
  if (p2)
    X = divrr(subrs(shiftr(X, r3), p2), addsr(1 << r3, mulsr(p2, X)));
  r = -expo(X) - 1;
  if (signe(X) < 0 || r < r3 || r > (n << 6))
    pari_err(e_MISC, "bug in atanarb implementation");
  N = (w + r - 1) / (r << 1);
  switch (N)
  {
    case 0: Y = real_0(prec); break;
    case 1: Y = X; break;
    case 2: Y = mulrr(X, subsr(1, divrs(sqrr(X), 3))); break;
    default: Y = atanalgo1(X, N, prec); break;
  }
  if (p1) Y = addrr(Y, gel(tab1, p1));
  if (p2) Y = addrr(Y, gel(tab2, p2));
  if (cmprs(x, 1) > 0) Y = subrr(Pi2n(-1, prec), Y);
  if (s < 0) Y = negr(Y);
  return gerepileupto(ltop, Y);
}

GEN
logr128fix(GEN x, GEN VATB128, GEN L2, GEN tab1, GEN tab2)
{
  pari_sp ltop = avma;
  GEN S = gen_0, y, z, gi;
  long e, i;
  x = gtofp(x, 4);
  if (signe(x) <= 0) pari_err(e_MISC, "x <= 0 in logrfix");
  e = expo(x); if (e > 0) { x = shiftr(x, -e); S = mulsi(e, L2); }
  x = floorr(shiftr(subrs(x, 1), 128));
  y = shifti(x, 11); gi = shifti(y, -128); i = itos(gi);
  if (i)
  {
    x = divis(subii(y, shifti(gi, 128)), 2048 + i);
    S = addii(S, gel(tab1, i));
  }
  y = shifti(x, 22); gi = shifti(y, -128); i = itos(gi);
  if (i)
  {
    x = divis(subii(y, shifti(gi, 128)), 4194304 + i);
    S = addii(S, gel(tab2, i));
  }
  z = atanhspecfix(divii(shifti(x, 128), addii(x, gel(VATB128, 2))), VATB128);
  S = shiftr(gtofp(addii(S, shifti(z, 1)), 4), -128);
  return gerepileupto(ltop, S);
}

/********************************************************************/
/*                 Direct use of mpn_xxx programs                   */
/********************************************************************/

/*
addrrfix: mp_limb_t mpn_add_n(mp_limb_t *RES, const mp_limb_t *x, const mp_limb_t *y, mp_size_t n)
subrrfix: mp_limb_t mpn_sub_n(mp_limb_t *RES, const mp_limb_t *x, const mp_limb_t *y, mp_size_t n)
mulrsfix: mp_limb_t mpn_mul_1(mp_limb_t *RES, const mp_limb_t *x, mp_size_t n, mp_limb_t y)
mulrrfix: void mpn_mul_n(mp_limb_t *RES, const mp_limb_t *x, const mp_limb_t *y, mp_size_t n)
sqrrfix: void mpn_sqr(mp_limb_t *RES, const mp_limb_t *x, mp_size_t n)
mulrsaddfix: mp_lim_t mpn_addmul_1(mp_limb_t *RES, const mp_limb_t *x, mp_size_t n, mp_limb_t y)
divrrfix: void mpn_tdiv_qr(mp_limb_t *QUO, mp_limb_t *REM, mp_size_t qxn, const mp_limb_t *x, mp_size_t nn, const mp_limb_t *y, mp_size_t dn)
(e.g., nn = 2*n, dn = n, qxn = 0; MSB of divisor nonzero)
divrsfix: mp_limb_t mpn_divrem_1(mp_limb_t *RES, mp_size_t qxn, mp_limb_t *x, mp_size_t n, mp_limb_t y)
shiftrlfix: mp_limb_t mpn_lshift(mp_limb_t *RES, const mp_limb_t *x, mp_size_t n, unsigned int count)
shiftrrfix: mp_limb_t mpn_rshift(mp_limb_t *RES, const mp_limb_t *x, mp_size_t n, unsigned int count) 
*/

#define LIMBS(x)  ((mp_limb_t *)((x)+2))
#define F1GEN GEN
#define F0GEN GEN
/* An F1GEN is a t_INT [z[0], z[1], z[2], z[3],..., z[n + 2]] corresponding
   to the real number z[n+2] + [z[n+1],...,z[2]]/2^(64*n).
   z[1] is set to positive sign and lg, not lgefint and correct sign.
   An F0GEN is a t_INT [z[0], z[1], z[2], z[3],..., z[n + 1]] corresponding
   to the real number [z[n+1],...,z[2]]/2^(64*n) < 1.
   z[1] is set to positive sign and lg, not lgefint and correct sign.
   Present implementation assumes GMP kernel and 64 bit word. */
  
static F1GEN
cgetf1(long n)
{ GEN z = cgeti(n + 3); z[1] = evallgefint(n + 3) | evalsigne(1); return z; }

static F0GEN
cgetf0(long n)
{ GEN z = cgeti(n + 2); z[1] = evallgefint(n + 2) | evalsigne(1); return z; }

F1GEN
rcopy1fix(F1GEN x, long n)
{ F1GEN y = cgetf1(n);
  long i; for (i = 2; i <= n + 2; i++) y[i] = x[i]; return y; }

F0GEN
rcopy0fix(F1GEN x, long n)
{ F0GEN y = cgetf0(n);
  long i; for (i = 2; i <= n + 1; i++) y[i] = x[i]; return y; }

F0GEN
rcopy10fix(F1GEN x, long n)
{
  F0GEN y;
  long i;
  if (x[n + 2]) pari_err(e_MISC, "overflow in rcopy10fix");
  y = cgetf0(n); for (i = 2; i <= n + 1; i++) y[i] = x[i]; return y;
}

F1GEN
rcopy01fix(F0GEN x, long n)
{
  F1GEN y = cgetf1(n);
  long i;
  for (i = 2; i <= n + 1; i++) y[i] = x[i]; y[n + 2] = 0; return y;
}

F1GEN
rto1fix(GEN x, mp_size_t n)
{
  F1GEN z = cgetf1(n);
  long e = expo(x), lx = lg(x), i;
  if (e < 0)
  {
    long e64 = (-e - 1) & 63L, co = (-e - 1) >> 6;
    for (i = 2; i <= n + 1 - co; i++) z[n + 3 - i - co] = i >= lx ? 0 : x[i];
    if (e64) (void)mpn_rshift(LIMBS(z), LIMBS(z), n - co, e64);
    for (i = n + 2 - co; i <= n + 2; i++) z[i] = 0;
  }
  else
  {
    if (e > 62) pari_err(e_MISC, "overflow in rtofix1");
    for (i = 2; i <= n + 1; i++) z[n + 3 - i] = i >= lx ? 0 : x[i];
    z[n + 2] = (ulong)mpn_lshift(LIMBS(z), LIMBS(z), n, e + 1);
  }
  return z;
}

F0GEN
rto0fix(GEN x, mp_size_t n)
{
  F0GEN z = cgetf0(n);
  long e = expo(x), lx = lg(x), i, e64, co;
  if (e >= 0) pari_err(e_MISC, "overflow in rtofix0");
  e64 = (-e - 1) & 63L; co = (-e - 1) >> 6;
  for (i = 2; i <= n + 1 - co; i++) z[n + 3 - i - co] = i >= lx ? 0 : x[i];
  if (e64) (void)mpn_rshift(LIMBS(z), LIMBS(z), n - co, e64);
  for (i = n + 2 - co; i <= n + 1; i++) z[i] = 0;
  return z;
}

/* Warning z[1] is destroyed. No matter since not used in fix instructions. */

GEN
fix1tor(F1GEN z, mp_size_t n)
{
  GEN x;
  long i;
  for (i = n + 2; i >= 2; i--) if (z[i]) break;
  if (i == 1) { z[1] = evallgefint(2) || evalsigne(0); }
  else z[1] = evallgefint(i + 1) | evalsigne(1);
  x = cgetr(z[n + 2] ? n + 3 : n + 2);
  affir(z, x); return shiftr(x, -(n << 6));
}

GEN
fix0tor(F0GEN z, mp_size_t n)
{
  GEN x;
  long i;
  for (i = n + 1; i >= 2; i--) if (z[i]) break;
  if (i == 1) { z[1] = evallgefint(2) || evalsigne(0); }
  else z[1] = evallgefint(i + 1) | evalsigne(1);
  x = cgetr(n + 2); affir(z, x); return shiftr(x, -(n << 6));
}

F1GEN
realzero1fix(mp_size_t n)
{
  F1GEN z = cgetf1(n);
  long i; for (i = 2; i <= n + 2; i++) z[i] = 0; return z; }

F0GEN
realzero0fix(mp_size_t n)
{
  F0GEN z = cgetf0(n);
  long i; for (i = 2; i <= n + 1; i++) z[i] = 0; return z; }

F1GEN
add11fix(F1GEN x, F1GEN y, mp_size_t n)
{
  F1GEN z = cgetf1(n);
  ulong hi = (ulong)mpn_add_n(LIMBS(z), LIMBS(x), LIMBS(y), n + 1);
  if (hi) pari_err(e_MISC, "overflow in add11fix");
  return z;
}

F0GEN
add00fix(F0GEN x, F0GEN y, mp_size_t n)
{
  F0GEN z = cgetf0(n);
  ulong hi = (ulong)mpn_add_n(LIMBS(z), LIMBS(x), LIMBS(y), n);
  if (hi) pari_err(e_MISC, "overflow in add00fix");
  return z;
}

F1GEN
add10fix(F1GEN x, F0GEN y, mp_size_t n)
{
  F1GEN z = cgetf1(n);
  ulong hi = (ulong)mpn_add_n(LIMBS(z), LIMBS(x), LIMBS(y), n);
  ulong tmp = x[n + 2] + hi;
  if (tmp < hi) pari_err(e_MISC, "overflow in add10fix");
  z[n + 2] = tmp; return z;
}

F1GEN
adds1fix(F1GEN x, ulong a, mp_size_t n)
{
  F1GEN z;
  ulong tmp = x[n + 2] + a;
  long i;
  if (tmp < a) pari_err(e_MISC, "overflow in add1sfix");
  z = cgetf1(n); for (i = 2; i <= n + 1; i++) z[i] = x[i];
  z[n + 2] = tmp; return z;
}

F1GEN
subs1fix(F1GEN x, ulong a, mp_size_t n)
{
  F1GEN z;
  long i;
  if (a > x[n + 2]) pari_err(e_MISC, "overflow in sub1sfix");
  z = cgetf1(n);
  for (i = 2; i <= n + 1; i++) z[i] = x[i];
  z[n + 2] = x[n + 2] - a; return z;
}

F0GEN
subs10fix(F1GEN x, ulong a, mp_size_t n)
{
  F0GEN z;
  long i;
  if (a != x[n + 2]) pari_err(e_MISC, "overflow in sub1sfix");
  z = cgetf0(n); for (i = 2; i <= n + 1; i++) z[i] = x[i]; return z;
}

F1GEN
muls1fix(F1GEN x, ulong a, mp_size_t n)
{
  F1GEN z = cgetf1(n);
  ulong hi = (ulong)mpn_mul_1(LIMBS(z), LIMBS(x), n + 1, (mp_limb_t)a);
  if (hi) pari_err(e_MISC, "overflow in mul1sfix");
  return z;
}

F0GEN
muls0fix(F1GEN x, ulong a, mp_size_t n)
{
  F0GEN z = cgetf0(n);
  ulong hi = (ulong)mpn_mul_1(LIMBS(z), LIMBS(x), n, (mp_limb_t)a);
  if (hi) pari_err(e_MISC, "overflow in mul0sfix");
  return z;
}

F1GEN
muls10fix(F0GEN x, ulong a, mp_size_t n)
{
  F1GEN z = cgetf1(n);
  ulong hi = (ulong)mpn_mul_1(LIMBS(z), LIMBS(x), n, (mp_limb_t)a);
  z[n + 2] = hi; return z;
}

void
mulsadd1fix(F1GEN z, F1GEN x, ulong a, mp_size_t n)
{
  ulong hi = (ulong)mpn_addmul_1(LIMBS(z), LIMBS(x), n + 1, (mp_limb_t)a);
  if (hi) pari_err(e_MISC, "overflow in mul1saddfix");
  return;
}

void
mulsadd0fix(F0GEN z, F0GEN x, ulong a, mp_size_t n)
{
  ulong hi = (ulong)mpn_addmul_1(LIMBS(z), LIMBS(x), n, (mp_limb_t)a);
  if (hi) pari_err(e_MISC, "overflow in mul0saddfix");
  return;
}

void
mulsadd10fix(F1GEN z, F0GEN x, ulong a, mp_size_t n)
{
  ulong hi = (ulong)mpn_addmul_1(LIMBS(z), LIMBS(x), n, (mp_limb_t)a);
  ulong tmp = z[n + 2] + hi;
  if (tmp < hi) pari_err(e_MISC, "overflow in mul10saddfix");
  z[n + 2] = tmp; return;
}

F1GEN
mul11fix(F1GEN x, F1GEN y, mp_size_t n)
{
  F1GEN tmp = cgetf1(2 * n + 1), z = cgetf1(n);
  long i;
  mpn_mul_n(LIMBS(tmp), LIMBS(x), LIMBS(y), n + 1);
  if (tmp[2 * n + 3]) pari_err(e_MISC, "overflow in mul11fix");
  for (i = 2; i <= n + 2; i++) z[i] = tmp[i + n];
  return z;
}

F0GEN
mul00fix(F0GEN x, F0GEN y, mp_size_t n)
{
  F0GEN tmp = cgetf0(2 * n), z = cgetf0(n);
  long i;
  mpn_mul_n(LIMBS(tmp), LIMBS(x), LIMBS(y), n);
  for (i = 2; i <= n + 1; i++) z[i] = tmp[i + n]; return z;
}

F1GEN
mul10fix(F1GEN x, F0GEN y, mp_size_t n)
{
  F1GEN tmp = cgetf1(2 * n), z = cgetf1(n);
  long i;
  (void)mpn_mul(LIMBS(tmp), LIMBS(x), n + 1, LIMBS(y), n);
  for (i = 1; i <= n + 2; i++) z[i] = tmp[i + n]; return z;
}

F0GEN
mul100fix(F1GEN x, F0GEN y, mp_size_t n)
{
  F1GEN tmp = cgetf1(2 * n);
  F0GEN z = cgetf0(n);
  long i;
  (void)mpn_mul(LIMBS(tmp), LIMBS(x), n + 1, LIMBS(y), n);
  if (tmp[2 * n + 2]) pari_err(e_MISC, "overflow in mul100fix");
  for (i = 1; i <= n + 1; i++) z[i] = tmp[i + n]; return z;
}

F1GEN
squ11fix(F1GEN x, mp_size_t n)
{
  F1GEN tmp = cgetf1(2 * n + 1), z = cgetf1(n);
  long i;
  mpn_sqr(LIMBS(tmp), LIMBS(x), n + 1);
  if (tmp[2 * n + 3]) pari_err(e_MISC, "overflow in squ11fix");
  for (i = 2; i <= n + 2; i++) z[i] = tmp[i + n];
  return z;
}

F1GEN
squ10fix(F0GEN x, mp_size_t n)
{
  F0GEN tmp = cgetf0(2 * n), z = cgetf1(n);
  long i;
  mpn_sqr(LIMBS(tmp), LIMBS(x), n);
  for (i = 2; i <= n + 1; i++) z[i] = tmp[i + n]; z[n + 2] = 0; return z;
}

F0GEN
squ00fix(F0GEN x, mp_size_t n)
{
  F0GEN tmp = cgetf0(2 * n), z = cgetf0(n);
  long i;
  mpn_sqr(LIMBS(tmp), LIMBS(x), n);
  for (i = 2; i <= n + 1; i++) z[i] = tmp[i + n]; return z;
}

F1GEN
divs1fix(F1GEN x, ulong a, mp_size_t n)
{
  F1GEN z = cgetf1(n);
  (void)mpn_divrem_1(LIMBS(z), 0, LIMBS(x), n + 1, (mp_limb_t)a);
  return z;
}

F0GEN
divs0fix(F0GEN x, ulong a, mp_size_t n)
{
  F0GEN z = cgetf0(n);
  (void)mpn_divrem_1(LIMBS(z), 0, LIMBS(x), n, (mp_limb_t)a);
  return z;
}

F0GEN
divs10fix(F1GEN x, ulong a, mp_size_t n)
{
  F1GEN z;
  if (x[n + 2] >= a) pari_err(e_MISC, "overflow in div10sfix");
  z = cgetf1(n);
  (void)mpn_divrem_1(LIMBS(z), 0, LIMBS(x), n + 1, (mp_limb_t)a);
  setlg(z, n + 2); setlgefint(z, n + 2); return z;
}

F1GEN
shiftr1fix(F1GEN x, ulong sh, mp_size_t n)
{
  F1GEN z = cgetf1(n);
  unsigned int sh64 = sh & 63L;
  ulong co = sh >> 6, i;
  if (sh64) (void)mpn_rshift(LIMBS(z), LIMBS(x), n + 1, sh64);
  if (co)
    for (i = 2; i <= n + 2; i++) z[i] = i <= n + 2 - co ? z[i + co] : 0;
  return z;
}

F0GEN
shiftr0fix(F0GEN x, ulong sh, mp_size_t n)
{
  F0GEN z = cgetf0(n);
  unsigned int sh64 = sh & 63L;
  ulong co = sh >> 6, i;
  if (sh64) (void)mpn_rshift(LIMBS(z), LIMBS(x), n, sh64);
  if (co)
    for (i = 2; i <= n + 1; i++) z[i] = i <= n + 1 - co ? z[i + co] : 0;
  return z;
}

F0GEN
shiftr10fix(F1GEN x, ulong sh, mp_size_t n)
{
  F1GEN z = cgetf1(n);
  unsigned int sh64 = sh & 63L;
  ulong co = sh >> 6, i;
  if (sh64) (void)mpn_rshift(LIMBS(z), LIMBS(x), n + 1, sh64);
  if (co)
    for (i = 2; i <= n + 2; i++) z[i] = i <= n + 2 - co ? z[i + co] : 0;
  if (z[n + 2]) pari_err(e_MISC, "overflow in shiftr10fix");
  setlg(z, n + 2); setlgefint(z, n + 2); return z;
}

F1GEN
shiftl1fix(F1GEN x, ulong sh, mp_size_t n)
{
  F1GEN z = cgetf1(n);
  unsigned int sh64 = sh & 63L;
  ulong co = sh >> 6, i, hi = 0;
  if (co)
  {
    for (i = n + 3 - co; i <= n + 2; i++)
      if (x[i]) pari_err(e_MISC, "overflow in shiftl1fix");
  }
  if (sh64) hi = (ulong)mpn_lshift(LIMBS(z), LIMBS(x), n + 1, sh64);
  if (hi) pari_err(e_MISC, "overflow in shiftlrfix");
  if (co)
  {
    for (i = n + 2 - co; i >= 2; i--) z[i + co] = z[i];
    for (i = 2; i <= co + 1; i++) z[i] = 0;
  }
  return z;
}

F0GEN
shiftl0fix(F0GEN x, ulong sh, mp_size_t n)
{
  F0GEN z = cgetf0(n);
  unsigned int sh64 = sh & 63L;
  ulong co = sh >> 6, i, hi = 0;
  if (co)
  {
    for (i = n + 2 - co; i <= n + 1; i++)
      if (x[i]) pari_err(e_MISC, "overflow in shiftl0fix");
  }
  if (sh64) hi = (ulong)mpn_lshift(LIMBS(z), LIMBS(x), n, sh64);
  if (hi) pari_err(e_MISC, "overflow in shiftl0fix");
  if (co)
  {
    for (i = n + 1 - co; i >= 2; i--) z[i + co] = z[i];
    for (i = 2; i <= co + 1; i++) z[i] = 0;
  }
  return z;
}

F1GEN
shiftl10fix(F0GEN x, ulong sh, mp_size_t n)
{
  F1GEN z = cgetf1(n);
  unsigned int sh64 = sh & 63L;
  ulong co = sh >> 6, i, hi = 0;
  if (co)
  {
    for (i = n + 3 - co; i <= n + 1; i++)
      if (x[i]) pari_err(e_MISC, "overflow in shiftl10fix");
  }
  hi = sh64 ? (ulong)mpn_lshift(LIMBS(z), LIMBS(x), n, sh64) : 0;
  z[n + 2] = hi;
  if (co)
  {
    for (i = n + 2 - co; i >= 2; i--) z[i + co] = z[i];
    for (i = 2; i <= co + 1; i++) z[i] = 0;
  }
  return z;
}

F1GEN
div11fix(F1GEN x, F1GEN y, mp_size_t n)
{
  F1GEN NUM, QUO, REM;
  long i, j = 0;
  for (i = n + 2; i >= 2; i--) if (y[i]) { j = i; break; }
  if (!j) pari_err(e_MISC, "division by zero in div11fix");
  for (i = n + 2; i >= j + 2; i--)
    if (x[i]) pari_err(e_MISC, "overflow in div11fix");
  if (j < n + 2 && x[j + 1] >= y[j]) pari_err(e_MISC, "overflow in div11fix");
  NUM = cgetf1(n + j - 2);
  for (i = 2; i <= n + 1; i++) NUM[i] = 0;
  for (i = n + 2; i <= n + j; i++) NUM[i] = x[i - n];
  QUO = cgetf1(n + 1); QUO[n + 3] = 0; REM = cgetf1(j - 2);
  mpn_tdiv_qr(LIMBS(QUO), LIMBS(REM), 0, LIMBS(NUM), n + j - 1, LIMBS(y), j - 1);
  if (QUO[n + 3]) pari_err(e_MISC, "bug in div11fix");
  setlg(QUO, n + 3); setlgefint(QUO, n + 3); return QUO;
}

F0GEN
div01fix(F0GEN x, F1GEN y, mp_size_t n)
{
  F1GEN NUM, REM;
  F0GEN QUO;
  long i, j = 0;
  for (i = n + 2; i >= 2; i--) if (y[i]) { j = i; break; }
  if (!j) pari_err(e_MISC, "division by zero in div11fix");
  for (i = n + 1; i >= j + 2; i--)
    if (x[i]) pari_err(e_MISC, "overflow in div11fix");
  if (j <= n && x[j + 1] >= y[j]) pari_err(e_MISC, "overflow in div11fix");
  NUM = cgetf0(n + j - 2);
  for (i = 2; i <= n + 1; i++) NUM[i] = 0;
  for (i = n + 2; i <= n + j - 1; i++) NUM[i] = x[i - n];
  QUO = cgetf0(n + 1); QUO[n + 2] = 0; REM = cgetf1(j - 2);
  mpn_tdiv_qr(LIMBS(QUO), LIMBS(REM), 0, LIMBS(NUM), n + j - 2, LIMBS(y), j - 1);
  if (QUO[n + 2]) pari_err(e_MISC, "bug in div01fix");
  setlg(QUO, n + 2); setlgefint(QUO, n + 2); return QUO;
}

/* 0 <= X <= 2^(-4), n limbs */
F0GEN
atanhalgo1(F0GEN X, ulong N, mp_size_t n)
{
  const ulong VK[300] = {294362129962575675, 294362129962575675, 294362129962575675, 294362129962575675, 294362129962575675, 294362129962575675, 294362129962575675, 294362129962575675, 294362129962575675, 294362129962575675, 294362129962575675, 294362129962575675, 294362129962575675, 294362129962575675, 294362129962575675, 294362129962575675, 294362129962575675, 294362129962575675, 294362129962575675, 294362129962575675, 294362129962575675, 294362129962575675, 294362129962575675, 1407036509309335905, 1407036509309335905, 1407036509309335905, 1407036509309335905, 1407036509309335905, 1407036509309335905, 1407036509309335905, 1407036509309335905, 1407036509309335905, 1407036509309335905, 1407036509309335905, 1407036509309335905, 3022612147966586175, 3022612147966586175, 3022612147966586175, 3022612147966586175, 3022612147966586175, 3022612147966586175, 3022612147966586175, 3022612147966586175, 3022612147966586175, 3022612147966586175, 3022612147966586175, 888711635407604085, 888711635407604085, 888711635407604085, 888711635407604085, 888711635407604085, 888711635407604085, 888711635407604085, 888711635407604085, 888711635407604085, 888711635407604085, 122543567448427125, 122543567448427125, 122543567448427125, 122543567448427125, 122543567448427125, 122543567448427125, 122543567448427125, 122543567448427125, 122543567448427125, 9105593835673139805, 9105593835673139805, 9105593835673139805, 9105593835673139805, 9105593835673139805, 9105593835673139805, 9105593835673139805, 9105593835673139805, 9105593835673139805, 9105593835673139805, 1436475539060138115, 1436475539060138115, 1436475539060138115, 1436475539060138115, 1436475539060138115, 1436475539060138115, 1436475539060138115, 1436475539060138115, 1436475539060138115, 3774697412216237325, 3774697412216237325, 3774697412216237325, 3774697412216237325, 3774697412216237325, 3774697412216237325, 3774697412216237325, 3774697412216237325, 3774697412216237325, 6450591601139650965, 6450591601139650965, 6450591601139650965, 6450591601139650965, 6450591601139650965, 6450591601139650965, 6450591601139650965, 6450591601139650965, 6450591601139650965, 90502868863960245, 90502868863960245, 90502868863960245, 90502868863960245, 90502868863960245, 90502868863960245, 90502868863960245, 90502868863960245, 486055093427078175, 486055093427078175, 486055093427078175, 486055093427078175, 486055093427078175, 486055093427078175, 486055093427078175, 486055093427078175, 1394001239405486985, 1394001239405486985, 1394001239405486985, 1394001239405486985, 1394001239405486985, 1394001239405486985, 1394001239405486985, 1394001239405486985, 463483701161091765, 463483701161091765, 463483701161091765, 463483701161091765, 463483701161091765, 463483701161091765, 463483701161091765, 463483701161091765, 39617398074679425, 39617398074679425, 39617398074679425, 39617398074679425, 39617398074679425, 39617398074679425, 39617398074679425, 1110548668839482565, 1110548668839482565, 1110548668839482565, 1110548668839482565, 1110548668839482565, 1110548668839482565, 1110548668839482565, 1110548668839482565, 81793000651633635, 81793000651633635, 81793000651633635, 81793000651633635, 81793000651633635, 81793000651633635, 81793000651633635, 2441355314710036725, 2441355314710036725, 2441355314710036725, 2441355314710036725, 2441355314710036725, 2441355314710036725, 2441355314710036725, 2441355314710036725, 7729861911853563405, 7729861911853563405, 7729861911853563405, 7729861911853563405, 7729861911853563405, 7729861911853563405, 7729861911853563405, 7729861911853563405, 5234007283388477685, 5234007283388477685, 5234007283388477685, 5234007283388477685, 5234007283388477685, 5234007283388477685, 5234007283388477685, 5234007283388477685, 7469656266066427125, 7469656266066427125, 7469656266066427125, 7469656266066427125, 7469656266066427125, 7469656266066427125, 7469656266066427125, 7469656266066427125, 402813809570337165, 402813809570337165, 402813809570337165, 402813809570337165, 402813809570337165, 402813809570337165, 402813809570337165, 517914380510090655, 517914380510090655, 517914380510090655, 517914380510090655, 517914380510090655, 517914380510090655, 517914380510090655, 44008468151872455, 44008468151872455, 44008468151872455, 44008468151872455, 44008468151872455, 44008468151872455, 44008468151872455, 834577359361220475, 834577359361220475, 834577359361220475, 834577359361220475, 834577359361220475, 834577359361220475, 834577359361220475, 209427726494050785, 209427726494050785, 209427726494050785, 209427726494050785, 209427726494050785, 209427726494050785, 209427726494050785, 434836889889567165, 434836889889567165, 434836889889567165, 434836889889567165, 434836889889567165, 434836889889567165, 434836889889567165, 1614304233590417985, 1614304233590417985, 1614304233590417985, 1614304233590417985, 1614304233590417985, 1614304233590417985, 1614304233590417985, 397026184368115575, 397026184368115575, 397026184368115575, 397026184368115575, 397026184368115575, 397026184368115575, 397026184368115575, 808899599224910655, 808899599224910655, 808899599224910655, 808899599224910655, 808899599224910655, 808899599224910655, 808899599224910655, 589982785610125635, 589982785610125635, 589982785610125635, 589982785610125635, 589982785610125635, 589982785610125635, 589982785610125635, 3566988006147483225, 3566988006147483225, 3566988006147483225, 3566988006147483225, 3566988006147483225, 3566988006147483225, 3566988006147483225, 1430517411815797305, 1430517411815797305, 1430517411815797305, 1430517411815797305, 1430517411815797305, 1430517411815797305, 1430517411815797305, 1027755530494712145, 1027755530494712145, 1027755530494712145, 1027755530494712145, 1027755530494712145, 1027755530494712145, 1027755530494712145, 6125502065280052455, 6125502065280052455, 6125502065280052455, 6125502065280052455, 6125502065280052455, 6125502065280052455, 6125502065280052455, 484690918985848575, 484690918985848575, 484690918985848575, 484690918985848575, 484690918985848575, 484690918985848575, 484690918985848575, 8593942326061076355, 8593942326061076355, 8593942326061076355, 8593942326061076355, 8593942326061076355, 8593942326061076355, 8593942326061076355};
  const ulong UK[300] = {294362129962575675, 98120709987525225, 58872425992515135, 42051732851796525, 32706903329175075, 26760193632961425, 22643240766351975, 19624141997505045, 17315419409563275, 15492743682240825, 14017244283932175, 12798353476633725, 11774485198503027, 10902301109725025, 10150418274571575, 9495552579437925, 8920064544320475, 8410346570359305, 7955733242231775, 7547746922117325, 7179564145428675, 6845630929362225, 6541380665835015, 29936947006581615, 28715030802231345, 27588951162928155, 26547858666213885, 25582481987442471, 24684851040514665, 23848076428971795, 23066172283759605, 22333912846179935, 21646715527835937, 21000544915064715, 20391833468251245, 42572002084036425, 41405645862555975, 40301495306221149, 39254703220345275, 38260913265399825, 37316199357612175, 36417013830922725, 35560142917253955, 34742668367432025, 33961934246815575, 33215518109522925, 9556039090404345, 9354859320080043, 9161975622758805, 8976885206137415, 8799125103045585, 8628268304928195, 8463920337215277, 8305716218762655, 8153317756033065, 8006411129798235, 1084456349101125, 1065596238681975, 1047380918362625, 1029777877717875, 1012756755772125, 996289166247375, 980348539587417, 964909979908875, 949950135259125, 69508349890634655, 68463111546414585, 67448843227208443, 66464188581555765, 65507869321389495, 64578679685625105, 63675481368343635, 62797198866711309, 61942815208660815, 61111368024651945, 9513083040133365, 9388729013464955, 9267584122968633, 9149525726497695, 9034437352579485, 8922208317143715, 8812733368467105, 8705912357940231, 8601649934491845, 22335487646249925, 22074253872609575, 21819060186221025, 21569699498378499, 21325974080317725, 21087695040314175, 20854681835448825, 20626761815389275, 20403769795763445, 34495142252083695, 34130114291744185, 33772730896019115, 33422754410050005, 33079956928921287, 32744119802739345, 32415033171556035, 32092495528057965, 31776313306106655, 441477409092489, 437211926879035, 433028080688805, 428923549118295, 424896097952865, 420943576111443, 417063911815485, 413255108967855, 2199344314149675, 2179619253036225, 2160244859675903, 2141211865317525, 2122511325009075, 2104134603580425, 2086073362347975, 2068319546498205, 5881861769643405, 5832641169060615, 5784237507906585, 5736630614837395, 5689800977165253, 5643729714192255, 5598398551829265, 5553789798428235, 1831951387988505, 1817583141808203, 1803438525918645, 1789512359695335, 1775799621306865, 1762295441677155, 1748995098721101, 1735894011839295, 147276572768325, 146189660792175, 145118674266225, 144063265726107, 143023097742525, 141997842561575, 140987181760425, 3924200243249055, 3896661995928009, 3869507556931995, 3842728957922085, 3816318449620215, 3790268494332705, 3764571758777907, 3739221107203645, 273555186125865, 271737543693135, 269943896540045, 268173772628307, 266426712220305, 264702267481015, 263000002095285, 7799857235495325, 7750334332412815, 7701436324006425, 7653151456771275, 7605468270124725, 7558375587337575, 7511862506800113, 7465918393608675, 23495021008673445, 23353057135509255, 23212798534094785, 23074214662249443, 22937275702829565, 22801952542340895, 22668216750303705, 22536040559339835, 15171035604024573, 15083594476623855, 14997155539795065, 14911701662075435, 14827216100250645, 14743682488418247, 14661084827418705, 14579407474619715, 20691568604062125, 20577565471257375, 20464811687853225, 20353286828518875, 20242970910749125, 20133844382928375, 20025888112778625, 19919083376177139, 1068471643422645, 1062833270634135, 1057254093360465, 1051733184256755, 1046269635247629, 1040862557029295, 1035511078586985, 1324589208465705, 1317848296463335, 1311175646860989, 1304570227985115, 1298031028847345, 1291557058628655, 1285147346178885, 108662884325611, 108128914378065, 107600166630495, 107076564846405, 106558034266035, 106044501570777, 105535894848615, 1991831406590025, 1982369024610975, 1972996121421325, 1963711433791107, 1954513722157425, 1945401770072775, 1936374383668725, 483666804836145, 481443049411611, 479239648727805, 477056324587815, 474892803841385, 472748818270995, 470624104481013, 972789462840195, 968456324921085, 964161618380415, 959904834193305, 955685472284763, 951503041333845, 947357058582935, 3501744541410885, 3486618215098095, 3471622007721329, 3456754247516955, 3442013291237565, 3427397523546535, 3412905356427945, 835844598669717, 832340009157475, 828864685528425, 825418262719575, 822000381714525, 818610689418795, 815248838538225, 1654191409457895, 1647453358910205, 1640769978143835, 1634140604494769, 1627564585965615, 1621041281011845, 1614570058333155, 1172928003201045, 1168282743782427, 1163674133353305, 1159101739902015, 1154565138180285, 1150063909571395, 1145597641961409, 6899396530265925, 6872809260399775, 6846426115446225, 6820244753628075, 6794262868852349, 6768478190033175, 6742888480430025, 2694006425265155, 2683897583144085, 2673864321151023, 2663905794815265, 2654021172199995, 2644209633670605, 2634470371668135, 1885789964210481, 1878894936919035, 1872050146620605, 1865255046269895, 1858509096735465, 1851811766657139, 1845162532306485, 10957964338604745, 10918898512085655, 10880110240284285, 10841596575716907, 10803354612486865, 10765381485553695, 10727674370017605, 845882930167275, 842940728671041, 840018923718975, 837117303947925, 834235660905075, 831373788998025, 828531485445895, 14640446892778665, 14590734000103695, 14541357573707405, 14492314209209235, 14443600548001809, 14395213276484215, 14347149125310645};
  ulong m = (long)ceil(sqrt((double)N) / 2) << 1, i, k;
  GEN T = cgetg(m + 1, t_VEC);
  F0GEN z, S, RES;
  gel(T, 1) = squ00fix(X, n); gel(T, 2) = squ00fix(gel(T, 1), n);
  for (k = 4; k <= m; k += 2)
  {
    F0GEN tmp = gel(T, k / 2);
    gel(T, k - 1) = mul00fix(tmp, gel(T, k / 2 - 1), n);
    gel(T, k) = squ00fix(tmp, n);
  }
  S = realzero0fix(n + 1); /* n + 1 limbs */
  for (k = N - 1; k >= 0; k--)
  {
    if (VK[k] != VK[k + 1] && k < N - 1)
    {
      z = cgetf0(n + 2);
      z[n + 3] = (ulong)mpn_mul_1(LIMBS(z), LIMBS(S), n + 1, (mp_limb_t)VK[k]);
      (void)mpn_divrem_1(LIMBS(z), 0, LIMBS(z), n + 2, (mp_limb_t)VK[k + 1]);
      for (i = 2; i <= n + 2; i++) S[i] = z[i];
    }
    if (k % m == 0)
    {
      (void)mpn_add_1(LIMBS(S), LIMBS(S), n + 1, UK[k]);
      if (!k)
      {
	F0GEN z = cgetf0(2 * n + 1);
	(void)mpn_mul(LIMBS(z), LIMBS(S), n + 1, LIMBS(gel(T, m)), n);
	for (i = 2; i <= n + 2; i++) S[i] = z[i + n];
      }
    }
    else
    {
      ulong hi =(ulong)mpn_addmul_1(LIMBS(S), LIMBS(gel(T, k % m)), n, (mp_limb_t)UK[k]);
      S[n + 2] += hi;
    }
  }
  (void)mpn_divrem_1(LIMBS(S), 0, LIMBS(S), n + 1, (mp_limb_t)VK[0]);
  z = cgetf0(2 * n + 1);
  (void)mpn_mul(LIMBS(z), LIMBS(S), n + 1, LIMBS(X), n);
  RES = cgetf0(n);
  for (i = 2; i <= n + 1; i++) RES[i] = z[i + n];
  return RES;
}

F0GEN
atanh0fix(F0GEN x, mp_size_t n)
{
  F1GEN X2, Y;
  long i, j = 0, bit = n << 6, w, r, e, N;
  for (i = n + 1; i >= 2; i--) if (x[i]) { j = i; break; }
  if (!j) return realzero0fix(n);
  e = -(((n + 1 - j) << 6) + (63 - bfffo(x[j])));
  if (e < -bit / 2 - 2) return x;
  w = bit - e + 4;
  if (w > 4608) pari_err_IMPL("high precision atanh");
  r = -e;
  N = (w + r - 1) / (r << 1);
  switch (N)
  {
    case 0: Y = realzero0fix(n); break;
    case 1: Y = x; break;
    case 2: X2 = squ10fix(x, n);
      (void)mpn_divrem_1(LIMBS(X2), 0, LIMBS(X2), n, 3);
      X2[n + 2] = 1; Y = mul100fix(X2, x, n); break;
    case 3: X2 = squ00fix(x, n);
      Y = muls10fix(X2, 3, n); Y[n + 2] += 5;
      Y = mul10fix(Y, X2, n); Y[n + 2] += 15;
      Y = mul100fix(Y, x, n);
      (void)mpn_divrem_1(LIMBS(Y), 0, LIMBS(Y), n, 15);
      setlg(Y, n + 2); setlgefint(Y, n+2); break;
    default: Y = atanhalgo1(x, N, n); break;
  }
  return Y;
}

GEN
makelogtabs(mp_size_t n)
{
  pari_sp ltop = avma;
  F0GEN L2 = rto0fix(glog(gen_2, n + 2), n);
  const ulong r1 = 7, er1 = 1 << r1, r3 = 14, er3 = 1 << r3;
  GEN tab1 = cgetg(er1, t_VEC), tab2 = cgetg(er1, t_VEC);
  long i;
  for (i = 1; i < er1; i++)
  {
    gel(tab1, i) = rto0fix(glog(sstoQ(er1 + i, er1), n + 2), n);
    gel(tab2, i) = rto0fix(glog(sstoQ(er1 + i, er3), n + 2), n);
  }
  return gerepilecopy(ltop, mkvec3(L2, tab1, tab2));
}

F1GEN
log1fix(GEN x, mp_size_t n, GEN TABS, long *ptsgn)
{
  F0GEN S, X, Y, Z;
  F0GEN L2 = gel(TABS, 1), tab1 = gel(TABS, 2), tab2 = gel(TABS, 3);
  F1GEN RES;
  long e, sgn = 1;
  const ulong r1 = 7, er1 = 1 << r1, r3 = 14, er3 = 1 << r3;
  ulong i;
  if (gsigne(x) <= 0) pari_err(e_MISC, "x <= 0 in logrfix");
  x = gtofp(x, n + 3); e = expo(x);
  if (e > 0) x = shiftr(x, -e);
  else if (e < 0) { e = -e; x = shiftr(invr(x), -e); sgn = -1; }
  S = NULL; *ptsgn = sgn;
  X = rto0fix(x, n); Y = cgetf0(n);
  i = (ulong)mpn_lshift(LIMBS(Y), LIMBS(X), n, r1);
  if (i)
  { S = gel(tab1, i); (void)mpn_divrem_1(LIMBS(X), 0, LIMBS(Y), n, (mp_limb_t)(er1 + i)); }
  i = (ulong)mpn_lshift(LIMBS(Y), LIMBS(X), n, r3);
  if (i)
  {
    F0GEN tmp = gel(tab2, i);
    if (S) (void)mpn_add_n(LIMBS(S), LIMBS(S), LIMBS(tmp), n);
    else S = tmp;
    (void)mpn_divrem_1(LIMBS(X), 0, LIMBS(Y), n, (mp_limb_t)(er3 + i));
  }
  Y = rcopy1fix(X, n); Y[n + 2] = 2;
  Y = div01fix(X, Y, n);
  Z = atanh0fix(Y, n);
  (void)mpn_lshift(LIMBS(Z), LIMBS(Z), n, 1);
  if (S) (void)mpn_add_n(LIMBS(S), LIMBS(S), LIMBS(Z), n);
  else S = Z;
  RES = rcopy01fix(S, n);
  mulsadd10fix(RES, L2, e, n);
  return RES;
}

GEN
logrfix(GEN x, GEN TABS, long prec)
{
  pari_sp ltop = avma;
  long sgn;
  F1GEN z = log1fix(x, prec - 2, TABS, &sgn);
  GEN RES = fix1tor(z, prec - 2);
  if (sgn < 0) togglesign(RES);
  return gerepilecopy(ltop, RES);
}
