#include <pari/pari.h>
#include <pari/paripriv.h>

GEN Linitchar(GEN C, GEN chi);
GEN Linitell(GEN ell);
GEN Lpoints(GEN L, GEN tmax, long der, long flag, long prec);
GEN Lfunction(GEN L, GEN t, GEN pts, long prec);
GEN Lzfunction(GEN L, GEN t, GEN pts, long prec);
GEN Lzeros(GEN L, GEN tmin, GEN tmax, GEN step, long prec);
GEN vecF1_kl(GEN h, long L, long K, GEN N, long e, GEN a, long deprec, long prec);
GEN vecF1_lk(GEN h, long L, long K, GEN N, long e, GEN a, long prec);
GEN vecF1_lk_small(GEN h, long L, long K, GEN N, long e, GEN a, GEN order, long prec);
GEN vecF2_kl(GEN h, long L, long K, GEN N, long w, GEN a, long prec);
GEN vecF2_lk(GEN h, long L, long K, GEN N, long w, GEN a, long prec);
GEN vecF2_lk_bsgs(GEN h, long L, long K, GEN N, long w, GEN a, long prec);
GEN mplambda(GEN t, GEN vec, GEN h, long real, long prec);
