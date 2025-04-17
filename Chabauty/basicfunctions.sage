from collections import defaultdict

load("newformspaces.sage")


#DBMP = ClassicalModularPolynomialDatabase()
#db = HilbertClassPolynomialDatabase()

def analytic_rank(N):
    #return the (estimated) analytic rank of Jac(X_ns^+(N))(Q) and a boolean about whether all analytic ranks are 1
    #in this case the estimated analytic rank is equal to the actual rank and the genus is the dimension
    data = make_data();
    spaces = [ x for x in data if x['fricke_eigenval'] == 1 and x['level'] == N^2]
    dimensions = [x['dim'] for x in spaces]
    g = sum(dimensions)
    ranks = [x['analytic_rank'] for x in spaces]
    if Set(ranks) != {1}:
        b = false
    else:
        b = true
    rankJ0 = sum([s * t for s, t in zip(ranks, dimensions)])
    return rankJ0, b

def CartanModSymSpaces(N):
    M = ModularSymbols(Gamma0(N^2),2,1)
    C = M.cuspidal_subspace()
    NS = C.new_subspace() 
    D = NS.decomposition()
    Ps = []
    for d in D:
        if (d.atkin_lehner_operator(N)).trace() > 0:
            Ps.append(d)
    return Ps


def torsion_upperbd(N, bd):
    Ps = CartanModSymSpaces(N)

    upper_bd = 0
    for q in prime_range(bd):
        if q == N or q == 2: # check if this is enough 
            continue
        T = 1
        for P in Ps:
            poly = P.hecke_polynomial(q)
            x = poly.parent().gens()[0]
            Jfq = (q+1-x).resultant(poly).abs()
            T *= Jfq
        print("Size of J(Fq) is %d for q = %d, and factored is" % (T, q))
        print(T.factor())

        upper_bd = gcd(upper_bd, T)
    return upper_bd
'''
def fixed_matrix(omega):
 #return a matrix that fixes omega with right trace and determinant
    poly = omega.minpoly()
    polydict = poly.dict()
    if 0 in polydict.keys():
        a0 = polydict[0]
    else:
        a0 = 0
    if 1 in polydict.keys():
        a1 = polydict[1]
    else:
        a1 = 0
    a = -a1
    d = 0
    b = - a0
    c = 1
    M = Matrix(Integers(), [[a,b],[c,d]])
    assert M.det() == omega.norm()
    assert M.trace() == omega.trace()
    return M'''
'''
def lift_matrix(E, N):
    #given a matrix that lives in GF(N) with determinant 1, lift to SL2(Z)
    assert E.det() == GF(N)(1)
    EZZ = Matrix(Integers(), [[E[0,0],E[0,1]],[E[1,0],E[1,1]]])
    e0,e1 = EZZ[0]
    e2,e3 = EZZ[1]
    if gcd(e0,e1) !=1:
        if e1 == 0:
            e1 = e1 + N
        else:
            e0 = e0 + N
    #assert gcd(e0,e1) == 1
    detE = e0*e3 - e1*e2
    assert detE % N == 1
    g, s, t = xgcd(e0,e1)  
    assert g == 1
    EZZ = Matrix(Integers(), [[e0,e1],[e2+(detE - 1)*t,e3-(detE - 1)*s]])
    assert EZZ.det() == 1   
    return EZZ'''

'''
def heegner_point_longversion(fraca, N, eps):
    bas = fraca.ideal().basis()
    omega = bas[1]/bas[0]
    M = fixed_matrix(omega)
    a,b = M[0]
    c,d = M[1]
    MmodN = M.change_ring(GF(N))
    dd = 1/4 * (a-d)^2 +b*c
    Mprime = Matrix(GF(N), [[(a+d)/2,(dd/eps).sqrt()], [eps * (dd/eps).sqrt(), (a+ d)/2]])
    R = PolynomialRing(GF(N),4,"z")
    z= R.gens()
    MRprime = Mprime.change_ring(R)
    MmodNR = MmodN.change_ring(R)
    A = Matrix([[z[0],z[1]],[z[2],z[3]]])
    LHS = A*MmodNR
    RHS = MRprime*A
    #solve the system, when the determinant is zero 
    eqns = []
    for i in [0..1]:
        for j in [0..1]:
            eqns.append(LHS[i,j] - RHS[i,j])
    A = Matrix(GF(N), [[eqns[i].coefficient(z[j]) for i in [0..3]] for j in [0..3]])
    B = A.kernel().basis()[0]
    b0,b1,b2,b3 = B
    B = Matrix(GF(N), [[b0,b1],[b2,b3]])
    assert (B*MmodN*B^(-1))[0,0] == (B*MmodN*B^(-1))[1,1] 
    assert (B*MmodN*B^(-1))[0,1]*eps == (B*MmodN*B^(-1))[1,0] 
    detB = B.det()
    for w in GF(N):
        T = eps*w^2 + detB^(-1)
        if T.is_square():
            z = T.sqrt()
            C = Matrix(GF(N), [[z,w],[eps*w,z]])
            break

    E = C*B
    assert (E*MmodN*E^(-1)) == (B*MmodN*B^(-1))

    EZZ = lift_matrix(E,N)

    return (EZZ[0,0]*omega+EZZ[0,1])/(EZZ[1,0]*omega+EZZ[1,1])'''

def reverse_hcp(hcp):
#return D from hcp
    with open('HCP.out', 'r') as f:
        content = f.read()
    content = content.split('\n')
    d = {}
    R.<x> = QQ[]
    for c in content:
        ps = c.split(':')
        m = eval(ps[0])
        poly = sage_eval(ps[1], locals = {'x':x})
        d[poly] = m
    if hcp in d.keys():
        return d[hcp]
    else:
        print("error: unknown value of discriminant" )

def hilbert_class_poly(D):
    assert D > 0, "In hilbert_class_poly, only allowed to take positive discriminants"
    #hilbertpoly = db[D]
    with open('HCP.out', 'r') as f:
        content = f.read()
    content = content.split('\n')
    d = {}
    R.<x> = QQ[]
    for c in content:
        ps = c.split(':')
        m = eval(ps[0])
        d[m] = sage_eval(ps[1], locals = {'x':x})
    if -D in d.keys():
        hilbertpoly = d[-D]
    else:
        print("error: unknown value of hilbert class polynomial %d" % -D)
    return hilbertpoly

def apply_hecke(jinv, g):
    #takes in a vector which gives coeffs for hecke operators
    #right now only implemented when one coeff is nonzero and equal to 1
    assert sum([x.abs() for x in g]) ==1, "Hecke generators are currently only allowed to be single operators, not linear combos"
    n = list(g).index(1)
    n = n+1
    # phin = DBMP[n]
    with open('MPs.out', 'r') as f:
        content = f.read()
    content = content.split('\n')
    d = {}
    R.<x,y> = QQ[]
    for c in content:
        ps = c.split(':')
        m = eval(ps[0])
        d[m] = sage_eval(ps[1], locals={'x':x, 'y':y})
    if n in d.keys():
        phin = d[n]
    else:
        print("error: unknown value of modular polynomial %d" % n )

    jinv = phin.parent()(jinv)
    return phin.resultant(jinv)


def mod_poly(n):
    with open('MPs.out', 'r') as f:
        content = f.read()
    content = content.split('\n')
    d = {}
    R.<x,y> = QQ[]
    for c in content:
        ps = c.split(':')
        m = eval(ps[0])
        d[m] = sage_eval(ps[1], locals={'x':x, 'y':y})
    assert n in d.keys(), "Unknown value of modular polynomial %d" % (n)
    return d[n]


def apply_hecke_combo(jinv, g):
    #takes in a vector which gives coeffs for hecke operators
    #g = [1,0,2,3,0,0]
    #it means T1 + 2*T3 + 3*T4
    div = []
    for (n,mult) in enumerate(g):
        if mult == 0:
            continue
        phin = mod_poly(n+1)
        jinv = phin.parent()(jinv)
        res = phin.resultant(jinv) #this is the value of T_n(jinv)
        div.append([res, mult])
    return div

def eltseq(M):
    c = len(M.columns())
    return [s[i] for i in range(c) for s in M]

def hecke_gens(N, p):
    index = N*(N-1)/2 
    ngens = RR(index/6).ceil() #see stein thesis theorem 3.9
    Ps = CartanModSymSpaces(N)
    V = []
    #add T1 at the start
    for n in reversed(range(1,ngens+1)): #iterate starting with Tn+1
        if n % p == 0:
            x = [[0]*P.dimension()^2 for P in Ps ]
            v = [inner for outer in x for inner in outer]
        else:
            x = [eltseq(P.hecke_matrix(n)) for P in Ps]
            v = [inner for outer in x for inner in outer]
        V.append(v)
    commondenom =  LCM([vi.denominator() for v in V for vi in v])
    ZZV = [vector(v)*commondenom for v in V]
    M = Matrix(Integers(),[[v[i]*commondenom for v in V ]for i in range(len(v))])
    Msmith, B, C = M.smith_form(integral=True)

    #print(Msmith == B*M*C)
    #print(Msmith)
    #print(C)
    #print(B)

    #find the image of M 
    # then B^(-1)Msmith = MC, C is an isomorphism
    # so first k vectors of B^(-1) are a basis for the image (times the diagonal entries of Msmith) where
    #k is the number of nonzero entries
    #then express in terms of linear combinations of M
    c = len(Msmith.columns())
    r = len(Msmith.rows())
    ell = min(c,r)
    for i in range(ell):
        if Msmith[i,i] ==0:
            break
    gens = [C.column(j) for j in range(i)]
    G = Matrix(gens)
    Gech = G.echelon_form()

    revgens = []
    for r in Gech:
        # revgens.append([r[0]]+ [r[j] for j in reversed(range(1,len(r)))])
        revgens.append([r[j] for j in reversed(range(len(r)))])
        #but T1 should start at the beginning

    return Matrix(revgens)


def reduce_gens(hp):
    #replace with irreducible factors, this can add some points which are dependent
    #but also can saturate a bit
    x,y = hp[1].parent().gens()
    R.<j> = ZZ[]
    newhp = [h.subs({x:0, y:j}) for h in hp]
    reducedgens = set([])
    for h in newhp:
        fac = h.factor()
        for f in fac:
            reducedgens.add(f[0])
    return reducedgens

def reduce_gens_combo(hp):
    #replace with irreducible factors, this can add some points which are dependent
    #but also can saturate a bit
    x,y = hp[0][0][0].parent().gens()
    R.<j> = ZZ[]
    newhp = [[[poly[0].subs({x:0, y:j}), poly[1]] for poly in h ] for h in hp]
    lots_of_gens=set([])
    for h in newhp:
        for poly in h:
            lots_of_gens= lots_of_gens.union({f[0] for f in poly[0].factor()})

    print(f"Found (potential) generating set of size {len(lots_of_gens)}")

    return lots_of_gens



# def pot_heegner_discs(N, bd):
#     #generate heegner discs up to bound  |d| <= bd, where bd > 0 
#     fund_discs = [fundamental_discriminant(-x) for x in [1..bd] if x.is_squarefree() and abs(fundamental_discriminant(-x)) <= bd ]
#     fund_discs = [x for x in fund_discs if len(QuadraticField(x).primes_above(N)) == 1] #satisfy HH
#     alldiscs = []
#     for d in fund_discs:
#         for f in [1..RR(abs(bd/d).sqrt()).floor()] : #possible conductors
#             if f % N == 0:
#                 continue
#             alldiscs.append(d*f^2)
#     return alldiscs


# def pot_heegner_orders(N, p, bd):
#     #generate heegner points with order O of disc bounded by |d| <= bd, where bd > 0 
#     fund_discs = [fundamental_discriminant(-x) for x in [1..bd] if x.is_squarefree() and abs(fundamental_discriminant(-x)) <= bd ]
#     fund_discs = [x for x in fund_discs if len(QuadraticField(x).primes_above(N)) == 1] #satisfy HH

#     h_orbits = {}
#     for d in fund_discs:
#         for f in [1..RR(abs(bd/d).sqrt()).floor()] : #possible conductors
#             if f % N == 0:
#                 continue
#             jinv = hilbert_class_poly(-d*f^2)
#             gens = hecke_gens(N, p)
#             orbit = []
#             for g in gens:
#                 orbit.append(apply_hecke(jinv, g))
#         h_orbits[d] = reduce_gens(orbit)
#     return h_orbits


def heegner_orbit(N, p, d):
    #generate heegner points with order O of disc d

    jinv = hilbert_class_poly(d.abs()) #TODO FIX ME
    gens = hecke_gens(N, p)
    orbit = []
    for g in gens:
        orbit.append(apply_hecke_combo(jinv, g))
    return reduce_gens_combo(orbit)

def pot_chabauty_primes(N, bd):
    #chabauty primes such that the possible generators are ordinary
    ds = pot_heegner_discs(N, bd)
    ps = prime_range(bd)
    chab_primes = defaultdict(list)
    for p in ps:
        for d in ds:
            e = kronecker_symbol(d,p)
            if e == 1:
                chab_primes[d].append(p)
    return chab_primes

def ordinary_CM_jinv(p):
    #return  cm j invariant over Q, ordinary over Fp
    #so that we can embed by abel-jacobi
    cm = cm_j_invariants(Rationals())
    # cm.remove(0)
    # cm.remove(1728)
    R.<j>= QQ[]
    return [j-x for x in cm if EllipticCurve_from_j(x).change_ring(GF(p)).is_ordinary() and x != 0 and x!= 1728 ]

def extension_degree(N,p):
    #construct field extension of Fp where (hopefully, although at this point not guaranteed) we have full E[N] torsion 

    gens = hecke_gens(N,p)
    nis = []
    for g in gens:
        for (i,x) in enumerate(g):
            if x !=0:
                nis.append(i+1)
                break
    terms = []
    for n in nis:
        fac = n.factor()
        terms += [(p^2 - 1)*p^(k) for (p,k) in fac]
    terms.append(N^2 - 1)
    #TODO we want the discriminant in the LCM
    return LCM(terms)

def isog_matrix(frob, P, Q, N):
    #given frobenius isogeny on E and P, Q basis for the N-torsion
    #compute the matrix of the isogeny in terms of the basis

    PQweil = P.weil_pairing(Q, N)
    phiP = frob(P)
    phiQ = frob(Q)
    phiPPweil = phiP.weil_pairing(P, N)
    phiPQweil = phiP.weil_pairing(Q, N)

    phiQPweil = phiQ.weil_pairing(P, N)
    phiQQweil = phiQ.weil_pairing(Q, N)


    #solve the discrete log problem in mu_N (todo: update this with other fn)

    for a in range(N):
        if PQweil^a == phiPPweil:
            break

    for b in range(N):
        if PQweil^b == phiPQweil:
            break

    for c in range(N):
        if PQweil^c == phiQPweil:
            break

    for d in range(N):
        if PQweil^d == phiQQweil:
            break

    frob_mat = Matrix(GF(N), [[b,d],[-a,-c]])
    return frob_mat

def Ntorsbasis_montecarlo(E, N):
    #find a basis for the N torsion of E/Fq by generating random points
    m = E.order()
    v = m.valuation(N)
    not_done = True
    tors_basis =[]
    while not_done:
        R = E.random_point()
        if (m//N^v)*R != E.zero():
            T = (m//N^v)*R 
            while T*N != E.zero():
                T = N*T
            if len(tors_basis) > 0:
                if tors_basis[0].weil_pairing(T,N) != 1:
                    tors_basis.append(T)
            else:
                tors_basis.append(T)

        if len(tors_basis) == 2:
            not_done = False
    return tors_basis

def normalizer_cartan_structure(M, N, eps, ntors, mu = 0):
    #find the change of basis to matrix in normalizer of cartan, but not in cartan

    return 


def DLP(wpair, mu, N):
    for e in range(N):
        if mu == wpair^e:
            return e

def InNormalizer(B, N, eps):
    #for a matrix M decide if it's in the normalizer of the nonsplit cartan
    in_normalizer = ((B[0,1] == -eps* B[1,0]) and (B.trace() == 0))
    in_cartan = ( (B[0,0] == B[1,1]) and (B[0,1] == eps*B[1,0]) )
    return (in_normalizer or in_cartan)


def cartan_structure(M, N, eps, ntors, mu = 0):
    #find change of basis to cartan
    a,b = M[0]
    c,d = M[1]
    dd = 1/GF(N)(4) * (a-d)^2 +b*c
    Mprime = Matrix(GF(N), [[(a+d)/2,(dd/eps).sqrt()], [eps * (dd/eps).sqrt(), (a+ d)/2]])
    R = PolynomialRing(GF(N),4,"z")
    z= R.gens()
    MRprime = Mprime.change_ring(R)
    M = M.change_ring(R)
    A = Matrix([[z[0],z[1]],[z[2],z[3]]])
    LHS = A*M
    RHS = MRprime*A
    #solve the system, when the determinant is zero 
    eqns = []
    for i in [0..1]:
        for j in [0..1]:
            eqns.append(LHS[i,j] - RHS[i,j])
    A = Matrix(GF(N), [[eqns[i].coefficient(z[j]) for i in [0..3]] for j in [0..3]])
    B = A.kernel().basis()[0]
    b0,b1,b2,b3 = B
    B = Matrix(GF(N), [[b0,b1],[b2,b3]])
    assert (B*M*B^(-1))[0,0] == (B*M*B^(-1))[1,1], "First change of basis failed"
    assert (B*M*B^(-1))[0,1]*eps == (B*M*B^(-1))[1,0], "Second change of basis failed"

    P1 = (B^(-1))[0,0]*ntors[0]+(B^(-1))[1,0]*ntors[1]
    Q1 = (B^(-1))[0,1]*ntors[0]+(B^(-1))[1,1]*ntors[1]
    print("Computing Weil pairing")
    wpair = P1.weil_pairing(Q1,N)
    print("Done computing Weil pairing")
    if mu == 0:
        return P1, Q1, wpair

    print("Solving discrete log")
    dlog = DLP(wpair, mu, N)

    assert (wpair^dlog == mu)

    for w in GF(N):
        T = eps*w^2 + dlog
        if T.is_square():
            z = T.sqrt()
            C = Matrix(GF(N), [[z,w],[eps*w,z]])
            # print("Determinant of C");
            # print(C.det());
            break

    res = C*B
    assert (res*M*res^(-1)) == (B*M*B^(-1)), "Failed to solve for the correct change of basis in good basis Ntorsion"
    # print(dlog)
    # print(res.det())

    P2 = C[0,0]*P1+C[1,0]*Q1
    Q2 = C[0,1]*P1+C[1,1]*Q1

    # assert(P2.weil_pairing(Q2,N) ==  wpair^dlog), "Weil pairing didn't change with determinant"

    assert(mu == P2.weil_pairing(Q2,N)), "Weil pairing is inconsistent"

    return P2, Q2, mu



def find_good_basis_Ntorsion(E, N, eps, TT, mu = 0):
    #given an ordinary elliptic curve over Fp, we find a basis P, Q of the N-torsion such that
    #the weil-pairing of P and Q is a fixed mu (unless mu = 0 in which case the pairing is not fixed)
    #and such that the matrix of Frobenius in this basis lies in our Cartan nonsplit group
    p = E.base_field().characteristic()
    assert p != 0, "prime should be nonzero"
    assert E.is_ordinary(), "E should be ordinary for the prime"
    #work with same degree extension to ensure compatability of Weil pairing roots and their parents
    # note that this has GF(p^(extdeg)).gen().minimal_polynomial() as the generator's defining poly
    #this is not necessarily big enough
    # we need to go to an extension of the ground field of this degree...
    ETT = E.change_ring(TT)
    print("computing torsion basis")
    # ntors = ETT.torsion_basis(N)
    ntors = Ntorsbasis_montecarlo(ETT, N) #much faster
    k = ETT.j_invariant().minimal_polynomial().degree()
    print("compute frob isogeny")
    phi = ETT.frobenius_isogeny(k)

    print("computing frob matrix")
    M = isog_matrix(phi, ntors[0],ntors[1],N)
    # print("our frob isogeny matrix")
    # print(M)

    # M = phi.matrix_on_subgroup(ntors)
    # M = M.change_ring(GF(N))
    # print("sage's") (note that sage's is the transpose because they act on row vectors)
    # print(M)

    P, Q, mu = cartan_structure(M, N, eps, ntors, mu = mu)
    return P, Q, mu



def hps_torsion_basis(hps, N, p, eps, TT, mu = 0):
    #this function returns a basis for the heeger points as torsion points on elliptic curves over Fp
    #the torsion points are compatible wrt the weil pairing

    divisors = [] 
    #mu = 0 
    for pt in hps:
        divpt = []
        rts = pt.roots(TT)
        assert len(rts) == pt.degree(), "The hilbert class polynomial doesn't split in the field extension"
        for (j,m) in rts:
            E = EllipticCurve_from_j(j)
            P1, Q1, mu = find_good_basis_Ntorsion(E, N, eps, TT,  mu = mu)
            divpt.append([pt, E, P1, Q1])
        divisors.append(divpt)
    return divisors, mu, TT.gens()[0].minimal_polynomial()


def pot_cm_discs(N, p, bd):
    fund_discs = [fundamental_discriminant(-x) for x in [1..bd] if x.is_squarefree() and abs(fundamental_discriminant(-x)) <= bd ]
    fund_discs = [x for x in fund_discs if len(QuadraticField(x).primes_above(N)) == 1] #satisfy HH
    psplit_fund_discs = [x for x in fund_discs if len(QuadraticField(x).primes_above(p)) == 2] #satisfy HH
    discs = []
    for d in psplit_fund_discs:
        for f in [1..RR(abs(bd/d).sqrt()).floor()] : #possible conductors
            if f % N == 0 or f % p == 0:
                continue
            discs.append(d*f^2)

    return discs

def generating_set(d1, d2, N, p, eps):
    '''given d1 a discriminant for the Heegner points
    d2 a discriminant for the rational? cm point used to embed the HPs by abel-jacobi
    N the cartan level
    p the Chabauty prime
    eps the nonsquare modulo N for the cartan structure
    return potential generators for the MW group of X_ns(N)+(Q), inspired by gross--zagier--zhang
    in the format:
    [[ji, Ei, Pi, Qi, mi]]
    where j is the j-invariant minimal polynomial
    Ei is the elliptic curve over Fq
    Pi, Qi is a basis for the N-torsion (with fixed Weil-pairing) giving the Cartan structure
    and mi is the multiplicity
    also returns mu (the weil pairing of Pi, Qi for all i)
    and the minimal polynomial defining Fq 
    '''
    assert d1 < 0 and d2 <0 and d1.squarefree_part() != d2.squarefree_part(), "Discriminants must be negative and not equal (up to squares)"
    assert len(QuadraticField(d1).primes_above(N)) == 1 and len(QuadraticField(d2).primes_above(N)) == 1, "Discriminants must satisfy the Heegner hypothesis for N" 
    assert len(QuadraticField(d1).primes_above(p)) == 2 and len(QuadraticField(d2).primes_above(p)) == 2, "p must split in the quadratic fields defined by the discriminants"
    assert gcd(p*N, d1*d2) == 1, "p and N should not divide d1 or d2"
    #ensure the user gave good input


    hps = heegner_orbit(N, p, d1) #TODO have only negative or positive, this is insane
    R.<j> = PolynomialRing(Integers())
    print("basepoint computation")
    basept = {R(hilbert_class_poly(-d2))}
    # class_polys = basept.union(hps)
    print("compute extension degree")
    extdeg = extension_degree(N,p) #TODO improve this
    print("construct finite field")
    # TT = GF(p^extdeg)
    print("extdeg is ")
    print(extdeg)
    TT.<zz> = GF(p^extdeg, modulus=pari(f"ffinit({p},{extdeg})"))

    print("finished constructing")
    pos_divisors, mu, minpolyTT = hps_torsion_basis(hps, N, p, eps, TT)
    neg_divisors, mu, minpolyTT = hps_torsion_basis(basept, N, p, eps, TT, mu = mu)
    mult = [len(d) for d in pos_divisors]
    scale_factor = len(neg_divisors[0])
    div= []
    for i in range(len(pos_divisors)):
        div.append([])
        for j in range(len(pos_divisors[i])):
            posdivisorlist = pos_divisors[i][j].copy()
            posmult = (Rationals()(mult[i]/scale_factor)).denominator()
            posdivisorlist.append(posmult)
            div[i].append(posdivisorlist)
        
        for j in range(len(neg_divisors[0])):
            negdivisorlist = neg_divisors[0][j].copy()
            negmult = (-(Rationals()(mult[i]/scale_factor)).numerator())
            negdivisorlist.append(negmult)
            div[i].append(negdivisorlist)
    return div, mu, TT.gens()[0].minimal_polynomial()

def my_print(div):
    #return a string
    divstr =[]
    for D in div: #D is length deg(D)
        Dlist = []
        for pt in D:
            #point is length 5
            E = pt[1]
            ainv = E.a_invariants()
            assert [ainv[i] == 0 for i in [0,1,2]] == [True, True, True], "Not in short weierstrass form"
            Dlist.append([pt[0], ainv[3], ainv[4], pt[2], pt[3], pt[4]])
        divstr.append(Dlist)
    return str(divstr)


# def print_to_file_pari(filename, N, p, eps, divs, mu, genpoly)
#     with open filename as f:
#         f.write("N = %s;"%str(N))
#         f.write("p = %s;"%str(p))
#         f.write("eps = %s;"%str(eps))
#         f.write("div = %s;"%divs)
#         f.write("mu = %s;"%str(mu))
#         f.write("genpoly = %s;"%str(genpoly))







