#!/usr/bin/env python3
"""Checker for GSI-R-0021: regular partial difference sets (PDS) in Frobenius groups C_p : C_m and neighbours.

Pure Python 3 (standard library only).  Mathematics: https://generalised.si/research/partial-difference-sets-frobenius-groups

  python3 check.py        all steps; exit status 0 only if every check passes

Conventions.  G = Z_n : <f>, <f> of order m acting fixed-point-freely, with (a,c)(b,d) = (a + f^c b, c + d); the inverse of
(a,c) is (-f^{-c} a, -c).  D = union of A_c z^c, i.e. D = {(a,c) : a in A_c}.  A regular PDS (v,k,lam,mu) is a k-subset D with
D = D^{-1}, e not in D and D D^{-1} = k e + lam D + mu (G - D - e).  For n = p prime, A_0 = {a : (a,0) in D} is a symmetric
subset of Z_p^*; multipliers u in Z_p^* act as automorphisms, so A_0 is only determined up to multiplication by u.
"""
import sys, os, json, hashlib, math, random, time
from math import gcd, isqrt, cos, pi

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(HERE, 'data')
FAIL = []
T0 = time.time()
random.seed(20261206)


def say(*a):
    print(*a, flush=True)


def require(cond, msg):
    if not cond:
        FAIL.append(msg)
        say('  FAILED:', msg)
    return cond


def load(name):
    with open(os.path.join(DATA, name)) as fh:
        return json.load(fh)


# ------------------------------------------------------------------------------------------------ number theory basics
def prime_factors(n):
    fs, q = [], 2
    while q * q <= n:
        if n % q == 0:
            fs.append(q)
            while n % q == 0:
                n //= q
        q += 1
    if n > 1:
        fs.append(n)
    return fs


def mult_order(a, p):
    """multiplicative order of a modulo the prime p"""
    t = p - 1
    for l in prime_factors(p - 1):
        while t % l == 0 and pow(a, t // l, p) == 1:
            t //= l
    return t


def mobius(n):
    r = 1
    for q in prime_factors(n):
        if n % (q * q) == 0:
            return 0
        r = -r
    return r


def ramanujan(d, c):
    """c_d(c) = sum of w^{-jc} over the characters j of exact order d of C_m (d | m)"""
    g = gcd(d, c) if c else d
    return sum(mobius(d // x) * x for x in range(1, g + 1) if g % x == 0)


MR_BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71)
MR_DET = 3317044064679887385961981  # the first 13 prime bases are a proof of primality below this bound


def miller_rabin(n):
    if n < 2:
        return False
    for q in MR_BASES:
        if n % q == 0:
            return n == q
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in MR_BASES if n >= MR_DET else MR_BASES[:13]:
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def proven_prime(n, pratt):
    """n < MR_DET: Miller-Rabin with 13 bases is a proof.  Otherwise a Pratt certificate pratt[str(n)] = [a, [primes l | n-1]]."""
    if n < MR_DET:
        return miller_rabin(n)
    cert = pratt.get(str(n))
    if cert is None:
        return False
    a, ls = cert
    m, t = n - 1, n - 1
    for l in ls:
        if not proven_prime(l, pratt):
            return False
        while t % l == 0:
            t //= l
    if t != 1:
        return False  # the listed primes must account for all of n - 1
    if pow(a, n - 1, n) != 1:
        return False
    return all(pow(a, (n - 1) // l, n) != 1 for l in ls)


def pollard_brent(n):
    while True:
        y, c, m, g, r, q = random.randrange(1, n), random.randrange(1, n), 128, 1, 1, 1
        while g == 1:
            x = y
            for _ in range(r):
                y = (y * y + c) % n
            k = 0
            while k < r and g == 1:
                ys = y
                for _ in range(min(m, r - k)):
                    y = (y * y + c) % n
                    q = q * abs(x - y) % n
                g = gcd(q, n)
                k += m
            r *= 2
        if g == n:
            g = 1
            while g == 1:
                ys = (ys * ys + c) % n
                g = gcd(abs(x - ys), n)
        if g != n:
            return g


def factor(n):
    fs = {}

    def rec(n):
        if n == 1:
            return
        if miller_rabin(n):
            fs[n] = fs.get(n, 0) + 1
            return
        for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47):
            if n % q == 0:
                fs[q] = fs.get(q, 0) + 1
                rec(n // q)
                return
        d = pollard_brent(n)
        rec(d)
        rec(n // d)

    rec(n)
    return fs


# ------------------------------------------------------------------------------------------------ strongly regular data
def srg_data(v, k, l, mu):
    require(k * (k - l - 1) == mu * (v - k - 1), 'srg identity for %s' % ((v, k, l, mu),))
    disc = (l - mu) ** 2 + 4 * (k - mu)
    sd = isqrt(disc)
    require(sd * sd == disc, 'integral eigenvalues')
    r, s = ((l - mu) + sd) // 2, ((l - mu) - sd) // 2
    fr = ((v - 1) * (-s) - k) // (r - s)
    require(fr * (r - s) == (v - 1) * (-s) - k, 'integral multiplicity')
    return r, s, fr, v - 1 - fr


def count_vectors(v, k, l, mu, m):
    """All (k_0..k_{m-1}) with k_c = k_{-c} >= 0, sum k, such that for every d | m, d > 1, the character values of order d
    are r or s (these are the values chi(D) of the linear characters of G = Z_n : C_m, which factor through C_m)."""
    r, s, _, _ = srg_data(v, k, l, mu)
    divs = [d for d in range(2, m + 1) if m % d == 0]
    out = []
    for mask in range(2 ** len(divs)):
        e = {d: (r if (mask >> i) & 1 else s) for i, d in enumerate(divs)}
        ks, ok = [], True
        for c in range(m):
            tot = k + sum(e[d] * ramanujan(d, c) for d in divs)
            if tot % m:
                ok = False
                break
            ks.append(tot // m)
        if ok and min(ks) >= 0 and all(ks[c] == ks[-c % m] for c in range(m)) and sum(ks) == k:
            out.append(tuple(ks))
    return sorted(set(out))


def case_arithmetic(v, k, l, mu, p, m):
    """(count vector, alpha, rank, g) of the unique admissible count vector, or None.  alpha = k_0 m/(p-1) is the number of
    points A_0 has in every <f>-orbit of Z_p^* (Lemma 2); rank = (-alpha - m s)/(r - s) is the rank of rho_u(D) - s I."""
    r, s, _, _ = srg_data(v, k, l, mu)
    good = []
    for ks in count_vectors(v, k, l, mu, m):
        if (ks[0] * m) % (p - 1):
            continue
        al = ks[0] * m // (p - 1)
        num = -al - m * s
        if num % (r - s):
            continue
        j = num // (r - s)
        if 0 <= j <= m:
            good.append((ks, al, j))
    return good


# ------------------------------------------------------------------------------------------------ the group
class Frob:
    def __init__(self, n, m, f):
        self.n, self.m, self.f = n, m, f
        self.fp = [pow(f, c, n) for c in range(m)]
        require(pow(f, m, n) == 1, 'f^m = 1 mod %d' % n)
        require(all(gcd(self.fp[c] - 1, n) == 1 for c in range(1, m)), 'f^c - 1 is a unit mod n (fixed-point-free action)')
        self.fi = [pow(x, -1, n) for x in self.fp]

    def mul(self, x, y):
        return ((x[0] + self.fp[x[1]] * y[0]) % self.n, (x[1] + y[1]) % self.m)

    def inv(self, x):
        return ((-self.fi[x[1]] * x[0]) % self.n, (-x[1]) % self.m)

    def elements(self):
        return [(a, c) for c in range(self.m) for a in range(self.n)]


def check_group_laws(G, trials=3000):
    e = (0, 0)
    for _ in range(trials):
        x, y, z = [(random.randrange(G.n), random.randrange(G.m)) for _ in range(3)]
        if G.mul(G.mul(x, y), z) != G.mul(x, G.mul(y, z)) or G.mul(x, G.inv(x)) != e or G.mul(G.inv(x), x) != e:
            return False
    return True


def verify_pds(G, D, params):
    """D D^{-1} = k e + lam D + mu (G - D - e), D = D^{-1}, e not in D, at every element of G.  Returns number of failures."""
    v, k, l, mu = params
    Dset = set(D)
    e = (0, 0)
    bad = 0
    if len(Dset) != len(D) or len(Dset) != k or G.n * G.m != v:
        bad += 1
    if e in Dset:
        bad += 1
    if {G.inv(x) for x in Dset} != Dset:
        bad += 1
    cnt = {}
    for x in Dset:
        for y in Dset:
            z = G.mul(x, G.inv(y))
            cnt[z] = cnt.get(z, 0) + 1
    for g in G.elements():
        want = k if g == e else (l if g in Dset else mu)
        if cnt.get(g, 0) != want:
            bad += 1
    return bad


def h_orbits(p, f, m):
    seen, orbs = set(), []
    for a in range(1, p):
        if a in seen:
            continue
        o, x = [], a
        for _ in range(m):
            o.append(x)
            x = x * f % p
        seen.update(o)
        orbs.append(sorted(o))
    return orbs


# ------------------------------------------------------------------------------------------------ A_0 and its tests
class Spec:
    """cosine table and sizes for Z_p: A_0^(w) = sum_{a in A_0} cos(2 pi w a / p) for symmetric A_0, w = 1..(p-1)/2"""

    def __init__(self, p):
        self.p = p
        self.cs = [[cos(2 * pi * ((w * a) % p) / p) for a in range(p)] for w in range(1, (p - 1) // 2 + 1)]

    def vec(self, A):
        return [sum(row[a] for a in A) for row in self.cs]


def range_margin(spec, A, r, s):
    """largest violation of s <= A^(w) <= r over w != 0 (<= tol means the range condition holds)"""
    v = spec.vec(A)
    return max(max(x - r for x in v), max(s - x for x in v))


TOL = 1e-9


def canon(A, p):
    return min(tuple(sorted(u * a % p for a in A)) for u in range(1, (p + 1) // 2))


def structure_ok(A, p, orbs, alpha, k0):
    S = set(A)
    return (len(S) == k0 == len(A) and 0 not in S and all((p - a) % p in S for a in A)
            and all(len(S & set(o)) == alpha for o in orbs))


def parseval_T(p, f, m, A0, ks, g):
    """exact tests for rank 1 (g = s) or rank m-1 (g = r).  Parseval: |A0 cap f^c A0| = [p k_c - k_c^2 + (k_0-g)^2]/p - g^2.
    T: the forced autocorrelation T_c(u) = C_c(u) - g([u in A0] + [u f^-c in A0]) + g^2 [u = 0] + (k_c^2 - k_0^2 + 2 g k_0 - g^2)/p
    must be an integer >= 0 for every u, where C_c(u) = #{(a,b) in A0^2 : a + f^c b = u}."""
    k0, A = len(A0), set(A0)
    okP = okT = True
    for c in range(1, m // 2 + 1):
        fc, kc = pow(f, c, p), ks[c]
        num = p * kc - kc * kc + (k0 - g) ** 2
        if num % p or len(A & {fc * a % p for a in A0}) != num // p - g * g:
            okP = False
        base_num = kc * kc - k0 * k0 + 2 * g * k0 - g * g
        if base_num % p:
            okT = False
            continue
        base, cnt, fi = base_num // p, [0] * p, pow(fc, -1, p)
        for a in A0:
            for b in A0:
                cnt[(a + fc * b) % p] += 1
        for u in range(p):
            if cnt[u] - g * ((u in A) + ((u * fi % p) in A)) + g * g * (u == 0) + base < 0:
                okT = False
    return okP, okT


# ------------------------------------------------------------------------------------------------ parity test
# Phi_p = 1 + x + ... + x^{p-1}; elements of Z[zeta_p] are lists of p-1 integers (coefficients of 1, x, ..., x^{p-2}).
def reduce_phi(a, p):
    b = [0] * p
    for i, c in enumerate(a):
        b[i % p] += c
    t = b[p - 1]
    return [b[i] - t for i in range(p - 1)]


def beta_poly(A0, p, g):
    a = [0] * p
    for x in A0:
        a[x] += 1
    a[0] -= g
    return reduce_phi(a, p)


def sigma(a, p, t):
    b = [0] * p
    for i, c in enumerate(a):
        b[(i * t) % p] += c
    return reduce_phi(b, p)


def mulmod_phi(a, b, p):
    r = [0] * (2 * (p - 1))
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                r[i + j] += x * y
    return reduce_phi(r, p)


def det_bareiss(M):
    n, M, sign, prev = len(M), [row[:] for row in M], 1, 1
    for k in range(n - 1):
        if M[k][k] == 0:
            for i in range(k + 1, n):
                if M[i][k] != 0:
                    M[k], M[i] = M[i], M[k]
                    sign = -sign
                    break
            else:
                return 0
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                M[i][j] = (M[i][j] * M[k][k] - M[i][k] * M[k][j]) // prev
        prev = M[k][k]
    return sign * M[n - 1][n - 1]


def norm_K(a, p):
    """N_{Q(zeta_p)/Q}(a) as the determinant of multiplication by a"""
    n = p - 1
    M = [[0] * n for _ in range(n)]
    for j in range(n):
        v = reduce_phi([0] * j + a[:], p)
        for i in range(n):
            M[i][j] = v[i]
    return det_bareiss(M)


def ptrim(a):
    while a and a[-1] == 0:
        a.pop()
    return a


def padd(a, b, q):
    n = max(len(a), len(b))
    return ptrim([((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)) % q for i in range(n)])


def psub(a, b, q):
    n = max(len(a), len(b))
    return ptrim([((a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)) % q for i in range(n)])


def pmul(a, b, q):
    if not a or not b:
        return []
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                r[i + j] += x * y
    return ptrim([c % q for c in r])


def pdivmod(a, b, q):
    a, db, inv = a[:], len(b) - 1, pow(b[-1], -1, q)
    quo = [0] * max(0, len(a) - db)
    while len(a) - 1 >= db and a:
        c, d = a[-1] * inv % q, len(a) - 1 - len(b) + 1
        quo[d] = c
        for i in range(len(b)):
            a[d + i] = (a[d + i] - c * b[i]) % q
        ptrim(a)
    return ptrim(quo), a


def pgcd(a, b, q):
    a, b = ptrim(a[:]), ptrim(b[:])
    while b:
        a, b = b, pdivmod(a, b, q)[1]
    if a:
        inv = pow(a[-1], -1, q)
        a = [c * inv % q for c in a]
    return a


def pegcd(a, b, q):
    r0, r1, s0, s1, t0, t1 = a[:], b[:], [1], [], [], [1]
    while r1:
        quo, rem = pdivmod(r0, r1, q)
        r0, r1 = r1, rem
        s0, s1 = s1, psub(s0, pmul(quo, s1, q), q)
        t0, t1 = t1, psub(t0, pmul(quo, t1, q), q)
    inv = pow(r0[-1], -1, q)
    return [c * inv % q for c in r0], [c * inv % q for c in s0], [c * inv % q for c in t0]


def ppowmod(a, e, mod, q):
    result, a = [1], pdivmod(a, mod, q)[1]
    while e:
        if e & 1:
            result = pdivmod(pmul(result, a, q), mod, q)[1]
        e >>= 1
        if e:
            a = pdivmod(pmul(a, a, q), mod, q)[1]
    return result


def split_equal_degree(F, d, q):
    """F monic squarefree over F_q, all irreducible factors of degree d: the list of factors (Cantor-Zassenhaus)"""
    if len(F) - 1 == d:
        return [F]
    while True:
        r = ptrim([random.randrange(q) for _ in range(len(F) - 1)])
        if len(r) < 2:
            continue
        if q % 2 == 1:
            h = psub(ppowmod(r, (q ** d - 1) // 2, F, q), [1], q)
        else:
            t, acc = r[:], r[:]
            for _ in range(d * int(math.log2(q)) - 1):
                acc = pdivmod(pmul(acc, acc, q), F, q)[1]
                t = padd(t, acc, q)
            h = t
        g = pgcd(F, h, q)
        if 1 < len(g) - 1 < len(F) - 1:
            other, rem = pdivmod(F, g, q)
            return split_equal_degree(g, d, q) + split_equal_degree(other, d, q)


def hensel(F, g, h, q, E):
    """lift F = g h (mod q, coprime factors) to a factor g mod q^E"""
    gm, hm = [c % q for c in g], [c % q for c in h]
    gg, hh = gm[:], hm[:]
    _, s, t = pegcd(gm, hm, q)
    mod = q
    for _ in range(1, E):
        prod = [0] * (len(gg) + len(hh) - 1)
        for i, x in enumerate(gg):
            for k, y in enumerate(hh):
                prod[i + k] += x * y
        diff = [(F[i] if i < len(F) else 0) - (prod[i] if i < len(prod) else 0) for i in range(max(len(F), len(prod)))]
        assert all(c % mod == 0 for c in diff)
        e = ptrim([(c // mod) % q for c in diff])
        a = pdivmod(pmul(t, e, q), gm, q)[1]
        b, rem = pdivmod(psub(e, pmul(a, hm, q), q), gm, q)
        assert not rem
        gg = [(gg[i] if i < len(gg) else 0) + (mod * a[i] if i < len(a) else 0) for i in range(max(len(gg), len(a)))]
        hh = [(hh[i] if i < len(hh) else 0) + (mod * b[i] if i < len(b) else 0) for i in range(max(len(hh), len(b)))]
        mod *= q
    return [c % mod for c in gg], mod


def valuation_int(c, q):
    v = 0
    while c % q == 0:
        c //= q
        v += 1
    return v


def valuation_at(a, gE, modq, q):
    a = [c % modq for c in a]
    while len(a) >= len(gE):
        c = a[-1]
        if c:
            d = len(a) - len(gE)
            for i in range(len(gE)):
                a[d + i] = (a[d + i] - c * gE[i]) % modq
        a.pop()
    if not any(a):
        return None
    return min(valuation_int(c, q) for c in a if c)


def valuations(tau, p, q):
    """v_Q(tau) for every prime Q of Z[zeta_p] above the prime q != p (q fixed by complex conjugation iff ord_p(q) is even)"""
    fq = mult_order(q, p)
    Phi = [1] * p
    Phim = [x % q for x in Phi]
    facs = split_equal_degree(Phim, fq, q) if fq < p - 1 else [Phim]
    res = []
    for g in facs:
        h, rem = pdivmod(Phim, g, q)
        assert not rem
        E = 2
        while True:
            gE, mod = (Phi, q ** E) if len(h) == 1 else hensel(Phi, g, h, q, E)
            v = valuation_at(tau, gE, mod, q)
            if v is not None and v < E:
                break
            E += 2
            assert E < 80
        res.append(v)
    return res


def conj_poly(a, p):
    return sigma(a, p, p - 1)


def tau_of(A0, p, f, c, g):
    """tau_c = beta sigma_{f^c}(beta) with beta = A0^(1) - g (rank 1) or r - A0^(1) (rank m - 1); the sign cancels"""
    b = beta_poly(A0, p, g)
    return mulmod_phi(b, sigma(b, p, pow(f, c, p)), p)


def parity_certificate_ok(A0, p, f, g, q, c, pratt):
    """q prime, q != p, ord_p(q) even; then some prime Q | q has odd v_Q(tau_c).  Since alpha conj(alpha) = tau_c would force
    v_Q(tau_c) = 2 v_Q(alpha) at every Q fixed by conjugation, no coset piece A_c exists."""
    if not proven_prime(q, pratt) or q == p or mult_order(q, p) % 2:
        return False, None
    vs = valuations(tau_of(A0, p, f, c, g), p, q)
    return any(v % 2 for v in vs), vs


# ------------------------------------------------------------------------------------------------ enumeration of A_0
def build_units(p, f, m, alpha):
    """Each unit is a list of choices.  A symmetric A_0 meeting every <f>-orbit in alpha points is one choice per unit:
    an orbit O with -O = O (m even): alpha/2 of its pairs {a,-a}; a pair of orbits {O,-O}: alpha points of O with their negatives."""
    orbs, used, U = h_orbits(p, f, m), set(), []
    from itertools import combinations
    for o in orbs:
        if o[0] in used:
            continue
        no = sorted((-a) % p for a in o)
        used.add(o[0])
        if no == o:
            if alpha % 2:
                return None
            pairs = [(a, p - a) for a in o if a < p - a]
            U.append([tuple(sorted(x for pr in sel for x in pr)) for sel in combinations(pairs, alpha // 2)])
        else:
            used.add(no[0])
            U.append([tuple(sorted(list(sel) + [(-a) % p for a in sel])) for sel in combinations(o, alpha)])
    return U


def enumerate_classes(p, f, m, alpha, r, s):
    """every symmetric A_0 with constant intersection alpha and s <= A_0^(w) <= r, up to multipliers.  Plain product over the
    units (the first unit is reduced by the rotation x -> f x); returns (number of leaves visited, set of canonical classes)."""
    spec = Spec(p)
    U = build_units(p, f, m, alpha)
    if U is None:
        return 0, set()
    first, seen = [], set()
    for ch in U[0]:
        if ch in seen:
            continue
        x = ch
        for _ in range(m):
            x = tuple(sorted(f * a % p for a in x))
            seen.add(x)
        first.append(ch)
    U[0] = first
    V = [[spec.vec(ch) for ch in units] for units in U]
    n, found, leaves = len(U), [], [0]
    lo, hi = s - TOL, r + TOL

    def rec(i, acc, chosen):
        if i == n - 1:
            for ci, vv in enumerate(V[i]):
                leaves[0] += 1
                for x, y in zip(acc, vv):
                    t = x + y
                    if t < lo or t > hi:
                        break
                else:
                    found.append(chosen + [ci])
            return
        for ci, vv in enumerate(V[i]):
            rec(i + 1, [a + b for a, b in zip(acc, vv)], chosen + [ci])

    rec(0, [0.0] * len(V[0][0]), [])
    classes = set()
    for ch in found:
        A = sorted(x for i, ci in enumerate(ch) for x in U[i][ci])
        classes.add(canon(A, p))
    return leaves[0], classes


# ------------------------------------------------------------------------------------------------------------- steps
def sha256_file(path):
    h = hashlib.sha256()
    with open(path, 'rb') as fh:
        h.update(fh.read())
    return h.hexdigest()


def step0():
    say('[0] files against SHA256SUMS')
    n = 0
    with open(os.path.join(HERE, 'SHA256SUMS')) as fh:
        for line in fh:
            digest, name = line.split()
            n += 1
            require(sha256_file(os.path.join(HERE, name)) == digest, 'SHA-256 of ' + name)
    say('  %d files listed, all compared' % n)


def step1():
    say('[1] the four constructions, five objects: PDS conditions at every element of the group')
    objs = load('constructions.json')
    for o in objs:
        n, m, f, A, X, params = o['n'], o['m'], o['f'], o['A'], o['X'], tuple(o['params'])
        G = Frob(n, m, f)
        require(check_group_laws(G), 'group laws in ' + o['name'])
        D = [(a, c) for c in range(m) for a in A[c]]
        bad = verify_pds(G, D, params)
        require(bad == 0, 'PDS conditions for ' + o['name'])
        # the Steiner form: D = X Z X^{-1} - t e, differences of X meet every <f>-orbit of Z_n \ {0} exactly once
        t = len(X)
        D2 = {((x - G.fp[c] * y) % n, c) for c in range(m) for x in X for y in X if not (c == 0 and x == y)}
        require(D2 == set(D), 'D = X Z X^-1 - t e for ' + o['name'])
        diffs = [(x - y) % n for x in X for y in X if x != y]
        orbit_of = {}
        for a in range(1, n):
            orbit_of[a] = min(G.fp[c] * a % n for c in range(m))
        require(len({orbit_of[d] for d in diffs}) == t * (t - 1) == len(diffs), 'differences of X meet each orbit once')
        require(n == m * t * (t - 1) + 1 and params == (m * n, m * t * t - t, t * t + (m - 2) * t - 1, t * t), 'parameters from t, m')
        s = srg_data(*params)
        say('  %-34s n=%d m=%d f=%d t=%d  |D|=%d  failures at the %d elements: %d  (eigenvalues %d, %d)' % (
            o['name'], n, m, f, t, len(D), n * m, bad, s[0], s[1]))
    return objs


def step1b():
    say('[1b] base blocks in Z_101 for m = 5, t = 5: all X containing {0,1} whose differences meet every orbit once, up to x -> ux + c')
    n, m, t = 101, 5, 5
    f = 95
    fp = [pow(f, c, n) for c in range(m)]
    orbit = {a: min(fp[c] * a % n for c in range(m)) for a in range(1, n)}
    from itertools import combinations
    found = set()
    for rest in combinations(range(2, n), t - 2):
        X = (0, 1) + rest
        if len({orbit[(x - y) % n] for x in X for y in X if x != y}) == t * (t - 1):
            found.add(min(tuple(sorted((u * x + c) % n for x in X)) for u in range(1, n) for c in range(n)))
    say('  %d classes: %s' % (len(found), sorted(found)))
    require(len(found) == 2, 'exactly two base-block classes in Z_101')
    objs = load('constructions.json')
    built = {min(tuple(sorted((u * x + c) % n for x in o['X'])) for u in range(1, n) for c in range(n)) for o in objs if o['n'] == 101}
    require(built == found, 'the two constructed 505 base blocks are these two classes')


def step2(objs):
    say('[2] the two Frobenius groups C_91 : C_3 and the designs S(2,6,91)')
    n = 91
    f3 = [f for f in range(2, n) if gcd(f, n) == 1 and pow(f, 3, n) == 1 and gcd(f - 1, n) == 1 and gcd(f * f - 1, n) == 1]
    subs = sorted({tuple(sorted((f, f * f % n))) for f in f3})
    say('  fixed-point-free elements of order 3 in Z_91^*: %s; subgroups of order 3: %s' % (f3, subs))
    require(len(subs) == 2, 'exactly two Frobenius groups C_91 : C_3')
    require([sg for sg in subs if 16 in sg] and [sg for sg in subs if 9 in sg]
            and [sg for sg in subs if 16 in sg] != [sg for sg in subs if 9 in sg], 'f = 16 and f = 9 give the two groups')
    mills = [[7, 8, 10, 19, 52, 71], [7, 11, 47, 61, 76, 81], [7, 13, 20, 45, 80, 88]]
    mccalla = [[1, 13, 26, 31, 64, 73], [7, 13, 17, 39, 84, 87], [13, 52, 54, 81, 88, 89]]

    def blocks(bases):
        return {frozenset((x + a) % n for x in B) for B in bases for a in range(n)}

    def is_design(bl):
        cov = {}
        for B in bl:
            for x in B:
                for y in B:
                    if x < y:
                        cov[(x, y)] = cov.get((x, y), 0) + 1
        return len(cov) == n * (n - 1) // 2 and set(cov.values()) == {1}

    published = {'Mills': blocks(mills), 'McCalla': blocks(mccalla)}
    for name, bl in published.items():
        require(len(bl) == 273 and is_design(bl), name + ' base blocks give an S(2,6,91)')
    for o in objs:
        if o['params'][0] != 273:
            continue
        f, X = o['f'], o['X']
        built = blocks([[pow(f, c, n) * x % n for x in X] for c in range(3)])
        require(len(built) == 273 and is_design(built), 'the constructed blocks form an S(2,6,91), f = %d' % f)
        hits = [(name, u) for name, bl in published.items() for u in range(1, n) if gcd(u, n) == 1
                and {frozenset(u * x % n for x in B) for B in built} == bl]
        say('  f = %2d: 273 blocks, a 2-(91,6,1) design; equal to %s' % (
            f, '; '.join('%s under x -> %dx' % (nm, u) for nm, u in hits[:2]) or 'no published design'))
        require(bool(hits), 'identification with a published design, f = %d' % f)


CASES = [
    # name, params, group label, p, m, mode
    ('(125,52,15,26)', (125, 52, 15, 26), '125/4', 0, 0, 'arith'),
    ('(136,30,8,6)', (136, 30, 8, 6), '136/12', 17, 8, 'arith'),
    ('(136,60,24,28)', (136, 60, 24, 28), '136/12', 17, 8, 'arith'),
    ('(148,70,36,30)', (148, 70, 36, 30), '148/3', 37, 4, 'exh'),
    ('(160,54,18,18)', (160, 54, 18, 18), '160/199', 0, 0, 'arith'),
    ('(183,52,11,16)', (183, 52, 11, 16), '183/1', 61, 3, 'exh'),
    ('(205,68,15,26)', (205, 68, 15, 26), '205/1', 41, 5, 'exh'),
    ('(205,96,50,40)', (205, 96, 50, 40), '205/1', 41, 5, 'exh'),
    ('(244,108,42,52)', (244, 108, 42, 52), '244/3', 61, 4, 'exh'),
    ('(273,80,19,25)', (273, 80, 19, 25), '273/3, 273/4', 0, 0, 'arith'),
    ('(301,108,27,45)', (301, 108, 27, 45), '301/1', 43, 7, 'exh'),
    ('(301,150,65,84)', (301, 150, 65, 84), '301/1', 43, 7, 'exh'),
    ('(381,140,55,49)', (381, 140, 55, 49), '381/1', 127, 3, 'data'),
    ('(497,186,55,78)', (497, 186, 55, 78), '497/1', 71, 7, 'exh'),
    ('(505,84,3,16)', (505, 84, 3, 16), '505/1', 101, 5, 'exh'),
    ('(505,180,53,70)', (505, 180, 53, 70), '505/1', 101, 5, 'data'),
    ('(505,224,108,92)', (505, 224, 108, 92), '505/1', 101, 5, 'data'),
    ('(657,256,80,112)', (657, 256, 80, 112), '657/3', 73, 9, 'exh'),
    ('(657,328,147,180)', (657, 328, 147, 180), '657/3', 73, 9, 'exh'),
    ('(689,256,120,80)', (689, 256, 120, 80), '689/1', 53, 13, 'exh'),
    ('(755,130,9,25)', (755, 130, 9, 25), '755/1', 151, 5, 'arith'),
    ('(889,288,112,84)', (889, 288, 112, 84), '889/1', 127, 7, 'data'),
    ('(981,392,133,172)', (981, 392, 133, 172), '981/3', 109, 9, 'data'),
    ('(981,480,254,216)', (981, 480, 254, 216), '981/3', 109, 9, 'data'),
    ('(1027,342,81,130)', (1027, 342, 81, 130), '1027/1', 79, 13, 'data'),
    ('(1027,450,225,175)', (1027, 450, 225, 175), '1027/1', 79, 13, 'data'),
]


def step3():
    say('[3] arithmetic of the 27 case/group pairs: eigenvalues, count vector on C_m, intersection number alpha, rank')
    rows = {}
    for name, par, grp, p, m, mode in CASES:
        r, s, fr, fs = srg_data(*par)
        if p == 0:
            note = {'125/4': 'C_25 : C_5, f = 6 on Z_25 has gcd(f - 1, 25) = 5: not a Frobenius group',
                    '160/199': 'not metacyclic (order 160 = 32 . 5)',
                    '273/3, 273/4': 'kernel Z_91 composite (the two Frobenius groups of step 2)'}[grp]
            say('  %-19s %-13s eigenvalues %d^%d, %d^%d   %s' % (name, grp, r, fr, s, fs, note))
            continue
        require(par[0] == p * m, 'v = p m for ' + name)
        good = case_arithmetic(*par, p, m)
        rows[name] = good
        txt = '; '.join('k=%s alpha=%d rank=%d' % (','.join(map(str, ks)) if m <= 9 else '%d,%d x%d' % (ks[0], ks[1], m - 1), al, j)
                        for ks, al, j in good)
        say('  %-19s %-13s eigenvalues %d^%d, %d^%d   C_%d : C_%d   %s' % (name, grp, r, fr, s, fs, p, m, txt))
    return rows


def case_run(name, par, p, m, mode, rows, store, pratt):
    r, s, _, _ = srg_data(*par)
    good = rows[name]
    require(len(good) == 1, 'unique admissible count vector for ' + name)
    ks, al, j = good[0]
    d = store.get(name) or {'f': None, 'classes': []}
    f = d['f']
    res = {'alpha': al, 'rank': j}
    if j not in (1, m - 1):
        res['text'] = 'rank %d: not 1 or m-1' % j
        say('  %-19s rank %d (neither 1 nor m-1): no further step reproduced' % (name, j))
        return res
    g = s if j == 1 else r
    orbs = h_orbits(p, f, m)
    spec = Spec(p)
    classes = [tuple(c['A0']) for c in d['classes']]
    t0 = time.time()
    if mode == 'exh':
        leaves, found = enumerate_classes(p, f, m, al, r, s)
        require(found == set(classes), 'enumerated classes equal the listed classes for ' + name)
        res['leaves'] = leaves
    nr = 0
    parseval_fail, par_killed, left = 0, 0, 0
    for c in d['classes']:
        A = c['A0']
        require(structure_ok(A, p, orbs, al, ks[0]), 'A_0 structure for ' + name)
        require(range_margin(spec, A, r, s) <= TOL, 'range condition for listed class of ' + name)
        okP, okT = parseval_T(p, f, m, A, ks, g)
        if not (okP and okT):
            parseval_fail += 1
            continue
        if c.get('q'):
            ok, vs = parity_certificate_ok(A, p, f, g, c['q'], c['c'], pratt)
            require(ok, 'parity certificate for a class of ' + name)
            par_killed += ok
        else:
            left += 1
    res.update(classes=len(classes), pars_fail=parseval_fail, par=par_killed, left=left)
    say('  %-19s f=%d alpha=%d rank=%d (g=%d)%s  A_0 classes in range: %d;  fail Parseval/T: %d;  parity-obstructed: %d;  left: %d   %.1fs' % (
        name, f, al, j, g, ('  leaves %d' % res['leaves']) if mode == 'exh' else '', len(classes), parseval_fail, par_killed, left,
        time.time() - t0))
    return res


def step4(rows):
    say('[4] A_0 stage, exact tests and parity certificates (rank 1 or m - 1 cases)')
    say('    "exh" cases: all symmetric A_0 with constant intersection, plain enumeration; "data" cases: listed classes only')
    store = load('classes.json')
    pratt = load('pratt.json')
    out = {}
    for name, par, grp, p, m, mode in CASES:
        if mode == 'arith':
            continue
        out[name] = case_run(name, par, p, m, mode, rows, store['cases'], pratt)
    return out


def step5(objs):
    say('[5] controls: the genuine PDS pass the same tests; the parity code finds no obstruction where a PDS exists')
    pratt = load('pratt.json')
    # (a) rank-one identity alpha conj(alpha) = beta sigma(beta) for the coset pieces of the constructions
    for o in objs:
        n, m, f, A = o['n'], o['m'], o['f'], o['A']
        if len(prime_factors(n)) != 1:
            continue
        p, par = n, tuple(o['params'])
        r, s, _, _ = srg_data(*par)
        good = case_arithmetic(*par, p, m)
        ks, al, j = good[0]
        g = s if j == 1 else r
        A0 = A[0]
        require(structure_ok(A0, p, h_orbits(p, f, m), al, ks[0]), 'genuine A_0 structure ' + o['name'])
        require(range_margin(Spec(p), A0, r, s) <= TOL, 'genuine A_0 in range ' + o['name'])
        okP, okT = parseval_T(p, f, m, A0, ks, g)
        require(okP and okT, 'genuine A_0 passes Parseval and T ' + o['name'])
        ident = True
        for c in range(1, m):
            Ac = [0] * p
            for a in A[c]:
                Ac[a] += 1
            alpha_ = reduce_phi(Ac, p)
            ident &= mulmod_phi(alpha_, conj_poly(alpha_, p), p) == tau_of(A0, p, f, c, g)
        require(ident, 'alpha conj(alpha) = beta sigma(beta) for the pieces of ' + o['name'])
        N = norm_K(beta_poly(A0, p, g), p)
        Nplus = isqrt(abs(N))
        require(Nplus * Nplus == abs(N), 'norm of beta is a square')
        odd = []
        for q in factor(Nplus):
            if q != p and mult_order(q, p) % 2 == 0:
                for c in range(1, m // 2 + 1):
                    vs = valuations(tau_of(A0, p, f, c, g), p, q)
                    odd += [v for v in vs if v % 2]
        require(not odd, 'no odd valuation for the genuine class of ' + o['name'])
        say('  %-34s rank %d alpha %d: A_0 in range, Parseval and T hold; alpha conj(alpha) = beta sigma(beta) for c = 1..%d; '
            'N_{K+}(beta) has %d digits, all valuations at conjugation-fixed primes even' % (o['name'], j, al, m - 1, len(str(Nplus))))
    # (a2) positive control of the enumeration: PDS (155,42,17,9) in C_31 : C_5 and (183,70,29,25) in C_61 : C_3 from base blocks
    from itertools import combinations
    for (m_, t_, p_) in ((5, 3, 31), (3, 5, 61)):
        f_ = next(a for a in range(2, p_) if mult_order(a, p_) == m_)
        G_ = Frob(p_, m_, f_)
        orbit_ = {a: min(G_.fp[c] * a % p_ for c in range(m_)) for a in range(1, p_)}
        X_ = next(X for rest in combinations(range(2, p_), t_ - 2) for X in [(0, 1) + rest]
                  if len({orbit_[(x - y) % p_] for x in X for y in X if x != y}) == t_ * (t_ - 1))
        par = (m_ * p_, m_ * t_ * t_ - t_, t_ * t_ + (m_ - 2) * t_ - 1, t_ * t_)
        D_ = [((x - G_.fp[c] * y) % p_, c) for c in range(m_) for x in X_ for y in X_ if not (c == 0 and x == y)]
        require(verify_pds(G_, D_, par) == 0, 'control PDS %s' % (par,))
        r, s, _, _ = srg_data(*par)
        ks, al, j = case_arithmetic(*par, p_, m_)[0]
        g = s if j == 1 else r
        leaves, found = enumerate_classes(p_, f_, m_, al, r, s)
        A0_ = [a for (a, c) in D_ if c == 0]
        good_ = [c for c in found if all(parseval_T(p_, f_, m_, list(c), ks, g))]
        require(canon(A0_, p_) in found and canon(A0_, p_) in good_, 'control: genuine A_0 is among the enumerated classes')
        say('  control %s in C_%d : C_%d (base block %s): enumeration visits %d leaves, %d classes in range, %d pass Parseval and T; '
            'the genuine A_0 is one of them' % (par, p_, m_, list(X_), leaves, len(found), len(good_)))
    # (b) the valuation routine: g(zeta) for a quadratic factor g of Phi_31 mod 61 has v_Q = 1 at one prime Q above 61, and
    # alpha conj(alpha) has v_Q = 2 there, because ord_31(61) = 2 makes Q fixed by complex conjugation
    p, q = 31, 61
    require(mult_order(q, p) == 2, 'ord_31(61) = 2')
    g = split_equal_degree([1] * p, 2, q)[0]
    al = reduce_phi(g + [0] * (p - len(g)), p)
    v1 = sorted(valuations(al, p, q))
    v2 = sorted(valuations(mulmod_phi(al, conj_poly(al, p), p), p, q))
    require(v1 == [0] * 14 + [1] and v2 == [0] * 14 + [2], 'valuation routine on g(zeta) and g(zeta) conj(g(zeta))')
    say('  valuation routine, p = 31, q = 61 (15 primes of degree 2): v_Q(g(zeta)) over the 15 primes = %s; of g conj(g) = %s' % (v1[-2:], v2[-2:]))


def main():
    say('Checker: GSI-R-0021, partial difference sets in Frobenius groups.  Python %s' % sys.version.split()[0])
    step0()
    objs = step1()
    step1b()
    step2(objs)
    rows = step3()
    out = step4(rows)
    step5(objs)
    say('total %.1f s, %s' % (time.time() - T0, 'ALL CHECKS PASSED' if not FAIL else 'FAILED: %d' % len(FAIL)))
    return 1 if FAIL else 0


if __name__ == '__main__':
    sys.exit(main())
