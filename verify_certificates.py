"""Exact finite certificates for Clifford Minor Inequalities (standard library).

All indices are zero based. Permutations and subsets use lexicographic order.
Each function checks finite data or algebraic identities; the dimension-free
arguments and the passages to open sets are given in the paper.
"""
import sys
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import combinations as choose, permutations, product
from math import comb, factorial, gcd, lcm, prod

if not __debug__:
    raise SystemExit(1)


# Arithmetic in Q[s], s^2 = -d. A real answer is returned as an int or Q.
class Quad:
    __slots__ = ("real", "imag", "d")

    def __new__(cls, a, b, d=1):
        if not b:
            return a
        z = super().__new__(cls)
        z.real, z.imag, z.d = a, b, d
        return z

    def __add__(self, other):
        if isinstance(other, Quad):
            assert self.d == other.d
        return Quad(self.real + other.real, self.imag + other.imag, self.d)

    __radd__ = __add__

    def __neg__(self):
        return Quad(-self.real, -self.imag, self.d)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, other):
        if isinstance(other, Quad):
            assert self.d == other.d
        a, b = self.real, self.imag
        c, d = other.real, other.imag
        return Quad(a*c - self.d*b*d, a*d + b*c, self.d)

    __rmul__ = __mul__

    def __eq__(self, other):
        return (isinstance(other, Quad) and self.d == other.d and
                self.real == other.real and self.imag == other.imag)

    def conjugate(self):
        return Quad(self.real, -self.imag, self.d)


I = Quad(0, 1)


def norm(z):
    return z * z.conjugate()


def reciprocal(z):
    return z.conjugate() * Q(1, norm(z))


def tr(a):
    return [list(row) for row in zip(*a, strict=True)]


def adj(a):
    return [[x.conjugate() for x in row] for row in tr(a)]


def flat(a):
    return [x for row in a for x in row]


def square(v, n=10):
    assert len(v) == n*n
    return [v[j:j+n] for j in range(0, n*n, n)]


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def scale(a, c):
    return [[c*x for x in row] for row in a]


def add(a, b, c=1):
    return [[x+c*y for x, y in zip(s, t, strict=True)]
            for s, t in zip(a, b, strict=True)]


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True) if x and y)


def mv(a, v):
    return [dot(row, v) for row in a]


def mm(a, *others):
    for b in others:
        cols = tr(b)
        a = [[dot(row, col) for col in cols] for row in a]
    return a


def sub(a, rows, cols):
    return [[a[i][j] for j in cols] for i in rows]


def det(a):
    # Laplace expansion, used only in small dimensions.
    if not a:
        return 1
    return sum((-1)**j * x * det([r[:j]+r[j+1:] for r in a[1:]])
               for j, x in enumerate(a[0]) if x)


def primitive(row):
    g = gcd(*row)
    return [x // g for x in row] if g > 1 else row


def rref(a, width=None):
    """Integer row operations; only normalize pivots at the end."""
    rows = []
    for row in a:
        d = lcm(*(x.denominator for x in row))
        rows.append(primitive([int(d*x) for x in row]))
    piv = []
    for j in range(len(a[0]) if width is None else width):
        i = len(piv)
        k = next((k for k in range(i, len(a)) if rows[k][j]), None)
        if k is None:
            continue
        rows[i], rows[k] = rows[k], rows[i]
        s = rows[i]
        for k, t in enumerate(rows):
            if k == i or not t[j]:
                continue
            h = gcd(s[j], t[j])
            u, v = s[j] // h, t[j] // h
            rows[k] = primitive([u*y-v*x for x, y in zip(s, t)])
        piv.append(j)
    for i, j in enumerate(piv):
        rows[i] = [Q(x, rows[i][j]) for x in rows[i]]
    return piv, rows


def rank(a):
    return len(rref(a)[0])


def solve(a, b, unique=True):
    """Solve a*x=b for a vector, setting any allowed free entries to zero."""
    n = len(a[0])
    piv, red = rref([s+[t] for s, t in zip(a, b, strict=True)], n)
    assert not unique or len(piv) == n
    x = [0]*n
    for j, row in zip(piv, red):
        x[j] = row[-1]
    assert mv(a, x) == b
    return x


def inverse(a):
    n = len(a)
    piv, red = rref([x+y for x, y in zip(a, eye(n))], n)
    assert len(piv) == n
    return [r[n:] for r in red]


def null(a):
    piv, red = rref(a)
    n = len(a[0])
    basis = []
    for i in sorted(set(range(n))-set(piv)):
        v = [0]*n
        v[i] = 1
        for j, row in zip(piv, red):
            v[j] = -row[i]
        assert not any(mv(a, v))
        basis.append(v)
    return tr(basis)


def positive(a):
    # Sylvester's criterion: successive positive pivots, with their
    # cumulative products equal to the leading principal minors.
    assert a == tr(a)
    leading = 1
    while a:
        h = a[0][0]
        leading *= h
        assert leading > 0
        a = [[x-Q(r[0]*y, h) for x, y in zip(r[1:], a[0][1:])] for r in a[1:]]


R = tuple(range(5))
E = list(choose(R, 2))
P = list(permutations(R))
N = eye(5)
J = [[1]*5 for _ in R]
D = [[(0, 1, -1, -1, 1)[(i-j) % 5] for j in R] for i in R]
STAR = scale(add(add(scale(J, 3), N, -5), D, Quad(0, 1, 15)), Q(1, 10))


def pair(k, d):
    return tuple(sorted(((k-d) % 5, (k+d) % 5)))


W = [(pair(k, 1), pair(k, 2)) for k in R]
EVENTS = list(product(E, repeat=2)) + list(product(choose(R, 1), repeat=2))
INDEX = {v: j for j, v in enumerate(EVENTS)}


def event(v, p):
    a, b = v
    return int(tuple(sorted(p[i] for i in a)) == b)


def score(family, p):
    return sum(event(v, p) for v in family)


INCIDENCE = [[event(v, p) for p in P] for v in EVENTS]
M = INCIDENCE[:100]
Z = square([int(v in W) for v in EVENTS[:100]])
INC = [[int(i in a) for i in R] for a in E]
Y = null(tr(INC))
T = mm(Y, inverse(mm(tr(Y), Y)), tr(Y))


def odd(family):
    for (a, b), (c, d) in choose(family, 2):
        assert (len(set(a) & set(c)) + len(set(b) & set(d))) % 2 == 1


def minor(v, a, b):
    return norm(det(sub(v, a, b)))


def pairs(v):
    assert mm(adj(v), v) == N
    return [[minor(v, a, b) for b in E] for a in E]


def signed(v):
    d = det(v)
    assert norm(d) == 1
    weights = []
    for p in P:
        sign = (-1)**sum(p[i] > p[j] for i, j in E)
        weights.append((sign * prod(v[i][p[i]] for i in R) * d.conjugate()).real)
    assert sum(weights) == 1
    for k in range(6):
        for a, b in product(choose(R, k), repeat=2):
            assert sum(w for w, p in zip(weights, P) if event((a, b), p)) == minor(v, a, b)
    return weights


def word_product(a, b):
    swaps = sum((b & ((1 << i)-1)).bit_count() for i in R if (a >> i) & 1)
    return a ^ b, (-1)**swaps


def word(a):
    return sum(1 << i for i in a)


@cache
def action(a, b):
    # Columns of left and inverse right multiplication as signed words.
    inv = word_product(b, b)[1]
    cols = []
    for k in range(32):
        j, s = word_product(a, k)
        h, t = word_product(j, b)
        cols.append((h, s*t*inv))
    return cols


def apply(cols, v):
    ans = [0]*32
    for (i, sign), x in zip(cols, v):
        ans[i] = sign*x
    return ans


def clifford():
    odd(W)
    bank = [action(word(a), word(b)) for a, b in W]
    for u in eye(32):
        for t in bank:
            assert apply(t, apply(t, u)) == u
        for t, s in choose(bank, 2):
            assert apply(t, apply(s, u)) == [-x for x in apply(s, apply(t, u))]
    q, o = eye(32)[0], N
    for k, raw in enumerate(((3, 4, 0, 0, 0), (0, 0, 0, 4, 3), (0, 4, 3, 0, 0)), 1):
        v = [Q(x, 5) for x in raw]
        q = mv(tr([apply(action(1 << i, 0), q) for i in R]), v)
        o = mm(reflect(v), o)
        assert dot(q, q) == 1 and det(o) == (-1)**k
        for j in range(6):
            for a, b in product(choose(R, j), repeat=2):
                z = dot(q, apply(action(word(a), word(b)), q))
                assert z == (-1)**(k*j)*det(sub(o, a, b))
    # Orthogonality on the full algebra; different shifts have disjoint support.
    even = [x for x in range(32) if not x.bit_count() % 2]
    for shift in even:
        c = [action(a, a ^ shift) for a in even]
        assert all(i == j ^ shift for col in c for j, (i, _) in enumerate(col))
        signs = [[s for _, s in col] for col in c]
        assert mm(signs, tr(signs)) == scale(eye(16), 32)


def tao(mutate):
    six = range(6)
    e = [[D[i][j] % 3 if max(i, j) < 5 else 0 for j in six] for i in six]
    order = (5, 0, 1, 4, 3, 2)
    assert [''.join(map(str, r)) for r in sub(e, order, order)] == [
        '000000', '001122', '010221', '012012', '022101', '021210']
    w = Quad(-Q(1, 2), Q(1, 2), 3)
    s = [[(1, w, w*w)[t] for t in r] for r in e]
    assert mm(s, adj(s)) == scale(eye(6), 6)
    zeros = []
    for i, j in choose(six, 2):
        diff = [(x-y) % 3 for x, y in zip(e[i], e[j])]
        assert Counter(diff) == {0: 2, 1: 2, 2: 2}
        for a, b in choose(six, 2):
            assert (diff[a] == diff[b]) == (minor(s, (i, j), (a, b)) == 0)
            if diff[a] == diff[b]:
                zeros.append(((i, j), (a, b)))
    assert len(zeros) == 45
    triples = [(a+(5,), b+(5,)) for a, b in W]
    triples += [(b+(5,), tuple(sorted(b+(i,)))) for i, (_, b) in enumerate(W)]

    def comp(a):
        return tuple(sorted(set(six)-set(a)))

    if mutate:
        a, b = triples[5]
        triples[5] = a, comp(b)
    odd(triples)
    for (a, b), (c, d) in choose(triples, 2):
        assert len(set(a) & set(c)) + len(set(b) & set(d)) == 3
    for a, b in triples:
        r = sub(s, a, b)
        assert mm(r, adj(r)) == scale(eye(3), 3)
    assert sum(minor(s, a, b) for a, b in triples) * Q(1, 6**3) == Q(5, 4)
    hist = Counter((score(zeros, p), score(triples, p)) for p in permutations(six))
    assert hist == {(1, 1): 360, (5, 0): 360}
    assert all(score(triples, p+(5,)) == score(W, p) for p in P)
    split = [(comp(a), comp(b)) if i and 5 in b else (a, b)
             for i, (a, b) in enumerate(triples)]
    split.append((split[0][0], split[0][1][:2]+(6,)))
    odd(split)
    assert len(split) == 11 and sum(bool(set(b) & {5, 6}) for _, b in split) == 2
    assert sum(minor(s, a, b) for a, b in split[:-1]) == 270
    assert max(k*(6-k) for k in range(1, 6)) == 9
    for p in P:
        for i in R:
            j, k = p.index(i), p[i]
            if i == k:
                assert ((i, 5), (i, 5)) in zeros
                break
            if (j+k-2*i) % 5 == 0:
                assert (tuple(sorted((i, j))), tuple(sorted((i, k)))) in zeros
                break
        else:
            raise AssertionError("missing centered step")
    assert Q(27, 25) < Q(5, 4)-Q(1, 648)


def harmonic():
    assert Counter(score(W, p) for p in P) == {0: 60, 1: 60}
    assert mm(D, D) == add(scale(N, 5), J, -1) and not any(flat(mm(D, J)))
    # Clear the denominator d^4. Both sides have degree at most 8 in r,
    # so nine distinct rational evaluations certify the polynomial identities.
    for r in range(9):
        d = 5+r*r
        v = add(add(scale(N, d-10), J, 2), D, 2*r*I)
        assert mm(v, adj(v)) == scale(N, d*d)
        assert all(minor(v, a, b) == 256*r*r for a, b in W)
        assert sum(minor(v, a, b) for a, b in W) == 1280*r*r
        assert 2560*r*d-8*r*1280*r*r == 2560*r*(5-3*r*r)
    t = Q(5, 3)
    assert 1280*t*Q(1, (5+t)**4) == Q(27, 25)
    x = pairs(STAR)
    assert dot(flat(x), flat(Z)) == Q(27, 25)
    assert mv(M, signed(STAR)) == flat(x)
    assert mm(x, INC) == mm(INC, [[norm(z) for z in row] for row in STAR])
    assert rank(INC) == len(Y[0]) == 5 and rank(M) == rank(INCIDENCE) == 42
    assert mm(T, T) == tr(T) == T and not any(flat(mm(T, INC)))
    h = mm(T, Z, T)
    assert h == tr(h) and rank(h) == 5
    # Eigenspace dimensions give the full characteristic polynomial.
    assert rank(add(h, eye(10), Q(1, 2))) == 9
    assert rank(add(h, eye(10), -Q(1, 3))) == 6


def parse(text):
    return [tuple(tuple(map(int, a)) for a in term.split(':')) for term in text.split()]


REPS = [
    "0:0 0:1 0:2 0:3 0:4",
    "0:0 0:1 0:2 01:34 02:34 03:34 04:34",
    "0:0 0:1 01:23 01:24 01:34 12:01 13:01 14:01",
    "0:0 0:1 01:23 12:01 02:23",
    "0:0 0:1 12:01 23:01 13:01",
    "0:0 01:12 01:13 23:01 14:04",
    "0:0 01:12 02:34 03:12 04:12",
    "0:0 01:12 02:34 03:12 04:34 13:03 13:04 24:01 24:02",
    "01:01 01:02 02:34 12:34 01:12",
    "01:01 01:02 02:34 23:12 03:34",
]
EXTRA = {
    4: "14:01 24:01 34:01",
    6: "01:34 02:12 03:34 04:34",
    8: "01:34 03:34 04:34 13:34 14:34",
    9: "01:12 12:34 13:34 23:01 23:02",
}


def classification():
    labels = [(j,) for j in R]+E
    mask = {a: word(a) for a in labels}
    bits = [mask[a]+(mask[b] << 5) for a, b in EVENTS]
    graph = [sum(1 << j for j, y in enumerate(bits) if (x & y).bit_count() % 2)
             for x in bits]

    def enumerate_all(clique, possible, excluded):
        if not possible and not excluded:
            yield clique
        while possible:
            bit = possible & -possible
            possible ^= bit
            nb = graph[bit.bit_length()-1]
            yield from enumerate_all(clique | bit, possible & nb, excluded & nb)
            excluded |= bit

    cliques = list(enumerate_all(0, (1 << 125)-1, 0))
    pool = set(cliques)
    assert len(cliques) == len(pool) == 17200
    images = [{a: tuple(sorted(p[i] for i in a)) for a in labels} for p in P]
    sizes = []
    special = {}
    for k, family in enumerate([parse(r) for r in REPS]+[W]):
        odd(family)
        if k not in (3, 5, 10):
            full = family+parse(EXTRA.get(k, ''))
            assert all(score(full, p) == 1 for p in P)
        orbit = set()
        for f, g in product(images, repeat=2):
            orbit.add(sum(1 << INDEX[f[a], g[b]] for a, b in family))
            orbit.add(sum(1 << INDEX[g[b], f[a]] for a, b in family))
        assert orbit <= pool
        pool -= orbit
        sizes.append(len(orbit))
        if k in (3, 5):
            special[k] = orbit
    assert not pool and sizes == [10, 100, 400, 1800, 400, 7200, 1200, 450, 600, 3600, 1440]
    plus, minus = parse("1:0 4:0 4:1 01:14"), parse("04:01 14:01 14:04")
    for p in P:
        assert 1-score(parse(REPS[5]), p) == score(plus, p)-score(minus, p)
    return special


# Sparse polynomials: monomials are sorted tuples of variable names.
# Uppercase denotes a conjugate variable; digit variables are real.
class Poly(dict):
    def __init__(self, terms):
        super().__init__((k, x) for k, x in terms.items() if x)

    def __add__(self, other):
        out = Counter(self)
        out.update(other if isinstance(other, Poly) else {(): other})
        return Poly(out)

    __radd__ = __add__

    def __neg__(self):
        return Poly({k: -x for k, x in self.items()})

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        if not isinstance(other, Poly):
            return Poly({k: x*other for k, x in self.items()})
        out = Counter()
        for k, x in self.items():
            for l, y in other.items():
                out[tuple(sorted(k+l))] += x*y
        return Poly(out)

    __rmul__ = __mul__

    def conjugate(self):
        return Poly({tuple(sorted(j.swapcase() for j in k)): x.conjugate()
                     for k, x in self.items()})


def variables(names):
    return [Poly({(c,): 1}) for c in names]


def orbit_identities():
    # Orbit 3: contraction, the two rank-one projected Gram determinants
    # and the inequality after clearing the positive denominator B.
    a, b, c, d = variables("abcd")
    z = [-b.conjugate(), a.conjugate()]
    assert not dot([a.conjugate(), b.conjugate()], z)
    assert dot([x.conjugate() for x in z], [c, d]) == a*d-b*c
    h, j, k = variables("012")
    assert (h-norm(c))*(h-norm(d))-norm(c*d) == h*(h-norm(c)-norm(d))
    assert j*(h-k)-h*(j-k) == k*(h-j)
    # Orbit 5: norm of the complementary bivector and completion of a square.
    a, b, d, e, g, h = variables("abdegh")
    u = norm(a)+norm(d)-norm(a*e-b*d)
    v = norm(b)+norm(h)-norm(a*h-b*g)
    lam = norm(d*h-e*g)-norm(e)
    rem = (1-norm(a)-norm(d)-norm(g))*(1-norm(b)-norm(e)-norm(h))
    rem -= norm(a.conjugate()*b+d.conjugate()*e+g.conjugate()*h)
    assert u+v-lam == 1-norm(g)-rem
    assert norm(d*h)-(1-norm(g))*lam == norm((1-norm(g))*e+d*h*g.conjugate())
    u, v, h, t = variables("0123")
    assert (u-t)*(u-t)-(u-v)*(u-t)+h-u*v == t*t-(u+v)*t+h


# Six directed edges: a code is an event, a tuple is a five-event slack.
BASES = {
    (2, 3): [
        1, 3, 4, 6, 9, 10, 11, 17, 20, 22, 24, 26,
        30, 39, 40, 47, 50, 57, 65, 75, 78, 82, 83, 85,
        86, 93, 97, 99, 101, 102, 103, 104, 108, 110, 111, 116,
        118, 120, 121, 123,
    ],
    (3, 106): [
        1, 10, 17, 18, 21, 22, 24, 30, 33, 40, 47, 60,
        65, 68, 70, 73, 75, 81, 82, 84, 85, 92, 93, 97,
        99, 101, 102, 103, 107, 108, 109, 110, 111, 116, 117, 118,
        120, 121, 123, 124,
    ],
    (106, 46): [
        3, 4, 5, 10, 21, 24, 25, 26, 37, 39, 40, 42,
        46, 47, 51, 70, 75, 81, 82, 83, 84, 85, 90, 94,
        97, 98, 100, 102, 103, 105, 107, 108, 110, 111, 117, 118,
        119, 121, 123, 124,
    ],
    (46, 38): [
        0, 2, 4, 10, 21, 22, 23, 37, 38, 42, 45, 46,
        50, 51, 59, 62, 70, 78, 81, 83, 84, 85, 89, 90,
        92, 96, 97, 98, 100, 102, 103, 105, 106, 107, 110, 111,
        114, 117, 121, 123,
    ],
    (38, 39): [
        0, 4, 7, 9, 10, 15, 16, 17, 21, 22, 23, 29,
        35, 38, 44, 45, 46, 50, 51, 53, 55, 61, 70, 72,
        74, 79, 84, 87, 89, 92, 97, 98, 111, 122, 123,
        (1, 19, 49, 110, 112), (5, 28, 58, 116, 118),
        (27, 28, 49, 107, 112), (1, 82, 83, 94, 112),
        (5, 82, 94, 96, 118),
    ],
    (39, 53): [
        0, 7, 10, 21, 22, 23, 39, 45, 46, 89, 92, 98,
        (1, 3, 88, 110, 120), (5, 6, 99, 116, 121),
        (5, 94, 97, 102, 107), (6, 27, 56, 107, 108),
        (6, 27, 57, 116, 119), (13, 51, 58, 102, 112),
        (14, 56, 58, 104, 114), (17, 19, 58, 108, 118),
        (19, 29, 74, 101, 102), (20, 39, 99, 120, 121),
        (29, 47, 48, 102, 117), (30, 52, 55, 103, 123),
        (31, 32, 47, 105, 110), (40, 68, 88, 120, 121),
        (47, 63, 87, 110, 114), (50, 69, 99, 120, 121),
        (67, 71, 72, 105, 120), (1, 11, 39, 94, 120),
        (1, 16, 19, 93, 110), (1, 82, 83, 94, 112),
        (5, 25, 38, 82, 121), (13, 43, 75, 91, 119),
        (13, 43, 84, 99, 120), (13, 47, 60, 73, 109),
        (14, 57, 58, 60, 116), (22, 47, 49, 60, 110),
        (30, 60, 75, 88, 110), (36, 40, 78, 79, 116),
    ],
}


# Reflector vectors, permutation values and active-column seed.
FRAMES = {
    (0, 0): (
        [[6, 2, 6, 9, 7], [7, 3, 6, 4, 9], [8, 7, 8, 5, 2]],
        '020110020020020121001010000112000011010021010010000011000000'
        '010111120111010021000101000202110101010010001010112211112110',
        [
            61928, -407710, 105930, -63309, 583750, 0, 302, 316222,
            -367357, 0, 302, 6982, -237041, 0, 184280, 55572,
            -119712, 0, -281611, 0, -133503, 88835, -33069, 0,
            -23616, 25785, 237041, -103204, 0, -417539, 0, -250474,
            290491, 646003, -106232, -178464, 0, 258430, -139010, 0,
            -407063, 609408, -151211, 760741, -184259, -368842, -129902, -515481,
            0, 193928, 202134, 202134, -211587, 0, -160664, 153380,
            237041, -112027, 5795, 176295, -309272, 9453,
        ],
    ),
    (1, 1): (
        [[8, 1, 2, 1, 4], [7, 6, 2, 6, 5], [9, 7, 9, 1, 5]],
        '111201010100010010000011111201010100010010000011010100010100'
        '000000101011010010010010000000101000000011000011101011101000',
        [
            -59121, -634631, 44924, -43152, 182965, 236469, 62109, 33652,
            88324, -5457, -98747, 70409, 122256, 59121, 728278, -27474,
            43152, -191222, -151632, -94491, -62371, -61471, 5457, -79737,
            -55477, -112133, 625438, -27474, 43152, -191222, -719085, 10023,
            -43152, 199479, 113268, 127510, -180655, -100402, -46431, 19578,
            189881, -19909, -217383, -148557, -59149, 4535, 132546, 180939,
            33652, 22828, -45881, -100402, 113268, 127510, 19323, -46686,
            -31186, 4078, 114626, -104061, 5457, 19527, -55477, -57968,
            -5457, 158957, 40546, 47845, -260842, 90871, -61673, 34565,
            -74198, 117848,
        ],
    ),
    (1, 2): (
        [[8, 8, 3, 8, 4], [1, 7, 8, 9, 4], [7, 1, 1, 2, 3]],
        '121211111111010100011110010111000000010111010010010111010100'
        '010100110000000000111111101000101000101000101011101000001100',
        [
            -93895, 111966, 84784, -27447, 35168, -110576, -192267, 192267,
            109756, -141686, -109756, 104669, 35005, -77223, 139131, -139131,
            -48474, 17133, 45410, 65166, 320884, -320884, -96687, 109174,
            94195, -27447, -15279, -15279, -25034, -25034, 8660, -45410,
            25034, 13107, -91821, -145682, 91821, 87636, 42827, -60189,
            44740, 50323, -7219, -7219, 65836, -65166, 7219, -13107,
            -9882, 47603, -17133, 54820, 23188, -102423, -47603, 52100,
            -13107, 7219, 21898, -54820, 13107, 25034,
        ],
    ),
    (2, 2): (
        [[1, 3, 4, 5, 9], [3, 6, 5, 9, 3], [2, 4, 1, 6, 7]],
        '002110001100100001100012220112120201001100211101100001001100'
        '103110101000001122100001321112220000011121100012200002101000',
        [
            3905053, -1097042, -1097042, -894639, -346787, 0, 538801, 303741,
            -920231, 254493, -341863, 234317, 558241, -1097042, -1710969, 355838,
            348023, 361990, 341377, -304491, 303748, 304484, -304491, 361990,
            303748, 341377, -920231, -341863, 303741, 254493, 0, 0,
            -341377, 304491, -303741, 341863, 355838, 348023, 0, -894639,
            538801, -346787, 0, 346787, -348023, 0, 304484, 558241,
            234317, -1097042, 0, 0, -348023, 346787, 341863, -303741,
            304491, -341377,
        ],
    ),
}


def root_tests(weighted):
    def image(p, a):
        return sum(1 << p[i] for i in R if (a >> i) & 1)

    for data in (weighted, [(tuple(p.index(j) for j in R), w) for p, w in weighted]):
        rev = [(tuple(p.index(j) for j in R), w) for p, w in data]

        @cache
        def cut(side, a, l, s):
            return sum(w for p, w in (rev if side else data) if image(p, s) & a == l)

        def bound(a, b, l, k):
            return min(min(cut(1, a, l, r) for r in range(32) if r & b == k),
                       min(cut(0, b, k, r) for r in range(32) if r & a == l))

        count = 0
        for x, y in product(E, repeat=2):
            a, b = word(x), word(y)
            mass = sum(w for p, w in data if image(p, a) == b)
            for i in x:
                u, v = [bound(a, b, 1 << i, 1 << j) for j in y]
                assert min(u, v, mass) >= 0
                # Square the radical inequality again only if mass-u-v is positive.
                assert mass <= u+v or (mass-u-v)**2 <= 4*u*v
                count += 1
        assert count == 200
        if data is weighted:
            assert sum(w for p, w in data if image(p, 7) == 7) == 2
            assert [bound(7, 7, 3, k) for k in (3, 5, 6)] == [0, 0, 0]


def polygon(orbits):
    a = (5-I, 5+I, -1+3*I, -1-3*I, -3)
    b = (3-I, 3+I, -1-I, -1+I, 0)
    for s, c in ((a, Q(4, 3)), (b, 1)):
        assert all(norm(z-c) == norm(s[0]-c) for z in s[:4])
        assert norm(s[4]-c) != norm(s[0]-c)
    z = [prod(a[i]+b[p[i]] for i in R) for p in P]
    mirror = (1, 0, 3, 2, 4)
    flip = [P.index(tuple(mirror[p[mirror[i]]] for i in R)) for p in P]
    assert all(z[flip[j]] == v.conjugate() for j, v in enumerate(z))
    cycle = [4, 2, 3, 106, 46, 38, 39, 53, 48, 96, 18]
    edges = set(zip(cycle, cycle[1:]+cycle[:1]))
    assert edges == set(BASES) | {(flip[j], flip[i]) for i, j in BASES}
    assert (z[39], z[53]) == (256-192*I, 256+192*I)
    report = []
    for i, j in sorted(edges):
        h = [((v-z[i])*(z[j]-z[i]).conjugate()).imag for v in z]
        assert min(h) == 0 and {k for k, v in enumerate(h) if not v} == {i, j}
        if (i, j) not in BASES:
            continue
        counts = Counter()
        types = []
        cols = []
        for code in BASES[i, j]:
            if isinstance(code, int):
                cols.append(INCIDENCE[code])
            else:
                assert len(set(code)) == len(code) == 5
                mask = sum(1 << k for k in code)
                which, = [t for t in orbits if mask in orbits[t]]
                counts[which] += 1
                types.append(which)
                cols.append([1-sum(INCIDENCE[k][p] for k in code) for p in range(120)])
        assert len(cols) == 40 and all(col[i] == col[j] == 0 for col in cols)
        c = solve(tr(cols), h)
        assert min(c) > 0
        if (i, j) == (39, 53):
            # Integer expansion of the right edge in the appendix.
            assert types == [3]*17 + [5]*11
            weights = [2534, 16, 126, 81, 32, 312, 128, 55, 296, 726, 114, 530,
                       312, 312, 56, 34, 2, 42, 6, 380, 16, 586, 66, 10, 48,
                       508, 104, 306, 8, 96, 16, 50, 12, 4, 2, 66, 28, 38, 42, 36]
            assert all(x*13 == 384*8*w for x, w in zip(c, weights, strict=True))
            assert mv(tr(cols), weights) == [Q(13*(256-v.real), 8) for v in z]
        report.append((i, j, counts[3], counts[5], min(c)))
    ids = (8, 12, 23, 30, 38, 48, 56, 74, 78, 107)
    w = (1, -1, 2, 1, 1, 1, -1, 1, 1, 2)
    weighted = [(P[k], t) for k, t in zip(ids, w)]
    assert sum(w) == 8 and dot(w, [z[i] for i in ids]) == 8*320
    assert max(v.real for v in z) == 256
    for k in range(6):
        for v in product(choose(R, k), repeat=2):
            assert sum(t for p, t in weighted if event(v, p)) >= 0
    root_tests(weighted)
    # After clearing the common denominator, enumerate all possible exchanges.
    hi = max(prod((a[i]+1)*(5+b[p[i]]) if mask >> i & 1 else 6*(a[i]+b[p[i]])
                  for i in R).real for p in P for mask in range(1, 32))
    assert Q(hi, 6**5) == Q(760, 3) < 256
    return report


def reflect(v):
    return add(eye(len(v)), [[x*y for y in v] for x in v], -Q(2, dot(v, v)))


def cayley(k):
    assert adj(k) == scale(k, -1)
    # Gauss-Jordan over the Gaussian rationals.
    a = [r+s for r, s in zip(add(N, k), N)]
    for i in R:
        r = reciprocal(a[i][i])
        a[i] = [x*r for x in a[i]]
        for j in R:
            if j != i:
                a[j] = [x-a[j][i]*y for x, y in zip(a[j], a[i])]
    assert [row[:5] for row in a] == N
    return add(scale([row[5:] for row in a], 2), N, -1)


def support(v):
    assert all(flat(v))
    x = pairs(v)
    assert all(flat(x))
    return x


def cyclic():
    seeds = [[31, 1, -9, 31, -19, -29, -4, 1, -4, 1],
             [-4, -4, -19, -9, 1, 1, 41, -29, 26, -4]]
    c = [[0]*10 for _ in E]
    for h in R:
        for d in (1, 2):
            for (i, j), z in zip(E, seeds[d-1]):
                r = tuple(sorted((h, (h+d) % 5)))
                s = tuple(sorted(((i+h) % 5, (j+h) % 5)))
                c[E.index(r)][E.index(s)] = Q(z, 90)
    return c


def face(c, level, count, y, seed=None):
    costs = mv(tr(M), flat(c))
    active = [j for j, x in enumerate(costs) if x == level]
    assert min(costs) == level and len(active) == count
    k = sub(M, range(100), active)
    f = null(k)
    assert len(f[0]) == count-41
    b = mm(inverse(add(mm(tr(k), k), mm(f, tr(f)))), tr(k))
    bk, kb = mm(b, k), mm(k, b)
    assert bk == tr(bk) and kb == tr(kb)
    assert mm(kb, k) == k and mm(bk, b) == b
    shift = [0]*count
    if seed is not None:
        shift = [Q(x, 10**7) for x in mv(add(eye(count), bk, -1), seed)]
        assert not any(mv(k, shift))
    assert rank(mm(T, c, T)) == len(y[0])
    g = mm(y, inverse(mm(tr(y), c, y)), tr(y))
    gram = mm(tr(y), y)
    assert mm(tr(y), c, g, y) == gram
    gy = mm(g, y)

    def check(x, margin, gap):
        assert level-dot(flat(c), flat(x)) == gap > 0
        base = mv(b, flat(x))
        if seed is not None:
            assert min(base) < 0
        for j, q in enumerate(base):
            r = mm(tr(y), square(b[j]), gy)
            positive(add(scale(gram, q+shift[j]-margin), add(r, tr(r)), Q(gap, 2)))
        return len(base)
    return check


def repairs():
    k = scale(D, -Q(10, 11)*I)
    v = cayley(k)
    assert v == scale(add(add(scale(N, -379), J, 200), D, 220*I), Q(1, 621))
    for i, t in enumerate([Q(1, 10), -Q(1, 20), Q(1, 30)]):
        k[i][i+1] -= t
        k[i+1][i] += t
    x = support(cayley(k))
    assert x != tr(x)
    s = [[(0, 1, 0, 0, -1)[(i-j) % 5] for j in R] for i in R]
    o = cayley(scale(s, Q(27, 14)))
    cert = face(scale(Z, -1), -1, 60, Y)
    a, b = Q(6161019119, 148718980881), Q(12248863020999135511, 302494865923190024489)
    assert min(a, b) > Q(1, 25)
    count = cert(support(v), Q(1, 1000), a)
    count += cert(x, Q(1, 10000), b)
    cert = face(cyclic(), -1, 42, Y)
    count += cert(support(o), Q(1, 5000), Q(102442735, 23256759243362))
    assert count == 162


def frame(p):
    # Defer normalization of the eigenvectors until after squaring.
    a = eye(5)
    for i in range(0, 2*p, 2):
        a[i][i:i+2] = [1, 1]
        a[i+1][i:i+2] = [I, -I]
    return a, [2 if i < 2*p else 1 for i in R]


def frames():
    expected = {(0, 0): (62, Q(63510695, 4105968689761)),
                (1, 1): (74, Q(542634272, 194730901875)),
                (1, 2): (62, Q(328081631, 2146764153856)),
                (2, 2): (58, Q(759293, 31324170240))}
    assert FRAMES.keys() == expected.keys()
    for (p, q), (vectors, digits, seed) in FRAMES.items():
        o = mm(*(reflect(v) for v in vectors))
        assert mm(tr(o), o) == N and det(o) == -1
        a, l = frame(p)
        b, r = frame(q)
        u = mm(adj(a), o, b)
        assert all(flat(u))
        assert mm(u, [[Q(int(i == j), r[i]) for j in R] for i in R], adj(u)) == [
            [int(i == j)*l[i] for j in R] for i in R]
        x = [[Q(minor(u, i, j), prod(l[k] for k in i)*prod(r[k] for k in j))
              for j in E] for i in E]
        assert all(flat(x))
        c = square(solve(tr(M), list(map(int, digits)), unique=False))
        if p == q == 1:
            swap = square(tr(M)[P.index((1, 0, 2, 3, 4))])
            y = null(tr(INC)+add(eye(10), swap, -1))
            assert len(y[0]) == 3 and mm(swap, y) == y
        else:
            y = Y
        n, gap = expected[p, q]
        check = face(c, 0, n, y, seed)
        assert check(x, Q(1, 10**6), gap) == n


def controls():
    # Use the basis 1, alpha with alpha the positive square root of five.
    # The two cosine sums at a primitive fifth root satisfy t^2+t-1 = 0.
    f = [0]*120
    g = [0]*120
    for s in range(1, 5):
        for b in R:
            i = P.index(tuple((s*j+b) % 5 for j in R))
            f[i], g[i] = 5, -D[s][0]
    assert sum(f) == 100 and sum(g) == 0 and sum(map(bool, f)) == 20
    for ((i, j), (k, l)), a, b in zip(EVENTS, mv(M, f), mv(M, g)):
        t = D[(i-j)*(k-l) % 5][0]
        assert t == D[i][j]*D[k][l] and t*t == 1
        assert (a, b) == (10, -2*t)
    c = scale(add(add(J, N, -1), D, Quad(0, 1, 3)), Q(1, 4))
    w = [0 if any(p[i] == i for i in R) else
         2 if any(p[p[i]] == i for i in R) else 1 for p in P]
    assert sum(w) == 64 and Counter(w) == {0: 76, 1: 24, 2: 20}
    assert mv(M, w) == flat(scale(pairs(c), 64))
    h = reflect([1]*5)
    assert sum(1-norm(h[i][i]) for i in R) == Q(16, 5)
    assert all(minor(h, a, b) == 0 for a, b in product(E, repeat=2)
               if not set(a) & set(b))
    assert max(sum(p[i] != i for i in R) for p in P
               if all({p[i], p[j]} & {i, j} for i, j in E)) == 3
    return h


def realify(f):
    return [x.real for x in f]+[x.imag for x in f]+[1]


def competitor(tail, b, p, factor=1):
    x, y, *rest = [b[i] for i in p]
    c = factor*prod(r+s for r, s in zip(tail, rest, strict=True))
    return [c*t for t in (x*y, x, y, 1)]


def fixed_spectrum(h):
    a = (0, 1, -1, 2, I)
    price = {
        1: ([0]*5, [-14, -6, -8, -8, 0]),
        2: ([9, 13, 8, 0, 8, 9, 0, 5, 2, -6], [6, 4, 7, 0, 0, 6, 0, 0, 0, 0]),
        3: ([-10, -12, -6, -4, -4, -3, -6, -4, -6, 0], [-6, -6, 2, -8, -6, 0, 0, 0, 0, 0]),
        4: ([6, 6, -2, 0, 0], [0]*5)}
    values = [0]*120
    target = 0
    for k, (re, im) in price.items():
        for cols, r, t in zip(choose(R, k), re, im, strict=True):
            for rows in choose(R, k):
                z = prod(a[i] for i in R if i not in rows)
                cost = r*z.real+t*z.imag
                target += cost*minor(STAR, rows, cols)
                for j, p in enumerate(P):
                    if event((rows, cols), p):
                        values[j] += cost
    assert Counter(values) == {0: 52, 3: 4, 9: 4, 12: 48, 15: 4, 21: 4, 24: 4}
    assert target == -Q(24, 125)
    cols = [realify(competitor((1, 2, 1+I), a, p)) for p in P]
    for u, ids in [(STAR, [0, 13, 29, 42, 50, 62, 79, 86, 110]),
                   (h, [0, 5, 50, 62, 78, 86])]:
        assert u == tr(u)
        rhs = mv(tr(cols), signed(adj(u)))
        weights = solve(tr([cols[i] for i in ids]), rhs)
        assert min(weights) > 0 and sum(weights) == 1


def target_coefficients(v, tail, b, factor=1):
    n = len(v)
    assert mm(v, adj(v)) == eye(n)
    a = mm([[x*y for x, y in zip(r, b)] for r in v], adj(v))
    for j, x in enumerate(tail, 2):
        a[j][j] += x
    out = []
    for drop in ((), (1,), (0,), (0, 1)):
        keep = [i for i in range(n) if i not in drop]
        out.append(factor*det(sub(a, keep, keep)))
    return out


def sos(f, base):
    codes = [7, 27, 29, 31, 33, 70, 71, 77, 95, 99, 107, 114, 120, 123, 129,
             130, 139, 174, 178, 180, 185, 200, 222, 231, 235]
    forms = [(1, 0), (0, 1)]+[(1, x+I*y) for x, y in product((-1, 0, 1), repeat=2)
                              if x or y]
    assert {0, 1} <= {c % 10 for c in codes}
    cols = []
    for code in codes:
        p, j = divmod(code, 10)
        l = forms[j]
        poly = Counter()
        for r, s, i, k in product(range(2), repeat=4):
            poly[r+i, s, k] += l[r]*l[s].conjugate()*(base[p][2*i+k]-f[2*i+k])
        cols.append(realify([poly[t] for t in product(range(3), range(2), range(2))]))
    assert len(cols) == len(cols[0]) == 25
    w = solve(tr(cols), [0]*24+[1])
    assert min(w) > Q(1, 10000) and sum(w) == 1


def two_free():
    o = scale([[1, 4, 4, 4], [-4, 1, 4, -4], [-4, -4, 1, 4], [-4, 4, -4, 1]], Q(1, 7))
    v = mm(reflect([1, 2, 3, 5, 2000]), [r+[0] for r in o]+[N[4]])
    support(v)
    tail = (1+Q(1, 6)*I, (4+I)*Q(1, 60))
    b = (-3-4*I, 0, 1, 2)
    price = [188+94*I, 6+5*I, 14+9*I, 11+10*I]
    assert det(square(price, 2))
    costs, base = [[] for _ in R], []
    # Assign four core positions to eight labels, four of them spectators.
    for p in permutations(range(8), 4):
        out = [k for k in range(4) if k not in p]
        c = prod((2+b[k])*reciprocal(3+I) for k in out)
        cols = tuple(b[k] if k < 4 else 1+I for k in p)
        f = competitor(tail, cols, range(4), c)
        costs[len(out)].append(dot(price, f).real)
        if not out:
            base.append(f)
    assert base == [competitor(tail, b, p) for p in permutations(range(4))]
    assert rank([realify(r) for r in base]) == 9
    mins = list(map(min, costs))
    assert mins == [Q(1297, 40), Q(3691, 100), Q(95987, 1500),
                    Q(563737, 5000), Q(18939531, 12500)]
    f = target_coefficients(o, tail, b)
    g = target_coefficients(v, tail+(2,), b+(1+I,), reciprocal(3+I))
    assert dot(price, f).real == Q(5595503, 172872) < min(mins)
    assert dot(price, g).real == Q(63985304971449890909, 1975718525947813080) < min(mins)
    sos(f, base)
    sos(g, base)


def polynomial_controls():
    b = (0, 1, I)
    assert [prod(i+b[(i+j) % 3] for i in range(3)) for j in range(3)] == [0, 2+2*I, 3*I]
    for m in range(1, 14):
        r = 1+Q(1, m)
        for k in range(m+1):
            f = comb(m, k)*factorial(k)*factorial(m-k)
            mass = Q(f, factorial(m+1))
            first = Q(f*(k+1), factorial(m+2))
            assert mass == Q(1, m+1)
            assert mass-r*(2*first-mass) == Q(1-r*Q(2*k-m, m+2), m+1) > 0
    pauli = [[[0, 1], [1, 0]], [[0, -I], [I, 0]], [[1, 0], [0, -1]]]
    for j, r, t in product(range(3), (-1, 1), (-1, 1)):
        a = scale(pauli[j], r)
        k = scale(add(a, pauli[(j+1) % 3], t*I), 2)
        assert any(flat(k)) and det(k) == 0 and add(k, adj(k)) == scale(a, 4)
        h = add(scale(eye(2), Q(1, 2)), a, -Q(1, 3))
        assert det(h) == Q(1, 6)*Q(5, 6) and h[0][0]+h[1][1] == 1


def splittings():
    x, y, z, t, a, b = variables("012345")
    cross, split = Poly({}), Poly({})
    for i, j in product((-1, 1), repeat=2):
        u, v = a*(i*I), b*(j*I)
        cross += (x+u+v)*(y-u)*(z-v)*(i*j)
        split += (x+u)*(y-u)*(z+v)*(t-v)*(i*j)
    assert cross == a*b*(y+z-x)*4
    assert split == a*b*(x-y)*(z-t)*(-4)
    # Compare the sign average with the actual determinant coefficientwise
    # for all relative placements of four split centers.
    radii = variables("0123")
    left, right = (5, 5, 3, 3, -4), (2, 2, 0, 0, -2)
    assert min(abs(i+j) for i, j in product(left, right)) == 1
    for p in P:
        edges = [(0, 1), (2, 3), p[:2], p[2:4]]
        matched = {str(i) for i, a in enumerate(edges)
                   if sum(set(a) == set(b) for b in edges) == 2}
        sums = [Poly({(): left[i]+right[p.index(i)]}) for i in R]
        skew = [[sums[i] if i == j else Poly({}) for j in R] for i in R]
        for r, (u, v) in zip(radii, edges):
            skew[u][v] -= r
            skew[v][u] += r
            sums[u] += r*I
            sums[v] -= r*I
        avg = Poly({k: c.real for k, c in prod(sums).items()
                    if all(k.count(j) % 2 == 0 for j in set(k)-matched)})
        for k in det(skew)-avg:
            assert len(k) >= 4 and len(set(k)-matched) >= 2
    for n in range(2, 11):
        g = Q(1, 5)
        c = factorial(n)*(4*n)**n*(2*n)**3
        tau = Q(g**(n+1), 16*(n+1)*c)
        theta = Q(32*(n+1)*c*tau**2, g**(n+2))
        assert theta < 1 and c*(tau**2+theta) < Q(g**n, 2)
        assert (3*c+Q(c*c, g**n))*tau**2 < g**n


def main():
    if sys.argv[1:] not in ([], ["--mutate"]):
        raise SystemExit(2)
    tao(bool(sys.argv[1:]))
    clifford()
    harmonic()
    orbit_identities()
    report = polygon(classification())
    assert report == [(2, 3, 0, 0, 39168), (3, 106, 0, 0, 5120), (38, 39, 3, 2, 3072),
                      (39, 53, 17, 11, Q(6144, 13)), (46, 38, 0, 0, 13824),
                      (106, 46, 0, 0, 5120)]
    repairs()
    frames()
    fixed_spectrum(controls())
    two_free()
    polynomial_controls()
    splittings()
    print("Clifford and Tao: parity, reflections, W =", Q(27, 25),
          "; 720 incidences, T =", Q(5, 4))
    print("Classification: 17200 maximal families, 11 orbits; 6 positive bases, 11 edges")
    print("Signed table: 320 > 256; exchange maximum", Q(760, 3), "; root splits checked")
    print("Harmonic rank 5; 162 strict forms; 4 frame certificates; fixed price", -Q(24, 125))
    print("Two positive 25-column systems; polynomial and conjugate-splitting checks passed")


if __name__ == "__main__":
    main()
