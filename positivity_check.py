# Fav 5.2, 28.11.2026. Check of the Gram identity behind positivity of the Hankel determinants
# of f_r(k) = sum_j C(k,j)^r (OEIS A225776 and Sun's general conjecture), exact integers.
#   f_r(i+j) = sum over classes [a] of Z^r modulo the diagonal of U_i(a) * U_j(a),
#   U_i(a) = sum_m prod_t C(i, a_t + m).
# Representatives: a in N^r with min(a) = 0.  Also: U_i(d,0,...,0) = [d = i] for d >= i,
# and det[f_r(i+j)]_{0<=i,j<=n} > 0, odd after division by 2^n.
from math import comb, prod
from itertools import product
from fractions import Fraction

def C(n, k): return comb(n, k) if 0 <= k <= n else 0
def f(r, k): return sum(comb(k, j) ** r for j in range(k + 1))
def U(i, a):
    return sum(prod(C(i, x + m) for x in a) for m in range(-max(a) - 1, i + 2))
def det(M):
    n = len(M); M = [[Fraction(x) for x in row] for row in M]; d = Fraction(1)
    for c in range(n):
        p = next((r for r in range(c, n) if M[r][c] != 0), None)
        if p is None: return 0
        if p != c: M[c], M[p] = M[p], M[c]; d = -d
        d *= M[c][c]
        for r in range(c + 1, n):
            q = M[r][c] / M[c][c]
            for k in range(c, n): M[r][k] -= q * M[c][k]
    assert d.denominator == 1
    return d.numerator

for r in (2, 3, 4, 5):
    N = 4 if r <= 4 else 3
    reps = [a for a in product(range(N + 1), repeat=r) if min(a) == 0]
    for i in range(N + 1):
        for j in range(N + 1):
            assert f(r, i + j) == sum(U(i, a) * U(j, a) for a in reps), (r, i, j)
    for i in range(N + 1):
        for d in range(i, N + 2):
            assert U(i, (d,) + (0,) * (r - 1)) == (1 if d == i else 0)
    print("r =", r, ": Gram identity and unitriangular rows OK for i, j <=", N)
for r in range(2, 9):
    for n in range(0, 9):
        D = det([[f(r, i + j) for j in range(n + 1)] for i in range(n + 1)])
        assert D > 0 and D % 2 ** n == 0 and (D >> n) % 2 == 1, (r, n)
print("det > 0 and det / 2^n odd for 2 <= r <= 8, 0 <= n <= 8")
