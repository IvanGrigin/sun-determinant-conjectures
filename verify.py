"""Exact checks for PROOFS.md (four determinant conjectures of Z.-W. Sun)."""
from math import comb, gcd

def bareiss(M):
    M = [r[:] for r in M]; n = len(M); prev = 1; sign = 1
    for k in range(n - 1):
        if M[k][k] == 0:
            piv = next((i for i in range(k + 1, n) if M[i][k]), None)
            if piv is None:
                return 0
            M[k], M[piv] = M[piv], M[k]; sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                M[i][j] = (M[i][j] * M[k][k] - M[i][k] * M[k][j]) // prev
        prev = M[k][k]
    return sign * M[-1][-1]

phi = lambda n: sum(1 for k in range(1, n + 1) if gcd(k, n) == 1)
def factor(n):
    out, p = {}, 2
    while p * p <= n:
        while n % p == 0:
            out[p] = out.get(p, 0) + 1; n //= p
        p += 1
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out
squarefree = lambda n: all(e == 1 for e in factor(n).values())

# ---- Theorem A: A225776, general r --------------------------------------------------
for r in range(2, 10):
    f = [sum(comb(k, j) ** r for j in range(k + 1)) for k in range(64)]
    assert all((f[m] - comb(2 * m, m)) % 4 == 0 for m in range(64))
    for n in range(0, 24):
        d = bareiss([[f[i + j] for j in range(n + 1)] for i in range(n + 1)])
        assert d % 2 ** (n + 1) == 2 ** n, (r, n)
# the Gram matrix of t_k for r = 2 is diag(1, 2, ..., 2)
def tpoly(k):                               # t_k as a polynomial in Y (list of coefficients)
    a, b = [2], [-2, 1]
    if k == 0:
        return [1]
    for _ in range(k - 1):
        c = [0] * (len(b) + 1)
        for i, x in enumerate(b):
            c[i + 1] += x; c[i] -= 2 * x
        for i, x in enumerate(a):
            c[i] -= x
        a, b = b, c
    return b
f2 = [comb(2 * m, m) for m in range(40)]
for j in range(9):
    for k in range(9):
        val = sum(x * y * f2[a + b] for a, x in enumerate(tpoly(j)) for b, y in enumerate(tpoly(k)))
        assert val == (0 if j != k else 1 if j == 0 else 2)
print('Theorem A: f_r(m) = C(2m,m) mod 4 and det = 2^n mod 2^(n+1) for 2 <= r <= 9, n < 24; Gram(t_k) = diag(1,2,...,2)')

# ---- Theorem B: A228884 ---------------------------------------------------------------
A228884 = [1, 1, 3, 20, 128, 2304, 10800, 606528, 3932160, 141087744, 1289945088]
def lam(n, j):
    g = gcd(j, n)
    return sum(d * phi(n // d) for d in range(1, g + 1) if g % d == 0)
for n in range(1, 61):
    prod = 1
    for j in range(n):
        prod *= lam(n, j)
    if n <= 26:
        assert prod == bareiss([[gcd(i - j, n) if i != j else n for j in range(n)] for i in range(n)]), n
    if n < len(A228884):
        assert prod == A228884[n]
    pillai = sum(gcd(k, n) for k in range(1, n + 1))
    assert prod > 0 and prod % (phi(n) ** phi(n) * pillai) == 0
    assert pillai == sum(phi(d) * (n // d) for d in range(1, n + 1) if n % d == 0)
    is_prime = len(factor(n)) == 1 and list(factor(n).values()) == [1]
    if n > 1 and not is_prime:                      # composite n: all prime divisors are < n
        assert all(q < n for q in factor(prod)), n
print('Theorem B: a(n) = product of eigenvalues (n <= 26 by determinant, n <= 60 by formula); divisibility and prime-factor bound')

# ---- Theorem C: A228885 ---------------------------------------------------------------
A228885 = [1, -1, -2, 0, 4, -4, -6, 0, 0, -16, -10, 0, 12, -36, -2048, 0, 16, 0, -18, 0, 27648, -100]
for n in range(1, 41):
    val = 0
    if squarefree(n):
        val = (-1) ** (n // 2)
        for k in range(1, n + 1):
            val *= phi(gcd(n, k))
        alt = (-1) ** (n // 2)
        for d in range(1, n + 1):
            if n % d == 0:
                alt *= phi(d) ** phi(n // d)
        assert alt == val
        assert (-1) ** (n * (n - 1) // 2) * val > 0
    if n <= 30:
        assert val == bareiss([[1 if gcd(i + j, n) == 1 else 0 for j in range(1, n + 1)] for i in range(1, n + 1)]), n
    if n <= len(A228885):
        assert val == A228885[n - 1]
print('Theorem C: a(n) = (-1)^floor(n/2) mu(n)^2 prod phi(gcd(n,k)) for n <= 30 by determinant; sign for squarefree n <= 40')

# ---- Theorem D: A360278 ---------------------------------------------------------------
def seq(a0, a1, A, sgn, N):
    v = [a0, a1]
    while len(v) < N:
        v.append(A * v[-1] + sgn * v[-2])
    return v
for A in range(1, 6):
    v1 = seq(2, A, A, +1, 60); v2 = seq(2, A, A, -1, 60); u2 = seq(0, 1, A, -1, 60)
    for n in range(1, 13):
        I = lambda j, k: 1 if j == k else 0
        d1 = bareiss([[v1[j + k] + I(j, k) for k in range(1, n + 1)] for j in range(1, n + 1)])
        assert A * A * d1 == v1[n + 1] ** 2 - (A * A + 4) * (n % 2), (A, n)
        d2 = bareiss([[v2[j + k] + I(j, k) for k in range(1, n + 1)] for j in range(1, n + 1)])
        assert d2 == u2[n + 1] ** 2 - n * n, (A, n)
F = seq(0, 1, 1, +1, 60)
for n in range(1, 16):
    d3 = bareiss([[F[j + k] + (1 if j == k else 0) for k in range(1, n + 1)] for j in range(1, n + 1)])
    assert d3 == F[n + 1] ** 2 + (n % 2)
print('Theorem D: Conjectures 1-3 of A360278 for A = 1..5, n <= 12 (and n <= 15 for Fibonacci)')
