# Four determinant conjectures of Zhi-Wei Sun (OEIS A225776, A228884, A228885, A360278)

**Status (27 November 2026).** The proofs below were found and written by Claude (Anthropic, model Claude Fable 5.2) in a research session run by Ivan Grigin. Two other Claude instances (Claude Opus 5.5) re-derived every statement independently and then formalised all four theorems in Lean 4 with Mathlib; the Lean files in [lean/](lean) compile without `sorry` and use only the standard axioms. Positivity in Theorem A (Step 5) was added on 28 November 2026: found by Claude Fable 5.2, re-derived by one Claude Opus 5.5 instance and formalised in Lean by another. There has been no external peer review. In the OEIS these statements are recorded as conjectures of Zhi-Wei Sun (2013, 2023) and of R. Oudra (2025) without a resolution note; no further literature search was made, and Theorems B, C and D are short enough that they may well have been noticed before.

## A. Hankel determinants of power sums of binomial coefficients (A225776)

For r ≥ 2 let f_r(k) = Σ_j C(k,j)^r and a(r, n) = det[f_r(i+j)]_{0≤i,j≤n}. Sun conjectured that a(r, n)/2^n is a positive odd integer for all r > 1 and n ≥ 0. For r = 3 (Franel numbers) Zhu and Sun (2018) proved the stronger statement that a(3, n)/6^n is a positive odd integer.

**Theorem A.** For all r ≥ 2 and n ≥ 0, a(r, n) > 0 and a(r, n) ≡ 2^n (mod 2^(n+1)); that is, a(r, n)/2^n is a positive odd integer, as Sun conjectured. The congruence holds more generally for the Hankel determinants of any integer sequence f with f(m) ≡ C(2m, m) (mod 4) for all m.

The congruence is proved in Steps 1–4 and positivity in Step 5 (added on 28 November 2026).

*Proof.* **Step 1: f_r(m) ≡ C(2m, m) (mod 4).** Since f_2(m) = C(2m, m), compare termwise: if C(m,j) is even, both C(m,j)^r and C(m,j)² are divisible by 4. If it is odd, C(m,j)² ≡ 1 (mod 8), so C(m,j)^r − C(m,j)² ≡ 0 (mod 4) for even r and ≡ C(m,j) − 1 (mod 4) for odd r. The terms with C(m,j) ≡ 3 (mod 4) each contribute 2 (mod 4), and their number is even: the map j ↦ m − j preserves C(m,j), and its only possible fixed point j = m/2 has C(m, m/2) even for m ≥ 1.

**Step 2: a unimodular basis.** Define τ_0 = 2, τ_1 = Y − 2, τ_{k+1} = (Y − 2)τ_k − τ_{k−1}, and t_0 = 1, t_k = τ_k for k ≥ 1. Then t_k ∈ ℤ[Y] is monic of degree k and t_k(2 + x + 1/x) = x^k + x^(−k) for k ≥ 1. For an integer sequence f let Λ_f: ℤ[Y] → ℤ be the linear map with Λ_f(Y^m) = f(m). The Hankel matrix [f(i+j)] is the Gram matrix of 1, Y, …, Y^n for the form Λ_f(PQ), so its determinant equals det G_f, G_f = [Λ_f(t_j t_k)]_{j,k≤n}.

**Step 3: r = 2.** The constant term of (2 + x + 1/x)^m = (1 + x)^(2m)/x^m is C(2m, m), so Λ_{f_2}(P) is the constant term of P(2 + x + 1/x). Hence G_{f_2} = diag(1, 2, …, 2): the constant term of (x^j + x^(−j))(x^k + x^(−k)) is 2δ_{jk} for j, k ≥ 1.

**Step 4.** If f ≡ f_2 (mod 4), then G_f = Δ + 4M with Δ = diag(1, 2, …, 2) and M an integer matrix. Expanding the determinant over the sets S of rows taken from 4M,

```math
\det(\Delta + 4M) = \sum_{S} 4^{|S|}\,\det M_S \prod_{i\notin S}\Delta_{ii},
```

the term S = ∅ is 2^n and every other term is divisible by 4^|S|·2^(n−|S|) = 2^(n+|S|). This proves the congruence.

**Step 5: positivity.** For a ∈ ℤ^r put U_i(a) = Σ_{m∈ℤ} Π_{t=1}^{r} C(i, a_t + m), a finite sum (C(i, x) = 0 unless 0 ≤ x ≤ i). It depends only on the class of a modulo the diagonal ℤ·(1, …, 1). We claim

```math
f_r(i+j) = \sum_{[a]\,\in\,\mathbb{Z}^r/\mathbb{Z}(1,\dots,1)} U_i(a)\,U_j(a).
```

Indeed, by Vandermonde C(i+j, l) = Σ_x C(i, x)·C(j, l−x), so C(i+j, l)^r = Σ_{a∈ℤ^r} Π_t C(i, a_t)·C(j, l−a_t). Sum over l and write a = a⁰ + m·(1, …, 1) with a⁰ running over representatives of the classes:

```math
f_r(i+j) = \sum_{[a^0]}\ \sum_m \prod_t \binom{i}{a^0_t+m}\ \sum_l \prod_t \binom{j}{l-m-a^0_t}.
```

After the shift l′ = l − m the inner sum over l does not depend on m; by the symmetry C(j, x) = C(j, j−x) and the substitution m′ = j − l′ it equals U_j(a⁰). This proves the claim.

So the Hankel matrix H_n = [f_r(i+j)] equals BᵀB, where B has a row for every class [a] (finitely many are non-zero) and columns i = 0, …, n, with entries U_i(a). Hence H_n is positive semidefinite. Now take the rows a = (d, 0, …, 0), d = 0, …, n; these classes are distinct because r ≥ 2. Here U_i(d, 0, …, 0) = Σ_m C(i, d+m)·C(i, m)^(r−1), and a term is non-zero only if m ≥ 0 and d + m ≤ i: the value is 1 for d = i and 0 for d > i. This square block of B is unitriangular, so B is injective, H_n is positive definite and a(r, n) > 0. ∎

*Remark.* The identity says that f_r(k) is the k-th moment of the real random variable X = Π_t (1 + e^{iθ_t}) on the subtorus Σθ_t = 0, where X is real because its conjugate is e^{−iΣθ_t}·X. For r = 1 the statement fails: f_1(k) = 2^k and the determinants vanish for n ≥ 1.

## B. The determinant of [gcd(i − j, n)] (A228884)

Let a(n) = det[gcd(i−j, n)]_{1≤i,j≤n} (with gcd(0, n) = n). Sun conjectured: (i) a(n) is positive and divisible by φ(n)^φ(n)·Σ_{d|n} φ(d)·n/d; (ii) for composite n all prime divisors of a(n) are smaller than n.

**Theorem B.** Both (i) and (ii) hold. More precisely,

```math
a(n) = \prod_{j=0}^{n-1} \lambda_j, \qquad \lambda_j = \sum_{d\,\mid\,\gcd(j,n)} d\,\varphi(n/d),
```

and if n = Π p^e and gcd(j, n) = Π p^f, then λ_j = Π_p L(p, e, f) with L(p, e, f) = (f+1)·p^(e−1)(p−1) for f < e and L(p, e, e) = p^(e−1)((e+1)p − e).

*Proof.* The matrix is the circulant of c(k) = gcd(k, n), so a(n) is the product of the numbers λ_j = Σ_{k mod n} gcd(k, n)·ω^(jk), ω = e^(2πi/n). Writing gcd(k, n) = Σ_{d | gcd(k,n)} φ(d) and summing the geometric progressions gives λ_j = Σ_{d|n, (n/d)|j} φ(d)·n/d, which is the formula above after replacing d by n/d. All λ_j are positive integers, so a(n) > 0. For j coprime to n, λ_j = φ(n); there are φ(n) such j; and λ_0 = Σ_{d|n} d·φ(n/d). This proves (i). The sum defining λ_j is multiplicative over the primes of n, and for one prime Σ_{i=0}^{f} p^i·φ(p^(e−i)) is (f+1)p^(e−1)(p−1) if f < e, and e·p^(e−1)(p−1) + p^e if f = e.

For (ii) let n be composite and q a prime dividing some L(p, e, f). If q divides p, p − 1 or f + 1 ≤ e, then q < n. Otherwise q divides (e+1)p − e. If e = 1, then n = pm with m ≥ 2 and q ≤ 2p − 1 < n. If e ≥ 2, then (e+1)p − e ≤ p^e ≤ n, with equality in the first place only for p = e = 2, where the number is 4; so q < n. ∎

## C. The determinant of [gcd(i + j, n) = 1] (A228885)

Let a(n) be the determinant of the n × n matrix with (i, j)-entry 1 if i + j is coprime to n and 0 otherwise (1 ≤ i, j ≤ n). Sun conjectured (−1)^(n(n−1)/2)·a(n) > 0 for squarefree n; R. Oudra (2025) conjectured the formulas below.

**Theorem C.** For all n ≥ 1,

```math
a(n) = (-1)^{\lfloor n/2\rfloor}\,\mu(n)^2 \prod_{k=1}^{n}\varphi(\gcd(n,k)) = (-1)^{\lfloor n/2\rfloor}\,\mu(n)^2\prod_{d\mid n}\varphi(d)^{\varphi(n/d)} .
```

In particular a(n) = 0 unless n is squarefree, and then (−1)^(n(n−1)/2)·a(n) > 0.

*Proof.* Let g(k) = 1 if gcd(k, n) = 1 and 0 otherwise. The matrix [g(i + j)] is obtained from the circulant [g(i − j)] by the column permutation j ↦ −j (mod n), which has ⌊(n−1)/2⌋ transpositions. The eigenvalues of the circulant are the Ramanujan sums c_n(j) = μ(n/d)·φ(n)/φ(n/d), d = gcd(j, n) (Hölder). If n is not squarefree, c_n(1) = μ(n) = 0. If n is squarefree, c_n(j) = μ(n/d)·φ(d). The number of j with n/gcd(j, n) = m is φ(m), which is even for m > 2; so the sign of Π_j c_n(j) is μ(2)^[2|n] = (−1)^[2|n]. Hence the sign of a(n) is (−1)^(⌊(n−1)/2⌋ + [2|n]) = (−1)^⌊n/2⌋. Counting the k with gcd(n, k) = d gives the second product. Finally ⌊n/2⌋ ≡ n(n−1)/2 (mod 2) for odd n and for n ≡ 2 (mod 4), which are the squarefree cases. ∎

## D. The determinants det[v(j+k) + δ_{jk}] (A360278)

Sun (2023) stated three conjectures; d(j, k) below is 1 for j = k and 0 otherwise, and all matrices have indices 1 ≤ j, k ≤ n.

**Theorem D.** (1) If v(0) = 2, v(1) = A, v(m+1) = A·v(m) + v(m−1), then A²·det[v(j+k) + d(j,k)] = v(n+1)² − (A² + 4)(n mod 2). (2) If v(0) = 2, v(1) = A, v(m+1) = A·v(m) − v(m−1) and u(0) = 0, u(1) = 1, u(m+1) = A·u(m) − u(m−1), then det[v(j+k) + d(j,k)] = u(n+1)² − n². (3) det[F(j+k) + d(j,k)] = F(n+1)² + (n mod 2) for the Fibonacci numbers F.

*Proof.* All three are polynomial identities in A, so we may work with the roots α, β of the characteristic polynomial. For vectors a = (α^j)_j, b = (β^j)_j and scalars s, t, the matrix determinant lemma gives

```math
\det\bigl(I + s\,aa^{\mathsf T} + t\,bb^{\mathsf T}\bigr) = (1 + s\,a\!\cdot\!a)(1 + t\,b\!\cdot\!b) - st\,(a\!\cdot\!b)^2 .
```

(2) Here β = 1/α, s = t = 1, a·b = n and (1 + a·a)(1 + b·b) = (Σ_{j=0}^{n} α^(2j))(Σ_{j=0}^{n} α^(−2j)) = ((α^(n+1) − α^(−n−1))/(α − α^(−1)))² = u(n+1)².

(1) Here β = −1/α, α + β = A, s = t = 1, a·b = Σ(−1)^j = −(n mod 2), and as before (1 + a·a)(1 + b·b) = ((α^(n+1) − α^(−n−1))/A)², because α − α^(−1) = α + β = A. For even n, α^(n+1) − α^(−n−1) = α^(n+1) + β^(n+1) = v(n+1). For odd n it equals α^(n+1) − β^(n+1), whose square is v(n+1)² − 4(αβ)^(n+1) = v(n+1)² − 4; subtracting A²·(a·b)² = A² gives v(n+1)² − (A² + 4).

(3) Here α + β = 1, αβ = −1, F(m) = (α^m − β^m)/√5, s = 1/√5, t = −1/√5 and (a·b)² = n mod 2 =: ε. Using α² − 1 = α we get a·a = α^(2n+1) − α and b·b = β^(2n+1) − β, so the determinant is

```math
\Bigl(1 + \tfrac{\alpha^{2n+1}-\alpha}{\sqrt5}\Bigr)\Bigl(1 - \tfrac{\beta^{2n+1}-\beta}{\sqrt5}\Bigr) + \tfrac{\varepsilon}{5} = F(2n+1) - \tfrac{L(2n) - 2}{5} + \tfrac{\varepsilon}{5},
```

where L are the Lucas numbers: the linear terms give (α^(2n+1) − β^(2n+1))/√5 − (α − β)/√5 = F(2n+1) − 1, and the product is (α^(2n+1) − α)(β^(2n+1) − β) = (αβ)^(2n+1) − α^(2n+1)β − αβ^(2n+1) + αβ = α^(2n) + β^(2n) − 2 = L(2n) − 2. With 5F(2n+1) = L(2n) + L(2n+2) and 5F(n+1)² = L(2n+2) + 2(−1)^n this equals F(n+1)² + ε. ∎

## Checks

[verify.py](verify.py) (log: [run.log](run.log)), Python 3 standard library, exact integer arithmetic: `python3 verify.py`. Theorem A: the congruence f_r(m) ≡ C(2m,m) (mod 4) for m < 64 and the determinants for 2 ≤ r ≤ 9, n < 24; the Gram matrix of t_k for r = 2; and, in [positivity_check.py](positivity_check.py) (log: [positivity_check.log](positivity_check.log)), the identity of Step 5 for r = 2, …, 5 and i, j ≤ 4 (≤ 3 for r = 5), the unitriangular rows, and a(r, n) > 0 with a(r, n)/2^n odd for 2 ≤ r ≤ 8, n ≤ 8. Theorem B: the eigenvalue product against the determinant for n ≤ 26 and against the OEIS terms; the divisibility and the prime-factor bound for n ≤ 60. Theorem C: the formula against the determinant for n ≤ 30 and against the OEIS terms. Theorem D: all three identities for A = 1, …, 5 and n ≤ 12 (n ≤ 15 for Fibonacci).

## Lean

All four theorems are proved in Lean 4.36.0 with Mathlib (commit `fc4f59e`), from the definitions of the OEIS entries, without `sorry` and with the standard axioms only (`propext`, `Classical.choice`, `Quot.sound`). The comments in `A225776.lean` cite `PROOFS.md` and `POSITIVITY.md`; these are Steps 1–4 and Step 5 of Section A. Each file was compiled twice, by its author and independently in the same pinned environment (`lake env lean < file>`); a from-scratch `lake build` of this folder has not been run.

| Theorem | File | Main statements |
|---|---|---|
| A (A225776) | [lean/A225776.lean](lean/A225776.lean) | `oeis_A225776_full`: for r ≥ 2, det[f_r(i+j)] > 0, det ≡ 2^n (mod 2^(n+1)) and det = 2^n·(2t+1) with t ≥ 0; its parts `oeis_A225776_pos`, `oeis_A225776`; `hankel_modEq` (any f ≡ C(2m,m) mod 4) |
| B (A228884) | [lean/A228884.lean](lean/A228884.lean) | `a_pos`, `a_dvd`, `prime_dvd_lt` |
| C (A228885) | [lean/A228885.lean](lean/A228885.lean) | `formula`, `sign_pos` |
| D (A360278) | [lean/A360278.lean](lean/A360278.lean) | `conj1`, `conj2`, `conj3` |

Not formalised: the second form Π_{d|n} φ(d)^φ(n/d) of the product in Theorem C.

## Credits and references

The conjectures are due to Zhi-Wei Sun (A225776, A228884, A228885: 2013; A360278: 2023); the formulas of Theorem C were conjectured by Ridouane Oudra (2025). For r = 3 the statement of Theorem A, in the stronger form with 6^n, was proved by Bao-Xuan Zhu and Zhi-Wei Sun. For r ≥ 4 no proof of positivity was found in the literature in a short search; the moment argument of Step 5 is simple enough that positivity may have been known to specialists, so the new part of Theorem A is in the first place the congruence, and the fact that the conjecture is now proved in full for every r ≥ 2.

- B.-X. Zhu and Z.-W. Sun, [Hankel-type determinants for some combinatorial sequences](https://arxiv.org/abs/1609.06810), Int. J. Number Theory 14 (2018), 1265–1277.
- H. Wang and Z.-W. Sun, [Evaluations of some Toeplitz-type determinants](https://arxiv.org/abs/2206.12317), arXiv:2206.12317.
- OEIS Foundation, [A225776](https://oeis.org/A225776), [A228884](https://oeis.org/A228884), [A228885](https://oeis.org/A228885), [A360278](https://oeis.org/A360278).
