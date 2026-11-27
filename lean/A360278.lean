import Mathlib

/-!
# OEIS A360278: Sun's three determinant identities (Theorem D of `../README.md`)

All matrices are `n × n` over `ℤ` with indices `1 ≤ j, k ≤ n`; here they are indexed by
`Fin n` with `j ↦ j + 1`.  `δ_{jk}` is `1` for `j = k` and `0` otherwise.

* `conj1` (Sun's conjecture 1): for every integer `A` and `n ≥ 0`, with
  `v(0) = 2, v(1) = A, v(m+2) = A·v(m+1) + v(m)`,
  `A² · det[v(j+k) + δ_{jk}] = v(n+1)² − (A² + 4)·(n mod 2)`.
* `conj2` (Sun's conjecture 2): for every integer `A` and `n ≥ 0`, with
  `v(0) = 2, v(1) = A, v(m+2) = A·v(m+1) − v(m)` and
  `u(0) = 0, u(1) = 1, u(m+2) = A·u(m+1) − u(m)`,
  `det[v(j+k) + δ_{jk}] = u(n+1)² − n²`.
* `conj3` (Sun's conjecture 3): for the Fibonacci numbers `F` (`Nat.fib`) and `n ≥ 0`,
  `det[F(j+k) + δ_{jk}] = F(n+1)² + (n mod 2)`.

All three are proved in full (no hypotheses beyond the definitions).  Method: the integer
determinant is cast to `ℂ`, where `v(j+k) = αʲαᵏ + βʲβᵏ` (resp. `F(j+k) = (αʲαᵏ − βʲβᵏ)/s`,
`s² = 5`) for the two roots `α, β` of the characteristic polynomial; the rank-2 update is
reduced to a `2 × 2` determinant by `Matrix.det_one_add_mul_comm` (`det_rank2`), and the
resulting geometric sums are evaluated in closed form.
-/

namespace A360278

open Matrix Finset

/-- Sequence of conjecture 1. -/
def v1 (A : ℤ) : ℕ → ℤ
  | 0 => 2
  | 1 => A
  | (m + 2) => A * v1 A (m + 1) + v1 A m

/-- Sequence `v` of conjecture 2. -/
def v2 (A : ℤ) : ℕ → ℤ
  | 0 => 2
  | 1 => A
  | (m + 2) => A * v2 A (m + 1) - v2 A m

/-- Sequence `u` of conjecture 2. -/
def u2 (A : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | (m + 2) => A * u2 A (m + 1) - u2 A m

/-- The matrix `[w(j+k) + δ_{jk}]_{1 ≤ j,k ≤ n}`, indexed by `Fin n` (`j ↦ j + 1`). -/
def M (n : ℕ) (w : ℕ → ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun j k => w ((j : ℕ) + 1 + ((k : ℕ) + 1)) + if j = k then 1 else 0

/-- Determinant of the identity plus a rank-2 matrix. -/
theorem det_rank2 {R : Type*} [CommRing R] (n : ℕ) (a b : ℕ → R) (s t : R) :
    (1 + Matrix.of fun j k : Fin n => s * (a j * a k) + t * (b j * b k)).det =
      (1 + s * ∑ j ∈ range n, a j * a j) * (1 + t * ∑ j ∈ range n, b j * b j) -
        s * t * (∑ j ∈ range n, a j * b j) ^ 2 := by
  let U : Matrix (Fin n) (Fin 2) R := Matrix.of fun j i => ![a j, b j] i
  let V : Matrix (Fin 2) (Fin n) R := Matrix.of fun i k => ![s * a k, t * b k] i
  have hUV : (Matrix.of fun j k : Fin n => s * (a j * a k) + t * (b j * b k)) = U * V := by
    ext j k; simp [U, V, Matrix.mul_apply, Fin.sum_univ_two]; ring
  rw [hUV, det_one_add_mul_comm, det_fin_two]
  simp [U, V, Matrix.mul_apply]
  simp only [Finset.sum_range, mul_assoc, ← Finset.mul_sum, mul_comm (b _) (a _)]
  ring

/-- Matrix entries cast to `ℂ` for a sequence with `w(m) = c·αᵐ + d·βᵐ`. -/
theorem cast_M (n : ℕ) (w : ℕ → ℤ) (α β c d : ℂ)
    (hw : ∀ m, (w m : ℂ) = c * α ^ m + d * β ^ m) :
    (Int.castRingHom ℂ).mapMatrix (M n w) =
      1 + Matrix.of fun j k : Fin n =>
        c * ((fun i : ℕ => α ^ (i + 1)) j * (fun i : ℕ => α ^ (i + 1)) k) +
          d * ((fun i : ℕ => β ^ (i + 1)) j * (fun i : ℕ => β ^ (i + 1)) k) := by
  ext j k
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, M, Matrix.of_apply, Matrix.add_apply,
    Matrix.one_apply, eq_intCast, Int.cast_add, hw]
  split_ifs <;> push_cast <;> ring

theorem geo {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    (x - 1) * ∑ j ∈ range n, x ^ (j + 1) = x ^ (n + 1) - x := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, mul_add, ih]; ring

theorem altsum {R : Type*} [CommRing R] (n : ℕ) :
    2 * ∑ j ∈ range n, (-1 : R) ^ (j + 1) = (-1) ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, mul_add, ih]; ring

theorem two_mod_two {R : Type*} [CommRing R] (n : ℕ) :
    2 * ((n % 2 : ℕ) : R) = 1 - (-1) ^ n := by
  rcases Nat.even_or_odd n with h | h
  · rw [Nat.even_iff.mp h, h.neg_one_pow]; simp
  · rw [Nat.odd_iff.mp h, h.neg_one_pow]; norm_num

theorem neg_one_pow_sq {R : Type*} [CommRing R] (n : ℕ) : ((-1 : R) ^ n) ^ 2 = 1 := by
  rw [← pow_mul, mul_comm, pow_mul]; simp

theorem sq_sum (x : ℂ) (n : ℕ) :
    ∑ j ∈ range n, x ^ (j + 1) * x ^ (j + 1) = ∑ j ∈ range n, (x ^ 2) ^ (j + 1) :=
  sum_congr rfl fun j _ => by ring

theorem mul_sum_eq (x y : ℂ) (n : ℕ) :
    ∑ j ∈ range n, x ^ (j + 1) * y ^ (j + 1) = ∑ j ∈ range n, (x * y) ^ (j + 1) :=
  sum_congr rfl fun j _ => by ring

theorem v1_succ_succ (A : ℤ) (m : ℕ) : v1 A (m + 1 + 1) = A * v1 A (m + 1) + v1 A m := rfl
theorem v2_succ_succ (A : ℤ) (m : ℕ) : v2 A (m + 1 + 1) = A * v2 A (m + 1) - v2 A m := rfl
theorem u2_succ_succ (A : ℤ) (m : ℕ) : u2 A (m + 1 + 1) = A * u2 A (m + 1) - u2 A m := rfl

/-- **Sun's conjecture 1.** -/
theorem conj1 (A : ℤ) (n : ℕ) :
    A ^ 2 * (M n (v1 A)).det = v1 A (n + 1) ^ 2 - (A ^ 2 + 4) * ((n % 2 : ℕ) : ℤ) := by
  obtain ⟨s, hs⟩ := IsAlgClosed.isSquare ((A : ℂ) ^ 2 + 4)
  set α : ℂ := (A + s) / 2
  set β : ℂ := (A - s) / 2
  have hA : α + β = A := by simp only [α, β]; ring
  have H1 : α * β = -1 := by simp only [α, β]; linear_combination (1 / 4 : ℂ) * hs
  have hα : α ^ 2 = A * α + 1 := by simp only [α]; linear_combination (-1 / 4 : ℂ) * hs
  have hβ : β ^ 2 = A * β + 1 := by simp only [β]; linear_combination (-1 / 4 : ℂ) * hs
  clear_value α β
  have hv : ∀ m, (v1 A m : ℂ) = 1 * α ^ m + 1 * β ^ m := by
    have key : ∀ m, (v1 A m : ℂ) = α ^ m + β ^ m ∧
        (v1 A (m + 1) : ℂ) = α ^ (m + 1) + β ^ (m + 1) := by
      intro m
      induction m with
      | zero => constructor <;> norm_num [v1, hA]
      | succ m ih =>
        refine ⟨ih.2, ?_⟩
        rw [v1_succ_succ]; push_cast; rw [ih.1, ih.2]
        linear_combination (-α ^ m) * hα - β ^ m * hβ
    intro m; simpa using (key m).1
  apply Int.cast_injective (α := ℂ)
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_sub, Int.cast_add, Int.cast_ofNat,
    Int.cast_natCast]
  rw [← eq_intCast (Int.castRingHom ℂ) (M n (v1 A)).det, RingHom.map_det,
    cast_M n (v1 A) α β 1 1 hv]
  have h2 := det_rank2 n (fun i => α ^ (i + 1)) (fun i => β ^ (i + 1)) 1 1
  beta_reduce at h2 ⊢
  rw [h2, hv]
  simp only [one_mul, sq_sum, mul_sum_eq, H1]
  set P := ∑ j ∈ range n, (α ^ 2) ^ (j + 1)
  set P' := ∑ j ∈ range n, (β ^ 2) ^ (j + 1)
  set Q := ∑ j ∈ range n, (-1 : ℂ) ^ (j + 1)
  set N : ℂ := ((n % 2 : ℕ) : ℂ)
  set σ : ℂ := (-1) ^ n
  have G1 : (α ^ 2 - 1) * P = (α ^ 2) ^ (n + 1) - α ^ 2 := geo _ n
  have G2 : (β ^ 2 - 1) * P' = (β ^ 2) ^ (n + 1) - β ^ 2 := geo _ n
  have HQ : 2 * Q = σ - 1 := altsum n
  have HN : 2 * N = 1 - σ := two_mod_two n
  have Hσ : σ ^ 2 = 1 := neg_one_pow_sq n
  have Hxy : α ^ (n + 1) * β ^ (n + 1) = -σ := by
    rw [← mul_pow, H1, pow_succ]; ring
  have W : (α ^ 2) ^ (n + 1) * (β ^ 2) ^ (n + 1) = 1 := by
    rw [← mul_pow, show α ^ 2 * β ^ 2 = (α * β) ^ 2 by ring, H1]; simp
  rw [← hA]
  have S1 : (α + β) * α * P = (α ^ 2) ^ (n + 1) - α ^ 2 := by linear_combination G1 + P * H1
  have S2 : (α + β) * β * P' = (β ^ 2) ^ (n + 1) - β ^ 2 := by linear_combination G2 + P' * H1
  have X : (α + β) * α * (1 + P) = (α ^ 2) ^ (n + 1) - 1 := by linear_combination S1 + H1
  have Y : (α + β) * β * (1 + P') = (β ^ 2) ^ (n + 1) - 1 := by linear_combination S2 + H1
  have Z : (α + β) ^ 2 * (1 + P) * (1 + P') * (α * β) =
      ((α ^ 2) ^ (n + 1) - 1) * ((β ^ 2) ^ (n + 1) - 1) := by
    linear_combination ((α + β) * β * (1 + P')) * X + ((α ^ 2) ^ (n + 1) - 1) * Y
  have T : (α + β) ^ 2 * (1 + P) * (1 + P') = (α ^ 2) ^ (n + 1) + (β ^ 2) ^ (n + 1) - 2 := by
    linear_combination -Z + ((α + β) ^ 2 * (1 + P) * (1 + P')) * H1 - W
  linear_combination T + (2 + (α + β) ^ 2 / 2) * HN - 2 * Hxy - (α + β) ^ 2 / 4 * Hσ -
    (α + β) ^ 2 / 4 * (2 * Q + σ - 1) * HQ

/-- If `x * y = 1`, then `∑_{i ≤ n} yⁱ = yⁿ ∑_{i ≤ n} xⁱ`. -/
theorem reflect (x y : ℂ) (h : x * y = 1) (n : ℕ) :
    ∑ i ∈ range (n + 1), y ^ i = y ^ n * ∑ i ∈ range (n + 1), x ^ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, sum_range_succ' (fun i => x ^ i) (n + 1)]
    have : ∑ i ∈ range (n + 1), x ^ (i + 1) = x * ∑ i ∈ range (n + 1), x ^ i := by
      rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
    rw [this]
    linear_combination (-(y ^ n * ∑ i ∈ range (n + 1), x ^ i)) * h

/-- **Sun's conjecture 2.** -/
theorem conj2 (A : ℤ) (n : ℕ) :
    (M n (v2 A)).det = u2 A (n + 1) ^ 2 - (n : ℤ) ^ 2 := by
  obtain ⟨s, hs⟩ := IsAlgClosed.isSquare ((A : ℂ) ^ 2 - 4)
  set α : ℂ := (A + s) / 2
  set β : ℂ := (A - s) / 2
  have hA : (A : ℂ) = α + β := by simp only [α, β]; ring
  have H : α * β = 1 := by simp only [α, β]; linear_combination (1 / 4 : ℂ) * hs
  clear_value α β
  have hv : ∀ m, (v2 A m : ℂ) = 1 * α ^ m + 1 * β ^ m := by
    have key : ∀ m, (v2 A m : ℂ) = α ^ m + β ^ m ∧
        (v2 A (m + 1) : ℂ) = α ^ (m + 1) + β ^ (m + 1) := by
      intro m
      induction m with
      | zero => constructor <;> norm_num [v2, hA]
      | succ m ih =>
        refine ⟨ih.2, ?_⟩
        rw [v2_succ_succ]; push_cast; rw [ih.1, ih.2, hA]
        linear_combination (α ^ m + β ^ m) * H
    intro m; simpa using (key m).1
  have hu : ∀ m, (u2 A (m + 1) : ℂ) = β ^ m * ∑ i ∈ range (m + 1), (α ^ 2) ^ i := by
    have key : ∀ m, (u2 A (m + 1) : ℂ) = β ^ m * ∑ i ∈ range (m + 1), (α ^ 2) ^ i ∧
        (u2 A (m + 1 + 1) : ℂ) = β ^ (m + 1) * ∑ i ∈ range (m + 1 + 1), (α ^ 2) ^ i := by
      intro m
      induction m with
      | zero =>
        constructor
        · simp [u2]
        · simp [u2, sum_range_succ, hA]
          linear_combination (-α) * H
      | succ m ih =>
        refine ⟨ih.2, ?_⟩
        rw [u2_succ_succ]; push_cast
        rw [ih.1, ih.2, hA, sum_range_succ _ (m + 1 + 1), sum_range_succ _ (m + 1)]
        linear_combination (β ^ m * ∑ i ∈ range (m + 1), (α ^ 2) ^ i -
          α ^ (2 * m + 3) * β ^ (m + 1)) * H
    intro m; exact (key m).1
  apply Int.cast_injective (α := ℂ)
  simp only [Int.cast_pow, Int.cast_sub, Int.cast_natCast]
  rw [← eq_intCast (Int.castRingHom ℂ) (M n (v2 A)).det, RingHom.map_det,
    cast_M n (v2 A) α β 1 1 hv]
  have h2 := det_rank2 n (fun i => α ^ (i + 1)) (fun i => β ^ (i + 1)) 1 1
  beta_reduce at h2 ⊢
  rw [h2, hu]
  simp only [one_mul, sq_sum, mul_sum_eq, H, one_pow, sum_const, card_range, nsmul_eq_mul,
    mul_one]
  have e1 : 1 + ∑ j ∈ range n, (α ^ 2) ^ (j + 1) = ∑ i ∈ range (n + 1), (α ^ 2) ^ i := by
    rw [sum_range_succ', pow_zero, add_comm]
  have e2 : 1 + ∑ j ∈ range n, (β ^ 2) ^ (j + 1) = ∑ i ∈ range (n + 1), (β ^ 2) ^ i := by
    rw [sum_range_succ', pow_zero, add_comm]
  have H2 : α ^ 2 * β ^ 2 = 1 := by rw [show α ^ 2 * β ^ 2 = (α * β) ^ 2 by ring, H]; simp
  rw [e1, e2, reflect (α ^ 2) (β ^ 2) H2 n]
  ring

/-- **Sun's conjecture 3.** -/
theorem conj3 (n : ℕ) :
    (M n (fun m => (Nat.fib m : ℤ))).det = (Nat.fib (n + 1) : ℤ) ^ 2 + ((n % 2 : ℕ) : ℤ) := by
  obtain ⟨s, hs⟩ := IsAlgClosed.isSquare (5 : ℂ)
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  set α : ℂ := (1 + s) / 2
  set β : ℂ := (1 - s) / 2
  set c : ℂ := s⁻¹
  have hc : c * s = 1 := inv_mul_cancel₀ hs0
  have hsαβ : s = α - β := by simp only [α, β]; ring
  have H1 : α * β = -1 := by simp only [α, β]; linear_combination (1 / 4 : ℂ) * hs
  have hα : α ^ 2 = α + 1 := by simp only [α]; linear_combination (-1 / 4 : ℂ) * hs
  have hβ : β ^ 2 = β + 1 := by simp only [β]; linear_combination (-1 / 4 : ℂ) * hs
  clear_value α β c
  have hF : ∀ m, (Nat.fib m : ℂ) * s = α ^ m - β ^ m := by
    have key : ∀ m, (Nat.fib m : ℂ) * s = α ^ m - β ^ m ∧
        (Nat.fib (m + 1) : ℂ) * s = α ^ (m + 1) - β ^ (m + 1) := by
      intro m
      induction m with
      | zero => constructor <;> simp [hsαβ]
      | succ m ih =>
        refine ⟨ih.2, ?_⟩
        rw [Nat.fib_add_two]; push_cast
        linear_combination ih.1 + ih.2 - α ^ m * hα + β ^ m * hβ
    intro m; exact (key m).1
  have hw : ∀ m, ((fun m => (Nat.fib m : ℤ)) m : ℂ) = c * α ^ m + (-c) * β ^ m := by
    intro m
    simp only [Int.cast_natCast]
    linear_combination (-(Nat.fib m : ℂ)) * hc + c * hF m
  apply Int.cast_injective (α := ℂ)
  simp only [Int.cast_pow, Int.cast_add, Int.cast_natCast]
  rw [← eq_intCast (Int.castRingHom ℂ) (M n (fun m => (Nat.fib m : ℤ))).det, RingHom.map_det,
    cast_M n (fun m => (Nat.fib m : ℤ)) α β c (-c) hw]
  have h2 := det_rank2 n (fun i => α ^ (i + 1)) (fun i => β ^ (i + 1)) c (-c)
  beta_reduce at h2 ⊢
  rw [h2]
  simp only [sq_sum, mul_sum_eq, H1]
  set P := ∑ j ∈ range n, (α ^ 2) ^ (j + 1)
  set P' := ∑ j ∈ range n, (β ^ 2) ^ (j + 1)
  set Q := ∑ j ∈ range n, (-1 : ℂ) ^ (j + 1)
  set N : ℂ := ((n % 2 : ℕ) : ℂ)
  set σ : ℂ := (-1) ^ n
  set F : ℂ := (Nat.fib (n + 1) : ℂ)
  have hFn : F * s = α ^ (n + 1) - β ^ (n + 1) := hF (n + 1)
  have G1 : (α ^ 2 - 1) * P = (α ^ 2) ^ (n + 1) - α ^ 2 := geo _ n
  have G2 : (β ^ 2 - 1) * P' = (β ^ 2) ^ (n + 1) - β ^ 2 := geo _ n
  have HQ : 2 * Q = σ - 1 := altsum n
  have HN : 2 * N = 1 - σ := two_mod_two n
  have Hσ : σ ^ 2 = 1 := neg_one_pow_sq n
  have Hxy : α ^ (n + 1) * β ^ (n + 1) = -σ := by
    rw [← mul_pow, H1, pow_succ]; ring
  have W : (α ^ 2) ^ (n + 1) * (β ^ 2) ^ (n + 1) = 1 := by
    rw [← mul_pow, show α ^ 2 * β ^ 2 = (α * β) ^ 2 by ring, H1]; simp
  have X3 : α * (s + P) = (α ^ 2) ^ (n + 1) - α * β := by
    linear_combination α * hsαβ + G1 - P * hα
  have Y3 : β * (s - P') = α * β - (β ^ 2) ^ (n + 1) := by
    linear_combination β * hsαβ - G2 + P' * hβ
  have Z3 : (s + P) * (s - P') * (α * β) =
      ((α ^ 2) ^ (n + 1) - α * β) * (α * β - (β ^ 2) ^ (n + 1)) := by
    linear_combination (β * (s - P')) * X3 + ((α ^ 2) ^ (n + 1) - α * β) * Y3
  have K3 : (s + P) * (s - P') + Q ^ 2 = (α ^ (n + 1) - β ^ (n + 1)) ^ 2 + 5 * N := by
    linear_combination W - Z3 +
      ((s + P) * (s - P') - (α ^ 2) ^ (n + 1) - (β ^ 2) ^ (n + 1) + α * β - 1) * H1 +
      2 * Hxy - (5 / 2 : ℂ) * HN + (1 / 4 : ℂ) * Hσ + (2 * Q + σ - 1) / 4 * HQ
  apply mul_left_cancel₀ (pow_ne_zero 2 hs0)
  linear_combination (s * P - s * P' - P * P' * (c * s + 1) + Q ^ 2 * (c * s + 1)) * hc + K3 -
    (F * s + (α ^ (n + 1) - β ^ (n + 1))) * hFn + N * hs

end A360278

#print axioms A360278.conj1
#print axioms A360278.conj2
#print axioms A360278.conj3
