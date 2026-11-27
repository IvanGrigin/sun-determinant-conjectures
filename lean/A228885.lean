import Mathlib

/-!
# OEIS A228885: `det[[gcd(i + j, n) = 1]]_{1 ≤ i,j ≤ n}` (Theorem C of `../README.md`)

`a n` is the determinant of the `n × n` integer matrix whose `(i, j)` entry
(`1 ≤ i, j ≤ n`) is `1` if `i + j` is coprime to `n` and `0` otherwise.  Indices are
`Fin n` with `i ↦ i + 1`, so the entry is `[gcd((i+1) + (j+1), n) = 1]` literally.

Proved here in full:
* `formula` (R. Oudra's conjectured formula): for `n ≥ 1`,
  `a n = (-1)^⌊n/2⌋ · μ(n)² · ∏_{k=1}^{n} φ(gcd(n, k))`;
* `sign_pos` (Sun's conjecture): for squarefree `n ≥ 1`, `(-1)^(n(n-1)/2) · a n > 0`.

Not formalized: the second form `∏_{d ∣ n} φ(d)^{φ(n/d)}` of the product in `PROOFS.md`
(a regrouping of `∏_{k=1}^{n} φ(gcd(n, k))`); it is not needed for either statement.

Route: the matrix is the circulant `[h(x − y)]` over `ZMod n` (`h(z) = [gcd(z, n) = 1]`)
with columns permuted by `y ↦ −y` (`a_eq`); `det_circ`/`eig` give the eigenvalues
`nu n k = Σ_{d ∣ n} μ(d)·[n/d ∣ k]·(n/d)`; `sign_neg` computes the sign of `y ↦ −y`;
for squarefree `n`, `nu n k` is evaluated through multiplicativity (`nu_sqfree`) and the
product of the signs through counting multiples (`prod_sgn`).
-/

namespace A228885

open Matrix Finset
open scoped Nat
open ArithmeticFunction (moebius)
open scoped ArithmeticFunction.Moebius


open Matrix Finset

/-- Determinant of a circulant matrix over `ZMod n` as the product of its eigenvalues,
computed with the standard additive character `ψ = ZMod.stdAddChar`, `ψ x = exp(2πi x/n)`. -/
theorem det_circ (n : ℕ) [NeZero n] (c : ZMod n → ℂ) :
    (Matrix.of fun x y : ZMod n => c (x - y)).det =
      ∏ k : ZMod n, ∑ m : ZMod n, c m * ZMod.stdAddChar (-(m * k)) := by
  let F : Matrix (ZMod n) (ZMod n) ℂ := Matrix.of fun x k => ZMod.stdAddChar (x * k)
  let G : Matrix (ZMod n) (ZMod n) ℂ := Matrix.of fun k y => ZMod.stdAddChar (-(k * y))
  have hFG : F * G = Matrix.diagonal fun _ => (n : ℂ) := by
    ext x y
    simp only [F, G, Matrix.mul_apply, Matrix.of_apply, ← AddChar.map_add_eq_mul]
    have : ∀ k : ZMod n, x * k + -(k * y) = k * (x - y) := fun k => by ring
    simp only [this]
    rw [AddChar.sum_mulShift (x - y) (ZMod.isPrimitive_stdAddChar n), Matrix.diagonal_apply]
    by_cases h : x = y
    · simp [h, ZMod.card]
    · simp [h, sub_eq_zero]
  have hF : F.det ≠ 0 := by
    intro h
    have := congrArg Matrix.det hFG
    rw [det_mul, h, zero_mul, det_diagonal, prod_const, card_univ, ZMod.card] at this
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne n)) this.symm
  have hCF : (Matrix.of fun x y : ZMod n => c (x - y)) * F =
      F * diagonal fun k => ∑ m : ZMod n, c m * ZMod.stdAddChar (-(m * k)) := by
    ext x k
    rw [Matrix.mul_diagonal]
    simp only [Matrix.mul_apply, Matrix.of_apply, F, mul_sum]
    refine Fintype.sum_equiv (Equiv.subLeft x) _ _ fun y => ?_
    rw [Equiv.subLeft_apply]
    have : (ZMod.stdAddChar (y * k) : ℂ) =
        ZMod.stdAddChar (x * k) * ZMod.stdAddChar (-((x - y) * k)) := by
      rw [← AddChar.map_add_eq_mul]; congr 1; ring
    rw [this]; ring
  have := congrArg Matrix.det hCF
  rw [det_mul, det_mul, det_diagonal, mul_comm] at this
  exact mul_left_cancel₀ hF this

/-- The character sum over the multiples of `d` in `ZMod n`. -/
theorem sum_multiples (n : ℕ) [NeZero n] (d : ℕ) (hd : d ∣ n) (k : ZMod n) :
    ∑ m ∈ univ.filter (fun m : ZMod n => d ∣ m.val), ZMod.stdAddChar (-(m * k)) =
      if n / d ∣ k.val then ((n / d : ℕ) : ℂ) else 0 := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  obtain ⟨e, rfl⟩ := hd
  have hd0 : 0 < d := Nat.pos_of_ne_zero fun h => by simp [h] at hn
  have he0 : 0 < e := Nat.pos_of_ne_zero fun h => by simp [h] at hn
  rw [Nat.mul_div_cancel_left e hd0]
  have himg : univ.filter (fun m : ZMod (d * e) => d ∣ m.val) =
      (range e).image fun t : ℕ => ((d * t : ℕ) : ZMod (d * e)) := by
    ext m
    simp only [mem_filter, mem_univ, true_and, mem_image, mem_range]
    constructor
    · rintro ⟨t, ht⟩
      refine ⟨t, ?_, ?_⟩
      · have := ZMod.val_lt m
        rw [ht] at this
        exact Nat.lt_of_mul_lt_mul_left this
      · rw [← ht, ZMod.natCast_zmod_val]
    · rintro ⟨t, ht, rfl⟩
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_left ht hd0)]
      exact dvd_mul_right d t
  have hinj : Set.InjOn (fun t : ℕ => ((d * t : ℕ) : ZMod (d * e))) (range e) := by
    intro t1 h1 t2 h2 h
    simp only [coe_range, Set.mem_Iio] at h1 h2
    have := congrArg ZMod.val h
    simp only [ZMod.val_natCast] at this
    rw [Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_left h1 hd0),
      Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_left h2 hd0)] at this
    exact Nat.eq_of_mul_eq_mul_left hd0 this
  rw [himg, sum_image hinj]
  set ζ : ℂ := ZMod.stdAddChar (-((d : ZMod (d * e)) * k)) with hζdef
  have hterm : ∀ t : ℕ, ZMod.stdAddChar (-(((d * t : ℕ) : ZMod (d * e)) * k)) = ζ ^ t := by
    intro t
    rw [← AddChar.map_nsmul_eq_pow]; congr 1
    push_cast; rw [nsmul_eq_mul]; ring
  simp only [hterm]
  have hζe : ζ ^ e = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
    have : (e : ZMod (d * e)) * -((d : ZMod (d * e)) * k) =
        -(((d * e : ℕ) : ZMod (d * e)) * k) := by
      push_cast; ring
    rw [this, ZMod.natCast_self]; simp
  have hiff : ζ = 1 ↔ e ∣ k.val := by
    have h1 : ζ = 1 ↔ -((d : ZMod (d * e)) * k) = 0 := by
      constructor
      · intro h
        apply ZMod.injective_stdAddChar
        rw [AddChar.map_zero_eq_one, ← hζdef]; exact h
      · intro h; simp only [ζ, h, AddChar.map_zero_eq_one]
    rw [h1, neg_eq_zero]
    have : (d : ZMod (d * e)) * k = ((d * k.val : ℕ) : ZMod (d * e)) := by
      push_cast; rw [ZMod.natCast_zmod_val]
    rw [this, ZMod.natCast_eq_zero_iff]
    exact Nat.mul_dvd_mul_iff_left hd0
  split_ifs with h
  · rw [(hiff.mpr h)]; simp
  · have hne : ζ ≠ 1 := fun h' => h (hiff.mp h')
    rw [geom_sum_eq hne, hζe]; simp

/-- Eigenvalues of a circulant whose entries are divisor sums over `gcd(m, n)`. -/
theorem eig (n : ℕ) [NeZero n] (h : ℕ → ℂ) (k : ZMod n) :
    ∑ m : ZMod n, (∑ d ∈ n.divisors, if d ∣ m.val then h d else 0) * ZMod.stdAddChar (-(m * k)) =
      ∑ d ∈ n.divisors, h d * (if n / d ∣ k.val then ((n / d : ℕ) : ℂ) else 0) := by
  simp only [sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun d hd => ?_
  rw [← sum_filter, ← mul_sum, sum_multiples n d (Nat.dvd_of_mem_divisors hd) k]


/-- `Fin (m+1) ≃ ZMod (m+1)` (the identity). -/
def fe (m : ℕ) : Fin (m + 1) ≃ ZMod (m + 1) := (ZMod.finEquiv (m + 1)).toEquiv

theorem fe_apply (m : ℕ) (i : Fin (m + 1)) : fe m i = ((i : ℕ) : ZMod (m + 1)) :=
  (ZMod.natCast_zmod_val (fe m i)).symm

/-- `[gcd(m, n) = 1] = Σ_{d ∣ n, d ∣ m} μ(d)`. -/
theorem coprime_eq_sum (n : ℕ) (hn : n ≠ 0) (m : ℕ) :
    (if Nat.Coprime m n then (1 : ℂ) else 0) =
      ∑ d ∈ n.divisors, if d ∣ m then ((μ d : ℤ) : ℂ) else 0 := by
  rw [← sum_filter]
  have : n.divisors.filter (· ∣ m) = (Nat.gcd m n).divisors := by
    ext d
    simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    have : Nat.gcd m n ≠ 0 := Nat.gcd_ne_zero_right hn
    tauto
  rw [this]
  have h := congrArg (fun f : ArithmeticFunction ℤ => f (Nat.gcd m n))
    ArithmeticFunction.moebius_mul_coe_zeta
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  rw [← Int.cast_sum, h]
  by_cases hc : Nat.Coprime m n
  · rw [if_pos hc, if_pos (Nat.coprime_iff_gcd_eq_one.mp hc)]; simp
  · rw [if_neg hc, if_neg (fun h => hc (Nat.coprime_iff_gcd_eq_one.mpr h))]; simp

/-- The integer matrix. -/
def mat (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => if Nat.Coprime ((i : ℕ) + 1 + ((j : ℕ) + 1)) n then 1 else 0

def a (n : ℕ) : ℤ := (mat n).det

/-- The eigenvalue `Σ_{d ∣ n} μ(d)·[n/d ∣ k]·(n/d)` (a Ramanujan sum). -/
def nu (n k : ℕ) : ℤ := ∑ d ∈ n.divisors, μ d * (if n / d ∣ k then ((n / d : ℕ) : ℤ) else 0)

/-- The relabelling `i ↦ i + 1` of `Fin n` as `ZMod n`. -/
def e' (m : ℕ) : Fin (m + 1) ≃ ZMod (m + 1) := (fe m).trans (Equiv.addRight 1)

theorem entry (m : ℕ) (i j : Fin (m + 1)) :
    Nat.Coprime ((i : ℕ) + 1 + ((j : ℕ) + 1)) (m + 1) ↔
      Nat.Coprime (e' m i + e' m j).val (m + 1) := by
  have : e' m i + e' m j = (((i : ℕ) + 1 + ((j : ℕ) + 1) : ℕ) : ZMod (m + 1)) := by
    simp only [e', Equiv.trans_apply, Equiv.coe_addRight, fe_apply]
    push_cast; ring
  rw [this, ZMod.val_natCast, Nat.coprime_iff_gcd_eq_one, Nat.coprime_iff_gcd_eq_one,
    ← Nat.gcd_rec, Nat.gcd_comm (m + 1)]

theorem a_eq (m : ℕ) :
    a (m + 1) = (Equiv.Perm.sign (Equiv.neg (ZMod (m + 1))) : ℤ) *
      ∏ k ∈ range (m + 1), nu (m + 1) k := by
  apply Int.cast_injective (α := ℂ)
  have hmat : (Int.castRingHom ℂ).mapMatrix (mat (m + 1)) =
      ((Matrix.of fun x y : ZMod (m + 1) =>
        if Nat.Coprime (x - y).val (m + 1) then (1 : ℂ) else 0).submatrix id
          (Equiv.neg (ZMod (m + 1)))).submatrix (e' m) (e' m) := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, mat, Matrix.of_apply,
      Matrix.submatrix_apply, id, Equiv.neg_apply, sub_neg_eq_add, eq_intCast]
    by_cases hc : Nat.Coprime ((i : ℕ) + 1 + ((j : ℕ) + 1)) (m + 1)
    · rw [if_pos hc, if_pos ((entry m i j).mp hc)]; simp
    · rw [if_neg hc, if_neg (fun h => hc ((entry m i j).mpr h))]; simp
  have h3 := det_circ (m + 1) (fun z => if Nat.Coprime z.val (m + 1) then (1 : ℂ) else 0)
  beta_reduce at h3
  rw [a, ← eq_intCast (Int.castRingHom ℂ) (mat (m + 1)).det, RingHom.map_det, hmat,
    det_submatrix_equiv_self, det_permute', h3]
  simp only [coprime_eq_sum (m + 1) (by omega), eig]
  push_cast [nu]
  congr 1
  exact Fin.prod_univ_eq_prod_range
    (fun k => ∑ d ∈ (m + 1).divisors,
      ((μ d : ℤ) : ℂ) * (if (m + 1) / d ∣ k then (((m + 1) / d : ℕ) : ℂ) else 0)) (m + 1)

/-! ### The sign of `y ↦ −y` -/

theorem sign_invol {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α)
    (h : σ * σ = 1) : Equiv.Perm.sign σ = (-1) ^ (#σ.support / 2) := by
  by_cases h1 : σ = 1
  · subst h1; simp
  have ho : orderOf σ = 2 := orderOf_eq_prime (by rw [sq]; exact h) h1
  obtain ⟨k, hk⟩ := Equiv.Perm.cycleType_prime_order (ho ▸ Nat.prime_two)
  rw [ho] at hk
  rw [Equiv.Perm.sign_of_cycleType, ← Equiv.Perm.sum_cycleType, hk, Multiset.sum_replicate,
    Multiset.card_replicate, smul_eq_mul, Nat.mul_div_cancel _ two_pos, pow_add, pow_mul,
    Int.units_sq, one_mul]

theorem fixed_card (m : ℕ) :
    #(univ.filter fun x : ZMod (m + 1) => -x = x) = if 2 ∣ m + 1 then 2 else 1 := by
  have hmap : (univ.filter fun x : ZMod (m + 1) => -x = x).map
      ⟨ZMod.val, ZMod.val_injective (m + 1)⟩ =
      (range (m + 1)).filter fun v => (m + 1) ∣ 2 * v := by
    ext v
    simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk, mem_range]
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨ZMod.val_lt x, ?_⟩
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast
      rw [ZMod.natCast_zmod_val, two_mul]
      exact (neg_eq_iff_add_eq_zero.mp hx)
    · rintro ⟨hv, hd⟩
      refine ⟨(v : ZMod (m + 1)), ?_, by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hv]⟩
      rw [neg_eq_iff_add_eq_zero, ← two_mul]
      rw [← ZMod.natCast_eq_zero_iff] at hd
      push_cast at hd
      exact hd
  rw [← card_map, hmap]
  have hset : (range (m + 1)).filter (fun v => (m + 1) ∣ 2 * v) =
      if 2 ∣ m + 1 then {0, (m + 1) / 2} else {0} := by
    ext v
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨hv, c, hc⟩
      have hc2 : c < 2 := by nlinarith
      interval_cases c
      · split_ifs <;> simp <;> omega
      · split_ifs with h2
        · simp; omega
        · omega
    · intro hv
      split_ifs at hv with h2
      · simp only [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl
        · simp
        · exact ⟨by omega, ⟨1, by omega⟩⟩
      · simp only [mem_singleton] at hv; subst hv; simp
  rw [hset]
  split_ifs with h2
  · rw [card_insert_of_notMem (by simp; omega), card_singleton]
  · rfl

theorem sign_neg (m : ℕ) :
    (Equiv.Perm.sign (Equiv.neg (ZMod (m + 1))) : ℤ) =
      (-1) ^ ((m + 1 - (if 2 ∣ m + 1 then 2 else 1)) / 2) := by
  rw [sign_invol _ (by ext x; simp)]
  have : #(Equiv.neg (ZMod (m + 1))).support = m + 1 - (if 2 ∣ m + 1 then 2 else 1) := by
    have h := card_filter_add_card_filter_not (s := (univ : Finset (ZMod (m + 1))))
      (fun x => -x = x)
    rw [fixed_card, card_univ, ZMod.card] at h
    have hs : (Equiv.neg (ZMod (m + 1))).support = univ.filter fun x => ¬ (-x = x) := by
      ext x; simp [Equiv.Perm.mem_support]
    rw [hs]; omega
  rw [this]; push_cast; rfl

/-! ### Squarefree `n`: the eigenvalues -/

def Gk (k : ℕ) : ArithmeticFunction ℤ := ⟨fun e => if e ∣ k then (e : ℤ) else 0, by simp⟩

theorem Gk_mult (k : ℕ) : (Gk k).IsMultiplicative := by
  refine ⟨by simp [Gk], fun {m m'} hmm' => ?_⟩
  simp only [Gk, ArithmeticFunction.coe_mk]
  by_cases hm : m ∣ k <;> by_cases hm' : m' ∣ k
  · simp [hm, hm', hmm'.mul_dvd_of_dvd_of_dvd hm hm']
  · have : ¬ m * m' ∣ k := fun h => hm' (dvd_of_mul_left_dvd h)
    simp [hm, hm', this]
  · have : ¬ m * m' ∣ k := fun h => hm (dvd_of_mul_right_dvd h)
    simp [hm, hm', this]
  · have : ¬ m * m' ∣ k := fun h => hm (dvd_of_mul_right_dvd h)
    simp [hm, hm', this]

theorem nu_eq_conv (n k : ℕ) : nu n k = (Gk k * μ) n := by
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal' (f := fun x y => Gk k x * μ y), nu]
  refine sum_congr rfl fun d _ => ?_
  simp only [Gk, ArithmeticFunction.coe_mk]
  split_ifs <;> ring

theorem conv_prime (p k : ℕ) (hp : p.Prime) :
    (Gk k * μ) p = (if p ∣ k then (p : ℤ) else 0) - 1 := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (f := fun x y => Gk k x * μ y),
    Nat.Prime.divisors hp, sum_insert (by simp [hp.ne_one.symm]), sum_singleton]
  simp [Gk, Nat.div_self hp.pos, ArithmeticFunction.moebius_apply_prime hp]
  ring

theorem phi_gcd_mult (k : ℕ) (x y : ℕ) (h : Nat.Coprime x y) :
    φ (Nat.gcd k (x * y)) = φ (Nat.gcd k x) * φ (Nat.gcd k y) := by
  rw [Nat.Coprime.gcd_mul k h]
  apply Nat.totient_mul
  exact Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_right k x)
    (Nat.Coprime.coprime_dvd_right (Nat.gcd_dvd_right k y) h)

theorem sqfree_prod {β : Type*} [CommMonoid β] (f : ℕ → β)
    (hmul : ∀ x y : ℕ, Nat.Coprime x y → f (x * y) = f x * f y) (h1 : f 1 = 1)
    (n : ℕ) (hn : n ≠ 0) (hsq : Squarefree n) : f n = ∏ p ∈ n.primeFactors, f p := by
  rw [Nat.multiplicative_factorization f hmul h1 hn, Finsupp.prod, Nat.support_factorization]
  refine prod_congr rfl fun p hp => ?_
  have h1 : n.factorization p ≤ 1 := (Nat.squarefree_iff_factorization_le_one hn).mp hsq p
  have h2 : 0 < n.factorization p :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hp))
  rw [show n.factorization p = 1 by omega, pow_one]

theorem nu_sqfree (n k : ℕ) (hn : n ≠ 0) (hsq : Squarefree n) :
    nu n k = (∏ p ∈ n.primeFactors, if p ∣ k then (1 : ℤ) else -1) * (φ (Nat.gcd k n) : ℤ) := by
  rw [nu_eq_conv,
    sqfree_prod (fun n => (Gk k * μ) n) (fun x y h => ((Gk_mult k).mul
      ArithmeticFunction.isMultiplicative_moebius).map_mul_of_coprime h)
      ((Gk_mult k).mul ArithmeticFunction.isMultiplicative_moebius).map_one n hn hsq]
  have hphi : (φ (Nat.gcd k n) : ℤ) = ∏ p ∈ n.primeFactors, (φ (Nat.gcd k p) : ℤ) := by
    rw [← Nat.cast_prod]
    congr 1
    exact sqfree_prod (fun n => φ (Nat.gcd k n)) (phi_gcd_mult k) (by simp) n hn hsq
  rw [hphi, ← prod_mul_distrib]
  refine prod_congr rfl fun p hp => ?_
  have hpp := Nat.prime_of_mem_primeFactors hp
  rw [conv_prime p k hpp]
  by_cases hpk : p ∣ k
  · rw [Nat.gcd_eq_right hpk, Nat.totient_prime hpp]; simp [hpk]
    rw [Nat.cast_sub hpp.one_le]; simp
  · rw [(Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hpp).mpr hpk)).gcd_eq_one]
    simp [hpk]

/-! ### Squarefree `n`: the product of the signs -/

theorem card_multiples_dvd (n p : ℕ) (hp : 0 < p) (hpn : p ∣ n) :
    #((range n).filter fun k => p ∣ k) = n / p := by
  have : (range n).filter (fun k => p ∣ k) = (range (n / p)).image fun t => p * t := by
    ext k
    simp only [mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨hk, t, rfl⟩
      refine ⟨t, ?_, rfl⟩
      rw [← Nat.mul_div_cancel' hpn] at hk
      exact Nat.lt_of_mul_lt_mul_left hk
    · rintro ⟨t, ht, rfl⟩
      refine ⟨?_, dvd_mul_right p t⟩
      calc p * t < p * (n / p) := Nat.mul_lt_mul_of_pos_left ht hp
        _ = n := Nat.mul_div_cancel' hpn
  rw [this, card_image_of_injective _ (fun a b h => Nat.eq_of_mul_eq_mul_left hp h), card_range]

theorem prod_sgn_prime (n p : ℕ) (hn : n ≠ 0) (hsq : Squarefree n) (hp : p ∈ n.primeFactors) :
    ∏ k ∈ range n, (if p ∣ k then (1 : ℤ) else -1) = if p = 2 then -1 else 1 := by
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpn := Nat.dvd_of_mem_primeFactors hp
  rw [prod_ite, prod_const_one, one_mul, prod_const]
  have hc := card_filter_add_card_filter_not (s := range n) (fun k => p ∣ k)
  rw [card_multiples_dvd n p hpp.pos hpn, card_range] at hc
  obtain ⟨q, rfl⟩ := hpn
  rw [Nat.mul_div_cancel_left q hpp.pos] at hc
  have hcard : #((range (p * q)).filter fun k => ¬ p ∣ k) = q * (p - 1) := by
    rw [Nat.mul_sub, mul_one, mul_comm q p]; omega
  rw [hcard]
  split_ifs with h2
  · subst h2
    have hq : ¬ 2 ∣ q := by
      rintro ⟨r, rfl⟩
      have := hsq 2 ⟨r, by ring⟩
      simp at this
    rw [show q * (2 - 1) = q by omega]
    exact (Nat.odd_iff.mpr (by omega)).neg_one_pow
  · have hodd : Even (p - 1) := by
      rcases hpp.eq_two_or_odd' with h | h
      · exact absurd h h2
      · exact Nat.Odd.sub_odd h (by decide)
    exact (hodd.mul_left q).neg_one_pow

theorem prod_sgn (n : ℕ) (hn : n ≠ 0) (hsq : Squarefree n) :
    ∏ k ∈ range n, ∏ p ∈ n.primeFactors, (if p ∣ k then (1 : ℤ) else -1) =
      if 2 ∣ n then -1 else 1 := by
  rw [prod_comm, prod_congr rfl fun p hp => prod_sgn_prime n p hn hsq hp, prod_ite_eq']
  simp [Nat.mem_primeFactors, Nat.prime_two, hn]

/-! ### The main results -/

theorem prod_Icc_one (f : ℕ → ℤ) : ∀ m, ∏ k ∈ range m, f (k + 1) = ∏ k ∈ Icc 1 m, f k
  | 0 => by simp
  | m + 1 => by rw [prod_range_succ, prod_Icc_one f m, prod_Icc_succ_top (by omega)]

theorem prod_shift (n : ℕ) (hn : 0 < n) (f : ℕ → ℤ) (hf : f 0 = f n) :
    ∏ k ∈ range n, f k = ∏ k ∈ Icc 1 n, f k := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [prod_range_succ', hf, ← prod_range_succ (fun k => f (k + 1)) m, prod_Icc_one]

/-- **Oudra's formula.** -/
theorem formula (n : ℕ) (hn : 0 < n) :
    a n = (-1) ^ (n / 2) * μ n ^ 2 * ∏ k ∈ Icc 1 n, (φ (Nat.gcd n k) : ℤ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [a_eq]
  by_cases hsq : Squarefree (m + 1)
  · have hmu : μ (m + 1) ^ 2 = 1 := by
      rw [ArithmeticFunction.moebius_apply_of_squarefree hsq, ← pow_mul, mul_comm, pow_mul]
      simp
    have hprod : ∏ k ∈ range (m + 1), nu (m + 1) k =
        (if 2 ∣ m + 1 then -1 else 1) * ∏ k ∈ range (m + 1), (φ (Nat.gcd (m + 1) k) : ℤ) := by
      rw [prod_congr rfl fun k _ => nu_sqfree (m + 1) k (by omega) hsq, prod_mul_distrib,
        prod_sgn (m + 1) (by omega) hsq]
      congr 1
      exact prod_congr rfl fun k _ => by rw [Nat.gcd_comm]
    rw [hprod, hmu, sign_neg, ← prod_shift (m + 1) hn _ (by simp)]
    split_ifs with h2
    · rw [show (-1 : ℤ) ^ ((m + 1) / 2) = (-1) ^ ((m + 1 - 2) / 2) * -1 by
        rw [show (m + 1) / 2 = (m + 1 - 2) / 2 + 1 by omega, pow_succ]]
      ring
    · rw [show (m + 1) / 2 = (m + 1 - 1) / 2 by omega]; ring
  · have hmu : μ (m + 1) = 0 := ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq
    have h1 : nu (m + 1) 1 = 0 := by
      rw [nu, Finset.sum_eq_single (m + 1)]
      · simp [hmu]
      · intro d hd hdn
        have hdvd := Nat.dvd_of_mem_divisors hd
        rw [if_neg]; · simp
        intro h
        exact hdn (Nat.eq_of_dvd_of_div_eq_one hdvd (Nat.dvd_one.mp h))
      · intro h; exact absurd (Nat.mem_divisors_self _ (by omega)) h
    have hm : 1 ∈ range (m + 1) := by
      simp only [mem_range]
      by_contra h
      apply hsq
      obtain rfl : m = 0 := by omega
      exact squarefree_one
    rw [prod_eq_zero hm h1, hmu]; ring

/-- **Sun's conjecture.** For squarefree `n ≥ 1`, `(-1)^(n(n-1)/2) · a(n) > 0`. -/
theorem sign_pos (n : ℕ) (hn : 0 < n) (hsq : Squarefree n) :
    0 < (-1) ^ (n * (n - 1) / 2) * a n := by
  rw [formula n hn, ArithmeticFunction.moebius_apply_of_squarefree hsq]
  have h4 : ¬ 4 ∣ n := fun h => by
    have := hsq 2 (by obtain ⟨r, rfl⟩ := h; exact ⟨r, by ring⟩)
    simp at this
  have hev : Even (n * (n - 1) / 2 + n / 2) := by
    obtain ⟨t, ht⟩ : ∃ t, n = 4 * t + n % 4 := ⟨n / 4, by omega⟩
    have hr : n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases hr with hr | hr | hr <;> rw [hr] at ht <;> subst ht
    · rw [show (4 * t + 1) * (4 * t + 1 - 1) / 2 = (4 * t + 1) * (2 * t) by
        rw [Nat.div_eq_of_eq_mul_left two_pos]; rw [show 4 * t + 1 - 1 = 4 * t by omega]; ring,
        show (4 * t + 1) / 2 = 2 * t by omega]
      exact ⟨(4 * t + 1) * t + t, by ring⟩
    · rw [show (4 * t + 2) * (4 * t + 2 - 1) / 2 = (2 * t + 1) * (4 * t + 1) by
        rw [Nat.div_eq_of_eq_mul_left two_pos]; rw [show 4 * t + 2 - 1 = 4 * t + 1 by omega]; ring,
        show (4 * t + 2) / 2 = 2 * t + 1 by omega]
      exact ⟨4 * t * t + 4 * t + 1, by ring⟩
    · rw [show (4 * t + 3) * (4 * t + 3 - 1) / 2 = (4 * t + 3) * (2 * t + 1) by
        rw [Nat.div_eq_of_eq_mul_left two_pos]; rw [show 4 * t + 3 - 1 = 4 * t + 2 by omega]; ring,
        show (4 * t + 3) / 2 = 2 * t + 1 by omega]
      exact ⟨4 * t * t + 6 * t + 2, by ring⟩
  have hpos : 0 < ∏ k ∈ Icc 1 n, (φ (Nat.gcd n k) : ℤ) :=
    prod_pos fun k _ => by
      exact_mod_cast Nat.totient_pos.mpr (Nat.gcd_pos_of_pos_left k hn)
  have hsq1 : ((-1 : ℤ) ^ ArithmeticFunction.cardFactors n) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]; simp
  rw [hsq1, mul_one, ← mul_assoc, ← pow_add, hev.neg_one_pow, one_mul]
  exact hpos

end A228885

#print axioms A228885.formula
#print axioms A228885.sign_pos
