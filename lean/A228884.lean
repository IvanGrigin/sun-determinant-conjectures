import Mathlib

/-!
# OEIS A228884: `det[gcd(i − j, n)]_{1 ≤ i,j ≤ n}` (Theorem B of `../README.md`)

`a n` is the determinant of the `n × n` integer matrix with entries `gcd(i − j, n)`,
`gcd(0, n) = n`.  The index set `1..n` is represented by `Fin n` (`i ↦ i + 1`); only the
differences `i − j` enter, so the shift is immaterial.

Sun's conjecture (OEIS A228884), proved here in full:
* `a_pos`: `a n > 0` for every `n`;
* `a_dvd`: for `n ≥ 1`, `φ(n)^φ(n) · Σ_{d ∣ n} φ(d)·(n/d)` divides `a n`;
* `prime_dvd_lt`: for composite `n` (`1 < n`, `n` not prime) every prime divisor `q` of
  `a n` satisfies `q < n`.

Route: `a_eq_prod` shows `a n = ∏_{k < n} lam n k` with
`lam n k = Σ_{d ∣ n} φ(d)·[n/d ∣ k]·(n/d)` (eigenvalues of the circulant, computed with the
additive character `ZMod.stdAddChar`; `det_circ` is the circulant determinant, `eig` the
eigenvalue evaluation).  Then `lam n k` is multiplicative in `n` (a Dirichlet convolution),
and its prime-power values are evaluated in `lam_prime_pow`.
-/

namespace A228884

open Matrix Finset
open scoped Nat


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


/-- `gcd(m, n) = Σ_{d ∣ n, d ∣ m} φ(d)`. -/
theorem gcd_eq_sum (n : ℕ) (hn : n ≠ 0) (m : ℕ) :
    ((Nat.gcd m n : ℕ) : ℂ) = ∑ d ∈ n.divisors, if d ∣ m then ((φ d : ℕ) : ℂ) else 0 := by
  rw [← sum_filter]
  have : n.divisors.filter (· ∣ m) = (Nat.gcd m n).divisors := by
    ext d
    simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    have : Nat.gcd m n ≠ 0 := Nat.gcd_ne_zero_right hn
    tauto
  rw [this, ← Nat.cast_sum, Nat.sum_totient]

/-- The integer matrix of the conjecture. -/
def mat (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => ((Int.gcd ((i : ℤ) - (j : ℤ)) (n : ℤ) : ℕ) : ℤ)

/-- `a(n) = det[gcd(i − j, n)]`. -/
def a (n : ℕ) : ℤ := (mat n).det

/-- The eigenvalue `Σ_{d ∣ n} φ(d)·[n/d ∣ k]·(n/d)`. -/
def lam (n k : ℕ) : ℕ := ∑ d ∈ n.divisors, φ d * (if n / d ∣ k then n / d else 0)

/-- `Fin (m+1) ≃ ZMod (m+1)` (the identity). -/
def fe (m : ℕ) : Fin (m + 1) ≃ ZMod (m + 1) := (ZMod.finEquiv (m + 1)).toEquiv

theorem fe_apply (m : ℕ) (i : Fin (m + 1)) : fe m i = ((i : ℕ) : ZMod (m + 1)) :=
  (ZMod.natCast_zmod_val (fe m i)).symm

theorem gcd_entry (m : ℕ) (i j : Fin (m + 1)) :
    Int.gcd ((i : ℤ) - (j : ℤ)) ((m + 1 : ℕ) : ℤ) =
      Nat.gcd (fe m i - fe m j).val (m + 1) := by
  have h1 : fe m i - fe m j = (((i : ℤ) - (j : ℤ) : ℤ) : ZMod (m + 1)) := by
    rw [fe_apply, fe_apply]; push_cast; ring
  rw [h1]
  have h2 := ZMod.val_intCast (n := m + 1) ((i : ℤ) - (j : ℤ))
  rw [← Int.gcd_emod, ← h2, Int.gcd_natCast_natCast]

theorem a_eq_prod (n : ℕ) (hn : n ≠ 0) : a n = ∏ k ∈ range n, (lam n k : ℤ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  apply Int.cast_injective (α := ℂ)
  have hmat : (Int.castRingHom ℂ).mapMatrix (mat (m + 1)) =
      (Matrix.of fun x y : ZMod (m + 1) => ((Nat.gcd (x - y).val (m + 1) : ℕ) : ℂ)).submatrix
        (fe m) (fe m) := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, mat, Matrix.of_apply,
      Matrix.submatrix_apply, eq_intCast, Int.cast_natCast]
    rw [gcd_entry]
  have h3 := det_circ (m + 1) (fun z => ((Nat.gcd z.val (m + 1) : ℕ) : ℂ))
  beta_reduce at h3
  rw [a, ← eq_intCast (Int.castRingHom ℂ) (mat (m + 1)).det, RingHom.map_det, hmat,
    det_submatrix_equiv_self, h3]
  simp only [gcd_eq_sum (m + 1) hn, eig]
  push_cast [lam]
  exact Fin.prod_univ_eq_prod_range
    (fun k => ∑ d ∈ (m + 1).divisors,
      ((φ d : ℕ) : ℂ) * (if (m + 1) / d ∣ k then (((m + 1) / d : ℕ) : ℂ) else 0)) (m + 1)

theorem lam_pos (n k : ℕ) (hn : n ≠ 0) : 0 < lam n k := by
  apply lt_of_lt_of_le _ (Finset.single_le_sum (fun d _ => Nat.zero_le _)
    (Nat.mem_divisors_self n hn))
  simp [Nat.div_self (Nat.pos_of_ne_zero hn), Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn)]

/-- **(i), positivity.** -/
theorem a_pos (n : ℕ) : 0 < a n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [a, Matrix.det_isEmpty]
  rw [a_eq_prod n hn.ne']
  exact prod_pos fun k _ => by exact_mod_cast lam_pos n k hn.ne'

theorem lam_coprime (n k : ℕ) (hn : n ≠ 0) (hk : n.Coprime k) : lam n k = φ n := by
  rw [lam, Finset.sum_eq_single n]
  · simp [Nat.div_self (Nat.pos_of_ne_zero hn)]
  · intro d hd hdn
    have hdvd := Nat.dvd_of_mem_divisors hd
    rw [if_neg]; · simp
    intro h
    have h1 : n / d ∣ Nat.gcd n k := Nat.dvd_gcd (Nat.div_dvd_of_dvd hdvd) h
    rw [hk, Nat.dvd_one] at h1
    exact hdn (Nat.eq_of_dvd_of_div_eq_one hdvd h1)
  · intro h; exact absurd (Nat.mem_divisors_self n hn) h

theorem lam_zero (n : ℕ) : lam n 0 = ∑ d ∈ n.divisors, φ d * (n / d) := by
  simp [lam]

/-- **(i), divisibility.** -/
theorem a_dvd (n : ℕ) (hn : 0 < n) :
    ((φ n ^ φ n * ∑ d ∈ n.divisors, φ d * (n / d) : ℕ) : ℤ) ∣ a n := by
  rw [a_eq_prod n hn.ne', ← Nat.cast_prod, Int.natCast_dvd_natCast, ← lam_zero]
  rcases Nat.lt_or_ge n 2 with h | h
  · obtain rfl : n = 1 := by omega
    simp [lam]
  rw [← prod_filter_mul_prod_filter_not (range n) (fun k => n.Coprime k)]
  apply mul_dvd_mul
  · rw [prod_congr rfl fun k hk => lam_coprime n k hn.ne' (mem_filter.mp hk).2, prod_const,
      Nat.totient]
  · apply dvd_prod_of_mem
    simp only [mem_filter, mem_range, Nat.coprime_zero_right]
    omega

/-- `n ↦ lam n k` as a Dirichlet convolution of multiplicative functions. -/
def Fk (k : ℕ) : ArithmeticFunction ℕ := ⟨fun e => if e ∣ k then e else 0, by simp⟩

def Phi : ArithmeticFunction ℕ := ⟨Nat.totient, Nat.totient_zero⟩

theorem Fk_mult (k : ℕ) : (Fk k).IsMultiplicative := by
  refine ⟨by simp [Fk], fun {m m'} hmm' => ?_⟩
  simp only [Fk, ArithmeticFunction.coe_mk]
  by_cases hm : m ∣ k <;> by_cases hm' : m' ∣ k
  · simp [hm, hm', hmm'.mul_dvd_of_dvd_of_dvd hm hm']
  · have : ¬ m * m' ∣ k := fun h => hm' (dvd_of_mul_left_dvd h)
    simp [hm, hm', this]
  · have : ¬ m * m' ∣ k := fun h => hm (dvd_of_mul_right_dvd h)
    simp [hm, hm', this]
  · have : ¬ m * m' ∣ k := fun h => hm (dvd_of_mul_right_dvd h)
    simp [hm, hm', this]

theorem Phi_mult : Phi.IsMultiplicative :=
  ⟨by simp [Phi], fun {m m'} h => by simp [Phi, Nat.totient_mul h]⟩

theorem lam_eq_conv (n k : ℕ) : lam n k = (Fk k * Phi) n := by
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal' (f := fun x y => Fk k x * Phi y), lam]
  refine sum_congr rfl fun d _ => ?_
  simp only [Fk, Phi, ArithmeticFunction.coe_mk]
  split_ifs <;> ring

theorem conv_prime_pow (p e k : ℕ) (hp : p.Prime) :
    (Fk k * Phi) (p ^ e) =
      ∑ i ∈ range (e + 1), (if p ^ i ∣ k then p ^ i else 0) * φ (p ^ (e - i)) := by
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (f := fun x y => Fk k x * Phi y), Nat.divisors_prime_pow hp,
    sum_map]
  refine sum_congr rfl fun i hi => ?_
  simp only [Fk, Phi, ArithmeticFunction.coe_mk, Function.Embedding.coeFn_mk]
  rw [Nat.pow_div (Nat.lt_succ_iff.mp (mem_range.mp hi)) hp.pos]

theorem lam_prime_pow (p e k : ℕ) (hp : p.Prime) (he : 0 < e) :
    (Fk k * Phi) (p ^ e) =
      #((range e).filter fun i => p ^ i ∣ k) * (p ^ (e - 1) * (p - 1)) +
        (if p ^ e ∣ k then p ^ e else 0) := by
  rw [conv_prime_pow p e k hp, sum_range_succ, Nat.sub_self, pow_zero, Nat.totient_one, mul_one]
  congr 1
  have : ∀ i ∈ range e, (if p ^ i ∣ k then p ^ i else 0) * φ (p ^ (e - i)) =
      if p ^ i ∣ k then p ^ (e - 1) * (p - 1) else 0 := by
    intro i hi
    have hi' := mem_range.mp hi
    split_ifs
    · rw [Nat.totient_prime_pow hp (by omega), ← mul_assoc, ← pow_add]
      congr 2; omega
    · simp
  rw [sum_congr rfl this, ← sum_filter, sum_const, smul_eq_mul]

theorem lt_of_dvd_le {q n X : ℕ} (hq : q.Prime) (hn : ¬ n.Prime) (hX : 0 < X) (hXn : X ≤ n)
    (h : q ∣ X) : q < n :=
  lt_of_le_of_ne (le_trans (Nat.le_of_dvd hX h) hXn) fun h' => hn (h' ▸ hq)

theorem pow_bound (p : ℕ) (hp : 2 ≤ p) : ∀ e, 2 ≤ e → e * (p - 1) + p ≤ p ^ e := by
  obtain ⟨t, rfl⟩ : ∃ t, p = t + 2 := ⟨p - 2, by omega⟩
  intro e he
  induction e, he using Nat.le_induction with
  | base =>
    rw [show t + 2 - 1 = t + 1 by omega]; nlinarith
  | succ e he ih =>
    rw [pow_succ]
    have : t + 2 - 1 = t + 1 := by omega
    rw [this] at ih ⊢
    have h1 : e * (t + 1) * 2 ≤ e * (t + 1) * (t + 2) := Nat.mul_le_mul_left _ (by omega)
    have h2 : t + 1 ≤ e * (t + 1) := Nat.le_mul_of_pos_left _ (by omega)
    have h3 : t + 2 ≤ (t + 2) * (t + 2) := Nat.le_mul_of_pos_left _ (by omega)
    calc (e + 1) * (t + 1) + (t + 2) ≤ (e * (t + 1) + (t + 2)) * (t + 2) := by nlinarith
      _ ≤ (t + 2) ^ e * (t + 2) := Nat.mul_le_mul_right _ ih

/-- The local factor bound: every prime divisor of `lam` at a prime power `p^e ∣ n` is `< n`. -/
theorem local_bound (n p e k q : ℕ) (hn : ¬ n.Prime) (hn0 : n ≠ 0) (hp : p.Prime) (he : 0 < e)
    (hpe : p ^ e ∣ n) (hq : q.Prime) (hdvd : q ∣ (Fk k * Phi) (p ^ e)) : q < n := by
  have hp2 := hp.two_le
  have hpen : p ^ e ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hpe
  have hpn : p < n := by
    refine lt_of_dvd_le hp hn hp.pos (le_trans ?_ hpen) dvd_rfl
    exact le_self_pow₀ hp.one_lt.le he.ne'
  rw [lam_prime_pow p e k hp he] at hdvd
  by_cases hk : p ^ e ∣ k
  · have hall : (range e).filter (fun i => p ^ i ∣ k) = range e := by
      apply filter_true_of_mem
      intro i hi
      exact (pow_dvd_pow p (mem_range.mp hi).le).trans hk
    rw [hall, card_range, if_pos hk] at hdvd
    have hfac : e * (p ^ (e - 1) * (p - 1)) + p ^ e = p ^ (e - 1) * (e * (p - 1) + p) := by
      obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
      simp only [Nat.add_sub_cancel, pow_succ]; ring
    rw [hfac] at hdvd
    rcases (Nat.Prime.dvd_mul hq).mp hdvd with h | h
    · have := hq.dvd_of_dvd_pow h
      exact lt_of_le_of_lt (Nat.le_of_dvd hp.pos this) hpn
    · refine lt_of_dvd_le hq hn (by omega) ?_ h
      rcases Nat.lt_or_ge e 2 with he2 | he2
      · obtain rfl : e = 1 := by omega
        obtain ⟨m, rfl⟩ := hpe
        have hm1 : m ≠ 1 := by rintro rfl; simp at hn; exact hn hp
        have hm0 : m ≠ 0 := by rintro rfl; simp at hn0
        have : 2 ≤ m := by omega
        simp only [pow_one] at *
        have : p - 1 + p ≤ 2 * p := by omega
        nlinarith
      · exact le_trans (pow_bound p hp2 e he2) hpen
  · rw [if_neg hk, add_zero] at hdvd
    set r := #((range e).filter fun i => p ^ i ∣ k)
    have hr0 : 0 < r := by
      apply card_pos.mpr
      exact ⟨0, mem_filter.mpr ⟨mem_range.mpr he, by simp⟩⟩
    have hre : r ≤ e := by
      calc r ≤ #(range e) := card_filter_le _ _
        _ = e := card_range e
    rcases (Nat.Prime.dvd_mul hq).mp hdvd with h | h
    · refine lt_of_dvd_le hq hn hr0 (le_trans hre (le_trans ?_ hpen)) h
      exact (Nat.lt_pow_self (by omega : 1 < p)).le
    · rcases (Nat.Prime.dvd_mul hq).mp h with h | h
      · have := hq.dvd_of_dvd_pow h
        exact lt_of_le_of_lt (Nat.le_of_dvd hp.pos this) hpn
      · exact lt_of_dvd_le hq hn (by omega) (by omega) h

/-- **(ii).** For composite `n`, every prime divisor of `a n` is smaller than `n`. -/
theorem prime_dvd_lt (n : ℕ) (hn1 : 1 < n) (hn : ¬ n.Prime) (q : ℕ) (hq : q.Prime)
    (hdvd : (q : ℤ) ∣ a n) : q < n := by
  have hn0 : n ≠ 0 := by omega
  rw [a_eq_prod n hn0, ← Nat.cast_prod, Int.natCast_dvd_natCast] at hdvd
  obtain ⟨k, -, hk⟩ := (hq.prime.dvd_finsetProd_iff _).mp hdvd
  rw [lam_eq_conv, ArithmeticFunction.IsMultiplicative.multiplicative_factorization _
    ((Fk_mult k).mul Phi_mult) hn0, Finsupp.prod] at hk
  obtain ⟨p, hp, hpk⟩ := (hq.prime.dvd_finsetProd_iff _).mp hk
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors (Nat.support_factorization n ▸ hp)
  have he : 0 < n.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
  exact local_bound n p _ k q hn hn0 hpp he (Nat.ordProj_dvd n p) hq hpk

end A228884

#print axioms A228884.a_pos
#print axioms A228884.a_dvd
#print axioms A228884.prime_dvd_lt
