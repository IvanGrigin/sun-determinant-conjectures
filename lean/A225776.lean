/-
OEIS A225776: Z.-W. Sun's general conjecture, complete (from the definitions of the entry).
For r ≥ 2 put f_r(k) = Σ_{j=0}^{k} C(k,j)^r (`fr r k`) and a(r,n) = det[f_r(i+j)]_{0≤i,j≤n}
(`(hankel (fr r) n).det`, an integer matrix indexed by `Fin (n+1)`). Main results:
  `oeis_A225776`      : a(r,n) ≡ 2^n [ZMOD 2^(n+1)]  (research/SUN-B2/fav-5.2/PROOFS.md, Theorem A);
  `oeis_A225776_odd`  : a(r,n) = 2^n·(2t+1) for some integer t;
  `oeis_A225776_pos`  : 0 < a(r,n)  (research/SUN-B2/fav-5.2/POSITIVITY.md);
  `oeis_A225776_full` : 0 < a(r,n), a(r,n) ≡ 2^n [ZMOD 2^(n+1)], and a(r,n) = 2^n·(2t+1) with t ≥ 0,
                        i.e. a(r,n)/2^n is a positive odd integer.
Contents: A225776.lean followed by the positivity part of A225776Pos.lean.
-/
import Mathlib

open Finset Matrix

namespace A225776

/-- f_r(k) = Σ_{j=0}^{k} C(k,j)^r. -/
def fr (r k : ℕ) : ℤ := ∑ j ∈ range (k + 1), ((k.choose j : ℕ) : ℤ) ^ r

/-- The central binomial coefficient C(2m, m). -/
def cb (m : ℕ) : ℤ := (((2 * m).choose m : ℕ) : ℤ)

/-- The Hankel matrix [f(i+j)]_{0 ≤ i,j ≤ n}. -/
def hankel (f : ℕ → ℤ) (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  Matrix.of fun i j => f ((i : ℕ) + j)

/-- L_{ik} = C(2i, i+k) (zero above the diagonal, one on it). -/
def Lm (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  Matrix.of fun i k => (((2 * (i : ℕ)).choose ((i : ℕ) + k) : ℕ) : ℤ)

/-- Δ = diag(1, 2, …, 2). -/
def dv (n : ℕ) (k : Fin (n + 1)) : ℤ := if (k : ℕ) = 0 then 1 else 2

/-! ### Step 1: the LΔLᵀ factorisation -/

theorem choose_mid (i k : ℕ) (hk : k ≤ i) : (2 * i).choose (i - k) = (2 * i).choose (i + k) :=
  Nat.choose_symm_of_eq_add (by omega)

theorem vand_core (i j : ℕ) :
    (2 * (i + j)).choose (i + j) =
      ∑ k ∈ range (i + 1), (2 * i).choose (i + k) * (2 * j).choose (j + k) +
      ∑ m ∈ range j, (2 * i).choose (i + (m + 1)) * (2 * j).choose (j + (m + 1)) := by
  rw [show 2 * (i + j) = 2 * i + 2 * j by ring, Nat.add_choose_eq,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    show (i + j).succ = (i + 1) + j by omega, Finset.sum_range_add]
  congr 1
  · rw [← Finset.sum_range_reflect]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' : k ≤ i := by simp at hk; omega
    dsimp only
    rw [show i + 1 - 1 - k = i - k by omega, show i + j - (i - k) = j + k by omega,
      choose_mid i k hk']
  · apply Finset.sum_congr rfl
    intro m hm
    have hm' : m < j := by simpa using hm
    dsimp only
    rw [show i + 1 + m = i + (m + 1) by omega, show i + j - (i + (m + 1)) = j - (m + 1) by omega,
      choose_mid j (m + 1) (by omega)]

/-- The summand of (LΔLᵀ)_{ij}. -/
def term (i j k : ℕ) : ℤ :=
  (((2 * i).choose (i + k) : ℕ) : ℤ) * (if k = 0 then 1 else 2) * (((2 * j).choose (j + k) : ℕ) : ℤ)

theorem sum_tail (g : ℕ → ℤ) {M N : ℕ} (h : M ≤ N) (hz : ∀ k, M ≤ k → g k = 0) :
    ∑ k ∈ range N, g k = ∑ k ∈ range M, g k := by
  rw [← Finset.sum_range_add_sum_Ico g h,
    Finset.sum_eq_zero (fun k hk => hz k (Finset.mem_Ico.mp hk).1), add_zero]

theorem term_sum (i j N : ℕ) (hi : i ≤ N) (hj : j ≤ N) :
    ∑ k ∈ range (N + 1), term i j k = cb (i + j) := by
  set P : ℕ → ℤ := fun k => (((2 * i).choose (i + k) : ℕ) : ℤ) * (((2 * j).choose (j + k) : ℕ) : ℤ)
    with hP
  have hsplit : ∀ k, term i j k = P k + (if k = 0 then 0 else P k) := by
    intro k; simp only [term, hP]; split_ifs <;> ring
  have hS : ∑ k ∈ range (N + 1), (if k = 0 then 0 else P k) = ∑ m ∈ range N, P (m + 1) := by
    rw [Finset.sum_range_succ' (fun k => if k = 0 then (0 : ℤ) else P k)]
    simp
  rw [Finset.sum_congr rfl (fun k _ => hsplit k), Finset.sum_add_distrib, hS]
  rw [sum_tail P (show i + 1 ≤ N + 1 by omega) (fun k hk => by
        simp only [hP, Nat.choose_eq_zero_of_lt (show 2 * i < i + k by omega), Nat.cast_zero,
          zero_mul]),
      sum_tail (fun m => P (m + 1)) (show j ≤ N by omega) (fun m hm => by
        simp only [hP, Nat.choose_eq_zero_of_lt (show 2 * j < j + (m + 1) by omega),
          Nat.cast_zero, mul_zero])]
  unfold cb
  rw [vand_core]
  push_cast
  simp only [hP]

theorem entry_eq (n : ℕ) (i j : Fin (n + 1)) :
    (Lm n * diagonal (dv n) * (Lm n)ᵀ) i j = ∑ k : Fin (n + 1), term i j k := by
  rw [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.mul_diagonal, Matrix.transpose_apply]
  simp only [Lm, dv, term, Matrix.of_apply]

theorem LDL (n : ℕ) : Lm n * diagonal (dv n) * (Lm n)ᵀ = hankel cb n := by
  ext i j
  rw [entry_eq, Fin.sum_univ_eq_sum_range (term i j) (n + 1),
    term_sum _ _ n (by omega) (by omega)]
  simp [hankel]

theorem det_L (n : ℕ) : (Lm n).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular (Lm n) ?_]
  · apply Finset.prod_eq_one
    intro i _
    simp [Lm, ← two_mul]
  · intro i j hij
    have h : (i : ℕ) < j := hij
    simp only [Lm, Matrix.of_apply, Nat.cast_eq_zero]
    exact Nat.choose_eq_zero_of_lt (by omega)

theorem det_D (n : ℕ) : (diagonal (dv n)).det = 2 ^ n := by
  rw [Matrix.det_diagonal, Fin.prod_univ_succ]
  simp [dv]

/-- Case r = 2 exactly: det [C(2(i+j), i+j)] = 2^n. -/
theorem det_hankel_cb (n : ℕ) : (hankel cb n).det = 2 ^ n := by
  rw [← LDL, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, det_L, det_D]
  ring

/-! ### Steps 2–3: perturbation modulo 4 -/

theorem det_hankel_odd (f : ℕ → ℤ) (hf : ∀ m, f m ≡ cb m [ZMOD 4]) (n : ℕ) :
    ∃ t : ℤ, (hankel f n).det = 2 ^ n * (2 * t + 1) := by
  have hg : ∀ m, ∃ g : ℤ, f m = cb m + 4 * g := by
    intro m
    obtain ⟨g, hg⟩ := Int.modEq_iff_dvd.mp (hf m).symm
    exact ⟨g, by linarith⟩
  choose g hg using hg
  set L := Lm n with hL
  set D := diagonal (dv n) with hD
  have hH : hankel f n = L * D * Lᵀ + (4 : ℤ) • hankel g n := by
    rw [hL, hD, LDL]
    ext i j
    simp [hankel, hg]
  have hu : IsUnit L.det := by rw [hL, det_L]; exact isUnit_one
  have huT : IsUnit Lᵀ.det := by rw [Matrix.det_transpose]; exact hu
  set E := L⁻¹ * hankel g n * (Lᵀ)⁻¹ with hE
  have hLE : L * E * Lᵀ = hankel g n := by
    calc L * E * Lᵀ = (L * L⁻¹) * hankel g n * ((Lᵀ)⁻¹ * Lᵀ) := by
          simp only [hE, Matrix.mul_assoc]
      _ = hankel g n := by
          rw [Matrix.mul_nonsing_inv _ hu, Matrix.nonsing_inv_mul _ huT, Matrix.one_mul,
            Matrix.mul_one]
  have hfac : L * (D + (4 : ℤ) • E) * Lᵀ = hankel f n := by
    rw [hH, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hLE]
  let c : Fin (n + 1) → ℤ := fun k => if (k : ℕ) = 0 then 4 else 2
  let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
    Matrix.of fun i k => (if i = k then 1 else 0) + c k * E i k
  have hB : B * D = D + (4 : ℤ) • E := by
    ext i k
    rw [hD, Matrix.mul_diagonal, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply,
      smul_eq_mul]
    by_cases h : i = k
    · subst h
      by_cases h0 : (i : ℕ) = 0
      · simp only [B, c, dv, Matrix.of_apply, eq_self_iff_true, if_true, h0]; ring
      · simp only [B, c, dv, Matrix.of_apply, eq_self_iff_true, if_true, h0, if_false]; ring
    · by_cases h0 : (k : ℕ) = 0
      · simp only [B, c, dv, Matrix.of_apply, h, h0, eq_self_iff_true, if_true, if_false]; ring
      · simp only [B, c, dv, Matrix.of_apply, h, h0, if_false]; ring
  have hBodd : Odd B.det := by
    have h4 : ((4 : ℤ) : ZMod 2) = 0 := by decide
    have h2 : ((2 : ℤ) : ZMod 2) = 0 := by decide
    have h4' : (4 : ZMod 2) = 0 := by decide
    have h2' : (2 : ZMod 2) = 0 := by decide
    have h1 : (Int.castRingHom (ZMod 2)).mapMatrix B = 1 := by
      ext i k
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, B, c, Matrix.of_apply, Matrix.one_apply]
      split_ifs <;> simp [h4, h2, h4', h2']
    have hmap := RingHom.map_det (Int.castRingHom (ZMod 2)) B
    rw [h1, Matrix.det_one] at hmap
    simp only [eq_intCast] at hmap
    refine Int.not_even_iff_odd.mp ?_
    rintro ⟨s, hs⟩
    have hz : ((B.det : ℤ) : ZMod 2) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd B.det 2).mpr ⟨s, by push_cast; omega⟩
    rw [hz] at hmap
    exact absurd hmap (by decide)
  obtain ⟨t, ht⟩ := hBodd
  refine ⟨t, ?_⟩
  rw [← hfac, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hL, det_L, ← hB,
    Matrix.det_mul, hD, det_D, ht]
  ring

/-- General form: any f with f(m) ≡ C(2m,m) (mod 4). -/
theorem hankel_modEq (f : ℕ → ℤ) (hf : ∀ m, f m ≡ cb m [ZMOD 4]) (n : ℕ) :
    (hankel f n).det ≡ 2 ^ n [ZMOD 2 ^ (n + 1)] := by
  obtain ⟨t, ht⟩ := det_hankel_odd f hf n
  rw [Int.modEq_iff_dvd]
  exact ⟨-t, by rw [ht]; ring⟩

/-! ### Step 4: f_r(m) ≡ C(2m,m) (mod 4) -/

theorem sym_sum (m : ℕ) (g : ℕ → ℤ) (hsym : ∀ j ≤ m, g (m - j) = g j)
    (hev : ∀ j ≤ m, (2 : ℤ) ∣ g j) (hmid : ∀ j, 2 * j = m → (4 : ℤ) ∣ g j) :
    (4 : ℤ) ∣ ∑ j ∈ range (m + 1), g j := by
  have h1 : ∑ j ∈ range (m + 1), g j =
      ∑ j ∈ range (m + 1), (if 2 * j < m then g j else 0) +
      ∑ j ∈ range (m + 1), (if 2 * j = m then g j else 0) +
      ∑ j ∈ range (m + 1), (if m < 2 * j then g j else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> omega
  have h2 : ∑ j ∈ range (m + 1), (if m < 2 * j then g j else 0) =
      ∑ j ∈ range (m + 1), (if 2 * j < m then g j else 0) := by
    rw [← Finset.sum_range_reflect]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : j ≤ m := by simp at hj; omega
    rw [show m + 1 - 1 - j = m - j by omega, hsym j hj']
    by_cases h : 2 * j < m
    · rw [if_pos (by omega), if_pos h]
    · rw [if_neg (by omega), if_neg h]
  rw [h1, h2]
  have hA : (2 : ℤ) ∣ ∑ j ∈ range (m + 1), (if 2 * j < m then g j else 0) := by
    apply Finset.dvd_sum
    intro j hj
    split_ifs
    · exact hev j (by simp at hj; omega)
    · exact dvd_zero 2
  have hM : (4 : ℤ) ∣ ∑ j ∈ range (m + 1), (if 2 * j = m then g j else 0) := by
    apply Finset.dvd_sum
    intro j _
    split_ifs with h
    · exact hmid j h
    · exact dvd_zero 4
  obtain ⟨s, hs⟩ := hA
  obtain ⟨u, hu⟩ := hM
  exact ⟨s + u, by rw [hs, hu]; ring⟩

theorem sq_sub_pow_even (x : ℤ) (r : ℕ) (hr : 2 ≤ r) : (2 : ℤ) ∣ x ^ 2 - x ^ r := by
  rcases Int.even_or_odd x with hx | hx
  · have h2x : (2 : ℤ) ∣ x := even_iff_two_dvd.mp hx
    exact dvd_sub (dvd_pow h2x (by norm_num)) (dvd_pow h2x (by omega))
  · exact even_iff_two_dvd.mp (Odd.sub_odd (Odd.pow hx) (Odd.pow hx))

theorem sq_sub_pow_four (x : ℤ) (r : ℕ) (hr : 2 ≤ r) (hx : (2 : ℤ) ∣ x) : (4 : ℤ) ∣ x ^ 2 - x ^ r := by
  obtain ⟨y, rfl⟩ := hx
  have e : (2 * y) ^ r = (2 * y) ^ 2 * (2 * y) ^ (r - 2) := by
    rw [← pow_add]; congr 1; omega
  rw [e]
  exact ⟨y ^ 2 * (1 - (2 * y) ^ (r - 2)), by ring⟩

theorem fr_modEq (r m : ℕ) (hr : 2 ≤ r) : fr r m ≡ cb m [ZMOD 4] := by
  rw [Int.modEq_iff_dvd]
  have hc : cb m = ∑ j ∈ range (m + 1), ((m.choose j : ℕ) : ℤ) ^ 2 := by
    unfold cb
    rw [← Nat.sum_range_choose_sq]
    push_cast
    rfl
  rw [hc, fr, ← Finset.sum_sub_distrib]
  apply sym_sum m (fun j => ((m.choose j : ℕ) : ℤ) ^ 2 - ((m.choose j : ℕ) : ℤ) ^ r)
  · intro j hj
    simp only [Nat.choose_symm hj]
  · intro j _
    exact sq_sub_pow_even _ r hr
  · intro j hj
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0
      have : j = 0 := by omega
      subst this
      simp
    · apply sq_sub_pow_four _ r hr
      have hcb : 2 ∣ Nat.centralBinom j := Nat.two_dvd_centralBinom_of_one_le (by omega)
      rw [Nat.centralBinom_eq_two_mul_choose, hj] at hcb
      exact_mod_cast hcb

/-! ### Main theorems -/

/-- OEIS A225776, general Sun conjecture (2-adic part): det [f_r(i+j)] ≡ 2^n (mod 2^(n+1)). -/
theorem oeis_A225776 (r n : ℕ) (hr : 2 ≤ r) :
    (hankel (fr r) n).det ≡ 2 ^ n [ZMOD 2 ^ (n + 1)] :=
  hankel_modEq (fr r) (fun m => fr_modEq r m hr) n

/-- Equivalently, det [f_r(i+j)] = 2^n · (odd integer). -/
theorem oeis_A225776_odd (r n : ℕ) (hr : 2 ≤ r) :
    ∃ t : ℤ, (hankel (fr r) n).det = 2 ^ n * (2 * t + 1) :=
  det_hankel_odd (fr r) (fun m => fr_modEq r m hr) n


/-! ## Positivity: det [f_r(i+j)] > 0 for r ≥ 2

Gram identity (research/SUN-B2/fav-5.2/POSITIVITY.md): with U_i(a) = Σ_m ∏_t C(i, a_t + m) for
a ∈ ℤ^r, a_0 = 0, f_r(i+j) = Σ_a U_i(a)·U_j(a). Hence H = Σ_a w_a w_aᵀ is positive semidefinite;
the rows a = d·e_1 (d = 0..n) give a unitriangular block, so H is positive definite. -/

/-- Binomial coefficient with an integer lower index (0 if negative). -/
def Cz (i : ℕ) (x : ℤ) : ℤ := if 0 ≤ x then ((i.choose x.toNat : ℕ) : ℤ) else 0

theorem Cz_ne {i : ℕ} {x : ℤ} (h : Cz i x ≠ 0) : 0 ≤ x ∧ x ≤ i := by
  unfold Cz at h
  split_ifs at h with h0
  · refine ⟨h0, ?_⟩
    by_contra hc
    apply h
    have := Int.toNat_of_nonneg h0
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp
  · exact absurd rfl h

theorem Cz_nat (i p : ℕ) : Cz i (p : ℤ) = ((i.choose p : ℕ) : ℤ) := by
  unfold Cz
  rw [if_pos (by positivity), Int.toNat_natCast]

/-- The Vandermonde term C(i,x)·C(j,l−x) (0 if x > l). -/
def gv (i j l x : ℕ) : ℕ := if x ≤ l then i.choose x * j.choose (l - x) else 0

theorem gv_ne {i j l x : ℕ} (h : gv i j l x ≠ 0) : x ≤ l ∧ x ≤ i ∧ l - x ≤ j := by
  unfold gv at h
  split_ifs at h with hx
  · refine ⟨hx, ?_, ?_⟩
    · by_contra hc; apply h; rw [Nat.choose_eq_zero_of_lt (show i < x by omega)]; simp
    · by_contra hc; apply h; rw [Nat.choose_eq_zero_of_lt (show j < l - x by omega)]; simp
  · exact absurd rfl h

theorem vdm (i j l K : ℕ) (hl : l < K) : (i + j).choose l = ∑ x ∈ range K, gv i j l x := by
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  unfold gv
  rw [← Finset.sum_filter]
  apply Finset.sum_congr
  · ext x
    simp only [Finset.mem_range, Finset.mem_filter]
    omega
  · intro x _
    rfl

/-- One factor of the Gram identity: C(i,p)·C(j, p + j − l) = C(i,p)·C(j, l − p)·[p ≤ l]. -/
theorem factor (i j l p : ℕ) (y : ℤ) (hy : y + l = p + j) :
    ((i.choose p : ℕ) : ℤ) * Cz j y = ((gv i j l p : ℕ) : ℤ) := by
  unfold Cz gv
  by_cases hp : p ≤ l
  · rw [if_pos hp]
    by_cases hy0 : 0 ≤ y
    · rw [if_pos hy0]
      have ht := Int.toNat_of_nonneg hy0
      have e : y.toNat = j - (l - p) := by omega
      rw [e, Nat.choose_symm (show l - p ≤ j by omega)]
      push_cast
      ring
    · rw [if_neg hy0, Nat.choose_eq_zero_of_lt (show j < l - p by omega)]
      simp
  · have hy0 : 0 ≤ y := by omega
    rw [if_neg hp, if_pos hy0]
    have ht := Int.toNat_of_nonneg hy0
    rw [Nat.choose_eq_zero_of_lt (show j < y.toNat by omega)]
    simp

section Pos

variable (s : ℕ)

/-- Representatives a ∈ ℤ^(s+2) of the classes modulo (1,…,1), normalised by a_0 = 0. -/
def Rset (n : ℕ) : Finset (Fin (s + 2) → ℤ) :=
  (Fintype.piFinset fun _ => Icc (-(n : ℤ)) n).filter fun a => a 0 = 0

/-- U_i(a) = Σ_m ∏_t C(i, a_t + m). -/
def U (K i : ℕ) (a : Fin (s + 2) → ℤ) : ℤ := ∑ m ∈ range K, ∏ t, Cz i (a t + m)

variable {s}

theorem fact_ne {i j : ℕ} {a : Fin (s + 2) → ℤ} {m m' : ℕ}
    (h : ∏ t, (Cz i (a t + m) * Cz j (a t + m')) ≠ 0) (t : Fin (s + 2)) :
    (0 ≤ a t + m ∧ a t + m ≤ i) ∧ (0 ≤ a t + m' ∧ a t + m' ≤ j) := by
  rw [Finset.prod_ne_zero_iff] at h
  have h' := h t (mem_univ t)
  rw [mul_ne_zero_iff] at h'
  exact ⟨Cz_ne h'.1, Cz_ne h'.2⟩

theorem val_eq (i j l : ℕ) (a : Fin (s + 2) → ℤ) (m m' : ℕ) (p : Fin (s + 2) → ℕ)
    (hp : ∀ t, (p t : ℤ) = a t + m) (hl : l + m' = m + j) :
    ∏ t, (Cz i (a t + m) * Cz j (a t + m')) = ∏ t, ((gv i j l (p t) : ℕ) : ℤ) := by
  apply Finset.prod_congr rfl
  intro t _
  rw [← hp t, Cz_nat]
  exact factor i j l (p t) _ (by have := hp t; push_cast; omega)

variable (s)

/-- The Gram identity f_r(i+j) = Σ_a U_i(a)·U_j(a). -/
theorem gram (n i j : ℕ) (hi : i ≤ n) (hj : j ≤ n) :
    fr (s + 2) (i + j) = ∑ a ∈ Rset s n, U s (2 * n + 2) i a * U s (2 * n + 2) j a := by
  have hL : fr (s + 2) (i + j) = ∑ y ∈ range (2 * n + 2) ×ˢ
      Fintype.piFinset (fun _ : Fin (s + 2) => range (2 * n + 2)),
      ∏ t, ((gv i j y.1 (y.2 t) : ℕ) : ℤ) := by
    unfold fr
    rw [Finset.sum_product]
    rw [Finset.sum_subset (s₁ := range (i + j + 1)) (s₂ := range (2 * n + 2))
      (fun x hx => by simp only [mem_range] at hx ⊢; omega)
      (fun l hl hl' => by
        simp only [mem_range] at hl hl'
        rw [Nat.choose_eq_zero_of_lt (by omega)]
        simp)]
    apply Finset.sum_congr rfl
    intro l hl
    simp only [mem_range] at hl
    rw [vdm i j l (2 * n + 2) hl, Nat.cast_sum, Finset.sum_pow']
  have hR : ∑ a ∈ Rset s n, U s (2 * n + 2) i a * U s (2 * n + 2) j a =
      ∑ x ∈ Rset s n ×ˢ (range (2 * n + 2) ×ˢ range (2 * n + 2)),
        ∏ t, (Cz i (x.1 t + x.2.1) * Cz j (x.1 t + x.2.2)) := by
    rw [Finset.sum_product]
    apply Finset.sum_congr rfl
    intro a _
    unfold U
    rw [Finset.sum_product, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    apply Finset.sum_congr rfl
    intro m' _
    rw [Finset.prod_mul_distrib]
  rw [hL, hR]
  symm
  apply Finset.sum_bij_ne_zero (fun x _ _ => (x.2.1 + j - x.2.2, fun t => (x.1 t + x.2.1).toNat))
  · rintro ⟨a, m, m'⟩ hx hne
    dsimp only at hne
    simp only [Rset, mem_product, mem_filter, Fintype.mem_piFinset, mem_Icc, mem_range] at hx ⊢
    have hf := fact_ne hne
    have h0 := hf 0
    rw [hx.1.2] at h0
    refine ⟨by omega, fun t => ?_⟩
    have := hf t
    have := Int.toNat_of_nonneg (hf t).1.1
    omega
  · rintro ⟨a, m, m'⟩ hx hne ⟨a', k, k'⟩ hx' hne' h
    dsimp only at hne hne'
    simp only [Rset, mem_product, mem_filter, Fintype.mem_piFinset, mem_Icc, mem_range] at hx hx'
    simp only [Prod.mk.injEq] at h ⊢
    obtain ⟨h1, h2⟩ := h
    have hf := fact_ne hne
    have hf' := fact_ne hne'
    have e0 := congrFun h2 0
    simp only [hx.1.2, hx'.1.2, zero_add, Int.toNat_natCast] at e0
    subst e0
    refine ⟨funext fun t => ?_, rfl, ?_⟩
    · have e := congrFun h2 t
      have u1 := Int.toNat_of_nonneg (hf t).1.1
      have u2 := Int.toNat_of_nonneg (hf' t).1.1
      omega
    · have g0 := hf 0
      have g0' := hf' 0
      rw [hx.1.2] at g0
      rw [hx'.1.2] at g0'
      omega
  · rintro ⟨l, p⟩ hy hne
    simp only [mem_product, Fintype.mem_piFinset, mem_range] at hy
    have hg : ∀ t, p t ≤ l ∧ p t ≤ i ∧ l - p t ≤ j := by
      intro t
      apply gv_ne
      rw [Finset.prod_ne_zero_iff] at hne
      exact_mod_cast hne t (mem_univ t)
    have hg0 := hg 0
    refine ⟨(fun t => (p t : ℤ) - p 0, p 0, j + p 0 - l), ?_, ?_, ?_⟩
    · simp only [Rset, mem_product, mem_filter, Fintype.mem_piFinset, mem_Icc, mem_range]
      refine ⟨⟨fun t => ?_, by simp⟩, by omega, by omega⟩
      have := hg t
      omega
    · show ∏ t, (Cz i ((p t : ℤ) - p 0 + ((p 0 : ℕ) : ℤ)) *
          Cz j ((p t : ℤ) - p 0 + ((j + p 0 - l : ℕ) : ℤ))) ≠ 0
      rw [val_eq i j l _ (p 0) (j + p 0 - l) p (fun t => by ring) (by omega)]
      exact hne
    · refine Prod.ext ?_ (funext fun t => ?_)
      · show p 0 + j - (j + p 0 - l) = l
        omega
      · show ((p t : ℤ) - p 0 + ((p 0 : ℕ) : ℤ)).toNat = p t
        simp
  · rintro ⟨a, m, m'⟩ hx hne
    dsimp only at hne ⊢
    simp only [Rset, mem_product, mem_filter, Fintype.mem_piFinset, mem_Icc, mem_range] at hx
    have hf := fact_ne hne
    have h0 := hf 0
    rw [hx.1.2] at h0
    exact val_eq i j (m + j - m') a m m' (fun t => (a t + m).toNat)
      (fun t => Int.toNat_of_nonneg (hf t).1.1) (by omega)

/-- The column vectors w_a = (U_i(a))_{i ≤ n}. -/
def wv (n : ℕ) (a : Fin (s + 2) → ℤ) : Fin (n + 1) → ℤ := fun i => U s (2 * n + 2) i a

theorem hankel_sum (n : ℕ) :
    hankel (fr (s + 2)) n = ∑ a ∈ Rset s n, vecMulVec (wv s n a) (wv s n a) := by
  ext i j
  simp only [hankel, Matrix.of_apply, Matrix.sum_apply, vecMulVec_apply, wv]
  exact gram s n i j (by have := i.isLt; omega) (by have := j.isLt; omega)

/-- The rows a_d = d·e_1. -/
def ad (d : ℕ) : Fin (s + 2) → ℤ := fun t => if t = 1 then (d : ℤ) else 0

theorem ad_mem (n d : ℕ) (hd : d ≤ n) : ad s d ∈ Rset s n := by
  simp only [Rset, mem_filter, Fintype.mem_piFinset, mem_Icc, ad]
  refine ⟨fun t => by split_ifs <;> omega, ?_⟩
  rw [if_neg (by simp)]

theorem ad_inj : Function.Injective (ad s) := by
  intro d d' h
  have := congrFun h 1
  simp only [ad, if_true] at this
  exact_mod_cast this

theorem U_ad_lt (K i d : ℕ) (h : i < d) : U s K i (ad s d) = 0 := by
  apply Finset.sum_eq_zero
  intro m _
  apply Finset.prod_eq_zero (mem_univ 1)
  simp only [ad, if_true]
  unfold Cz
  rw [if_pos (by positivity)]
  have ht := Int.toNat_of_nonneg (show (0 : ℤ) ≤ (d : ℤ) + m by positivity)
  rw [Nat.choose_eq_zero_of_lt (show i < ((d : ℤ) + m).toNat by omega)]
  simp

theorem U_ad_self (K i : ℕ) (hK : i < K) : U s K i (ad s i) = 1 := by
  unfold U
  rw [Finset.sum_eq_single 0]
  · apply Finset.prod_eq_one
    intro t _
    simp only [ad, Nat.cast_zero, add_zero]
    split_ifs
    · rw [Cz_nat, Nat.choose_self]; simp
    · rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) by simp, Cz_nat, Nat.choose_zero_right]; simp
  · intro m _ hm
    apply Finset.prod_eq_zero (mem_univ 1)
    simp only [ad, if_true]
    unfold Cz
    rw [if_pos (by positivity)]
    have ht := Int.toNat_of_nonneg (show (0 : ℤ) ≤ (i : ℤ) + m by positivity)
    rw [Nat.choose_eq_zero_of_lt (show i < ((i : ℤ) + m).toNat by omega)]
    simp
  · intro h; simp at h; omega

/-- The block B_0 = [U_i(a_d)]_{d,i}. -/
def B0 (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  Matrix.of fun d i => U s (2 * n + 2) i (ad s d)

theorem B0_inj (n : ℕ) : Function.Injective (B0 s n).mulVec := by
  apply Matrix.mulVec_injective_of_det_ne_zero
  rw [Matrix.det_of_isUpperTriangular]
  · rw [Finset.prod_eq_one]
    · norm_num
    · intro d _
      simp only [B0, Matrix.of_apply]
      exact U_ad_self s _ _ (by have := d.isLt; omega)
  · intro d i hdi
    simp only [B0, Matrix.of_apply]
    exact U_ad_lt s _ _ _ hdi

theorem psd_vmv {n : ℕ} (v : Fin (n + 1) → ℤ) : (vecMulVec v v).PosSemidef := by
  have h := Matrix.posSemidef_vecMulVec_self_star v
  rwa [show star v = v from funext fun _ => star_trivial _] at h

theorem pos_core (n : ℕ) : 0 < (hankel (fr (s + 2)) n).det := by
  set R0 := (range (n + 1)).image (ad s) with hR0
  have hsub : R0 ⊆ Rset s n := by
    intro a ha
    simp only [hR0, mem_image, mem_range] at ha
    obtain ⟨d, hd, rfl⟩ := ha
    exact ad_mem s n d (by omega)
  have hB : ∑ a ∈ R0, vecMulVec (wv s n a) (wv s n a) = (B0 s n)ᴴ * B0 s n := by
    rw [hR0, Finset.sum_image (fun d _ d' _ h => ad_inj s h)]
    ext i j
    simp only [Matrix.sum_apply, vecMulVec_apply, wv, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.mul_apply, Matrix.transpose_apply, B0, Matrix.of_apply]
    rw [Fin.sum_univ_eq_sum_range (fun d => U s (2 * n + 2) i (ad s d) * U s (2 * n + 2) j (ad s d))]
  have hPD : ((B0 s n)ᴴ * B0 s n).PosDef := by
    simpa using (Matrix.PosDef.one).conjTranspose_mul_mul_same (B0_inj s n)
  rw [hankel_sum, ← Finset.sum_sdiff hsub, hB]
  exact (Matrix.PosDef.posSemidef_add
    (Matrix.posSemidef_sum _ (fun a _ => psd_vmv (wv s n a))) hPD).det_pos

end Pos

/-- Positivity for Sun's general conjecture (A225776): det [f_r(i+j)]_{0≤i,j≤n} > 0 for r ≥ 2. -/
theorem oeis_A225776_pos (r : ℕ) (hr : 2 ≤ r) (n : ℕ) : 0 < (hankel (fr r) n).det := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 2 := ⟨r - 2, by omega⟩
  exact pos_core s n

/-- Sun's general conjecture (A225776): for r ≥ 2, a(r,n)/2^n is a positive odd integer. -/
theorem oeis_A225776_full (r n : ℕ) (hr : 2 ≤ r) :
    0 < (hankel (fr r) n).det ∧ (hankel (fr r) n).det ≡ 2 ^ n [ZMOD 2 ^ (n + 1)] ∧
      ∃ t : ℤ, 0 ≤ t ∧ (hankel (fr r) n).det = 2 ^ n * (2 * t + 1) := by
  refine ⟨oeis_A225776_pos r hr n, oeis_A225776 r n hr, ?_⟩
  obtain ⟨t, ht⟩ := oeis_A225776_odd r n hr
  refine ⟨t, ?_, ht⟩
  have hp := oeis_A225776_pos r hr n
  rw [ht] at hp
  have h2 : (0 : ℤ) < 2 ^ n := by positivity
  by_contra hneg
  push_neg at hneg
  have : 2 * t + 1 < 0 := by omega
  nlinarith

end A225776

#print axioms A225776.oeis_A225776
#print axioms A225776.oeis_A225776_odd
#print axioms A225776.oeis_A225776_pos
#print axioms A225776.oeis_A225776_full
