/-
OEIS A225776 (Z.-W. Sun's conjecture, 2-adic part), Theorem A of ../README.md.

Statement (from the definitions of the OEIS entry). For r ≥ 2 put f_r(k) = Σ_{j=0}^{k} C(k,j)^r
(`fr r k`). For every n, the determinant of the Hankel matrix [f_r(i+j)]_{0≤i,j≤n} (an integer
matrix indexed by `Fin (n+1)`) is congruent to 2^n modulo 2^(n+1); equivalently it equals 2^n times
an odd integer.  Main results:
  `hankel_modEq`  : for ANY f : ℕ → ℤ with f m ≡ C(2m,m) [ZMOD 4] for all m,
                    det [f(i+j)] ≡ 2^n [ZMOD 2^(n+1)];
  `oeis_A225776`  : the case f = f_r, r ≥ 2;
  `oeis_A225776_odd` : det [f_r(i+j)] = 2^n · (2t+1) for some integer t;
  `det_hankel_cb` : det [C(2(i+j), i+j)] = 2^n (the case r = 2, exact).
NOT proved here: positivity of the determinant for r ≥ 4 (Sun's conjecture also asserts
a(r,n)/2^n > 0; this file proves only that a(r,n)/2^n is an odd integer).

Route: [C(2(i+j),i+j)] = L·Δ·Lᵀ with L_{ik} = C(2i, i+k) unitriangular and Δ = diag(1,2,…,2)
(Vandermonde); a mod-4 perturbation is pulled back through L⁻¹ (det L = 1); then
Δ + 4E = B·Δ with B ≡ I (mod 2). Finally f_r(m) ≡ C(2m,m) (mod 4) by the symmetry j ↔ m−j.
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

end A225776

#print axioms A225776.hankel_modEq
#print axioms A225776.oeis_A225776
#print axioms A225776.oeis_A225776_odd
#print axioms A225776.det_hankel_cb
