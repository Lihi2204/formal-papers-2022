module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jan Buzek, Junaid Hasan, Jason Liu, Michael Naehrig, and Anthony Vigil, "Finding twin smooth
integers by solving Pell equations", arXiv:2211.04315 (v1), https://arxiv.org/abs/2211.04315.
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2211_04315.ShiftedPellPolynomials
public import Papers.arxiv_2211_04315.TwinPellCharacterization

/-!
# Successive Pell Solutions: Size Bounds, Bitlength Bounds, and Table 1

This module formalizes Subsection 3.1 results on quantitative size
bounds (Lemma 5), bitlength upper bounds on `m₁`, all 12 entries of Table 1 (`b = 256`), and the
`(B + 1) / 2` index bound (Theorem 4) of Jan Buzek, Junaid Hasan, Jason Liu, Michael Naehrig, and
Anthony Vigil, *"Finding twin smooth integers by solving Pell equations"*, `arXiv:2211.04315v1`.

## Main declarations

* `Papers.arxiv_2211_04315.four_pow_le_eval_pellPolyV`,
  `Papers.arxiv_2211_04315.four_pow_lt_eval_pellPolyV`,
  `Papers.arxiv_2211_04315.m1_mul_vn_le_mn`,
  `Papers.arxiv_2211_04315.mn_lt_m1_add_one_mul_vn`,
  `Papers.arxiv_2211_04315.four_pow_mul_m1_pow_le_mn`,
  `Papers.arxiv_2211_04315.four_pow_mul_m1_pow_lt_mn`, and
  `Papers.arxiv_2211_04315.exists_lemma5_strict_counterexample_at_one`: size bounds (Lemma 5)
  and the `n = 1` equality counterexample.
* `Papers.arxiv_2211_04315.m1_lt_of_mn_lt`,
  `Papers.arxiv_2211_04315.bitLength_m1_le_of_mn_lt_two_pow`,
  `Papers.arxiv_2211_04315.two_lt_ceil_of_mn_lt_two_pow`,
  `Papers.arxiv_2211_04315.bitLength_m1_ceil_le_of_mn_lt_two_pow`,
  `Papers.arxiv_2211_04315.table1_m1_bitlength_bounds`,
  `Papers.arxiv_2211_04315.bitLength_m1_le_table1`,
  `Papers.arxiv_2211_04315.pell_nth_sol_index_le_add_one_div_two_rat`, and
  `Papers.arxiv_2211_04315.pell_nth_sol_index_le_add_one_div_two_of_pos`: bitlength bounds,
  all 12 entries of Table 1 (`b = 256`), and the `(B + 1) / 2` index bound.

## Source correspondence

Corresponds to `pell-twins.tex`, Subsection `\label{sec:successive}`
(lines 379–415):
* Lemma 5 (`\label{lemma:nth_solution_size}`, lines 379–388): `coeff_pellPolyV_nonneg`,
  `eval_pellPolyV_pos`, `eval_pellPolyV_lt_succ`, `four_mul_eval_pellPolyV_lt_succ`,
  `four_pow_le_eval_pellPolyV`, `four_pow_lt_eval_pellPolyV`, `m1_mul_vn_le_mn`,
  `mn_lt_m1_add_one_mul_vn`, `four_pow_mul_m1_pow_le_mn`, `four_pow_mul_m1_pow_lt_mn`,
  `exists_lemma5_strict_counterexample_at_one`.
* Bitlength bound and Table 1 (`\label{tbl:m1bounds}`, lines 390–406): `m1_lt_of_mn_lt`,
  `bitLength_m1_le_of_mn_lt_two_pow`, `two_lt_ceil_of_mn_lt_two_pow`,
  `bitLength_m1_ceil_le_of_mn_lt_two_pow`, `bitLength_m1_le_of_m1_lt_two_pow`,
  `table1_m1_bitlength_bounds`, `bitLength_m1_le_table1`.
* Unlabeled Theorem 4 (lines 410–412): `pell_nth_sol_index_le_add_one_div_two_rat`,
  `pell_nth_sol_index_le_add_one_div_two_nat`, `pell_nth_sol_index_le_add_one_div_two_of_pos`.

## Formalization Notes

* In `arXiv:2211.04315v1` (Section 3.1, Lemma 5 / `\label{lemma:nth_solution_size}`, lines
  384–388), the strict inequality `m_n > 4^{n-1} m_1^n` is stated without restricting to `n ≥ 2`.
  In fact, the proof asserts `v_n(m_1) > 4^{n-1} m_1^{n-1}`, which fails at `n = 1` because
  `v_1(X) = 1` has no lower-degree terms, giving equality `v_1(m_1) = 1 = 4^0 m_1^0` and
  `m_1 = 4^0 m_1^1`. Thus `4^{n-1} m_1^n ≤ m_n` holds for all `n ≥ 1`
  (`four_pow_mul_m1_pow_le_mn`), while strict inequality `4^{n-1} m_1^n < m_n` holds for all
  `n ≥ 2` (`four_pow_mul_m1_pow_lt_mn`), with explicit `n = 1` equality witness at `Δ = 1`,
  `a₁ = (3, 2)` (`exists_lemma5_strict_counterexample_at_one`).
-/

public section

namespace Papers.arxiv_2211_04315

open Polynomial

private lemma x_eq_two_mul_half_add_one_succ {Δ : ℕ} {a : Pell.Solution₁ (2 * (Δ : ℤ))}
    (ha : 0 < a.x) :
    a.x = 2 * (((a.x.natAbs - 1) / 2 : ℕ) : ℤ) + 1 := by
  have hsq : a.x ^ 2 = 1 + 2 * ((Δ : ℤ) * a.y ^ 2) := by linear_combination a.prop
  have hx_odd : Odd a.x := by
    rcases Int.even_or_odd a.x with ⟨k, hk⟩ | hx
    · exfalso
      have h2 : (2 : ℤ) ∣ 1 :=
        ⟨2 * k ^ 2 - (Δ : ℤ) * a.y ^ 2, by rw [hk] at hsq; linear_combination -hsq⟩
      omega
    · exact hx
  obtain ⟨k, hk⟩ := hx_odd
  have hk_nonneg : 0 ≤ k := by omega
  have habs : a.x.natAbs = 2 * k.natAbs + 1 := by
    zify
    rw [abs_of_nonneg ha.le, abs_of_nonneg hk_nonneg, hk]
  have hdiv : (a.x.natAbs - 1) / 2 = k.natAbs := by omega
  rw [hdiv, Int.natAbs_of_nonneg hk_nonneg, hk]

private lemma one_le_half_of_isFundamental {Δ : ℕ} {a₁ : Pell.Solution₁ (2 * (Δ : ℤ))}
    (ha₁ : Pell.IsFundamental a₁) :
    1 ≤ (a₁.x.natAbs - 1) / 2 := by
  have hx1 : 1 < a₁.x := ha₁.1
  have hxeq := x_eq_two_mul_half_add_one_succ (zero_lt_one.trans hx1)
  omega

/-! ### Quantitative Size Bounds and `n = 1` Boundary Witness -/

section SizeBounds

private noncomputable def pellPolyVDiff : ℕ → Polynomial ℤ
  | 0 => 1
  | n + 1 => 4 * Polynomial.X * pellPolyV (n + 1) + pellPolyVDiff n

private lemma pellPolyV_succ_eq_add_diff (n : ℕ) :
    pellPolyV (n + 1) = pellPolyV n + pellPolyVDiff n := by
  induction n with
  | zero => simp [pellPolyVDiff]
  | succ n ih =>
    rw [pellPolyV_add_two, pellPolyVDiff]
    linear_combination ih

private lemma coeff_four_mul_X_mul_nonneg (f : Polynomial ℤ)
    (hf : ∀ d : ℕ, 0 ≤ f.coeff d) (d : ℕ) :
    0 ≤ (4 * Polynomial.X * f).coeff d := by
  cases d with
  | zero =>
    rw [mul_assoc, Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_mul_zero, mul_zero]
  | succ k =>
    rw [mul_assoc, Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_mul]
    exact mul_nonneg (by norm_num) (hf k)

private lemma coeff_pellPolyV_nonneg_and_diff (n : ℕ) :
    (∀ d : ℕ, 0 ≤ (pellPolyV n).coeff d) ∧ (∀ d : ℕ, 0 ≤ (pellPolyVDiff n).coeff d) := by
  induction n with
  | zero =>
    refine ⟨fun d ↦ by simp, fun d ↦ ?_⟩
    simp only [pellPolyVDiff, Polynomial.coeff_one]
    split_ifs <;> norm_num
  | succ n ih =>
    have hV : ∀ d : ℕ, 0 ≤ (pellPolyV (n + 1)).coeff d := fun d ↦ by
      rw [pellPolyV_succ_eq_add_diff, Polynomial.coeff_add]
      exact add_nonneg (ih.1 d) (ih.2 d)
    refine ⟨hV, fun d ↦ ?_⟩
    rw [pellPolyVDiff, Polynomial.coeff_add]
    exact add_nonneg (coeff_four_mul_X_mul_nonneg _ hV d) (ih.2 d)

private lemma coeff_pellPolyV_zero_eq (n : ℕ) : (pellPolyV n).coeff 0 = (n : ℤ) := by
  rw [Polynomial.coeff_zero_eq_eval_zero, eval_pellPolyV_eq_pellLucasU]
  simp only [mul_zero, zero_add]
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    rw [pellLucasU_add_two, ih0, ih1]
    push_cast
    ring

private lemma natDegree_pellPolyV_eq (n : ℕ) : (pellPolyV n).natDegree = n - 1 := by
  have hlin : (2 * Polynomial.X + 1 : Polynomial ℤ).natDegree = 1 := by
    rw [show (2 * Polynomial.X + 1 : Polynomial ℤ) =
        Polynomial.C 2 * Polynomial.X + Polynomial.C 1 by rfl,
      Polynomial.natDegree_linear (by norm_num)]
  rw [pellPolyV_def, Polynomial.natDegree_comp, natDegree_pellPolyU, hlin, mul_one]

private lemma coeff_pellPolyV_top_eq {n : ℕ} (hn : 1 ≤ n) :
    (pellPolyV n).coeff (n - 1) = 4 ^ (n - 1) := by
  have hlin_deg : (2 * Polynomial.X + 1 : Polynomial ℤ).natDegree = 1 := by
    rw [show (2 * Polynomial.X + 1 : Polynomial ℤ) =
        Polynomial.C 2 * Polynomial.X + Polynomial.C 1 by rfl,
      Polynomial.natDegree_linear (by norm_num)]
  have hlin_lead : (2 * Polynomial.X + 1 : Polynomial ℤ).leadingCoeff = 2 := by
    rw [show (2 * Polynomial.X + 1 : Polynomial ℤ) =
        Polynomial.C 2 * Polynomial.X + Polynomial.C 1 by rfl,
      Polynomial.leadingCoeff_linear (by norm_num)]
  have hlead : (pellPolyV n).leadingCoeff = 4 ^ (n - 1) := by
    rw [pellPolyV_def, Polynomial.leadingCoeff_comp (by omega), leadingCoeff_pellPolyU hn,
      natDegree_pellPolyU, hlin_lead, ← mul_pow]
    norm_num
  have hdeg : (pellPolyV n).natDegree = n - 1 := natDegree_pellPolyV_eq n
  rw [Polynomial.leadingCoeff, hdeg] at hlead
  exact hlead

private lemma eval_pellPolyV_decomp {n : ℕ} (hn : 1 ≤ n) (m : ℤ) :
    (pellPolyV n).eval m =
      (∑ d ∈ Finset.range (n - 1), (pellPolyV n).coeff d * m ^ d) +
        (4 : ℤ) ^ (n - 1) * m ^ (n - 1) := by
  have hdeg : (pellPolyV n).natDegree < n := by
    rw [natDegree_pellPolyV_eq]
    omega
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 1 := ⟨n - 1, by omega⟩
  have htop := coeff_pellPolyV_top_eq hn
  simp only [Nat.add_sub_cancel] at htop ⊢
  rw [Polynomial.eval_eq_sum_range' hdeg, Finset.sum_range_succ, htop]

/-- Every coefficient of `pellPolyV n` is nonnegative. -/
theorem coeff_pellPolyV_nonneg (n d : ℕ) : 0 ≤ (pellPolyV n).coeff d :=
  (coeff_pellPolyV_nonneg_and_diff n).1 d

/-- Lower bound `(4 : ℤ) ^ (n - 1) * (m₁ : ℤ) ^ (n - 1) ≤ (pellPolyV n).eval (m₁ : ℤ)` for all
`n ≥ 1` and `m₁ : ℕ`. -/
theorem four_pow_le_eval_pellPolyV {n m₁ : ℕ} (hn : 1 ≤ n) :
    (4 : ℤ) ^ (n - 1) * (m₁ : ℤ) ^ (n - 1) ≤ (pellPolyV n).eval (m₁ : ℤ) := by
  rw [eval_pellPolyV_decomp hn (m₁ : ℤ)]
  have hsum : 0 ≤ ∑ d ∈ Finset.range (n - 1), (pellPolyV n).coeff d * (m₁ : ℤ) ^ d :=
    Finset.sum_nonneg fun d _ ↦
      mul_nonneg (coeff_pellPolyV_nonneg n d) (pow_nonneg (Int.natCast_nonneg m₁) d)
  linarith

/-- Strict lower bound `(4 : ℤ) ^ (n - 1) * (m₁ : ℤ) ^ (n - 1) < (pellPolyV n).eval (m₁ : ℤ)`
for all `n ≥ 2` and `m₁ : ℕ`. -/
theorem four_pow_lt_eval_pellPolyV {n m₁ : ℕ} (hn : 2 ≤ n) :
    (4 : ℤ) ^ (n - 1) * (m₁ : ℤ) ^ (n - 1) < (pellPolyV n).eval (m₁ : ℤ) := by
  rw [eval_pellPolyV_decomp (by omega) (m₁ : ℤ)]
  have h0_mem : 0 ∈ Finset.range (n - 1) := Finset.mem_range.mpr (by omega)
  have hterm : ∀ d ∈ Finset.range (n - 1),
      0 ≤ (pellPolyV n).coeff d * (m₁ : ℤ) ^ d := fun d _ ↦
    mul_nonneg (coeff_pellPolyV_nonneg n d) (pow_nonneg (Int.natCast_nonneg m₁) d)
  have h0_le : (pellPolyV n).coeff 0 * (m₁ : ℤ) ^ 0 ≤
      ∑ d ∈ Finset.range (n - 1), (pellPolyV n).coeff d * (m₁ : ℤ) ^ d :=
    Finset.single_le_sum hterm h0_mem
  rw [coeff_pellPolyV_zero_eq, pow_zero, mul_one] at h0_le
  have hn_pos : (0 : ℤ) < (n : ℤ) := Int.natCast_pos.mpr (by omega)
  linarith

/-- Strict positivity `0 < (pellPolyV n).eval (m : ℤ)` for all `n ≥ 1` and `m : ℕ`. -/
theorem eval_pellPolyV_pos {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    0 < (pellPolyV n).eval (m : ℤ) := by
  rw [eval_pellPolyV_decomp hn (m : ℤ)]
  have hsum : 0 ≤ ∑ d ∈ Finset.range (n - 1), (pellPolyV n).coeff d * (m : ℤ) ^ d :=
    Finset.sum_nonneg fun d _ ↦
      mul_nonneg (coeff_pellPolyV_nonneg n d) (pow_nonneg (Int.natCast_nonneg m) d)
  rcases eq_zero_or_pos m with rfl | hm
  · rcases eq_or_ne n 1 with rfl | hn2
    · simp
    · have h0_mem : 0 ∈ Finset.range (n - 1) := Finset.mem_range.mpr (by omega)
      have hterm : ∀ d ∈ Finset.range (n - 1),
          0 ≤ (pellPolyV n).coeff d * (0 : ℤ) ^ d := fun d _ ↦
        mul_nonneg (coeff_pellPolyV_nonneg n d) (pow_nonneg le_rfl d)
      have h0_le := Finset.single_le_sum hterm h0_mem
      rw [coeff_pellPolyV_zero_eq, pow_zero, mul_one] at h0_le
      have hn_ge2 : (2 : ℤ) ≤ (n : ℤ) := by exact_mod_cast (by omega : 2 ≤ n)
      simp only [Nat.cast_zero]
      have hpow_nonneg : (0 : ℤ) ≤ (4 : ℤ) ^ (n - 1) * (0 : ℤ) ^ (n - 1) := by positivity
      linarith
  · have hpow : (1 : ℤ) ≤ (4 : ℤ) ^ (n - 1) * (m : ℤ) ^ (n - 1) := by
      have h1 : (1 : ℤ) ≤ (4 : ℤ) ^ (n - 1) := one_le_pow₀ (by norm_num)
      have h2 : (1 : ℤ) ≤ (m : ℤ) ^ (n - 1) := one_le_pow₀ (by exact_mod_cast hm)
      nlinarith
    linarith

/-- Strict monotonicity `(pellPolyV n).eval (m : ℤ) < (pellPolyV (n + 1)).eval (m : ℤ)` for all
`n, m : ℕ`. -/
theorem eval_pellPolyV_lt_succ (n m : ℕ) :
    (pellPolyV n).eval (m : ℤ) < (pellPolyV (n + 1)).eval (m : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [eval_pellPolyV_add_two]
    have hpos : 0 < (pellPolyV (n + 1)).eval (m : ℤ) := eval_pellPolyV_pos (Nat.succ_pos n) m
    have hm_nonneg : (0 : ℤ) ≤ m := Int.natCast_nonneg m
    nlinarith

/-- Strict multiplicative step bound
`4 * (m : ℤ) * (pellPolyV n).eval (m : ℤ) < (pellPolyV (n + 1)).eval (m : ℤ)` for all `n ≥ 1`
and `m : ℕ`. -/
theorem four_mul_eval_pellPolyV_lt_succ {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    4 * (m : ℤ) * (pellPolyV n).eval (m : ℤ) < (pellPolyV (n + 1)).eval (m : ℤ) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 1 := ⟨n - 1, by omega⟩
  rw [eval_pellPolyV_add_two]
  have hlt := eval_pellPolyV_lt_succ k m
  have hpos : 0 < (pellPolyV (k + 1)).eval (m : ℤ) := eval_pellPolyV_pos (Nat.succ_pos k) m
  linarith

/-- Lower bound `(m₁ : ℤ) * (pellPolyV n).eval (m₁ : ℤ) ≤ (mₙ : ℤ)` for all `n ≥ 1`. -/
theorem m1_mul_vn_le_mn {Δ : ℕ} {a₁ : Pell.Solution₁ (2 * (Δ : ℤ))}
    (ha₁ : Pell.IsFundamental a₁) {n : ℕ} (hn : 1 ≤ n) :
    let m₁ := (a₁.x.natAbs - 1) / 2
    let mₙ := ((a₁ ^ n).x.natAbs - 1) / 2
    (m₁ : ℤ) * (pellPolyV n).eval (m₁ : ℤ) ≤ (mₙ : ℤ) := by
  intro m₁ mₙ
  have hx₁_pos : 0 < a₁.x := zero_lt_one.trans ha₁.1
  have hx₁ := x_eq_two_mul_half_add_one_succ hx₁_pos
  have hxₙ := x_eq_two_mul_half_add_one_succ (Pell.Solution₁.x_pow_pos hx₁_pos n)
  have hmul := pellTwinPolyM_mul_add_one_int a₁ n hx₁ hxₙ
  set V := (pellPolyV n).eval (m₁ : ℤ)
  have hV : 1 ≤ V := eval_pellPolyV_pos hn m₁
  by_contra! hlt
  have hle : (mₙ : ℤ) + 1 ≤ (m₁ : ℤ) * V := by omega
  have hsq : ((mₙ : ℤ) + 1) ^ 2 ≤ ((m₁ : ℤ) * V) ^ 2 := by nlinarith
  have hsq_gt : ((m₁ : ℤ) * V) ^ 2 < ((mₙ : ℤ) + 1) ^ 2 := by
    have hm1_nonneg : (0 : ℤ) ≤ m₁ := Int.natCast_nonneg m₁
    have hV2 : 0 < V ^ 2 := sq_pos_of_pos (by omega)
    nlinarith
  omega

/-- Strict upper bound `(mₙ : ℤ) < (m₁ + 1 : ℤ) * (pellPolyV n).eval (m₁ : ℤ)` for all
`n ≥ 1`. -/
theorem mn_lt_m1_add_one_mul_vn {Δ : ℕ} {a₁ : Pell.Solution₁ (2 * (Δ : ℤ))}
    (ha₁ : Pell.IsFundamental a₁) {n : ℕ} (hn : 1 ≤ n) :
    let m₁ := (a₁.x.natAbs - 1) / 2
    let mₙ := ((a₁ ^ n).x.natAbs - 1) / 2
    (mₙ : ℤ) < (m₁ + 1 : ℤ) * (pellPolyV n).eval (m₁ : ℤ) := by
  intro m₁ mₙ
  have hx₁_pos : 0 < a₁.x := zero_lt_one.trans ha₁.1
  have hx₁ := x_eq_two_mul_half_add_one_succ hx₁_pos
  have hxₙ := x_eq_two_mul_half_add_one_succ (Pell.Solution₁.x_pow_pos hx₁_pos n)
  have hmul := pellTwinPolyM_mul_add_one_int a₁ n hx₁ hxₙ
  set V := (pellPolyV n).eval (m₁ : ℤ)
  have hV : 1 ≤ V := eval_pellPolyV_pos hn m₁
  by_contra! hle
  have hpos : 0 < ((m₁ : ℤ) + 1) * V := by positivity
  have hsq : (((m₁ : ℤ) + 1) * V) ^ 2 ≤ (mₙ : ℤ) ^ 2 := by nlinarith
  have hsq_lt : (mₙ : ℤ) ^ 2 < (((m₁ : ℤ) + 1) * V) ^ 2 := by
    have hm1_nonneg : (0 : ℤ) ≤ m₁ := Int.natCast_nonneg m₁
    have hmn_nonneg : (0 : ℤ) ≤ mₙ := Int.natCast_nonneg mₙ
    have hV2 : 0 < V ^ 2 := sq_pos_of_pos (by omega)
    nlinarith
  omega

/-- Power lower bound `4 ^ (n - 1) * m₁ ^ n ≤ mₙ` in `ℕ` for all `n ≥ 1`. -/
theorem four_pow_mul_m1_pow_le_mn {Δ : ℕ} {a₁ : Pell.Solution₁ (2 * (Δ : ℤ))}
    (ha₁ : Pell.IsFundamental a₁) {n : ℕ} (hn : 1 ≤ n) :
    let m₁ := (a₁.x.natAbs - 1) / 2
    let mₙ := ((a₁ ^ n).x.natAbs - 1) / 2
    4 ^ (n - 1) * m₁ ^ n ≤ mₙ := by
  intro m₁ mₙ
  have hV := four_pow_le_eval_pellPolyV (m₁ := m₁) hn
  have hmn := m1_mul_vn_le_mn ha₁ hn
  dsimp only at hmn
  zify
  have hexp : (4 : ℤ) ^ (n - 1) * (m₁ : ℤ) ^ n =
      (m₁ : ℤ) * ((4 : ℤ) ^ (n - 1) * (m₁ : ℤ) ^ (n - 1)) := by
    nth_rw 2 [show n = (n - 1) + 1 by omega]
    rw [pow_succ]
    ring
  rw [hexp]
  have hm1_nonneg : (0 : ℤ) ≤ m₁ := Int.natCast_nonneg m₁
  exact (mul_le_mul_of_nonneg_left hV hm1_nonneg).trans hmn

/-- Strict power lower bound `4 ^ (n - 1) * m₁ ^ n < mₙ` in `ℕ` for all `n ≥ 2`. -/
theorem four_pow_mul_m1_pow_lt_mn {Δ : ℕ} {a₁ : Pell.Solution₁ (2 * (Δ : ℤ))}
    (ha₁ : Pell.IsFundamental a₁) {n : ℕ} (hn : 2 ≤ n) :
    let m₁ := (a₁.x.natAbs - 1) / 2
    let mₙ := ((a₁ ^ n).x.natAbs - 1) / 2
    4 ^ (n - 1) * m₁ ^ n < mₙ := by
  intro m₁ mₙ
  have hm1_pos : 1 ≤ m₁ := one_le_half_of_isFundamental ha₁
  have hV := four_pow_lt_eval_pellPolyV (m₁ := m₁) hn
  have hmn := m1_mul_vn_le_mn ha₁ (n := n) (by omega)
  dsimp only at hmn
  zify
  have hexp : (4 : ℤ) ^ (n - 1) * (m₁ : ℤ) ^ n =
      (m₁ : ℤ) * ((4 : ℤ) ^ (n - 1) * (m₁ : ℤ) ^ (n - 1)) := by
    nth_rw 2 [show n = (n - 1) + 1 by omega]
    rw [pow_succ]
    ring
  rw [hexp]
  have hm1_zpos : (0 : ℤ) < m₁ := Int.natCast_pos.mpr hm1_pos
  exact (mul_lt_mul_of_pos_left hV hm1_zpos).trans_le hmn

/-- Boundary counterexample at `n = 1` for the strict power bound: for `Δ = 1 ∈ pellDeltaFinset 3`
and fundamental solution `a₁ = (3, 2)` (`m₁ = 1 ∈ twinSmoothSet 3`), at `n = 1` we have `m₁ = 1`,
`mₙ = 1`, and `mₙ = 4 ^ (1 - 1) * m₁ ^ 1`, so `¬ (4 ^ (1 - 1) * m₁ ^ 1 < mₙ)`. -/
theorem exists_lemma5_strict_counterexample_at_one :
    ∃ (Δ : ℕ) (a₁ : Pell.Solution₁ (2 * (Δ : ℤ))) (n : ℕ),
      Δ ∈ pellDeltaFinset 3 ∧ Pell.IsFundamental a₁ ∧ n = 1 ∧
        let m₁ := (a₁.x.natAbs - 1) / 2
        let mₙ := ((a₁ ^ n).x.natAbs - 1) / 2
        m₁ ∈ twinSmoothSet 3 ∧ m₁ = 1 ∧ mₙ = 1 ∧ mₙ = 4 ^ (n - 1) * m₁ ^ n ∧
          ¬ (4 ^ (n - 1) * m₁ ^ n < mₙ) := by
  have h1_mem : 1 ∈ pellDeltaFinset 3 :=
    mem_pellDeltaFinset.mpr ⟨squarefree_one, isSmoothNat_one 3, by decide⟩
  set a₁ : Pell.Solution₁ (2 * (1 : ℤ)) := Pell.Solution₁.mk 3 2 (by norm_num)
  have ha₁ : Pell.IsFundamental a₁ := by
    refine ⟨by decide, by decide, fun {b} hb ↦ ?_⟩
    by_contra! hlt
    have hax3 : a₁.x = 3 := rfl
    have hb2 : b.x = 2 := by omega
    have hbp := b.prop
    rw [hb2, ← Int.natAbs_sq b.y] at hbp
    have hy2 : b.y.natAbs ^ 2 * 2 = 3 := by
      exact_mod_cast (by linear_combination -hbp : ((b.y.natAbs : ℤ) ^ 2 * 2 = 3))
    have hy_le : b.y.natAbs ≤ 1 := by nlinarith
    interval_cases b.y.natAbs <;> simp at hy2
  have hm1_twin : 1 ∈ twinSmoothSet 3 :=
    mem_twinSmoothSet.mpr (isTwinSmooth_two_one.mono (by decide : 2 ≤ 3))
  refine ⟨1, a₁, 1, h1_mem, ha₁, rfl, ?_⟩
  simpa [a₁] using hm1_twin

end SizeBounds

/-! ### Bitlength Upper Bounds, Table 1 Verification, and Index Upper Bound -/

section BitlengthAndIndexBounds

/-- Upper bound `4 ^ (n - 1) * m₁ ^ n < R` deduced from `mₙ < R` for `n ≥ 2`. -/
theorem m1_lt_of_mn_lt {Δ n R : ℕ}
    {a₁ : Pell.Solution₁ (2 * (Δ : ℤ))} (ha₁ : Pell.IsFundamental a₁) (hn : 2 ≤ n) :
    let m₁ := (a₁.x.natAbs - 1) / 2
    let mₙ := ((a₁ ^ n).x.natAbs - 1) / 2
    mₙ < R → 4 ^ (n - 1) * m₁ ^ n < R := by
  intro m₁ mₙ hR
  exact (four_pow_mul_m1_pow_lt_mn ha₁ hn).trans hR

/-- Bitlength upper bound for `n ≥ 2`: if `mₙ < 2 ^ b`, then
`bitLength m₁ ≤ (b + 2 + n - 1) / n - 2`. -/
theorem bitLength_m1_le_of_mn_lt_two_pow {Δ n b : ℕ}
    {a₁ : Pell.Solution₁ (2 * (Δ : ℤ))} (ha₁ : Pell.IsFundamental a₁) (hn : 2 ≤ n) :
    let m₁ := (a₁.x.natAbs - 1) / 2
    let mₙ := ((a₁ ^ n).x.natAbs - 1) / 2
    mₙ < 2 ^ b → bitLength m₁ ≤ (b + 2 + n - 1) / n - 2 := by
  intro m₁ mₙ hmb
  have hm1_pos : 1 ≤ m₁ := one_le_half_of_isFundamental ha₁
  have hlt : 4 ^ (n - 1) * m₁ ^ n < 2 ^ b := m1_lt_of_mn_lt ha₁ hn hmb
  set k := Nat.log 2 m₁
  have hk_pow : 2 ^ k ≤ m₁ := Nat.pow_log_le_self 2 (by omega)
  have hpow2 : 2 ^ (2 * (n - 1) + n * k) < 2 ^ b := by
    calc 2 ^ (2 * (n - 1) + n * k)
        = (2 ^ 2) ^ (n - 1) * (2 ^ k) ^ n := by rw [pow_add, pow_mul, mul_comm n k, pow_mul]
      _ = 4 ^ (n - 1) * (2 ^ k) ^ n := by norm_num
      _ ≤ 4 ^ (n - 1) * m₁ ^ n := by gcongr
      _ < 2 ^ b := hlt
  have hexp_lt : 2 * (n - 1) + n * k < b :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow2
  have hmul_le : (k + 2) * n ≤ b + 1 := by
    have h2n : 2 * (n - 1) + 2 = 2 * n := by omega
    nlinarith
  have hdiv1 : k + 2 ≤ (b + 1) / n :=
    (Nat.le_div_iff_mul_le (by omega : 0 < n)).mpr hmul_le
  have hdiv2 : (b + 2 + n - 1) / n = (b + 1) / n + 1 := by
    rw [show b + 2 + n - 1 = (b + 1) + n by omega, Nat.add_div_right (b + 1) (by omega)]
  rw [bitLength_def]
  omega

/-- Bitlength upper bound at `n = 1`: if `m₁ < 2 ^ b`, then
`bitLength m₁ ≤ b` (and `b = (b + 2 + 1 - 1) / 1 - 2`). -/
theorem bitLength_m1_le_of_m1_lt_two_pow {Δ b : ℕ}
    {a₁ : Pell.Solution₁ (2 * (Δ : ℤ))} (ha₁ : Pell.IsFundamental a₁) :
    let m₁ := (a₁.x.natAbs - 1) / 2
    m₁ < 2 ^ b → bitLength m₁ ≤ b ∧ b = (b + 2 + 1 - 1) / 1 - 2 := by
  intro m₁ hm1b
  have hm1_pos : 1 ≤ m₁ := one_le_half_of_isFundamental ha₁
  have hlog : Nat.log 2 m₁ < b := Nat.log_lt_of_lt_pow (by omega) hm1b
  rw [bitLength_def]
  omega

/-- Unified bitlength upper bound for all `1 ≤ n`: if `mₙ < 2 ^ b`, then
`bitLength m₁ ≤ (b + 2 + n - 1) / n - 2`. -/
theorem bitLength_m1_le_of_mn_lt_two_pow_of_one_le {Δ n b : ℕ}
    {a₁ : Pell.Solution₁ (2 * (Δ : ℤ))} (ha₁ : Pell.IsFundamental a₁) (hn : 1 ≤ n) :
    let m₁ := (a₁.x.natAbs - 1) / 2
    let mₙ := ((a₁ ^ n).x.natAbs - 1) / 2
    mₙ < 2 ^ b → bitLength m₁ ≤ (b + 2 + n - 1) / n - 2 := by
  intro m₁ mₙ hmb
  rcases eq_or_ne n 1 with rfl | hn1
  · have hm1_eq : mₙ = m₁ := by dsimp [m₁, mₙ]; rw [pow_one]
    obtain ⟨hle, _⟩ := bitLength_m1_le_of_m1_lt_two_pow ha₁ (hm1_eq ▸ hmb)
    exact hle.trans (by omega)
  · exact bitLength_m1_le_of_mn_lt_two_pow ha₁ (by omega) hmb

private lemma nat_ceil_natCast_div {a n : ℕ} (ha : 1 ≤ a) (hn : 1 ≤ n) :
    Nat.ceil ((a : ℚ) / (n : ℚ)) = (a + n - 1) / n := by
  set q := (a + n - 1) / n
  set r := (a + n - 1) % n
  have hdiv : n * q + r = a + n - 1 := Nat.div_add_mod (a + n - 1) n
  have hmod : r < n := Nat.mod_lt (a + n - 1) (by omega)
  have hq_pos : 1 ≤ q := Nat.div_pos (by omega) (by omega)
  rw [Nat.ceil_eq_iff (by omega)]
  have hdiv_z : (n : ℤ) * q + r + 1 = a + n := by
    exact_mod_cast (by omega : n * q + r + 1 = a + n)
  have h1 : (q - 1) * n < a := by
    zify [hq_pos]
    nlinarith
  have h2 : a ≤ q * n := by
    zify
    nlinarith
  have h1q : ((q - 1 : ℕ) : ℚ) < (a : ℚ) / (n : ℚ) := by
    rw [lt_div_iff₀ (by positivity)]
    exact_mod_cast h1
  have h2q : (a : ℚ) / (n : ℚ) ≤ (q : ℚ) := by
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast h2
  exact ⟨h1q, h2q⟩

/-- Non-truncation guard for the ceiling bitlength formula: whenever `1 ≤ n` and `mₙ < 2 ^ b`
for a fundamental solution `a₁`, `2 < Nat.ceil ((b + 2 : ℚ) / (n : ℚ))` holds, so natural-number
subtraction in `Nat.ceil ((b + 2 : ℚ) / (n : ℚ)) - 2` never saturates at `0`. -/
theorem two_lt_ceil_of_mn_lt_two_pow {Δ n b : ℕ}
    {a₁ : Pell.Solution₁ (2 * (Δ : ℤ))} (ha₁ : Pell.IsFundamental a₁) (hn : 1 ≤ n) :
    let mₙ := ((a₁ ^ n).x.natAbs - 1) / 2
    mₙ < 2 ^ b → 2 < Nat.ceil ((b + 2 : ℚ) / (n : ℚ)) := by
  intro mₙ hmb
  set m₁ := (a₁.x.natAbs - 1) / 2
  have hm1_pos : 1 ≤ m₁ := one_le_half_of_isFundamental ha₁
  have hpow2 : 2 ^ (2 * (n - 1)) < 2 ^ b := by
    calc 2 ^ (2 * (n - 1))
        = (2 ^ 2) ^ (n - 1) * 1 ^ n := by rw [pow_mul, one_pow, mul_one]
      _ = 4 ^ (n - 1) * 1 ^ n := by norm_num
      _ ≤ 4 ^ (n - 1) * m₁ ^ n := by gcongr
      _ ≤ mₙ := four_pow_mul_m1_pow_le_mn ha₁ hn
      _ < 2 ^ b := hmb
  have hexp_lt : 2 * (n - 1) < b :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow2
  have hceil : Nat.ceil (((b + 2 : ℕ) : ℚ) / (n : ℚ)) = (b + 2 + n - 1) / n :=
    nat_ceil_natCast_div (by omega) hn
  have h3_le : 3 ≤ (b + 2 + n - 1) / n :=
    (Nat.le_div_iff_mul_le hn).mpr (by omega)
  rw [show (b : ℚ) + 2 = ((b + 2 : ℕ) : ℚ) by push_cast; rfl, hceil]
  omega

/-- Rational-ceiling bitlength upper bound for all `1 ≤ n`: if `mₙ < 2 ^ b`, then
`bitLength m₁ ≤ Nat.ceil ((b + 2 : ℚ) / (n : ℚ)) - 2`. -/
theorem bitLength_m1_ceil_le_of_mn_lt_two_pow {Δ n b : ℕ}
    {a₁ : Pell.Solution₁ (2 * (Δ : ℤ))} (ha₁ : Pell.IsFundamental a₁) (hn : 1 ≤ n) :
    let m₁ := (a₁.x.natAbs - 1) / 2
    let mₙ := ((a₁ ^ n).x.natAbs - 1) / 2
    mₙ < 2 ^ b → bitLength m₁ ≤ Nat.ceil ((b + 2 : ℚ) / (n : ℚ)) - 2 := by
  intro m₁ mₙ hmb
  have hle := bitLength_m1_le_of_mn_lt_two_pow_of_one_le ha₁ hn hmb
  have hceil : Nat.ceil (((b + 2 : ℕ) : ℚ) / (n : ℚ)) = (b + 2 + n - 1) / n :=
    nat_ceil_natCast_div (by omega) hn
  rw [show (b : ℚ) + 2 = ((b + 2 : ℕ) : ℚ) by push_cast; rfl, hceil]
  exact hle

private lemma table1_entry (k val : ℕ) (hk : 1 ≤ k) (hval : (258 + k - 1) / k - 2 = val) :
    Nat.ceil ((258 : ℚ) / (k : ℚ)) - 2 = val := by
  rw [show (258 : ℚ) = ((258 : ℕ) : ℚ) by norm_num, nat_ceil_natCast_div (by decide) hk, hval]

/-- Exact verification of all 12 entries of the `b = 256` maximal bitlength table
`⌈(256 + 2) / n⌉ - 2` for `n ∈ {1, ..., 12}`:
`256, 127, 84, 63, 50, 41, 35, 31, 27, 24, 22, 20`. -/
theorem table1_m1_bitlength_bounds :
    Nat.ceil ((258 : ℚ) / 1) - 2 = 256 ∧
    Nat.ceil ((258 : ℚ) / 2) - 2 = 127 ∧
    Nat.ceil ((258 : ℚ) / 3) - 2 = 84 ∧
    Nat.ceil ((258 : ℚ) / 4) - 2 = 63 ∧
    Nat.ceil ((258 : ℚ) / 5) - 2 = 50 ∧
    Nat.ceil ((258 : ℚ) / 6) - 2 = 41 ∧
    Nat.ceil ((258 : ℚ) / 7) - 2 = 35 ∧
    Nat.ceil ((258 : ℚ) / 8) - 2 = 31 ∧
    Nat.ceil ((258 : ℚ) / 9) - 2 = 27 ∧
    Nat.ceil ((258 : ℚ) / 10) - 2 = 24 ∧
    Nat.ceil ((258 : ℚ) / 11) - 2 = 22 ∧
    Nat.ceil ((258 : ℚ) / 12) - 2 = 20 := by
  refine ⟨table1_entry 1 256 (by decide) (by decide),
    table1_entry 2 127 (by decide) (by decide),
    table1_entry 3 84 (by decide) (by decide),
    table1_entry 4 63 (by decide) (by decide),
    table1_entry 5 50 (by decide) (by decide),
    table1_entry 6 41 (by decide) (by decide),
    table1_entry 7 35 (by decide) (by decide),
    table1_entry 8 31 (by decide) (by decide),
    table1_entry 9 27 (by decide) (by decide),
    table1_entry 10 24 (by decide) (by decide),
    table1_entry 11 22 (by decide) (by decide),
    table1_entry 12 20 (by decide) (by decide)⟩

/-- Operational `bitLength m₁` bounds for `b = 256` and `1 ≤ n ≤ 12` when `mₙ < 2 ^ 256`. -/
theorem bitLength_m1_le_table1 {Δ n : ℕ}
    {a₁ : Pell.Solution₁ (2 * (Δ : ℤ))} (ha₁ : Pell.IsFundamental a₁)
    (hn1 : 1 ≤ n) (hn12 : n ≤ 12) :
    let m₁ := (a₁.x.natAbs - 1) / 2
    let mₙ := ((a₁ ^ n).x.natAbs - 1) / 2
    mₙ < 2 ^ 256 →
      bitLength m₁ ≤
        match n with
        | 1 => 256
        | 2 => 127
        | 3 => 84
        | 4 => 63
        | 5 => 50
        | 6 => 41
        | 7 => 35
        | 8 => 31
        | 9 => 27
        | 10 => 24
        | 11 => 22
        | 12 => 20
        | _ => 0 := by
  intro m₁ mₙ hmb
  have hle := bitLength_m1_le_of_mn_lt_two_pow_of_one_le ha₁ hn1 hmb
  interval_cases n <;> omega

/-- Rational upper bound `(n : ℚ) ≤ ((B : ℚ) + 1) / 2` on the Pell solution index `n`
yielding a twin `B`-smooth pair `(m, m + 1)`. -/
theorem pell_nth_sol_index_le_add_one_div_two_rat {B Δ m n : ℕ}
    {a₁ : Pell.Solution₁ (2 * (Δ : ℤ))} (ha₁ : Pell.IsFundamental a₁)
    (hx : (a₁ ^ n).x = 2 * (m : ℤ) + 1) (hm : IsTwinSmooth B m) :
    (n : ℚ) ≤ ((B : ℚ) + 1) / 2 := by
  have hnat : n ≤ (B + 1) / 2 := pell_nth_sol_index_le_add_one_div_two ha₁ hx hm
  have hmul : 2 * n ≤ B + 1 := by omega
  have hq : (2 : ℚ) * (n : ℚ) ≤ (B : ℚ) + 1 := by exact_mod_cast hmul
  linarith

/-- Natural-number upper bound `n ≤ (B + 1) / 2` on the Pell solution index `n` when
`mₙ = ((a₁ ^ n).x.natAbs - 1) / 2` belongs to `twinSmoothSet B`. -/
theorem pell_nth_sol_index_le_add_one_div_two_nat {B Δ n : ℕ}
    {a₁ : Pell.Solution₁ (2 * (Δ : ℤ))} (ha₁ : Pell.IsFundamental a₁) :
    let mₙ := ((a₁ ^ n).x.natAbs - 1) / 2
    mₙ ∈ twinSmoothSet B → n ≤ (B + 1) / 2 := by
  intro mₙ hmₙ
  rw [mem_twinSmoothSet] at hmₙ
  have hxₙ := x_eq_two_mul_half_add_one_succ (Pell.Solution₁.x_pow_pos (zero_lt_one.trans ha₁.1) n)
  exact pell_nth_sol_index_le_add_one_div_two ha₁ hxₙ hmₙ

/-- General index upper bound `(n : ℚ) ≤ ((B : ℚ) + 1) / 2 ∧ n ≤ (B + 1) / 2` for any positive
solution `a` (`0 < a.x`, `0 < a.y`) to `x ^ 2 - 2 * Δ * y ^ 2 = 1` (`¬ IsSquare (2 * Δ)`) whose
`n`-th power yields a twin `B`-smooth pair `(m, m + 1)`. -/
theorem pell_nth_sol_index_le_add_one_div_two_of_pos {B Δ m n : ℕ}
    (hnsq : ¬ IsSquare (2 * (Δ : ℤ))) {a : Pell.Solution₁ (2 * (Δ : ℤ))}
    (hax : 0 < a.x) (hay : 0 < a.y)
    (hx : (a ^ n).x = 2 * (m : ℤ) + 1) (hm : IsTwinSmooth B m) :
    (n : ℚ) ≤ ((B : ℚ) + 1) / 2 ∧ n ≤ (B + 1) / 2 := by
  have hΔ_pos : 0 < 2 * (Δ : ℤ) := by
    by_contra! hle
    have hΔ0 : Δ = 0 := by omega
    rw [hΔ0, Nat.cast_zero, mul_zero] at hnsq
    exact hnsq ⟨0, rfl⟩
  set fund := pellFundSol (2 * (Δ : ℤ)) hΔ_pos hnsq
  have hfund := pellFundSol_isFundamental (2 * (Δ : ℤ)) hΔ_pos hnsq
  obtain ⟨k, ⟨hk1, hakeq⟩, _⟩ := eq_pellNthSol_of_pos hΔ_pos hnsq hax hay
  rw [pellNthSol_def] at hakeq
  have hpow : (fund ^ (k * n)).x = 2 * (m : ℤ) + 1 := by
    rw [pow_mul, ← hakeq, hx]
  have hkn : k * n ≤ (B + 1) / 2 :=
    pell_nth_sol_index_le_add_one_div_two hfund hpow hm
  have hnat : n ≤ (B + 1) / 2 := (Nat.le_mul_of_pos_left n hk1).trans hkn
  have hmul : 2 * n ≤ B + 1 := by omega
  have hq : (2 : ℚ) * (n : ℚ) ≤ (B : ℚ) + 1 := by exact_mod_cast hmul
  exact ⟨by linarith, hnat⟩

end BitlengthAndIndexBounds

end Papers.arxiv_2211_04315
