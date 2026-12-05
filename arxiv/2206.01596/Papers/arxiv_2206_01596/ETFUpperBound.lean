module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Beata Derȩgowska, Matthew Fickus, Simon
   Foucart, Barbara Lewandowska, "On the value of the fifth maximal projection constant",
   arXiv:2206.01596v2, https://arxiv.org/abs/2206.01596v2, DOI:
   https://doi.org/10.1016/j.jfa.2022.109634. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.EquiangularTightFrame.Basic
public import Papers.arxiv_2206_01596.ChalmersLewicki

/-!
# Equiangular Tight Frame Upper Bound for Maximal Relative Projection Constants

This module formalizes the equiangular tight frame (ETF) upper bound `etfProjectionBound`
($\delta_{m, n}$) for the maximal real relative projection constant
`NormedSpace.maxRelProjConst m n` ($\lambda(m, n)$) of $m$-dimensional subspaces of
$\ell_\infty^n(\mathbb{R})$, its strict domination by $\sqrt{m}$ for $n \ge m > 1$, the
self-contained Appendix characterization of equality in the Chalmers–Lewicki variational problem,
and the resulting equivalence with existence of real unit-norm equiangular tight frames of size $n$
in $\mathbb{R}^m$.

## Main declarations

- `Papers.«arxiv-2206.01596».etfProjectionBound`: the ETF projection bound
  `((m : ℝ) / n) * (1 + Real.sqrt (((n - 1 : ℝ) * (n - m : ℝ)) / m))` ($\delta_{m, n}$), together
  with `etfProjectionBound_def`, `etfProjectionBound_self`, `etfProjectionBound_one`,
  `etfProjectionBound_nonneg`, `one_lt_etfProjectionBound`, `etfProjectionBound_eq_alt`,
  `etfProjectionBound_eq_of_welch`, and `etfProjectionBound_eq_of_welch_inv`.
- `Papers.«arxiv-2206.01596».etfProjectionBound_lt_sqrt` and
  `Papers.«arxiv-2206.01596».etfProjectionBound_one_eq_sqrt`: strict domination
  $\delta_{m, n} < \sqrt{m}$ for $1 < m \le n$ and its sharpness at $m = 1$.
- `Papers.«arxiv-2206.01596».chalmersLewickiObjective_le_etfProjectionBound`,
  `Papers.«arxiv-2206.01596».maxRelProjConst_le_etfProjectionBound`, and
  `Papers.«arxiv-2206.01596».maxRelProjConst_eq_etfProjectionBound_iff_exists_rowOrthonormal`:
  universal upper bound and row-orthonormal Gram-matrix equality characterization.
- `Papers.«arxiv-2206.01596».maxRelProjConst_eq_etfProjectionBound_iff_exists_unit_isETF` and
  `Papers.«arxiv-2206.01596».maxRelProjConst_eq_etfProjectionBound_iff_exists_isETF`:
  equivalence between $\lambda(m, n) = \delta_{m, n}$ and existence of a real unit-norm
  equiangular tight frame of $n$ vectors in $\mathbb{R}^m$.
- `Papers.«arxiv-2206.01596».etfProjectionBound_two_three`,
  `Papers.«arxiv-2206.01596».maxRelProjConst_two_three_eq_etfProjectionBound`, and
  `Papers.«arxiv-2206.01596».maxRelProjConst_two_five_lt_etfProjectionBound`:
  concrete attainment and strict-inequality witnesses at `(2, 3)` and `(2, 5)`.

## Source correspondence

From `main.tex`:

- `\label{ETFs}`: `etfProjectionBound`, `maxRelProjConst_le_etfProjectionBound`,
  `maxRelProjConst_eq_etfProjectionBound_iff_exists_unit_isETF`,
  `maxRelProjConst_eq_etfProjectionBound_iff_exists_isETF`.
- `\label{RemGam}`: `etfProjectionBound_lt_sqrt`, `etfProjectionBound_one_eq_sqrt`.
- `\label{PropEquiv}`: `chalmersLewickiObjective_le_etfProjectionBound`,
  `maxRelProjConst_le_etfProjectionBound`,
  `maxRelProjConst_eq_etfProjectionBound_iff_exists_rowOrthonormal`.

## Formalization notes

In the Appendix proof of `\label{PropEquiv}` (`main.tex` line 963), the fourth displayed line has
a typographical `+` in place of multiplication between the two square roots; the subsequent line
(line 965) restores the intended product. In addition, the Appendix proof implicitly uses the
strict positivity $t_i > 0$ and $(U^\top U)_{ii} > 0$ for all $i$ to justify
$(T \mathrm{sgn}(U^\top U) T)_{ii} = t_i^2$, the non-vanishing of off-diagonal Gram entries
$(U^\top U)_{ij}$ for $i \neq j$, and the constancy of $\mu_h$; all of these steps are proved
explicitly here.
-/

public section

namespace Papers.arxiv_2206_01596

open NormedSpace
open scoped InnerProductSpace Matrix

/-! ### The ETF projection bound `δ_{m, n}` and algebraic identities -/

section ETFProjectionBound

/-- The **equiangular tight frame projection bound**
`δ_{m, n} = (m / n) * (1 + √((n - 1) * (n - m) / m))`. -/
noncomputable def etfProjectionBound (m n : ℕ) : ℝ :=
  ((m : ℝ) / n) * (1 + Real.sqrt (((n - 1 : ℝ) * (n - m : ℝ)) / m))

/-- Defining formula for `etfProjectionBound`. -/
theorem etfProjectionBound_def (m n : ℕ) :
    etfProjectionBound m n =
      ((m : ℝ) / n) * (1 + Real.sqrt (((n - 1 : ℝ) * (n - m : ℝ)) / m)) :=
  (rfl)

/-- At `m = n` with `1 ≤ m`, the ETF projection bound equals `1`. -/
theorem etfProjectionBound_self {m : ℕ} (hm : 1 ≤ m) : etfProjectionBound m m = 1 := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [etfProjectionBound_def, sub_self, mul_zero, zero_div, Real.sqrt_zero, add_zero, mul_one,
    div_self hm0]

/-- At `m = 1` with `1 ≤ n`, the ETF projection bound equals `1`. -/
theorem etfProjectionBound_one {n : ℕ} (hn : 1 ≤ n) : etfProjectionBound 1 n = 1 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn]
  rw [etfProjectionBound_def]
  simp only [Nat.cast_one, div_one, Real.sqrt_mul_self hn1]
  field_simp [hn0]; ring

/-- The ETF projection bound is always nonnegative. -/
theorem etfProjectionBound_nonneg {m n : ℕ} : 0 ≤ etfProjectionBound m n := by
  rw [etfProjectionBound_def]; positivity

/-- For `1 < m` and `m < n`, the ETF projection bound strictly exceeds `1`. -/
theorem one_lt_etfProjectionBound {m n : ℕ} (hm : 1 < m) (hmn : m < n) :
    1 < etfProjectionBound m n := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hnm_pos : (0 : ℝ) < (n : ℝ) - m := by linarith [show (m : ℝ) < n by exact_mod_cast hmn]
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith [show (1 : ℝ) < m by exact_mod_cast hm]
  rw [etfProjectionBound_def]
  have hlt : ((n : ℝ) - m) / m < Real.sqrt (((n - 1 : ℝ) * (n - m : ℝ)) / m) := by
    rw [Real.lt_sqrt (div_nonneg hnm_pos.le hm_pos.le)]
    have hdiff : ((n - 1 : ℝ) * (n - m : ℝ)) / m - (((n : ℝ) - m) / m) ^ 2 =
        ((n : ℝ) - m) * (n : ℝ) * ((m : ℝ) - 1) / (m : ℝ) ^ 2 := by
      field_simp [hm_pos.ne']; ring
    linarith [show 0 < ((n : ℝ) - m) * (n : ℝ) * ((m : ℝ) - 1) / (m : ℝ) ^ 2 by positivity]
  have h1 : (n : ℝ) / m < 1 + Real.sqrt (((n - 1 : ℝ) * (n - m : ℝ)) / m) := by
    linarith [show (n : ℝ) / m = 1 + ((n : ℝ) - m) / m by field_simp [hm_pos.ne']; ring]
  calc (1 : ℝ) = ((m : ℝ) / n) * ((n : ℝ) / m) := by field_simp [hm_pos.ne', hn_pos.ne']
    _ < ((m : ℝ) / n) * (1 + Real.sqrt (((n - 1 : ℝ) * (n - m : ℝ)) / m)) :=
        mul_lt_mul_of_pos_left h1 (div_pos hm_pos hn_pos)

/-- Alternative square-root decomposition of `etfProjectionBound m n` for `1 ≤ m ≤ n`:
`δ_{m, n} = m / n + √(1 - 1 / n) * √(m - m ^ 2 / n)`. -/
theorem etfProjectionBound_eq_alt {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    etfProjectionBound m n =
      (m : ℝ) / n + Real.sqrt (1 - 1 / (n : ℝ)) * Real.sqrt ((m : ℝ) - (m : ℝ) ^ 2 / n) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    linarith [show (1 : ℝ) ≤ n by exact_mod_cast le_trans hm hmn]
  have hP : (0 : ℝ) ≤ 1 - 1 / (n : ℝ) := by
    rw [show 1 - 1 / (n : ℝ) = ((n : ℝ) - 1) / n by field_simp [hn_pos.ne']]; positivity
  rw [etfProjectionBound_def, mul_add, mul_one, ← Real.sqrt_mul hP]
  congr 1
  rw [← Real.sqrt_sq (div_nonneg hm_pos.le hn_pos.le), ← Real.sqrt_mul (sq_nonneg _)]
  congr 1; field_simp [hm_pos.ne', hn_pos.ne']

/-- Welch-coherence form of `etfProjectionBound m n` for `1 ≤ m < n`:
`δ_{m, n} = (m / n) * (1 + (n - 1) * √((n - m) / (m * (n - 1))))`. -/
theorem etfProjectionBound_eq_of_welch {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    etfProjectionBound m n =
      ((m : ℝ) / n) *
        (1 + ((n : ℝ) - 1) * Real.sqrt (((n : ℝ) - m) / ((m : ℝ) * ((n : ℝ) - 1)))) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    linarith [show (1 : ℝ) < n by exact_mod_cast lt_of_le_of_lt hm hmn]
  have hnm : (0 : ℝ) ≤ (n : ℝ) - m := by linarith [show (m : ℝ) ≤ n by exact_mod_cast hmn.le]
  rw [etfProjectionBound_def]; congr 2
  have hsq : (((n : ℝ) - 1) * Real.sqrt (((n : ℝ) - m) / ((m : ℝ) * ((n : ℝ) - 1)))) ^ 2 =
      ((n - 1 : ℝ) * (n - m : ℝ)) / m := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp [hm_pos.ne', hn1_pos.ne']
  rw [← hsq, Real.sqrt_sq (by positivity)]

/-- Inverse Welch-coherence form of `etfProjectionBound m n` for `1 ≤ m < n`:
`δ_{m, n} = (m / n) * (1 + ((n - m) / m) / √((n - m) / (m * (n - 1))))`. -/
theorem etfProjectionBound_eq_of_welch_inv {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    etfProjectionBound m n =
      ((m : ℝ) / n) *
        (1 + (((n : ℝ) - m) / m) / Real.sqrt (((n : ℝ) - m) / ((m : ℝ) * ((n : ℝ) - 1)))) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hnm_pos : (0 : ℝ) < (n : ℝ) - m := by linarith [show (m : ℝ) < n by exact_mod_cast hmn]
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    linarith [show (1 : ℝ) < n by exact_mod_cast lt_of_le_of_lt hm hmn]
  rw [etfProjectionBound_def]; congr 2
  have hphi_pos : 0 < Real.sqrt (((n : ℝ) - m) / ((m : ℝ) * ((n : ℝ) - 1))) :=
    Real.sqrt_pos.mpr (by positivity)
  rw [eq_div_iff hphi_pos.ne', ← Real.sqrt_mul (by positivity)]
  have hmul : (((n - 1 : ℝ) * (n - m : ℝ)) / m) *
      (((n : ℝ) - m) / ((m : ℝ) * ((n : ℝ) - 1))) = (((n : ℝ) - m) / m) ^ 2 := by
    field_simp [hm_pos.ne', hn1_pos.ne']
  rw [hmul, Real.sqrt_sq (div_nonneg hnm_pos.le hm_pos.le)]

/-- For all integers `1 < m ≤ n`, the ETF projection bound satisfies the strict Kadec–Snobar
inequality `etfProjectionBound m n < √m`. -/
theorem etfProjectionBound_lt_sqrt {m n : ℕ} (hm : 1 < m) (hmn : m ≤ n) :
    etfProjectionBound m n < Real.sqrt m := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    linarith [show (1 : ℝ) ≤ n by exact_mod_cast le_trans hm.le hmn]
  have hnm : (0 : ℝ) ≤ (n : ℝ) - m := by linarith [show (m : ℝ) ≤ n by exact_mod_cast hmn]
  let x : ℝ := Real.sqrt ((n : ℝ) - 1)
  let y : ℝ := Real.sqrt (((n : ℝ) - m) / m)
  have hx2 : x ^ 2 = (n : ℝ) - 1 := Real.sq_sqrt hn1
  have hy2 : y ^ 2 = ((n : ℝ) - m) / m := Real.sq_sqrt (div_nonneg hnm hm_pos.le)
  have hxy : x * y = Real.sqrt (((n - 1 : ℝ) * (n - m : ℝ)) / m) := by
    rw [← Real.sqrt_mul hn1]; congr 1; ring
  have hne : x ≠ y := fun h ↦ by
    have hsq : x ^ 2 = y ^ 2 := congrArg (fun z : ℝ ↦ z ^ 2) h
    rw [hx2, hy2] at hsq
    have hmul : ((n : ℝ) - 1) * (m : ℝ) = (n : ℝ) - m := (eq_div_iff hm_pos.ne').mp hsq
    nlinarith [show (1 : ℝ) < m by exact_mod_cast hm]
  have hsq_pos : 0 < (x - y) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have hcs : (1 + x * y) ^ 2 < (n : ℝ) ^ 2 / m := by
    have hrhs : (1 + x ^ 2) * (1 + y ^ 2) = (n : ℝ) ^ 2 / m := by
      rw [hx2, hy2]; field_simp [hm_pos.ne']; ring
    linarith [show (1 + x * y) ^ 2 + (x - y) ^ 2 = (1 + x ^ 2) * (1 + y ^ 2) by ring]
  have hbound_sq : (etfProjectionBound m n) ^ 2 < (Real.sqrt m) ^ 2 := by
    rw [etfProjectionBound_def, ← hxy, mul_pow, Real.sq_sqrt hm_pos.le]
    have hmul := mul_lt_mul_of_pos_left hcs (sq_pos_of_pos (div_pos hm_pos hn_pos))
    linarith [show ((m : ℝ) / n) ^ 2 * ((n : ℝ) ^ 2 / m) = m by
      field_simp [hm_pos.ne', hn_pos.ne']]
  exact lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) hbound_sq

/-- Sharpness witness for `etfProjectionBound_lt_sqrt`: at `m = 1` with `1 ≤ n`, equality
`etfProjectionBound 1 n = √1` holds. -/
theorem etfProjectionBound_one_eq_sqrt {n : ℕ} (hn : 1 ≤ n) :
    etfProjectionBound 1 n = Real.sqrt 1 := by
  rw [etfProjectionBound_one hn, Real.sqrt_one]

end ETFProjectionBound

/-! ### Private algebraic and Gram-matrix helpers for the Appendix proposition -/

section PrivateHelpers

private lemma abs_mul_sign_self (x : ℝ) : |x| * Real.sign x = x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [abs_of_neg hx, Real.sign_of_neg hx]; ring
  · simp
  · rw [abs_of_pos hx, Real.sign_of_pos hx, mul_one]

private lemma gram_symm {m n : ℕ} (U : Matrix (Fin m) (Fin n) ℝ) (i j : Fin n) :
    (Uᵀ * U) j i = (Uᵀ * U) i j := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, mul_comm]

private lemma gram_diag_nonneg {m n : ℕ} (U : Matrix (Fin m) (Fin n) ℝ) (i : Fin n) :
    0 ≤ (Uᵀ * U) i i := by
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, sq] using
    Finset.sum_nonneg fun k : Fin m ↦ fun _ ↦ sq_nonneg (U k i)

private lemma gram_diag_eq_sum_sq {m n : ℕ} {U : Matrix (Fin m) (Fin n) ℝ}
    (hU : U * Uᵀ = 1) (i : Fin n) :
    (Uᵀ * U) i i = ∑ j : Fin n, ((Uᵀ * U) i j) ^ 2 := by
  have hidem : (Uᵀ * U) * (Uᵀ * U) = Uᵀ * U := by
    calc (Uᵀ * U) * (Uᵀ * U) = Uᵀ * (U * Uᵀ) * U := by simp only [Matrix.mul_assoc]
      _ = Uᵀ * U := by rw [hU, Matrix.mul_one]
  have h := congrFun (congrFun hidem i) i
  rw [Matrix.mul_apply] at h; rw [← h]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [gram_symm U i j, sq]

private lemma gram_diag_le_one {m n : ℕ} {U : Matrix (Fin m) (Fin n) ℝ}
    (hU : U * Uᵀ = 1) (i : Fin n) : (Uᵀ * U) i i ≤ 1 := by
  have hsq : ((Uᵀ * U) i i) ^ 2 ≤ (Uᵀ * U) i i :=
    (Finset.single_le_sum (fun j _ ↦ sq_nonneg ((Uᵀ * U) i j)) (Finset.mem_univ i)).trans_eq
      (gram_diag_eq_sum_sq hU i).symm
  nlinarith [gram_diag_nonneg U i]

private lemma sum_gram_diag {m n : ℕ} {U : Matrix (Fin m) (Fin n) ℝ} (hU : U * Uᵀ = 1) :
    ∑ i : Fin n, (Uᵀ * U) i i = (m : ℝ) := by
  have htr : (Uᵀ * U).trace = (U * Uᵀ).trace := Matrix.trace_mul_comm Uᵀ U
  rw [hU, Matrix.trace_one, Fintype.card_fin] at htr
  simpa only [Matrix.trace, Matrix.diag_apply] using htr

private lemma sum_gram_sq {m n : ℕ} {U : Matrix (Fin m) (Fin n) ℝ} (hU : U * Uᵀ = 1) :
    ∑ i : Fin n, ∑ j : Fin n, ((Uᵀ * U) i j) ^ 2 = (m : ℝ) := by
  simp_rw [← gram_diag_eq_sum_sq hU]; exact sum_gram_diag hU

private lemma two_le_of_fin_ne {n : ℕ} {i j : Fin n} (hij : i ≠ j) : 2 ≤ n := by
  by_contra hlt
  have hsub : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.mpr (by omega)
  exact hij (@Subsingleton.elim (Fin n) hsub i j)

private lemma strict_dim_pos {m n : ℕ} (hm : 1 < m) (hmn : m < n) :
    (0 : ℝ) < m ∧ (0 : ℝ) < n ∧ (0 : ℝ) < (n : ℝ) - 1 ∧ (0 : ℝ) < (n : ℝ) - m ∧
      (0 : ℝ) < (m : ℝ) - 1 := by
  have hm1 : (1 : ℝ) < m := by exact_mod_cast hm
  have hmn' : (m : ℝ) < n := by exact_mod_cast hmn
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Sum-of-squares Cauchy–Schwarz identity over a finset. -/
private lemma sum_mul_cs_identity {ι : Type*} (s : Finset ι) (f g : ι → ℝ) :
    ∑ p ∈ s, (Real.sqrt (∑ q ∈ s, (g q) ^ 2) * f p -
      Real.sqrt (∑ q ∈ s, (f q) ^ 2) * g p) ^ 2 =
      2 * (Real.sqrt (∑ q ∈ s, (f q) ^ 2) * Real.sqrt (∑ q ∈ s, (g q) ^ 2)) *
        (Real.sqrt (∑ q ∈ s, (f q) ^ 2) * Real.sqrt (∑ q ∈ s, (g q) ^ 2) -
          ∑ p ∈ s, f p * g p) := by
  set A : ℝ := ∑ q ∈ s, (f q) ^ 2
  set B : ℝ := ∑ q ∈ s, (g q) ^ 2
  have hsqA : Real.sqrt A ^ 2 = A := Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hsqB : Real.sqrt B ^ 2 = B := Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hexp : ∑ p ∈ s, (Real.sqrt B * f p - Real.sqrt A * g p) ^ 2 =
      B * A - 2 * (Real.sqrt A * Real.sqrt B) * (∑ p ∈ s, f p * g p) + A * B := by
    have hterm : ∀ p ∈ s, (Real.sqrt B * f p - Real.sqrt A * g p) ^ 2 =
        B * (f p) ^ 2 - 2 * (Real.sqrt A * Real.sqrt B) * (f p * g p) + A * (g p) ^ 2 :=
      fun p _ ↦ by nlinarith
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hexp]; nlinarith

private lemma sum_mul_le_sqrt_mul_sqrt {ι : Type*} (s : Finset ι) (f g : ι → ℝ) :
    ∑ p ∈ s, f p * g p ≤
      Real.sqrt (∑ q ∈ s, (f q) ^ 2) * Real.sqrt (∑ q ∈ s, (g q) ^ 2) := by
  set A : ℝ := ∑ q ∈ s, (f q) ^ 2
  set B : ℝ := ∑ q ∈ s, (g q) ^ 2
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rcases hA.eq_or_lt with hA0 | hApos
  · have hf : ∀ p ∈ s, f p = 0 := fun p hp ↦ sq_eq_zero_iff.mp <|
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hA0.symm p hp
    rw [Finset.sum_eq_zero fun p hp ↦ by simp [hf p hp], ← hA0, Real.sqrt_zero, zero_mul]
  · rcases hB.eq_or_lt with hB0 | hBpos
    · have hg : ∀ p ∈ s, g p = 0 := fun p hp ↦ sq_eq_zero_iff.mp <|
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hB0.symm p hp
      rw [Finset.sum_eq_zero fun p hp ↦ by simp [hg p hp], ← hB0, Real.sqrt_zero, mul_zero]
    · have hnn : 0 ≤ ∑ p ∈ s, (Real.sqrt B * f p - Real.sqrt A * g p) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      rw [sum_mul_cs_identity] at hnn
      have hpos : 0 < 2 * (Real.sqrt A * Real.sqrt B) :=
        mul_pos two_pos (mul_pos (Real.sqrt_pos.mpr hApos) (Real.sqrt_pos.mpr hBpos))
      nlinarith

/-- Sum-of-squares identity for the centered diagonal step in the Appendix proposition. -/
private lemma centered_aug_cs_identity {n : ℕ} (u v : Fin n → ℝ) {P Q : ℝ}
    (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hu : ∑ i : Fin n, (u i) ^ 2 ≤ P) (hv : ∑ i : Fin n, (v i) ^ 2 ≤ Q) :
    (∑ i : Fin n, (Real.sqrt Q * u i - Real.sqrt P * v i) ^ 2) +
      (Real.sqrt Q * Real.sqrt (P - ∑ i : Fin n, (u i) ^ 2) -
        Real.sqrt P * Real.sqrt (Q - ∑ i : Fin n, (v i) ^ 2)) ^ 2 =
      2 * (Real.sqrt P * Real.sqrt Q) *
        (Real.sqrt P * Real.sqrt Q - (∑ i : Fin n, u i * v i) -
          Real.sqrt (P - ∑ i : Fin n, (u i) ^ 2) *
            Real.sqrt (Q - ∑ i : Fin n, (v i) ^ 2)) := by
  have hsqP := Real.sq_sqrt hP; have hsqQ := Real.sq_sqrt hQ
  have hsqPu := Real.sq_sqrt (sub_nonneg.mpr hu)
  have hsqQv := Real.sq_sqrt (sub_nonneg.mpr hv)
  have hsum : ∑ i : Fin n, (Real.sqrt Q * u i - Real.sqrt P * v i) ^ 2 =
      Q * (∑ i : Fin n, (u i) ^ 2) - 2 * (Real.sqrt P * Real.sqrt Q) * (∑ i : Fin n, u i * v i) +
        P * (∑ i : Fin n, (v i) ^ 2) := by
    have hterm : ∀ i : Fin n, (Real.sqrt Q * u i - Real.sqrt P * v i) ^ 2 =
        Q * (u i) ^ 2 - 2 * (Real.sqrt P * Real.sqrt Q) * (u i * v i) + P * (v i) ^ 2 :=
      fun i ↦ by nlinarith
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hsum]; nlinarith

private lemma centered_aug_cs_le {n : ℕ} (u v : Fin n → ℝ) {P Q : ℝ}
    (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hu : ∑ i : Fin n, (u i) ^ 2 ≤ P) (hv : ∑ i : Fin n, (v i) ^ 2 ≤ Q) :
    (∑ i : Fin n, u i * v i) +
      Real.sqrt (P - ∑ i : Fin n, (u i) ^ 2) * Real.sqrt (Q - ∑ i : Fin n, (v i) ^ 2) ≤
      Real.sqrt P * Real.sqrt Q := by
  rcases hP.eq_or_lt with rfl | hPpos
  · have hu0 : ∑ i : Fin n, (u i) ^ 2 = 0 :=
      le_antisymm hu (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hui : ∀ i : Fin n, u i = 0 := fun i ↦ sq_eq_zero_iff.mp <|
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hu0 i (Finset.mem_univ i)
    simp [hui]
  · rcases hQ.eq_or_lt with rfl | hQpos
    · have hv0 : ∑ i : Fin n, (v i) ^ 2 = 0 :=
        le_antisymm hv (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hvi : ∀ i : Fin n, v i = 0 := fun i ↦ sq_eq_zero_iff.mp <|
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hv0 i (Finset.mem_univ i)
      simp [hvi]
    · have hnn : 0 ≤ (∑ i : Fin n, (Real.sqrt Q * u i - Real.sqrt P * v i) ^ 2) +
          (Real.sqrt Q * Real.sqrt (P - ∑ i : Fin n, (u i) ^ 2) -
            Real.sqrt P * Real.sqrt (Q - ∑ i : Fin n, (v i) ^ 2)) ^ 2 :=
        add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)
      rw [centered_aug_cs_identity u v hP hQ hu hv] at hnn
      have hpos : 0 < 2 * (Real.sqrt P * Real.sqrt Q) :=
        mul_pos two_pos (mul_pos (Real.sqrt_pos.mpr hPpos) (Real.sqrt_pos.mpr hQpos))
      nlinarith

private lemma sum_prod_split_diag {n : ℕ} (F : Fin n × Fin n → ℝ) :
    ∑ i : Fin n, ∑ j : Fin n, F (i, j) =
      (∑ i : Fin n, F (i, i)) +
        ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 ≠ p.2), F p := by
  rw [← Fintype.sum_prod_type', ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun p : Fin n × Fin n ↦ p.1 = p.2) F]
  congr 1
  exact (Finset.sum_nbij (fun i : Fin n ↦ (i, i)) (fun i _ ↦ by simp)
    (fun _ _ _ _ h ↦ (Prod.mk.inj h).1)
    (fun p hp ↦ ⟨p.1, Finset.mem_univ p.1, Prod.ext rfl (Finset.mem_filter.mp hp).2⟩)
    (fun _ _ ↦ rfl)).symm

/-- Decomposition of `chalmersLewickiObjective t U` into diagonal and off-diagonal sums in
centered coordinates `u i = (t i)^2 - 1 / n` and `v i = (Uᵀ * U) i i - m / n`. -/
private lemma chalmersLewicki_offDiag_decomp {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    {t : Fin n → ℝ} {U : Matrix (Fin m) (Fin n) ℝ}
    (ht : ∑ i : Fin n, (t i) ^ 2 = 1) (hU : U * Uᵀ = 1) :
    let S : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
    let u : Fin n → ℝ := fun i ↦ (t i) ^ 2 - 1 / (n : ℝ)
    let v : Fin n → ℝ := fun i ↦ (Uᵀ * U) i i - (m : ℝ) / n
    chalmersLewickiObjective t U =
      (m : ℝ) / n + (∑ i : Fin n, u i * v i) +
        ∑ p ∈ S, t p.1 * t p.2 * |(Uᵀ * U) p.1 p.2| ∧
    (m : ℝ) / n + (∑ i : Fin n, u i * v i) = ∑ i : Fin n, (t i) ^ 2 * (Uᵀ * U) i i ∧
    ∑ p ∈ S, (t p.1 * t p.2) ^ 2 = (1 - 1 / (n : ℝ)) - ∑ i : Fin n, (u i) ^ 2 ∧
    ∑ p ∈ S, |(Uᵀ * U) p.1 p.2| ^ 2 = ((m : ℝ) - (m : ℝ) ^ 2 / n) - ∑ i : Fin n, (v i) ^ 2 := by
  intro S u v
  have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < n).ne'
  have hsum_u : ∑ i : Fin n, u i = 0 := by
    simp only [u, Finset.sum_sub_distrib, ht, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]; field_simp [hn0]; ring
  have hsum_v : ∑ i : Fin n, v i = 0 := by
    simp only [v, Finset.sum_sub_distrib, sum_gram_diag hU, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]; field_simp [hn0]; ring
  have hdiag_prod : ∑ i : Fin n, (t i) ^ 2 * (Uᵀ * U) i i =
      (m : ℝ) / n + ∑ i : Fin n, u i * v i := by
    have hterm : ∀ i : Fin n, (t i) ^ 2 * (Uᵀ * U) i i =
        (m : ℝ) / (n : ℝ) ^ 2 + (m : ℝ) / n * u i + 1 / (n : ℝ) * v i + u i * v i :=
      fun i ↦ by dsimp [u, v]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_u, hsum_v, mul_zero, add_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn0]
  have hsum_u2 : ∑ i : Fin n, ((t i) ^ 2) ^ 2 = 1 / (n : ℝ) + ∑ i : Fin n, (u i) ^ 2 := by
    have hterm : ∀ i : Fin n, ((t i) ^ 2) ^ 2 =
        1 / (n : ℝ) ^ 2 + 2 / (n : ℝ) * u i + (u i) ^ 2 := fun i ↦ by dsimp [u]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_u, mul_zero, add_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn0]
  have hsum_v2 : ∑ i : Fin n, ((Uᵀ * U) i i) ^ 2 =
      (m : ℝ) ^ 2 / n + ∑ i : Fin n, (v i) ^ 2 := by
    have hterm : ∀ i : Fin n, ((Uᵀ * U) i i) ^ 2 =
        (m : ℝ) ^ 2 / (n : ℝ) ^ 2 + 2 * (m : ℝ) / n * v i + (v i) ^ 2 :=
      fun i ↦ by dsimp [v]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_v, mul_zero, add_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn0]
  refine ⟨?_, hdiag_prod.symm, ?_, ?_⟩
  · rw [chalmersLewickiObjective_def]
    have h1 := sum_prod_split_diag (fun p : Fin n × Fin n ↦ t p.1 * t p.2 * |(Uᵀ * U) p.1 p.2|)
    have h2 : ∑ i : Fin n, t i * t i * |(Uᵀ * U) i i| = ∑ i : Fin n, (t i) ^ 2 * (Uᵀ * U) i i :=
      Finset.sum_congr rfl fun i _ ↦ by rw [sq, abs_of_nonneg (gram_diag_nonneg U i)]
    rw [h1, h2, hdiag_prod]
  · have htot : ∑ i : Fin n, ∑ j : Fin n, (t i * t j) ^ 2 = 1 := by
      calc ∑ i : Fin n, ∑ j : Fin n, (t i * t j) ^ 2
          = ∑ i : Fin n, (t i) ^ 2 * ∑ j : Fin n, (t j) ^ 2 :=
            Finset.sum_congr rfl fun i _ ↦ by simp_rw [mul_pow, ← Finset.mul_sum]
        _ = 1 := by simp [ht]
    have h1 := sum_prod_split_diag (fun p : Fin n × Fin n ↦ (t p.1 * t p.2) ^ 2)
    have hdiag_t : ∑ i : Fin n, (t i * t i) ^ 2 = ∑ i : Fin n, ((t i) ^ 2) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    rw [htot, hdiag_t, hsum_u2] at h1; linarith
  · have htot : ∑ i : Fin n, ∑ j : Fin n, |(Uᵀ * U) i j| ^ 2 = (m : ℝ) := by
      simpa only [sq_abs] using sum_gram_sq hU
    have h1 := sum_prod_split_diag (fun p : Fin n × Fin n ↦ |(Uᵀ * U) p.1 p.2| ^ 2)
    have hdiag_g : ∑ i : Fin n, |(Uᵀ * U) i i| ^ 2 = ∑ i : Fin n, ((Uᵀ * U) i i) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ sq_abs _
    rw [htot, hdiag_g, hsum_v2] at h1; linarith

/-- Proportionality identities forced by equality in the two Cauchy–Schwarz steps for `1 < m < n`.
-/
private lemma propEquiv_cs_equality {m n : ℕ} (hm : 1 < m) (hmn : m < n)
    {t : Fin n → ℝ} {U : Matrix (Fin m) (Fin n) ℝ}
    (ht : ∑ i : Fin n, (t i) ^ 2 = 1) (hU : U * Uᵀ = 1)
    (hmax : chalmersLewickiObjective t U = etfProjectionBound m n) :
    ∃ c : ℝ, 0 < c ∧
      (∀ i j : Fin n, i ≠ j → t i * t j = c * |(Uᵀ * U) i j|) ∧
      (∀ i : Fin n, (Uᵀ * U) i i - (m : ℝ) / n =
        Real.sqrt ((m : ℝ) * ((n : ℝ) - m) / ((n : ℝ) - 1)) * ((t i) ^ 2 - 1 / (n : ℝ))) := by
  obtain ⟨hm_pos, hn_pos, hn1_pos, hnm_pos, _⟩ := strict_dim_pos hm hmn
  let S : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
  let u : Fin n → ℝ := fun i ↦ (t i) ^ 2 - 1 / (n : ℝ)
  let v : Fin n → ℝ := fun i ↦ (Uᵀ * U) i i - (m : ℝ) / n
  let P : ℝ := 1 - 1 / (n : ℝ)
  let Qv : ℝ := (m : ℝ) - (m : ℝ) ^ 2 / n
  have hP_pos : 0 < P := by
    rw [show P = ((n : ℝ) - 1) / n by dsimp [P]; field_simp [hn_pos.ne']]; positivity
  have hQ_pos : 0 < Qv := by
    rw [show Qv = (m : ℝ) * ((n : ℝ) - m) / n by dsimp [Qv]; field_simp [hn_pos.ne']]; positivity
  obtain ⟨hobj, hdiag_eq, hA, hB⟩ := chalmersLewicki_offDiag_decomp hm.le hmn.le ht hU
  set Aoff : ℝ := ∑ p ∈ S, (t p.1 * t p.2) ^ 2
  set Boff : ℝ := ∑ p ∈ S, |(Uᵀ * U) p.1 p.2| ^ 2
  have hAoff_nn : 0 ≤ Aoff := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hBoff_nn : 0 ≤ Boff := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hu_le : ∑ i : Fin n, (u i) ^ 2 ≤ P := by linarith
  have hv_le : ∑ i : Fin n, (v i) ^ 2 ≤ Qv := by linarith
  have hcs1 : ∑ p ∈ S, t p.1 * t p.2 * |(Uᵀ * U) p.1 p.2| ≤
      Real.sqrt Aoff * Real.sqrt Boff :=
    sum_mul_le_sqrt_mul_sqrt S (fun p ↦ t p.1 * t p.2) (fun p ↦ |(Uᵀ * U) p.1 p.2|)
  have hcs2 : (∑ i : Fin n, u i * v i) + Real.sqrt Aoff * Real.sqrt Boff ≤
      Real.sqrt P * Real.sqrt Qv := by
    simpa only [hA, hB] using centered_aug_cs_le u v hP_pos.le hQ_pos.le hu_le hv_le
  have hδ_alt : etfProjectionBound m n = (m : ℝ) / n + Real.sqrt P * Real.sqrt Qv :=
    etfProjectionBound_eq_alt hm.le hmn.le
  have hoff_eq : ∑ p ∈ S, t p.1 * t p.2 * |(Uᵀ * U) p.1 p.2| =
      Real.sqrt Aoff * Real.sqrt Boff := by linarith
  have hprod_pos : 0 < Real.sqrt Aoff * Real.sqrt Boff := by
    by_contra hle
    have h0 : Real.sqrt Aoff * Real.sqrt Boff = 0 :=
      le_antisymm (not_lt.mp hle) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    have hdiag_le : ∑ i : Fin n, (t i) ^ 2 * (Uᵀ * U) i i ≤ 1 := by
      calc ∑ i : Fin n, (t i) ^ 2 * (Uᵀ * U) i i
          ≤ ∑ i : Fin n, (t i) ^ 2 * 1 := Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (gram_diag_le_one hU i) (sq_nonneg _)
        _ = 1 := by simp [ht]
    linarith [one_lt_etfProjectionBound hm hmn]
  have hAoff_pos : 0 < Aoff := hAoff_nn.lt_of_ne' fun h0 ↦ by
    rw [h0, Real.sqrt_zero, zero_mul] at hprod_pos; exact lt_irrefl _ hprod_pos
  have hBoff_pos : 0 < Boff := hBoff_nn.lt_of_ne' fun h0 ↦ by
    rw [h0, Real.sqrt_zero, mul_zero] at hprod_pos; exact lt_irrefl _ hprod_pos
  refine ⟨Real.sqrt Aoff / Real.sqrt Boff,
    div_pos (Real.sqrt_pos.mpr hAoff_pos) (Real.sqrt_pos.mpr hBoff_pos), ?_, ?_⟩
  · have hsum0 : ∑ p ∈ S, (Real.sqrt Boff * (t p.1 * t p.2) -
        Real.sqrt Aoff * |(Uᵀ * U) p.1 p.2|) ^ 2 = 0 := by
      rw [sum_mul_cs_identity S (fun p ↦ t p.1 * t p.2) (fun p ↦ |(Uᵀ * U) p.1 p.2|)]
      change 2 * (Real.sqrt Aoff * Real.sqrt Boff) *
        (Real.sqrt Aoff * Real.sqrt Boff - ∑ p ∈ S, t p.1 * t p.2 * |(Uᵀ * U) p.1 p.2|) = 0
      rw [hoff_eq, sub_self, mul_zero]
    intro i j hij
    have h0 := sub_eq_zero.mp <| sq_eq_zero_iff.mp <|
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0 (i, j)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)
    field_simp [(Real.sqrt_pos.mpr hBoff_pos).ne']; linarith
  · have hκ_eq : Real.sqrt ((m : ℝ) * ((n : ℝ) - m) / ((n : ℝ) - 1)) =
        Real.sqrt Qv / Real.sqrt P := by
      rw [← Real.sqrt_div hQ_pos.le]; congr 1; dsimp [P, Qv]
      field_simp [hn_pos.ne', hn1_pos.ne']
    have hrhs0 : (∑ i : Fin n, (Real.sqrt Qv * u i - Real.sqrt P * v i) ^ 2) +
        (Real.sqrt Qv * Real.sqrt (P - ∑ i : Fin n, (u i) ^ 2) -
          Real.sqrt P * Real.sqrt (Qv - ∑ i : Fin n, (v i) ^ 2)) ^ 2 = 0 := by
      rw [centered_aug_cs_identity u v hP_pos.le hQ_pos.le hu_le hv_le, ← hA, ← hB]
      rw [show Real.sqrt P * Real.sqrt Qv - (∑ i : Fin n, u i * v i) -
        Real.sqrt Aoff * Real.sqrt Boff = 0 by linarith, mul_zero]
    have hsum0 : ∑ i : Fin n, (Real.sqrt Qv * u i - Real.sqrt P * v i) ^ 2 = 0 :=
      le_antisymm (by linarith [sq_nonneg (Real.sqrt Qv * Real.sqrt (P - ∑ i : Fin n, (u i) ^ 2) -
        Real.sqrt P * Real.sqrt (Qv - ∑ i : Fin n, (v i) ^ 2))])
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    intro i
    have h0 := sub_eq_zero.mp <| sq_eq_zero_iff.mp <|
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0 i (Finset.mem_univ i)
    rw [hκ_eq]; change v i = Real.sqrt Qv / Real.sqrt P * u i
    field_simp [(Real.sqrt_pos.mpr hP_pos).ne']; linarith

private lemma propEquiv_m_ne_kappa {m n : ℕ} (hm : 1 < m) (hmn : m < n) :
    (m : ℝ) ≠ Real.sqrt ((m : ℝ) * ((n : ℝ) - m) / ((n : ℝ) - 1)) := by
  obtain ⟨hm_pos, hn_pos, hn1_pos, hnm_pos, hm1_pos⟩ := strict_dim_pos hm hmn
  intro hmκ
  have hm2 : (m : ℝ) ^ 2 = (m : ℝ) * ((n : ℝ) - m) / ((n : ℝ) - 1) :=
    (congrArg (fun z : ℝ ↦ z ^ 2) hmκ).trans (Real.sq_sqrt (by positivity))
  have hmul := (eq_div_iff hn1_pos.ne').mp hm2
  nlinarith [mul_pos (mul_pos hm_pos hm1_pos) hn_pos]

/-- Under `propEquiv_cs_equality` with `1 < m < n`, every `t i`, `(Uᵀ * U) i i`, and off-diagonal
`(Uᵀ * U) i j` is nonzero. -/
private lemma propEquiv_strict_pos {m n : ℕ} (hm : 1 < m) (hmn : m < n)
    {t : Fin n → ℝ} {U : Matrix (Fin m) (Fin n) ℝ} {c : ℝ}
    (ht_nonneg : ∀ i, 0 ≤ t i) (hU : U * Uᵀ = 1) (hc_pos : 0 < c)
    (hoff_prop : ∀ i j : Fin n, i ≠ j → t i * t j = c * |(Uᵀ * U) i j|)
    (hdiag_prop : ∀ i : Fin n, (Uᵀ * U) i i - (m : ℝ) / n =
      Real.sqrt ((m : ℝ) * ((n : ℝ) - m) / ((n : ℝ) - 1)) * ((t i) ^ 2 - 1 / (n : ℝ))) :
    (∀ i : Fin n, 0 < t i) ∧ (∀ i j : Fin n, i ≠ j → (Uᵀ * U) i j ≠ 0) ∧
      (∀ i : Fin n, 0 < (Uᵀ * U) i i) := by
  obtain ⟨hm_pos, hn_pos, hn1_pos, hnm_pos, _⟩ := strict_dim_pos hm hmn
  set κ : ℝ := Real.sqrt ((m : ℝ) * ((n : ℝ) - m) / ((n : ℝ) - 1))
  have hκ_pos : 0 < κ := Real.sqrt_pos.mpr (by positivity)
  have hm_ne_κ : (m : ℝ) ≠ κ := propEquiv_m_ne_kappa hm hmn
  have ht_pos : ∀ i : Fin n, 0 < t i := fun i ↦
    (ht_nonneg i).lt_of_ne' fun hti ↦ by
      have hoff0 : ∀ j : Fin n, j ≠ i → (Uᵀ * U) i j = 0 := fun j hji ↦ by
        have h1 := hoff_prop i j hji.symm; rw [hti, zero_mul] at h1
        exact abs_eq_zero.mp ((mul_eq_zero.mp h1.symm).resolve_left hc_pos.ne')
      have hGsq : (Uᵀ * U) i i = ((Uᵀ * U) i i) ^ 2 :=
        (gram_diag_eq_sum_sq hU i).trans <|
          Finset.sum_eq_single i (fun j _ hji ↦ by simp [hoff0 j hji])
            (fun h ↦ absurd (Finset.mem_univ i) h)
      have h1 := hdiag_prop i; rw [hti, zero_pow two_ne_zero, zero_sub] at h1
      have hGlt : (Uᵀ * U) i i < 1 := by
        have hmn1 : (m : ℝ) / n < 1 := (div_lt_one hn_pos).mpr (by exact_mod_cast hmn)
        linarith [div_pos hκ_pos hn_pos, show κ * -(1 / (n : ℝ)) = -(κ / n) by ring]
      have hG0 : (Uᵀ * U) i i = 0 := by nlinarith
      rw [hG0, zero_sub] at h1
      have h2 : (m : ℝ) / n = κ / n := by linarith [show κ * -(1 / (n : ℝ)) = -(κ / n) by ring]
      exact hm_ne_κ <|
        mul_right_cancel₀ (inv_ne_zero hn_pos.ne') (by simpa [div_eq_mul_inv] using h2)
  have hG_off_ne : ∀ i j : Fin n, i ≠ j → (Uᵀ * U) i j ≠ 0 := fun i j hij h0 ↦ by
    have h1 := hoff_prop i j hij; rw [h0, abs_zero, mul_zero] at h1
    exact (mul_pos (ht_pos i) (ht_pos j)).ne' h1
  have hG_diag_pos : ∀ i : Fin n, 0 < (Uᵀ * U) i i := fun i ↦ by
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
    obtain ⟨j, hji⟩ := exists_ne i
    rw [gram_diag_eq_sum_sq hU i]
    exact lt_of_lt_of_le (sq_pos_of_ne_zero (hG_off_ne i j hji.symm))
      (Finset.single_le_sum (fun k _ ↦ sq_nonneg ((Uᵀ * U) i k)) (Finset.mem_univ j))
  exact ⟨ht_pos, hG_off_ne, hG_diag_pos⟩

/-- From the eigenvector equation `A * Uᵀ = Uᵀ * diag μ` and off-diagonal proportionality
`t i * t j = c * |(Uᵀ * U) i j|` with nonzero off-diagonal entries, all eigenvalues `μ k` coincide
and equal `(∑ r, μ r) / m`. -/
private lemma propEquiv_eigenvalues_const {m n : ℕ} (hm : 1 ≤ m)
    {t : Fin n → ℝ} {U : Matrix (Fin m) (Fin n) ℝ} {μ : Fin m → ℝ} {c δ : ℝ}
    (hU : U * Uᵀ = 1) (hsum_μ : ∑ k : Fin m, μ k = δ)
    (hoff_prop : ∀ i j : Fin n, i ≠ j → t i * t j = c * |(Uᵀ * U) i j|)
    (hG_off_ne : ∀ i j : Fin n, i ≠ j → (Uᵀ * U) i j ≠ 0)
    (hG_diag_pos : ∀ i : Fin n, 0 < (Uᵀ * U) i i)
    (heig : (Matrix.diagonal t * (Matrix.of fun i j ↦ Real.sign ((Uᵀ * U) i j)) *
      Matrix.diagonal t) * Uᵀ = Uᵀ * Matrix.diagonal μ) :
    ∀ k : Fin m, μ k = δ / m := by
  let d : Fin n → ℝ := fun i ↦ (t i) ^ 2 + c - c * (Uᵀ * U) i i
  have hAU_entry : ∀ i : Fin n, ∀ h : Fin m, d i * U h i = μ h * U h i := by
    let A : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.diagonal t * (Matrix.of fun i j ↦ Real.sign ((Uᵀ * U) i j)) * Matrix.diagonal t
    have hA_eq : A = Matrix.diagonal (fun i ↦ (t i) ^ 2 - c * (Uᵀ * U) i i) + c • (Uᵀ * U) := by
      ext i j
      simp only [A, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply, Matrix.add_apply,
        Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte, Real.sign_of_pos (hG_diag_pos i)]; ring
      · simp only [hij, ↓reduceIte, zero_add]
        calc t i * Real.sign ((Uᵀ * U) i j) * t j
            = (t i * t j) * Real.sign ((Uᵀ * U) i j) := by ring
          _ = c * |(Uᵀ * U) i j| * Real.sign ((Uᵀ * U) i j) := by rw [hoff_prop i j hij]
          _ = c * (Uᵀ * U) i j := by rw [mul_assoc, abs_mul_sign_self]
    have hAU_mat : Matrix.diagonal d * Uᵀ = Uᵀ * Matrix.diagonal μ := by
      have hGU : (Uᵀ * U) * Uᵀ = Uᵀ := by rw [Matrix.mul_assoc, hU, Matrix.mul_one]
      calc Matrix.diagonal d * Uᵀ
          = Matrix.diagonal (fun i ↦ (t i) ^ 2 - c * (Uᵀ * U) i i) * Uᵀ + c • Uᵀ := by
            ext i h
            simp only [Matrix.diagonal_mul, Matrix.add_apply, Matrix.smul_apply,
              Matrix.transpose_apply, smul_eq_mul, d]; ring
        _ = (Matrix.diagonal (fun i ↦ (t i) ^ 2 - c * (Uᵀ * U) i i) + c • (Uᵀ * U)) * Uᵀ := by
            rw [Matrix.add_mul, Matrix.smul_mul, hGU]
        _ = Uᵀ * Matrix.diagonal μ := by rw [← hA_eq]; exact heig
    intro i h
    have h1 := congrFun (congrFun hAU_mat i) h
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.transpose_apply] at h1; linarith
  have hμ_const : ∀ h₁ h₂ : Fin m, μ h₁ = μ h₂ := fun h₁ h₂ ↦ by
    by_contra hne
    have hrow_ne : ∀ h : Fin m, ∃ i : Fin n, U h i ≠ 0 := fun h ↦ by
      by_contra hall; push Not at hall
      have h1 := congrFun (congrFun hU h) h
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, hall, mul_zero,
        Finset.sum_const_zero] at h1
      exact zero_ne_one h1
    obtain ⟨i, hi⟩ := hrow_ne h₁; obtain ⟨j, hj⟩ := hrow_ne h₂
    have hdi : d i = μ h₁ := mul_right_cancel₀ hi (hAU_entry i h₁)
    have hdj : d j = μ h₂ := mul_right_cancel₀ hj (hAU_entry j h₂)
    have hij : i ≠ j := fun h ↦ hne (by rw [← hdi, h, hdj])
    refine hG_off_ne i j hij ?_
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    refine Finset.sum_eq_zero fun h _ ↦ ?_
    by_cases hh : μ h = μ h₁
    · have hUj0 : U h j = 0 := by
        have h1 := hAU_entry j h; rw [hdj, hh] at h1
        by_contra hUj; exact hne (mul_right_cancel₀ hUj h1).symm
      simp [hUj0]
    · have hUi0 : U h i = 0 := by
        have h1 := hAU_entry i h; rw [hdi] at h1
        by_contra hUi; exact hh (mul_right_cancel₀ hUi h1).symm
      simp [hUi0]
  intro k
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hsum : ∑ r : Fin m, μ r = (m : ℝ) * μ k := by
    rw [Finset.sum_congr rfl fun r _ ↦ hμ_const r k, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  rw [hsum] at hsum_μ
  exact eq_div_of_mul_eq hm_pos.ne' (by linarith)

end PrivateHelpers

/-! ### Appendix proposition: universal ETF bound and equality characterization -/

section AppendixProposition

/-- **Universal ETF upper bound on the Chalmers–Lewicki objective.** For all `1 ≤ m ≤ n` and every
feasible pair `(t, U)` with `∑ i, (t i) ^ 2 = 1` and `U * Uᵀ = 1`,
`chalmersLewickiObjective t U ≤ etfProjectionBound m n`. -/
theorem chalmersLewickiObjective_le_etfProjectionBound {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    {t : Fin n → ℝ} {U : Matrix (Fin m) (Fin n) ℝ}
    (ht : ∑ i : Fin n, (t i) ^ 2 = 1) (hU : U * Uᵀ = 1) :
    chalmersLewickiObjective t U ≤ etfProjectionBound m n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hP : (0 : ℝ) ≤ 1 - 1 / (n : ℝ) := by
    rw [show 1 - 1 / (n : ℝ) = ((n : ℝ) - 1) / n by field_simp [hn_pos.ne']]
    exact div_nonneg (by linarith [show (1 : ℝ) ≤ n by exact_mod_cast le_trans hm hmn]) hn_pos.le
  have hQ : (0 : ℝ) ≤ (m : ℝ) - (m : ℝ) ^ 2 / n := by
    rw [show (m : ℝ) - (m : ℝ) ^ 2 / n = (m : ℝ) * ((n : ℝ) - m) / n by field_simp [hn_pos.ne']]
    exact div_nonneg
      (mul_nonneg (Nat.cast_nonneg m) (by linarith [show (m : ℝ) ≤ n by exact_mod_cast hmn]))
      hn_pos.le
  obtain ⟨hobj, _, hA, hB⟩ := chalmersLewicki_offDiag_decomp hm hmn ht hU
  let S : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
  let u : Fin n → ℝ := fun i ↦ (t i) ^ 2 - 1 / (n : ℝ)
  let v : Fin n → ℝ := fun i ↦ (Uᵀ * U) i i - (m : ℝ) / n
  have hu_le : ∑ i : Fin n, (u i) ^ 2 ≤ 1 - 1 / (n : ℝ) := by
    linarith [Finset.sum_nonneg (s := S) fun p _ ↦ sq_nonneg (t p.1 * t p.2)]
  have hv_le : ∑ i : Fin n, (v i) ^ 2 ≤ (m : ℝ) - (m : ℝ) ^ 2 / n := by
    linarith [Finset.sum_nonneg (s := S) fun p _ ↦ sq_nonneg |(Uᵀ * U) p.1 p.2|]
  have hcs1 : ∑ p ∈ S, t p.1 * t p.2 * |(Uᵀ * U) p.1 p.2| ≤
      Real.sqrt ((1 - 1 / (n : ℝ)) - ∑ i : Fin n, (u i) ^ 2) *
        Real.sqrt (((m : ℝ) - (m : ℝ) ^ 2 / n) - ∑ i : Fin n, (v i) ^ 2) := by
    rw [← hA, ← hB]
    exact sum_mul_le_sqrt_mul_sqrt S (fun p ↦ t p.1 * t p.2) (fun p ↦ |(Uᵀ * U) p.1 p.2|)
  rw [etfProjectionBound_eq_alt hm hmn, hobj]
  linarith [centered_aug_cs_le u v hP hQ hu_le hv_le]

/-- **ETF upper bound on the maximal real relative projection constant.** For all integers
`1 ≤ m ≤ n`, `NormedSpace.maxRelProjConst m n ≤ etfProjectionBound m n`. -/
theorem maxRelProjConst_le_etfProjectionBound {m n : ℕ}
    (hm : 1 ≤ m) (hmn : m ≤ n) :
    NormedSpace.maxRelProjConst m n ≤ etfProjectionBound m n := by
  obtain ⟨t, U, _, ht, hU, hmax⟩ := exists_chalmersLewicki_maximizer (le_trans hm hmn) hmn
  rw [← hmax]
  exact chalmersLewickiObjective_le_etfProjectionBound hm hmn ht hU

/-- Core `1 < m < n` necessity step of the Appendix proposition. -/
private lemma exists_rowOrthonormal_of_eq_etfProjectionBound_strict {m n : ℕ}
    (hm : 1 < m) (hmn : m < n)
    (heq : NormedSpace.maxRelProjConst m n = etfProjectionBound m n) :
    ∃ U : Matrix (Fin m) (Fin n) ℝ,
      U * Uᵀ = 1 ∧ (∀ i : Fin n, (Uᵀ * U) i i = (m : ℝ) / n) ∧
        (∀ i j : Fin n, i ≠ j →
          |(Uᵀ * U) i j| = Real.sqrt (((n : ℝ) - m) * m / ((n : ℝ) - 1)) / n) := by
  obtain ⟨hm_pos, hn_pos, hn1_pos, hnm_pos, hm1_pos⟩ := strict_dim_pos hm hmn
  obtain ⟨t, U₀, ht_nonneg, ht, hU₀, hmax₀⟩ :=
    exists_chalmersLewicki_maximizer (by omega : 1 ≤ n) hmn.le
  obtain ⟨Q, μ, _, hQtQ, _, hQU_row, hQU_gram, hQU_eig, hsum_μ, _⟩ :=
    exists_orthogonal_chalmersLewicki_maximizer_eigen ht hU₀ hmax₀
  set U : Matrix (Fin m) (Fin n) ℝ := Q * U₀
  set δ : ℝ := etfProjectionBound m n
  have hδ_gt : 1 < δ := one_lt_etfProjectionBound hm hmn
  have hmax : chalmersLewickiObjective t U = δ := by
    rw [show chalmersLewickiObjective t U = chalmersLewickiObjective t U₀ from
      chalmersLewickiObjective_mul_orthogonal_left t hQtQ, hmax₀, heq]
  have heig : (Matrix.diagonal t * (Matrix.of fun i j ↦ Real.sign ((Uᵀ * U) i j)) *
      Matrix.diagonal t) * Uᵀ = Uᵀ * Matrix.diagonal μ := by
    simpa only [U, hQU_gram] using hQU_eig
  have habs : (Matrix.of fun i j ↦ |(Uᵀ * U) i j|) *ᵥ t = δ • t := by
    rw [← heq]; exact chalmersLewicki_maximizer_abs_gram_mulVec ht hQU_row (hmax.trans heq.symm)
  obtain ⟨c, hc_pos, hoff_prop, hdiag_prop⟩ := propEquiv_cs_equality hm hmn ht hQU_row hmax
  obtain ⟨ht_pos, hG_off_ne, hG_diag_pos⟩ :=
    propEquiv_strict_pos hm hmn ht_nonneg hQU_row hc_pos hoff_prop hdiag_prop
  have hμ_val : ∀ k : Fin m, μ k = δ / m := propEquiv_eigenvalues_const hm.le hQU_row
    (hsum_μ.trans heq) hoff_prop hG_off_ne hG_diag_pos heig
  have hG_eq_mt2 : ∀ i : Fin n, (Uᵀ * U) i i = (m : ℝ) * (t i) ^ 2 := fun i ↦ by
    have h1 := chalmersLewicki_maximizer_diag_eq habs heig i
    have hD : Matrix.diagonal μ = (δ / m) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
      ext r s; simp only [Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      split_ifs <;> simp [hμ_val]
    rw [hD, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul] at h1
    have h2 : (Uᵀ * U) i i / m = (t i) ^ 2 :=
      mul_left_cancel₀ (by linarith : δ ≠ 0)
        (by linarith [show δ / m * (Uᵀ * U) i i = δ * ((Uᵀ * U) i i / m) by ring])
    linarith [(div_eq_iff hm_pos.ne').mp h2]
  set κ : ℝ := Real.sqrt ((m : ℝ) * ((n : ℝ) - m) / ((n : ℝ) - 1))
  have ht_sq : ∀ i : Fin n, (t i) ^ 2 = 1 / (n : ℝ) := fun i ↦ by
    have h1 := hdiag_prop i; rw [hG_eq_mt2 i] at h1
    have hfac : ((m : ℝ) - κ) * ((t i) ^ 2 - 1 / (n : ℝ)) = 0 := by
      nlinarith [show (m : ℝ) * (t i) ^ 2 - (m : ℝ) / n =
        (m : ℝ) * ((t i) ^ 2 - 1 / (n : ℝ)) by ring]
    have hm_ne_κ : (m : ℝ) - κ ≠ 0 := sub_ne_zero.mpr (propEquiv_m_ne_kappa hm hmn)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hm_ne_κ)
  have hG_diag : ∀ i : Fin n, (Uᵀ * U) i i = (m : ℝ) / n := fun i ↦ by
    rw [hG_eq_mt2 i, ht_sq i]; ring
  let a : ℝ := 1 / ((n : ℝ) * c)
  have hG_off_a : ∀ i j : Fin n, i ≠ j → |(Uᵀ * U) i j| = a := fun i j hij ↦ by
    have h1 := hoff_prop i j hij
    have hprod : t i * t j = 1 / (n : ℝ) :=
      (sq_eq_sq₀ (mul_nonneg (ht_pos i).le (ht_pos j).le) (by positivity)).mp <| by
        rw [mul_pow, ht_sq i, ht_sq j]; ring
    rw [hprod] at h1; dsimp [a]; field_simp [hn_pos.ne', hc_pos.ne'] at h1 ⊢; linarith
  have ha_sq : a ^ 2 = ((n : ℝ) - m) * m / ((n : ℝ) - 1) / (n : ℝ) ^ 2 := by
    have htot := sum_gram_sq hQU_row
    have hrow : ∀ i : Fin n, ∑ j : Fin n, ((Uᵀ * U) i j) ^ 2 =
        ((m : ℝ) / n) ^ 2 + ((n : ℝ) - 1) * a ^ 2 := fun i ↦ by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), hG_diag i]
      congr 1
      rw [Finset.sum_congr rfl fun j hj ↦ by
          rw [← sq_abs, hG_off_a i j (Finset.ne_of_mem_erase hj).symm],
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at htot
    field_simp [hn_pos.ne', hn1_pos.ne'] at htot ⊢; nlinarith
  have ha_val : a = Real.sqrt (((n : ℝ) - m) * m / ((n : ℝ) - 1)) / n :=
    (sq_eq_sq₀ (by positivity) (by positivity)).mp <| by
      rw [ha_sq, div_pow, Real.sq_sqrt (by positivity)]
  exact ⟨U, hQU_row, hG_diag, fun i j hij ↦ (hG_off_a i j hij).trans ha_val⟩

/-- **Row-orthonormal Gram characterization of ETF equality.** For all `1 ≤ m ≤ n`, equality
`NormedSpace.maxRelProjConst m n = etfProjectionBound m n` holds if and only if there exists a
row-orthonormal `m × n` real matrix `U` (`U * Uᵀ = 1`) whose Gram matrix `Uᵀ * U` has constant
diagonal `m / n` and constant off-diagonal absolute value `√((n - m) * m / (n - 1)) / n`. -/
theorem maxRelProjConst_eq_etfProjectionBound_iff_exists_rowOrthonormal
    {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    NormedSpace.maxRelProjConst m n = etfProjectionBound m n ↔
      ∃ U : Matrix (Fin m) (Fin n) ℝ,
        U * Uᵀ = 1 ∧ (∀ i : Fin n, (Uᵀ * U) i i = (m : ℝ) / n) ∧
          (∀ i j : Fin n, i ≠ j →
            |(Uᵀ * U) i j| = Real.sqrt (((n : ℝ) - m) * m / ((n : ℝ) - 1)) / n) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  constructor
  · intro heq
    rcases hm.eq_or_lt with rfl | hm_gt
    · let U : Matrix (Fin 1) (Fin n) ℝ := Matrix.of fun _ _ ↦ 1 / Real.sqrt n
      refine ⟨U, ?_, ?_, ?_⟩
      · ext i k; fin_cases i; fin_cases k
        simp only [U, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
          Matrix.one_apply_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [one_div_mul_one_div, Real.mul_self_sqrt hn_pos.le, mul_one_div_cancel hn_pos.ne']
      · intro i
        simp only [U, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
          Fin.sum_univ_one, Nat.cast_one]
        rw [one_div_mul_one_div, Real.mul_self_sqrt hn_pos.le]
      · intro i j hij
        have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
          linarith [show (2 : ℝ) ≤ n by exact_mod_cast two_le_of_fin_ne hij]
        simp only [U, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
          Fin.sum_univ_one, Nat.cast_one, mul_one]
        rw [one_div_mul_one_div, Real.mul_self_sqrt hn_pos.le, div_self hn1_pos.ne',
          Real.sqrt_one, abs_of_pos (one_div_pos.mpr hn_pos)]
    · rcases hmn.eq_or_lt with rfl | hmn_gt
      · refine ⟨1, by simp, fun i ↦ by simp [div_self hm_pos.ne'], fun i j hij ↦ ?_⟩
        simp [Matrix.one_apply_ne hij]
      · exact exists_rowOrthonormal_of_eq_etfProjectionBound_strict hm_gt hmn_gt heq
  · rintro ⟨U, hU, hdiag, hoff⟩
    refine le_antisymm (maxRelProjConst_le_etfProjectionBound hm hmn) ?_
    let t : Fin n → ℝ := fun _ ↦ 1 / Real.sqrt n
    have ht : ∑ i : Fin n, (t i) ^ 2 = 1 := by
      simp only [t, one_div, inv_pow, Real.sq_sqrt hn_pos.le, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      exact mul_inv_cancel₀ hn_pos.ne'
    have hobj : chalmersLewickiObjective t U = etfProjectionBound m n := by
      rw [chalmersLewickiObjective_def]
      have hrow : ∀ i : Fin n, ∑ j : Fin n, t i * t j * |(Uᵀ * U) i j| =
          (1 / (n : ℝ)) * ((m : ℝ) / n +
            ((n : ℝ) - 1) * (Real.sqrt (((n : ℝ) - m) * m / ((n : ℝ) - 1)) / n)) := fun i ↦ by
        simp_rw [show ∀ j : Fin n, t i * t j = 1 / (n : ℝ) from fun _ ↦ by
            dsimp [t]; rw [one_div_mul_one_div, Real.mul_self_sqrt hn_pos.le], ← Finset.mul_sum]
        congr 1
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), hdiag i,
          abs_of_nonneg (div_nonneg hm_pos.le hn_pos.le)]
        congr 1
        rw [Finset.sum_congr rfl fun j hj ↦ hoff i j (Finset.ne_of_mem_erase hj).symm,
          Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (le_trans hm hmn), Nat.cast_one]
      simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← mul_assoc, mul_one_div_cancel hn_pos.ne', one_mul, etfProjectionBound_def, mul_add,
        mul_one]
      congr 1
      rcases (le_trans hm hmn).eq_or_lt with hn1 | hn_gt
      · obtain rfl : m = 1 := by omega
        obtain rfl : n = 1 := hn1.symm
        simp
      · have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
          linarith [show (1 : ℝ) < n by exact_mod_cast hn_gt]
        have hnm_nn : (0 : ℝ) ≤ (n : ℝ) - m := by
          linarith [show (m : ℝ) ≤ n by exact_mod_cast hmn]
        refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
        rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        field_simp [hm_pos.ne', hn_pos.ne', hn1_pos.ne']
    exact hobj ▸ chalmersLewickiObjective_le_maxRelProjConst ht hU

end AppendixProposition

/-! ### Equiangular tight frame equivalence and concrete witnesses -/

section ETFEquivalence

/-- **Equiangular tight frame characterization (explicit tight-frame bound).** For all integers
`1 ≤ m ≤ n`, `NormedSpace.maxRelProjConst m n = etfProjectionBound m n` holds if and only if there
exists a real unit-norm `(n / m, 1, a)`-equiangular tight frame of `n` vectors in `ℝ^m`. -/
theorem maxRelProjConst_eq_etfProjectionBound_iff_exists_unit_isETF
    {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    NormedSpace.maxRelProjConst m n = etfProjectionBound m n ↔
      ∃ (V : Matrix (Fin m) (Fin n) ℝ) (a : ℝ), Matrix.IsETF V ((n : ℝ) / m) 1 a := by
  rw [maxRelProjConst_eq_etfProjectionBound_iff_exists_rowOrthonormal hm hmn]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hnm_nn : (0 : ℝ) ≤ (n : ℝ) - m := by linarith [show (m : ℝ) ≤ n by exact_mod_cast hmn]
  constructor
  · rintro ⟨U, hU, hdiag, hoff⟩
    let s : ℝ := Real.sqrt ((n : ℝ) / m)
    let V : Matrix (Fin m) (Fin n) ℝ := s • U
    let a : ℝ := Real.sqrt (((n : ℝ) - m) / ((m : ℝ) * ((n : ℝ) - 1)))
    have hs2 : s ^ 2 = (n : ℝ) / m := Real.sq_sqrt (by positivity)
    have hV_gram : Vᵀ * V = ((n : ℝ) / m) • (Uᵀ * U) := by
      rw [show V = s • U from rfl, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, ← sq, hs2]
    refine ⟨V, a, ?_⟩
    rw [Matrix.isETF_iff, Matrix.isTightFrameMatrix_iff, Matrix.isEquiangular_iff]
    refine ⟨⟨div_pos hn_pos hm_pos, ?_⟩, zero_lt_one, Real.sqrt_nonneg _, ?_, ?_⟩
    · rw [Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, id_eq,
        show V = s • U from rfl, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, ← sq, hs2, hU]
    · intro j
      rw [← real_inner_self_eq_norm_sq, Matrix.inner_frameCol_eq_conjTranspose_mul,
        Matrix.conjTranspose_eq_transpose_of_trivial, hV_gram, Matrix.smul_apply, smul_eq_mul,
        hdiag j]
      field_simp [hm_pos.ne', hn_pos.ne']
    · intro j k hjk
      have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
        linarith [show (2 : ℝ) ≤ n by exact_mod_cast two_le_of_fin_ne hjk]
      rw [Matrix.inner_frameCol_eq_conjTranspose_mul, Matrix.conjTranspose_eq_transpose_of_trivial,
        hV_gram, Matrix.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
        abs_of_pos (div_pos hn_pos hm_pos), hoff j k hjk]
      refine (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp ?_
      rw [mul_pow, div_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      field_simp [hm_pos.ne', hn_pos.ne', hn1_pos.ne']
  · rintro ⟨V, a, hV⟩
    let s : ℝ := Real.sqrt ((m : ℝ) / n)
    let U : Matrix (Fin m) (Fin n) ℝ := s • V
    have hs2 : s ^ 2 = (m : ℝ) / n := Real.sq_sqrt (by positivity)
    have hU_gram : Uᵀ * U = ((m : ℝ) / n) • (Vᵀ * V) := by
      rw [show U = s • V from rfl, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, ← sq, hs2]
    refine ⟨U, ?_, ?_, ?_⟩
    · have hVVt : V * Vᵀ = ((n : ℝ) / m) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, id_eq]
          using hV.isTightFrameMatrix.2
      rw [show U = s • V from rfl, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, ← sq, hs2, hVVt, smul_smul,
        show (m : ℝ) / n * ((n : ℝ) / m) = 1 by field_simp [hm_pos.ne', hn_pos.ne'], one_smul]
    · intro i
      have hnorm : (Vᵀ * V) i i = 1 := by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
          ← Matrix.inner_frameCol_eq_conjTranspose_mul, real_inner_self_eq_norm_sq,
          hV.isEquiangular.norm_frameCol_sq i]
      rw [hU_gram, Matrix.smul_apply, smul_eq_mul, hnorm, mul_one]
    · intro i j hij
      have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
      have hn2 : 2 ≤ n := two_le_of_fin_ne hij
      have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ n by exact_mod_cast hn2]
      have ha_sq : a ^ 2 = ((n : ℝ) - m) / ((m : ℝ) * ((n : ℝ) - 1)) := by
        simpa only [Fintype.card_fin, one_pow, one_mul] using
          hV.coherence_sq_eq (by simpa using (by omega : 1 < n))
      have hVij : |(Vᵀ * V) i j| = a := by
        rw [← Real.norm_eq_abs, ← Matrix.conjTranspose_eq_transpose_of_trivial,
          ← Matrix.inner_frameCol_eq_conjTranspose_mul]
        exact hV.isEquiangular.norm_inner_frameCol_of_ne hij
      rw [hU_gram, Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (div_pos hm_pos hn_pos),
        hVij]
      refine (sq_eq_sq₀ (mul_nonneg (div_nonneg hm_pos.le hn_pos.le)
        hV.isEquiangular.coherence_nonneg) (by positivity)).mp ?_
      rw [mul_pow, ha_sq, div_pow, div_pow, Real.sq_sqrt (by positivity)]
      field_simp [hm_pos.ne', hn_pos.ne', hn1_pos.ne']

/-- **Equiangular tight frame characterization (existential frame bound).** For all integers
`1 ≤ m ≤ n`, `NormedSpace.maxRelProjConst m n = etfProjectionBound m n` holds if and only if there
exists a real unit-norm equiangular tight frame of `n` vectors in `ℝ^m` (for some tight frame
bound `A` and coherence `a`). -/
theorem maxRelProjConst_eq_etfProjectionBound_iff_exists_isETF
    {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    NormedSpace.maxRelProjConst m n = etfProjectionBound m n ↔
      ∃ (V : Matrix (Fin m) (Fin n) ℝ) (A a : ℝ), Matrix.IsETF V A 1 a := by
  rw [maxRelProjConst_eq_etfProjectionBound_iff_exists_unit_isETF hm hmn]
  constructor
  · rintro ⟨V, a, hV⟩; exact ⟨V, (n : ℝ) / m, a, hV⟩
  · rintro ⟨V, A, a, hV⟩
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have htr := hV.card_mul_bound_eq_card_mul_sq_norm
    simp only [Fintype.card_fin, mul_one] at htr
    exact ⟨V, a, (eq_div_of_mul_eq hm_pos.ne' (by linarith) : A = (n : ℝ) / m) ▸ hV⟩

/-- Exact evaluation of `etfProjectionBound 2 3 = 4 / 3`. -/
theorem etfProjectionBound_two_three : etfProjectionBound 2 3 = 4 / 3 := by
  rw [etfProjectionBound_def]; norm_num

/-- **Positive nontrivial attainment witness at `(m, n) = (2, 3)`.** The maximal real relative
projection constant `NormedSpace.maxRelProjConst 2 3` equals `4 / 3`, matching the regular-triangle
equiangular tight frame bound `etfProjectionBound 2 3`. -/
theorem maxRelProjConst_two_three_eq_etfProjectionBound :
    NormedSpace.maxRelProjConst 2 3 = etfProjectionBound 2 3 :=
  (NormedSpace.maxRelProjConst_two (by decide)).trans etfProjectionBound_two_three.symm

/-- **Strict-inequality witness at `(m, n) = (2, 5)`.** Because no real `(2, 5)`-equiangular tight
frame exists by Gerzon's bound, `NormedSpace.maxRelProjConst 2 5` is strictly smaller than
`etfProjectionBound 2 5`. -/
theorem maxRelProjConst_two_five_lt_etfProjectionBound :
    NormedSpace.maxRelProjConst 2 5 < etfProjectionBound 2 5 := by
  refine lt_of_le_of_ne
    (maxRelProjConst_le_etfProjectionBound (by omega) (by omega)) fun heq ↦ ?_
  obtain ⟨V, A, a, hV⟩ :=
    (maxRelProjConst_eq_etfProjectionBound_iff_exists_isETF
      (by omega) (by omega)).mp heq
  exact hV.not_card_two_five (Fintype.card_fin 2) (Fintype.card_fin 5)

end ETFEquivalence

end Papers.arxiv_2206_01596
