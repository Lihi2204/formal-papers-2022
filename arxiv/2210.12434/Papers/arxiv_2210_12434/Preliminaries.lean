module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haojie Ren, "Box dimension of the graphs of
   the generalized Weierstrass-type functions", arXiv:2210.12434,
   https://arxiv.org/abs/2210.12434, DOI: https://doi.org/10.3934/dcds.2023068. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Holder

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Preliminaries for Generalized Weierstrass-Type Functions

This file formalizes the foundational definitions, regularity properties, and finite-sum difference
estimates from Sections 1 and 2 of Haojie Ren, *Box dimension of the graphs of the generalized
Weierstrass-type functions* (`arXiv:2210.12434`).

## Main declarations

- `Papers.arxiv_2210_12434.weierstrassType`: the generalized Weierstrass-type series
  $W^\phi_{\lambda, b}(x) = \sum_{n=0}^{\infty} \lambda^n \phi(b^n x)$ in a real normed space.
- `Papers.arxiv_2210_12434.isBounded_range_of_continuous_periodic`,
  `Papers.arxiv_2210_12434.exists_norm_bound_of_continuous_periodic`,
  `Papers.arxiv_2210_12434.summable_norm_weierstrassType_term`,
  `Papers.arxiv_2210_12434.summable_weierstrassType_term`,
  `Papers.arxiv_2210_12434.weierstrassType_periodic`,
  `Papers.arxiv_2210_12434.continuous_weierstrassType`,
  `Papers.arxiv_2210_12434.isBounded_range_weierstrassType`,
  `Papers.arxiv_2210_12434.weierstrassType_sub_const`,
  `Papers.arxiv_2210_12434.weierstrassType_add_const`: basic convergence, continuity, periodicity,
  boundedness, and vertical shift properties of `weierstrassType`.
- `Papers.arxiv_2210_12434.dim_formula_eq_sub_log_inv`,
  `Papers.arxiv_2210_12434.dim_formula_pos`, `Papers.arxiv_2210_12434.holderExponent_spec`,
  `Papers.arxiv_2210_12434.exists_holderWith_weierstrassType`,
  `Papers.arxiv_2210_12434.holderOnWith_Ico_weierstrassType`: Hölder continuity of
  $W^\phi_{\lambda, b}$ with exponent $\log \lambda^{-1} / \log b$ and dimension-exponent arithmetic
  identities.
- `Papers.arxiv_2210_12434.adicNode`, `Papers.arxiv_2210_12434.adicNode_def`,
  `Papers.arxiv_2210_12434.adicNode_mul_add`,
  `Papers.arxiv_2210_12434.weierstrassType_adicNode_sub`,
  `Papers.arxiv_2210_12434.norm_scaled_weierstrassType_sub_le`,
  `Papers.arxiv_2210_12434.norm_scaled_weierstrassType_sub_second_order_le`: $b$-adic nodes $z_{n,
  k} = k / b^n$ and the exact, first-order, and second-order difference formulas.
- `Papers.arxiv_2210_12434.weierstrassType_coboundary`, `Papers.arxiv_2210_12434.unitCircleMap`,
  `Papers.arxiv_2210_12434.unitCircleMap_periodic`,
  `Papers.arxiv_2210_12434.lipschitzWith_unitCircleMap`,
  `Papers.arxiv_2210_12434.weierstrassType_unitCircleMap_coboundary`: coboundary telescoping
  identity and its specialization to the unit-circle curve $x \mapsto (\cos(2\pi x), \sin(2\pi x))$.

## Source correspondence

- `\label{eqn:Wtype}` (Section 1): `Papers.arxiv_2210_12434.weierstrassType` and its basic
  properties.
- Coboundary remark (Section 1, lines 93–94): `Papers.arxiv_2210_12434.weierstrassType_coboundary`
  and `Papers.arxiv_2210_12434.weierstrassType_unitCircleMap_coboundary`.
- `\label{mainformula}`, `\label{formula2}` (Section 2):
  `Papers.arxiv_2210_12434.adicNode`, `Papers.arxiv_2210_12434.weierstrassType_adicNode_sub`,
  `Papers.arxiv_2210_12434.norm_scaled_weierstrassType_sub_le`, and
  `Papers.arxiv_2210_12434.norm_scaled_weierstrassType_sub_second_order_le`.
- Hölder regularity of $W^\phi_{\lambda, b}$ (used in `\label{Theorem2}`):
  `Papers.arxiv_2210_12434.exists_holderWith_weierstrassType` and
  `Papers.arxiv_2210_12434.holderOnWith_Ico_weierstrassType`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped NNReal

namespace Papers.arxiv_2210_12434

/-! ### Generalized Weierstrass-type function and basic properties -/

/-- The generalized Weierstrass-type function
$W^\phi_{\lambda, b}(x) = \sum_{n=0}^{\infty} \lambda^n \phi(b^n x)$ valued in a real normed
space `E`. -/
noncomputable def weierstrassType {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : ℝ → E) (lam b : ℝ) (x : ℝ) : E :=
  ∑' n : ℕ, lam ^ n • φ (b ^ n * x)

/-- Definitional unfolding lemma for `weierstrassType`. -/
theorem weierstrassType_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : ℝ → E) (lam b x : ℝ) :
    weierstrassType φ lam b x = ∑' n : ℕ, lam ^ n • φ (b ^ n * x) :=
  rfl

section BoundedPeriodic

variable {E : Type*} [NormedAddCommGroup E]

/-- A continuous `1`-periodic function `φ : ℝ → E` has a bounded range. -/
theorem isBounded_range_of_continuous_periodic {φ : ℝ → E}
    (hφ_cont : Continuous φ) (hφ_per : Function.Periodic φ 1) :
    Bornology.IsBounded (Set.range φ) := by
  have hImg : φ '' Set.Icc (0 : ℝ) 1 = Set.range φ := by
    simpa only [zero_add] using hφ_per.image_Icc zero_lt_one 0
  rw [← hImg]
  exact (isCompact_Icc.image hφ_cont).isBounded

/-- A continuous `1`-periodic function `φ : ℝ → E` satisfies a uniform norm bound `‖φ x‖ ≤ M`
with `0 ≤ M`. -/
theorem exists_norm_bound_of_continuous_periodic {φ : ℝ → E}
    (hφ_cont : Continuous φ) (hφ_per : Function.Periodic φ 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, ‖φ x‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isBounded_range_of_continuous_periodic hφ_cont hφ_per).subset_closedBall 0
  refine ⟨max M 0, le_max_right M 0, fun x ↦ ?_⟩
  have hx : φ x ∈ Metric.closedBall (0 : E) M := hM ⟨x, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  exact hx.trans (le_max_left M 0)

end BoundedPeriodic

section BasicProperties

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The norms of the terms of `weierstrassType` are summable when `φ` is continuous and
`1`-periodic and `|lam| < 1`. -/
theorem summable_norm_weierstrassType_term {φ : ℝ → E} {lam b : ℝ}
    (hφ_cont : Continuous φ) (hφ_per : Function.Periodic φ 1) (hlam : |lam| < 1) (x : ℝ) :
    Summable (fun n : ℕ ↦ ‖lam ^ n • φ (b ^ n * x)‖) := by
  obtain ⟨M, _, hM⟩ := exists_norm_bound_of_continuous_periodic hφ_cont hφ_per
  refine ((summable_geometric_of_lt_one (abs_nonneg lam) hlam).mul_right M).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [norm_smul, Real.norm_eq_abs, abs_pow]
  exact mul_le_mul_of_nonneg_left (hM _) (pow_nonneg (abs_nonneg lam) n)

/-- For `b : ℕ`, `weierstrassType φ lam (b : ℝ)` is `1`-periodic whenever `φ` is `1`-periodic. -/
theorem weierstrassType_periodic {φ : ℝ → E} {lam : ℝ} {b : ℕ}
    (hφ_per : Function.Periodic φ 1) :
    Function.Periodic (weierstrassType φ lam (b : ℝ)) 1 := fun x ↦ by
  simp only [weierstrassType_def]
  congr 1; ext n
  have harg : (b : ℝ) ^ n * (x + 1) = (b : ℝ) ^ n * x + ((b ^ n : ℕ) : ℝ) * 1 := by
    push_cast; ring
  rw [harg, hφ_per.nat_mul (b ^ n)]

variable [CompleteSpace E]

/-- The terms of `weierstrassType` are summable when `φ` is continuous and `1`-periodic and
`|lam| < 1` in a complete normed space. -/
theorem summable_weierstrassType_term {φ : ℝ → E} {lam b : ℝ}
    (hφ_cont : Continuous φ) (hφ_per : Function.Periodic φ 1) (hlam : |lam| < 1) (x : ℝ) :
    Summable (fun n : ℕ ↦ lam ^ n • φ (b ^ n * x)) :=
  (summable_norm_weierstrassType_term hφ_cont hφ_per hlam x).of_norm

/-- `weierstrassType φ lam b` is continuous whenever `φ` is continuous and `1`-periodic and
`|lam| < 1`. -/
theorem continuous_weierstrassType {φ : ℝ → E} {lam b : ℝ}
    (hφ_cont : Continuous φ) (hφ_per : Function.Periodic φ 1) (hlam : |lam| < 1) :
    Continuous (weierstrassType φ lam b) := by
  obtain ⟨M, _, hM⟩ := exists_norm_bound_of_continuous_periodic hφ_cont hφ_per
  refine continuous_tsum (fun n ↦ continuous_const.smul (hφ_cont.comp (continuous_const.mul
    continuous_id))) ((summable_geometric_of_lt_one (abs_nonneg lam) hlam).mul_right M)
    fun n x ↦ ?_
  rw [norm_smul, Real.norm_eq_abs, abs_pow]
  exact mul_le_mul_of_nonneg_left (hM _) (pow_nonneg (abs_nonneg lam) n)

/-- For `b : ℕ`, the range of `weierstrassType φ lam (b : ℝ)` is bounded whenever `φ` is continuous
and `1`-periodic and `|lam| < 1`. -/
theorem isBounded_range_weierstrassType {φ : ℝ → E} {lam : ℝ} {b : ℕ}
    (hφ_cont : Continuous φ) (hφ_per : Function.Periodic φ 1) (hlam : |lam| < 1) :
    Bornology.IsBounded (Set.range (weierstrassType φ lam (b : ℝ))) :=
  isBounded_range_of_continuous_periodic
    (continuous_weierstrassType hφ_cont hφ_per hlam) (weierstrassType_periodic hφ_per)

/-- Subtracting a constant vector `z₀` from `φ` shifts `weierstrassType` by `(1 - lam)⁻¹ • z₀`. -/
theorem weierstrassType_sub_const {φ : ℝ → E} {lam b : ℝ}
    (hφ_cont : Continuous φ) (hφ_per : Function.Periodic φ 1) (hlam : |lam| < 1)
    (z₀ : E) (x : ℝ) :
    weierstrassType (fun y ↦ φ y - z₀) lam b x =
      weierstrassType φ lam b x - (1 - lam)⁻¹ • z₀ := by
  simp only [weierstrassType_def, smul_sub]
  have h1 := summable_weierstrassType_term (b := b) hφ_cont hφ_per hlam x
  have hgeom : Summable (fun n : ℕ ↦ lam ^ n) := summable_geometric_of_abs_lt_one hlam
  rw [h1.tsum_sub (hgeom.smul_const z₀), hgeom.tsum_smul_const z₀,
    tsum_geometric_of_abs_lt_one hlam]

/-- Adding a constant vector `z₀` to `φ` shifts `weierstrassType` by `(1 - lam)⁻¹ • z₀`. -/
theorem weierstrassType_add_const {φ : ℝ → E} {lam b : ℝ}
    (hφ_cont : Continuous φ) (hφ_per : Function.Periodic φ 1) (hlam : |lam| < 1)
    (z₀ : E) (x : ℝ) :
    weierstrassType (fun y ↦ φ y + z₀) lam b x =
      weierstrassType φ lam b x + (1 - lam)⁻¹ • z₀ := by
  simpa only [sub_neg_eq_add, smul_neg] using
    weierstrassType_sub_const (b := b) hφ_cont hφ_per hlam (-z₀) x

end BasicProperties

/-! ### Hölder continuity and dimension-exponent arithmetic -/

section HolderRegularity

/-- Arithmetic identity relating `3 + 2 * (log lam / log b)` and `3 - 2 * (log lam⁻¹ / log b)`. -/
theorem dim_formula_eq_sub_log_inv (lam b : ℝ) :
    3 + 2 * (Real.log lam / Real.log b) = 3 - 2 * (Real.log lam⁻¹ / Real.log b) := by
  rw [Real.log_inv, neg_div]; ring

/-- When `2 ≤ b`, `0 < lam`, and `1 ≤ b * lam ^ 2`, the expected box dimension
`3 + 2 * (log lam / log b)` is strictly positive. -/
theorem dim_formula_pos {lam : ℝ} {b : ℕ} (hb : 2 ≤ b) (hlam0 : 0 < lam)
    (hblam2 : 1 ≤ (b : ℝ) * lam ^ 2) :
    0 < 3 + 2 * (Real.log lam / Real.log (b : ℝ)) := by
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (show 1 < b by omega)
  have hlogb : 0 < Real.log (b : ℝ) := Real.log_pos hb1
  have hlog_ge : 0 ≤ Real.log ((b : ℝ) * lam ^ 2) := Real.log_nonneg hblam2
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog_ge
  have hdiv : -1 ≤ 2 * (Real.log lam / Real.log (b : ℝ)) := by
    rw [← mul_div_assoc, le_div_iff₀ hlogb]; push_cast at hlog_ge; linarith
  linarith

/-- The Hölder exponent `α = Real.toNNReal (Real.log lam⁻¹ / Real.log b)` equals
`Real.log lam⁻¹ / Real.log b` and lies strictly in `(0, 1)`. -/
theorem holderExponent_spec {lam : ℝ} {b : ℕ} (hb : 2 ≤ b) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hblam : 1 < (b : ℝ) * lam) :
    let α : ℝ≥0 := Real.toNNReal (Real.log lam⁻¹ / Real.log (b : ℝ))
    (α : ℝ) = Real.log lam⁻¹ / Real.log (b : ℝ) ∧ 0 < (α : ℝ) ∧ (α : ℝ) < 1 := by
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (show 1 < b by omega)
  have hlogb : 0 < Real.log (b : ℝ) := Real.log_pos hb1
  have hlog_inv_pos : 0 < Real.log lam⁻¹ := Real.log_pos ((one_lt_inv₀ hlam0).mpr hlam1)
  have hinv_lt_b : lam⁻¹ < (b : ℝ) := (inv_lt_iff_one_lt_mul₀ hlam0).mpr (by linarith)
  have hpos : 0 < Real.log lam⁻¹ / Real.log (b : ℝ) := div_pos hlog_inv_pos hlogb
  have hlt1 : Real.log lam⁻¹ / Real.log (b : ℝ) < 1 :=
    (div_lt_one hlogb).mpr (Real.log_lt_log (by positivity) hinv_lt_b)
  exact ⟨Real.coe_toNNReal _ hpos.le, by rwa [Real.coe_toNNReal _ hpos.le],
    by rwa [Real.coe_toNNReal _ hpos.le]⟩

private lemma rpow_holderExponent_eq {lam : ℝ} {b : ℕ} (hb : 2 ≤ b) (hlam0 : 0 < lam) (m : ℕ) :
    ((b : ℝ) ^ m)⁻¹ ^ (Real.log lam⁻¹ / Real.log (b : ℝ)) = lam ^ m := by
  have hb0 : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (show 1 < b by omega)
  have hlogb : Real.log (b : ℝ) ≠ 0 := (Real.log_pos hb1).ne'
  rw [Real.rpow_def_of_pos (by positivity), Real.log_inv, Real.log_pow, Real.log_inv]
  have hexp : -((m : ℝ) * Real.log (b : ℝ)) * (-Real.log lam / Real.log (b : ℝ)) =
      (m : ℝ) * Real.log lam := by field_simp [hlogb]
  rw [hexp, mul_comm, ← Real.rpow_def_of_pos hlam0, Real.rpow_natCast]

private lemma exists_adic_scale {b : ℕ} (hb : 2 ≤ b) {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1) :
    ∃ N : ℕ, 1 ≤ (b : ℝ) ^ (N + 1) * d ∧ (b : ℝ) ^ N * d ≤ 1 := by
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (show 1 < b by omega)
  obtain ⟨N, hN_le, hN_lt⟩ := exists_nat_pow_near ((one_le_inv₀ hd0).mpr hd1.le) hb1
  refine ⟨N, by linarith [(inv_lt_iff_one_lt_mul₀ hd0).mp hN_lt], ?_⟩
  exact (mul_le_mul_of_nonneg_right hN_le hd0.le).trans_eq (inv_mul_cancel₀ hd0.ne')

private lemma weierstrassType_head_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : ℝ → E} {L : ℝ≥0} {lam : ℝ} {b : ℕ} (hφ_lip : LipschitzWith L φ)
    (hb : 2 ≤ b) (hlam0 : 0 < lam) (hblam : 1 < (b : ℝ) * lam) {x y : ℝ} {N : ℕ}
    (hN_le : (b : ℝ) ^ N * dist x y ≤ 1) :
    ‖∑ n ∈ Finset.range (N + 1),
      lam ^ n • (φ ((b : ℝ) ^ n * x) - φ ((b : ℝ) ^ n * y))‖ ≤
      (L : ℝ) * (b : ℝ) / ((b : ℝ) * lam - 1) * lam ^ (N + 1) := by
  have hb0 : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hterm : ∀ n : ℕ, ‖lam ^ n • (φ ((b : ℝ) ^ n * x) - φ ((b : ℝ) ^ n * y))‖ ≤
      (L : ℝ) * dist x y * ((b : ℝ) * lam) ^ n := fun n ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_pow, abs_of_pos hlam0, ← dist_eq_norm]
    have hlip := hφ_lip.dist_le_mul ((b : ℝ) ^ n * x) ((b : ℝ) ^ n * y)
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_pow, abs_of_pos hb0, ← Real.dist_eq] at hlip
    calc lam ^ n * dist (φ ((b : ℝ) ^ n * x)) (φ ((b : ℝ) ^ n * y))
        ≤ lam ^ n * ((L : ℝ) * ((b : ℝ) ^ n * dist x y)) :=
          mul_le_mul_of_nonneg_left hlip (pow_nonneg hlam0.le n)
      _ = (L : ℝ) * dist x y * ((b : ℝ) * lam) ^ n := by rw [mul_pow]; ring
  have hstep : ∑ n ∈ Finset.range (N + 1), ((b : ℝ) * lam) ^ n ≤
      ((b : ℝ) * lam) ^ (N + 1) / ((b : ℝ) * lam - 1) := by
    rw [geom_sum_eq hblam.ne' (N + 1)]
    exact div_le_div_of_nonneg_right (by linarith) (sub_pos.mpr hblam).le
  have hbdd : (b : ℝ) ^ (N + 1) * dist x y ≤ (b : ℝ) := by rw [pow_succ']; nlinarith
  calc ‖∑ n ∈ Finset.range (N + 1), lam ^ n • (φ ((b : ℝ) ^ n * x) - φ ((b : ℝ) ^ n * y))‖
      ≤ ∑ n ∈ Finset.range (N + 1),
          ‖lam ^ n • (φ ((b : ℝ) ^ n * x) - φ ((b : ℝ) ^ n * y))‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.range (N + 1), (L : ℝ) * dist x y * ((b : ℝ) * lam) ^ n :=
          Finset.sum_le_sum fun n _ ↦ hterm n
    _ = (L : ℝ) * dist x y * ∑ n ∈ Finset.range (N + 1), ((b : ℝ) * lam) ^ n := by
          rw [← Finset.mul_sum]
    _ ≤ (L : ℝ) * dist x y * (((b : ℝ) * lam) ^ (N + 1) / ((b : ℝ) * lam - 1)) :=
          mul_le_mul_of_nonneg_left hstep (by positivity)
    _ = (L : ℝ) / ((b : ℝ) * lam - 1) * ((b : ℝ) ^ (N + 1) * dist x y) * lam ^ (N + 1) := by
          rw [mul_pow]; ring
    _ ≤ (L : ℝ) / ((b : ℝ) * lam - 1) * (b : ℝ) * lam ^ (N + 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbdd
            (div_nonneg L.coe_nonneg (sub_pos.mpr hblam).le)) (pow_nonneg hlam0.le (N + 1))
    _ = (L : ℝ) * (b : ℝ) / ((b : ℝ) * lam - 1) * lam ^ (N + 1) := by ring

private lemma weierstrassType_tail_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : ℝ → E} {M lam : ℝ} {b : ℕ} (hM : ∀ z, ‖φ z‖ ≤ M) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (x y : ℝ) (K : ℕ) :
    ‖∑' n : ℕ, lam ^ (n + K) • (φ ((b : ℝ) ^ (n + K) * x) - φ ((b : ℝ) ^ (n + K) * y))‖ ≤
      2 * M / (1 - lam) * lam ^ K := by
  have hterm : ∀ n : ℕ, ‖lam ^ n • (φ ((b : ℝ) ^ n * x) - φ ((b : ℝ) ^ n * y))‖ ≤
      2 * M * lam ^ n := fun n ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_pow, abs_of_pos hlam0]
    have hdiff : ‖φ ((b : ℝ) ^ n * x) - φ ((b : ℝ) ^ n * y)‖ ≤ 2 * M :=
      (norm_sub_le _ _).trans (by linarith [hM ((b : ℝ) ^ n * x), hM ((b : ℝ) ^ n * y)])
    calc lam ^ n * ‖φ ((b : ℝ) ^ n * x) - φ ((b : ℝ) ^ n * y)‖
        ≤ lam ^ n * (2 * M) := mul_le_mul_of_nonneg_left hdiff (pow_nonneg hlam0.le n)
      _ = 2 * M * lam ^ n := by ring
  have hgeom : Summable (fun n : ℕ ↦ 2 * M * lam ^ n) :=
    (summable_geometric_of_lt_one hlam0.le hlam1).mul_left (2 * M)
  have hsum : Summable (fun n : ℕ ↦ ‖lam ^ n • (φ ((b : ℝ) ^ n * x) - φ ((b : ℝ) ^ n * y))‖) :=
    hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
  calc ‖∑' n : ℕ, lam ^ (n + K) • (φ ((b : ℝ) ^ (n + K) * x) - φ ((b : ℝ) ^ (n + K) * y))‖
      ≤ ∑' n : ℕ, ‖lam ^ (n + K) • (φ ((b : ℝ) ^ (n + K) * x) - φ ((b : ℝ) ^ (n + K) * y))‖ :=
        norm_tsum_le_tsum_norm ((summable_nat_add_iff K).mpr hsum)
    _ ≤ ∑' n : ℕ, 2 * M * lam ^ (n + K) :=
        ((summable_nat_add_iff K).mpr hsum).tsum_le_tsum (fun n ↦ hterm (n + K))
          ((summable_nat_add_iff K).mpr hgeom)
    _ = 2 * M * lam ^ K * ∑' n : ℕ, lam ^ n := by
        simp_rw [pow_add]; rw [← tsum_mul_left]; congr 1; ext n; ring
    _ = 2 * M / (1 - lam) * lam ^ K := by
        rw [tsum_geometric_of_lt_one hlam0.le hlam1]; ring

/-- The generalized Weierstrass-type function `weierstrassType φ lam (b : ℝ)` is Hölder continuous
with exponent `α = log lam⁻¹ / log b` when `φ` is Lipschitz and `1`-periodic, `2 ≤ b`,
`0 < lam < 1`, and `1 < b * lam`. -/
theorem exists_holderWith_weierstrassType {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {φ : ℝ → E} {L : ℝ≥0} {lam : ℝ} {b : ℕ}
    (hφ_lip : LipschitzWith L φ) (hφ_per : Function.Periodic φ 1)
    (hb : 2 ≤ b) (hlam0 : 0 < lam) (hlam1 : lam < 1) (hblam : 1 < (b : ℝ) * lam) :
    ∃ C : ℝ≥0, HolderWith C (Real.toNNReal (Real.log lam⁻¹ / Real.log (b : ℝ)))
      (weierstrassType φ lam (b : ℝ)) := by
  have hb0 : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hlam_abs : |lam| < 1 := by rwa [abs_of_pos hlam0]
  have hφ_cont : Continuous φ := hφ_lip.continuous
  obtain ⟨M, hM0, hM⟩ := exists_norm_bound_of_continuous_periodic hφ_cont hφ_per
  set α : ℝ≥0 := Real.toNNReal (Real.log lam⁻¹ / Real.log (b : ℝ))
  have ⟨hα_eq, hα_pos, _⟩ := holderExponent_spec hb hlam0 hlam1 hblam
  set C_real : ℝ :=
    max (2 * M / (1 - lam)) ((L : ℝ) * (b : ℝ) / ((b : ℝ) * lam - 1) + 2 * M / (1 - lam))
  have hC_nonneg : 0 ≤ C_real := le_trans (by positivity) (le_max_left _ _)
  refine ⟨Real.toNNReal C_real, fun x y ↦ ?_⟩
  rw [edist_dist, edist_dist]
  suffices hdist : dist (weierstrassType φ lam (b : ℝ) x) (weierstrassType φ lam (b : ℝ) y) ≤
      C_real * dist x y ^ (α : ℝ) by
    calc ENNReal.ofReal (dist (weierstrassType φ lam (b : ℝ) x) (weierstrassType φ lam (b : ℝ) y))
        ≤ ENNReal.ofReal (C_real * dist x y ^ (α : ℝ)) := ENNReal.ofReal_le_ofReal hdist
      _ = ENNReal.ofReal C_real * ENNReal.ofReal (dist x y ^ (α : ℝ)) :=
          ENNReal.ofReal_mul hC_nonneg
      _ = (Real.toNNReal C_real : ENNReal) * ENNReal.ofReal (dist x y) ^ (α : ℝ) := by
          rw [ENNReal.ofReal, ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg]
  by_cases hxy : x = y
  · subst hxy; rw [dist_self, dist_self]; positivity
  have hd_pos : 0 < dist x y := dist_pos.mpr hxy
  have hS1 := summable_weierstrassType_term (b := (b : ℝ)) hφ_cont hφ_per hlam_abs x
  have hS2 := summable_weierstrassType_term (b := (b : ℝ)) hφ_cont hφ_per hlam_abs y
  have hW_diff : weierstrassType φ lam (b : ℝ) x - weierstrassType φ lam (b : ℝ) y =
      ∑' n : ℕ, lam ^ n • (φ ((b : ℝ) ^ n * x) - φ ((b : ℝ) ^ n * y)) := by
    simp only [weierstrassType_def, smul_sub]; exact (hS1.tsum_sub hS2).symm
  have hSdiff : Summable (fun n : ℕ ↦ lam ^ n • (φ ((b : ℝ) ^ n * x) - φ ((b : ℝ) ^ n * y))) := by
    simpa only [smul_sub] using hS1.sub hS2
  by_cases hd1 : 1 ≤ dist x y
  · have hpow1 : (1 : ℝ) ≤ dist x y ^ (α : ℝ) := Real.one_le_rpow hd1 α.coe_nonneg
    have h0 : ‖∑' n : ℕ, lam ^ n • (φ ((b : ℝ) ^ n * x) - φ ((b : ℝ) ^ n * y))‖ ≤
        2 * M / (1 - lam) := by
      simpa only [add_zero, pow_zero, mul_one] using
        weierstrassType_tail_bound (b := b) hM hlam0 hlam1 x y 0
    rw [dist_eq_norm, hW_diff]
    calc ‖∑' n : ℕ, lam ^ n • (φ ((b : ℝ) ^ n * x) - φ ((b : ℝ) ^ n * y))‖
        ≤ C_real := h0.trans (le_max_left _ _)
      _ = C_real * 1 := (mul_one C_real).symm
      _ ≤ C_real * dist x y ^ (α : ℝ) := mul_le_mul_of_nonneg_left hpow1 hC_nonneg
  · push Not at hd1
    obtain ⟨N, hN_ge, hN_le⟩ := exists_adic_scale hb hd_pos hd1
    have hN1_ge : ((b : ℝ) ^ (N + 1))⁻¹ ≤ dist x y :=
      (inv_le_iff_one_le_mul₀ (pow_pos hb0 (N + 1))).mpr (by linarith)
    have hpow_ge : lam ^ (N + 1) ≤ dist x y ^ (α : ℝ) := by
      rw [hα_eq, ← rpow_holderExponent_eq hb hlam0 (N + 1)]
      exact Real.rpow_le_rpow (by positivity) hN1_ge (hα_eq ▸ hα_pos.le)
    rw [dist_eq_norm, hW_diff, ← hSdiff.sum_add_tsum_nat_add (N + 1)]
    have hhead := weierstrassType_head_bound hφ_lip hb hlam0 hblam hN_le
    have htail := weierstrassType_tail_bound (b := b) hM hlam0 hlam1 x y (N + 1)
    calc ‖∑ n ∈ Finset.range (N + 1), lam ^ n • (φ ((b : ℝ) ^ n * x) - φ ((b : ℝ) ^ n * y)) +
          ∑' n : ℕ, lam ^ (n + (N + 1)) •
            (φ ((b : ℝ) ^ (n + (N + 1)) * x) - φ ((b : ℝ) ^ (n + (N + 1)) * y))‖
        ≤ ((L : ℝ) * (b : ℝ) / ((b : ℝ) * lam - 1) + 2 * M / (1 - lam)) * lam ^ (N + 1) :=
          (norm_add_le _ _).trans (by linarith)
      _ ≤ C_real * lam ^ (N + 1) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hlam0.le (N + 1))
      _ ≤ C_real * dist x y ^ (α : ℝ) := mul_le_mul_of_nonneg_left hpow_ge hC_nonneg

/-- Restriction of `exists_holderWith_weierstrassType` to the unit interval `[0, 1)`. -/
theorem holderOnWith_Ico_weierstrassType {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {φ : ℝ → E} {L : ℝ≥0} {lam : ℝ} {b : ℕ}
    (hφ_lip : LipschitzWith L φ) (hφ_per : Function.Periodic φ 1)
    (hb : 2 ≤ b) (hlam0 : 0 < lam) (hlam1 : lam < 1) (hblam : 1 < (b : ℝ) * lam) :
    ∃ C : ℝ≥0, HolderOnWith C (Real.toNNReal (Real.log lam⁻¹ / Real.log (b : ℝ)))
      (weierstrassType φ lam (b : ℝ)) (Set.Ico 0 1) := by
  obtain ⟨C, hC⟩ := exists_holderWith_weierstrassType hφ_lip hφ_per hb hlam0 hlam1 hblam
  exact ⟨C, hC.holderOnWith (Set.Ico 0 1)⟩

end HolderRegularity

/-! ### $b$-adic nodes and finite-sum difference formulas -/

section AdicNodes

/-- The $b$-adic node $z_{n, k} = k / b^n$. -/
noncomputable def adicNode (b n k : ℕ) : ℝ :=
  (k : ℝ) / (b : ℝ) ^ n

/-- Definitional unfolding lemma for `adicNode`. -/
theorem adicNode_def (b n k : ℕ) : adicNode b n k = (k : ℝ) / (b : ℝ) ^ n :=
  rfl

/-- Decomposition of the child node $z_{n + 1, k b + j} = z_{n, k} + j / b^{n + 1}$. -/
theorem adicNode_mul_add {b : ℕ} (hb : 1 ≤ b) (n k j : ℕ) :
    adicNode b (n + 1) (k * b + j) = adicNode b n k + (j : ℝ) / (b : ℝ) ^ (n + 1) := by
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [adicNode_def, Nat.cast_add, Nat.cast_mul, pow_succ]
  field_simp [hb0]

private lemma periodic_adic_shift {E : Type*} {φ : ℝ → E} (hφ_per : Function.Periodic φ 1)
    {b : ℕ} (hb : 1 ≤ b) (n k j m : ℕ) :
    φ ((b : ℝ) ^ (m + (n + 1)) * adicNode b (n + 1) (k * b + j)) =
      φ ((b : ℝ) ^ (m + (n + 1)) * adicNode b n k) := by
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : (b : ℝ) ^ (m + (n + 1)) * adicNode b (n + 1) (k * b + j) =
      (((b ^ m * (k * b + j) : ℕ) : ℝ)) * 1 := by
    simp only [adicNode_def, pow_add]; push_cast; field_simp [hb0]
  have h2 : (b : ℝ) ^ (m + (n + 1)) * adicNode b n k = (((b ^ (m + 1) * k : ℕ) : ℝ)) * 1 := by
    simp only [adicNode_def, pow_add, pow_succ]; push_cast; field_simp [hb0]
  rw [h1, h2, hφ_per.nat_mul_eq, hφ_per.nat_mul_eq]

/-- Exact finite-sum formula for `W(z_{n+1, k b + j}) - W(z_{n, k})`. -/
theorem weierstrassType_adicNode_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {φ : ℝ → E} {lam : ℝ} {b : ℕ}
    (hφ_cont : Continuous φ) (hφ_per : Function.Periodic φ 1)
    (hb : 1 ≤ b) (hlam_abs : |lam| < 1) (hlam_ne : lam ≠ 0) (n k j : ℕ) :
    weierstrassType φ lam (b : ℝ) (adicNode b (n + 1) (k * b + j)) -
        weierstrassType φ lam (b : ℝ) (adicNode b n k) =
      lam ^ n • ∑ t ∈ Finset.range (n + 1),
        (lam⁻¹) ^ t • (φ (((k * b + j : ℕ) : ℝ) / (b : ℝ) ^ (t + 1)) -
          φ ((k : ℝ) / (b : ℝ) ^ t)) := by
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hS1 := summable_weierstrassType_term (b := (b : ℝ)) hφ_cont hφ_per hlam_abs
    (adicNode b (n + 1) (k * b + j))
  have hS2 := summable_weierstrassType_term (b := (b : ℝ)) hφ_cont hφ_per hlam_abs
    (adicNode b n k)
  have hdiff : weierstrassType φ lam (b : ℝ) (adicNode b (n + 1) (k * b + j)) -
      weierstrassType φ lam (b : ℝ) (adicNode b n k) =
      ∑' r : ℕ, lam ^ r • (φ ((b : ℝ) ^ r * adicNode b (n + 1) (k * b + j)) -
        φ ((b : ℝ) ^ r * adicNode b n k)) := by
    simp only [weierstrassType_def, smul_sub]; exact (hS1.tsum_sub hS2).symm
  have hSdiff : Summable (fun r : ℕ ↦
      lam ^ r • (φ ((b : ℝ) ^ r * adicNode b (n + 1) (k * b + j)) -
        φ ((b : ℝ) ^ r * adicNode b n k))) := by
    simpa only [smul_sub] using hS1.sub hS2
  rw [hdiff, ← hSdiff.sum_add_tsum_nat_add (n + 1)]
  have htail : (∑' m : ℕ, lam ^ (m + (n + 1)) •
      (φ ((b : ℝ) ^ (m + (n + 1)) * adicNode b (n + 1) (k * b + j)) -
        φ ((b : ℝ) ^ (m + (n + 1)) * adicNode b n k))) = 0 := by
    have hzero : ∀ m, lam ^ (m + (n + 1)) •
        (φ ((b : ℝ) ^ (m + (n + 1)) * adicNode b (n + 1) (k * b + j)) -
          φ ((b : ℝ) ^ (m + (n + 1)) * adicNode b n k)) = 0 := fun m ↦ by
      rw [periodic_adic_shift hφ_per hb n k j m, sub_self, smul_zero]
    simp only [hzero, tsum_zero]
  rw [htail, add_zero, ← Finset.sum_range_reflect (fun r ↦ lam ^ r •
    (φ ((b : ℝ) ^ r * adicNode b (n + 1) (k * b + j)) -
      φ ((b : ℝ) ^ r * adicNode b n k))) (n + 1), Finset.smul_sum]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have ht_le : t ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
  rw [show n + 1 - 1 - t = n - t by omega, smul_smul]
  have hpow_lam : lam ^ (n - t) = lam ^ n * (lam⁻¹) ^ t := by
    rw [inv_pow, ← mul_inv_cancel_right₀ (pow_ne_zero t hlam_ne) (lam ^ (n - t)),
      ← pow_add, Nat.sub_add_cancel ht_le]
  have harg1 : (b : ℝ) ^ (n - t) * adicNode b (n + 1) (k * b + j) =
      ((k * b + j : ℕ) : ℝ) / (b : ℝ) ^ (t + 1) := by
    simp only [adicNode_def]
    rw [show (b : ℝ) ^ (n + 1) = (b : ℝ) ^ (n - t) * (b : ℝ) ^ (t + 1) by
      rw [← pow_add]; congr 1; omega]
    field_simp [hb0]
  have harg2 : (b : ℝ) ^ (n - t) * adicNode b n k = (k : ℝ) / (b : ℝ) ^ t := by
    simp only [adicNode_def]
    rw [show (b : ℝ) ^ n = (b : ℝ) ^ (n - t) * (b : ℝ) ^ t by
      rw [← pow_add, Nat.sub_add_cancel ht_le]]
    field_simp [hb0]
  rw [hpow_lam, harg1, harg2]

private lemma norm_adic_diff_term_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : ℝ → E} {L : ℝ≥0} {lam : ℝ} {b : ℕ}
    (hφ_lip : LipschitzWith L φ) (hb : 2 ≤ b) (hlam0 : 0 < lam) (k j : ℕ) (hj : j < b) (t : ℕ) :
    ‖(lam⁻¹) ^ t • (φ (((k * b + j : ℕ) : ℝ) / (b : ℝ) ^ (t + 1)) -
      φ ((k : ℝ) / (b : ℝ) ^ t))‖ ≤ (L : ℝ) * (((b : ℝ) * lam)⁻¹) ^ t := by
  have hb0 : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hj_le : (j : ℝ) ≤ (b : ℝ) := by exact_mod_cast hj.le
  rw [norm_smul, Real.norm_eq_abs, abs_pow, abs_of_pos (inv_pos.mpr hlam0), ← dist_eq_norm]
  have hlip := hφ_lip.dist_le_mul (((k * b + j : ℕ) : ℝ) / (b : ℝ) ^ (t + 1))
    ((k : ℝ) / (b : ℝ) ^ t)
  have hdiff : ((k * b + j : ℕ) : ℝ) / (b : ℝ) ^ (t + 1) - (k : ℝ) / (b : ℝ) ^ t =
      (j : ℝ) / (b : ℝ) ^ (t + 1) := by
    push_cast; rw [pow_succ]; field_simp [hb0.ne']; ring
  have hdist_le : dist (((k * b + j : ℕ) : ℝ) / (b : ℝ) ^ (t + 1)) ((k : ℝ) / (b : ℝ) ^ t) ≤
      ((b : ℝ) ^ t)⁻¹ := by
    rw [Real.dist_eq, hdiff, abs_of_nonneg (by positivity), pow_succ, ← div_div, div_le_iff₀ hb0]
    exact (div_le_div_of_nonneg_right hj_le (pow_nonneg hb0.le t)).trans_eq
      (by rw [div_eq_mul_inv, mul_comm])
  calc
    (lam⁻¹) ^ t * dist (φ (((k * b + j : ℕ) : ℝ) / (b : ℝ) ^ (t + 1))) (φ ((k : ℝ) / (b : ℝ) ^ t))
      ≤ (lam⁻¹) ^ t * ((L : ℝ) * ((b : ℝ) ^ t)⁻¹) :=
        mul_le_mul_of_nonneg_left (hlip.trans (mul_le_mul_of_nonneg_left hdist_le L.coe_nonneg))
          (pow_nonneg (inv_nonneg.mpr hlam0.le) t)
    _ = (L : ℝ) * (((b : ℝ) * lam)⁻¹) ^ t := by rw [mul_inv, mul_pow, inv_pow]; ring

private lemma geom_sum_tail_le {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (m N : ℕ) :
    ∑ t ∈ Finset.range N, γ ^ (t + m) ≤ γ ^ m / (1 - γ) := by
  have h1 : 0 < 1 - γ := sub_pos.mpr hγ1
  have hsum : ∑ t ∈ Finset.range N, γ ^ (t + m) = γ ^ m * ∑ t ∈ Finset.range N, γ ^ t := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ ↦ by rw [pow_add, mul_comm]
  rw [hsum, geom_sum_eq hγ1.ne N]
  have hfrac : (γ ^ N - 1) / (γ - 1) ≤ (1 - γ)⁻¹ := by
    rw [show (γ ^ N - 1) / (γ - 1) = (1 - γ ^ N) / (1 - γ) by
      field_simp [show γ - 1 ≠ 0 by linarith, h1.ne']; ring, inv_eq_one_div]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hγ0 N]) h1.le
  exact (mul_le_mul_of_nonneg_left hfrac (pow_nonneg hγ0 m)).trans_eq (div_eq_mul_inv _ _).symm

private lemma adic_diff_term0 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : ℝ → E} (hφ_per : Function.Periodic φ 1) {b : ℕ} (hb : 1 ≤ b) (lam : ℝ) (k j : ℕ) :
    (lam⁻¹) ^ 0 • (φ (((k * b + j : ℕ) : ℝ) / (b : ℝ) ^ (0 + 1)) -
      φ ((k : ℝ) / (b : ℝ) ^ 0)) = φ ((j : ℝ) / (b : ℝ)) - φ 0 := by
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [pow_zero, one_smul, zero_add, pow_one, div_one]
  have harg1 : ((k * b + j : ℕ) : ℝ) / (b : ℝ) = (j : ℝ) / (b : ℝ) + (k : ℝ) * 1 := by
    push_cast; field_simp [hb0]; ring
  rw [harg1, hφ_per.nat_mul k, show (k : ℝ) = (k : ℝ) * 1 by ring, hφ_per.nat_mul_eq k]

/-- First-order difference estimate (`\label{formula1}` in `\label{mainformula}`):
with $\gamma = (b \lambda)^{-1}$,
$$
  \left\| \lambda^{-n} \big(W(z_{n+1, k b + j}) - W(z_{n, k})\big) - (\phi(j/b) - \phi(0)) \right\|
  \le \frac{L \gamma}{1 - \gamma}.
$$ -/
theorem norm_scaled_weierstrassType_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {φ : ℝ → E} {L : ℝ≥0} {lam : ℝ} {b : ℕ}
    (hφ_lip : LipschitzWith L φ) (hφ_per : Function.Periodic φ 1)
    (hb : 2 ≤ b) (hlam0 : 0 < lam) (hlam1 : lam < 1) (hblam : 1 < (b : ℝ) * lam)
    (n k j : ℕ) (hj : j < b) :
    let γ := ((b : ℝ) * lam)⁻¹
    ‖(lam ^ n)⁻¹ • (weierstrassType φ lam (b : ℝ) (adicNode b (n + 1) (k * b + j)) -
        weierstrassType φ lam (b : ℝ) (adicNode b n k)) -
      (φ ((j : ℝ) / (b : ℝ)) - φ 0)‖ ≤ (L : ℝ) * γ / (1 - γ) := by
  intro γ
  have hlam_abs : |lam| < 1 := by rwa [abs_of_pos hlam0]
  have hγ0 : 0 ≤ γ := inv_nonneg.mpr (by positivity)
  have hγ1 : γ < 1 := inv_lt_one_of_one_lt₀ hblam
  rw [weierstrassType_adicNode_sub hφ_lip.continuous hφ_per (by omega) hlam_abs hlam0.ne' n k j,
    inv_smul_smul₀ (pow_ne_zero n hlam0.ne'), Finset.sum_range_succ',
    adic_diff_term0 hφ_per (by omega) lam k j, add_sub_cancel_right]
  calc ‖∑ t ∈ Finset.range n, (lam⁻¹) ^ (t + 1) •
        (φ (((k * b + j : ℕ) : ℝ) / (b : ℝ) ^ (t + 1 + 1)) - φ ((k : ℝ) / (b : ℝ) ^ (t + 1)))‖
      ≤ ∑ t ∈ Finset.range n, ‖(lam⁻¹) ^ (t + 1) •
        (φ (((k * b + j : ℕ) : ℝ) / (b : ℝ) ^ (t + 1 + 1)) - φ ((k : ℝ) / (b : ℝ) ^ (t + 1)))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ t ∈ Finset.range n, (L : ℝ) * γ ^ (t + 1) :=
        Finset.sum_le_sum fun t _ ↦ norm_adic_diff_term_le hφ_lip hb hlam0 k j hj (t + 1)
    _ = (L : ℝ) * ∑ t ∈ Finset.range n, γ ^ (t + 1) := by rw [← Finset.mul_sum]
    _ ≤ (L : ℝ) * (γ ^ 1 / (1 - γ)) :=
        mul_le_mul_of_nonneg_left (geom_sum_tail_le hγ0 hγ1 1 n) L.coe_nonneg
    _ = (L : ℝ) * γ / (1 - γ) := by rw [pow_one, mul_div_assoc]

/-- Second-order difference estimate (`\label{formula2}` in `\label{mainformula}`):
for `1 ≤ n` and $\gamma = (b \lambda)^{-1}$,
$$
  \left\| \lambda^{-n} \big(W(z_{n+1, k b + j}) - W(z_{n, k})\big)
    - \big(\phi(j/b) - \phi(0) + \lambda^{-1}(\phi(k/b + j/b^2) - \phi(k/b))\big) \right\|
  \le \frac{L \gamma^2}{1 - \gamma}.
$$ -/
theorem norm_scaled_weierstrassType_sub_second_order_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {φ : ℝ → E} {L : ℝ≥0} {lam : ℝ} {b : ℕ}
    (hφ_lip : LipschitzWith L φ) (hφ_per : Function.Periodic φ 1)
    (hb : 2 ≤ b) (hlam0 : 0 < lam) (hlam1 : lam < 1) (hblam : 1 < (b : ℝ) * lam)
    {n : ℕ} (hn : 1 ≤ n) (k j : ℕ) (hj : j < b) :
    let γ := ((b : ℝ) * lam)⁻¹
    ‖(lam ^ n)⁻¹ • (weierstrassType φ lam (b : ℝ) (adicNode b (n + 1) (k * b + j)) -
        weierstrassType φ lam (b : ℝ) (adicNode b n k)) -
      (φ ((j : ℝ) / (b : ℝ)) - φ 0 +
        lam⁻¹ • (φ ((k : ℝ) / (b : ℝ) + (j : ℝ) / (b : ℝ) ^ 2) - φ ((k : ℝ) / (b : ℝ))))‖ ≤
      (L : ℝ) * γ ^ 2 / (1 - γ) := by
  intro γ
  have hb0 : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hlam_abs : |lam| < 1 := by rwa [abs_of_pos hlam0]
  have hγ0 : 0 ≤ γ := inv_nonneg.mpr (by positivity)
  have hγ1 : γ < 1 := inv_lt_one_of_one_lt₀ hblam
  rw [weierstrassType_adicNode_sub hφ_lip.continuous hφ_per (by omega) hlam_abs hlam0.ne' n k j,
    inv_smul_smul₀ (pow_ne_zero n hlam0.ne')]
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Finset.sum_range_succ', Finset.sum_range_succ', adic_diff_term0 hφ_per (by omega) lam k j]
  have hterm1 : (lam⁻¹) ^ (0 + 1) • (φ (((k * b + j : ℕ) : ℝ) / (b : ℝ) ^ (0 + 1 + 1)) -
      φ ((k : ℝ) / (b : ℝ) ^ (0 + 1))) =
      lam⁻¹ • (φ ((k : ℝ) / (b : ℝ) + (j : ℝ) / (b : ℝ) ^ 2) - φ ((k : ℝ) / (b : ℝ))) := by
    simp only [zero_add, pow_one]; congr 2; push_cast; field_simp [hb0.ne']
  rw [hterm1]
  have hcancel : (∑ t ∈ Finset.range m, (lam⁻¹) ^ (t + 1 + 1) •
      (φ (((k * b + j : ℕ) : ℝ) / (b : ℝ) ^ (t + 1 + 1 + 1)) -
        φ ((k : ℝ) / (b : ℝ) ^ (t + 1 + 1))) +
      lam⁻¹ • (φ ((k : ℝ) / (b : ℝ) + (j : ℝ) / (b : ℝ) ^ 2) - φ ((k : ℝ) / (b : ℝ))) +
      (φ ((j : ℝ) / (b : ℝ)) - φ 0)) -
      (φ ((j : ℝ) / (b : ℝ)) - φ 0 +
        lam⁻¹ • (φ ((k : ℝ) / (b : ℝ) + (j : ℝ) / (b : ℝ) ^ 2) - φ ((k : ℝ) / (b : ℝ)))) =
      ∑ t ∈ Finset.range m, (lam⁻¹) ^ (t + 2) •
        (φ (((k * b + j : ℕ) : ℝ) / (b : ℝ) ^ (t + 2 + 1)) - φ ((k : ℝ) / (b : ℝ) ^ (t + 2))) := by
    abel
  rw [hcancel]
  calc ‖∑ t ∈ Finset.range m, (lam⁻¹) ^ (t + 2) •
        (φ (((k * b + j : ℕ) : ℝ) / (b : ℝ) ^ (t + 2 + 1)) - φ ((k : ℝ) / (b : ℝ) ^ (t + 2)))‖
      ≤ ∑ t ∈ Finset.range m, ‖(lam⁻¹) ^ (t + 2) •
        (φ (((k * b + j : ℕ) : ℝ) / (b : ℝ) ^ (t + 2 + 1)) - φ ((k : ℝ) / (b : ℝ) ^ (t + 2)))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ t ∈ Finset.range m, (L : ℝ) * γ ^ (t + 2) :=
        Finset.sum_le_sum fun t _ ↦ norm_adic_diff_term_le hφ_lip hb hlam0 k j hj (t + 2)
    _ = (L : ℝ) * ∑ t ∈ Finset.range m, γ ^ (t + 2) := by rw [← Finset.mul_sum]
    _ ≤ (L : ℝ) * (γ ^ 2 / (1 - γ)) :=
        mul_le_mul_of_nonneg_left (geom_sum_tail_le hγ0 hγ1 2 m) L.coe_nonneg
    _ = (L : ℝ) * γ ^ 2 / (1 - γ) := by rw [mul_div_assoc]

end AdicNodes

/-! ### Coboundary telescoping identity and unit-circle specialization -/

section Coboundary

/-- Coboundary telescoping identity: if `W₀` is continuous and `1`-periodic,
`|lam| < 1`, and `φ x = W₀ x - lam • W₀ (b * x)`, then `weierstrassType φ lam b x = W₀ x`. -/
theorem weierstrassType_coboundary {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {W₀ : ℝ → E} {lam : ℝ} {b : ℕ}
    (hW₀_cont : Continuous W₀) (hW₀_per : Function.Periodic W₀ 1) (hlam : |lam| < 1) (x : ℝ) :
    weierstrassType (fun y ↦ W₀ y - lam • W₀ ((b : ℝ) * y)) lam (b : ℝ) x = W₀ x := by
  have hS := summable_weierstrassType_term (b := (b : ℝ)) hW₀_cont hW₀_per hlam x
  have hS_shift : Summable (fun n : ℕ ↦ lam ^ (n + 1) • W₀ ((b : ℝ) ^ (n + 1) * x)) :=
    (summable_nat_add_iff 1).mpr hS
  have hterm : (fun n : ℕ ↦ lam ^ n • (W₀ ((b : ℝ) ^ n * x) -
      lam • W₀ ((b : ℝ) * ((b : ℝ) ^ n * x)))) =
      (fun n : ℕ ↦ lam ^ n • W₀ ((b : ℝ) ^ n * x) -
        lam ^ (n + 1) • W₀ ((b : ℝ) ^ (n + 1) * x)) := by
    ext n; rw [smul_sub, smul_smul, ← pow_succ, ← mul_assoc, ← pow_succ']
  rw [weierstrassType_def, hterm, hS.tsum_sub hS_shift]
  have hsplit := hS.sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one, pow_zero, one_smul, one_mul] at hsplit
  exact sub_eq_of_eq_add hsplit.symm

/-- The unit-circle parameterization $x \mapsto (\cos(2\pi x), \sin(2\pi x))$ in
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def unitCircleMap (x : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![Real.cos (2 * Real.pi * x), Real.sin (2 * Real.pi * x)]

/-- Definitional unfolding lemma for `unitCircleMap`. -/
theorem unitCircleMap_def (x : ℝ) :
    unitCircleMap x =
      (EuclideanSpace.equiv (Fin 2) ℝ).symm
        ![Real.cos (2 * Real.pi * x), Real.sin (2 * Real.pi * x)] :=
  rfl

/-- `unitCircleMap` is `1`-periodic. -/
theorem unitCircleMap_periodic : Function.Periodic unitCircleMap 1 := fun x ↦ by
  simp only [unitCircleMap_def, mul_add, mul_one, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- `unitCircleMap` is Lipschitz continuous with Lipschitz constant `2 * π`. -/
theorem lipschitzWith_unitCircleMap :
    LipschitzWith (Real.toNNReal (2 * Real.pi)) unitCircleMap := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have h0 : ‖(unitCircleMap x - unitCircleMap y) 0‖ ^ 2 =
      (Real.cos (2 * Real.pi * x) - Real.cos (2 * Real.pi * y)) ^ 2 := by
    simp [unitCircleMap_def, Real.norm_eq_abs]
  have h1 : ‖(unitCircleMap x - unitCircleMap y) 1‖ ^ 2 =
      (Real.sin (2 * Real.pi * x) - Real.sin (2 * Real.pi * y)) ^ 2 := by
    simp [unitCircleMap_def, Real.norm_eq_abs]
  have htrig : (Real.cos (2 * Real.pi * x) - Real.cos (2 * Real.pi * y)) ^ 2 +
      (Real.sin (2 * Real.pi * x) - Real.sin (2 * Real.pi * y)) ^ 2 =
      (2 * Real.sin (Real.pi * (x - y))) ^ 2 := by
    have hc : Real.cos (2 * Real.pi * x) - Real.cos (2 * Real.pi * y) =
        -2 * Real.sin (Real.pi * (x + y)) * Real.sin (Real.pi * (x - y)) := by
      rw [Real.cos_sub_cos]; ring_nf
    have hs : Real.sin (2 * Real.pi * x) - Real.sin (2 * Real.pi * y) =
        2 * Real.sin (Real.pi * (x - y)) * Real.cos (Real.pi * (x + y)) := by
      rw [Real.sin_sub_sin]; ring_nf
    rw [hc, hs]
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi * (x + y)), sq_nonneg (Real.sin (Real.pi * (x - y)))]
  rw [h0, h1, htrig, Real.sqrt_sq_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
  have hsin : |Real.sin (Real.pi * (x - y))| ≤ |Real.pi * (x - y)| := Real.abs_sin_le_abs
  rw [abs_mul, abs_of_nonneg Real.pi_pos.le, ← Real.dist_eq] at hsin
  linarith

/-- Specialization of `weierstrassType_coboundary` to `unitCircleMap`: for `b : ℕ` and `|lam| < 1`,
the coboundary `x ↦ unitCircleMap x - lam • unitCircleMap (b * x)` generates `unitCircleMap`. -/
theorem weierstrassType_unitCircleMap_coboundary {lam : ℝ} {b : ℕ} (hlam : |lam| < 1) :
    weierstrassType (fun x ↦ unitCircleMap x - lam • unitCircleMap ((b : ℝ) * x)) lam (b : ℝ) =
      unitCircleMap := by
  ext x
  exact congr_fun (congr_arg (EuclideanSpace.equiv (Fin 2) ℝ)
    (weierstrassType_coboundary lipschitzWith_unitCircleMap.continuous
      unitCircleMap_periodic hlam x)) _

end Coboundary

end Papers.arxiv_2210_12434
