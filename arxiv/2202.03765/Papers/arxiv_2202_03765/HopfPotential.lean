/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arkadiusz Bochniak, "Towards modified
   bimetric theories within non-product spectral geometry", arXiv:2202.03765,
   https://arxiv.org/abs/2202.03765, DOI: https://doi.org/10.1088/1751-8121/ac9438. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_03765.HopfReduction

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The Doubled Hopf Model: Closed-Form Potential, Diagonal Limit, and Bimetric Symmetry

Formalizes the second half of Section 3 ("The Hopf model") of
`main.tex` (Bochniak, 2022), evaluating the auxiliary integrals
$I_{0,c}, I_{0,s}, I_{2,s}$ into the exact
closed-form rational-logarithmic Hopf potential Eqs. (3.9)–(3.11), deriving the equal-scale
specializations $a_1 = a_2$ and $b_1 = b_2$, proving the continuous diagonal limit
$b_1 \to b_2 a_1 / a_2$ (repaired Eq. (3.12)) and disproving the omitted $2\pi^2$ factor in the
source, and establishing the bimetric potential representation $\mathbb{V}$ and its sheet-exchange
symmetry Eqs. (3.13)–(3.15).

## Main declarations

- `Papers.arxiv_2202_03765.hopfLogNumeratorF`,
  `Papers.arxiv_2202_03765.hopfPolyNumeratorG`,
  `Papers.arxiv_2202_03765.hopfPotential_eq_closed_form`:
  closed-form rational-logarithmic potential Eqs. (3.9)–(3.11).
- `Papers.arxiv_2202_03765.hopfPotential_eq_of_a_eq`,
  `Papers.arxiv_2202_03765.hopfPotential_eq_of_b_eq`,
  `Papers.arxiv_2202_03765.log_scale_ratio_eq_zero_iff`:
  equal-scale specializations and logarithm vanishing criterion.
- `Papers.arxiv_2202_03765.hopfPotential_diagonal_ratio`,
  `Papers.arxiv_2202_03765.tendsto_hopfPotential_diagonal`,
  `Papers.arxiv_2202_03765.tendsto_hopfClosedForm_diagonal`,
  `Papers.arxiv_2202_03765.not_tendsto_hopfPotential_diagonal_literal_typo`:
  diagonal limit Eq. (3.12) and Erratum 2b disproof of the missing $2\pi^2$ factor.
- `Papers.arxiv_2202_03765.hopfBimetricPotential`,
  `Papers.arxiv_2202_03765.hopfBimetricPotential_of_ne`,
  `Papers.arxiv_2202_03765.tendsto_hopfBimetricPotential_diagonal`,
  `Papers.arxiv_2202_03765.hopfPotential_eq_bimetricPotential`,
  `Papers.arxiv_2202_03765.hopfBimetricPotential_mul_det_symm`,
  `Papers.arxiv_2202_03765.hopfPotential_nonvacuous_witness`:
  Hopf bimetric potential $\mathbb{V}$ (Eqs. (3.13)–(3.15)) and non-vacuous witness.

## Source correspondence

Corresponds to `main.tex`, Section 3 (`\section{The Hopf model}`,
lines 771–807):

- Lines 771–784, Eqs. (3.9)–(3.11): `hopfLogNumeratorF`, `hopfPolyNumeratorG`,
  `hopfPotential_eq_closed_form`.
- Lines 786–787: `hopfPotential_eq_of_a_eq`, `hopfPotential_eq_of_b_eq`,
  `log_scale_ratio_eq_zero_iff`.
- Lines 788–791, Eq. (3.12): `hopfPotential_diagonal_ratio`, `tendsto_hopfPotential_diagonal`,
  `tendsto_hopfClosedForm_diagonal`, `not_tendsto_hopfPotential_diagonal_literal_typo`.
- Lines 793–806, Eqs. (3.13)–(3.15): `hopfBimetricPotential`, `hopfBimetricPotential_of_ne`,
  `tendsto_hopfBimetricPotential_diagonal`, `hopfPotential_eq_bimetricPotential`,
  `hopfBimetricPotential_mul_det_symm`, `hopfPotential_nonvacuous_witness`.

## Formalization Notes

- **Eq. (3.12) (line 790, Erratum 2b)**: omits the overall $2\pi^2$ factor in the limit
  $\lim_{b_1 \to b_2 a_1 / a_2} \widehat{V}(g_1, g_2)$; disproved in
  `Papers.arxiv_2202_03765.not_tendsto_hopfPotential_diagonal_literal_typo`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace Papers.arxiv_2202_03765

/-! ### Section 1: Closed-Form Rational-Logarithmic Potential (Eqs. (3.9)–(3.11)) -/

section ClosedForm

/-- The logarithmic numerator $F(a_1, a_2, b_1, b_2)$ in Eq. (3.10). -/
def hopfLogNumeratorF (a₁ a₂ b₁ b₂ : ℝ) : ℝ :=
  4 * a₁ ^ 2 * a₂ ^ 2 * b₁ ^ 2 * b₂ ^ 2 * (a₁ - a₂) * (b₁ - b₂) *
    Real.log (a₁ * b₂ / (a₂ * b₁))

/-- Definitional unfolding of `hopfLogNumeratorF`. -/
theorem hopfLogNumeratorF_def (a₁ a₂ b₁ b₂ : ℝ) :
    hopfLogNumeratorF a₁ a₂ b₁ b₂ =
      4 * a₁ ^ 2 * a₂ ^ 2 * b₁ ^ 2 * b₂ ^ 2 * (a₁ - a₂) * (b₁ - b₂) *
        Real.log (a₁ * b₂ / (a₂ * b₁)) := rfl

/-- The polynomial numerator $G(a_1, a_2, b_1, b_2)$ in Eq. (3.11). -/
def hopfPolyNumeratorG (a₁ a₂ b₁ b₂ : ℝ) : ℝ :=
  (a₂ ^ 2 * b₁ ^ 2 - a₁ ^ 2 * b₂ ^ 2) *
    (a₁ ^ 2 * b₁ ^ 2 * a₂ * (b₁ - 2 * b₂) + a₂ ^ 2 * b₂ ^ 2 * a₁ * (b₂ - 2 * b₁) +
      a₁ ^ 3 * b₁ ^ 2 * b₂ + a₂ ^ 3 * b₂ ^ 2 * b₁)

/-- Definitional unfolding of `hopfPolyNumeratorG`. -/
theorem hopfPolyNumeratorG_def (a₁ a₂ b₁ b₂ : ℝ) :
    hopfPolyNumeratorG a₁ a₂ b₁ b₂ =
      (a₂ ^ 2 * b₁ ^ 2 - a₁ ^ 2 * b₂ ^ 2) *
        (a₁ ^ 2 * b₁ ^ 2 * a₂ * (b₁ - 2 * b₂) + a₂ ^ 2 * b₂ ^ 2 * a₁ * (b₂ - 2 * b₁) +
          a₁ ^ 3 * b₁ ^ 2 * b₂ + a₂ ^ 3 * b₂ ^ 2 * b₁) := rfl

private lemma integral_inv_linear_sq {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∫ u in (0 : ℝ)..1, ((a ^ 2 * (1 - u) + b ^ 2 * u) ^ 2)⁻¹ = (a ^ 2 * b ^ 2)⁻¹ := by
  let L : ℝ → ℝ := fun u ↦ a ^ 2 * (1 - u) + b ^ 2 * u
  let P : ℝ → ℝ := fun u ↦ u / (a ^ 2 * L u)
  have hL_pos : ∀ u ∈ Icc (0 : ℝ) 1, 0 < L u := fun u hu ↦
    hopfLinear_pos_of_mem_simplex ha hb (by linarith [hu.2]) hu.1 (by ring)
  have hL_deriv : ∀ u : ℝ, HasDerivAt L (b ^ 2 - a ^ 2) u := fun u ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ a ^ 2 * (1 - x)) (-a ^ 2) u := by
      simpa using ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).const_mul (a ^ 2)
    have h2 : HasDerivAt (fun x : ℝ ↦ b ^ 2 * x) (b ^ 2) u := by
      simpa using (hasDerivAt_id u).const_mul (b ^ 2)
    exact (h1.add h2).congr_deriv (by ring)
  have hP_deriv : ∀ u ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt P ((L u ^ 2)⁻¹) u := by
    intro u hu
    rw [Set.uIcc_of_le zero_le_one] at hu
    have hLu : L u ≠ 0 := (hL_pos u hu).ne'
    have hden : a ^ 2 * L u ≠ 0 := mul_ne_zero (pow_ne_zero 2 ha) hLu
    have hq := (hasDerivAt_id u).div ((hL_deriv u).const_mul (a ^ 2)) hden
    refine hq.congr_deriv ?_
    have hid : L u - u * (b ^ 2 - a ^ 2) = a ^ 2 := by dsimp only [L]; ring
    field_simp [ha, hLu]
    calc L u - id u * (b ^ 2 - a ^ 2)
        = L u - u * (b ^ 2 - a ^ 2) := rfl
      _ = a ^ 2 := hid
  have hcont : ContinuousOn (fun u : ℝ ↦ (L u ^ 2)⁻¹) (Icc 0 1) :=
    ContinuousOn.inv₀ (by fun_prop) fun u hu ↦ pow_ne_zero 2 (hL_pos u hu).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hP_deriv
    (hcont.intervalIntegrable_of_Icc zero_le_one)]
  dsimp only [P, L]
  simp only [sub_self, mul_zero, zero_add, zero_div, sub_zero, mul_one]
  rw [one_div]

private lemma integral_delta_div_linear_mul {a₁ a₂ b₁ b₂ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) :
    ∫ u in (0 : ℝ)..1,
        (a₂ ^ 2 * b₁ ^ 2 - a₁ ^ 2 * b₂ ^ 2) /
          ((a₁ ^ 2 * (1 - u) + b₁ ^ 2 * u) * (a₂ ^ 2 * (1 - u) + b₂ ^ 2 * u)) =
      -2 * Real.log (a₁ * b₂ / (a₂ * b₁)) := by
  let L₁ : ℝ → ℝ := fun u ↦ a₁ ^ 2 * (1 - u) + b₁ ^ 2 * u
  let L₂ : ℝ → ℝ := fun u ↦ a₂ ^ 2 * (1 - u) + b₂ ^ 2 * u
  let P : ℝ → ℝ := fun u ↦ Real.log (L₁ u / L₂ u)
  have hL₁_pos : ∀ u ∈ Icc (0 : ℝ) 1, 0 < L₁ u := fun u hu ↦
    hopfLinear_pos_of_mem_simplex ha₁.ne' hb₁.ne' (by linarith [hu.2]) hu.1 (by ring)
  have hL₂_pos : ∀ u ∈ Icc (0 : ℝ) 1, 0 < L₂ u := fun u hu ↦
    hopfLinear_pos_of_mem_simplex ha₂.ne' hb₂.ne' (by linarith [hu.2]) hu.1 (by ring)
  have hd1 (u : ℝ) : HasDerivAt L₁ (b₁ ^ 2 - a₁ ^ 2) u := by
    have h1 : HasDerivAt (fun x : ℝ ↦ a₁ ^ 2 * (1 - x)) (-a₁ ^ 2) u := by
      simpa using ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).const_mul (a₁ ^ 2)
    have h2 : HasDerivAt (fun x : ℝ ↦ b₁ ^ 2 * x) (b₁ ^ 2) u := by
      simpa using (hasDerivAt_id u).const_mul (b₁ ^ 2)
    exact (h1.add h2).congr_deriv (by ring)
  have hd2 (u : ℝ) : HasDerivAt L₂ (b₂ ^ 2 - a₂ ^ 2) u := by
    have h1 : HasDerivAt (fun x : ℝ ↦ a₂ ^ 2 * (1 - x)) (-a₂ ^ 2) u := by
      simpa using ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).const_mul (a₂ ^ 2)
    have h2 : HasDerivAt (fun x : ℝ ↦ b₂ ^ 2 * x) (b₂ ^ 2) u := by
      simpa using (hasDerivAt_id u).const_mul (b₂ ^ 2)
    exact (h1.add h2).congr_deriv (by ring)
  have hP_deriv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt P ((a₂ ^ 2 * b₁ ^ 2 - a₁ ^ 2 * b₂ ^ 2) / (L₁ u * L₂ u)) u := by
    intro u hu
    rw [Set.uIcc_of_le zero_le_one] at hu
    have h1 : 0 < L₁ u := hL₁_pos u hu
    have h2 : 0 < L₂ u := hL₂_pos u hu
    have hratio : L₁ u / L₂ u ≠ 0 := div_ne_zero h1.ne' h2.ne'
    have hq := (hd1 u).div (hd2 u) h2.ne'
    have hlog := (Real.hasDerivAt_log hratio).comp u hq
    refine hlog.congr_deriv ?_
    have hwr : L₂ u * (b₁ ^ 2 - a₁ ^ 2) - L₁ u * (b₂ ^ 2 - a₂ ^ 2) =
        b₁ ^ 2 * a₂ ^ 2 - a₁ ^ 2 * b₂ ^ 2 := by
      dsimp only [L₁, L₂]; ring
    field_simp [h1.ne', h2.ne']
    exact hwr
  have hcont : ContinuousOn (fun u : ℝ ↦
      (a₂ ^ 2 * b₁ ^ 2 - a₁ ^ 2 * b₂ ^ 2) / (L₁ u * L₂ u)) (Icc 0 1) :=
    ContinuousOn.div continuousOn_const (by fun_prop) fun u hu ↦
      mul_ne_zero (hL₁_pos u hu).ne' (hL₂_pos u hu).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hP_deriv
    (hcont.intervalIntegrable_of_Icc zero_le_one)]
  dsimp only [P, L₁, L₂]
  simp only [sub_self, mul_zero, zero_add, sub_zero, mul_one]
  have hrat : (b₁ ^ 2 / b₂ ^ 2) / ((a₁ ^ 2 + 0) / (a₂ ^ 2 + 0)) =
      (a₁ * b₂ / (a₂ * b₁))⁻¹ ^ 2 := by
    field_simp [ha₁.ne', ha₂.ne', hb₁.ne', hb₂.ne']
    ring
  rw [← Real.log_div (by positivity) (by positivity), hrat, Real.log_pow, Real.log_inv]
  ring

/-- **Closed-form rational-logarithmic Hopf potential (Eqs. (3.9)–(3.11))**: for all positive
scales `a₁, a₂, b₁, b₂` with `a₂ * b₁ ≠ a₁ * b₂`,
$$\widehat{V}(g_1, g_2) = \frac{2\pi^2}{(a_2 b_1 - a_1 b_2)(a_2 b_1 + a_1 b_2)^2}
\bigl(F(a_1, a_2, b_1, b_2) + G(a_1, a_2, b_1, b_2)\bigr).$$ -/
theorem hopfPotential_eq_closed_form {a₁ a₂ b₁ b₂ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hsep : a₂ * b₁ ≠ a₁ * b₂) :
    hopfPotential a₁ a₂ b₁ b₂ =
      2 * Real.pi ^ 2 / ((a₂ * b₁ - a₁ * b₂) * (a₂ * b₁ + a₁ * b₂) ^ 2) *
        (hopfLogNumeratorF a₁ a₂ b₁ b₂ + hopfPolyNumeratorG a₁ a₂ b₁ b₂) := by
  let Δ : ℝ := a₂ ^ 2 * b₁ ^ 2 - a₁ ^ 2 * b₂ ^ 2
  have hΔ : Δ ≠ 0 := by
    have hfac : Δ = (a₂ * b₁ - a₁ * b₂) * (a₂ * b₁ + a₁ * b₂) := by dsimp only [Δ]; ring
    rw [hfac]
    exact mul_ne_zero (sub_ne_zero.mpr hsep) (by positivity)
  let L₁ : ℝ → ℝ := fun u ↦ a₁ ^ 2 * (1 - u) + b₁ ^ 2 * u
  let L₂ : ℝ → ℝ := fun u ↦ a₂ ^ 2 * (1 - u) + b₂ ^ 2 * u
  have hL₁_pos : ∀ u ∈ Icc (0 : ℝ) 1, 0 < L₁ u := fun u hu ↦
    hopfLinear_pos_of_mem_simplex ha₁.ne' hb₁.ne' (by linarith [hu.2]) hu.1 (by ring)
  have hL₂_pos : ∀ u ∈ Icc (0 : ℝ) 1, 0 < L₂ u := fun u hu ↦
    hopfLinear_pos_of_mem_simplex ha₂.ne' hb₂.ne' (by linarith [hu.2]) hu.1 (by ring)
  have hi_L1 : IntervalIntegrable (fun u : ℝ ↦ (L₁ u ^ 2)⁻¹) volume 0 1 :=
    (ContinuousOn.inv₀ (by fun_prop) fun u hu ↦
      pow_ne_zero 2 (hL₁_pos u hu).ne').intervalIntegrable_of_Icc zero_le_one
  have hi_L2 : IntervalIntegrable (fun u : ℝ ↦ (L₂ u ^ 2)⁻¹) volume 0 1 :=
    (ContinuousOn.inv₀ (by fun_prop) fun u hu ↦
      pow_ne_zero 2 (hL₂_pos u hu).ne').intervalIntegrable_of_Icc zero_le_one
  have hi_L12 : IntervalIntegrable (fun u : ℝ ↦ Δ / (L₁ u * L₂ u)) volume 0 1 :=
    (ContinuousOn.div continuousOn_const (by fun_prop) fun u hu ↦
      mul_ne_zero (hL₁_pos u hu).ne' (hL₂_pos u hu).ne').intervalIntegrable_of_Icc zero_le_one
  have hint_L1 : (∫ u in (0 : ℝ)..1, (L₁ u ^ 2)⁻¹) = (a₁ ^ 2 * b₁ ^ 2)⁻¹ :=
    integral_inv_linear_sq ha₁.ne' hb₁.ne'
  have hint_L2 : (∫ u in (0 : ℝ)..1, (L₂ u ^ 2)⁻¹) = (a₂ ^ 2 * b₂ ^ 2)⁻¹ :=
    integral_inv_linear_sq ha₂.ne' hb₂.ne'
  have hint_L12 : (∫ u in (0 : ℝ)..1, Δ / (L₁ u * L₂ u)) = -2 * Real.log (a₁ * b₂ / (a₂ * b₁)) :=
    integral_delta_div_linear_mul ha₁ ha₂ hb₁ hb₂
  have hbasis_c0 :
      hopfIntegralCos a₁ a₂ b₁ b₂ 0 =
        Real.pi ^ 2 / Δ ^ 2 * (b₂ ^ 2 / a₂ ^ 2 + b₁ ^ 2 / a₁ ^ 2 +
          4 * b₁ ^ 2 * b₂ ^ 2 / Δ * Real.log (a₁ * b₂ / (a₂ * b₁))) := by
    rw [hopfIntegralCos_eq_simplex_zero_one ha₁.ne' ha₂.ne' hb₁.ne' hb₂.ne' (by simp)]
    have hsplit : (∫ u in (0 : ℝ)..1, (1 - u) ^ 2 / (L₁ u ^ 2 * L₂ u ^ 2)) =
        Δ⁻¹ ^ 2 * ∫ u in (0 : ℝ)..1,
          (b₂ ^ 4 * (L₂ u ^ 2)⁻¹ +
            ((-2 * b₁ ^ 2 * b₂ ^ 2 / Δ) * (Δ / (L₁ u * L₂ u)) +
            b₁ ^ 4 * (L₁ u ^ 2)⁻¹)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at hu
      have h1 : L₁ u ≠ 0 := (hL₁_pos u hu).ne'
      have h2 : L₂ u ≠ 0 := (hL₂_pos u hu).ne'
      have hsub : b₁ ^ 2 * L₂ u - b₂ ^ 2 * L₁ u = Δ * (1 - u) := by dsimp only [Δ, L₁, L₂]; ring
      field_simp [hΔ, h1, h2]
      calc (1 - u) ^ 2 * Δ ^ 2 = (Δ * (1 - u)) ^ 2 := by ring
        _ = (b₁ ^ 2 * L₂ u - b₂ ^ 2 * L₁ u) ^ 2 := by rw [hsub]
        _ = _ := by ring
    rw [hsplit, intervalIntegral.integral_add (hi_L2.const_mul _)
      ((hi_L12.const_mul _).add (hi_L1.const_mul _)),
      intervalIntegral.integral_add (hi_L12.const_mul _) (hi_L1.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hint_L2, hint_L12, hint_L1]
    field_simp [ha₁.ne', ha₂.ne', hb₁.ne', hb₂.ne', hΔ]
    ring
  have hbasis_s0 :
      hopfIntegralSin a₁ a₂ b₁ b₂ 0 =
        Real.pi ^ 2 / Δ ^ 2 * (-2 -
          2 * (a₂ ^ 2 * b₁ ^ 2 + a₁ ^ 2 * b₂ ^ 2) / Δ * Real.log (a₁ * b₂ / (a₂ * b₁))) := by
    rw [hopfIntegralSin_eq_simplex_zero_one ha₁.ne' ha₂.ne' hb₁.ne' hb₂.ne' (by simp)]
    have hsplit : (∫ u in (0 : ℝ)..1, (1 - u) * u / (L₁ u ^ 2 * L₂ u ^ 2)) =
        Δ⁻¹ ^ 2 * ∫ u in (0 : ℝ)..1,
          (-(a₂ ^ 2 * b₂ ^ 2) * (L₂ u ^ 2)⁻¹ +
            (((a₂ ^ 2 * b₁ ^ 2 + a₁ ^ 2 * b₂ ^ 2) / Δ) * (Δ / (L₁ u * L₂ u)) +
            -(a₁ ^ 2 * b₁ ^ 2) * (L₁ u ^ 2)⁻¹)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at hu
      have h1 : L₁ u ≠ 0 := (hL₁_pos u hu).ne'
      have h2 : L₂ u ≠ 0 := (hL₂_pos u hu).ne'
      have hsub1 : b₁ ^ 2 * L₂ u - b₂ ^ 2 * L₁ u = Δ * (1 - u) := by dsimp only [Δ, L₁, L₂]; ring
      have hsub2 : a₂ ^ 2 * L₁ u - a₁ ^ 2 * L₂ u = Δ * u := by dsimp only [Δ, L₁, L₂]; ring
      field_simp [hΔ, h1, h2]
      calc u * (1 - u) * Δ ^ 2 = (Δ * (1 - u)) * (Δ * u) := by ring
        _ = (b₁ ^ 2 * L₂ u - b₂ ^ 2 * L₁ u) * (a₂ ^ 2 * L₁ u - a₁ ^ 2 * L₂ u) := by
          rw [hsub1, hsub2]
        _ = _ := by ring
    rw [hsplit, intervalIntegral.integral_add (hi_L2.const_mul _)
      ((hi_L12.const_mul _).add (hi_L1.const_mul _)),
      intervalIntegral.integral_add (hi_L12.const_mul _) (hi_L1.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hint_L2, hint_L12, hint_L1]
    field_simp [ha₁.ne', ha₂.ne', hb₁.ne', hb₂.ne', hΔ]
    ring
  have hbasis_s2 :
      hopfIntegralSin a₁ a₂ b₁ b₂ 2 =
        Real.pi ^ 2 / Δ ^ 2 * (a₂ ^ 2 / b₂ ^ 2 + a₁ ^ 2 / b₁ ^ 2 +
          4 * a₁ ^ 2 * a₂ ^ 2 / Δ * Real.log (a₁ * b₂ / (a₂ * b₁))) := by
    rw [hopfIntegralSin_eq_simplex_two_three ha₁.ne' ha₂.ne' hb₁.ne' hb₂.ne' (by simp)]
    have hsplit : (∫ u in (0 : ℝ)..1, u ^ 2 / (L₁ u ^ 2 * L₂ u ^ 2)) =
        Δ⁻¹ ^ 2 * ∫ u in (0 : ℝ)..1,
          (a₂ ^ 4 * (L₂ u ^ 2)⁻¹ +
            ((-2 * a₁ ^ 2 * a₂ ^ 2 / Δ) * (Δ / (L₁ u * L₂ u)) +
            a₁ ^ 4 * (L₁ u ^ 2)⁻¹)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at hu
      have h1 : L₁ u ≠ 0 := (hL₁_pos u hu).ne'
      have h2 : L₂ u ≠ 0 := (hL₂_pos u hu).ne'
      have hsub : a₂ ^ 2 * L₁ u - a₁ ^ 2 * L₂ u = Δ * u := by dsimp only [Δ, L₁, L₂]; ring
      field_simp [hΔ, h1, h2]
      calc u ^ 2 * Δ ^ 2 = (Δ * u) ^ 2 := by ring
        _ = (a₂ ^ 2 * L₁ u - a₁ ^ 2 * L₂ u) ^ 2 := by rw [hsub]
        _ = _ := by ring
    rw [hsplit, intervalIntegral.integral_add (hi_L2.const_mul _)
      ((hi_L12.const_mul _).add (hi_L1.const_mul _)),
      intervalIntegral.integral_add (hi_L12.const_mul _) (hi_L1.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hint_L2, hint_L12, hint_L1]
    field_simp [ha₁.ne', ha₂.ne', hb₁.ne', hb₂.ne', hΔ]
    ring
  rw [hopfPotential_eq_hopfIntegral ha₁.ne' ha₂.ne' hb₁.ne' hb₂.ne', hbasis_c0, hbasis_s0,
    hbasis_s2, hopfLogNumeratorF_def, hopfPolyNumeratorG_def]
  have hsum_pos : a₂ * b₁ + a₁ * b₂ ≠ 0 := by positivity
  have hsub_ne : a₂ * b₁ - a₁ * b₂ ≠ 0 := sub_ne_zero.mpr hsep
  have hΔ_eq : Δ = (a₂ * b₁ - a₁ * b₂) * (a₂ * b₁ + a₁ * b₂) := by dsimp only [Δ]; ring
  rw [hΔ_eq]
  field_simp [ha₁.ne', ha₂.ne', hb₁.ne', hb₂.ne', hsub_ne, hsum_pos]
  ring

end ClosedForm

/-! ### Section 2: Equal-Scale Specializations and Diagonal Limit (Eq. (3.12), Erratum 2b) -/

section SpecializationsAndLimit

/-- Specialization of $\widehat{V}(g_1, g_2)$ when $a_1 = a_2$ (line 786):
$\widehat{V}(g_1, g_2) = 2\pi^2 a_1^2 (b_1 - b_2)^2$. -/
theorem hopfPotential_eq_of_a_eq {a₁ b₁ b₂ : ℝ} (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) :
    hopfPotential a₁ a₁ b₁ b₂ = 2 * Real.pi ^ 2 * a₁ ^ 2 * (b₁ - b₂) ^ 2 := by
  by_cases hbb : b₁ = b₂
  · subst hbb
    rw [hopfPotential_eq_det_trace_integral ha₁.ne' ha₁.ne' hb₁.ne' hb₁.ne']
    simp
  · have hsep : a₁ * b₁ ≠ a₁ * b₂ := fun heq ↦ hbb (mul_left_cancel₀ ha₁.ne' heq)
    rw [hopfPotential_eq_closed_form ha₁ ha₁ hb₁ hb₂ hsep, hopfLogNumeratorF_def,
      hopfPolyNumeratorG_def]
    have hsub : a₁ * b₁ - a₁ * b₂ ≠ 0 := sub_ne_zero.mpr hsep
    have hsum : a₁ * b₁ + a₁ * b₂ ≠ 0 := by positivity
    field_simp [hsub, hsum]
    ring

/-- Specialization of $\widehat{V}(g_1, g_2)$ when $b_1 = b_2$ (line 786):
$\widehat{V}(g_1, g_2) = 2\pi^2 (a_1 - a_2)^2 b_1^2$. -/
theorem hopfPotential_eq_of_b_eq {a₁ a₂ b₁ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hb₁ : 0 < b₁) :
    hopfPotential a₁ a₂ b₁ b₁ = 2 * Real.pi ^ 2 * (a₁ - a₂) ^ 2 * b₁ ^ 2 := by
  by_cases haa : a₁ = a₂
  · subst haa
    rw [hopfPotential_eq_det_trace_integral ha₁.ne' ha₁.ne' hb₁.ne' hb₁.ne']
    simp
  · have hsep : a₂ * b₁ ≠ a₁ * b₁ := fun heq ↦ haa (mul_right_cancel₀ hb₁.ne' heq).symm
    rw [hopfPotential_eq_closed_form ha₁ ha₂ hb₁ hb₁ hsep, hopfLogNumeratorF_def,
      hopfPolyNumeratorG_def]
    have hsub : a₂ * b₁ - a₁ * b₁ ≠ 0 := sub_ne_zero.mpr hsep
    have hsum : a₂ * b₁ + a₁ * b₁ ≠ 0 := by positivity
    field_simp [hsub, hsum]
    ring

/-- The logarithm $\log(a_1 b_2 / (a_2 b_1))$ vanishes if and only if $a_1 / a_2 = b_1 / b_2$
for positive scales (line 788). -/
theorem log_scale_ratio_eq_zero_iff {a₁ a₂ b₁ b₂ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) :
    Real.log (a₁ * b₂ / (a₂ * b₁)) = 0 ↔ a₁ / a₂ = b₁ / b₂ := by
  have hpos : 0 < a₁ * b₂ / (a₂ * b₁) := by positivity
  rw [Real.log_eq_zero, or_iff_right hpos.ne', or_iff_left (by linarith),
    div_eq_one_iff_eq (mul_pos ha₂ hb₁).ne', div_eq_div_iff ha₂.ne' hb₂.ne']
  constructor <;> intro h <;> linarith

/-- Exact value of `hopfPotential` on the diagonal locus $b_1 / b_2 = a_1 / a_2$ (Eq. (3.12)
at $b_1 = b_2 (a_1 / a_2)$):
$$\widehat{V}\bigl(a_1, a_2, b_2 \tfrac{a_1}{a_2}, b_2\bigr) =
2\pi^2 \frac{b_2^2}{a_2^2}(a_1 - a_2)^2 (a_1^2 + a_2^2).$$ -/
theorem hopfPotential_diagonal_ratio {a₁ a₂ b₂ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂) :
    hopfPotential a₁ a₂ (b₂ * (a₁ / a₂)) b₂ =
      2 * Real.pi ^ 2 * (b₂ ^ 2 / a₂ ^ 2) * (a₁ - a₂) ^ 2 * (a₁ ^ 2 + a₂ ^ 2) := by
  have hb₁ : 0 < b₂ * (a₁ / a₂) := by positivity
  rw [hopfPotential_eq_simplex_integral ha₁.ne' ha₂.ne' hb₁.ne' hb₂.ne']
  have hcongr :
      (∫ u in (0 : ℝ)..1,
        (a₁ ^ 2 * a₂ ^ 2 * (b₂ * (a₁ / a₂) - b₂) ^ 2 * (1 - u) +
            (b₂ * (a₁ / a₂)) ^ 2 * b₂ ^ 2 * (a₁ - a₂) ^ 2 * u) *
          (a₁ ^ 2 * (b₂ * (a₁ / a₂)) ^ 2 * (a₂ ^ 2 * (1 - u) + b₂ ^ 2 * u) +
            a₂ ^ 2 * b₂ ^ 2 * (a₁ ^ 2 * (1 - u) + (b₂ * (a₁ / a₂)) ^ 2 * u)) /
          ((a₁ ^ 2 * (1 - u) + (b₂ * (a₁ / a₂)) ^ 2 * u) ^ 2 *
            (a₂ ^ 2 * (1 - u) + b₂ ^ 2 * u) ^ 2)) =
      b₂ ^ 4 * (a₁ - a₂) ^ 2 * (a₁ ^ 2 + a₂ ^ 2) *
        ∫ u in (0 : ℝ)..1, ((a₂ ^ 2 * (1 - u) + b₂ ^ 2 * u) ^ 2)⁻¹ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hu
    have hL2 : a₂ ^ 2 * (1 - u) + b₂ ^ 2 * u ≠ 0 :=
      (hopfLinear_pos_of_mem_simplex ha₂.ne' hb₂.ne' (by linarith [hu.2]) hu.1
        (by ring)).ne'
    have hL1_eq : a₁ ^ 2 * (1 - u) + (b₂ * (a₁ / a₂)) ^ 2 * u =
        (a₁ / a₂) ^ 2 * (a₂ ^ 2 * (1 - u) + b₂ ^ 2 * u) := by
      field_simp [ha₂.ne']
    rw [hL1_eq]
    field_simp [ha₁.ne', ha₂.ne', hL2]
  rw [hcongr, integral_inv_linear_sq ha₂.ne' hb₂.ne']
  field_simp [ha₂.ne', hb₂.ne']

private lemma continuousAt_hopfPotential_b₁ {a₁ a₂ b₁₀ b₂ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hb₁₀ : 0 < b₁₀) (hb₂ : 0 < b₂) :
    ContinuousAt (fun b₁ ↦ hopfPotential a₁ a₂ b₁ b₂) b₁₀ := by
  let F : ℝ → ℝ → ℝ := fun b₁ u ↦
    (a₁ ^ 2 * a₂ ^ 2 * (b₁ - b₂) ^ 2 * (1 - u) + b₁ ^ 2 * b₂ ^ 2 * (a₁ - a₂) ^ 2 * u) *
      (a₁ ^ 2 * b₁ ^ 2 * (a₂ ^ 2 * (1 - u) + b₂ ^ 2 * u) +
        a₂ ^ 2 * b₂ ^ 2 * (a₁ ^ 2 * (1 - u) + b₁ ^ 2 * u)) /
      ((a₁ ^ 2 * (1 - u) + b₁ ^ 2 * u) ^ 2 * (a₂ ^ 2 * (1 - u) + b₂ ^ 2 * u) ^ 2)
  have hev_eq : (fun b₁ ↦ hopfPotential a₁ a₂ b₁ b₂) =ᶠ[𝓝 b₁₀]
      fun b₁ ↦ 2 * Real.pi ^ 2 * ∫ u in (0 : ℝ)..1, F b₁ u := by
    filter_upwards [eventually_gt_nhds hb₁₀] with b₁ hb₁
    exact hopfPotential_eq_simplex_integral ha₁.ne' ha₂.ne' hb₁.ne' hb₂.ne'
  rw [continuousAt_congr hev_eq]
  refine ContinuousAt.const_mul ?_ (2 * Real.pi ^ 2)
  let bmin : ℝ := b₁₀ / 2
  let bmax : ℝ := 2 * b₁₀
  have hmem_nhds : Ioo bmin bmax ∈ 𝓝 b₁₀ :=
    Ioo_mem_nhds (by dsimp only [bmin]; linarith) (by dsimp only [bmax]; linarith)
  have hm1 : 0 < min (a₁ ^ 2) (bmin ^ 2) := lt_min (by positivity) (by positivity)
  have hm2 : 0 < min (a₂ ^ 2) (b₂ ^ 2) := lt_min (by positivity) (by positivity)
  let numBound : ℝ :=
    (a₁ ^ 2 * a₂ ^ 2 * (max (|bmin - b₂|) (|bmax - b₂|)) ^ 2 +
        bmax ^ 2 * b₂ ^ 2 * (a₁ - a₂) ^ 2) *
      (a₁ ^ 2 * bmax ^ 2 * (a₂ ^ 2 + b₂ ^ 2) + a₂ ^ 2 * b₂ ^ 2 * (a₁ ^ 2 + bmax ^ 2))
  let C : ℝ := numBound / ((min (a₁ ^ 2) (bmin ^ 2)) ^ 2 * (min (a₂ ^ 2) (b₂ ^ 2)) ^ 2)
  refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ ↦ C) ?_ ?_
    intervalIntegrable_const ?_
  · filter_upwards [hmem_nhds] with b₁ hb₁
    have hb₁_pos : 0 < b₁ := by dsimp only [bmin] at hb₁; linarith [hb₁.1]
    have hcont : ContinuousOn (F b₁) (uIoc 0 1) := by
      rw [Set.uIoc_of_le zero_le_one]
      refine ContinuousOn.div (by fun_prop) (by fun_prop) fun u hu ↦ mul_ne_zero
        (pow_ne_zero 2 (hopfLinear_pos_of_mem_simplex ha₁.ne' hb₁_pos.ne'
          (by linarith [hu.2]) hu.1.le (by ring)).ne')
        (pow_ne_zero 2 (hopfLinear_pos_of_mem_simplex ha₂.ne' hb₂.ne'
          (by linarith [hu.2]) hu.1.le (by ring)).ne')
    exact hcont.aestronglyMeasurable measurableSet_uIoc
  · filter_upwards [hmem_nhds] with b₁ hb₁
    refine ae_of_all _ fun u hu ↦ ?_
    rw [Set.uIoc_of_le zero_le_one] at hu
    have hu0 : 0 ≤ u := hu.1.le
    have hu1 : 0 ≤ 1 - u := by linarith [hu.2]
    have h1u : 1 - u ≤ 1 := by linarith [hu.1]
    have hu_le : u ≤ 1 := hu.2
    have hbmin_pos : 0 < bmin := by dsimp only [bmin]; positivity
    have hb₁_pos : 0 < b₁ := hbmin_pos.trans hb₁.1
    have hb₁_sq_lo : bmin ^ 2 ≤ b₁ ^ 2 := by nlinarith [hb₁.1, hbmin_pos]
    have hb₁_sq_hi : b₁ ^ 2 ≤ bmax ^ 2 := by nlinarith [hb₁.2, hb₁_pos]
    have hL1_lo : min (a₁ ^ 2) (bmin ^ 2) ≤ a₁ ^ 2 * (1 - u) + b₁ ^ 2 * u := by
      calc min (a₁ ^ 2) (bmin ^ 2)
          = min (a₁ ^ 2) (bmin ^ 2) * (1 - u) + min (a₁ ^ 2) (bmin ^ 2) * u := by ring
        _ ≤ a₁ ^ 2 * (1 - u) + b₁ ^ 2 * u := add_le_add
            (mul_le_mul_of_nonneg_right (min_le_left _ _) hu1)
            (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans hb₁_sq_lo) hu0)
    have hL2_lo : min (a₂ ^ 2) (b₂ ^ 2) ≤ a₂ ^ 2 * (1 - u) + b₂ ^ 2 * u := by
      calc min (a₂ ^ 2) (b₂ ^ 2)
          = min (a₂ ^ 2) (b₂ ^ 2) * (1 - u) + min (a₂ ^ 2) (b₂ ^ 2) * u := by ring
        _ ≤ a₂ ^ 2 * (1 - u) + b₂ ^ 2 * u := add_le_add
            (mul_le_mul_of_nonneg_right (min_le_left _ _) hu1)
            (mul_le_mul_of_nonneg_right (min_le_right _ _) hu0)
    have hden_lo : (min (a₁ ^ 2) (bmin ^ 2)) ^ 2 * (min (a₂ ^ 2) (b₂ ^ 2)) ^ 2 ≤
        (a₁ ^ 2 * (1 - u) + b₁ ^ 2 * u) ^ 2 * (a₂ ^ 2 * (1 - u) + b₂ ^ 2 * u) ^ 2 :=
      mul_le_mul (pow_le_pow_left₀ hm1.le hL1_lo 2) (pow_le_pow_left₀ hm2.le hL2_lo 2)
        (by positivity) (by positivity)
    have hdiff_sq : (b₁ - b₂) ^ 2 ≤ (max (|bmin - b₂|) (|bmax - b₂|)) ^ 2 := by
      have habs : |b₁ - b₂| ≤ max (|bmin - b₂|) (|bmax - b₂|) := by
        rw [le_max_iff, abs_le, abs_le]
        have hlo : bmin - b₂ ≤ b₁ - b₂ := by linarith [hb₁.1]
        have hhi : b₁ - b₂ ≤ bmax - b₂ := by linarith [hb₁.2]
        by_cases hneg : 0 ≤ b₁ - b₂
        · right
          exact ⟨by linarith [le_abs_self (bmax - b₂)], hhi.trans (le_abs_self _)⟩
        · left
          have : -(b₁ - b₂) ≤ |bmin - b₂| := by linarith [neg_le_abs (bmin - b₂)]
          exact ⟨by linarith, by linarith [le_abs_self (bmin - b₂)]⟩
      calc (b₁ - b₂) ^ 2 = |b₁ - b₂| ^ 2 := (sq_abs _).symm
        _ ≤ (max (|bmin - b₂|) (|bmax - b₂|)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hnum_hi :
        (a₁ ^ 2 * a₂ ^ 2 * (b₁ - b₂) ^ 2 * (1 - u) + b₁ ^ 2 * b₂ ^ 2 * (a₁ - a₂) ^ 2 * u) *
          (a₁ ^ 2 * b₁ ^ 2 * (a₂ ^ 2 * (1 - u) + b₂ ^ 2 * u) +
            a₂ ^ 2 * b₂ ^ 2 * (a₁ ^ 2 * (1 - u) + b₁ ^ 2 * u)) ≤ numBound := by
      have hfac1 : a₁ ^ 2 * a₂ ^ 2 * (b₁ - b₂) ^ 2 * (1 - u) +
          b₁ ^ 2 * b₂ ^ 2 * (a₁ - a₂) ^ 2 * u ≤
          a₁ ^ 2 * a₂ ^ 2 * (max (|bmin - b₂|) (|bmax - b₂|)) ^ 2 +
            bmax ^ 2 * b₂ ^ 2 * (a₁ - a₂) ^ 2 := by
        refine add_le_add ?_ ?_
        · calc a₁ ^ 2 * a₂ ^ 2 * (b₁ - b₂) ^ 2 * (1 - u)
              ≤ a₁ ^ 2 * a₂ ^ 2 * (max (|bmin - b₂|) (|bmax - b₂|)) ^ 2 * 1 := by
                refine mul_le_mul (mul_le_mul_of_nonneg_left hdiff_sq (by positivity)) h1u hu1
                  (by positivity)
            _ = a₁ ^ 2 * a₂ ^ 2 * (max (|bmin - b₂|) (|bmax - b₂|)) ^ 2 := mul_one _
        · calc b₁ ^ 2 * b₂ ^ 2 * (a₁ - a₂) ^ 2 * u
              ≤ bmax ^ 2 * b₂ ^ 2 * (a₁ - a₂) ^ 2 * 1 := by
                refine mul_le_mul (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hb₁_sq_hi (by positivity)) (by positivity))
                  hu_le hu0 (by positivity)
            _ = bmax ^ 2 * b₂ ^ 2 * (a₁ - a₂) ^ 2 := mul_one _
      have hfac2 : a₁ ^ 2 * b₁ ^ 2 * (a₂ ^ 2 * (1 - u) + b₂ ^ 2 * u) +
          a₂ ^ 2 * b₂ ^ 2 * (a₁ ^ 2 * (1 - u) + b₁ ^ 2 * u) ≤
          a₁ ^ 2 * bmax ^ 2 * (a₂ ^ 2 + b₂ ^ 2) + a₂ ^ 2 * b₂ ^ 2 * (a₁ ^ 2 + bmax ^ 2) := by
        have hL2_hi : a₂ ^ 2 * (1 - u) + b₂ ^ 2 * u ≤ a₂ ^ 2 + b₂ ^ 2 := by
          nlinarith [sq_nonneg a₂, sq_nonneg b₂]
        have hL1_hi : a₁ ^ 2 * (1 - u) + b₁ ^ 2 * u ≤ a₁ ^ 2 + bmax ^ 2 := by
          nlinarith [sq_nonneg a₁, hb₁_sq_hi]
        refine add_le_add ?_ ?_
        · exact mul_le_mul (mul_le_mul_of_nonneg_left hb₁_sq_hi (by positivity)) hL2_hi
            (by positivity) (by positivity)
        · exact mul_le_mul_of_nonneg_left hL1_hi (by positivity)
      exact mul_le_mul hfac1 hfac2 (by positivity) (by positivity)
    have hF_nonneg : 0 ≤ F b₁ u := by dsimp only [F]; positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hF_nonneg]
    exact div_le_div₀ (by positivity) hnum_hi (by positivity) hden_lo
  · refine ae_of_all _ fun u hu ↦ ?_
    rw [Set.uIoc_of_le zero_le_one] at hu
    have hden : (a₁ ^ 2 * (1 - u) + b₁₀ ^ 2 * u) ^ 2 * (a₂ ^ 2 * (1 - u) + b₂ ^ 2 * u) ^ 2 ≠ 0 :=
      mul_ne_zero
        (pow_ne_zero 2 (hopfLinear_pos_of_mem_simplex ha₁.ne' hb₁₀.ne'
          (by linarith [hu.2]) hu.1.le (by ring)).ne')
        (pow_ne_zero 2 (hopfLinear_pos_of_mem_simplex ha₂.ne' hb₂.ne'
          (by linarith [hu.2]) hu.1.le (by ring)).ne')
    dsimp only [F]
    fun_prop (disch := exact hden)

/-- **Repaired Eq. (3.12)**: as $b_1 \to b_2 (a_1 / a_2)$, the Hopf potential converges
continuously to $2\pi^2 \frac{b_2^2}{a_2^2} (a_1 - a_2)^2 (a_1^2 + a_2^2)$. -/
theorem tendsto_hopfPotential_diagonal {a₁ a₂ b₂ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂) :
    Tendsto (fun b₁ ↦ hopfPotential a₁ a₂ b₁ b₂) (𝓝 (b₂ * (a₁ / a₂)))
      (𝓝 (2 * Real.pi ^ 2 * (b₂ ^ 2 / a₂ ^ 2) * (a₁ - a₂) ^ 2 * (a₁ ^ 2 + a₂ ^ 2))) := by
  have hb₁₀ : 0 < b₂ * (a₁ / a₂) := by positivity
  rw [← hopfPotential_diagonal_ratio ha₁ ha₂ hb₂]
  exact (continuousAt_hopfPotential_b₁ ha₁ ha₂ hb₁₀ hb₂).tendsto

/-- **Repaired Eq. (3.12) along the rational-logarithmic closed form**: along
$b_1 \ne b_2(a_1/a_2)$, the closed-form RHS of Eq. (3.9) converges to
$2\pi^2 \frac{b_2^2}{a_2^2} (a_1 - a_2)^2 (a_1^2 + a_2^2)$. -/
theorem tendsto_hopfClosedForm_diagonal {a₁ a₂ b₂ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂) :
    Tendsto (fun b₁ ↦
        2 * Real.pi ^ 2 / ((a₂ * b₁ - a₁ * b₂) * (a₂ * b₁ + a₁ * b₂) ^ 2) *
          (hopfLogNumeratorF a₁ a₂ b₁ b₂ + hopfPolyNumeratorG a₁ a₂ b₁ b₂))
      (𝓝[≠] (b₂ * (a₁ / a₂)))
      (𝓝 (2 * Real.pi ^ 2 * (b₂ ^ 2 / a₂ ^ 2) * (a₁ - a₂) ^ 2 * (a₁ ^ 2 + a₂ ^ 2))) := by
  have hb₁₀ : 0 < b₂ * (a₁ / a₂) := by positivity
  have hev : (fun b₁ ↦ hopfPotential a₁ a₂ b₁ b₂) =ᶠ[𝓝[≠] (b₂ * (a₁ / a₂))]
      fun b₁ ↦
        2 * Real.pi ^ 2 / ((a₂ * b₁ - a₁ * b₂) * (a₂ * b₁ + a₁ * b₂) ^ 2) *
          (hopfLogNumeratorF a₁ a₂ b₁ b₂ + hopfPolyNumeratorG a₁ a₂ b₁ b₂) := by
    have hgt : ∀ᶠ b₁ in 𝓝[≠] (b₂ * (a₁ / a₂)), 0 < b₁ :=
      nhdsWithin_le_nhds (eventually_gt_nhds hb₁₀)
    have hne : ∀ᶠ b₁ in 𝓝[≠] (b₂ * (a₁ / a₂)), b₁ ≠ b₂ * (a₁ / a₂) :=
      eventually_mem_nhdsWithin
    filter_upwards [hgt, hne] with b₁ hb₁ hb₁_ne
    have hsep : a₂ * b₁ ≠ a₁ * b₂ := fun h ↦ hb₁_ne (by
      have heq : b₁ = b₂ * (a₁ / a₂) := by field_simp [ha₂.ne']; linarith
      exact heq)
    exact hopfPotential_eq_closed_form ha₁ ha₂ hb₁ hb₂ hsep
  exact ((tendsto_hopfPotential_diagonal ha₁ ha₂ hb₂).mono_left nhdsWithin_le_nhds).congr' hev

/-- **Erratum 2b disproof of Eq. (3.12)**: Eq. (3.12) in the source omits the overall factor
$2\pi^2$, claiming $\lim_{b_1 \to b_2 a_1 / a_2} \widehat{V}(g_1, g_2) =
\frac{b_2^2}{a_2^2}(a_1 - a_2)^2(a_1^2 + a_2^2)$. At $(a_1, a_2, b_2) = (2, 1, 1)$, the true
limit is $10\pi^2$ while the literal printed RHS is $5$. -/
theorem not_tendsto_hopfPotential_diagonal_literal_typo :
    ¬ Tendsto (fun b₁ ↦ hopfPotential 2 1 b₁ 1) (𝓝 (1 * ((2 : ℝ) / 1)))
        (𝓝 ((1 ^ 2 / 1 ^ 2) * (2 - 1) ^ 2 * (2 ^ 2 + 1 ^ 2))) ∧
      ¬ Tendsto (fun b₁ ↦ hopfPotential 2 1 b₁ 1) (𝓝[≠] (1 * ((2 : ℝ) / 1)))
        (𝓝 ((1 ^ 2 / 1 ^ 2) * (2 - 1) ^ 2 * (2 ^ 2 + 1 ^ 2))) := by
  have htrue := tendsto_hopfPotential_diagonal (a₁ := 2) (a₂ := 1) (b₂ := 1)
    two_pos one_pos one_pos
  have hneq : (2 * Real.pi ^ 2 * ((1 : ℝ) ^ 2 / 1 ^ 2) * (2 - 1) ^ 2 * (2 ^ 2 + 1 ^ 2)) ≠
      ((1 : ℝ) ^ 2 / 1 ^ 2) * (2 - 1) ^ 2 * (2 ^ 2 + 1 ^ 2) := by
    have hpi : 3 < Real.pi := Real.pi_gt_three
    nlinarith [sq_nonneg Real.pi]
  constructor
  · intro hfalse
    exact hneq (tendsto_nhds_unique htrue hfalse)
  · intro hfalse
    exact hneq (tendsto_nhds_unique (htrue.mono_left nhdsWithin_le_nhds) hfalse)

end SpecializationsAndLimit

/-! ### Section 3: Hopf Bimetric Potential $\mathbb{V}$ and Symmetry (Eqs. (3.13)–(3.15)) -/

section BimetricPotential

/-- The Hopf bimetric interaction potential $\mathbb{V}(x, y)$ (Eq. (3.14)), continuously extended
to the diagonal $x = y$ as $(y - 1)^2 (y^2 + 1)$. -/
def hopfBimetricPotential (x y : ℝ) : ℝ :=
  if x = y then (y - 1) ^ 2 * (y ^ 2 + 1)
  else
    4 * x ^ 2 * y ^ 2 * (x - 1) * (y - 1) / ((x - y) * (x + y) ^ 2) * Real.log (y / x) +
      x ^ 2 * y ^ 2 + 1 - 2 * x * y * (x * y + 1) / (x + y)

/-- Definitional unfolding of `hopfBimetricPotential`. -/
theorem hopfBimetricPotential_def (x y : ℝ) :
    hopfBimetricPotential x y =
      if x = y then (y - 1) ^ 2 * (y ^ 2 + 1)
      else
        4 * x ^ 2 * y ^ 2 * (x - 1) * (y - 1) / ((x - y) * (x + y) ^ 2) * Real.log (y / x) +
          x ^ 2 * y ^ 2 + 1 - 2 * x * y * (x * y + 1) / (x + y) := rfl

@[simp, grind =]
theorem hopfBimetricPotential_self (y : ℝ) :
    hopfBimetricPotential y y = (y - 1) ^ 2 * (y ^ 2 + 1) := by
  rw [hopfBimetricPotential_def, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]

/-- **Eq. (3.14)**: off-diagonal rational-logarithmic formula for `hopfBimetricPotential x y`
when `x ≠ y`. -/
theorem hopfBimetricPotential_of_ne {x y : ℝ} (hxy : x ≠ y) :
    hopfBimetricPotential x y =
      4 * x ^ 2 * y ^ 2 * (x - 1) * (y - 1) / ((x - y) * (x + y) ^ 2) * Real.log (y / x) +
        x ^ 2 * y ^ 2 + 1 - 2 * x * y * (x * y + 1) / (x + y) := by
  rw [hopfBimetricPotential_def, ite_eq_right_iff.mpr (fun h ↦ (hxy h).elim)]

/-- **Eq. (3.13)**: factorization $\widehat{V}(g_1, g_2) =
2\pi^2\,\mathbb{V}(b_1 / b_2, a_1 / a_2)\,(a_2^2 b_2^2)$ valid for **all** positive scales
`a₁, a₂, b₁, b₂` (both off and on the diagonal $b_1 / b_2 = a_1 / a_2$). -/
theorem hopfPotential_eq_bimetricPotential {a₁ a₂ b₁ b₂ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) :
    hopfPotential a₁ a₂ b₁ b₂ =
      2 * Real.pi ^ 2 * hopfBimetricPotential (b₁ / b₂) (a₁ / a₂) * (a₂ ^ 2 * b₂ ^ 2) := by
  by_cases hdiag : b₁ / b₂ = a₁ / a₂
  · have hb₁_eq : b₁ = b₂ * (a₁ / a₂) := by
      rw [div_eq_div_iff hb₂.ne' ha₂.ne'] at hdiag
      field_simp [ha₂.ne']
      linarith
    rw [hdiag, hopfBimetricPotential_self, hb₁_eq, hopfPotential_diagonal_ratio ha₁ ha₂ hb₂]
    field_simp [ha₂.ne', hb₂.ne']
  · have hsep : a₂ * b₁ ≠ a₁ * b₂ := fun h ↦ hdiag ((div_eq_div_iff hb₂.ne' ha₂.ne').mpr (by
      linarith))
    rw [hopfPotential_eq_closed_form ha₁ ha₂ hb₁ hb₂ hsep,
      hopfBimetricPotential_of_ne hdiag, hopfLogNumeratorF_def, hopfPolyNumeratorG_def]
    have hlog_eq : a₁ * b₂ / (a₂ * b₁) = (a₁ / a₂) / (b₁ / b₂) := by
      field_simp [ha₂.ne', hb₁.ne', hb₂.ne']
    rw [hlog_eq]
    have hsub1 : a₂ * b₁ - a₁ * b₂ ≠ 0 := sub_ne_zero.mpr hsep
    have hsum1 : a₂ * b₁ + a₁ * b₂ ≠ 0 := by positivity
    have hsub2 : b₁ / b₂ - a₁ / a₂ ≠ 0 := sub_ne_zero.mpr hdiag
    have hsum2 : b₁ / b₂ + a₁ / a₂ ≠ 0 := by positivity
    field_simp [ha₁.ne', ha₂.ne', hb₁.ne', hb₂.ne', hsub1, hsum1, hsub2, hsum2]
    ring

/-- Continuity of `x ↦ hopfBimetricPotential x y` at the diagonal $x = y$ for `0 < y`. -/
theorem tendsto_hopfBimetricPotential_diagonal {y : ℝ} (hy : 0 < y) :
    Tendsto (fun x ↦ hopfBimetricPotential x y) (𝓝 y)
      (𝓝 (hopfBimetricPotential y y)) := by
  have hev : (fun x ↦ hopfBimetricPotential x y) =ᶠ[𝓝 y]
      fun x ↦ (2 * Real.pi ^ 2)⁻¹ * hopfPotential y 1 x 1 := by
    filter_upwards [eventually_gt_nhds (by positivity : (0 : ℝ) < y)] with x hx
    have h := hopfPotential_eq_bimetricPotential hy one_pos hx one_pos
    rw [div_one, div_one, one_pow, one_mul, mul_one] at h
    have hpi : 2 * Real.pi ^ 2 ≠ 0 := by positivity
    rw [h, inv_mul_cancel_left₀ hpi]
  have hlim := (tendsto_hopfPotential_diagonal hy one_pos one_pos).const_mul (2 * Real.pi ^ 2)⁻¹
  have hpi : 2 * Real.pi ^ 2 ≠ 0 := by positivity
  have harg : (1 : ℝ) * (y / 1) = y := by ring
  have hval : (2 * Real.pi ^ 2)⁻¹ * (2 * Real.pi ^ 2 * ((1 : ℝ) ^ 2 / 1 ^ 2) * (y - 1) ^ 2 *
      (y ^ 2 + 1 ^ 2)) = hopfBimetricPotential y y := by
    rw [hopfBimetricPotential_self]
    field_simp [hpi]
  rw [harg, hval] at hlim
  exact hlim.congr' hev.symm

/-- Sheet-exchange symmetry of `hopfPotential`: $\widehat{V}(a_1, a_2, b_1, b_2) =
\widehat{V}(a_2, a_1, b_2, b_1)$ for all scales `a₁, a₂, b₁, b₂`. -/
private lemma hopfPotential_symm (a₁ a₂ b₁ b₂ : ℝ) :
    hopfPotential a₁ a₂ b₁ b₂ = hopfPotential a₂ a₁ b₂ b₁ := by
  rw [hopfPotential_def, hopfPotential_def]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  have hc1 : ((hopfScale b₂ a₂ j)⁻¹ - (hopfScale b₁ a₁ j)⁻¹) ^ 2 =
      ((hopfScale b₁ a₁ j)⁻¹ - (hopfScale b₂ a₂ j)⁻¹) ^ 2 := by ring
  have hc2 : (hopfScale b₁ a₁ k)⁻¹ ^ 2 + (hopfScale b₂ a₂ k)⁻¹ ^ 2 =
      (hopfScale b₂ a₂ k)⁻¹ ^ 2 + (hopfScale b₁ a₁ k)⁻¹ ^ 2 := by ring
  have hint :
      (∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        (ξ : EuclideanSpace ℝ (Fin 4)) j ^ 2 * (ξ : EuclideanSpace ℝ (Fin 4)) k ^ 2 /
          (hopfMetricQuadForm b₁ a₁ ξ ^ 2 * hopfMetricQuadForm b₂ a₂ ξ ^ 2)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere) =
      ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        (ξ : EuclideanSpace ℝ (Fin 4)) j ^ 2 * (ξ : EuclideanSpace ℝ (Fin 4)) k ^ 2 /
          (hopfMetricQuadForm b₂ a₂ ξ ^ 2 * hopfMetricQuadForm b₁ a₁ ξ ^ 2)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere := by
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    ring
  rw [hc1, hc2, hint]

/-- **Eq. (3.15)**: sheet-exchange symmetry
$$\mathbb{V}(b_1 / b_2, a_1 / a_2)\,(a_2^2 b_2^2) =
\mathbb{V}(b_2 / b_1, a_2 / a_1)\,(a_1^2 b_1^2)$$
valid for **all** positive scales `a₁, a₂, b₁, b₂`. -/
theorem hopfBimetricPotential_mul_det_symm {a₁ a₂ b₁ b₂ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) :
    hopfBimetricPotential (b₁ / b₂) (a₁ / a₂) * (a₂ ^ 2 * b₂ ^ 2) =
      hopfBimetricPotential (b₂ / b₁) (a₂ / a₁) * (a₁ ^ 2 * b₁ ^ 2) := by
  have h1 := hopfPotential_eq_bimetricPotential ha₁ ha₂ hb₁ hb₂
  have h2 := hopfPotential_eq_bimetricPotential ha₂ ha₁ hb₂ hb₁
  rw [hopfPotential_symm a₁ a₂ b₁ b₂] at h1
  have heq : 2 * Real.pi ^ 2 * hopfBimetricPotential (b₁ / b₂) (a₁ / a₂) * (a₂ ^ 2 * b₂ ^ 2) =
      2 * Real.pi ^ 2 * hopfBimetricPotential (b₂ / b₁) (a₂ / a₁) * (a₁ ^ 2 * b₁ ^ 2) :=
    h1.symm.trans h2
  have hpi : 2 * Real.pi ^ 2 ≠ 0 := by positivity
  calc hopfBimetricPotential (b₁ / b₂) (a₁ / a₂) * (a₂ ^ 2 * b₂ ^ 2)
      = (2 * Real.pi ^ 2)⁻¹ *
          (2 * Real.pi ^ 2 * hopfBimetricPotential (b₁ / b₂) (a₁ / a₂) * (a₂ ^ 2 * b₂ ^ 2)) := by
        field_simp [hpi]
    _ = (2 * Real.pi ^ 2)⁻¹ *
          (2 * Real.pi ^ 2 * hopfBimetricPotential (b₂ / b₁) (a₂ / a₁) * (a₁ ^ 2 * b₁ ^ 2)) := by
        rw [heq]
    _ = hopfBimetricPotential (b₂ / b₁) (a₂ / a₁) * (a₁ ^ 2 * b₁ ^ 2) := by
        field_simp [hpi]

/-- **Non-vacuity witness** at generic positive Hopf scales $(a_1, a_2, b_1, b_2) = (2, 3, 5, 7)$:
all positivity and off-diagonal hypotheses of `hopfPotential_eq_closed_form` hold simultaneously,
the logarithmic numerator $F(2, 3, 5, 7)$ is strictly negative (hence nonzero), and
$\widehat{V}(2, 3, 5, 7) > 0$. -/
theorem hopfPotential_nonvacuous_witness :
    (0 : ℝ) < 2 ∧ (0 : ℝ) < 3 ∧ (0 : ℝ) < 5 ∧ (0 : ℝ) < 7 ∧
      (3 : ℝ) * 5 ≠ 2 * 7 ∧
      hopfLogNumeratorF 2 3 5 7 < 0 ∧
      0 < hopfPotential 2 3 5 7 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · rw [hopfLogNumeratorF_def]
    have hlog : Real.log ((2 : ℝ) * 7 / (3 * 5)) < 0 :=
      Real.log_neg (by norm_num) (by norm_num)
    nlinarith
  · rw [hopfPotential_eq_closed_form (a₁ := 2) (a₂ := 3) (b₁ := 5) (b₂ := 7)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      hopfLogNumeratorF_def, hopfPolyNumeratorG_def]
    have hlog_ub : Real.log ((15 : ℝ) / 14) ≤ 15 / 14 - 1 :=
      Real.log_le_sub_one_of_pos (by norm_num)
    have hlog_inv : Real.log ((2 : ℝ) * 7 / (3 * 5)) = -Real.log (15 / 14) := by
      rw [← Real.log_inv]
      congr 1
      norm_num
    rw [hlog_inv]
    have hsum : 0 < 4 * (2 : ℝ) ^ 2 * 3 ^ 2 * 5 ^ 2 * 7 ^ 2 * (2 - 3) * (5 - 7) *
          (-Real.log (15 / 14)) +
        (3 ^ 2 * 5 ^ 2 - 2 ^ 2 * 7 ^ 2) *
          (2 ^ 2 * 5 ^ 2 * 3 * (5 - 2 * 7) + 3 ^ 2 * 7 ^ 2 * 2 * (7 - 2 * 5) +
            2 ^ 3 * 5 ^ 2 * 7 + 3 ^ 3 * 7 ^ 2 * 5) := by
      linarith
    have hpref : 0 < 2 * Real.pi ^ 2 / (((3 : ℝ) * 5 - 2 * 7) * (3 * 5 + 2 * 7) ^ 2) := by
      have hpi2 : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
      positivity
    exact mul_pos hpref hsum

end BimetricPotential

end Papers.arxiv_2202_03765

end
