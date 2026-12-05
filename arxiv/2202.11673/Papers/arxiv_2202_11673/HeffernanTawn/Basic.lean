module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stan Tendijck, Jonathan Tawn, Philip
   Jonathan, "Extremal Characteristics of Conditional Models", arXiv:2202.11673 (v1),
   https://arxiv.org/abs/2202.11673, DOI: https://doi.org/10.1007/s10687-022-00453-7. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.ExtremeValue.AsymptoticIndependence

import PaperLib.Analysis.Asymptotics.GeneralizedLaplace
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Heffernan--Tawn Conditional Extreme Value Model: Formulation and Exponent Lower Bound

This module formalizes the exact finite-level Heffernan--Tawn (HT) conditional extreme value model
with standard Laplace margins and Weibull-type residual tail survival function from Section 4 and
Appendix A of Tendijck, Tawn, and Jonathan (`arXiv:2202.11673v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2202_11673.weibullTailSurvival`: Weibull-type conditional survival function
  $\overline{H}(z) = \exp(-\gamma z^\delta)\mathbf{1}_{\{z > 0\}} + \mathbf{1}_{\{z \le 0\}}$,
  together with `@[simp]` evaluation lemmas `weibullTailSurvival_of_pos`,
  `weibullTailSurvival_of_nonpos`, `weibullTailSurvival_nonneg`, `weibullTailSurvival_le_one`,
  and monotonicity `antitone_weibullTailSurvival`.
- `Papers.arxiv_2202_11673.IsExactHTModel`: exact finite-threshold Heffernan--Tawn conditional
  model on standard Laplace marginals `TauCeti.Probability.laplaceMeasure 0 1`.
- `Papers.arxiv_2202_11673.isExactHTModel_real_Ioi_prod_Ioi`: upper-orthant joint survival
  representation for `Set.Ioi w ×ˢ Set.Ioi y` when `u ≤ w`.
- `Papers.arxiv_2202_11673.exists_isExactHTModel_of_ge`,
  `Papers.arxiv_2202_11673.exists_isExactHTModel`: explicit continuous bivariate probability
  measure witness with standard Laplace marginals satisfying `IsExactHTModel`.
- `Papers.arxiv_2202_11673.eta_eq_alpha_of_finite_endpoint`: asymptotic independence coefficient
  $\eta = \alpha$ when $\overline{H}$ has a finite upper endpoint $z^H > 0$ and $\alpha \in (0, 1)$.
- `Papers.arxiv_2202_11673.prop3_lower_bound_delta`: Proposition 3 establishing the necessary
  exponent lower bound $\delta \ge (1 - \beta)^{-1}$ for an exact Heffernan--Tawn model on
  standard Laplace margins.

## Source correspondence

Cited from `paper3_extremes.tex` (`arXiv:2202.11673v1`):
- Section 4 (, Eq. `(\ref{HT_formulation})`): `IsExactHTModel`,
  `isExactHTModel_real_Ioi_prod_Ioi`.
- Section 4 (, finite upper endpoint remark):
  `eta_eq_alpha_of_finite_endpoint`.
- Section 4 (, Eq. `(\ref{H_parameterisation})` with $o(z^\delta) = 0$):
  `weibullTailSurvival` and its evaluation lemmas.
- Section 4 and Appendix A (, Proof of
  Proposition `(\ref{lower_bound_delta})`): `prop3_lower_bound_delta`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology TauCeti.Probability
open scoped ENNReal

namespace Papers.arxiv_2202_11673

/-! ### 1. Weibull-type residual tail survival function -/

/-- Weibull-type residual tail survival function
$\overline{H}(z) = \exp(-\gamma z^\delta)\mathbf{1}_{\{z > 0\}} + \mathbf{1}_{\{z \le 0\}}$. -/
noncomputable def weibullTailSurvival (γ δ z : ℝ) : ℝ :=
  if 0 < z then Real.exp (-γ * z ^ δ) else 1

/-- Definitional expansion of `weibullTailSurvival`. -/
theorem weibullTailSurvival_def (γ δ z : ℝ) :
    weibullTailSurvival γ δ z = if 0 < z then Real.exp (-γ * z ^ δ) else 1 := by
  rfl

/-- For `z > 0`, `weibullTailSurvival γ δ z` evaluates to `Real.exp (-γ * z ^ δ)`. -/
@[simp]
theorem weibullTailSurvival_of_pos {γ δ z : ℝ} (hz : 0 < z) :
    weibullTailSurvival γ δ z = Real.exp (-γ * z ^ δ) :=
  ite_eq_left_iff.mpr fun h ↦ absurd hz h

/-- For `z ≤ 0`, `weibullTailSurvival γ δ z` evaluates to `1`. -/
@[simp]
theorem weibullTailSurvival_of_nonpos {γ δ z : ℝ} (hz : z ≤ 0) :
    weibullTailSurvival γ δ z = 1 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hz)

/-- The Weibull-type survival function is always nonnegative. -/
@[simp]
theorem weibullTailSurvival_nonneg (γ δ z : ℝ) : 0 ≤ weibullTailSurvival γ δ z := by
  rw [weibullTailSurvival_def]
  split_ifs
  · exact (Real.exp_pos _).le
  · exact zero_le_one

/-- For `γ ≥ 0`, `weibullTailSurvival γ δ z ≤ 1` for all `z : ℝ`. -/
@[simp]
theorem weibullTailSurvival_le_one {γ δ : ℝ} (hγ : 0 ≤ γ) (z : ℝ) :
    weibullTailSurvival γ δ z ≤ 1 := by
  rw [weibullTailSurvival_def]
  split_ifs with hz
  · rw [Real.exp_le_one_iff]
    have hz_pow : 0 ≤ z ^ δ := Real.rpow_nonneg hz.le δ
    nlinarith
  · exact le_rfl

/-- For `γ ≥ 0` and `δ ≥ 0`, `weibullTailSurvival γ δ` is antitone on `ℝ`. -/
theorem antitone_weibullTailSurvival {γ δ : ℝ} (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) :
    Antitone (weibullTailSurvival γ δ) := by
  intro z₁ z₂ hle
  by_cases hz₂ : 0 < z₂
  · by_cases hz₁ : 0 < z₁
    · rw [weibullTailSurvival_of_pos hz₁, weibullTailSurvival_of_pos hz₂, Real.exp_le_exp]
      have hpow : z₁ ^ δ ≤ z₂ ^ δ := Real.rpow_le_rpow hz₁.le hle hδ
      nlinarith
    · rw [weibullTailSurvival_of_nonpos (not_lt.mp hz₁)]
      exact weibullTailSurvival_le_one hγ z₂
  · have hz₂_le : z₂ ≤ 0 := not_lt.mp hz₂
    rw [weibullTailSurvival_of_nonpos (hle.trans hz₂_le), weibullTailSurvival_of_nonpos hz₂_le]

/-- `weibullTailSurvival γ δ` is Borel measurable for all `γ, δ : ℝ`. -/
@[fun_prop]
theorem measurable_weibullTailSurvival (γ δ : ℝ) : Measurable (weibullTailSurvival γ δ) :=
  Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

/-! ### 2. Exact finite-threshold Heffernan--Tawn model -/

/-- A bivariate probability measure `π` on `ℝ × ℝ` follows an exact Heffernan--Tawn conditional
model with parameters `(α, β, γ, δ)` above threshold `u > 0` on standard Laplace margins if both
marginals equal `laplaceMeasure 0 1`, `-1 ≤ α ≤ 1`, `0 ≤ β < 1`, `0 < γ`, `0 < δ`, `0 < u`, and
for every `y : ℝ` and measurable `s ⊆ Set.Ioi u`,
`π.real (s ×ˢ Set.Ioi y) = ∫ x in s, weibullTailSurvival γ δ ((y - α * x) / x ^ β) *
laplacePDFReal 0 1 x`. -/
def IsExactHTModel (π : Measure (ℝ × ℝ)) (α β γ δ u : ℝ) : Prop :=
  IsProbabilityMeasure π ∧
    π.fst = laplaceMeasure 0 1 ∧
    π.snd = laplaceMeasure 0 1 ∧
    -1 ≤ α ∧ α ≤ 1 ∧
    0 ≤ β ∧ β < 1 ∧
    0 < γ ∧ 0 < δ ∧ 0 < u ∧
    ∀ y : ℝ, ∀ s : Set ℝ, MeasurableSet s → s ⊆ Set.Ioi u →
      π.real (s ×ˢ Set.Ioi y) =
        ∫ x in s, weibullTailSurvival γ δ ((y - α * x) / x ^ β) * laplacePDFReal 0 1 x

/-- Definitional expansion of `IsExactHTModel`. -/
theorem isExactHTModel_def (π : Measure (ℝ × ℝ)) (α β γ δ u : ℝ) :
    IsExactHTModel π α β γ δ u ↔
      IsProbabilityMeasure π ∧
        π.fst = laplaceMeasure 0 1 ∧
        π.snd = laplaceMeasure 0 1 ∧
        -1 ≤ α ∧ α ≤ 1 ∧
        0 ≤ β ∧ β < 1 ∧
        0 < γ ∧ 0 < δ ∧ 0 < u ∧
        ∀ y : ℝ, ∀ s : Set ℝ, MeasurableSet s → s ⊆ Set.Ioi u →
          π.real (s ×ˢ Set.Ioi y) =
            ∫ x in s, weibullTailSurvival γ δ ((y - α * x) / x ^ β) * laplacePDFReal 0 1 x := by
  rfl

/-- Upper-orthant joint survival identity on `Set.Ioi w ×ˢ Set.Ioi y` for any threshold `w ≥ u`
under an exact Heffernan--Tawn model. -/
theorem isExactHTModel_real_Ioi_prod_Ioi {π : Measure (ℝ × ℝ)} {α β γ δ u w : ℝ}
    (h : IsExactHTModel π α β γ δ u) (huw : u ≤ w) (y : ℝ) :
    π.real (Set.Ioi w ×ˢ Set.Ioi y) =
      ∫ x in Set.Ioi w, weibullTailSurvival γ δ ((y - α * x) / x ^ β) * laplacePDFReal 0 1 x := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hcond⟩ := h
  exact hcond y (Set.Ioi w) measurableSet_Ioi (Set.Ioi_subset_Ioi huw)

/-! ### 3. Non-vacuity witness on standard Laplace margins -/

private noncomputable def stdExpPDF (y : ℝ) : ℝ :=
  if 0 < y then Real.exp (-y) else 0

private lemma stdExpPDF_nonneg (y : ℝ) : 0 ≤ stdExpPDF y := by
  dsimp only [stdExpPDF]
  split_ifs
  · exact (Real.exp_pos _).le
  · exact le_rfl

private lemma measurable_stdExpPDF : Measurable stdExpPDF :=
  Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

private lemma stdExpPDF_eq_two_mul_laplace_of_pos {y : ℝ} (hy : 0 < y) :
    stdExpPDF y = 2 * laplacePDFReal 0 1 y := by
  simp only [stdExpPDF, ite_eq_left_iff.mpr (fun h ↦ absurd hy h),
    laplacePDFReal_of_pos zero_lt_one, sub_zero, div_one, abs_of_pos hy]
  ring

private lemma integrable_stdExpPDF : Integrable stdExpPDF := by
  have hcomp : Integrable ((Set.Ioi (0 : ℝ)).indicator (fun y ↦ 2 * laplacePDFReal 0 1 y)) :=
    ((integrable_laplacePDFReal (b := 1) 0).const_mul 2).indicator measurableSet_Ioi
  refine hcomp.congr (Eventually.of_forall fun y ↦ ?_)
  by_cases hy : 0 < y
  · simp [Set.mem_Ioi.mpr hy, stdExpPDF_eq_two_mul_laplace_of_pos hy]
  · simp [stdExpPDF, hy]

private lemma integral_stdExpPDF_Ioi (y : ℝ) :
    ∫ t in Set.Ioi y, stdExpPDF t = weibullTailSurvival 1 1 y := by
  have hind : ∫ t in Set.Ioi y, stdExpPDF t =
      ∫ t in Set.Ioi y ∩ Set.Ioi (0 : ℝ), 2 * laplacePDFReal 0 1 t := by
    rw [← integral_indicator measurableSet_Ioi,
      ← integral_indicator (measurableSet_Ioi.inter measurableSet_Ioi)]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    by_cases hty : y < t <;> by_cases ht0 : 0 < t
    · simp [hty, ht0, stdExpPDF_eq_two_mul_laplace_of_pos ht0]
    · simp [stdExpPDF, hty, ht0]
    · simp [hty, ht0]
    · simp [hty, ht0]
  rw [hind]
  by_cases hy : 0 < y
  · have hinter : Set.Ioi y ∩ Set.Ioi (0 : ℝ) = Set.Ioi y :=
      Set.inter_eq_left.mpr (Set.Ioi_subset_Ioi hy.le)
    rw [hinter, integral_const_mul, integral_laplacePDFReal_Ioi zero_lt_one hy.le,
      weibullTailSurvival_of_pos hy]
    simp only [sub_zero, div_one, Real.rpow_one, neg_mul, one_mul]
    ring
  · have hy_le : y ≤ 0 := not_lt.mp hy
    have hinter : Set.Ioi y ∩ Set.Ioi (0 : ℝ) = Set.Ioi 0 :=
      Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi hy_le)
    rw [hinter, integral_const_mul, integral_laplacePDFReal_Ioi zero_lt_one le_rfl,
      weibullTailSurvival_of_nonpos hy_le]
    simp

private lemma integral_stdExpPDF : ∫ t, stdExpPDF t = 1 := by
  have hind : ∫ t, stdExpPDF t = ∫ t in Set.Ioi (0 : ℝ), 2 * laplacePDFReal 0 1 t := by
    rw [← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    by_cases ht0 : 0 < t
    · simp [ht0, stdExpPDF_eq_two_mul_laplace_of_pos ht0]
    · simp [stdExpPDF, ht0]
  rw [hind, integral_const_mul, integral_laplacePDFReal_Ioi zero_lt_one le_rfl]
  simp

private noncomputable def htWitnessPDF (u x y : ℝ) : ℝ :=
  let c : ℝ := Real.exp (-u) / 2
  if u < x then
    laplacePDFReal 0 1 x * stdExpPDF y
  else
    laplacePDFReal 0 1 x * ((laplacePDFReal 0 1 y - c * stdExpPDF y) / (1 - c))

private lemma htWitnessPDF_nonneg {u : ℝ} (hu : Real.log 2 ≤ u) (x y : ℝ) :
    0 ≤ htWitnessPDF u x y := by
  have hu_pos : 0 < u := lt_of_lt_of_le (Real.log_pos one_lt_two) hu
  have hc_le : Real.exp (-u) / 2 ≤ 1 / 4 := by
    have hexp_le : Real.exp (-u) ≤ 1 / 2 := by
      calc
        Real.exp (-u) ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr (neg_le_neg hu)
        _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log two_pos, one_div]
    linarith
  dsimp only [htWitnessPDF]
  split_ifs with hx
  · exact mul_nonneg (laplacePDFReal_nonneg 0 1 x) (stdExpPDF_nonneg y)
  · refine mul_nonneg (laplacePDFReal_nonneg 0 1 x) (div_nonneg ?_ (by linarith))
    by_cases hy : 0 < y
    · rw [stdExpPDF_eq_two_mul_laplace_of_pos hy]
      have hlap := laplacePDFReal_nonneg 0 1 y
      nlinarith
    · simp only [stdExpPDF, ite_eq_right_iff.mpr (fun h ↦ absurd h hy), mul_zero, sub_zero]
      exact laplacePDFReal_nonneg 0 1 y

private lemma measurable_htWitnessPDF (u : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ htWitnessPDF u p.1 p.2) := by
  dsimp only [htWitnessPDF]
  refine Measurable.ite (measurable_fst (measurableSet_Ioi (a := u))) ?_ ?_
  · exact (measurable_laplacePDFReal 0 1).comp measurable_fst |>.mul
      (measurable_stdExpPDF.comp measurable_snd)
  · have hlap_y : Measurable fun p : ℝ × ℝ ↦ laplacePDFReal 0 1 p.2 :=
      (measurable_laplacePDFReal 0 1).comp measurable_snd
    have hexp_y : Measurable fun p : ℝ × ℝ ↦ stdExpPDF p.2 :=
      measurable_stdExpPDF.comp measurable_snd
    exact ((measurable_laplacePDFReal 0 1).comp measurable_fst).mul
      ((hlap_y.sub (measurable_const.mul hexp_y)).div measurable_const)

private lemma integral_htWitnessPDF_snd {u : ℝ} (hu : Real.log 2 ≤ u) (x : ℝ) :
    ∫ y, htWitnessPDF u x y = laplacePDFReal 0 1 x := by
  have hu_pos : 0 < u := lt_of_lt_of_le (Real.log_pos one_lt_two) hu
  have hc_lt : Real.exp (-u) / 2 < 1 := by
    have : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  dsimp only [htWitnessPDF]
  split_ifs with hx
  · rw [integral_const_mul, integral_stdExpPDF, mul_one]
  · rw [integral_const_mul, integral_div,
      integral_sub (integrable_laplacePDFReal (b := 1) 0) (integrable_stdExpPDF.const_mul _),
      integral_const_mul, integral_laplacePDFReal zero_lt_one 0, integral_stdExpPDF, mul_one]
    have h1c_ne : 1 - Real.exp (-u) / 2 ≠ 0 := by linarith
    rw [div_self h1c_ne, mul_one]

private lemma integral_htWitnessPDF_fst {u : ℝ} (hu : Real.log 2 ≤ u) (y : ℝ) :
    ∫ x, htWitnessPDF u x y = laplacePDFReal 0 1 y := by
  have hu_pos : 0 < u := lt_of_lt_of_le (Real.log_pos one_lt_two) hu
  have hc_lt : Real.exp (-u) / 2 < 1 := by
    have : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have h1c_ne : 1 - Real.exp (-u) / 2 ≠ 0 := by linarith
  have hsplit : ∫ x, htWitnessPDF u x y =
      (∫ x in Set.Iic u, htWitnessPDF u x y) + (∫ x in Set.Ioi u, htWitnessPDF u x y) := by
    have h_univ : (Set.univ : Set ℝ) = Set.Iic u ∪ Set.Ioi u := Set.Iic_union_Ioi.symm
    rw [← setIntegral_univ, h_univ,
      setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi _ _]
    · refine ((integrable_laplacePDFReal (b := 1) 0).mul_const
        ((laplacePDFReal 0 1 y - (Real.exp (-u) / 2) * stdExpPDF y) /
          (1 - Real.exp (-u) / 2))).integrableOn.congr_fun
        (fun x hx ↦ ?_) measurableSet_Iic
      simp [htWitnessPDF, not_lt.mpr (Set.mem_Iic.mp hx)]
    · refine ((integrable_laplacePDFReal (b := 1) 0).mul_const (stdExpPDF y)).integrableOn.congr_fun
        (fun x hx ↦ ?_) measurableSet_Ioi
      simp [htWitnessPDF, Set.mem_Ioi.mp hx]
  have h_iic : ∫ x in Set.Iic u, htWitnessPDF u x y =
      (1 - Real.exp (-u) / 2) *
        ((laplacePDFReal 0 1 y - (Real.exp (-u) / 2) * stdExpPDF y) /
          (1 - Real.exp (-u) / 2)) := by
    have hcongr : ∫ x in Set.Iic u, htWitnessPDF u x y =
        ∫ x in Set.Iic u, laplacePDFReal 0 1 x *
          ((laplacePDFReal 0 1 y - (Real.exp (-u) / 2) * stdExpPDF y) /
            (1 - Real.exp (-u) / 2)) :=
      setIntegral_congr_fun measurableSet_Iic fun x hx ↦ by
        simp [htWitnessPDF, not_lt.mpr (Set.mem_Iic.mp hx)]
    have hmass_iic : ∫ x in Set.Iic u, laplacePDFReal 0 1 x = 1 - Real.exp (-u) / 2 := by
      have htot := integral_laplacePDFReal zero_lt_one 0
      have h_univ : (Set.univ : Set ℝ) = Set.Iic u ∪ Set.Ioi u := Set.Iic_union_Ioi.symm
      rw [← setIntegral_univ, h_univ,
        setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
          (integrableOn_laplacePDFReal_Iic) (integrableOn_laplacePDFReal_Ioi),
        integral_laplacePDFReal_Ioi zero_lt_one hu_pos.le] at htot
      simp only [sub_zero, div_one] at htot
      linarith
    rw [hcongr, integral_mul_const, hmass_iic]
  have h_ioi : ∫ x in Set.Ioi u, htWitnessPDF u x y = (Real.exp (-u) / 2) * stdExpPDF y := by
    have hcongr : ∫ x in Set.Ioi u, htWitnessPDF u x y =
        ∫ x in Set.Ioi u, laplacePDFReal 0 1 x * stdExpPDF y :=
      setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
        simp [htWitnessPDF, Set.mem_Ioi.mp hx]
    rw [hcongr, integral_mul_const, integral_laplacePDFReal_Ioi zero_lt_one hu_pos.le]
    simp
  rw [hsplit, h_iic, h_ioi, mul_div_cancel₀ _ h1c_ne]
  ring

private noncomputable def htWitnessMeasure (u : ℝ) : Measure (ℝ × ℝ) :=
  (volume.prod volume).withDensity (fun p ↦ ENNReal.ofReal (htWitnessPDF u p.1 p.2))

private lemma htWitnessMeasure_prod_apply {u : ℝ}
    {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    htWitnessMeasure u (A ×ˢ B) =
      ∫⁻ x in A, ∫⁻ y in B, ENNReal.ofReal (htWitnessPDF u x y) := by
  have hmeas_ind :
      Measurable (fun p : ℝ × ℝ ↦
        (A ×ˢ B).indicator (fun p ↦ ENNReal.ofReal (htWitnessPDF u p.1 p.2)) p) :=
    (ENNReal.measurable_ofReal.comp (measurable_htWitnessPDF u)).indicator (hA.prod hB)
  rw [htWitnessMeasure, withDensity_apply _ (hA.prod hB),
    ← lintegral_indicator (hA.prod hB),
    lintegral_prod _ hmeas_ind.aemeasurable]
  simp_rw [← lintegral_indicator hB]
  rw [← lintegral_indicator hA]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ A
  · simp only [Set.indicator_of_mem hx]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : y ∈ B <;> simp [hx, hy]
  · simp [hx]

/-- For every threshold `u ≥ log 2`, there exists a concrete bivariate probability measure `π`
on `ℝ × ℝ` with exact standard Laplace marginals `laplaceMeasure 0 1` satisfying
`IsExactHTModel π 0 0 1 1 u`. -/
theorem exists_isExactHTModel_of_ge {u : ℝ} (hu : Real.log 2 ≤ u) :
    ∃ π : Measure (ℝ × ℝ), IsExactHTModel π 0 0 1 1 u := by
  have hu_pos : 0 < u := lt_of_lt_of_le (Real.log_pos one_lt_two) hu
  refine ⟨htWitnessMeasure u, ?_⟩
  have hfst : (htWitnessMeasure u).fst = laplaceMeasure 0 1 := by
    ext A hA
    rw [Measure.fst, Measure.map_apply measurable_fst hA, ← Set.prod_univ,
      htWitnessMeasure_prod_apply hA MeasurableSet.univ, laplaceMeasure_eq_withDensity,
      withDensity_apply _ hA]
    refine lintegral_congr fun x ↦ ?_
    rw [setLIntegral_univ]
    have hint_y : Integrable (fun y ↦ htWitnessPDF u x y) := by
      dsimp only [htWitnessPDF]
      split_ifs
      · exact integrable_stdExpPDF.const_mul _
      · exact ((integrable_laplacePDFReal (b := 1) 0).sub
          (integrable_stdExpPDF.const_mul _)).div_const _ |>.const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal hint_y
      (Eventually.of_forall (htWitnessPDF_nonneg hu x)),
      integral_htWitnessPDF_snd hu x, laplacePDF_eq_ofReal]
  have hsnd : (htWitnessMeasure u).snd = laplaceMeasure 0 1 := by
    ext B hB
    rw [Measure.snd, Measure.map_apply measurable_snd hB, ← Set.univ_prod,
      htWitnessMeasure_prod_apply MeasurableSet.univ hB]
    have hswap :
        ∫⁻ x in (Set.univ : Set ℝ), ∫⁻ y in B, ENNReal.ofReal (htWitnessPDF u x y) =
          ∫⁻ y in B, ∫⁻ x, ENNReal.ofReal (htWitnessPDF u x y) := by
      simp_rw [setLIntegral_univ, ← lintegral_indicator hB]
      rw [lintegral_lintegral_swap]
      · refine lintegral_congr fun y ↦ ?_
        by_cases hy : y ∈ B <;> simp [hy]
      · have heq_ind :
            (Function.uncurry fun x : ℝ ↦
              B.indicator fun y : ℝ ↦ ENNReal.ofReal (htWitnessPDF u x y)) =
              (Set.univ ×ˢ B).indicator
                (fun p : ℝ × ℝ ↦ ENNReal.ofReal (htWitnessPDF u p.1 p.2)) := by
          ext p
          by_cases hp : p.2 ∈ B <;> simp [Function.uncurry, hp]
        rw [heq_ind]
        exact ((ENNReal.measurable_ofReal.comp
          (measurable_htWitnessPDF u)).indicator (MeasurableSet.univ.prod hB)).aemeasurable
    rw [hswap, laplaceMeasure_eq_withDensity, withDensity_apply _ hB]
    refine lintegral_congr fun y ↦ ?_
    have hint_x : Integrable (fun x ↦ htWitnessPDF u x y) := by
      have hdom : Integrable (fun x ↦ laplacePDFReal 0 1 x *
          (stdExpPDF y + |(laplacePDFReal 0 1 y - (Real.exp (-u) / 2) * stdExpPDF y) /
            (1 - Real.exp (-u) / 2)|)) :=
        (integrable_laplacePDFReal (b := 1) 0).mul_const _
      refine hdom.mono'
        (measurable_htWitnessPDF u |>.comp measurable_prodMk_right).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (htWitnessPDF_nonneg hu x y)]
      dsimp only [htWitnessPDF]
      split_ifs
      · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _))
          (laplacePDFReal_nonneg 0 1 x)
      · exact mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_of_le (stdExpPDF_nonneg y) (le_abs_self _))
          (laplacePDFReal_nonneg 0 1 x)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_x
      (Eventually.of_forall fun x ↦ htWitnessPDF_nonneg hu x y),
      integral_htWitnessPDF_fst hu y, laplacePDF_eq_ofReal]
  have hprob : IsProbabilityMeasure (htWitnessMeasure u) := by
    have : IsProbabilityMeasure (laplaceMeasure 0 1) :=
      isProbabilityMeasure_laplaceMeasure zero_lt_one 0
    refine ⟨?_⟩
    have h1 : (htWitnessMeasure u).fst Set.univ = 1 := by rw [hfst]; exact measure_univ
    rwa [Measure.fst, Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ] at h1
  refine ⟨hprob, hfst, hsnd, by norm_num, by norm_num, le_rfl, zero_lt_one, zero_lt_one,
    zero_lt_one, hu_pos, fun y s hs hsu ↦ ?_⟩
  rw [measureReal_def, htWitnessMeasure_prod_apply hs measurableSet_Ioi]
  have harg : ∀ x : ℝ, (y - 0 * x) / x ^ (0 : ℝ) = y := fun x ↦ by
    simp only [zero_mul, sub_zero, Real.rpow_zero, div_one]
  have hinner : ∀ x ∈ s,
      ∫⁻ t in Set.Ioi y, ENNReal.ofReal (htWitnessPDF u x t) =
        ENNReal.ofReal (weibullTailSurvival 1 1 ((y - 0 * x) / x ^ (0 : ℝ)) *
          laplacePDFReal 0 1 x) := by
    intro x hx
    have hux : u < x := Set.mem_Ioi.mp (hsu hx)
    have hcongr : ∫⁻ t in Set.Ioi y, ENNReal.ofReal (htWitnessPDF u x t) =
        ∫⁻ t in Set.Ioi y, ENNReal.ofReal (laplacePDFReal 0 1 x * stdExpPDF t) :=
      setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
        simp [htWitnessPDF, hux]
    rw [hcongr,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_stdExpPDF.const_mul _).integrableOn
        (Eventually.of_forall fun t ↦
          mul_nonneg (laplacePDFReal_nonneg 0 1 x) (stdExpPDF_nonneg t)),
      integral_const_mul, integral_stdExpPDF_Ioi y, harg x, mul_comm]
  have hint_outer :
      IntegrableOn
        (fun x ↦ weibullTailSurvival 1 1 ((y - 0 * x) / x ^ (0 : ℝ)) * laplacePDFReal 0 1 x)
        s := by
    refine IntegrableOn.congr_fun
      ((integrable_laplacePDFReal (b := 1) 0).const_mul (weibullTailSurvival 1 1 y)).integrableOn
      (fun x _ ↦ ?_) hs
    rw [harg x, mul_comm]
  rw [setLIntegral_congr_fun hs hinner,
    ← ofReal_integral_eq_lintegral_ofReal hint_outer
      (Eventually.of_forall fun x ↦ mul_nonneg (weibullTailSurvival_nonneg _ _ _)
        (laplacePDFReal_nonneg 0 1 x)),
    ENNReal.toReal_ofReal (setIntegral_nonneg hs fun x _ ↦
      mul_nonneg (weibullTailSurvival_nonneg _ _ _) (laplacePDFReal_nonneg 0 1 x))]

/-- Concrete non-vacuity witness at the canonical threshold `u = Real.log 2`. -/
theorem exists_isExactHTModel :
    ∃ π : Measure (ℝ × ℝ), IsExactHTModel π 0 0 1 1 (Real.log 2) :=
  exists_isExactHTModel_of_ge le_rfl

/-! ### 4. Finite upper endpoint remark -/

private lemma rpow_one_sub_tendsto_atTop {β : ℝ} (hβ : β < 1) :
    Tendsto (fun u : ℝ ↦ u ^ (1 - β)) atTop atTop :=
  tendsto_rpow_atTop (sub_pos.mpr hβ)

private lemma rpow_sub_one_tendsto_zero {β : ℝ} (hβ : β < 1) :
    Tendsto (fun u : ℝ ↦ u ^ (β - 1)) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (sub_pos.mpr hβ)).congr fun u ↦ by
    congr 1
    ring

/-- **Finite upper endpoint remark** (`paper3_extremes.tex`, Section 4):
if `π` has standard Laplace marginals and conditional survival above `w ≥ u₀` given by
`H_bar ((y - α * x) / x ^ β)` where `α ∈ (0, 1)`, `β < 1`, `H_bar` is measurable, vanishes
above a finite upper endpoint `z_H > 0`, and is bounded below by `1 / 2` sufficiently far to the
left of `z_H`, then the Ledford--Tawn coefficient of tail dependence equals `α`. -/
theorem eta_eq_alpha_of_finite_endpoint {π : Measure (ℝ × ℝ)} {H_bar : ℝ → ℝ}
    {α β u₀ z_H : ℝ}
    (hfst : π.fst = laplaceMeasure 0 1) (hsnd : π.snd = laplaceMeasure 0 1)
    (hα0 : 0 < α) (hα1 : α < 1) (hβ1 : β < 1)
    (hu₀ : 0 < u₀) (hzH : 0 < z_H)
    (hH_meas : Measurable H_bar)
    (hH_nonneg : ∀ z, 0 ≤ H_bar z) (hH_le_one : ∀ z, H_bar z ≤ 1)
    (hH_zero : ∀ z, z_H ≤ z → H_bar z = 0)
    (hH_pos : ∃ z₀ < z_H, ∀ z ≤ z₀, 1 / 2 ≤ H_bar z)
    (hcond : ∀ w ≥ u₀, ∀ y : ℝ,
      π.real (Set.Ioi w ×ˢ Set.Ioi y) =
        ∫ x in Set.Ioi w, H_bar ((y - α * x) / x ^ β) * laplacePDFReal 0 1 x) :
    ProbabilityTheory.asympIndepCoeff π = α := by
  obtain ⟨z₀, _, hz₀_bound⟩ := hH_pos
  have h1mβ : 0 < 1 - β := sub_pos.mpr hβ1
  refine ProbabilityTheory.asympIndepCoeff_of_stdLaplace_margins hfst hsnd ?_
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ : ℝ := min (ε / 2) (min (α / 2) ((1 - α) / 2))
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt_α : δ < α := lt_of_le_of_lt (min_le_right _ _)
    (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hα0))
  have hα_sub_pos : 0 < α - δ := sub_pos.mpr hδ_lt_α
  have hα_add_lt_one : α + δ < 1 := by
    have : δ ≤ (1 - α) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
    linarith
  have hα_sub_lt_one : α - δ < 1 := by linarith
  -- Upper bound event: `z_H * u ^ (β - 1) ≤ δ`
  have hev_upper : ∀ᶠ u : ℝ in atTop, z_H * u ^ (β - 1) ≤ δ := by
    have hlim : Tendsto (fun u : ℝ ↦ z_H * u ^ (β - 1)) atTop (𝓝 (z_H * 0)) :=
      tendsto_const_nhds.mul (rpow_sub_one_tendsto_zero hβ1)
    rw [mul_zero] at hlim
    exact hlim.eventually (ge_mem_nhds hδ_pos)
  -- Lower bound event: `-δ * u ^ (1 - β) ≤ z₀`
  have hev_lower : ∀ᶠ u : ℝ in atTop, -δ * u ^ (1 - β) ≤ z₀ := by
    have hpos_lim : Tendsto (fun u : ℝ ↦ δ * u ^ (1 - β)) atTop atTop :=
      (rpow_one_sub_tendsto_atTop hβ1).const_mul_atTop hδ_pos
    have hlim : Tendsto (fun u : ℝ ↦ -δ * u ^ (1 - β)) atTop atBot :=
      (Filter.tendsto_neg_atTop_atBot.comp hpos_lim).congr fun u ↦ by
        dsimp only [Function.comp_apply]
        ring
    exact hlim.eventually (eventually_le_atBot z₀)
  -- Ratio convergence bounds as `u → +∞`
  have hlim_hi : Tendsto (fun u : ℝ ↦ u / (u / (α + δ) + Real.log 2)) atTop (𝓝 (α + δ)) := by
    have hrew : ∀ᶠ u : ℝ in atTop,
        u / (u / (α + δ) + Real.log 2) = 1 / (1 / (α + δ) + Real.log 2 / u) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
      have hαδ_ne : α + δ ≠ 0 := by positivity
      field_simp [hu.ne', hαδ_ne]
    refine Tendsto.congr' (EventuallyEq.symm hrew) ?_
    have hden : Tendsto (fun u : ℝ ↦ 1 / (α + δ) + Real.log 2 / u) atTop
        (𝓝 (1 / (α + δ) + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
    rw [add_zero] at hden
    have hq : Tendsto (fun u : ℝ ↦ 1 / (1 / (α + δ) + Real.log 2 / u)) atTop
        (𝓝 (1 / (1 / (α + δ)))) :=
      (tendsto_const_nhds (x := (1 : ℝ))).div hden
        (one_div_ne_zero (by positivity : α + δ ≠ 0))
    simpa [one_div, inv_inv] using hq
  have hlim_lo : Tendsto (fun u : ℝ ↦ u / (u / (α - δ) + Real.log 4)) atTop (𝓝 (α - δ)) := by
    have hrew : ∀ᶠ u : ℝ in atTop,
        u / (u / (α - δ) + Real.log 4) = 1 / (1 / (α - δ) + Real.log 4 / u) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
      field_simp [hu.ne', hα_sub_pos.ne']
    refine Tendsto.congr' (EventuallyEq.symm hrew) ?_
    have hden : Tendsto (fun u : ℝ ↦ 1 / (α - δ) + Real.log 4 / u) atTop
        (𝓝 (1 / (α - δ) + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
    rw [add_zero] at hden
    have hq : Tendsto (fun u : ℝ ↦ 1 / (1 / (α - δ) + Real.log 4 / u)) atTop
        (𝓝 (1 / (1 / (α - δ)))) :=
      (tendsto_const_nhds (x := (1 : ℝ))).div hden (one_div_ne_zero hα_sub_pos.ne')
    simpa [one_div, inv_inv] using hq
  have hev_hi : ∀ᶠ u : ℝ in atTop,
      u / (u / (α + δ) + Real.log 2) < α + ε :=
    hlim_hi.eventually (gt_mem_nhds (by
      have : δ ≤ ε / 2 := min_le_left _ _
      linarith))
  have hev_lo : ∀ᶠ u : ℝ in atTop,
      α - ε < u / (u / (α - δ) + Real.log 4) :=
    hlim_lo.eventually (lt_mem_nhds (by
      have : δ ≤ ε / 2 := min_le_left _ _
      linarith))
  have hev_all := (eventually_ge_atTop (max u₀ 1)).and
    (hev_upper.and (hev_lower.and (hev_hi.and hev_lo)))
  rw [eventually_atTop] at hev_all
  obtain ⟨U, hU⟩ := hev_all
  refine ⟨U, fun u hu ↦ ?_⟩
  obtain ⟨hu_ge, hup_u, hlo_u, hhi_bound, hlo_bound⟩ := hU u hu
  have hu_ge_u₀ : u₀ ≤ u := le_trans (le_max_left _ _) hu_ge
  have hu_ge_one : 1 ≤ u := le_trans (le_max_right _ _) hu_ge
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu_ge_one
  have hu_div_hi_gt : u < u / (α + δ) := (lt_div_iff₀ (by positivity : 0 < α + δ)).mpr
    (mul_lt_of_lt_one_right hu_pos hα_add_lt_one)
  have hu_div_lo_gt : u < u / (α - δ) := (lt_div_iff₀ hα_sub_pos).mpr
    (mul_lt_of_lt_one_right hu_pos hα_sub_lt_one)
  have hrepr := hcond u hu_ge_u₀ u
  have hint_H : IntegrableOn (fun x ↦ H_bar ((u - α * x) / x ^ β) * laplacePDFReal 0 1 x)
      (Set.Ioi u) :=
    (integrableOn_laplacePDFReal_Ioi).bdd_mul
      (hH_meas.comp (by fun_prop)).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (hH_nonneg _)]
        exact hH_le_one _)
  -- Lower bound on joint survival `s := π.real (Set.Ioi u ×ˢ Set.Ioi u)`
  set s : ℝ := π.real (Set.Ioi u ×ˢ Set.Ioi u)
  have hs_lb : Real.exp (-(u / (α - δ))) / 4 ≤ s := by
    have hsub : Set.Ioi (u / (α - δ)) ⊆ Set.Ioi u := Set.Ioi_subset_Ioi hu_div_lo_gt.le
    have hpt_lo : ∀ x ∈ Set.Ioi (u / (α - δ)),
        (1 / 2) * laplacePDFReal 0 1 x ≤
          H_bar ((u - α * x) / x ^ β) * laplacePDFReal 0 1 x := by
      intro x hx
      have hx_gt : u / (α - δ) < x := Set.mem_Ioi.mp hx
      have hx_pos : 0 < x := lt_trans hu_pos (lt_trans hu_div_lo_gt hx_gt)
      have hxb_pos : 0 < x ^ β := Real.rpow_pos_of_pos hx_pos β
      have hu_lt : u < (α - δ) * x := mul_comm x (α - δ) ▸ (div_lt_iff₀ hα_sub_pos).mp hx_gt
      have hx_div_xb : x / x ^ β = x ^ (1 - β) := by
        have h1 : x ^ (1 : ℝ) / x ^ β = x ^ (1 - β) := (Real.rpow_sub hx_pos 1 β).symm
        simpa [Real.rpow_one] using h1
      have hz_le : (u - α * x) / x ^ β ≤ z₀ := by
        calc
          (u - α * x) / x ^ β = u / x ^ β - α * (x / x ^ β) := by ring
          _ ≤ ((α - δ) * x) / x ^ β - α * (x / x ^ β) := by gcongr
          _ = -δ * (x / x ^ β) := by ring
          _ = -δ * x ^ (1 - β) := by rw [hx_div_xb]
          _ ≤ -δ * u ^ (1 - β) := by
              have hpow_le : u ^ (1 - β) ≤ x ^ (1 - β) :=
                Real.rpow_le_rpow hu_pos.le (lt_trans hu_div_lo_gt hx_gt).le h1mβ.le
              nlinarith
          _ ≤ z₀ := hlo_u
      exact mul_le_mul_of_nonneg_right (hz₀_bound _ hz_le) (laplacePDFReal_nonneg 0 1 x)
    calc
      Real.exp (-(u / (α - δ))) / 4
          = (1 / 2) * (Real.exp (-(u / (α - δ))) / 2) := by ring
      _ = ∫ x in Set.Ioi (u / (α - δ)), (1 / 2) * laplacePDFReal 0 1 x := by
          rw [integral_const_mul,
            integral_laplacePDFReal_Ioi zero_lt_one (lt_trans hu_pos hu_div_lo_gt).le]
          simp
      _ ≤ ∫ x in Set.Ioi (u / (α - δ)),
            H_bar ((u - α * x) / x ^ β) * laplacePDFReal 0 1 x :=
          setIntegral_mono_on ((integrableOn_laplacePDFReal_Ioi).const_mul _)
            (hint_H.mono_set hsub) measurableSet_Ioi hpt_lo
      _ ≤ ∫ x in Set.Ioi u, H_bar ((u - α * x) / x ^ β) * laplacePDFReal 0 1 x :=
          setIntegral_mono_set hint_H
            (Eventually.of_forall fun x ↦ mul_nonneg (hH_nonneg _) (laplacePDFReal_nonneg 0 1 x))
            (Eventually.of_forall hsub)
      _ = s := hrepr.symm
  -- Upper bound on `s`
  have hs_ub : s ≤ Real.exp (-(u / (α + δ))) / 2 := by
    have hpt_hi : ∀ x ∈ Set.Ioi u,
        H_bar ((u - α * x) / x ^ β) * laplacePDFReal 0 1 x ≤
          (Set.Ioi (u / (α + δ))).indicator (laplacePDFReal 0 1) x := by
      intro x hx
      have hx_gt_u : u < x := Set.mem_Ioi.mp hx
      have hx_pos : 0 < x := lt_trans hu_pos hx_gt_u
      by_cases hx_mem : x ∈ Set.Ioi (u / (α + δ))
      · rw [Set.indicator_of_mem hx_mem]
        exact mul_le_of_le_one_left (laplacePDFReal_nonneg 0 1 x) (hH_le_one _)
      · rw [Set.indicator_of_notMem hx_mem]
        have hx_le : x ≤ u / (α + δ) := not_lt.mp (Set.mem_Ioi.not.mp hx_mem)
        have hxb_pos : 0 < x ^ β := Real.rpow_pos_of_pos hx_pos β
        have hzH_xb : z_H * x ^ β ≤ δ * x := by
          have hxb_eq : x ^ β = x ^ (β - 1) * x := by
            have hadd : x ^ (β - 1) * x ^ (1 : ℝ) = x ^ (β - 1 + 1) :=
              (Real.rpow_add hx_pos (β - 1) 1).symm
            simpa [Real.rpow_one, sub_add_cancel] using hadd.symm
          have hrpow_anti : x ^ (β - 1) ≤ u ^ (β - 1) :=
            Real.rpow_le_rpow_of_nonpos hu_pos hx_gt_u.le (by linarith)
          calc
            z_H * x ^ β = (z_H * x ^ (β - 1)) * x := by rw [hxb_eq]; ring
            _ ≤ (z_H * u ^ (β - 1)) * x := by gcongr
            _ ≤ δ * x := mul_le_mul_of_nonneg_right hup_u hx_pos.le
        have hu_ge_mul : (α + δ) * x ≤ u :=
          mul_comm x (α + δ) ▸ (le_div_iff₀ (by positivity : 0 < α + δ)).mp hx_le
        have hz_ge : z_H ≤ (u - α * x) / x ^ β := by
          rw [le_div_iff₀ hxb_pos]
          linarith
        rw [hH_zero _ hz_ge, zero_mul]
    calc
      s = ∫ x in Set.Ioi u, H_bar ((u - α * x) / x ^ β) * laplacePDFReal 0 1 x := hrepr
      _ ≤ ∫ x in Set.Ioi u, (Set.Ioi (u / (α + δ))).indicator (laplacePDFReal 0 1) x :=
          setIntegral_mono_on hint_H
            ((integrableOn_laplacePDFReal_Ioi).indicator measurableSet_Ioi)
            measurableSet_Ioi hpt_hi
      _ = ∫ x in Set.Ioi u ∩ Set.Ioi (u / (α + δ)), laplacePDFReal 0 1 x :=
          setIntegral_indicator measurableSet_Ioi
      _ = ∫ x in Set.Ioi (u / (α + δ)), laplacePDFReal 0 1 x := by
          rw [Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi hu_div_hi_gt.le)]
      _ = Real.exp (-(u / (α + δ))) / 2 := by
          rw [integral_laplacePDFReal_Ioi zero_lt_one (lt_trans hu_pos hu_div_hi_gt).le]
          simp
  have hs_pos : 0 < s := lt_of_lt_of_le (by positivity) hs_lb
  have hlog_lo : -(u / (α - δ)) - Real.log 4 ≤ Real.log s := by
    calc
      -(u / (α - δ)) - Real.log 4
          = Real.log (Real.exp (-(u / (α - δ))) / 4) := by
            rw [Real.log_div (Real.exp_pos _).ne' four_ne_zero, Real.log_exp]
      _ ≤ Real.log s := Real.log_le_log (by positivity) hs_lb
  have hlog_hi : Real.log s ≤ -(u / (α + δ)) - Real.log 2 := by
    calc
      Real.log s ≤ Real.log (Real.exp (-(u / (α + δ))) / 2) := Real.log_le_log hs_pos hs_ub
      _ = -(u / (α + δ)) - Real.log 2 := by
          rw [Real.log_div (Real.exp_pos _).ne' two_ne_zero, Real.log_exp]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hden1_pos : 0 < u / (α + δ) + Real.log 2 := by positivity
  have hden2_pos : 0 < u / (α - δ) + Real.log 4 := by positivity
  have hlog_neg : Real.log s < 0 := by linarith
  have hneg_div : (-u) / Real.log s = u / (-Real.log s) := by
    rw [neg_div, div_neg]
  have hratio_hi : (-u) / Real.log s ≤ u / (u / (α + δ) + Real.log 2) := by
    rw [hneg_div, div_le_div_iff₀ (neg_pos.mpr hlog_neg) hden1_pos]
    nlinarith
  have hratio_lo : u / (u / (α - δ) + Real.log 4) ≤ (-u) / Real.log s := by
    rw [hneg_div, div_le_div_iff₀ hden2_pos (neg_pos.mpr hlog_neg)]
    nlinarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-! ### 5. Proposition 3: Lower bound on the Weibull tail exponent -/

private lemma integrableOn_exp_neg_Ioi {a : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-x)) (Set.Ioi a) := by
  refine IntegrableOn.congr_fun
    ((integrableOn_laplacePDFReal_Ioi (μ := 0) (b := 1) (x := a)).const_mul 2)
    (fun x hx ↦ ?_) measurableSet_Ioi
  have hx0 : 0 < x := lt_of_le_of_lt ha (Set.mem_Ioi.mp hx)
  simp only [laplacePDFReal_of_pos zero_lt_one, sub_zero, div_one, abs_of_pos hx0]
  ring

private lemma integral_exp_neg_Ioi {a : ℝ} (ha : 0 ≤ a) :
    ∫ x in Set.Ioi a, Real.exp (-x) = Real.exp (-a) := by
  have hcongr : ∫ x in Set.Ioi a, Real.exp (-x) =
      ∫ x in Set.Ioi a, 2 * laplacePDFReal 0 1 x :=
    setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
      have hx0 : 0 < x := lt_of_le_of_lt ha (Set.mem_Ioi.mp hx)
      simp only [laplacePDFReal_of_pos zero_lt_one, sub_zero, div_one, abs_of_pos hx0]
      ring
  rw [hcongr, integral_const_mul, integral_laplacePDFReal_Ioi zero_lt_one ha]
  simp only [sub_zero, div_one]
  ring

private lemma ht_tail_integral_upper_bound {π : Measure (ℝ × ℝ)} {α β γ δ u u₁ y : ℝ}
    (h : IsExactHTModel π α β γ δ u) (hu₁ : u ≤ u₁) (hu₁_pos : 0 < u₁) (hy : u₁ < y) :
    ∫ x in Set.Ioi u₁, Real.exp (-(γ * (2 : ℝ) ^ δ) * y ^ δ * x ^ (-(β * δ)) - x) ≤
      2 * Real.exp (-y) := by
  obtain ⟨_, _, hsnd, hα_ge, _, _, _, hγ_pos, hδ_pos, _, _⟩ := id h
  have hy_pos : 0 < y := lt_trans hu₁_pos hy
  have h_ioo_sub : Set.Ioo u₁ y ⊆ Set.Ioi u₁ := fun _ hx ↦ hx.1
  have hint_full :
      IntegrableOn (fun x ↦ weibullTailSurvival γ δ ((y - α * x) / x ^ β) * laplacePDFReal 0 1 x)
        (Set.Ioi u₁) :=
    (integrableOn_laplacePDFReal_Ioi).bdd_mul
      ((measurable_weibullTailSurvival γ δ).comp (by fun_prop)).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (weibullTailSurvival_nonneg _ _ _)]
        exact weibullTailSurvival_le_one hγ_pos.le _)
  -- Bound on `Set.Ioo u₁ y` from the exact HT model condition
  have h_ioo_bound :
      ∫ x in Set.Ioo u₁ y, Real.exp (-(γ * (2 : ℝ) ^ δ) * y ^ δ * x ^ (-(β * δ)) - x) ≤
        Real.exp (-y) := by
    have hpt : ∀ x ∈ Set.Ioo u₁ y,
        (1 / 2) * Real.exp (-(γ * (2 : ℝ) ^ δ) * y ^ δ * x ^ (-(β * δ)) - x) ≤
          weibullTailSurvival γ δ ((y - α * x) / x ^ β) * laplacePDFReal 0 1 x := by
      intro x hx
      have hx_gt : u₁ < x := hx.1
      have hx_lt : x < y := hx.2
      have hx_pos : 0 < x := lt_trans hu₁_pos hx_gt
      have hxb_pos : 0 < x ^ β := Real.rpow_pos_of_pos hx_pos β
      have harg_le : (y - α * x) / x ^ β ≤ (2 * y) / x ^ β := by
        rw [div_le_div_iff_of_pos_right hxb_pos]
        nlinarith
      have hsurv_le :
          weibullTailSurvival γ δ ((2 * y) / x ^ β) ≤
            weibullTailSurvival γ δ ((y - α * x) / x ^ β) :=
        antitone_weibullTailSurvival hγ_pos.le hδ_pos.le harg_le
      have h2y_pos : 0 < (2 * y) / x ^ β := div_pos (by positivity) hxb_pos
      rw [weibullTailSurvival_of_pos h2y_pos,
        Real.div_rpow (by positivity) hxb_pos.le,
        Real.mul_rpow zero_le_two hy_pos.le,
        ← Real.rpow_mul hx_pos.le,
        div_eq_mul_inv,
        ← Real.rpow_neg hx_pos.le] at hsurv_le
      have hlap_x : laplacePDFReal 0 1 x = (1 / 2) * Real.exp (-x) := by
        simp [abs_of_pos hx_pos]
      have hexp_eq :
          (1 / 2) * Real.exp (-(γ * (2 : ℝ) ^ δ) * y ^ δ * x ^ (-(β * δ)) - x) =
            Real.exp (-γ * ((2 : ℝ) ^ δ * y ^ δ * x ^ (-(β * δ)))) * ((1 / 2) * Real.exp (-x)) := by
        rw [mul_left_comm, ← Real.exp_add]
        congr 2
        ring
      rw [hexp_eq, hlap_x]
      exact mul_le_mul_of_nonneg_right hsurv_le (by positivity)
    have h_ht :
        ∫ x in Set.Ioo u₁ y,
            weibullTailSurvival γ δ ((y - α * x) / x ^ β) * laplacePDFReal 0 1 x ≤
          Real.exp (-y) / 2 := by
      calc
        ∫ x in Set.Ioo u₁ y,
            weibullTailSurvival γ δ ((y - α * x) / x ^ β) * laplacePDFReal 0 1 x
            ≤ ∫ x in Set.Ioi u₁,
                weibullTailSurvival γ δ ((y - α * x) / x ^ β) * laplacePDFReal 0 1 x :=
              setIntegral_mono_set hint_full
                (Eventually.of_forall fun x ↦
                  mul_nonneg (weibullTailSurvival_nonneg _ _ _) (laplacePDFReal_nonneg 0 1 x))
                (Eventually.of_forall h_ioo_sub)
        _ = π.real (Set.Ioi u₁ ×ˢ Set.Ioi y) := (isExactHTModel_real_Ioi_prod_Ioi h hu₁ y).symm
        _ ≤ π.real (Set.univ ×ˢ Set.Ioi y) :=
            measureReal_mono (Set.prod_mono_left (Set.subset_univ _))
        _ = (laplaceMeasure 0 1).real (Set.Ioi y) := by
            rw [← hsnd, Measure.real, Measure.real, Measure.snd_apply measurableSet_Ioi]
            congr 2
            ext ⟨a, b⟩
            simp
        _ = Real.exp (-y) / 2 := by
            rw [measureReal_Ioi_laplaceMeasure zero_lt_one hy_pos.le]
            simp
    have hdom_ioo :
        IntegrableOn
          (fun x ↦ Real.exp (-(γ * (2 : ℝ) ^ δ) * y ^ δ * x ^ (-(β * δ)) - x))
          (Set.Ioo u₁ y) := by
      refine (integrableOn_exp_neg_Ioi hu₁_pos.le).mono_set h_ioo_sub |>.mono'
        (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
      have hx_pos : 0 < x := lt_trans hu₁_pos hx.1
      have : 0 ≤ (γ * (2 : ℝ) ^ δ) * y ^ δ * x ^ (-(β * δ)) := by positivity
      linarith
    have hmono := setIntegral_mono_on (hdom_ioo.const_mul (1 / 2))
      (hint_full.mono_set h_ioo_sub) measurableSet_Ioo hpt
    rw [integral_const_mul] at hmono
    linarith
  -- Bound on `Set.Ioi y` by comparison with `Real.exp (-x)`
  have h_ioi_y_bound :
      ∫ x in Set.Ioi y, Real.exp (-(γ * (2 : ℝ) ^ δ) * y ^ δ * x ^ (-(β * δ)) - x) ≤
        Real.exp (-y) := by
    have hpt : ∀ x ∈ Set.Ioi y,
        Real.exp (-(γ * (2 : ℝ) ^ δ) * y ^ δ * x ^ (-(β * δ)) - x) ≤ Real.exp (-x) := by
      intro x hx
      rw [Real.exp_le_exp]
      have hx_pos : 0 < x := lt_trans hy_pos (Set.mem_Ioi.mp hx)
      have : 0 ≤ (γ * (2 : ℝ) ^ δ) * y ^ δ * x ^ (-(β * δ)) := by positivity
      linarith
    calc
      ∫ x in Set.Ioi y, Real.exp (-(γ * (2 : ℝ) ^ δ) * y ^ δ * x ^ (-(β * δ)) - x)
          ≤ ∫ x in Set.Ioi y, Real.exp (-x) :=
            setIntegral_mono_on
              ((integrableOn_exp_neg_Ioi hy_pos.le).mono' (by fun_prop) (by
                filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
                rw [Real.norm_of_nonneg (Real.exp_pos _).le]
                exact hpt x hx))
              (integrableOn_exp_neg_Ioi hy_pos.le) measurableSet_Ioi hpt
      _ = Real.exp (-y) := integral_exp_neg_Ioi hy_pos.le
  -- Combine `Set.Ioo u₁ y` and `Set.Ioi y`
  have hunion : Set.Ioi u₁ = Set.Ioo u₁ y ∪ Set.Ici y := by
    ext x
    simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioo, Set.mem_Ici]
    constructor
    · intro hx
      by_cases hxy : x < y
      · exact Or.inl ⟨hx, hxy⟩
      · exact Or.inr (not_lt.mp hxy)
    · rintro (⟨hx, _⟩ | hx)
      · exact hx
      · exact lt_of_lt_of_le hy hx
  have hdisj : Disjoint (Set.Ioo u₁ y) (Set.Ici y) :=
    Set.disjoint_left.mpr fun _ hx1 hx2 ↦ not_lt_of_ge hx2 hx1.2
  have hici_eq :
      ∫ x in Set.Ici y, Real.exp (-(γ * (2 : ℝ) ^ δ) * y ^ δ * x ^ (-(β * δ)) - x) =
        ∫ x in Set.Ioi y, Real.exp (-(γ * (2 : ℝ) ^ δ) * y ^ δ * x ^ (-(β * δ)) - x) :=
    setIntegral_congr_set Ioi_ae_eq_Ici.symm
  rw [hunion, setIntegral_union hdisj measurableSet_Ici _ _, hici_eq]
  · linarith
  · refine (integrableOn_exp_neg_Ioi hu₁_pos.le).mono_set h_ioo_sub |>.mono'
      (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    have hx_pos : 0 < x := lt_trans hu₁_pos hx.1
    have : 0 ≤ (γ * (2 : ℝ) ^ δ) * y ^ δ * x ^ (-(β * δ)) := by positivity
    linarith
  · rw [integrableOn_congr_set_ae Ioi_ae_eq_Ici.symm]
    refine (integrableOn_exp_neg_Ioi hy_pos.le).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    have hx_pos : 0 < x := lt_trans hy_pos (Set.mem_Ioi.mp hx)
    have : 0 ≤ (γ * (2 : ℝ) ^ δ) * y ^ δ * x ^ (-(β * δ)) := by positivity
    linarith

private lemma prop3_case_beta_eq_zero {π : Measure (ℝ × ℝ)} {α γ δ u : ℝ}
    (h : IsExactHTModel π α 0 γ δ u) : 1 ≤ δ := by
  by_contra hδ_lt
  push Not at hδ_lt
  obtain ⟨_, _, _, _, _, _, _, hγ_pos, hδ_pos, hu_pos, _⟩ := id h
  set u₁ : ℝ := max u 1
  have hu₁ : u ≤ u₁ := le_max_left u 1
  have hu₁_pos : 0 < u₁ := lt_of_lt_of_le zero_lt_one (le_max_right u 1)
  set γ' : ℝ := γ * (2 : ℝ) ^ δ
  have hγ'_pos : 0 < γ' := by positivity
  set c₀ : ℝ := Real.exp (-u₁) - Real.exp (-(u₁ + 1))
  have hc₀_pos : 0 < c₀ := sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))
  have hlim_top : Tendsto (fun y : ℝ ↦ Real.exp (-γ' * y ^ δ + y)) atTop atTop := by
    have hexp_lim : Tendsto (fun y : ℝ ↦ y * (-γ' * y ^ (δ - 1) + 1)) atTop atTop := by
      have hfactor : Tendsto (fun y : ℝ ↦ -γ' * y ^ (δ - 1) + 1) atTop (𝓝 (-γ' * 0 + 1)) :=
        (tendsto_const_nhds.mul (rpow_sub_one_tendsto_zero hδ_lt)).add tendsto_const_nhds
      rw [mul_zero, zero_add] at hfactor
      exact Tendsto.atTop_mul_pos zero_lt_one tendsto_id hfactor
    have hrew : ∀ᶠ y : ℝ in atTop,
        Real.exp (-γ' * y ^ δ + y) = Real.exp (y * (-γ' * y ^ (δ - 1) + 1)) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
      congr 1
      have hy_pow : y * y ^ (δ - 1) = y ^ δ := by
        have hadd : y ^ (1 : ℝ) * y ^ (δ - 1) = y ^ (1 + (δ - 1)) :=
          (Real.rpow_add hy 1 (δ - 1)).symm
        simpa [Real.rpow_one] using hadd
      calc
        -γ' * y ^ δ + y = -γ' * (y * y ^ (δ - 1)) + y := by rw [hy_pow]
        _ = y * (-γ' * y ^ (δ - 1) + 1) := by ring
    exact (Real.tendsto_exp_atTop.comp hexp_lim).congr' (EventuallyEq.symm hrew)
  have hev_gt := (hlim_top.eventually_gt_atTop (2 / c₀)).and (eventually_gt_atTop (u₁ + 2))
  obtain ⟨y, hbig, hy_gt⟩ := hev_gt.exists
  have hy_pos : 0 < y := by linarith
  have hub := ht_tail_integral_upper_bound h hu₁ hu₁_pos (by linarith : u₁ < y)
  have h_ioo_sub : Set.Ioo u₁ (u₁ + 1) ⊆ Set.Ioi u₁ := fun _ hx ↦ hx.1
  have hlb : Real.exp (-γ' * y ^ δ) * c₀ ≤
      ∫ x in Set.Ioi u₁, Real.exp (-γ' * y ^ δ * x ^ (-((0 : ℝ) * δ)) - x) := by
    have h_ioo_eq :
        ∫ x in Set.Ioo u₁ (u₁ + 1), Real.exp (-γ' * y ^ δ * x ^ (-((0 : ℝ) * δ)) - x) =
          Real.exp (-γ' * y ^ δ) * c₀ := by
      have hcongr :
          ∫ x in Set.Ioo u₁ (u₁ + 1), Real.exp (-γ' * y ^ δ * x ^ (-((0 : ℝ) * δ)) - x) =
            ∫ x in Set.Ioo u₁ (u₁ + 1), Real.exp (-γ' * y ^ δ) * Real.exp (-x) :=
        setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ by
          simp only [zero_mul, neg_zero, Real.rpow_zero, mul_one, ← Real.exp_add, sub_eq_add_neg]
      have h_ioi_split :
          ∫ x in Set.Ioi u₁, Real.exp (-x) =
            (∫ x in Set.Ioo u₁ (u₁ + 1), Real.exp (-x)) +
              (∫ x in Set.Ici (u₁ + 1), Real.exp (-x)) := by
        have hunion : Set.Ioi u₁ = Set.Ioo u₁ (u₁ + 1) ∪ Set.Ici (u₁ + 1) := by
          ext x
          simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioo, Set.mem_Ici]
          constructor
          · intro hx
            by_cases hxy : x < u₁ + 1
            · exact Or.inl ⟨hx, hxy⟩
            · exact Or.inr (not_lt.mp hxy)
          · rintro (⟨hx, _⟩ | hx)
            · exact hx
            · linarith
        have hdisj : Disjoint (Set.Ioo u₁ (u₁ + 1)) (Set.Ici (u₁ + 1)) :=
          Set.disjoint_left.mpr fun _ hx1 hx2 ↦ not_lt_of_ge hx2 hx1.2
        rw [hunion, setIntegral_union hdisj measurableSet_Ici
          ((integrableOn_exp_neg_Ioi hu₁_pos.le).mono_set h_ioo_sub)
          (integrableOn_congr_set_ae Ioi_ae_eq_Ici.symm |>.mpr
            (integrableOn_exp_neg_Ioi (by positivity : 0 ≤ u₁ + 1)))]
      have h_ioi1 : ∫ x in Set.Ici (u₁ + 1), Real.exp (-x) = Real.exp (-(u₁ + 1)) := by
        rw [setIntegral_congr_set Ioi_ae_eq_Ici.symm,
          integral_exp_neg_Ioi (by positivity : 0 ≤ u₁ + 1)]
      rw [hcongr, integral_const_mul]
      have h_i1 : ∫ x in Set.Ioi u₁, Real.exp (-x) = Real.exp (-u₁) :=
        integral_exp_neg_Ioi hu₁_pos.le
      have h_mass : ∫ x in Set.Ioo u₁ (u₁ + 1), Real.exp (-x) = c₀ := by
        dsimp only [c₀]
        linarith
      rw [h_mass]
    calc
      Real.exp (-γ' * y ^ δ) * c₀
          = ∫ x in Set.Ioo u₁ (u₁ + 1), Real.exp (-γ' * y ^ δ * x ^ (-((0 : ℝ) * δ)) - x) :=
            h_ioo_eq.symm
      _ ≤ ∫ x in Set.Ioi u₁, Real.exp (-γ' * y ^ δ * x ^ (-((0 : ℝ) * δ)) - x) := by
            refine setIntegral_mono_set ?_ (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
              (Eventually.of_forall h_ioo_sub)
            refine (integrableOn_exp_neg_Ioi hu₁_pos.le).mono' (by fun_prop) ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
            rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
            have hx_pos : 0 < x := lt_trans hu₁_pos (Set.mem_Ioi.mp hx)
            have : 0 ≤ γ' * y ^ δ * x ^ (-((0 : ℝ) * δ)) :=
              mul_nonneg (mul_nonneg hγ'_pos.le (Real.rpow_nonneg hy_pos.le _))
                (Real.rpow_nonneg hx_pos.le _)
            linarith
  have hprod_le : Real.exp (-γ' * y ^ δ + y) * c₀ ≤ 2 := by
    have hmul := mul_le_mul_of_nonneg_right (hlb.trans hub) (Real.exp_pos y).le
    have hexp_mul : Real.exp (-γ' * y ^ δ) * c₀ * Real.exp y =
        Real.exp (-γ' * y ^ δ + y) * c₀ := by
      rw [Real.exp_add]
      ring
    have hexp_cancel : 2 * Real.exp (-y) * Real.exp y = 2 := by
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    linarith
  have hgt_two : 2 < Real.exp (-γ' * y ^ δ + y) * c₀ := by
    have := (div_lt_iff₀ hc₀_pos).mp hbig
    linarith
  linarith

private lemma deriv_neg_mul_rpow_sub_id {a b x : ℝ} (hx : 0 < x) :
    deriv (fun t : ℝ ↦ -a * t ^ (-b) - t) x = a * b * x ^ (-b - 1) - 1 := by
  have hd1 := ((hasDerivAt_id' x).rpow_const (p := -b) (Or.inl hx.ne')).const_mul (-a)
  have hd2 : HasDerivAt (fun t : ℝ ↦ -a * t ^ (-b) - t) (-a * (1 * -b * x ^ (-b - 1)) - 1) x :=
    hd1.sub (hasDerivAt_id' x)
  rw [hd2.deriv]
  ring

private lemma iteratedDeriv_two_neg_mul_rpow_sub_id {a b x : ℝ} (hx : 0 < x) :
    iteratedDeriv 2 (fun t : ℝ ↦ -a * t ^ (-b) - t) x = -a * b * (b + 1) * x ^ (-b - 2) := by
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero]
  have hev : deriv (fun t : ℝ ↦ -a * t ^ (-b) - t) =ᶠ[𝓝 x]
      fun t : ℝ ↦ a * b * t ^ (-b - 1) - 1 :=
    Filter.eventuallyEq_of_mem (Ioi_mem_nhds hx) fun t ht ↦ deriv_neg_mul_rpow_sub_id ht
  rw [hev.deriv_eq]
  have hd1 := ((hasDerivAt_id' x).rpow_const (p := -b - 1) (Or.inl hx.ne')).const_mul (a * b)
  have hd2 := hd1.sub_const 1
  rw [hd2.deriv]
  have hexp : -b - 1 - 1 = -b - 2 := by ring
  rw [hexp]
  ring

/-- **Proposition 3 (, Section 4 & Appendix A):**
if `(X, Y)` follows an exact Heffernan--Tawn conditional model with standard Laplace margins and
Weibull-type residual tail survival function with parameters `(α, β, γ, δ)` above threshold `u > 0`,
then $\delta \ge (1 - \beta)^{-1}$. -/
theorem prop3_lower_bound_delta {π : Measure (ℝ × ℝ)} {α β γ δ u : ℝ}
    (h : IsExactHTModel π α β γ δ u) :
    (1 - β)⁻¹ ≤ δ := by
  obtain ⟨_, _, _, _, _, hβ_ge, hβ_lt, hγ_pos, hδ_pos, _, _⟩ := id h
  rcases eq_or_lt_of_le hβ_ge with rfl | hβ_pos
  · rw [sub_zero, inv_one]
    exact prop3_case_beta_eq_zero h
  by_contra hδ_lt
  push Not at hδ_lt
  have h1mβ : 0 < 1 - β := sub_pos.mpr hβ_lt
  have hδ_mul_lt : δ * (1 - β) < 1 := by
    rw [inv_eq_one_div, lt_div_iff₀ h1mβ] at hδ_lt
    exact hδ_lt
  set b : ℝ := β * δ
  have hb_pos : 0 < b := mul_pos hβ_pos hδ_pos
  have hb1_pos : 0 < b + 1 := by linarith
  have hδ_lt_b1 : δ < b + 1 := by
    dsimp only [b]
    linarith
  set p : ℝ := δ / (b + 1)
  have hp_pos : 0 < p := div_pos hδ_pos hb1_pos
  have hp_lt_one : p < 1 := (div_lt_one hb1_pos).mpr hδ_lt_b1
  set u₁ : ℝ := max u 1
  have hu₁ : u ≤ u₁ := le_max_left u 1
  have hu₁_pos : 0 < u₁ := lt_of_lt_of_le zero_lt_one (le_max_right u 1)
  set γ' : ℝ := γ * (2 : ℝ) ^ δ
  have hγ'_pos : 0 < γ' := by positivity
  set I : Set ℝ := Set.Ioi u₁
  let y : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  let a : ℕ → ℝ := fun n ↦ γ' * (y n) ^ δ
  have hy_pos : ∀ n : ℕ, 0 < y n := fun n ↦ by
    dsimp only [y]
    positivity
  have ha_pos : ∀ n : ℕ, 0 < a n := fun n ↦ by
    dsimp only [a]
    exact mul_pos hγ'_pos (Real.rpow_pos_of_pos (hy_pos n) δ)
  let x_star : ℕ → ℝ := fun n ↦ (a n * b) ^ (1 / (b + 1))
  have hx_star_pos : ∀ n : ℕ, 0 < x_star n := fun n ↦
    Real.rpow_pos_of_pos (mul_pos (ha_pos n) hb_pos) _
  have hy_top : Tendsto y atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hx_star_top : Tendsto x_star atTop atTop := by
    have ha_top : Tendsto (fun n : ℕ ↦ a n * b) atTop atTop :=
      ((tendsto_rpow_atTop hδ_pos).comp hy_top |>.const_mul_atTop hγ'_pos).atTop_mul_const hb_pos
    exact (tendsto_rpow_atTop (by positivity : 0 < 1 / (b + 1))).comp ha_top
  have hx_star_pow : ∀ n : ℕ, (x_star n) ^ (-b - 1) = (a n * b)⁻¹ := fun n ↦ by
    dsimp only [x_star]
    rw [← Real.rpow_mul (mul_pos (ha_pos n) hb_pos).le,
      show (1 / (b + 1)) * (-b - 1) = (-1 : ℝ) by field_simp [hb1_pos.ne']; ring,
      Real.rpow_neg_one]
  -- Choose threshold `N₀` so that `x_star n / 2 > u₁` and `y n > u₁ + 1` for `n ≥ N₀`
  have hev_large : ∀ᶠ n : ℕ in atTop, u₁ < x_star n / 2 ∧ u₁ + 1 < y n :=
    (hx_star_top.eventually_gt_atTop (2 * u₁) |>.mono fun n hn ↦ by linarith).and
      (hy_top.eventually_gt_atTop (u₁ + 1))
  rw [eventually_atTop] at hev_large
  obtain ⟨N₀, hN₀⟩ := hev_large
  -- Shift the sequence by `N₀` so `x_star' n ∈ I` for all `n : ℕ`
  let y' : ℕ → ℝ := fun n ↦ y (n + N₀)
  let a' : ℕ → ℝ := fun n ↦ a (n + N₀)
  let x_star' : ℕ → ℝ := fun n ↦ x_star (n + N₀)
  let g : ℕ → ℝ → ℝ := fun n x ↦ -a' n * x ^ (-b) - x
  have hx_star'_mem : ∀ n : ℕ, x_star' n ∈ I := fun n ↦ by
    have h1 := (hN₀ (n + N₀) (Nat.le_add_left N₀ n)).1
    have h2 := hx_star_pos (n + N₀)
    dsimp only [I, x_star']
    rw [Set.mem_Ioi]
    linarith
  have hx_star'_pos : ∀ n : ℕ, 0 < x_star' n := fun n ↦ hx_star_pos (n + N₀)
  have ha'_pos : ∀ n : ℕ, 0 < a' n := fun n ↦ ha_pos (n + N₀)
  have hy'_pos : ∀ n : ℕ, 0 < y' n := fun n ↦ hy_pos (n + N₀)
  have hx_star'_pow : ∀ n : ℕ, (x_star' n) ^ (-b - 1) = (a' n * b)⁻¹ := fun n ↦
    hx_star_pow (n + N₀)
  have hd1_zero : ∀ n : ℕ, deriv (g n) (x_star' n) = 0 := fun n ↦ by
    rw [deriv_neg_mul_rpow_sub_id (hx_star'_pos n), hx_star'_pow n,
      mul_inv_cancel₀ (mul_pos (ha'_pos n) hb_pos).ne', sub_self]
  have hd2_eq : ∀ n : ℕ, ∀ x > 0,
      iteratedDeriv 2 (g n) x = -a' n * b * (b + 1) * x ^ (-b - 2) := fun n x hx ↦
    iteratedDeriv_two_neg_mul_rpow_sub_id hx
  have hd2_star : ∀ n : ℕ,
      -iteratedDerivWithin 2 (g n) I (x_star' n) = (b + 1) / x_star' n := fun n ↦ by
    rw [iteratedDerivWithin_of_isOpen isOpen_Ioi (hx_star'_mem n),
      hd2_eq n (x_star' n) (hx_star'_pos n)]
    have hsplit : (x_star' n) ^ (-b - 2) = (x_star' n) ^ (-b - 1) * (x_star' n)⁻¹ := by
      have hadd : (x_star' n) ^ (-b - 1) * (x_star' n) ^ (-1 : ℝ) =
          (x_star' n) ^ (-b - 1 + -1) :=
        (Real.rpow_add (hx_star'_pos n) (-b - 1) (-1)).symm
      rw [Real.rpow_neg_one] at hadd
      have hexp : -b - 1 + -1 = -b - 2 := by ring
      rw [hexp] at hadd
      exact hadd.symm
    rw [hsplit, hx_star'_pow n]
    have hab_ne : a' n * b ≠ 0 := (mul_pos (ha'_pos n) hb_pos).ne'
    calc
      -(-a' n * b * (b + 1) * ((a' n * b)⁻¹ * (x_star' n)⁻¹))
          = (a' n * b * (a' n * b)⁻¹) * ((b + 1) / x_star' n) := by ring
      _ = (b + 1) / x_star' n := by rw [mul_inv_cancel₀ hab_ne, one_mul]
  -- Apply `Asymptotics.generalized_laplace_lower_bound` with `k₀ = 2` and `δ = 1`
  have hg_smooth : ∀ n : ℕ, ContDiffOn ℝ 2 (g n) I := fun n ↦ by
    have hrpow : ContDiffOn ℝ 2 (fun x : ℝ ↦ x ^ (-b)) I :=
      contDiffOn_id.rpow contDiffOn_const fun x hx ↦ (lt_trans hu₁_pos hx).ne'
    exact (contDiffOn_const.mul hrpow).sub contDiffOn_id
  have hg_int : ∀ n : ℕ, IntegrableOn (fun x ↦ Real.exp (g n x - g n (x_star' n))) I := fun n ↦ by
    have hbase : IntegrableOn (fun x ↦ Real.exp (g n x)) I := by
      refine (integrableOn_exp_neg_Ioi hu₁_pos.le).mono' (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
      have hx_pos : 0 < x := lt_trans hu₁_pos (Set.mem_Ioi.mp hx)
      have : 0 ≤ a' n * x ^ (-b) := mul_nonneg (ha'_pos n).le (Real.rpow_nonneg hx_pos.le _)
      dsimp only [g]
      linarith
    have hrew : (fun x ↦ Real.exp (g n x - g n (x_star' n))) =
        fun x ↦ Real.exp (-g n (x_star' n)) * Real.exp (g n x) := by
      ext x
      rw [← Real.exp_add]
      ring_nf
    rw [hrew]
    exact hbase.const_mul _
  have hg_max : ∀ n : ℕ, ∀ x ∈ I, g n x ≤ g n (x_star' n) := by
    intro n x hx
    have hx_pos : 0 < x := lt_trans hu₁_pos hx
    rcases le_total x (x_star' n) with hle | hle
    · refine monotoneOn_of_deriv_nonneg (convex_Icc x (x_star' n))
        ((hg_smooth n).continuousOn.mono fun t ht ↦ lt_of_lt_of_le hx (Set.mem_Icc.mp ht).1)
        ((hg_smooth n).differentiableOn (by norm_num) |>.mono fun t ht ↦
          lt_of_lt_of_le hx (Set.mem_Icc.mp (interior_subset ht)).1)
        (fun t ht ↦ ?_) (Set.left_mem_Icc.mpr hle) (Set.right_mem_Icc.mpr hle) hle
      rcases Set.mem_Ioo.mp (interior_Icc (a := x) (b := x_star' n) ▸ ht) with ⟨ht1, ht2⟩
      have ht_pos : 0 < t := lt_trans hx_pos ht1
      rw [deriv_neg_mul_rpow_sub_id ht_pos]
      have hrpow_ge : (x_star' n) ^ (-b - 1) ≤ t ^ (-b - 1) :=
        Real.rpow_le_rpow_of_nonpos ht_pos ht2.le (by linarith)
      rw [hx_star'_pow n] at hrpow_ge
      have hab_pos : 0 < a' n * b := mul_pos (ha'_pos n) hb_pos
      have hmul := mul_le_mul_of_nonneg_left hrpow_ge hab_pos.le
      rw [mul_inv_cancel₀ hab_pos.ne'] at hmul
      linarith
    · refine antitoneOn_of_deriv_nonpos (convex_Icc (x_star' n) x)
        ((hg_smooth n).continuousOn.mono fun t ht ↦
          lt_of_lt_of_le (hx_star'_mem n) (Set.mem_Icc.mp ht).1)
        ((hg_smooth n).differentiableOn (by norm_num) |>.mono fun t ht ↦
          lt_of_lt_of_le (hx_star'_mem n) (Set.mem_Icc.mp (interior_subset ht)).1)
        (fun t ht ↦ ?_) (Set.left_mem_Icc.mpr hle) (Set.right_mem_Icc.mpr hle) hle
      rcases Set.mem_Ioo.mp (interior_Icc (a := x_star' n) (b := x) ▸ ht) with ⟨ht1, ht2⟩
      have ht_pos : 0 < t := lt_trans (hx_star'_pos n) ht1
      rw [deriv_neg_mul_rpow_sub_id ht_pos]
      have hrpow_le : t ^ (-b - 1) ≤ (x_star' n) ^ (-b - 1) :=
        Real.rpow_le_rpow_of_nonpos (hx_star'_pos n) ht1.le (by linarith)
      rw [hx_star'_pow n] at hrpow_le
      have hab_pos : 0 < a' n * b := mul_pos (ha'_pos n) hb_pos
      have hmul := mul_le_mul_of_nonneg_left hrpow_le hab_pos.le
      rw [mul_inv_cancel₀ hab_pos.ne'] at hmul
      linarith
  have hdk2_neg : ∀ n : ℕ, iteratedDerivWithin 2 (g n) I (x_star' n) < 0 := fun n ↦ by
    have hpos : 0 < -iteratedDerivWithin 2 (g n) I (x_star' n) := by
      rw [hd2_star n]
      exact div_pos hb1_pos (hx_star'_pos n)
    linarith
  have hvanish : ∀ i, 1 ≤ i → i < 2 →
      Tendsto
        (fun n ↦
          iteratedDerivWithin i (g n) I (x_star' n) *
            (-iteratedDerivWithin 2 (g n) I (x_star' n)) ^ (-(i : ℝ) / (2 : ℝ)))
        atTop (𝓝 0) := by
    intro i hi1 hi2
    have hi_eq : i = 1 := by omega
    subst hi_eq
    refine tendsto_const_nhds.congr fun n ↦ ?_
    rw [iteratedDerivWithin_of_isOpen isOpen_Ioi (hx_star'_mem n),
      iteratedDeriv_one, hd1_zero n, zero_mul]
  -- Step size ratio `s_n / x_star' n → 0`
  have hx_star'_top : Tendsto x_star' atTop atTop :=
    hx_star_top.comp (tendsto_add_atTop_nat N₀)
  have hratio_zero :
      Tendsto
        (fun n ↦
          (-iteratedDerivWithin 2 (g n) I (x_star' n)) ^ (-(1 : ℝ) / 2) / x_star' n)
        atTop (𝓝 0) := by
    have hrew : ∀ n : ℕ,
        (-iteratedDerivWithin 2 (g n) I (x_star' n)) ^ (-(1 : ℝ) / 2) / x_star' n =
          (b + 1) ^ (-(1 : ℝ) / 2) * (x_star' n) ^ (-(1 : ℝ) / 2) := fun n ↦ by
      rw [hd2_star n, Real.div_rpow hb1_pos.le (hx_star'_pos n).le]
      have h2 : ((x_star' n) ^ (-(1 : ℝ) / 2))⁻¹ = (x_star' n) ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_neg (hx_star'_pos n).le]
        congr 1
        ring
      rw [div_eq_mul_inv ((b + 1) ^ (-(1 : ℝ) / 2)), h2, mul_div_assoc]
      congr 1
      have hsub : (x_star' n) ^ ((1 : ℝ) / 2) / (x_star' n) ^ (1 : ℝ) =
          (x_star' n) ^ ((1 : ℝ) / 2 - 1) :=
        (Real.rpow_sub (hx_star'_pos n) ((1 : ℝ) / 2) 1).symm
      rw [Real.rpow_one] at hsub
      rw [hsub]
      congr 1
      ring
    simp_rw [hrew]
    have hlim :
        Tendsto (fun n ↦ (b + 1) ^ (-(1 : ℝ) / 2) * (x_star' n) ^ (-(1 : ℝ) / 2))
          atTop (𝓝 ((b + 1) ^ (-(1 : ℝ) / 2) * 0)) :=
      tendsto_const_nhds.mul
        (((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hx_star'_top).congr
          fun n ↦ by
            dsimp only [Function.comp_apply]
            congr 1
            ring)
    simpa using hlim
  set θ_min : ℝ := max (1 / 2) ((3 / 2 : ℝ) ^ (-(1 : ℝ) / (b + 2)))
  have hθ_lt_one : θ_min < 1 := by
    refine max_lt (by norm_num) ?_
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
      (div_neg_of_neg_of_pos (by norm_num) (by linarith))
  have hε_step : 0 < 1 - θ_min := sub_pos.mpr hθ_lt_one
  have hev_step : ∀ᶠ n : ℕ in atTop,
      (-iteratedDerivWithin 2 (g n) I (x_star' n)) ^ (-(1 : ℝ) / 2) / x_star' n < 1 - θ_min :=
    hratio_zero.eventually (gt_mem_nhds hε_step)
  rw [eventually_atTop] at hev_step
  obtain ⟨N₁, hN₁⟩ := hev_step
  have hcurv : ∃ N₁ : ℕ, ∀ n ≥ N₁, ∀ z ∈ Set.Ioo (-1 : ℝ) 1,
      x_star' n + z * (-iteratedDerivWithin 2 (g n) I (x_star' n)) ^ (-(1 : ℝ) / 2) ∈ I →
        iteratedDerivWithin 2 (g n) I
            (x_star' n +
              z * (-iteratedDerivWithin 2 (g n) I (x_star' n)) ^ (-(1 : ℝ) / 2)) /
          iteratedDerivWithin 2 (g n) I (x_star' n) ≤ 3 / 2 := by
    refine ⟨N₁, fun n hn z hz hx_mem ↦ ?_⟩
    set s_n := (-iteratedDerivWithin 2 (g n) I (x_star' n)) ^ (-(1 : ℝ) / 2)
    have hstep : s_n / x_star' n < 1 - θ_min := hN₁ n hn
    have hscale_ge : θ_min ≤ 1 + z * (s_n / x_star' n) := by
      have hs_nonneg : 0 ≤ s_n / x_star' n :=
        div_nonneg (Real.rpow_nonneg (by linarith [hdk2_neg n]) _) (hx_star'_pos n).le
      have hmul_le : -1 * (s_n / x_star' n) ≤ z * (s_n / x_star' n) :=
        mul_le_mul_of_nonneg_right hz.1.le hs_nonneg
      linarith
    have hθ_pos : 0 < θ_min := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hscale_pos : 0 < 1 + z * (s_n / x_star' n) := lt_of_lt_of_le hθ_pos hscale_ge
    have hx_eq : x_star' n + z * s_n = x_star' n * (1 + z * (s_n / x_star' n)) := by
      field_simp [(hx_star'_pos n).ne']
    rw [iteratedDerivWithin_of_isOpen isOpen_Ioi hx_mem,
      iteratedDerivWithin_of_isOpen isOpen_Ioi (hx_star'_mem n),
      hd2_eq n _ (lt_trans hu₁_pos hx_mem),
      hd2_eq n _ (hx_star'_pos n),
      hx_eq,
      Real.mul_rpow (hx_star'_pos n).le hscale_pos.le]
    have hnum_ne : -a' n * b * (b + 1) * (x_star' n) ^ (-b - 2) ≠ 0 := by
      have : 0 < a' n * b * (b + 1) * (x_star' n) ^ (-b - 2) :=
        mul_pos (mul_pos (mul_pos (ha'_pos n) hb_pos) hb1_pos)
          (Real.rpow_pos_of_pos (hx_star'_pos n) _)
      linarith
    have hratio_eq :
        (-a' n * b * (b + 1) * ((x_star' n) ^ (-b - 2) * (1 + z * (s_n / x_star' n)) ^ (-b - 2))) /
          (-a' n * b * (b + 1) * (x_star' n) ^ (-b - 2)) =
          (1 + z * (s_n / x_star' n)) ^ (-b - 2) := by
      have hrew :
          -a' n * b * (b + 1) * ((x_star' n) ^ (-b - 2) * (1 + z * (s_n / x_star' n)) ^ (-b - 2)) =
            (-a' n * b * (b + 1) * (x_star' n) ^ (-b - 2)) *
              (1 + z * (s_n / x_star' n)) ^ (-b - 2) := by
        ring
      rw [hrew, mul_div_cancel_left₀ _ hnum_ne]
    rw [hratio_eq]
    have hrpow_le : (1 + z * (s_n / x_star' n)) ^ (-b - 2) ≤ θ_min ^ (-b - 2) :=
      Real.rpow_le_rpow_of_nonpos hθ_pos hscale_ge (by linarith)
    have hθ_pow_le : θ_min ^ (-b - 2) ≤ 3 / 2 := by
      have h2 : ((3 / 2 : ℝ) ^ (-(1 : ℝ) / (b + 2))) ≤ θ_min := le_max_right _ _
      calc
        θ_min ^ (-b - 2) ≤ ((3 / 2 : ℝ) ^ (-(1 : ℝ) / (b + 2))) ^ (-b - 2) :=
          Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos (by norm_num) _) h2 (by linarith)
        _ = (3 / 2 : ℝ) ^ ((-(1 : ℝ) / (b + 2)) * (-b - 2)) :=
          (Real.rpow_mul (by norm_num) _ _).symm
        _ = (3 / 2 : ℝ) ^ (1 : ℝ) := by
          congr 1
          have hb2_ne : b + 2 ≠ 0 := by linarith
          field_simp [hb2_ne]
          ring
        _ = 3 / 2 := Real.rpow_one _
    exact hrpow_le.trans hθ_pow_le
  have hmeas : ∃ m₀ > 0, ∃ N₂ : ℕ, ∀ n ≥ N₂,
      ENNReal.ofReal m₀ ≤ volume ({z ∈ Set.Ioo (-1 : ℝ) 1 |
        x_star' n +
          z * (-iteratedDerivWithin 2 (g n) I (x_star' n)) ^ (-(1 : ℝ) / 2) ∈ I}) := by
    refine ⟨2, zero_lt_two, N₁, fun n hn ↦ ?_⟩
    have hsub : Set.Ioo (-1 : ℝ) 1 ⊆ {z ∈ Set.Ioo (-1 : ℝ) 1 |
        x_star' n + z * (-iteratedDerivWithin 2 (g n) I (x_star' n)) ^ (-(1 : ℝ) / 2) ∈ I} := by
      intro z hz
      refine ⟨hz, ?_⟩
      set s_n := (-iteratedDerivWithin 2 (g n) I (x_star' n)) ^ (-(1 : ℝ) / 2)
      have hstep : s_n / x_star' n < 1 - θ_min := hN₁ n hn
      have hs_nonneg : 0 ≤ s_n / x_star' n :=
        div_nonneg (Real.rpow_nonneg (by linarith [hdk2_neg n]) _) (hx_star'_pos n).le
      have hscale_ge : θ_min ≤ 1 + z * (s_n / x_star' n) := by
        have hmul_le : -1 * (s_n / x_star' n) ≤ z * (s_n / x_star' n) :=
          mul_le_mul_of_nonneg_right hz.1.le hs_nonneg
        linarith
      have hhalf_le : 1 / 2 ≤ 1 + z * (s_n / x_star' n) := le_trans (le_max_left _ _) hscale_ge
      have hx_eq : x_star' n + z * s_n = x_star' n * (1 + z * (s_n / x_star' n)) := by
        field_simp [(hx_star'_pos n).ne']
      have hu₁_lt : u₁ < x_star' n / 2 := (hN₀ (n + N₀) (Nat.le_add_left N₀ n)).1
      dsimp only [I]
      rw [Set.mem_Ioi, hx_eq]
      nlinarith [hx_star'_pos n]
    calc
      ENNReal.ofReal 2 = volume (Set.Ioo (-1 : ℝ) 1) := by
        rw [Real.volume_Ioo]
        norm_num
      _ ≤ volume {z ∈ Set.Ioo (-1 : ℝ) 1 |
          x_star' n + z * (-iteratedDerivWithin 2 (g n) I (x_star' n)) ^ (-(1 : ℝ) / 2) ∈ I} :=
        measure_mono hsub
  obtain ⟨C₁, hC₁, N_gl, hN_gl⟩ := Asymptotics.generalized_laplace_lower_bound
    measurableSet_Ioi (convex_Ioi u₁) (uniqueDiffOn_Ioi u₁)
    (by norm_num : 1 ≤ (2 : ℕ)) even_two hg_smooth hg_int hx_star'_mem hg_max hdk2_neg
    hvanish zero_lt_one hcurv hmeas
  -- Combine the generalized Laplace lower bound with the HT tail upper bound `2 * exp (-y' n)`
  set c_x : ℝ := (γ' * b) ^ (1 / (b + 1))
  have hc_x : 0 < c_x := Real.rpow_pos_of_pos (mul_pos hγ'_pos hb_pos) _
  set A : ℝ := ((b + 1) / b) * c_x
  have hA_pos : 0 < A := by positivity
  set c_d : ℝ := (b + 1) / c_x
  have hc_d : 0 < c_d := div_pos hb1_pos hc_x
  have hx_star'_formula : ∀ n : ℕ, x_star' n = c_x * (y' n) ^ p := fun n ↦ by
    dsimp only [x_star', x_star, a, y', c_x, p]
    rw [mul_right_comm, Real.mul_rpow (mul_pos hγ'_pos hb_pos).le
      (Real.rpow_nonneg (hy_pos (n + N₀)).le δ),
      ← Real.rpow_mul (hy_pos (n + N₀)).le]
    congr 2
    ring
  have hg_star'_formula : ∀ n : ℕ, g n (x_star' n) = -A * (y' n) ^ p := fun n ↦ by
    dsimp only [g]
    have hsplit : (x_star' n) ^ (-b) = (x_star' n) ^ (-b - 1) * x_star' n := by
      have hadd : (x_star' n) ^ (-b - 1) * (x_star' n) ^ (1 : ℝ) = (x_star' n) ^ (-b - 1 + 1) :=
        (Real.rpow_add (hx_star'_pos n) (-b - 1) 1).symm
      rw [Real.rpow_one] at hadd
      have hexp : -b - 1 + 1 = -b := by ring
      rw [hexp] at hadd
      exact hadd.symm
    rw [hsplit, hx_star'_pow n, hx_star'_formula n]
    have hab_ne : a' n * b ≠ 0 := (mul_pos (ha'_pos n) hb_pos).ne'
    have hb_ne : b ≠ 0 := hb_pos.ne'
    dsimp only [A]
    calc
      -a' n * ((a' n * b)⁻¹ * (c_x * (y' n) ^ p)) - c_x * (y' n) ^ p
          = -(a' n * b * (a' n * b)⁻¹) * (c_x * (y' n) ^ p / b) - c_x * (y' n) ^ p := by
            field_simp [hab_ne, hb_ne]
      _ = -(((b + 1) / b) * c_x) * (y' n) ^ p := by
            rw [mul_inv_cancel₀ hab_ne]
            field_simp [hb_ne]
            ring
  -- Show `2 * c_d ^ (1/2) * (y' n) ^ (-p / 2) * exp (A * (y' n) ^ p - y' n) → 0`
  have hy'_top : Tendsto y' atTop atTop := hy_top.comp (tendsto_add_atTop_nat N₀)
  have hexp_lim_bot : Tendsto (fun n : ℕ ↦ A * (y' n) ^ p - y' n) atTop atBot := by
    have hfac : Tendsto (fun t : ℝ ↦ A * t ^ (p - 1) - 1) atTop (𝓝 (A * 0 - 1)) :=
      (tendsto_const_nhds.mul (rpow_sub_one_tendsto_zero hp_lt_one)).sub tendsto_const_nhds
    rw [mul_zero, zero_sub] at hfac
    have hfac_neg : Tendsto (fun t : ℝ ↦ -(A * t ^ (p - 1) - 1)) atTop (𝓝 1) := by
      simpa using hfac.neg
    have hprod : Tendsto (fun t : ℝ ↦ t * (A * t ^ (p - 1) - 1)) atTop atBot := by
      have hneg := Tendsto.atTop_mul_pos zero_lt_one tendsto_id hfac_neg
      exact (Filter.tendsto_neg_atTop_atBot.comp hneg).congr fun t ↦ by
        dsimp only [Function.comp_apply, id_eq]
        ring
    refine (hprod.comp hy'_top).congr' ?_
    filter_upwards [hy'_top.eventually_gt_atTop (0 : ℝ)] with n hn
    dsimp only [Function.comp_apply]
    have hp_eq : y' n * (y' n) ^ (p - 1) = (y' n) ^ p := by
      have hadd : (y' n) ^ (1 : ℝ) * (y' n) ^ (p - 1) = (y' n) ^ (1 + (p - 1)) :=
        (Real.rpow_add hn 1 (p - 1)).symm
      simpa [Real.rpow_one] using hadd
    calc
      y' n * (A * (y' n) ^ (p - 1) - 1) = A * (y' n * (y' n) ^ (p - 1)) - y' n := by ring
      _ = A * (y' n) ^ p - y' n := by rw [hp_eq]
  have hlim_zero :
      Tendsto
        (fun n : ℕ ↦
          2 * c_d ^ ((1 : ℝ) / 2) * (y' n) ^ (-p / 2) * Real.exp (A * (y' n) ^ p - y' n))
        atTop (𝓝 0) := by
    have hp2_zero : Tendsto (fun n : ℕ ↦ (y' n) ^ (-p / 2)) atTop (𝓝 0) :=
      (((tendsto_rpow_neg_atTop (by positivity : 0 < p / 2)).comp hy'_top).congr fun n ↦ by
        dsimp only [Function.comp_apply]
        congr 1
        ring)
    have hexp_zero : Tendsto (fun n : ℕ ↦ Real.exp (A * (y' n) ^ p - y' n)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hexp_lim_bot
    simpa using ((tendsto_const_nhds.mul hp2_zero).mul hexp_zero)
  have hev_lt := (hlim_zero.eventually_lt_const hC₁).and (eventually_ge_atTop N_gl)
  obtain ⟨n, hsmall, hn_gl⟩ := hev_lt.exists
  have hgl_n := hN_gl n hn_gl
  push_cast at hgl_n
  have hy'_gt : u₁ < y' n := by
    have := (hN₀ (n + N₀) (Nat.le_add_left N₀ n)).2
    dsimp only [y']
    linarith
  have hub_n := ht_tail_integral_upper_bound h hu₁ hu₁_pos hy'_gt
  have hint_eq :
      ∫ x in I, Real.exp (g n x - g n (x_star' n)) =
        Real.exp (A * (y' n) ^ p) *
          ∫ x in Set.Ioi u₁, Real.exp (-γ' * (y' n) ^ δ * x ^ (-(β * δ)) - x) := by
    have hrew : ∀ x : ℝ, Real.exp (g n x - g n (x_star' n)) =
        Real.exp (A * (y' n) ^ p) * Real.exp (-γ' * (y' n) ^ δ * x ^ (-(β * δ)) - x) := fun x ↦ by
      rw [hg_star'_formula n, ← Real.exp_add]
      congr 1
      dsimp only [g, a', a, b]
      ring
    simp_rw [hrew]
    exact integral_const_mul _ _
  have hd2_pow_eq :
      (-iteratedDerivWithin 2 (g n) I (x_star' n)) ^ ((1 : ℝ) / 2) =
        c_d ^ ((1 : ℝ) / 2) * (y' n) ^ (-p / 2) := by
    rw [hd2_star n, hx_star'_formula n]
    have hdiv : (b + 1) / (c_x * (y' n) ^ p) = c_d * (y' n) ^ (-p) := by
      dsimp only [c_d]
      rw [Real.rpow_neg (hy'_pos n).le]
      field_simp [hc_x.ne', (Real.rpow_pos_of_pos (hy'_pos n) p).ne']
    rw [hdiv, Real.mul_rpow hc_d.le (Real.rpow_nonneg (hy'_pos n).le _),
      ← Real.rpow_mul (hy'_pos n).le]
    congr 2
    ring
  rw [hint_eq, hd2_pow_eq] at hgl_n
  have hfinal_le :
      C₁ ≤ 2 * c_d ^ ((1 : ℝ) / 2) * (y' n) ^ (-p / 2) * Real.exp (A * (y' n) ^ p - y' n) := by
    have hmul := mul_le_mul_of_nonneg_left hub_n (Real.exp_pos (A * (y' n) ^ p)).le
    have hmul2 := mul_le_mul_of_nonneg_right hmul
      (mul_nonneg (Real.rpow_nonneg hc_d.le ((1 : ℝ) / 2))
        (Real.rpow_nonneg (hy'_pos n).le (-p / 2)))
    have hring :
        Real.exp (A * (y' n) ^ p) * (2 * Real.exp (-(y' n))) *
            (c_d ^ ((1 : ℝ) / 2) * (y' n) ^ (-p / 2)) =
          2 * c_d ^ ((1 : ℝ) / 2) * (y' n) ^ (-p / 2) * Real.exp (A * (y' n) ^ p - y' n) := by
      rw [sub_eq_add_neg, Real.exp_add]
      ring
    linarith
  linarith

end Papers.arxiv_2202_11673
