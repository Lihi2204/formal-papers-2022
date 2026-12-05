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
public import PaperLib.Statistics.Dependence.Copula.InvertedExtremeValue
public import Papers.arxiv_2202_11673.HeffernanTawn.Basic
public import TauCeti.Probability.Distributions.Weibull.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Inverted-Logistic Model and Non-$\eta$-Invariance of the Heffernan--Tawn Model

This module formalizes the inverted bivariate logistic extreme-value case study from Section 4 of
Tendijck, Tawn, and Jonathan (`arXiv:2202.11673v1`), showing that the Heffernan--Tawn (HT)
conditional extreme-value model is not $\eta$-invariant when fitted at a finite threshold $u > 0$,
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2202_11673.invLogisticCondSurvival`: exact conditional survival function
  $\mathbb{P}(Y > y \mid X = x)$ for the inverted-logistic distribution on standard Laplace
  margins (`ProbabilityTheory.invLogisticLaplaceMeasure ξ`), together with
  `invLogisticLaplaceMeasure_real_set_prod_Ioi`.
- `Papers.arxiv_2202_11673.tendsto_invLogisticCondSurvival_atTop`: limiting Heffernan--Tawn
  conditional survival $\lim_{x \to \infty} \mathbb{P}(Y > z x^{1 - \xi} \mid X = x) =
  \exp(-\xi z^{1/\xi})$ for $\xi \in (0, 1)$ and $z > 0$ (and the independent boundary
  `tendsto_invLogisticCondSurvival_one_atTop` at $\xi = 1$).
- `Papers.arxiv_2202_11673.invLogisticAssociatedHTDensityReal`,
  `Papers.arxiv_2202_11673.invLogisticAssociatedHTMeasure`: the associated exact Heffernan--Tawn
  model $(X_{HT}, Y_{HT})$ above threshold $u > 0$ with parameters
  $(\alpha, \beta, \gamma, \delta) = (0, 1 - \xi, \xi, 1/\xi)$, together with
  `isProbabilityMeasure_invLogisticAssociatedHTMeasure`, `invLogisticAssociatedHTMeasure_fst`,
  `invLogisticAssociatedHTMeasure_cond_Ioi`, `invLogisticAssociatedHTMeasure_snd_tail_asymp`,
  `asympIndepCoeff_invLogisticAssociatedHTMeasure` ($\eta_{HT} = (\xi + 1)^{-1}$), and
  `ht_invLogistic_table1_row6`.
- `Papers.arxiv_2202_11673.asympIndepCoeff_invLogisticLaplace` ($\eta = 2^{-\xi}$),
  `Papers.arxiv_2202_11673.asympIndepCoeff_invLogisticAssociatedHTMeasure_lt`, and
  `Papers.arxiv_2202_11673.ht_not_eta_invariant` ($\eta_{HT} \ne \eta$ for $\xi \in (0, 1)$).

## Source correspondence

Cited from `paper3_extremes.tex` (`arXiv:2202.11673v1`):
- Section 4 (, Eq. `(\ref{inv_log})`): `invLogisticCondSurvival`,
  `invLogisticLaplaceMeasure_real_set_prod_Ioi`, `asympIndepCoeff_invLogisticLaplace`.
- Section 4 (, limiting conditional form for $\xi \in (0, 1)$):
  `tendsto_invLogisticCondSurvival_atTop` (with $\xi = 1$ boundary in
  `tendsto_invLogisticCondSurvival_one_atTop`).
- Section 4 (, associated exact HT model $(X_{HT}, Y_{HT})$ and Table 1
  Row 6): `invLogisticAssociatedHTDensityReal`, `invLogisticAssociatedHTMeasure`,
  `isProbabilityMeasure_invLogisticAssociatedHTMeasure`, `invLogisticAssociatedHTMeasure_fst`,
  `invLogisticAssociatedHTMeasure_cond_Ioi`, `invLogisticAssociatedHTMeasure_snd_tail_asymp`,
  `asympIndepCoeff_invLogisticAssociatedHTMeasure`, `ht_invLogistic_table1_row6`.
- Section 4 (, non-$\eta$-invariance $\eta_{HT} = (\xi + 1)^{-1} <
  2^{-\xi} = \eta$ for $\xi \in (0, 1)$): `asympIndepCoeff_invLogisticAssociatedHTMeasure_lt`,
  `ht_not_eta_invariant`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology TauCeti.Probability
open scoped ENNReal

namespace Papers.arxiv_2202_11673

/-! ### 1. Exact conditional survival of the inverted-logistic model -/

/-- Exact conditional survival function $\mathbb{P}(Y > y \mid X = x)$ for the bivariate
inverted-logistic distribution on standard Laplace margins with parameter `ξ ∈ (0, 1]`, equal to
`(-∂_x S_ξ(x, y)) / laplacePDFReal 0 1 x` on `0 < ξ ∧ ξ ≤ 1` and `0` outside. -/
noncomputable def invLogisticCondSurvival (ξ x y : ℝ) : ℝ :=
  if 0 < ξ ∧ ξ ≤ 1 then
    let tx := ProbabilityTheory.laplaceExpTransform x
    let ty := ProbabilityTheory.laplaceExpTransform y
    let u := tx ^ (1 / ξ) + ty ^ (1 / ξ)
    Real.exp tx * tx ^ (1 / ξ - 1) * u ^ (ξ - 1) *
      ProbabilityTheory.invLogisticLaplaceJointSurvival ξ x y
  else 0

/-- Definitional expansion of `invLogisticCondSurvival`. -/
theorem invLogisticCondSurvival_def (ξ x y : ℝ) :
    invLogisticCondSurvival ξ x y =
      if 0 < ξ ∧ ξ ≤ 1 then
        let tx := ProbabilityTheory.laplaceExpTransform x
        let ty := ProbabilityTheory.laplaceExpTransform y
        let u := tx ^ (1 / ξ) + ty ^ (1 / ξ)
        Real.exp tx * tx ^ (1 / ξ - 1) * u ^ (ξ - 1) *
          ProbabilityTheory.invLogisticLaplaceJointSurvival ξ x y
      else 0 := by
  rfl

/-- For `0 < ξ` and `ξ ≤ 1`, `invLogisticCondSurvival ξ x y` evaluates to the closed-form
conditional survival expression. -/
@[simp]
theorem invLogisticCondSurvival_of_mem_Ioc {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) (x y : ℝ) :
    invLogisticCondSurvival ξ x y =
      let tx := ProbabilityTheory.laplaceExpTransform x
      let ty := ProbabilityTheory.laplaceExpTransform y
      let u := tx ^ (1 / ξ) + ty ^ (1 / ξ)
      Real.exp tx * tx ^ (1 / ξ - 1) * u ^ (ξ - 1) *
        ProbabilityTheory.invLogisticLaplaceJointSurvival ξ x y := by
  rw [invLogisticCondSurvival_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨hξ0, hξ1⟩ h

/-- Outside `0 < ξ ∧ ξ ≤ 1`, `invLogisticCondSurvival` vanishes. -/
@[simp]
theorem invLogisticCondSurvival_of_not_mem_Ioc {ξ : ℝ} (hξ : ¬ (0 < ξ ∧ ξ ≤ 1)) (x y : ℝ) :
    invLogisticCondSurvival ξ x y = 0 := by
  rw [invLogisticCondSurvival_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hξ

/-- `invLogisticCondSurvival` is nonnegative everywhere. -/
@[simp]
theorem invLogisticCondSurvival_nonneg (ξ x y : ℝ) : 0 ≤ invLogisticCondSurvival ξ x y := by
  by_cases hξ : 0 < ξ ∧ ξ ≤ 1
  · rw [invLogisticCondSurvival_of_mem_Ioc hξ.1 hξ.2]; dsimp only
    have htx := ProbabilityTheory.laplaceExpTransform_pos x
    have hty := ProbabilityTheory.laplaceExpTransform_pos y
    have hu : 0 < (ProbabilityTheory.laplaceExpTransform x) ^ (1 / ξ) +
        (ProbabilityTheory.laplaceExpTransform y) ^ (1 / ξ) :=
      add_pos (Real.rpow_pos_of_pos htx _) (Real.rpow_pos_of_pos hty _)
    exact mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le
      (Real.rpow_pos_of_pos htx _).le) (Real.rpow_pos_of_pos hu _).le)
      (ProbabilityTheory.invLogisticLaplaceJointSurvival_pos ξ x y).le
  · rw [invLogisticCondSurvival_of_not_mem_Ioc hξ]

/-- `invLogisticCondSurvival` is bounded above by `1` everywhere. -/
@[simp]
theorem invLogisticCondSurvival_le_one (ξ x y : ℝ) : invLogisticCondSurvival ξ x y ≤ 1 := by
  by_cases hξ : 0 < ξ ∧ ξ ≤ 1
  · rcases hξ with ⟨hξ0, hξ1⟩
    rw [invLogisticCondSurvival_of_mem_Ioc hξ0 hξ1,
      ProbabilityTheory.invLogisticLaplaceJointSurvival_def]; dsimp only
    set tx := ProbabilityTheory.laplaceExpTransform x
    set ty := ProbabilityTheory.laplaceExpTransform y
    set u := tx ^ (1 / ξ) + ty ^ (1 / ξ)
    have htx : 0 < tx := ProbabilityTheory.laplaceExpTransform_pos x
    have hty : 0 < ty := ProbabilityTheory.laplaceExpTransform_pos y
    have htx_le_u : tx ^ (1 / ξ) ≤ u := le_add_of_nonneg_right (Real.rpow_nonneg hty.le _)
    have hpow1_eq : (tx ^ (1 / ξ)) ^ (ξ - 1) = tx ^ (1 - 1 / ξ) := by
      rw [← Real.rpow_mul htx.le]; congr 1; field_simp [hξ0.ne']
    have hpow1 : u ^ (ξ - 1) ≤ tx ^ (1 - 1 / ξ) :=
      (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos htx _) htx_le_u
        (sub_nonpos.mpr hξ1)).trans_eq hpow1_eq
    have hprod_le : tx ^ (1 / ξ - 1) * u ^ (ξ - 1) ≤ 1 := by
      calc tx ^ (1 / ξ - 1) * u ^ (ξ - 1)
          ≤ tx ^ (1 / ξ - 1) * tx ^ (1 - 1 / ξ) := by gcongr
        _ = tx ^ ((1 / ξ - 1) + (1 - 1 / ξ)) := (Real.rpow_add htx _ _).symm
        _ = 1 := by simp
    have htx_le_uξ : tx ≤ u ^ ξ := by
      have hback : (tx ^ (1 / ξ)) ^ ξ = tx := by
        rw [← Real.rpow_mul htx.le, one_div_mul_cancel hξ0.ne', Real.rpow_one]
      conv_lhs => rw [← hback]
      exact Real.rpow_le_rpow (Real.rpow_nonneg htx.le _) htx_le_u hξ0.le
    have hexp_le : Real.exp tx * Real.exp (-u ^ ξ) ≤ 1 := by
      rw [← Real.exp_add, Real.exp_le_one_iff]; linarith
    calc Real.exp tx * tx ^ (1 / ξ - 1) * u ^ (ξ - 1) * Real.exp (-u ^ ξ)
        = (tx ^ (1 / ξ - 1) * u ^ (ξ - 1)) * (Real.exp tx * Real.exp (-u ^ ξ)) := by ring
      _ ≤ 1 * 1 := mul_le_mul hprod_le hexp_le (by positivity) zero_le_one
      _ = 1 := one_mul 1
  · rw [invLogisticCondSurvival_of_not_mem_Ioc hξ]; exact zero_le_one

/-- Joint Borel measurability of `invLogisticCondSurvival ξ` on `ℝ × ℝ`. -/
@[fun_prop]
theorem measurable_invLogisticCondSurvival (ξ : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ invLogisticCondSurvival ξ p.1 p.2) := by
  by_cases hξ : 0 < ξ ∧ ξ ≤ 1
  · have heq : (fun p : ℝ × ℝ ↦ invLogisticCondSurvival ξ p.1 p.2) = fun p : ℝ × ℝ ↦
        let tx := ProbabilityTheory.laplaceExpTransform p.1
        let ty := ProbabilityTheory.laplaceExpTransform p.2
        Real.exp tx * tx ^ (1 / ξ - 1) * (tx ^ (1 / ξ) + ty ^ (1 / ξ)) ^ (ξ - 1) *
          ProbabilityTheory.invLogisticLaplaceJointSurvival ξ p.1 p.2 := by
      ext p; exact invLogisticCondSurvival_of_mem_Ioc hξ.1 hξ.2 p.1 p.2
    rw [heq]; dsimp only
    have htx : Measurable fun p : ℝ × ℝ ↦ ProbabilityTheory.laplaceExpTransform p.1 :=
      ProbabilityTheory.measurable_laplaceExpTransform.comp measurable_fst
    have hty : Measurable fun p : ℝ × ℝ ↦ ProbabilityTheory.laplaceExpTransform p.2 :=
      ProbabilityTheory.measurable_laplaceExpTransform.comp measurable_snd
    have hu := (htx.pow_const (1 / ξ)).add (hty.pow_const (1 / ξ))
    have hsurv : Measurable fun p : ℝ × ℝ ↦
        ProbabilityTheory.invLogisticLaplaceJointSurvival ξ p.1 p.2 := by
      have hsurv_eq : (fun p : ℝ × ℝ ↦
          ProbabilityTheory.invLogisticLaplaceJointSurvival ξ p.1 p.2) = fun p : ℝ × ℝ ↦
          Real.exp (-((ProbabilityTheory.laplaceExpTransform p.1) ^ (1 / ξ) +
            (ProbabilityTheory.laplaceExpTransform p.2) ^ (1 / ξ)) ^ ξ) := by
        ext p; exact ProbabilityTheory.invLogisticLaplaceJointSurvival_def ξ p.1 p.2
      rw [hsurv_eq]; exact (hu.pow_const _).neg.exp
    exact ((htx.exp.mul (htx.pow_const _)).mul (hu.pow_const _)).mul hsurv
  · have heq : (fun p : ℝ × ℝ ↦ invLogisticCondSurvival ξ p.1 p.2) = fun _ ↦ (0 : ℝ) := by
      ext p; exact invLogisticCondSurvival_of_not_mem_Ioc hξ p.1 p.2
    rw [heq]; exact measurable_const

private lemma hasDerivAt_neg_invLogisticJointSurvival_fst {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1)
    (x y : ℝ) :
    HasDerivAt (fun t ↦ -ProbabilityTheory.invLogisticLaplaceJointSurvival ξ t y)
      (invLogisticCondSurvival ξ x y * laplacePDFReal 0 1 x) x := by
  have htx := ProbabilityTheory.laplaceExpTransform_pos x
  have hty := ProbabilityTheory.laplaceExpTransform_pos y
  have hu : 0 < (ProbabilityTheory.laplaceExpTransform x) ^ (1 / ξ) +
      (ProbabilityTheory.laplaceExpTransform y) ^ (1 / ξ) :=
    add_pos (Real.rpow_pos_of_pos htx _) (Real.rpow_pos_of_pos hty _)
  have hd_pow := (ProbabilityTheory.hasDerivAt_laplaceExpTransform x).rpow_const (p := 1 / ξ)
    (Or.inl htx.ne')
  have hd_S := (hd_pow.add_const
    ((ProbabilityTheory.laplaceExpTransform y) ^ (1 / ξ))).rpow_const (p := ξ) (Or.inl hu.ne')
  have hd_exp : HasDerivAt
      (fun t ↦ -Real.exp (-((ProbabilityTheory.laplaceExpTransform t) ^ (1 / ξ) +
        (ProbabilityTheory.laplaceExpTransform y) ^ (1 / ξ)) ^ ξ))
      (-(Real.exp (-((ProbabilityTheory.laplaceExpTransform x) ^ (1 / ξ) +
        (ProbabilityTheory.laplaceExpTransform y) ^ (1 / ξ)) ^ ξ) *
        -(laplacePDFReal 0 1 x * Real.exp (ProbabilityTheory.laplaceExpTransform x) * (1 / ξ) *
          (ProbabilityTheory.laplaceExpTransform x) ^ (1 / ξ - 1) * ξ *
          ((ProbabilityTheory.laplaceExpTransform x) ^ (1 / ξ) +
            (ProbabilityTheory.laplaceExpTransform y) ^ (1 / ξ)) ^ (ξ - 1)))) x :=
    hd_S.neg.exp.neg
  have hcongr : (fun t ↦ -ProbabilityTheory.invLogisticLaplaceJointSurvival ξ t y) =
      fun t ↦ -Real.exp (-((ProbabilityTheory.laplaceExpTransform t) ^ (1 / ξ) +
        (ProbabilityTheory.laplaceExpTransform y) ^ (1 / ξ)) ^ ξ) := by
    ext t; rw [ProbabilityTheory.invLogisticLaplaceJointSurvival_def]
  rw [hcongr]
  convert hd_exp using 1
  rw [invLogisticCondSurvival_of_mem_Ioc hξ0 hξ1,
    ProbabilityTheory.invLogisticLaplaceJointSurvival_def]
  dsimp only; field_simp [hξ0.ne']

private lemma measure_univ_eq_of_tendsto_Ioi (μ : Measure ℝ) {L : ℝ≥0∞}
    (hlim : Tendsto (fun n : ℕ ↦ μ (Set.Ioi (-(n : ℝ)))) atTop (𝓝 L)) :
    μ Set.univ = L := by
  have hunion : (⋃ n : ℕ, Set.Ioi (-(n : ℝ))) = Set.univ := by
    ext x; simp only [mem_iUnion, mem_Ioi, mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_gt (-x); exact ⟨n, by linarith⟩
  have hmono : Monotone (fun n : ℕ ↦ Set.Ioi (-(n : ℝ))) := fun _ _ hmn ↦
    Set.Ioi_subset_Ioi (neg_le_neg (Nat.cast_le.mpr hmn))
  have hlim1 : Tendsto (fun n : ℕ ↦ μ (Set.Ioi (-(n : ℝ)))) atTop (𝓝 (μ Set.univ)) := by
    rw [← hunion]; exact tendsto_measure_iUnion_atTop hmono
  exact tendsto_nhds_unique hlim1 hlim

/-- Conditional survival disintegration for the inverted-logistic distribution on standard Laplace
margins: for `ξ ∈ (0, 1]`, every measurable `s : Set ℝ`, and `y : ℝ`,
`P(X ∈ s, Y > y) = ∫ x in s, invLogisticCondSurvival ξ x y * laplacePDFReal 0 1 x`. -/
theorem invLogisticLaplaceMeasure_real_set_prod_Ioi {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1)
    {s : Set ℝ} (hs : MeasurableSet s) (y : ℝ) :
    (ProbabilityTheory.invLogisticLaplaceMeasure ξ).real (s ×ˢ Set.Ioi y) =
      ∫ x in s, invLogisticCondSurvival ξ x y * laplacePDFReal 0 1 x := by
  let _ : IsProbabilityMeasure (ProbabilityTheory.invLogisticLaplaceMeasure ξ) :=
    ProbabilityTheory.isProbabilityMeasure_invLogisticLaplaceMeasure hξ0 hξ1
  let f : ℝ → ℝ := fun x ↦ invLogisticCondSurvival ξ x y * laplacePDFReal 0 1 x
  have hf_nonneg : ∀ x, 0 ≤ f x := fun x ↦
    mul_nonneg (invLogisticCondSurvival_nonneg ξ x y) (laplacePDFReal_nonneg 0 1 x)
  have hf_meas : Measurable f :=
    ((measurable_invLogisticCondSurvival ξ).comp measurable_prodMk_right).mul
      (measurable_laplacePDFReal 0 1)
  have hf_int : Integrable f := by
    refine (integrable_laplacePDFReal (b := 1) 0).mono' hf_meas.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (hf_nonneg x)]
    exact mul_le_of_le_one_left (laplacePDFReal_nonneg 0 1 x) (invLogisticCondSurvival_le_one ξ x y)
  let μ₁ : Measure ℝ := Measure.map Prod.fst
    ((ProbabilityTheory.invLogisticLaplaceMeasure ξ).restrict (Set.univ ×ˢ Set.Ioi y))
  let μ₂ : Measure ℝ := volume.withDensity (fun x ↦ ENNReal.ofReal (f x))
  have hμ₁_fin : IsFiniteMeasure μ₁ := by
    refine ⟨?_⟩
    rw [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ,
      Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono (Set.subset_univ _)) (measure_lt_top _ _)
  have hμ₂_fin : IsFiniteMeasure μ₂ := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hf_int (Eventually.of_forall hf_nonneg)]
    exact ENNReal.ofReal_lt_top
  have hμ_eq : μ₁ = μ₂ := by
    refine Measure.ext_of_Iic μ₁ μ₂ fun a ↦ ?_
    have hftc : ∀ x₀ : ℝ, ∫ x in Set.Ioi x₀, f x =
        ProbabilityTheory.invLogisticLaplaceJointSurvival ξ x₀ y := fun x₀ ↦ by
      have h0 := integral_Ioi_of_hasDerivAt_of_nonneg' (a := x₀)
        (fun x _ ↦ hasDerivAt_neg_invLogisticJointSurvival_fst hξ0 hξ1 x y)
        (fun x _ ↦ hf_nonneg x)
        (ProbabilityTheory.tendsto_invLogisticLaplaceJointSurvival_left_atTop hξ0 y).neg
      simpa only [neg_zero, sub_neg_eq_add, zero_add] using h0
    have hμ₁_Ioi : ∀ x₀ : ℝ, μ₁ (Set.Ioi x₀) =
        ENNReal.ofReal (ProbabilityTheory.invLogisticLaplaceJointSurvival ξ x₀ y) := fun x₀ ↦ by
      have hinter : (Prod.fst : ℝ × ℝ → ℝ) ⁻¹' Set.Ioi x₀ ∩ (Set.univ ×ˢ Set.Ioi y) =
          Set.Ioi x₀ ×ˢ Set.Ioi y := by ext ⟨u, v⟩; simp
      rw [Measure.map_apply measurable_fst measurableSet_Ioi,
        Measure.restrict_apply (measurable_fst measurableSet_Ioi), hinter,
        ← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def,
        ProbabilityTheory.invLogisticLaplaceMeasure_measureReal_Ioi_prod_Ioi hξ0 hξ1 x₀ y]
    have hμ₂_Ioi : ∀ x₀ : ℝ, μ₂ (Set.Ioi x₀) =
        ENNReal.ofReal (ProbabilityTheory.invLogisticLaplaceJointSurvival ξ x₀ y) := fun x₀ ↦ by
      rw [withDensity_apply _ measurableSet_Ioi,
        ← ofReal_integral_eq_lintegral_ofReal hf_int.integrableOn (Eventually.of_forall hf_nonneg),
        hftc x₀]
    have hbot : Tendsto (fun n : ℕ ↦ -(n : ℝ)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
    have hlim_surv : Tendsto
        (fun n : ℕ ↦ ENNReal.ofReal
          (ProbabilityTheory.invLogisticLaplaceJointSurvival ξ (-(n : ℝ)) y))
        atTop (𝓝 (ENNReal.ofReal (ProbabilityTheory.survivalFun (laplaceMeasure 0 1) y))) :=
      ENNReal.continuous_ofReal.tendsto _ |>.comp
        ((ProbabilityTheory.tendsto_invLogisticLaplaceJointSurvival_left_atBot hξ0 y).comp hbot)
    have hμ₁_univ := measure_univ_eq_of_tendsto_Ioi μ₁ (by simpa only [hμ₁_Ioi] using hlim_surv)
    have hμ₂_univ := measure_univ_eq_of_tendsto_Ioi μ₂ (by simpa only [hμ₂_Ioi] using hlim_surv)
    have hcomp : ∀ (μ : Measure ℝ) [IsFiniteMeasure μ],
        μ (Set.Iic a) = μ Set.univ - μ (Set.Ioi a) := fun μ _ ↦ by
      rw [← Set.compl_Iic, measure_compl measurableSet_Iic (measure_ne_top _ _)]
      exact (ENNReal.sub_sub_cancel (measure_ne_top _ _) (measure_mono (Set.subset_univ _))).symm
    rw [hcomp μ₁, hcomp μ₂, hμ₁_univ, hμ₂_univ, hμ₁_Ioi, hμ₂_Ioi]
  have hs_eval := congrArg (fun m : Measure ℝ ↦ (m s).toReal) hμ_eq
  have hinter_s : (Prod.fst : ℝ × ℝ → ℝ) ⁻¹' s ∩ (Set.univ ×ˢ Set.Ioi y) = s ×ˢ Set.Ioi y := by
    ext ⟨u, v⟩; simp
  rw [Measure.map_apply measurable_fst hs, Measure.restrict_apply (measurable_fst hs), hinter_s,
    ← measureReal_def, withDensity_apply _ hs,
    ← ofReal_integral_eq_lintegral_ofReal hf_int.integrableOn (Eventually.of_forall hf_nonneg),
    ENNReal.toReal_ofReal (setIntegral_nonneg hs fun x _ ↦ hf_nonneg x)] at hs_eval
  exact hs_eval

/-! ### 2. Limiting Heffernan--Tawn conditional survival form -/

private lemma hasDerivAt_one_add_rpow_zero (ξ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (1 + s) ^ ξ) ξ 0 := by
  have hd1 : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add 1
  convert HasDerivAt.rpow_const (p := ξ) hd1 (Or.inl (by norm_num : (1 : ℝ) + 0 ≠ 0)) using 1
  simp

private lemma tendsto_one_add_rpow_sub_one_div_zero (ξ : ℝ) :
    Tendsto (fun s : ℝ ↦ ((1 + s) ^ ξ - 1) / s) (𝓝[≠] 0) (𝓝 ξ) := by
  refine (hasDerivAt_one_add_rpow_zero ξ).tendsto_slope_zero.congr fun s ↦ ?_
  simp [smul_eq_mul, div_eq_inv_mul]

/-- Limiting Heffernan--Tawn conditional survival form for the inverted-logistic distribution on
standard Laplace margins with `ξ ∈ (0, 1)` and `z > 0`:
`\lim_{x \to \infty} \mathbb{P}(Y > z x^{1 - \xi} \mid X = x) = \exp(-\xi z^{1/\xi})`,
corresponding to parameters `(α, β, γ, δ) = (0, 1 - ξ, ξ, 1 / ξ)`. -/
theorem tendsto_invLogisticCondSurvival_atTop {ξ z : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ < 1) (hz : 0 < z) :
    Tendsto (fun x : ℝ ↦ invLogisticCondSurvival ξ x (z * x ^ (1 - ξ))) atTop
      (𝓝 (Real.exp (-ξ * z ^ (1 / ξ)))) := by
  have h1mξ : 0 < 1 - ξ := sub_pos.mpr hξ1
  have hinvξ : 0 < 1 / ξ := one_div_pos.mpr hξ0
  let r : ℝ → ℝ := fun x ↦ (ProbabilityTheory.laplaceExpTransform (z * x ^ (1 - ξ)) /
    ProbabilityTheory.laplaceExpTransform x) ^ (1 / ξ)
  have hr_pos : ∀ᶠ x : ℝ in atTop, 0 < r x := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with _ _
    exact Real.rpow_pos_of_pos (div_pos (ProbabilityTheory.laplaceExpTransform_pos _)
      (ProbabilityTheory.laplaceExpTransform_pos _)) _
  have htxr_lim : Tendsto (fun x : ℝ ↦ ProbabilityTheory.laplaceExpTransform x * r x) atTop
      (𝓝 (z ^ (1 / ξ))) := by
    have hnum_lim : Tendsto (fun x : ℝ ↦ Real.log 2 * x ^ (ξ - 1) + z) atTop (𝓝 z) := by
      have hpow0 : Tendsto (fun x : ℝ ↦ x ^ (ξ - 1)) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop h1mξ).congr fun x ↦ by congr 1; ring
      simpa only [mul_zero, zero_add] using
        ((tendsto_const_nhds (x := Real.log 2)).mul hpow0).add_const z
    have hden_lim : Tendsto (fun x : ℝ ↦ Real.log 2 * x ^ (-1 : ℝ) + 1) atTop (𝓝 1) := by
      simpa only [mul_zero, zero_add] using ((tendsto_const_nhds (x := Real.log 2)).mul
        (tendsto_rpow_neg_atTop zero_lt_one)).add_const (1 : ℝ)
    have hprod_lim : Tendsto (fun x : ℝ ↦ (Real.log 2 * x ^ (ξ - 1) + z) ^ (1 / ξ) *
        (Real.log 2 * x ^ (-1 : ℝ) + 1) ^ (1 - 1 / ξ)) atTop
        (𝓝 (z ^ (1 / ξ) * 1 ^ (1 - 1 / ξ))) :=
      ((Real.continuous_rpow_const hinvξ.le).tendsto z |>.comp hnum_lim).mul
        ((Real.continuousAt_rpow_const 1 (1 - 1 / ξ) (Or.inl one_ne_zero)).tendsto.comp hden_lim)
    rw [Real.one_rpow, mul_one] at hprod_lim
    refine hprod_lim.congr' (EventuallyEq.symm ?_)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hy_pos : 0 < z * x ^ (1 - ξ) := mul_pos hz (Real.rpow_pos_of_pos hx _)
    have htx_eq : ProbabilityTheory.laplaceExpTransform x =
        x * (Real.log 2 * x ^ (-1 : ℝ) + 1) := by
      rw [ProbabilityTheory.laplaceExpTransform_of_nonneg hx.le, Real.rpow_neg_one]
      field_simp [hx.ne']
    have hty_eq : ProbabilityTheory.laplaceExpTransform (z * x ^ (1 - ξ)) =
        x ^ (1 - ξ) * (Real.log 2 * x ^ (ξ - 1) + z) := by
      rw [ProbabilityTheory.laplaceExpTransform_of_nonneg hy_pos.le]
      have hpow_mul : x ^ (1 - ξ) * x ^ (ξ - 1) = 1 := by
        rw [← Real.rpow_add hx, sub_add_sub_cancel, sub_self, Real.rpow_zero]
      calc Real.log 2 + z * x ^ (1 - ξ)
          = Real.log 2 * (x ^ (1 - ξ) * x ^ (ξ - 1)) + x ^ (1 - ξ) * z := by
            rw [hpow_mul, mul_one, mul_comm z]
        _ = x ^ (1 - ξ) * (Real.log 2 * x ^ (ξ - 1) + z) := by ring
    have htx_pos := ProbabilityTheory.laplaceExpTransform_pos x
    have hty_pos := ProbabilityTheory.laplaceExpTransform_pos (z * x ^ (1 - ξ))
    have hnum_pos : 0 < Real.log 2 * x ^ (ξ - 1) + z := by
      have : 0 < x ^ (1 - ξ) := Real.rpow_pos_of_pos hx _; nlinarith [hty_eq, hty_pos]
    have hden_pos : 0 < Real.log 2 * x ^ (-1 : ℝ) + 1 := by nlinarith [htx_eq, htx_pos]
    have htxr_eq : ProbabilityTheory.laplaceExpTransform x * r x =
        (ProbabilityTheory.laplaceExpTransform (z * x ^ (1 - ξ))) ^ (1 / ξ) *
          (ProbabilityTheory.laplaceExpTransform x) ^ (1 - 1 / ξ) := by
      dsimp only [r]
      rw [Real.div_rpow hty_pos.le htx_pos.le, div_eq_mul_inv, ← Real.rpow_neg htx_pos.le,
        ← mul_assoc, mul_comm (ProbabilityTheory.laplaceExpTransform x), mul_assoc]
      conv_lhs => rhs; lhs; rw [← Real.rpow_one (ProbabilityTheory.laplaceExpTransform x)]
      rw [← Real.rpow_add htx_pos]; ring_nf
    rw [htxr_eq, hty_eq, htx_eq, Real.mul_rpow (Real.rpow_nonneg hx.le _) hnum_pos.le,
      Real.mul_rpow hx.le hden_pos.le, ← Real.rpow_mul hx.le]
    have hpow_x : x ^ ((1 - ξ) * (1 / ξ)) * x ^ (1 - 1 / ξ) = 1 := by
      rw [← Real.rpow_add hx]
      have hexp0 : (1 - ξ) * (1 / ξ) + (1 - 1 / ξ) = 0 := by field_simp [hξ0.ne']; ring
      rw [hexp0, Real.rpow_zero]
    calc (x ^ ((1 - ξ) * (1 / ξ)) * (Real.log 2 * x ^ (ξ - 1) + z) ^ (1 / ξ)) *
          (x ^ (1 - 1 / ξ) * (Real.log 2 * x ^ (-1 : ℝ) + 1) ^ (1 - 1 / ξ))
        = (x ^ ((1 - ξ) * (1 / ξ)) * x ^ (1 - 1 / ξ)) *
            ((Real.log 2 * x ^ (ξ - 1) + z) ^ (1 / ξ) *
              (Real.log 2 * x ^ (-1 : ℝ) + 1) ^ (1 - 1 / ξ)) := by ring
      _ = (Real.log 2 * x ^ (ξ - 1) + z) ^ (1 / ξ) *
            (Real.log 2 * x ^ (-1 : ℝ) + 1) ^ (1 - 1 / ξ) := by rw [hpow_x, one_mul]
  have hr_lim : Tendsto r atTop (𝓝 0) := by
    have hprod0 : Tendsto (fun x : ℝ ↦ (ProbabilityTheory.laplaceExpTransform x * r x) *
        (ProbabilityTheory.laplaceExpTransform x)⁻¹) atTop (𝓝 (z ^ (1 / ξ) * 0)) :=
      htxr_lim.mul (tendsto_inv_atTop_zero.comp ProbabilityTheory.tendsto_laplaceExpTransform_atTop)
    rw [mul_zero] at hprod0
    refine hprod0.congr' (EventuallyEq.symm ?_)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _
    field_simp [(ProbabilityTheory.laplaceExpTransform_pos x).ne']
  have hpre_lim : Tendsto (fun x : ℝ ↦ (1 + r x) ^ (ξ - 1)) atTop (𝓝 ((1 + 0 : ℝ) ^ (ξ - 1))) :=
    (Real.continuousAt_rpow_const (1 + 0) (ξ - 1)
      (Or.inl (by norm_num : (1 : ℝ) + 0 ≠ 0))).tendsto.comp (tendsto_const_nhds.add hr_lim)
  rw [add_zero, Real.one_rpow] at hpre_lim
  have hslope_lim : Tendsto (fun x : ℝ ↦ ((1 + r x) ^ ξ - 1) / r x) atTop (𝓝 ξ) :=
    (tendsto_one_add_rpow_sub_one_div_zero ξ).comp
      (tendsto_nhdsWithin_iff.mpr ⟨hr_lim, hr_pos.mono fun _ hx ↦ hx.ne'⟩)
  have hfull_lim : Tendsto (fun x : ℝ ↦ (1 + r x) ^ (ξ - 1) *
      Real.exp (-((ProbabilityTheory.laplaceExpTransform x * r x) *
        (((1 + r x) ^ ξ - 1) / r x)))) atTop (𝓝 (1 * Real.exp (-(z ^ (1 / ξ) * ξ)))) :=
    hpre_lim.mul (Real.continuous_exp.tendsto _ |>.comp (htxr_lim.mul hslope_lim).neg)
  have htarget : 1 * Real.exp (-(z ^ (1 / ξ) * ξ)) = Real.exp (-ξ * z ^ (1 / ξ)) := by
    rw [one_mul]; congr 1; ring
  rw [htarget] at hfull_lim
  refine hfull_lim.congr' (EventuallyEq.symm ?_)
  filter_upwards [hr_pos] with x hrx
  rw [invLogisticCondSurvival_of_mem_Ioc hξ0 hξ1.le,
    ProbabilityTheory.invLogisticLaplaceJointSurvival_def]
  dsimp only
  set tx := ProbabilityTheory.laplaceExpTransform x
  set ty := ProbabilityTheory.laplaceExpTransform (z * x ^ (1 - ξ))
  have htx_pos : 0 < tx := ProbabilityTheory.laplaceExpTransform_pos x
  have hty_pos : 0 < ty := ProbabilityTheory.laplaceExpTransform_pos _
  have hu_eq : tx ^ (1 / ξ) + ty ^ (1 / ξ) = tx ^ (1 / ξ) * (1 + r x) := by
    dsimp only [r, tx, ty]
    rw [Real.div_rpow hty_pos.le htx_pos.le, mul_add, mul_one,
      mul_div_cancel₀ _ (Real.rpow_pos_of_pos htx_pos _).ne']
  have h1r_pos : 0 < 1 + r x := by linarith
  have hpre_eq : tx ^ (1 / ξ - 1) * (tx ^ (1 / ξ) + ty ^ (1 / ξ)) ^ (ξ - 1) =
      (1 + r x) ^ (ξ - 1) := by
    rw [hu_eq, Real.mul_rpow (Real.rpow_nonneg htx_pos.le _) h1r_pos.le,
      ← Real.rpow_mul htx_pos.le, ← mul_assoc, ← Real.rpow_add htx_pos]
    have hexp0 : 1 / ξ - 1 + (1 / ξ) * (ξ - 1) = 0 := by field_simp [hξ0.ne']; ring
    rw [hexp0, Real.rpow_zero, one_mul]
  have huξ_eq : (tx ^ (1 / ξ) + ty ^ (1 / ξ)) ^ ξ = tx * (1 + r x) ^ ξ := by
    rw [hu_eq, Real.mul_rpow (Real.rpow_nonneg htx_pos.le _) h1r_pos.le,
      ← Real.rpow_mul htx_pos.le, one_div_mul_cancel hξ0.ne', Real.rpow_one]
  have hexp_eq : Real.exp tx * Real.exp (-((tx ^ (1 / ξ) + ty ^ (1 / ξ)) ^ ξ)) =
      Real.exp (-((tx * r x) * (((1 + r x) ^ ξ - 1) / r x))) := by
    rw [← Real.exp_add, huξ_eq]; congr 1; field_simp [hrx.ne']; ring
  calc Real.exp tx * tx ^ (1 / ξ - 1) * (tx ^ (1 / ξ) + ty ^ (1 / ξ)) ^ (ξ - 1) *
        Real.exp (-((tx ^ (1 / ξ) + ty ^ (1 / ξ)) ^ ξ))
      = (tx ^ (1 / ξ - 1) * (tx ^ (1 / ξ) + ty ^ (1 / ξ)) ^ (ξ - 1)) *
          (Real.exp tx * Real.exp (-((tx ^ (1 / ξ) + ty ^ (1 / ξ)) ^ ξ))) := by ring
    _ = (1 + r x) ^ (ξ - 1) *
          Real.exp (-((tx * r x) * (((1 + r x) ^ ξ - 1) / r x))) := by rw [hpre_eq, hexp_eq]

/-- Independent boundary case (`ξ = 1`, `β = 0`): for `z > 0`, the conditional survival
`invLogisticCondSurvival 1 x (z * x ^ (1 - 1))` equals the standard Laplace marginal survival
`Real.exp (-z) / 2` for all `x : ℝ`. -/
theorem tendsto_invLogisticCondSurvival_one_atTop {z : ℝ} (hz : 0 < z) :
    Tendsto (fun x : ℝ ↦ invLogisticCondSurvival 1 x (z * x ^ (1 - (1 : ℝ)))) atTop
      (𝓝 (Real.exp (-z) / 2)) := by
  refine tendsto_const_nhds.congr fun x ↦ ?_
  rw [invLogisticCondSurvival_of_mem_Ioc zero_lt_one le_rfl,
    ProbabilityTheory.invLogisticLaplaceJointSurvival_def]
  dsimp only
  simp only [sub_self, Real.rpow_zero, mul_one, div_one, Real.rpow_one]
  rw [ProbabilityTheory.laplaceExpTransform_of_nonneg hz.le, ← Real.exp_add]
  have hexp_eq : ProbabilityTheory.laplaceExpTransform x +
      -(ProbabilityTheory.laplaceExpTransform x + (Real.log 2 + z)) = -Real.log 2 + -z := by ring
  rw [hexp_eq, Real.exp_add, Real.exp_neg (Real.log 2), Real.exp_log two_pos]
  ring

/-! ### 3. Associated exact Heffernan--Tawn model `(X_HT, Y_HT)` -/

/-- Real-valued bivariate probability density of the associated exact Heffernan--Tawn model
`(X_HT, Y_HT)` above threshold `u > 0` for the inverted-logistic model with parameter `ξ`.
For `x ≤ u`, `(X_HT, Y_HT)` agrees with `invLogisticLaplaceDensityReal ξ x y`; for `u < x`,
`X_HT` has standard Laplace density `laplacePDFReal 0 1 x` and `Y_HT | X_HT = x` has Weibull density
with shape `1 / ξ` and scale `x ^ (1 - ξ) / ξ ^ ξ`. -/
noncomputable def invLogisticAssociatedHTDensityReal (ξ u x y : ℝ) : ℝ :=
  if x ≤ u then
    ProbabilityTheory.invLogisticLaplaceDensityReal ξ x y
  else
    laplacePDFReal 0 1 x * weibullPDFReal (1 / ξ) (x ^ (1 - ξ) / ξ ^ ξ) y

/-- Definitional expansion of `invLogisticAssociatedHTDensityReal`. -/
theorem invLogisticAssociatedHTDensityReal_def (ξ u x y : ℝ) :
    invLogisticAssociatedHTDensityReal ξ u x y =
      if x ≤ u then
        ProbabilityTheory.invLogisticLaplaceDensityReal ξ x y
      else
        laplacePDFReal 0 1 x * weibullPDFReal (1 / ξ) (x ^ (1 - ξ) / ξ ^ ξ) y := by
  rfl

/-- Below or at threshold `u`, `invLogisticAssociatedHTDensityReal` equals
`invLogisticLaplaceDensityReal`. -/
@[simp]
theorem invLogisticAssociatedHTDensityReal_of_le {ξ u x y : ℝ} (hx : x ≤ u) :
    invLogisticAssociatedHTDensityReal ξ u x y =
      ProbabilityTheory.invLogisticLaplaceDensityReal ξ x y := by
  rw [invLogisticAssociatedHTDensityReal_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hx h

/-- Strictly above threshold `u`, `invLogisticAssociatedHTDensityReal` factors into the standard
Laplace marginal density and the conditional Weibull density. -/
@[simp]
theorem invLogisticAssociatedHTDensityReal_of_gt {ξ u x y : ℝ} (hx : u < x) :
    invLogisticAssociatedHTDensityReal ξ u x y =
      laplacePDFReal 0 1 x * weibullPDFReal (1 / ξ) (x ^ (1 - ξ) / ξ ^ ξ) y := by
  rw [invLogisticAssociatedHTDensityReal_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hx)

/-- `invLogisticAssociatedHTDensityReal` is everywhere nonnegative on `ℝ × ℝ`. -/
@[simp]
theorem invLogisticAssociatedHTDensityReal_nonneg (ξ u x y : ℝ) :
    0 ≤ invLogisticAssociatedHTDensityReal ξ u x y := by
  rw [invLogisticAssociatedHTDensityReal_def]
  split_ifs
  · exact ProbabilityTheory.invLogisticLaplaceDensityReal_nonneg ξ x y
  · exact mul_nonneg (laplacePDFReal_nonneg 0 1 x) (weibullPDFReal_nonneg _ _ y)

private lemma weibullPDFReal_eq_ite (k lam y : ℝ) :
    weibullPDFReal k lam y =
      if 0 < k ∧ 0 < lam ∧ 0 < y then
        (k / lam) * (y / lam) ^ (k - 1) * Real.exp (-(y / lam) ^ k)
      else 0 := by
  by_cases hk : 0 < k
  · by_cases hlam : 0 < lam
    · by_cases hy : 0 < y
      · simp [hk, hlam, hy]
      · simp [weibullPDFReal_of_nonpos (not_lt.mp hy), hy]
    · simp [weibullPDFReal_of_scale_nonpos (not_lt.mp hlam), hlam]
  · simp [weibullPDFReal_of_shape_nonpos (not_lt.mp hk), hk]

private lemma measurable_weibullPDFReal_comp {k : ℝ} {lam : ℝ → ℝ} (hlam : Measurable lam) :
    Measurable (fun p : ℝ × ℝ ↦ weibullPDFReal k (lam p.1) p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ weibullPDFReal k (lam p.1) p.2) = fun p : ℝ × ℝ ↦
      if 0 < k ∧ 0 < lam p.1 ∧ 0 < p.2 then
        (k / lam p.1) * (p.2 / lam p.1) ^ (k - 1) * Real.exp (-(p.2 / lam p.1) ^ k)
      else 0 := by
    ext p; exact weibullPDFReal_eq_ite k (lam p.1) p.2
  rw [heq]
  have hcond : MeasurableSet {p : ℝ × ℝ | 0 < k ∧ 0 < lam p.1 ∧ 0 < p.2} := by
    by_cases hk : 0 < k
    · have hset : {p : ℝ × ℝ | 0 < k ∧ 0 < lam p.1 ∧ 0 < p.2} =
          (lam ⁻¹' Set.Ioi 0) ×ˢ Set.Ioi 0 := by ext p; simp [hk]
      rw [hset]; exact (hlam measurableSet_Ioi).prod measurableSet_Ioi
    · have hset : {p : ℝ × ℝ | 0 < k ∧ 0 < lam p.1 ∧ 0 < p.2} = ∅ := by ext p; simp [hk]
      rw [hset]; exact MeasurableSet.empty
  refine Measurable.ite hcond ?_ measurable_const
  have hlam1 : Measurable fun p : ℝ × ℝ ↦ lam p.1 := hlam.comp measurable_fst
  have hy : Measurable fun p : ℝ × ℝ ↦ p.2 := measurable_snd
  exact ((measurable_const.div hlam1).mul ((hy.div hlam1).pow_const _)).mul
    ((hy.div hlam1).pow_const _).neg.exp

/-- Joint Borel measurability of `invLogisticAssociatedHTDensityReal ξ u` on `ℝ × ℝ`. -/
@[fun_prop]
theorem measurable_invLogisticAssociatedHTDensityReal (ξ u : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ invLogisticAssociatedHTDensityReal ξ u p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ invLogisticAssociatedHTDensityReal ξ u p.1 p.2) = fun p : ℝ × ℝ ↦
      if p.1 ≤ u then
        ProbabilityTheory.invLogisticLaplaceDensityReal ξ p.1 p.2
      else
        laplacePDFReal 0 1 p.1 * weibullPDFReal (1 / ξ) (p.1 ^ (1 - ξ) / ξ ^ ξ) p.2 := by
    ext p; exact invLogisticAssociatedHTDensityReal_def ξ u p.1 p.2
  rw [heq]
  refine Measurable.ite (measurable_fst measurableSet_Iic)
    (ProbabilityTheory.measurable_invLogisticLaplaceDensityReal ξ) ?_
  have h1 : Measurable fun p : ℝ × ℝ ↦ laplacePDFReal 0 1 p.1 :=
    (measurable_laplacePDFReal 0 1).comp measurable_fst
  exact h1.mul (measurable_weibullPDFReal_comp ((measurable_id.pow_const _).div_const _))

/-- Associated exact Heffernan--Tawn measure `(X_HT, Y_HT)` on `ℝ × ℝ` for the inverted-logistic
model on standard Laplace margins with dependence parameter `ξ` and threshold `u`. -/
noncomputable def invLogisticAssociatedHTMeasure (ξ u : ℝ) : Measure (ℝ × ℝ) :=
  (volume.prod volume).withDensity fun p ↦
    ENNReal.ofReal (invLogisticAssociatedHTDensityReal ξ u p.1 p.2)

/-- Definitional expansion of `invLogisticAssociatedHTMeasure`. -/
theorem invLogisticAssociatedHTMeasure_def (ξ u : ℝ) :
    invLogisticAssociatedHTMeasure ξ u =
      (volume.prod volume).withDensity fun p ↦
        ENNReal.ofReal (invLogisticAssociatedHTDensityReal ξ u p.1 p.2) := by
  rfl

private lemma prod_withDensity_apply {f : ℝ × ℝ → ℝ} (hf : Measurable f)
    {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ((volume.prod volume).withDensity fun p ↦ ENNReal.ofReal (f p)) (A ×ˢ B) =
      ∫⁻ x in A, ∫⁻ y in B, ENNReal.ofReal (f (x, y)) := by
  have hmeas_ind :
      Measurable (fun p : ℝ × ℝ ↦ (A ×ˢ B).indicator (fun p ↦ ENNReal.ofReal (f p)) p) :=
    (ENNReal.measurable_ofReal.comp hf).indicator (hA.prod hB)
  rw [withDensity_apply _ (hA.prod hB), ← lintegral_indicator (hA.prod hB),
    lintegral_prod _ hmeas_ind.aemeasurable]
  simp_rw [← lintegral_indicator hB]
  rw [← lintegral_indicator hA]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ A
  · simp only [Set.indicator_of_mem hx]
    exact lintegral_congr fun y ↦ by by_cases hy : y ∈ B <;> simp [hx, hy]
  · simp [hx]

private lemma invLogisticAssociatedHTMeasure_prod_apply (ξ u : ℝ)
    {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (invLogisticAssociatedHTMeasure ξ u) (A ×ˢ B) =
      ∫⁻ x in A, ∫⁻ y in B, ENNReal.ofReal (invLogisticAssociatedHTDensityReal ξ u x y) :=
  prod_withDensity_apply (measurable_invLogisticAssociatedHTDensityReal ξ u) hA hB

private lemma invLogisticLaplaceMeasure_prod_apply (ξ : ℝ)
    {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (ProbabilityTheory.invLogisticLaplaceMeasure ξ) (A ×ˢ B) =
      ∫⁻ x in A, ∫⁻ y in B,
        ENNReal.ofReal (ProbabilityTheory.invLogisticLaplaceDensityReal ξ x y) := by
  rw [ProbabilityTheory.invLogisticLaplaceMeasure_def]
  exact prod_withDensity_apply (ProbabilityTheory.measurable_invLogisticLaplaceDensityReal ξ) hA hB

private lemma integral_weibullPDFReal_ht_Ioi {ξ x : ℝ} (hξ0 : 0 < ξ) (hx : 0 < x) (y : ℝ) :
    ∫ t in Set.Ioi y, weibullPDFReal (1 / ξ) (x ^ (1 - ξ) / ξ ^ ξ) t =
      weibullTailSurvival ξ (1 / ξ) (y / x ^ (1 - ξ)) := by
  have hk : 0 < 1 / ξ := one_div_pos.mpr hξ0
  have hlam : 0 < x ^ (1 - ξ) / ξ ^ ξ :=
    div_pos (Real.rpow_pos_of_pos hx _) (Real.rpow_pos_of_pos hξ0 _)
  by_cases hy : 0 < y
  · have hz : 0 < y / x ^ (1 - ξ) := div_pos hy (Real.rpow_pos_of_pos hx _)
    rw [integral_weibullPDFReal_Ioi hk hlam hy, weibullTailSurvival_of_pos hz]
    congr 1
    have hdiv : y / (x ^ (1 - ξ) / ξ ^ ξ) = (y / x ^ (1 - ξ)) * ξ ^ ξ := by
      rw [div_div_eq_mul_div, mul_div_right_comm]
    rw [hdiv, Real.mul_rpow hz.le (Real.rpow_nonneg hξ0.le _),
      ← Real.rpow_mul hξ0.le, mul_one_div_cancel hξ0.ne', Real.rpow_one]
    ring
  · have hy_le : y ≤ 0 := not_lt.mp hy
    have hz_le : y / x ^ (1 - ξ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hy_le (Real.rpow_nonneg hx.le _)
    have hzero : ∫ t in Set.Iic y, weibullPDFReal (1 / ξ) (x ^ (1 - ξ) / ξ ^ ξ) t = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦
        weibullPDFReal_of_nonpos ((Set.mem_Iic.mp ht).trans hy_le) _ _
    have hunion :
        ∫ t in Set.Iic y ∪ Set.Ioi y, weibullPDFReal (1 / ξ) (x ^ (1 - ξ) / ξ ^ ξ) t =
          (∫ t in Set.Iic y, weibullPDFReal (1 / ξ) (x ^ (1 - ξ) / ξ ^ ξ) t) +
            ∫ t in Set.Ioi y, weibullPDFReal (1 / ξ) (x ^ (1 - ξ) / ξ ^ ξ) t :=
      setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        (integrable_weibullPDFReal _ _).integrableOn
        (integrable_weibullPDFReal _ _).integrableOn
    rw [Set.Iic_union_Ioi, setIntegral_univ, integral_weibullPDFReal hk hlam, hzero, zero_add]
      at hunion
    rw [weibullTailSurvival_of_nonpos hz_le, ← hunion]

/-- For `ξ ∈ (0, 1]` and `u > 0`, the first marginal `(invLogisticAssociatedHTMeasure ξ u).fst`
is the standard Laplace probability measure `TauCeti.Probability.laplaceMeasure 0 1`. -/
theorem invLogisticAssociatedHTMeasure_fst {ξ u : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) (hu : 0 < u) :
    (invLogisticAssociatedHTMeasure ξ u).fst = laplaceMeasure 0 1 := by
  ext A hA
  have hsplit : A = (A ∩ Set.Iic u) ∪ (A ∩ Set.Ioi u) := by
    ext x; simp only [mem_union, mem_inter_iff, mem_Iic, mem_Ioi]
    exact ⟨fun hx ↦ if hxu : x ≤ u then Or.inl ⟨hx, hxu⟩ else Or.inr ⟨hx, not_le.mp hxu⟩,
      fun h ↦ h.elim (fun p ↦ p.1) (fun p ↦ p.1)⟩
  have hdisj : Disjoint (A ∩ Set.Iic u) (A ∩ Set.Ioi u) :=
    (Set.Iic_disjoint_Ioi le_rfl).mono Set.inter_subset_right Set.inter_subset_right
  have hprod_split : A ×ˢ (Set.univ : Set ℝ) =
      ((A ∩ Set.Iic u) ×ˢ Set.univ) ∪ ((A ∩ Set.Ioi u) ×ˢ Set.univ) := by
    ext ⟨x, y⟩; simp only [mem_prod, mem_univ, and_true, mem_union]; exact Set.ext_iff.mp hsplit x
  have hprod_disj : Disjoint ((A ∩ Set.Iic u) ×ˢ (Set.univ : Set ℝ))
      ((A ∩ Set.Ioi u) ×ˢ Set.univ) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ Set.disjoint_left.mp hdisj h1.1 h2.1
  have hpart1 : (invLogisticAssociatedHTMeasure ξ u) ((A ∩ Set.Iic u) ×ˢ Set.univ) =
      (laplaceMeasure 0 1) (A ∩ Set.Iic u) := by
    rw [invLogisticAssociatedHTMeasure_prod_apply ξ u
      (hA.inter measurableSet_Iic) MeasurableSet.univ]
    have hcongr :
        ∫⁻ x in A ∩ Set.Iic u, ∫⁻ y in Set.univ,
          ENNReal.ofReal (invLogisticAssociatedHTDensityReal ξ u x y) =
        ∫⁻ x in A ∩ Set.Iic u, ∫⁻ y in Set.univ,
          ENNReal.ofReal (ProbabilityTheory.invLogisticLaplaceDensityReal ξ x y) :=
      setLIntegral_congr_fun (hA.inter measurableSet_Iic) fun x hx ↦ lintegral_congr fun y ↦ by
        rw [invLogisticAssociatedHTDensityReal_of_le (Set.mem_Iic.mp hx.2)]
    have hpre : (Prod.fst : ℝ × ℝ → ℝ) ⁻¹' (A ∩ Set.Iic u) = (A ∩ Set.Iic u) ×ˢ Set.univ := by
      ext ⟨x, y⟩; simp
    rw [hcongr, ← invLogisticLaplaceMeasure_prod_apply ξ (hA.inter measurableSet_Iic)
      MeasurableSet.univ, ← hpre, ← Measure.map_apply measurable_fst (hA.inter measurableSet_Iic),
      ← Measure.fst, ProbabilityTheory.invLogisticLaplaceMeasure_fst hξ0 hξ1]
  have hpart2 : (invLogisticAssociatedHTMeasure ξ u) ((A ∩ Set.Ioi u) ×ˢ Set.univ) =
      (laplaceMeasure 0 1) (A ∩ Set.Ioi u) := by
    rw [invLogisticAssociatedHTMeasure_prod_apply ξ u
      (hA.inter measurableSet_Ioi) MeasurableSet.univ]
    have hcongr :
        ∫⁻ x in A ∩ Set.Ioi u, ∫⁻ y in Set.univ,
          ENNReal.ofReal (invLogisticAssociatedHTDensityReal ξ u x y) =
        ∫⁻ x in A ∩ Set.Ioi u, ENNReal.ofReal (laplacePDFReal 0 1 x) := by
      refine setLIntegral_congr_fun (hA.inter measurableSet_Ioi) fun x hx ↦ ?_
      have hux : u < x := Set.mem_Ioi.mp hx.2
      have hinner_eq :
          ∫⁻ y in Set.univ, ENNReal.ofReal (invLogisticAssociatedHTDensityReal ξ u x y) =
            ∫⁻ y, ENNReal.ofReal (laplacePDFReal 0 1 x *
              weibullPDFReal (1 / ξ) (x ^ (1 - ξ) / ξ ^ ξ) y) := by
        rw [setLIntegral_univ]; exact lintegral_congr fun y ↦ by
          rw [invLogisticAssociatedHTDensityReal_of_gt hux]
      rw [hinner_eq,
        ← ofReal_integral_eq_lintegral_ofReal ((integrable_weibullPDFReal _ _).const_mul _)
          (Eventually.of_forall fun y ↦
            mul_nonneg (laplacePDFReal_nonneg 0 1 x) (weibullPDFReal_nonneg _ _ y)),
        integral_const_mul, integral_weibullPDFReal (one_div_pos.mpr hξ0)
          (div_pos (Real.rpow_pos_of_pos (lt_trans hu hux) _) (Real.rpow_pos_of_pos hξ0 _)),
        mul_one]
    rw [hcongr, laplaceMeasure_eq_withDensity, withDensity_apply _ (hA.inter measurableSet_Ioi)]
    exact setLIntegral_congr_fun (hA.inter measurableSet_Ioi) fun x _ ↦
      (laplacePDF_eq_ofReal 0 1 x).symm
  rw [Measure.fst, Measure.map_apply measurable_fst hA, ← Set.prod_univ, hprod_split,
    measure_union hprod_disj ((hA.inter measurableSet_Ioi).prod MeasurableSet.univ),
    hpart1, hpart2, ← measure_union hdisj (hA.inter measurableSet_Ioi), ← hsplit]

/-- For `ξ ∈ (0, 1]` and `u > 0`, `invLogisticAssociatedHTMeasure ξ u` is a probability measure
on `ℝ × ℝ`. -/
theorem isProbabilityMeasure_invLogisticAssociatedHTMeasure {ξ u : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1)
    (hu : 0 < u) : IsProbabilityMeasure (invLogisticAssociatedHTMeasure ξ u) := by
  have : IsProbabilityMeasure (laplaceMeasure 0 1) :=
    isProbabilityMeasure_laplaceMeasure zero_lt_one 0
  refine ⟨?_⟩
  have h1 : (invLogisticAssociatedHTMeasure ξ u).fst Set.univ = 1 := by
    rw [invLogisticAssociatedHTMeasure_fst hξ0 hξ1 hu]; exact measure_univ
  rwa [Measure.fst, Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ] at h1

private lemma integrableOn_weibullTail_mul_laplace {ξ : ℝ} (hξ0 : 0 < ξ) (y : ℝ) (s : Set ℝ) :
    IntegrableOn (fun x ↦ weibullTailSurvival ξ (1 / ξ) ((y - 0 * x) / x ^ (1 - ξ)) *
      laplacePDFReal 0 1 x) s :=
  (integrable_laplacePDFReal (b := 1) 0).integrableOn.bdd_mul
    ((measurable_weibullTailSurvival ξ (1 / ξ)).comp (by fun_prop)).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (weibullTailSurvival_nonneg _ _ _)]
      exact weibullTailSurvival_le_one hξ0.le _)

private lemma weibullTail_mul_laplace_eq_exp {ξ x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    weibullTailSurvival ξ (1 / ξ) ((y - 0 * x) / x ^ (1 - ξ)) * laplacePDFReal 0 1 x =
      (1 / 2) * Real.exp (-(ξ * (y / x ^ (1 - ξ)) ^ (1 / ξ) + x)) := by
  have hz : 0 < (y - 0 * x) / x ^ (1 - ξ) := by
    rw [zero_mul, sub_zero]; exact div_pos hy (Real.rpow_pos_of_pos hx _)
  rw [weibullTailSurvival_of_pos hz, zero_mul, sub_zero,
    laplacePDFReal_of_pos zero_lt_one, sub_zero, div_one, abs_of_pos hx]
  have hhalf : (2 * (1 : ℝ))⁻¹ = 1 / 2 := by norm_num
  rw [hhalf, mul_left_comm, ← Real.exp_add]; congr 2; ring

/-- Exact Heffernan--Tawn conditional survival formula above threshold `u > 0` for
`invLogisticAssociatedHTMeasure ξ u` with parameters `(α, β, γ, δ) = (0, 1 - ξ, ξ, 1 / ξ)`:
for every measurable `s ⊆ Set.Ioi u` and `y : ℝ`,
`(invLogisticAssociatedHTMeasure ξ u).real (s ×ˢ Set.Ioi y) =
  ∫ x in s, weibullTailSurvival ξ (1 / ξ) ((y - 0 * x) / x ^ (1 - ξ)) * laplacePDFReal 0 1 x`. -/
theorem invLogisticAssociatedHTMeasure_cond_Ioi {ξ u : ℝ} (hξ0 : 0 < ξ) (hu : 0 < u)
    {s : Set ℝ} (hs : MeasurableSet s) (hsu : s ⊆ Set.Ioi u) (y : ℝ) :
    (invLogisticAssociatedHTMeasure ξ u).real (s ×ˢ Set.Ioi y) =
      ∫ x in s, weibullTailSurvival ξ (1 / ξ) ((y - 0 * x) / x ^ (1 - ξ)) *
        laplacePDFReal 0 1 x := by
  rw [measureReal_def, invLogisticAssociatedHTMeasure_prod_apply ξ u hs measurableSet_Ioi]
  have hinner : ∀ x ∈ s,
      ∫⁻ t in Set.Ioi y, ENNReal.ofReal (invLogisticAssociatedHTDensityReal ξ u x t) =
        ENNReal.ofReal (weibullTailSurvival ξ (1 / ξ) ((y - 0 * x) / x ^ (1 - ξ)) *
          laplacePDFReal 0 1 x) := fun x hx ↦ by
    have hux : u < x := Set.mem_Ioi.mp (hsu hx)
    have hcongr : ∫⁻ t in Set.Ioi y, ENNReal.ofReal (invLogisticAssociatedHTDensityReal ξ u x t) =
        ∫⁻ t in Set.Ioi y, ENNReal.ofReal (laplacePDFReal 0 1 x *
          weibullPDFReal (1 / ξ) (x ^ (1 - ξ) / ξ ^ ξ) t) :=
      setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
        rw [invLogisticAssociatedHTDensityReal_of_gt hux]
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal
        ((integrable_weibullPDFReal _ _).const_mul _).integrableOn
        (Eventually.of_forall fun t ↦
          mul_nonneg (laplacePDFReal_nonneg 0 1 x) (weibullPDFReal_nonneg _ _ t)),
      integral_const_mul, integral_weibullPDFReal_ht_Ioi hξ0 (lt_trans hu hux) y,
      zero_mul, sub_zero, mul_comm]
  rw [setLIntegral_congr_fun hs hinner,
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_weibullTail_mul_laplace hξ0 y s)
      (Eventually.of_forall fun x ↦ mul_nonneg (weibullTailSurvival_nonneg _ _ _)
        (laplacePDFReal_nonneg 0 1 x)),
    ENNReal.toReal_ofReal (setIntegral_nonneg hs fun x _ ↦
      mul_nonneg (weibullTailSurvival_nonneg _ _ _) (laplacePDFReal_nonneg 0 1 x))]

private lemma invLogisticAssociatedHTMeasure_snd_real_Ioi_split {ξ u : ℝ} (hξ0 : 0 < ξ)
    (hξ1 : ξ ≤ 1) (hu : 0 < u) {y : ℝ} (hy : 0 ≤ y) :
    (invLogisticAssociatedHTMeasure ξ u).snd.real (Set.Ioi y) =
      (Real.exp (-y) / 2 - ProbabilityTheory.invLogisticLaplaceJointSurvival ξ u y) +
        (invLogisticAssociatedHTMeasure ξ u).real (Set.Ioi u ×ˢ Set.Ioi y) := by
  let _ : IsProbabilityMeasure (invLogisticAssociatedHTMeasure ξ u) :=
    isProbabilityMeasure_invLogisticAssociatedHTMeasure hξ0 hξ1 hu
  let _ : IsProbabilityMeasure (ProbabilityTheory.invLogisticLaplaceMeasure ξ) :=
    ProbabilityTheory.isProbabilityMeasure_invLogisticLaplaceMeasure hξ0 hξ1
  let _ : IsProbabilityMeasure (laplaceMeasure 0 1) :=
    isProbabilityMeasure_laplaceMeasure zero_lt_one 0
  have huniv_y : (Set.univ : Set ℝ) ×ˢ Set.Ioi y =
      (Set.Iic u ×ˢ Set.Ioi y) ∪ (Set.Ioi u ×ˢ Set.Ioi y) := by
    ext ⟨a, b⟩; simp only [mem_prod, mem_univ, true_and, mem_union, mem_Iic, mem_Ioi]
    exact ⟨fun hb ↦ if hau : a ≤ u then Or.inl ⟨hau, hb⟩ else Or.inr ⟨not_le.mp hau, hb⟩,
      fun h ↦ h.elim (fun p ↦ p.2) (fun p ↦ p.2)⟩
  have hdisj_y : Disjoint (Set.Iic u ×ˢ Set.Ioi y) (Set.Ioi u ×ˢ Set.Ioi y) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1.1 h2.1
  have hpre_snd : (Prod.snd : ℝ × ℝ → ℝ) ⁻¹' Set.Ioi y = Set.univ ×ˢ Set.Ioi y := by
    ext ⟨a, b⟩; simp
  have hsplit_meas : ∀ (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ],
      μ.real (Set.univ ×ˢ Set.Ioi y) =
        μ.real (Set.Iic u ×ˢ Set.Ioi y) + μ.real (Set.Ioi u ×ˢ Set.Ioi y) := fun μ _ ↦ by
    rw [measureReal_def, huniv_y,
      measure_union hdisj_y (measurableSet_Ioi.prod measurableSet_Ioi),
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      ← measureReal_def, ← measureReal_def]
  have hiic_eq : (invLogisticAssociatedHTMeasure ξ u).real (Set.Iic u ×ˢ Set.Ioi y) =
      (ProbabilityTheory.invLogisticLaplaceMeasure ξ).real (Set.Iic u ×ˢ Set.Ioi y) := by
    have hcongr :
        ∫⁻ x in Set.Iic u, ∫⁻ t in Set.Ioi y,
          ENNReal.ofReal (invLogisticAssociatedHTDensityReal ξ u x t) =
        ∫⁻ x in Set.Iic u, ∫⁻ t in Set.Ioi y,
          ENNReal.ofReal (ProbabilityTheory.invLogisticLaplaceDensityReal ξ x t) :=
      setLIntegral_congr_fun measurableSet_Iic fun x hx ↦
        setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
          rw [invLogisticAssociatedHTDensityReal_of_le (Set.mem_Iic.mp hx)]
    rw [measureReal_def, invLogisticAssociatedHTMeasure_prod_apply ξ u measurableSet_Iic
      measurableSet_Ioi, hcongr,
      ← invLogisticLaplaceMeasure_prod_apply ξ measurableSet_Iic measurableSet_Ioi, measureReal_def]
  have hinv_univ : (ProbabilityTheory.invLogisticLaplaceMeasure ξ).real (Set.univ ×ˢ Set.Ioi y) =
      Real.exp (-y) / 2 := by
    rw [measureReal_def, ← hpre_snd, ← Measure.snd_apply measurableSet_Ioi,
      ProbabilityTheory.invLogisticLaplaceMeasure_snd hξ0 hξ1, ← measureReal_def,
      measureReal_Ioi_laplaceMeasure zero_lt_one hy]
    simp
  have h1 := hsplit_meas (ProbabilityTheory.invLogisticLaplaceMeasure ξ)
  rw [hinv_univ,
    ProbabilityTheory.invLogisticLaplaceMeasure_measureReal_Ioi_prod_Ioi hξ0 hξ1 u y] at h1
  rw [measureReal_def, Measure.snd_apply measurableSet_Ioi, hpre_snd, ← measureReal_def,
    hsplit_meas (invLogisticAssociatedHTMeasure ξ u), hiic_eq]
  linarith

private lemma young_weibull_exponent_bound {ξ x y : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1)
    (hx : 0 < x) (hy : 0 < y) :
    y ≤ ξ * (y / x ^ (1 - ξ)) ^ (1 / ξ) + x := by
  rcases hξ1.eq_or_lt with rfl | hξ_lt
  · simp only [sub_self, Real.rpow_zero, div_one, div_self one_ne_zero, Real.rpow_one, one_mul]
    linarith
  · have h1mξ : 0 < 1 - ξ := sub_pos.mpr hξ_lt
    set a := (y / x ^ (1 - ξ)) ^ (1 / ξ)
    set b := x / (1 - ξ)
    have hbase_nonneg : 0 ≤ y / x ^ (1 - ξ) := div_nonneg hy.le (Real.rpow_nonneg hx.le _)
    have hgm := Real.geom_mean_le_arith_mean2_weighted hξ0.le h1mξ.le (p₁ := a) (p₂ := b)
      (Real.rpow_nonneg hbase_nonneg _) (div_nonneg hx.le h1mξ.le) (by ring : ξ + (1 - ξ) = 1)
    have ha_pow : a ^ ξ = y / x ^ (1 - ξ) := by
      dsimp only [a]; rw [← Real.rpow_mul hbase_nonneg, one_div_mul_cancel hξ0.ne', Real.rpow_one]
    have hprod_eq : a ^ ξ * b ^ (1 - ξ) = y * ((1 - ξ) ^ (1 - ξ))⁻¹ := by
      rw [ha_pow, Real.div_rpow (z := 1 - ξ) hx.le h1mξ.le]
      field_simp [(Real.rpow_pos_of_pos hx (1 - ξ)).ne']
    have hinv_ge : 1 ≤ ((1 - ξ) ^ (1 - ξ))⁻¹ :=
      (one_le_inv₀ (Real.rpow_pos_of_pos h1mξ _)).mpr
        (Real.rpow_le_one h1mξ.le (by linarith) h1mξ.le)
    have harith_eq : ξ * a + (1 - ξ) * b = ξ * (y / x ^ (1 - ξ)) ^ (1 / ξ) + x := by
      dsimp only [a, b]; field_simp [h1mξ.ne']
    calc
      y = y * 1 := (mul_one y).symm
      _ ≤ y * ((1 - ξ) ^ (1 - ξ))⁻¹ := mul_le_mul_of_nonneg_left hinv_ge hy.le
      _ = a ^ ξ * b ^ (1 - ξ) := hprod_eq.symm
      _ ≤ ξ * a + (1 - ξ) * b := hgm
      _ = ξ * (y / x ^ (1 - ξ)) ^ (1 / ξ) + x := harith_eq

private lemma tendsto_quantile_one_sub_exp_div_of_tendsto_log_Ioi (ν : Measure ℝ)
    [IsProbabilityMeasure ν]
    (hlog : Tendsto (fun y : ℝ ↦ Real.log (ν.real (Set.Ioi y)) / (-y)) atTop (𝓝 1)) :
    Tendsto (fun w : ℝ ↦ ν.quantile (1 - Real.exp (-w)) / w) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop] at hlog ⊢
  intro ε hε
  set δ := min (ε / 2) (1 / 2)
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt_one : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  obtain ⟨Y₀, hY₀⟩ := hlog (δ / 2) (by positivity)
  set Y₁ := max Y₀ 1
  have hY₁_pos : 0 < Y₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨max (Y₁ / (1 - δ)) 1, fun w hw ↦ ?_⟩
  have hw_pos : 0 < w := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hw)
  have hp_pos : 0 < 1 - Real.exp (-w) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hp_lt : 1 - Real.exp (-w) < 1 := sub_lt_self 1 (Real.exp_pos (-w))
  set y₁ := (1 - δ) * w
  set y₂ := (1 + δ) * w
  have hy₁_ge : Y₁ ≤ y₁ := by
    dsimp only [y₁]
    linarith [(div_le_iff₀ (sub_pos.mpr hδ_lt_one)).mp (le_trans (le_max_left _ _) hw)]
  have hy₁_pos : 0 < y₁ := lt_of_lt_of_le hY₁_pos hy₁_ge
  have hy₂_ge : Y₁ ≤ y₂ := le_trans hy₁_ge (by nlinarith)
  have hy₂_pos : 0 < y₂ := lt_of_lt_of_le hY₁_pos hy₂_ge
  have hq_gt : y₁ < ν.quantile (1 - Real.exp (-w)) := by
    have hdist₁ := hY₀ y₁ (le_trans (le_max_left _ _) hy₁_ge)
    rw [Real.dist_eq, abs_lt] at hdist₁
    have hsurv₁_pos : 0 < ν.real (Set.Ioi y₁) := by
      by_contra h0
      have heq0 : ν.real (Set.Ioi y₁) = 0 := le_antisymm (not_lt.mp h0) measureReal_nonneg
      rw [heq0, Real.log_zero, zero_div] at hdist₁; linarith [hdist₁.1]
    have hlt1 : Real.log (ν.real (Set.Ioi y₁)) / (-y₁) < 1 + δ / 2 := by linarith [hdist₁.2]
    have hmul := (div_lt_iff_of_neg (neg_lt_zero.mpr hy₁_pos)).mp hlt1
    have hexp_lt : -w < -(1 + δ / 2) * y₁ := by dsimp only [y₁]; nlinarith [sq_nonneg δ]
    have hsurv₁_gt : Real.exp (-w) < ν.real (Set.Ioi y₁) :=
      (Real.exp_lt_exp.mpr hexp_lt).trans ((Real.lt_log_iff_exp_lt hsurv₁_pos).mp (by nlinarith))
    have hcdf₁_lt : ProbabilityTheory.cdf ν y₁ < 1 - Real.exp (-w) := by
      have := Measure.measureReal_Ioi_eq_one_sub_cdf ν y₁; linarith
    by_contra hle; have := ProbabilityTheory.monotone_cdf ν (not_lt.mp hle)
    linarith [Measure.le_cdf_quantile ν hp_lt]
  have hq_le : ν.quantile (1 - Real.exp (-w)) ≤ y₂ := by
    have hdist₂ := hY₀ y₂ (le_trans (le_max_left _ _) hy₂_ge)
    rw [Real.dist_eq, abs_lt] at hdist₂
    have hsurv₂_lt : ν.real (Set.Ioi y₂) < Real.exp (-w) := by
      by_cases h0 : ν.real (Set.Ioi y₂) = 0
      · rw [h0]; exact Real.exp_pos (-w)
      · have hsurv₂_pos : 0 < ν.real (Set.Ioi y₂) :=
          lt_of_le_of_ne measureReal_nonneg (Ne.symm h0)
        have hgt2 : 1 - δ / 2 < Real.log (ν.real (Set.Ioi y₂)) / (-y₂) := by linarith [hdist₂.1]
        have hmul := (lt_div_iff_of_neg (neg_lt_zero.mpr hy₂_pos)).mp hgt2
        have hexp_gt : -(1 - δ / 2) * y₂ < -w := by dsimp only [y₂]; nlinarith [sq_nonneg δ]
        exact ((Real.log_lt_iff_lt_exp hsurv₂_pos).mp (by nlinarith)).trans
          (Real.exp_lt_exp.mpr hexp_gt)
    have hcdf₂_ge : 1 - Real.exp (-w) ≤ ProbabilityTheory.cdf ν y₂ := by
      have := Measure.measureReal_Ioi_eq_one_sub_cdf ν y₂; linarith
    exact (Measure.quantile_le_iff ν hp_pos hp_lt).mpr hcdf₂_ge
  rw [Real.dist_eq, abs_lt]
  have hdiv_gt := (lt_div_iff₀ hw_pos).mpr hq_gt
  have hdiv_le := (div_le_iff₀ hw_pos).mpr hq_le
  have hδ_le : δ ≤ ε / 2 := min_le_left _ _
  exact ⟨by linarith, by linarith⟩

private lemma tendsto_log_add_div_atTop (c : ℝ) :
    Tendsto (fun y : ℝ ↦ Real.log (y + c) / y) atTop (𝓝 0) := by
  have hbase : Tendsto (fun y : ℝ ↦ Real.log y / y) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h1 := hbase.comp (tendsto_atTop_add_const_right atTop c tendsto_id)
  have h2 : Tendsto (fun y : ℝ ↦ (y + c) / y) atTop (𝓝 1) := by
    have hrew : (fun y : ℝ ↦ (y + c) / y) =ᶠ[atTop] fun y : ℝ ↦ 1 + c * y⁻¹ := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy; field_simp [hy.ne']
    rw [tendsto_congr' hrew]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := c)).mul tendsto_inv_atTop_zero)
  have hmul := h1.mul h2; rw [zero_mul] at hmul; refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop (max 0 (-c))] with y hy
  have hy_pos : 0 < y := lt_of_le_of_lt (le_max_left _ _) hy
  have hyc_ne : y + c ≠ 0 := by linarith [lt_of_le_of_lt (le_max_right _ _) hy]
  dsimp only [Function.comp_apply, id_eq]; field_simp [hy_pos.ne', hyc_ne]

private lemma tendsto_log_div_neg_of_sandwich {f lo hi : ℝ → ℝ} {L : ℝ}
    (hpos : ∀ᶠ t : ℝ in atTop, 0 < f t)
    (hlo : ∀ᶠ t : ℝ in atTop, lo t * (-t) ≤ Real.log (f t))
    (hhi : ∀ᶠ t : ℝ in atTop, Real.log (f t) ≤ hi t * (-t))
    (hlo_lim : Tendsto lo atTop (𝓝 L)) (hhi_lim : Tendsto hi atTop (𝓝 L)) :
    Tendsto (fun t : ℝ ↦ Real.log (f t) / (-t)) atTop (𝓝 L) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hhi_lim hlo_lim ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ), hpos, hhi] with t ht _ h
    exact (le_div_iff_of_neg (neg_lt_zero.mpr ht)).mpr h
  · filter_upwards [eventually_gt_atTop (0 : ℝ), hpos, hlo] with t ht _ h
    exact (div_le_iff_of_neg (neg_lt_zero.mpr ht)).mpr h

/-- Standard exponential upper tail of the second marginal `Y_HT` of
`invLogisticAssociatedHTMeasure ξ u`: both `-log P(Y_HT > y) / y → 1` as `y → ∞` and
`Q_{Y_HT}(1 - exp(-w)) / w → 1` as `w → ∞`. -/
theorem invLogisticAssociatedHTMeasure_snd_tail_asymp {ξ u : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1)
    (hu : 0 < u) :
    Tendsto (fun y : ℝ ↦
        Real.log ((invLogisticAssociatedHTMeasure ξ u).snd.real (Set.Ioi y)) / (-y))
      atTop (𝓝 1) ∧
    Tendsto (fun w : ℝ ↦
        (invLogisticAssociatedHTMeasure ξ u).snd.quantile (1 - Real.exp (-w)) / w)
      atTop (𝓝 1) := by
  let _ : IsProbabilityMeasure (invLogisticAssociatedHTMeasure ξ u) :=
    isProbabilityMeasure_invLogisticAssociatedHTMeasure hξ0 hξ1 hu
  set tu := ProbabilityTheory.laplaceExpTransform u
  have htu_pos : 0 < tu := ProbabilityTheory.laplaceExpTransform_pos u
  set c₀ := ξ * (2 : ℝ) ^ (ξ - 1) * tu ^ (1 / ξ)
  have hc₀_pos : 0 < c₀ := by positivity
  set c₁ := (1 / 2) * (c₀ / (1 + ξ * tu ^ (1 / ξ)))
  have hc₁_pos : 0 < c₁ := by positivity
  have hbounds : ∀ᶠ y : ℝ in atTop,
      c₁ * (Real.log 2 + y) ^ (1 - 1 / ξ) * Real.exp (-y) ≤
        (invLogisticAssociatedHTMeasure ξ u).snd.real (Set.Ioi y) ∧
      (invLogisticAssociatedHTMeasure ξ u).snd.real (Set.Ioi y) ≤ (y + 1) * Real.exp (-y) := by
    filter_upwards [eventually_gt_atTop (max u 1)] with y hy
    have hy_gt_u : u < y := lt_of_le_of_lt (le_max_left _ _) hy
    have hy_gt_one : 1 < y := lt_of_le_of_lt (le_max_right _ _) hy
    have hy_pos : 0 < y := lt_trans zero_lt_one hy_gt_one
    rw [invLogisticAssociatedHTMeasure_snd_real_Ioi_split hξ0 hξ1 hu hy_pos.le]
    set ty := Real.log 2 + y
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hty_gt_one : 1 < ty := by linarith
    have hty_pos : 0 < ty := lt_trans zero_lt_one hty_gt_one
    have htu_le_ty : tu ≤ ty := by
      dsimp only [tu, ty]; rw [ProbabilityTheory.laplaceExpTransform_of_nonneg hu.le]; linarith
    set a := ty ^ (1 / ξ); set b := tu ^ (1 / ξ)
    have ha_pos : 0 < a := Real.rpow_pos_of_pos hty_pos _
    have hb_pos : 0 < b := Real.rpow_pos_of_pos htu_pos _
    have hb_le_a : b ≤ a := Real.rpow_le_rpow htu_pos.le htu_le_ty (one_div_nonneg.mpr hξ0.le)
    set Δ := (a + b) ^ ξ - ty
    have hΔ_bounds : c₀ * ty ^ (1 - 1 / ξ) ≤ Δ ∧ Δ ≤ ξ * b := by
      have hback : a ^ ξ = ty := by
        dsimp only [a]; rw [← Real.rpow_mul hty_pos.le, one_div_mul_cancel hξ0.ne', Real.rpow_one]
      have hderiv : ∀ t ∈ Set.Icc a (a + b),
          HasDerivAt (fun s : ℝ ↦ s ^ ξ) (ξ * t ^ (ξ - 1)) t := fun t ht ↦ by
        simpa using (hasDerivAt_id t).rpow_const (p := ξ) (Or.inl (lt_of_lt_of_le ha_pos ht.1).ne')
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ ↦ s ^ ξ)
        (fun s ↦ ξ * s ^ (ξ - 1)) (by linarith : a < a + b)
        (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ hderiv t (Set.Ioo_subset_Icc_self ht))
      have hΔ_eq : Δ = ξ * c ^ (ξ - 1) * b := by
        dsimp only [Δ]; rw [← hback]
        linarith [(div_eq_iff (by linarith : (a + b) - a ≠ 0)).mp hc_eq.symm]
      have hc_ge : (2 * a) ^ (ξ - 1) ≤ c ^ (ξ - 1) :=
        Real.rpow_le_rpow_of_nonpos (lt_trans ha_pos hc_mem.1) (by linarith [hc_mem.2])
          (sub_nonpos.mpr hξ1)
      have hc_le : c ^ (ξ - 1) ≤ a ^ (ξ - 1) :=
        Real.rpow_le_rpow_of_nonpos ha_pos hc_mem.1.le (sub_nonpos.mpr hξ1)
      have h2a_eq : (2 * a) ^ (ξ - 1) = (2 : ℝ) ^ (ξ - 1) * ty ^ (1 - 1 / ξ) := by
        rw [Real.mul_rpow zero_le_two ha_pos.le]; congr 1; dsimp only [a]
        rw [← Real.rpow_mul hty_pos.le]; congr 1; field_simp [hξ0.ne']
      have ha_eq : a ^ (ξ - 1) = ty ^ (1 - 1 / ξ) := by
        dsimp only [a]; rw [← Real.rpow_mul hty_pos.le]; congr 1; field_simp [hξ0.ne']
      have hty_pow_le : ty ^ (1 - 1 / ξ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hty_gt_one.le
        (by rw [sub_nonpos, one_le_div hξ0]; exact hξ1)
      have hξb_nonneg : 0 ≤ ξ * b := by positivity
      refine ⟨?_, by nlinarith⟩
      have h0 : c₀ * ty ^ (1 - 1 / ξ) = ξ * ((2 * a) ^ (ξ - 1)) * b := by
        rw [h2a_eq]; dsimp only [c₀, b]; ring
      nlinarith
    have hΔ_pos : 0 < Δ := lt_of_lt_of_le
      (mul_pos hc₀_pos (Real.rpow_pos_of_pos hty_pos _)) hΔ_bounds.1
    have h1mexp : c₁ / (1 / 2) * ty ^ (1 - 1 / ξ) ≤ 1 - Real.exp (-Δ) := by
      have hexp_le : Real.exp (-Δ) ≤ (1 + Δ)⁻¹ := by
        rw [Real.exp_neg]; exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp Δ])
      have h1m_ge : Δ / (1 + Δ) ≤ 1 - Real.exp (-Δ) := by
        have hdiv_eq : Δ / (1 + Δ) = 1 - (1 + Δ)⁻¹ := by
          field_simp [(by linarith : 1 + Δ ≠ 0)]; ring
        linarith
      have hden_le : 1 + Δ ≤ 1 + ξ * tu ^ (1 / ξ) := by
        dsimp only [b] at hΔ_bounds; linarith [hΔ_bounds.2]
      dsimp only [c₁]
      have hc_simp : ((1 / 2) * (c₀ / (1 + ξ * tu ^ (1 / ξ)))) / (1 / 2) =
          c₀ / (1 + ξ * tu ^ (1 / ξ)) := by ring
      rw [hc_simp]
      exact (le_trans (by
        have h1 : c₀ / (1 + ξ * tu ^ (1 / ξ)) * ty ^ (1 - 1 / ξ) =
            (c₀ * ty ^ (1 - 1 / ξ)) / (1 + ξ * tu ^ (1 / ξ)) := by ring
        rw [h1]; exact div_le_div_of_nonneg_right hΔ_bounds.1 (by positivity))
        (div_le_div_of_nonneg_left hΔ_pos.le (by linarith) hden_le)).trans h1m_ge
    have hsurv_eq : ProbabilityTheory.invLogisticLaplaceJointSurvival ξ u y =
        (Real.exp (-y) / 2) * Real.exp (-Δ) := by
      rw [ProbabilityTheory.invLogisticLaplaceJointSurvival_def,
        ProbabilityTheory.laplaceExpTransform_of_nonneg hy_pos.le]; dsimp only [Δ, a, b, tu, ty]
      have hexp_split :
          -((ProbabilityTheory.laplaceExpTransform u ^ (1 / ξ) +
              (Real.log 2 + y) ^ (1 / ξ)) ^ ξ) =
            (-Real.log 2 + -y) +
              (-((ProbabilityTheory.laplaceExpTransform u ^ (1 / ξ) +
                (Real.log 2 + y) ^ (1 / ξ)) ^ ξ - (Real.log 2 + y))) := by ring
      rw [hexp_split, Real.exp_add, Real.exp_add, Real.exp_neg (Real.log 2),
        Real.exp_log two_pos]; ring
    have hdiff_lb : c₁ * ty ^ (1 - 1 / ξ) * Real.exp (-y) ≤
        Real.exp (-y) / 2 - ProbabilityTheory.invLogisticLaplaceJointSurvival ξ u y := by
      have h1 : c₁ * ty ^ (1 - 1 / ξ) * Real.exp (-y) =
          (Real.exp (-y) / 2) * (c₁ / (1 / 2) * ty ^ (1 - 1 / ξ)) := by ring
      have h2 := mul_le_mul_of_nonneg_left h1mexp (by positivity : 0 ≤ Real.exp (-y) / 2)
      rw [hsurv_eq] at *; linarith
    have hpart2_ub : (invLogisticAssociatedHTMeasure ξ u).real (Set.Ioi u ×ˢ Set.Ioi y) ≤
        (y + 1 / 2) * Real.exp (-y) := by
      rw [invLogisticAssociatedHTMeasure_cond_Ioi hξ0 hu measurableSet_Ioi le_rfl y]
      have hunion_u : Set.Ioi u = Set.Ioc u (2 * y) ∪ Set.Ioi (2 * y) :=
        (Set.Ioc_union_Ioi_eq_Ioi (by linarith)).symm
      have hint_u := integrableOn_weibullTail_mul_laplace hξ0 y (Set.Ioi u)
      rw [hunion_u, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint_u.mono_set Set.Ioc_subset_Ioi_self)
        (hint_u.mono_set (Set.Ioi_subset_Ioi (by linarith)))]
      have hioc_ub : ∫ x in Set.Ioc u (2 * y),
          weibullTailSurvival ξ (1 / ξ) ((y - 0 * x) / x ^ (1 - ξ)) * laplacePDFReal 0 1 x ≤
          y * Real.exp (-y) := by
        have hpt : ∀ x ∈ Set.Ioc u (2 * y),
            weibullTailSurvival ξ (1 / ξ) ((y - 0 * x) / x ^ (1 - ξ)) * laplacePDFReal 0 1 x ≤
              (1 / 2) * Real.exp (-y) := fun x hx ↦ by
          have hx_pos := lt_trans hu hx.1
          rw [weibullTail_mul_laplace_eq_exp hx_pos hy_pos]
          have hyoung := young_weibull_exponent_bound hξ0 hξ1 hx_pos hy_pos
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
        calc
          ∫ x in Set.Ioc u (2 * y),
              weibullTailSurvival ξ (1 / ξ) ((y - 0 * x) / x ^ (1 - ξ)) * laplacePDFReal 0 1 x
            ≤ ∫ _ in Set.Ioc u (2 * y), (1 / 2) * Real.exp (-y) :=
              setIntegral_mono_on (hint_u.mono_set Set.Ioc_subset_Ioi_self)
                (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc hpt
          _ = (volume.real (Set.Ioc u (2 * y))) * ((1 / 2) * Real.exp (-y)) := by simp
          _ ≤ (2 * y) * ((1 / 2) * Real.exp (-y)) := by
              rw [Real.volume_real_Ioc_of_le (by linarith)]
              exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = y * Real.exp (-y) := by ring
      have hioi_ub : ∫ x in Set.Ioi (2 * y),
          weibullTailSurvival ξ (1 / ξ) ((y - 0 * x) / x ^ (1 - ξ)) * laplacePDFReal 0 1 x ≤
          (1 / 2) * Real.exp (-y) := by
        have hmono : ∫ x in Set.Ioi (2 * y),
            weibullTailSurvival ξ (1 / ξ) ((y - 0 * x) / x ^ (1 - ξ)) * laplacePDFReal 0 1 x ≤
            ∫ x in Set.Ioi (2 * y), laplacePDFReal 0 1 x :=
          setIntegral_mono_on (hint_u.mono_set (Set.Ioi_subset_Ioi (by linarith)))
            integrableOn_laplacePDFReal_Ioi measurableSet_Ioi fun x _ ↦
            mul_le_of_le_one_left (laplacePDFReal_nonneg 0 1 x)
              (weibullTailSurvival_le_one hξ0.le _)
        rw [integral_laplacePDFReal_Ioi zero_lt_one (by linarith)] at hmono
        have hexp_le : Real.exp (-(2 * y)) ≤ Real.exp (-y) := Real.exp_le_exp.mpr (by linarith)
        simp only [sub_zero, div_one] at hmono; linarith
      linarith
    refine ⟨?_, ?_⟩
    · have := measureReal_nonneg (μ := invLogisticAssociatedHTMeasure ξ u)
        (s := Set.Ioi u ×ˢ Set.Ioi y)
      dsimp only [ty] at hdiff_lb; linarith
    · have := ProbabilityTheory.invLogisticLaplaceJointSurvival_pos ξ u y; linarith
  have hlog_lim : Tendsto (fun y : ℝ ↦
      Real.log ((invLogisticAssociatedHTMeasure ξ u).snd.real (Set.Ioi y)) / (-y))
      atTop (𝓝 1) := by
    have hlo_lim : Tendsto (fun y : ℝ ↦ 1 - Real.log (y + 1) / y) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_log_add_div_atTop 1)
    have hhi_lim : Tendsto (fun y : ℝ ↦
        1 - (Real.log c₁ + (1 - 1 / ξ) * Real.log (Real.log 2 + y)) / y) atTop (𝓝 1) := by
      have hlog_div : Tendsto (fun y : ℝ ↦ Real.log (Real.log 2 + y) / y) atTop (𝓝 0) :=
        (tendsto_log_add_div_atTop (Real.log 2)).congr fun y ↦ by rw [add_comm]
      have hnum : Tendsto (fun y : ℝ ↦
          Real.log c₁ / y + (1 - 1 / ξ) * (Real.log (Real.log 2 + y) / y)) atTop (𝓝 0) := by
        simpa using ((tendsto_const_nhds (x := Real.log c₁)).div_atTop tendsto_id).add
          ((tendsto_const_nhds (x := 1 - 1 / ξ)).mul hlog_div)
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hnum.congr fun y ↦ by ring)
    have hsnd_pos : ∀ᶠ y : ℝ in atTop,
        0 < (invLogisticAssociatedHTMeasure ξ u).snd.real (Set.Ioi y) := by
      filter_upwards [eventually_gt_atTop (1 : ℝ), hbounds] with y _ hb
      have hty_pos : 0 < Real.log 2 + y := by linarith [Real.log_pos one_lt_two]
      exact lt_of_lt_of_le
        (mul_pos (mul_pos hc₁_pos (Real.rpow_pos_of_pos hty_pos _)) (Real.exp_pos _)) hb.1
    refine tendsto_log_div_neg_of_sandwich hsnd_pos ?_ ?_ hhi_lim hlo_lim
    · filter_upwards [eventually_gt_atTop (1 : ℝ), hbounds] with y hy hb
      have hty_pos : 0 < Real.log 2 + y := by linarith [Real.log_pos one_lt_two]
      have h1_eq : (1 - (Real.log c₁ + (1 - 1 / ξ) * Real.log (Real.log 2 + y)) / y) * (-y) =
          Real.log c₁ + (1 - 1 / ξ) * Real.log (Real.log 2 + y) - y := by
        field_simp [(lt_trans zero_lt_one hy).ne']; ring
      have hlog_eq : Real.log c₁ + (1 - 1 / ξ) * Real.log (Real.log 2 + y) - y =
          Real.log (c₁ * (Real.log 2 + y) ^ (1 - 1 / ξ) * Real.exp (-y)) := by
        rw [Real.log_mul (mul_ne_zero hc₁_pos.ne'
          (Real.rpow_pos_of_pos hty_pos _).ne') (Real.exp_pos _).ne',
          Real.log_mul hc₁_pos.ne' (Real.rpow_pos_of_pos hty_pos _).ne',
          Real.log_rpow hty_pos, Real.log_exp]; ring
      rw [h1_eq, hlog_eq]
      exact Real.log_le_log
        (mul_pos (mul_pos hc₁_pos (Real.rpow_pos_of_pos hty_pos _)) (Real.exp_pos _)) hb.1
    · filter_upwards [eventually_gt_atTop (1 : ℝ), hbounds, hsnd_pos] with y hy hb hpos
      have h1_eq : (1 - Real.log (y + 1) / y) * (-y) = Real.log (y + 1) - y := by
        field_simp [(lt_trans zero_lt_one hy).ne']; ring
      rw [h1_eq]
      refine (Real.log_le_log hpos hb.2).trans_eq ?_
      rw [Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp]; ring
  exact ⟨hlog_lim, tendsto_quantile_one_sub_exp_div_of_tendsto_log_Ioi _ hlog_lim⟩

private lemma rpow_neg_tangent_lower {p x₀ x : ℝ} (hp : 0 ≤ p) (hx₀ : 0 < x₀) (hx : x₀ ≤ x) :
    x₀ ^ (-p) - p * x₀ ^ (-p - 1) * (x - x₀) ≤ x ^ (-p) := by
  rcases hx.eq_or_lt with rfl | hlt
  · simp
  · have hderiv : ∀ t ∈ Set.Icc x₀ x,
        HasDerivAt (fun s : ℝ ↦ s ^ (-p)) ((-p) * t ^ (-p - 1)) t := fun t ht ↦ by
      simpa using (hasDerivAt_id t).rpow_const (p := -p)
        (Or.inl (lt_of_lt_of_le hx₀ ht.1).ne')
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ ↦ s ^ (-p))
      (fun s ↦ (-p) * s ^ (-p - 1)) hlt
      (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ hderiv t (Set.Ioo_subset_Icc_self ht))
    have hc_le : c ^ (-p - 1) ≤ x₀ ^ (-p - 1) :=
      Real.rpow_le_rpow_of_nonpos hx₀ hc_mem.1.le (by linarith)
    have hdiff_eq : x ^ (-p) - x₀ ^ (-p) = (-p) * c ^ (-p - 1) * (x - x₀) := by
      linarith [(div_eq_iff (sub_ne_zero.mpr hlt.ne')).mp hc_eq.symm]
    have hmul_ge : (-p) * x₀ ^ (-p - 1) * (x - x₀) ≤ (-p) * c ^ (-p - 1) * (x - x₀) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonpos_left hc_le (by linarith))
        (sub_pos.mpr hlt).le
    linarith

/-- Ledford--Tawn coefficient of tail dependence for the associated exact Heffernan--Tawn model
`(X_HT, Y_HT)`: for `ξ ∈ (0, 1]` and `u > 0`, `asympIndepCoeff (invLogisticAssociatedHTMeasure ξ u)
= (ξ + 1)⁻¹`. -/
theorem asympIndepCoeff_invLogisticAssociatedHTMeasure {ξ u : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1)
    (hu : 0 < u) :
    ProbabilityTheory.asympIndepCoeff (invLogisticAssociatedHTMeasure ξ u) = (ξ + 1)⁻¹ := by
  let π := invLogisticAssociatedHTMeasure ξ u
  let _ : IsProbabilityMeasure π := isProbabilityMeasure_invLogisticAssociatedHTMeasure hξ0 hξ1 hu
  let _ : IsProbabilityMeasure (laplaceMeasure 0 1) :=
    isProbabilityMeasure_laplaceMeasure zero_lt_one 0
  have hfst : π.fst = laplaceMeasure 0 1 := invLogisticAssociatedHTMeasure_fst hξ0 hξ1 hu
  let xw : ℝ → ℝ := fun w ↦ π.fst.quantile (1 - Real.exp (-w))
  let yw : ℝ → ℝ := fun w ↦ π.snd.quantile (1 - Real.exp (-w))
  have hqy_lim : Tendsto (fun w : ℝ ↦ yw w / w) atTop (𝓝 1) :=
    (invLogisticAssociatedHTMeasure_snd_tail_asymp hξ0 hξ1 hu).2
  have hxw_eq : ∀ᶠ w : ℝ in atTop, xw w = w - Real.log 2 := by
    filter_upwards [eventually_gt_atTop (Real.log 2)] with w hw
    dsimp only [xw]; rw [hfst, ProbabilityTheory.quantile_stdLaplace_one_sub_exp hw]
  have hxw_div : Tendsto (fun w : ℝ ↦ xw w / w) atTop (𝓝 1) := by
    have h1 : Tendsto (fun w : ℝ ↦ 1 - Real.log 2 / w) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := Real.log 2)).div_atTop tendsto_id)
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (Real.log 2), eventually_gt_atTop (0 : ℝ)] with w hw hw0
    dsimp only [xw]; rw [hfst, ProbabilityTheory.quantile_stdLaplace_one_sub_exp hw]
    field_simp [hw0.ne']
  have hxw_gt : ∀ᶠ w : ℝ in atTop, max u 1 < xw w := by
    filter_upwards [hxw_eq, eventually_gt_atTop (max u 1 + Real.log 2)] with w hxw hw; linarith
  have hyw_gt : ∀ᶠ w : ℝ in atTop, 1 < yw w := by
    have hlim_atTop : Tendsto yw atTop atTop := by
      refine (Filter.Tendsto.pos_mul_atTop zero_lt_one hqy_lim tendsto_id).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with w hw; exact div_mul_cancel₀ _ hw.ne'
    exact hlim_atTop.eventually (eventually_gt_atTop 1)
  let p : ℝ := (1 - ξ) / ξ
  have hp_nonneg : 0 ≤ p := div_nonneg (sub_nonneg.mpr hξ1) hξ0.le
  have hξp : ξ * p = 1 - ξ := mul_div_cancel₀ _ hξ0.ne'
  have hratio_lim : Tendsto (fun w : ℝ ↦ yw w / xw w) atTop (𝓝 1) := by
    have hdiv := hqy_lim.div hxw_div one_ne_zero
    rw [div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [hxw_gt, eventually_gt_atTop (0 : ℝ)] with w hxw hw
    have hxw_pos : 0 < xw w := lt_trans (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hxw
    rw [Pi.div_apply]; field_simp [hw.ne', hxw_pos.ne']
  have hslope_lim : Tendsto (fun w : ℝ ↦ 1 - (1 - ξ) * (yw w / xw w) ^ (1 / ξ)) atTop (𝓝 ξ) := by
    have hpow := (Real.continuousAt_rpow_const 1 (1 / ξ) (Or.inl one_ne_zero)).tendsto.comp
      hratio_lim
    rw [Real.one_rpow] at hpow
    simpa [sub_sub_cancel] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := 1 - ξ)).mul hpow)
  have hslope_ge : ∀ᶠ w : ℝ in atTop, ξ / 2 ≤ 1 - (1 - ξ) * (yw w / xw w) ^ (1 / ξ) :=
    hslope_lim.eventually (le_mem_nhds (half_lt_self hξ0))
  let E : ℝ → ℝ := fun w ↦ ξ * (yw w) ^ (1 / ξ) * (xw w) ^ (-p) + xw w
  have hE_div : Tendsto (fun w : ℝ ↦ E w / w) atTop (𝓝 (ξ + 1)) := by
    have hpow_y := (Real.continuousAt_rpow_const 1 (1 / ξ) (Or.inl one_ne_zero)).tendsto.comp
      hqy_lim
    have hpow_x := (Real.continuousAt_rpow_const 1 (-p) (Or.inl one_ne_zero)).tendsto.comp
      hxw_div
    rw [Real.one_rpow] at hpow_y hpow_x
    have hsum := ((tendsto_const_nhds (x := ξ)).mul (hpow_y.mul hpow_x)).add hxw_div
    rw [mul_one, mul_one] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), hxw_gt, hyw_gt] with w hw hxw hyw
    have hxw_pos : 0 < xw w := lt_trans (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hxw
    have hyw_pos : 0 < yw w := lt_trans zero_lt_one hyw
    dsimp only [E, Function.comp_apply]
    rw [Real.div_rpow hyw_pos.le hw.le, Real.div_rpow hxw_pos.le hw.le]
    have hexp_w : w ^ (-(1 / ξ)) * w ^ p = w⁻¹ := by
      rw [← Real.rpow_add hw, ← Real.rpow_neg_one]; congr 1; dsimp only [p]
      field_simp [hξ0.ne']; ring
    calc ξ * (yw w ^ (1 / ξ) / w ^ (1 / ξ) * (xw w ^ (-p) / w ^ (-p))) + xw w / w
        = ξ * yw w ^ (1 / ξ) * xw w ^ (-p) * (w ^ (-(1 / ξ)) * w ^ p) + xw w / w := by
            rw [div_eq_mul_inv (yw w ^ _), ← Real.rpow_neg hw.le,
              div_eq_mul_inv (xw w ^ _), ← Real.rpow_neg hw.le, neg_neg]; ring
      _ = (ξ * yw w ^ (1 / ξ) * xw w ^ (-p) + xw w) / w := by rw [hexp_w]; ring
  have hsurv_bounds : ∀ᶠ w : ℝ in atTop,
      (1 / 2) * Real.exp (-E w - 1) ≤ ProbabilityTheory.expScaleJointSurvival π w ∧
        ProbabilityTheory.expScaleJointSurvival π w ≤ (1 / ξ) * Real.exp (-E w) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hxw_gt, hyw_gt, hslope_ge] with
      w _ hxw hyw hslope
    have hxw_pos : 0 < xw w := lt_trans (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hxw
    have hyw_pos : 0 < yw w := lt_trans zero_lt_one hyw
    have hxw_gt_u : u < xw w := lt_of_le_of_lt (le_max_left _ _) hxw
    have hsurv_repr : ProbabilityTheory.expScaleJointSurvival π w =
        ∫ x in Set.Ioi (xw w),
          weibullTailSurvival ξ (1 / ξ) ((yw w - 0 * x) / x ^ (1 - ξ)) * laplacePDFReal 0 1 x := by
      rw [ProbabilityTheory.expScaleJointSurvival_def]
      exact invLogisticAssociatedHTMeasure_cond_Ioi hξ0 hu measurableSet_Ioi
        (Set.Ioi_subset_Ioi hxw_gt_u.le) (yw w)
    have hint_main := integrableOn_weibullTail_mul_laplace hξ0 (yw w) (Set.Ioi (xw w))
    have hlb : (1 / 2) * Real.exp (-E w - 1) ≤ ProbabilityTheory.expScaleJointSurvival π w := by
      rw [hsurv_repr]
      have hsub : Set.Ioc (xw w) (xw w + 1) ⊆ Set.Ioi (xw w) := fun _ hx ↦ hx.1
      have hpt_pos : ∀ x ∈ Set.Ioc (xw w) (xw w + 1), (1 / 2) * Real.exp (-E w - 1) ≤
          weibullTailSurvival ξ (1 / ξ) ((yw w - 0 * x) / x ^ (1 - ξ)) *
            laplacePDFReal 0 1 x := fun x hx ↦ by
        have hx_pos := lt_trans hxw_pos hx.1
        rw [weibullTail_mul_laplace_eq_exp hx_pos hyw_pos]
        have hdiv_pow : (yw w / x ^ (1 - ξ)) ^ (1 / ξ) = (yw w) ^ (1 / ξ) * x ^ (-p) := by
          rw [Real.div_rpow hyw_pos.le (Real.rpow_nonneg hx_pos.le _), div_eq_mul_inv,
            ← Real.rpow_mul hx_pos.le, ← Real.rpow_neg hx_pos.le]; congr 2; dsimp only [p]; ring
        have hxpow_le : x ^ (-p) ≤ (xw w) ^ (-p) :=
          Real.rpow_le_rpow_of_nonpos hxw_pos hx.1.le (neg_nonpos.mpr hp_nonneg)
        have hexp_le : ξ * (yw w / x ^ (1 - ξ)) ^ (1 / ξ) + x ≤ E w + 1 := by
          rw [hdiv_pow]; dsimp only [E]; have : x ≤ xw w + 1 := hx.2
          nlinarith [mul_pos hξ0 (Real.rpow_pos_of_pos hyw_pos (1 / ξ))]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
      calc (1 / 2) * Real.exp (-E w - 1)
          = ∫ _ in Set.Ioc (xw w) (xw w + 1), (1 / 2) * Real.exp (-E w - 1) := by
              simp [Real.volume_real_Ioc_of_le (by linarith : xw w ≤ xw w + 1)]
        _ ≤ ∫ x in Set.Ioc (xw w) (xw w + 1),
              weibullTailSurvival ξ (1 / ξ) ((yw w - 0 * x) / x ^ (1 - ξ)) *
                laplacePDFReal 0 1 x :=
            setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
              (hint_main.mono_set hsub) measurableSet_Ioc hpt_pos
        _ ≤ ∫ x in Set.Ioi (xw w),
              weibullTailSurvival ξ (1 / ξ) ((yw w - 0 * x) / x ^ (1 - ξ)) *
                laplacePDFReal 0 1 x :=
            setIntegral_mono_set hint_main (Eventually.of_forall fun x ↦ mul_nonneg
              (weibullTailSurvival_nonneg _ _ _) (laplacePDFReal_nonneg 0 1 x))
              (Eventually.of_forall hsub)
    have hub : ProbabilityTheory.expScaleJointSurvival π w ≤ (1 / ξ) * Real.exp (-E w) := by
      have hrew : (fun x : ℝ ↦ (1 / 2) * Real.exp (-E w - (ξ / 2) * (x - xw w))) =
          fun x : ℝ ↦ ((1 / 2) * Real.exp (-E w + (ξ / 2) * xw w)) *
            Real.exp (-(ξ / 2) * x) := by
        ext x; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      have hint_dom : IntegrableOn (fun x ↦ (1 / 2) * Real.exp (-E w - (ξ / 2) * (x - xw w)))
          (Set.Ioi (xw w)) := by
        rw [hrew]
        exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (half_pos hξ0)) (xw w)).const_mul _
      have hpt_ub : ∀ x ∈ Set.Ioi (xw w),
          weibullTailSurvival ξ (1 / ξ) ((yw w - 0 * x) / x ^ (1 - ξ)) * laplacePDFReal 0 1 x ≤
            (1 / 2) * Real.exp (-E w - (ξ / 2) * (x - xw w)) := fun x hx ↦ by
        have hxxw : xw w < x := Set.mem_Ioi.mp hx
        have hx_pos := lt_trans hxw_pos hxxw
        rw [weibullTail_mul_laplace_eq_exp hx_pos hyw_pos]
        have hdiv_pow : (yw w / x ^ (1 - ξ)) ^ (1 / ξ) = (yw w) ^ (1 / ξ) * x ^ (-p) := by
          rw [Real.div_rpow hyw_pos.le (Real.rpow_nonneg hx_pos.le _), div_eq_mul_inv,
            ← Real.rpow_mul hx_pos.le, ← Real.rpow_neg hx_pos.le]
          congr 2; dsimp only [p]; ring
        have htan := rpow_neg_tangent_lower hp_nonneg hxw_pos hxxw.le
        have hslope_eq : ξ * (yw w) ^ (1 / ξ) * (p * (xw w) ^ (-p - 1)) =
            (1 - ξ) * (yw w / xw w) ^ (1 / ξ) := by
          have hexp_neg : -p - 1 = -(1 / ξ) := by dsimp only [p]; field_simp [hξ0.ne']; ring
          rw [hexp_neg, Real.rpow_neg hxw_pos.le, Real.div_rpow hyw_pos.le hxw_pos.le,
            div_eq_mul_inv]
          calc
            ξ * yw w ^ (1 / ξ) * (p * (xw w ^ (1 / ξ))⁻¹)
              = (ξ * p) * (yw w ^ (1 / ξ) * (xw w ^ (1 / ξ))⁻¹) := by ring
            _ = (1 - ξ) * (yw w ^ (1 / ξ) * (xw w ^ (1 / ξ))⁻¹) := by rw [hξp]
        have hexp_ge : E w + (ξ / 2) * (x - xw w) ≤
            ξ * (yw w / x ^ (1 - ξ)) ^ (1 / ξ) + x := by
          rw [hdiv_pow]; dsimp only [E]
          have hmul_tan : ξ * (yw w) ^ (1 / ξ) * ((xw w) ^ (-p) - p * (xw w) ^ (-p - 1) *
              (x - xw w)) ≤ ξ * (yw w) ^ (1 / ξ) * x ^ (-p) :=
            mul_le_mul_of_nonneg_left htan (by positivity)
          have hlin : ξ * (yw w) ^ (1 / ξ) *
              ((xw w) ^ (-p) - p * (xw w) ^ (-p - 1) * (x - xw w)) =
              ξ * (yw w) ^ (1 / ξ) * (xw w) ^ (-p) -
                (ξ * (yw w) ^ (1 / ξ) * (p * (xw w) ^ (-p - 1))) * (x - xw w) := by ring
          rw [hslope_eq] at hlin
          have hslope_mul : (1 - ξ) * (yw w / xw w) ^ (1 / ξ) * (x - xw w) ≤
              (1 - ξ / 2) * (x - xw w) :=
            mul_le_mul_of_nonneg_right (by linarith) (sub_pos.mpr hxxw).le
          linarith
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
      have hint_eval : ∫ x in Set.Ioi (xw w), (1 / 2) * Real.exp (-E w - (ξ / 2) * (x - xw w)) =
          (1 / ξ) * Real.exp (-E w) := by
        rw [hrew, integral_const_mul,
          integral_exp_mul_Ioi (neg_lt_zero.mpr (half_pos hξ0)) (xw w)]
        have hexp_simp : Real.exp (-E w + (ξ / 2) * xw w) * Real.exp (-(ξ / 2) * xw w) =
            Real.exp (-E w) := by rw [← Real.exp_add]; congr 1; ring
        have hpre_eq : (1 / 2) * Real.exp (-E w + (ξ / 2) * xw w) *
            (-Real.exp (-(ξ / 2) * xw w) / -(ξ / 2)) =
            (1 / ξ) * (Real.exp (-E w + (ξ / 2) * xw w) * Real.exp (-(ξ / 2) * xw w)) := by
          field_simp [hξ0.ne']
        rw [hpre_eq, hexp_simp]
      rw [hsurv_repr]
      exact (setIntegral_mono_on hint_main hint_dom measurableSet_Ioi hpt_ub).trans_eq hint_eval
    exact ⟨hlb, hub⟩
  have hlog_expScale : Tendsto (fun w : ℝ ↦
      Real.log (ProbabilityTheory.expScaleJointSurvival π w) / (-w)) atTop (𝓝 (ξ + 1)) := by
    have hlo_lim : Tendsto (fun w : ℝ ↦ E w / w - Real.log (1 / ξ) / w) atTop (𝓝 (ξ + 1)) := by
      simpa using hE_div.sub ((tendsto_const_nhds (x := Real.log (1 / ξ))).div_atTop tendsto_id)
    have hhi_lim : Tendsto (fun w : ℝ ↦ E w / w + (Real.log 2 + 1) / w) atTop (𝓝 (ξ + 1)) := by
      simpa using hE_div.add ((tendsto_const_nhds (x := Real.log 2 + 1)).div_atTop tendsto_id)
    refine tendsto_log_div_neg_of_sandwich
      (hsurv_bounds.mono fun _ hb ↦ lt_of_lt_of_le (by positivity) hb.1) ?_ ?_ hhi_lim hlo_lim
    · filter_upwards [eventually_gt_atTop (0 : ℝ), hsurv_bounds] with w hw hb
      have h1_eq : (E w / w + (Real.log 2 + 1) / w) * (-w) = -E w - (Real.log 2 + 1) := by
        field_simp [hw.ne']; ring
      have hlog_eq : -E w - (Real.log 2 + 1) = Real.log ((1 / 2) * Real.exp (-E w - 1)) := by
        rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp, one_div, Real.log_inv]
        ring
      rw [h1_eq, hlog_eq]; exact Real.log_le_log (by positivity) hb.1
    · filter_upwards [eventually_gt_atTop (0 : ℝ), hsurv_bounds] with w hw hb
      have hsurv_pos : 0 < ProbabilityTheory.expScaleJointSurvival π w :=
        lt_of_lt_of_le (by positivity) hb.1
      have h1_eq : (E w / w - Real.log (1 / ξ) / w) * (-w) = Real.log (1 / ξ) - E w := by
        field_simp [hw.ne']; ring
      rw [h1_eq]; refine (Real.log_le_log hsurv_pos hb.2).trans_eq ?_
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]; ring
  have hexpScale_lim : Tendsto (fun w : ℝ ↦
      (-w) / Real.log (ProbabilityTheory.expScaleJointSurvival π w)) atTop (𝓝 (ξ + 1)⁻¹) := by
    refine ((tendsto_inv₀ (by positivity : ξ + 1 ≠ 0)).comp hlog_expScale).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), hsurv_bounds] with w hw hb
    have hsurv_pos : 0 < ProbabilityTheory.expScaleJointSurvival π w :=
      lt_of_lt_of_le (by positivity) hb.1
    have hlog_neg : Real.log (ProbabilityTheory.expScaleJointSurvival π w) < 0 :=
      (Real.log_le_log hsurv_pos (ProbabilityTheory.expScaleJointSurvival_le_exp_neg π w)).trans_lt
        (by rw [Real.log_exp]; linarith)
    dsimp only [Function.comp_apply]; field_simp [hw.ne', hlog_neg.ne]
  rw [ProbabilityTheory.asympIndepCoeff_eq_lim_expScale]
  exact hexpScale_lim.limUnder_eq

/-- Verification of Table 1 Row 6 (`paper3_extremes.tex`, Section 4) for the associated
Heffernan--Tawn parameters `(α, β, γ, δ) = (0, 1 - ξ, ξ, 1 / ξ)` with `ξ ∈ (0, 1)`:
`β = 1 - ξ ∈ (0, 1)`, `γ = ξ ∈ (0, (1 - β) / β]`, `δ = (1 - β)⁻¹`, and the Table 1 Row 6
formula `1 / (γ + 1)` equals `(ξ + 1)⁻¹`. -/
theorem ht_invLogistic_table1_row6 {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ < 1) :
    0 < 1 - ξ ∧ 1 - ξ < 1 ∧
      0 < ξ ∧ ξ ≤ (1 - (1 - ξ)) / (1 - ξ) ∧
      1 / ξ = (1 - (1 - ξ))⁻¹ ∧
      1 / (ξ + 1) = (ξ + 1)⁻¹ := by
  have h1mξ_pos : 0 < 1 - ξ := sub_pos.mpr hξ1
  refine ⟨h1mξ_pos, by linarith, hξ0, ?_, by rw [sub_sub_cancel, one_div], one_div _⟩
  rw [sub_sub_cancel, le_div_iff₀ h1mξ_pos]; nlinarith

/-! ### 4. Non-$\eta$-invariance of the Heffernan--Tawn model -/

/-- Ledford--Tawn coefficient of tail dependence for the true inverted-logistic model `(X, Y)` on
standard Laplace margins: for `ξ ∈ (0, 1]`,
`asympIndepCoeff (invLogisticLaplaceMeasure ξ) = 2 ^ (-ξ)`. -/
theorem asympIndepCoeff_invLogisticLaplace {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) :
    ProbabilityTheory.asympIndepCoeff (ProbabilityTheory.invLogisticLaplaceMeasure ξ) =
      (2 : ℝ) ^ (-ξ) :=
  ProbabilityTheory.asympIndepCoeff_of_stdLaplace_margins
    (ProbabilityTheory.invLogisticLaplaceMeasure_fst hξ0 hξ1)
    (ProbabilityTheory.invLogisticLaplaceMeasure_snd hξ0 hξ1)
    (ProbabilityTheory.tendsto_invLogisticLaplace_asympIndep hξ0 hξ1)

private lemma inv_add_one_lt_two_rpow_neg {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ < 1) :
    (ξ + 1)⁻¹ < (2 : ℝ) ^ (-ξ) := by
  let g : ℝ → ℝ := fun t ↦ Real.log (1 + t) - t * Real.log 2
  have hg0 : g 0 = 0 := by simp [g]
  have hg1 : g 1 = 0 := by dsimp only [g]; norm_num
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g ((1 + t)⁻¹ - Real.log 2) t := fun t ht ↦ by
    have hd1 : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := by simpa using (hasDerivAt_id t).const_add 1
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) ((1 + t)⁻¹) t := by
      simpa using hd1.log (by linarith [ht.1] : 1 + t ≠ 0)
    have h2 : HasDerivAt (fun s : ℝ ↦ s * Real.log 2) (Real.log 2) t := by
      simpa using (hasDerivAt_id t).mul_const (Real.log 2)
    exact h1.sub h2
  have hg_pos : 0 < g ξ := by
    by_contra hle
    have hgξ_le : g ξ ≤ 0 := not_lt.mp hle
    obtain ⟨c₁, hc₁_mem, hc₁_eq⟩ := exists_hasDerivAt_eq_slope g
      (fun t ↦ (1 + t)⁻¹ - Real.log 2) hξ0
      (fun t ht ↦ (hderiv t ⟨ht.1, ht.2.trans hξ1.le⟩).continuousAt.continuousWithinAt)
      (fun t ht ↦ hderiv t ⟨ht.1.le, ht.2.le.trans hξ1.le⟩)
    obtain ⟨c₂, hc₂_mem, hc₂_eq⟩ := exists_hasDerivAt_eq_slope g
      (fun t ↦ (1 + t)⁻¹ - Real.log 2) hξ1
      (fun t ht ↦ (hderiv t ⟨hξ0.le.trans ht.1, ht.2⟩).continuousAt.continuousWithinAt)
      (fun t ht ↦ hderiv t ⟨hξ0.le.trans ht.1.le, ht.2.le⟩)
    have hc₁_le : (1 + c₁)⁻¹ - Real.log 2 ≤ 0 := by
      rw [hc₁_eq, hg0, sub_zero, sub_zero]; exact div_nonpos_of_nonpos_of_nonneg hgξ_le hξ0.le
    have hc₂_ge : 0 ≤ (1 + c₂)⁻¹ - Real.log 2 := by
      rw [hc₂_eq, hg1, zero_sub]; exact div_nonneg (neg_nonneg.mpr hgξ_le) (sub_nonneg.mpr hξ1.le)
    have hinv_lt : (1 + c₂)⁻¹ < (1 + c₁)⁻¹ :=
      inv_strictAnti₀ (by linarith [hc₁_mem.1]) (by linarith [hc₁_mem.2, hc₂_mem.1])
    linarith
  have hlog_lt : ξ * Real.log 2 < Real.log (1 + ξ) := by dsimp only [g] at hg_pos; linarith
  have hpow_lt : (2 : ℝ) ^ ξ < ξ + 1 := by
    rw [Real.rpow_def_of_pos two_pos, mul_comm (Real.log 2) ξ]
    exact (Real.exp_lt_exp.mpr hlog_lt).trans_eq (by rw [Real.exp_log (by linarith)]; ring)
  rw [Real.rpow_neg zero_le_two]
  exact inv_strictAnti₀ (Real.rpow_pos_of_pos two_pos ξ) hpow_lt

/-- Strict inequality $\eta_{HT} < \eta$ between the Ledford--Tawn coefficients of the associated
exact Heffernan--Tawn model `(X_HT, Y_HT)` and the true inverted-logistic model `(X, Y)` for
every `ξ ∈ Set.Ioo (0 : ℝ) 1` and threshold `u > 0`: `(ξ + 1)⁻¹ < 2 ^ (-ξ)`. -/
theorem asympIndepCoeff_invLogisticAssociatedHTMeasure_lt {ξ u : ℝ}
    (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1) (hu : 0 < u) :
    ProbabilityTheory.asympIndepCoeff (invLogisticAssociatedHTMeasure ξ u) <
      ProbabilityTheory.asympIndepCoeff (ProbabilityTheory.invLogisticLaplaceMeasure ξ) := by
  rw [asympIndepCoeff_invLogisticAssociatedHTMeasure hξ.1 hξ.2.le hu,
    asympIndepCoeff_invLogisticLaplace hξ.1 hξ.2.le]
  exact inv_add_one_lt_two_rpow_neg hξ.1 hξ.2

/-- **Non-$\eta$-invariance of the Heffernan--Tawn model** (`paper3_extremes.tex`, Section 4):
when `(X, Y)` follows the inverted bivariate logistic distribution on standard Laplace margins
with parameter `ξ ∈ (0, 1)`, the Ledford--Tawn coefficient $\eta_{HT} = (\xi + 1)^{-1}$ of the
associated exact Heffernan--Tawn model `(X_HT, Y_HT)` above threshold `u > 0` differs from the
true Ledford--Tawn coefficient $\eta = 2^{-\xi}$ of `(X, Y)`. -/
theorem ht_not_eta_invariant {ξ u : ℝ} (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1) (hu : 0 < u) :
    ProbabilityTheory.asympIndepCoeff (invLogisticAssociatedHTMeasure ξ u) ≠
      ProbabilityTheory.asympIndepCoeff (ProbabilityTheory.invLogisticLaplaceMeasure ξ) :=
  (asympIndepCoeff_invLogisticAssociatedHTMeasure_lt hξ hu).ne

end Papers.arxiv_2202_11673
