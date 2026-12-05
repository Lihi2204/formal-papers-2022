module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "Discrete and Continuous
   Welch Bounds for Banach Spaces with Applications", Journal of Classical Analysis, Vol. 22,
   No. 2 (2023), 81-111, arXiv:2201.00980 (https://arxiv.org/abs/2201.00980),
   DOI: https://doi.org/10.7153/jca-2023-22-07. Original paper copyright (c) 2022 the author(s),
   licensed under CC-BY-4.0 (http://creativecommons.org/licenses/by/4.0/), provided without
   warranties (https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs formalized in Lean 4; no endorsement by the original author is implied.
   See README.md.
-/

public import PaperLib.Analysis.BanachLocalTheory.Auerbach
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Papers.arxiv_2201_00980.ContinuousWelch

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Applications of Continuous Welch Bounds for Banach Spaces

Continuous root-mean-square (RMS) absolute cross relation, continuous pseudo frame potential
(CPFP), continuous frame correlation, continuous Grassmannian frames, `γ`-equiangular continuous
approximate Schauder frames, continuous Banach-space Zauner problem predicates (with the `1`-D
base case), and continuous Grassmannian Welch bounds for K. Mahesh Krishna, *Discrete and
Continuous Welch Bounds for Banach Spaces with Applications* (`arXiv:2201.00980`), Section 5,
proved under standard Lean axioms.

## Main declarations

- Continuous RMS (Definition 5.1 & Theorem 5.2): `continuousRMS`, `continuousRMS_def`,
  `continuousRMS_im_offDiag_integral_eq_zero`, `continuousRMS_radicand_nonneg`,
  `continuousRMS_welch_bound`, `continuousRMS_le_offDiagSup`, `continuousRMS_bounds`.
- Continuous pseudo frame potential (Definition 5.3, Theorem 5.4 & Question 5.5): `continuousPFP`,
  `continuousPFP_def`, `continuousPFP_im_eq_zero`, `continuousPFP_lower_bound`,
  `continuousPFP_upper_bound`, `continuousPFP_bounds`,
  `continuousPFP_lower_bound_sharpness_unnormalized`,
  `continuousPFP_upper_bound_unbounded_sSup`, `continuousPFP_eq_lower_bound_iff_tight`,
  `ContinuousPFPEqualityCharacterization`, `continuousPFPEqualityCharacterization`.
- Continuous frame correlation & Grassmannian frames (Definitions 5.6, 5.7 & Question 5.8):
  `continuousFrameCorrelation`, `IsUnitDiagNonnegContinuousASF`, `IsContinuousGrassmannianFrame`,
  `isContinuousGrassmannianFrame_iff_forall_le`, `ContinuousGrassmannianExistenceClassification`.
- Equiangularity, continuous Banach Zauner problem & Welch equality (Definition 5.9, Conjecture
  5.10, Theorem 5.11 & Question 5.12): `IsContinuousEquiangular`,
  `AdmitsContinuousBanachZaunerFrame`, `IsContinuousBanachZaunerDimension`,
  `ContinuousBanachZaunerStatement`, `admitsContinuousBanachZaunerFrame_of_finrank_one`,
  `isContinuousBanachZaunerDimension_one`, `continuousGrassmannian_welch_lower_bound`,
  `continuousFrameCorrelation_eq_of_equiangular`,
  `isContinuousGrassmannianFrame_of_equiangular_welch`,
  `ContinuousEquiangularEqualityCharacterization`,
  `ContinuousEquiangularMeasureDimensionRelation`.

## Source correspondence & boundary notes

- `WELCH.tex` Section 5: Definitions 5.1, 5.3, 5.6, 5.7, 5.9; Theorems 5.2, 5.4,
  5.11; Questions 5.5, 5.8, 5.12; and Conjecture 5.10.
- Hypothesis sharpness: `continuousPFP_lower_bound_sharpness_unnormalized` and
  `continuousPFP_upper_bound_unbounded_sSup` establish the necessity of diagonal normalization
  `f_α(τ_α) = 1` and boundedness of `‖f_α(τ_β)‖^2` (for real `sSup`) in Theorem 5.4.
- Section 5 questions and Conjecture 5.10: `continuousPFPEqualityCharacterization` resolves
  Question 5.5 for `0 < μ(Ω)`; `isContinuousBanachZaunerDimension_one` proves the `d = 1` case
  of Conjecture 5.10 (for `d ≥ 2`, `(Ω, μ)` must admit a `d`-dimensional ASF).
-/

public section

open MeasureTheory
open scoped InnerProductSpace BigOperators ENNReal

namespace Papers.arxiv_2201_00980

section LocalHelpers

private lemma integral_prod_eval_swap_eq_trace_sq {𝕜 X Ω : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X] [MeasurableSpace Ω]
    {μ : Measure Ω} [SigmaFinite μ] {f : Ω → StrongDual 𝕜 X} {τ : Ω → X}
    (hB : IsContinuousBesselFamily μ f τ)
    (hint : Integrable (fun p : Ω × Ω ↦ f p.1 (τ p.2) * f p.2 (τ p.1)) (μ.prod μ)) :
    ∫ p : Ω × Ω, f p.1 (τ p.2) * f p.2 (τ p.1) ∂(μ.prod μ) =
      LinearMap.trace 𝕜 X ((continuousFrameOp μ f τ).toLinearMap ^ 2) := by
  have hfub := MeasureTheory.integral_prod (fun p : Ω × Ω ↦ f p.1 (τ p.2) * f p.2 (τ p.1)) hint
  dsimp only at hfub
  have hcomm : (∫ x, (∫ y, f x (τ y) * f y (τ x) ∂μ) ∂μ) =
      ∫ α, (∫ β, f β (τ α) * f α (τ β) ∂μ) ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun _ ↦
      integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _))
  exact hfub.trans (hcomm.trans (trace_continuousFrameOp_sq hB).symm)

private lemma isFiniteMeasure_of_continuousBessel_eval_one {𝕜 X Ω : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X] [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → StrongDual 𝕜 X} {τ : Ω → X}
    (hB : IsContinuousBesselFamily μ f τ) (hnorm : ∀ α, f α (τ α) = 1) :
    IsFiniteMeasure μ ∧ RCLike.re (∫ α, f α (τ α) ∂μ) = μ.real Set.univ := by
  have hint : Integrable (fun α ↦ f α (τ α)) μ :=
    integrable_eval_of_isLinContinuousBesselFamily <| isLinContinuousBesselFamily_iff.mpr
      fun x (φ : X →ₗ[𝕜] 𝕜) ↦ (isContinuousBesselFamily_iff.mp hB).1 x φ.toContinuousLinearMap
  have hfin : IsFiniteMeasure μ := (integrable_const_iff_isFiniteMeasure one_ne_zero).mp
    (by simpa [hnorm] using hint)
  have : IsFiniteMeasure μ := hfin
  exact ⟨hfin, by simp [hnorm, integral_const, RCLike.real_smul_eq_coe_mul]⟩

private lemma re_integral_diag_eval_one {𝕜 X Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [MeasurableSpace Ω] {μ : Measure Ω}
    (hΔ : MeasurableSet (Set.diagonal Ω)) {f : Ω → StrongDual 𝕜 X} {τ : Ω → X}
    (hnorm : ∀ α, f α (τ α) = 1) :
    (∫ p in Set.diagonal Ω, f p.1 (τ p.2) * f p.2 (τ p.1) ∂(μ.prod μ)) =
      ((μ.prod μ).real (Set.diagonal Ω) : 𝕜) := by
  have hcongr : (∫ p in Set.diagonal Ω, f p.1 (τ p.2) * f p.2 (τ p.1) ∂(μ.prod μ)) =
      ∫ _ in Set.diagonal Ω, (1 : 𝕜) ∂(μ.prod μ) :=
    setIntegral_congr_fun hΔ fun p hp ↦ by rw [Set.mem_diagonal_iff.mp hp, hnorm, mul_one]
  rw [hcongr, setIntegral_const, RCLike.real_smul_eq_coe_mul, mul_one]

private lemma exists_ne_of_compl_diag_pos {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure (Ω × Ω)} (hpos : 0 < ν (Set.diagonal Ω)ᶜ) : ∃ α β : Ω, α ≠ β := by
  by_contra h; push Not at h
  have hemp : (Set.diagonal Ω)ᶜ = ∅ := by ext ⟨α, β⟩; simp [Set.diagonal, h α β]
  simp [hemp] at hpos

private lemma bddAbove_offDiag_norm_of_unit {𝕜 X Ω : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {f : Ω → StrongDual 𝕜 X} {τ : Ω → X}
    (hf : ∀ α, ‖f α‖ = 1) (hτ : ∀ α, ‖τ α‖ = 1) :
    BddAbove (Function.uncurry (fun α β ↦ ‖f α (τ β)‖) '' {p : Ω × Ω | p.1 ≠ p.2}) := by
  refine ⟨1, ?_⟩; rintro _ ⟨⟨α, β⟩, _, rfl⟩
  calc ‖f α (τ β)‖ ≤ ‖f α‖ * ‖τ β‖ := ContinuousLinearMap.le_opNorm (f α) (τ β)
    _ = 1 := by rw [hf α, hτ β, mul_one]

private lemma continuousOffDiagSup_nonneg_of_unit {𝕜 X Ω : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {f : Ω → StrongDual 𝕜 X} {τ : Ω → X}
    (hf : ∀ α, ‖f α‖ = 1) (hτ : ∀ α, ‖τ α‖ = 1) :
    0 ≤ continuousOffDiagSup (fun α β ↦ ‖f α (τ β)‖) := by
  rw [continuousOffDiagSup_def]
  by_cases hne : ∃ α β : Ω, α ≠ β
  · obtain ⟨α₀, β₀, h₀⟩ := hne
    exact (norm_nonneg _).trans
      (le_csSup (bddAbove_offDiag_norm_of_unit hf hτ) ⟨(α₀, β₀), h₀, rfl⟩)
  · push Not at hne
    have hemp : (Function.uncurry (fun α β ↦ ‖f α (τ β)‖) '' {p : Ω × Ω | p.1 ≠ p.2}) = ∅ := by
      ext r; simp only [Set.mem_image, Set.mem_ofPred_eq, ne_eq, Set.mem_empty_iff_false,
        iff_false, not_exists, not_and]
      intro p hp _; exact hp (hne p.1 p.2)
    simp [hemp]

end LocalHelpers

/-! ### Continuous root-mean-square (RMS) absolute cross relation -/

section ContinuousRMS
variable {𝕜 X Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [MeasurableSpace Ω]

/-- Continuous root-mean-square (RMS) absolute cross relation `I_CRMS(f, τ)` (Definition 5.1). -/
noncomputable def continuousRMS (μ : Measure Ω) (f : Ω → StrongDual 𝕜 X) (τ : Ω → X) : ℝ :=
  Real.sqrt (RCLike.re (∫ p in (Set.diagonal Ω)ᶜ, f p.1 (τ p.2) * f p.2 (τ p.1) ∂(μ.prod μ)) /
    (μ.prod μ).real (Set.diagonal Ω)ᶜ)

theorem continuousRMS_def (μ : Measure Ω) (f : Ω → StrongDual 𝕜 X) (τ : Ω → X) :
    continuousRMS μ f τ = Real.sqrt (RCLike.re (∫ p in (Set.diagonal Ω)ᶜ,
      f p.1 (τ p.2) * f p.2 (τ p.1) ∂(μ.prod μ)) / (μ.prod μ).real (Set.diagonal Ω)ᶜ) := by rfl

/-- Under `IsDiagNonnegSpec (continuousFrameOp μ f τ).toLinearMap` and `f_α(τ_α) = 1`, the
off-diagonal product integral has zero imaginary part. -/
theorem continuousRMS_im_offDiag_integral_eq_zero [FiniteDimensional 𝕜 X] {μ : Measure Ω}
    [SigmaFinite μ] {f : Ω → StrongDual 𝕜 X} {τ : Ω → X}
    (hΔ : MeasurableSet (Set.diagonal Ω)) (hB : IsContinuousBesselFamily μ f τ)
    (hnorm : ∀ α, f α (τ α) = 1)
    (hint : Integrable (fun p : Ω × Ω ↦ f p.1 (τ p.2) * f p.2 (τ p.1)) (μ.prod μ))
    (hspec : IsDiagNonnegSpec (continuousFrameOp μ f τ).toLinearMap) :
    RCLike.im (∫ p in (Set.diagonal Ω)ᶜ, f p.1 (τ p.2) * f p.2 (τ p.1) ∂(μ.prod μ)) = 0 := by
  have hre_tot := ofReal_re_trace_sq_eq_of_isDiagNonnegSpec hspec
  rw [← integral_prod_eval_swap_eq_trace_sq hB hint] at hre_tot
  have him_tot : RCLike.im (∫ p : Ω × Ω, f p.1 (τ p.2) * f p.2 (τ p.1) ∂(μ.prod μ)) = 0 := by
    rw [← hre_tot, RCLike.ofReal_im]
  rw [← integral_add_compl hΔ hint, re_integral_diag_eval_one hΔ hnorm, map_add,
    RCLike.ofReal_im, zero_add] at him_tot
  exact him_tot

/-- Nonnegativity of the radicand of `continuousRMS μ f τ` when `(μ × μ)(Δ) ≤ μ(Ω)^2 / d`. -/
theorem continuousRMS_radicand_nonneg [FiniteDimensional 𝕜 X] {μ : Measure Ω} [SigmaFinite μ]
    {f : Ω → StrongDual 𝕜 X} {τ : Ω → X} (hd : 0 < Module.finrank 𝕜 X)
    (hΔ : MeasurableSet (Set.diagonal Ω)) (hB : IsContinuousBesselFamily μ f τ)
    (hnorm : ∀ α, f α (τ α) = 1)
    (hint : Integrable (fun p : Ω × Ω ↦ f p.1 (τ p.2) * f p.2 (τ p.1)) (μ.prod μ))
    (hspec : IsDiagNonnegSpec (continuousFrameOp μ f τ).toLinearMap)
    (hdiag_le : (μ.prod μ).real (Set.diagonal Ω) ≤
      (μ.real Set.univ) ^ 2 / (Module.finrank 𝕜 X : ℝ)) :
    0 ≤ RCLike.re (∫ p in (Set.diagonal Ω)ᶜ, f p.1 (τ p.2) * f p.2 (τ p.1) ∂(μ.prod μ)) /
      (μ.prod μ).real (Set.diagonal Ω)ᶜ := by
  obtain ⟨_, htr⟩ := isFiniteMeasure_of_continuousBessel_eval_one hB hnorm
  have hbound := (firstOrderContinuous_integral_bound hd hB hint hspec).2.1
  rw [htr, ← integral_add_compl hΔ hint, map_add, re_integral_diag_eval_one hΔ hnorm,
    RCLike.ofReal_re] at hbound
  exact div_nonneg (by linarith) ENNReal.toReal_nonneg

/-- Lower bound `((μ(Ω)^2 / d - (μ × μ)(Δ)) / (μ × μ)((Ω × Ω) \ Δ))^{1/2} ≤ I_CRMS(f, τ)`
(Theorem 5.2, lower inequality). -/
theorem continuousRMS_welch_bound [FiniteDimensional 𝕜 X] {μ : Measure Ω} [SigmaFinite μ]
    {f : Ω → StrongDual 𝕜 X} {τ : Ω → X} (hd : 0 < Module.finrank 𝕜 X)
    (hΔ : MeasurableSet (Set.diagonal Ω)) (hcompl : 0 < (μ.prod μ) (Set.diagonal Ω)ᶜ)
    (hB : IsContinuousBesselFamily μ f τ) (hnorm : ∀ α, f α (τ α) = 1)
    (hint : Integrable (fun p : Ω × Ω ↦ f p.1 (τ p.2) * f p.2 (τ p.1)) (μ.prod μ))
    (hspec : IsDiagNonnegSpec (continuousFrameOp μ f τ).toLinearMap) :
    Real.sqrt (((μ.real Set.univ) ^ 2 / (Module.finrank 𝕜 X : ℝ) -
        (μ.prod μ).real (Set.diagonal Ω)) / (μ.prod μ).real (Set.diagonal Ω)ᶜ) ≤
      continuousRMS μ f τ := by
  obtain ⟨hfin, htr⟩ := isFiniteMeasure_of_continuousBessel_eval_one hB hnorm
  have : IsFiniteMeasure μ := hfin
  have hc_pos : 0 < (μ.prod μ).real (Set.diagonal Ω)ᶜ :=
    ENNReal.toReal_pos hcompl.ne' (measure_ne_top _ _)
  by_cases hdiag_le :
      (μ.prod μ).real (Set.diagonal Ω) ≤ (μ.real Set.univ) ^ 2 / (Module.finrank 𝕜 X : ℝ)
  · have hbound := (firstOrderContinuous_integral_bound hd hB hint hspec).2.1
    rw [htr, ← integral_add_compl hΔ hint, map_add, re_integral_diag_eval_one hΔ hnorm,
      RCLike.ofReal_re] at hbound
    rw [continuousRMS_def]
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith) hc_pos.le)
  · push Not at hdiag_le
    have hnonpos : ((μ.real Set.univ) ^ 2 / (Module.finrank 𝕜 X : ℝ) -
        (μ.prod μ).real (Set.diagonal Ω)) / (μ.prod μ).real (Set.diagonal Ω)ᶜ ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hc_pos.le
    rw [Real.sqrt_eq_zero_of_nonpos hnonpos]; exact Real.sqrt_nonneg _

/-- Upper bound `I_CRMS(f, τ) ≤ sup_{α ≠ β} ‖f_α(τ_β)‖` (Theorem 5.2, upper inequality). -/
theorem continuousRMS_le_offDiagSup {μ : Measure Ω}
    {f : Ω → StrongDual 𝕜 X} {τ : Ω → X} (hΔ : MeasurableSet (Set.diagonal Ω))
    (hcompl : 0 < (μ.prod μ) (Set.diagonal Ω)ᶜ) (hfin : (μ.prod μ) (Set.diagonal Ω)ᶜ ≠ ⊤)
    (hint_off : IntegrableOn (fun p : Ω × Ω ↦ f p.1 (τ p.2) * f p.2 (τ p.1))
      (Set.diagonal Ω)ᶜ (μ.prod μ))
    (hbdd : BddAbove (Function.uncurry (fun α β ↦ ‖f α (τ β)‖) '' {p : Ω × Ω | p.1 ≠ p.2})) :
    continuousRMS μ f τ ≤ continuousOffDiagSup (fun α β ↦ ‖f α (τ β)‖) := by
  set M := continuousOffDiagSup (fun α β ↦ ‖f α (τ β)‖)
  obtain ⟨α₀, β₀, h₀⟩ := exists_ne_of_compl_diag_pos hcompl
  have hM_nonneg : 0 ≤ M := (norm_nonneg _).trans (le_continuousOffDiagSup hbdd h₀)
  have hc_pos : 0 < (μ.prod μ).real (Set.diagonal Ω)ᶜ := ENNReal.toReal_pos hcompl.ne' hfin
  rw [continuousRMS_def, Real.sqrt_le_left hM_nonneg, div_le_iff₀ hc_pos]
  have hre_le : RCLike.re (∫ p in (Set.diagonal Ω)ᶜ, f p.1 (τ p.2) * f p.2 (τ p.1) ∂(μ.prod μ)) ≤
      ∫ p in (Set.diagonal Ω)ᶜ, ‖f p.1 (τ p.2) * f p.2 (τ p.1)‖ ∂(μ.prod μ) :=
    (RCLike.re_le_norm _).trans (norm_integral_le_integral_norm _)
  have hint_le : (∫ p in (Set.diagonal Ω)ᶜ, ‖f p.1 (τ p.2) * f p.2 (τ p.1)‖ ∂(μ.prod μ)) ≤
      M ^ 2 * (μ.prod μ).real (Set.diagonal Ω)ᶜ := by
    have hmono := setIntegral_mono_on hint_off.norm
      (integrableOn_const (C := M ^ 2) (hs := hfin)) hΔ.compl
      fun p (hp : p.1 ≠ p.2) ↦ by
        rw [norm_mul]
        exact (mul_le_mul (le_continuousOffDiagSup hbdd hp)
          (le_continuousOffDiagSup hbdd hp.symm) (norm_nonneg _) hM_nonneg).trans_eq (sq M).symm
    simpa [setIntegral_const, smul_eq_mul, mul_comm] using hmono
  exact hre_le.trans hint_le

/-- Two-sided continuous RMS bounds (Theorem 5.2). -/
theorem continuousRMS_bounds [FiniteDimensional 𝕜 X] {μ : Measure Ω} [SigmaFinite μ]
    {f : Ω → StrongDual 𝕜 X} {τ : Ω → X} (hd : 0 < Module.finrank 𝕜 X)
    (hΔ : MeasurableSet (Set.diagonal Ω)) (hcompl : 0 < (μ.prod μ) (Set.diagonal Ω)ᶜ)
    (hB : IsContinuousBesselFamily μ f τ) (hnorm : ∀ α, f α (τ α) = 1)
    (hint : Integrable (fun p : Ω × Ω ↦ f p.1 (τ p.2) * f p.2 (τ p.1)) (μ.prod μ))
    (hspec : IsDiagNonnegSpec (continuousFrameOp μ f τ).toLinearMap)
    (hbdd : BddAbove (Function.uncurry (fun α β ↦ ‖f α (τ β)‖) '' {p : Ω × Ω | p.1 ≠ p.2})) :
    Real.sqrt (((μ.real Set.univ) ^ 2 / (Module.finrank 𝕜 X : ℝ) -
        (μ.prod μ).real (Set.diagonal Ω)) / (μ.prod μ).real (Set.diagonal Ω)ᶜ) ≤
        continuousRMS μ f τ ∧
      continuousRMS μ f τ ≤ continuousOffDiagSup (fun α β ↦ ‖f α (τ β)‖) := by
  obtain ⟨hfin, _⟩ := isFiniteMeasure_of_continuousBessel_eval_one hB hnorm
  have : IsFiniteMeasure μ := hfin
  exact ⟨continuousRMS_welch_bound hd hΔ hcompl hB hnorm hint hspec,
    continuousRMS_le_offDiagSup hΔ hcompl (measure_ne_top _ _) hint.integrableOn hbdd⟩

end ContinuousRMS

/-! ### Continuous pseudo frame potential (CPFP) -/

section ContinuousPFP
variable {𝕜 X Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [MeasurableSpace Ω]

/-- Continuous pseudo frame potential
`CPFP(f, τ) = Re(∫_{Ω × Ω} f_α(τ_β) f_β(τ_α) d(μ × μ))` (Definition 5.3). -/
noncomputable def continuousPFP (μ : Measure Ω) (f : Ω → StrongDual 𝕜 X) (τ : Ω → X) : ℝ :=
  RCLike.re (∫ p : Ω × Ω, f p.1 (τ p.2) * f p.2 (τ p.1) ∂(μ.prod μ))

theorem continuousPFP_def (μ : Measure Ω) (f : Ω → StrongDual 𝕜 X) (τ : Ω → X) :
    continuousPFP μ f τ =
      RCLike.re (∫ p : Ω × Ω, f p.1 (τ p.2) * f p.2 (τ p.1) ∂(μ.prod μ)) := by rfl

/-- Under `IsDiagNonnegSpec (continuousFrameOp μ f τ).toLinearMap`, the double integral
`∫_{Ω × Ω} f_α(τ_β) f_β(τ_α) d(μ × μ)` has zero imaginary part and equals `(CPFP(f, τ) : 𝕜)`. -/
theorem continuousPFP_im_eq_zero [FiniteDimensional 𝕜 X] {μ : Measure Ω} [SigmaFinite μ]
    {f : Ω → StrongDual 𝕜 X} {τ : Ω → X} (hB : IsContinuousBesselFamily μ f τ)
    (hint : Integrable (fun p : Ω × Ω ↦ f p.1 (τ p.2) * f p.2 (τ p.1)) (μ.prod μ))
    (hspec : IsDiagNonnegSpec (continuousFrameOp μ f τ).toLinearMap) :
    RCLike.im (∫ p : Ω × Ω, f p.1 (τ p.2) * f p.2 (τ p.1) ∂(μ.prod μ)) = 0 ∧
      ((continuousPFP μ f τ : ℝ) : 𝕜) =
        ∫ p : Ω × Ω, f p.1 (τ p.2) * f p.2 (τ p.1) ∂(μ.prod μ) := by
  have hre := ofReal_re_trace_sq_eq_of_isDiagNonnegSpec hspec
  rw [← integral_prod_eval_swap_eq_trace_sq hB hint] at hre
  exact ⟨by rw [← hre, RCLike.ofReal_im], hre⟩

/-- Lower bound `μ(Ω)^2 / d ≤ CPFP(f, τ)` under `f_α(τ_α) = 1` (Theorem 5.4). -/
theorem continuousPFP_lower_bound [FiniteDimensional 𝕜 X] {μ : Measure Ω} [SigmaFinite μ]
    {f : Ω → StrongDual 𝕜 X} {τ : Ω → X} (hd : 0 < Module.finrank 𝕜 X)
    (hB : IsContinuousBesselFamily μ f τ) (hnorm : ∀ α, f α (τ α) = 1)
    (hint : Integrable (fun p : Ω × Ω ↦ f p.1 (τ p.2) * f p.2 (τ p.1)) (μ.prod μ))
    (hspec : IsDiagNonnegSpec (continuousFrameOp μ f τ).toLinearMap) :
    (μ.real Set.univ) ^ 2 / (Module.finrank 𝕜 X : ℝ) ≤ continuousPFP μ f τ := by
  obtain ⟨_, htr⟩ := isFiniteMeasure_of_continuousBessel_eval_one hB hnorm
  have hbound := (firstOrderContinuous_integral_bound hd hB hint hspec).2.1
  rwa [htr] at hbound

/-- Upper bound `CPFP(f, τ) ≤ μ(Ω)^2 sup_{α, β} ‖f_α(τ_β)‖^2` on a finite measure space
(Theorem 5.4). -/
theorem continuousPFP_upper_bound {μ : Measure Ω} [IsFiniteMeasure μ]
    (f : Ω → StrongDual 𝕜 X) (τ : Ω → X)
    (hint : Integrable (fun p : Ω × Ω ↦ f p.1 (τ p.2) * f p.2 (τ p.1)) (μ.prod μ))
    (hbdd : BddAbove (Set.range fun p : Ω × Ω ↦ ‖f p.1 (τ p.2)‖ ^ 2)) :
    continuousPFP μ f τ ≤
      (μ.real Set.univ) ^ 2 * sSup (Set.range fun p : Ω × Ω ↦ ‖f p.1 (τ p.2)‖ ^ 2) := by
  rcases isEmpty_or_nonempty Ω with hemp | _
  · have : IsEmpty (Ω × Ω) := ⟨fun p ↦ hemp.false p.1⟩
    rw [continuousPFP_def, Measure.eq_zero_of_isEmpty (μ.prod μ), Measure.eq_zero_of_isEmpty μ]
    simp
  · set M2 := sSup (Set.range fun p : Ω × Ω ↦ ‖f p.1 (τ p.2)‖ ^ 2)
    have hle_M2 : ∀ α β : Ω, ‖f α (τ β)‖ ^ 2 ≤ M2 := fun α β ↦
      le_csSup hbdd (Set.mem_range_self (α, β))
    have hterm : ∀ p : Ω × Ω, RCLike.re (f p.1 (τ p.2) * f p.2 (τ p.1)) ≤ M2 := fun p ↦ by
      have h1 := RCLike.re_le_norm (f p.1 (τ p.2) * f p.2 (τ p.1)); rw [norm_mul] at h1
      linarith [two_mul_le_add_sq ‖f p.1 (τ p.2)‖ ‖f p.2 (τ p.1)‖, hle_M2 p.1 p.2, hle_M2 p.2 p.1]
    rw [continuousPFP_def]
    have hre_int : RCLike.re (∫ p : Ω × Ω, f p.1 (τ p.2) * f p.2 (τ p.1) ∂(μ.prod μ)) =
        ∫ p : Ω × Ω, RCLike.re (f p.1 (τ p.2) * f p.2 (τ p.1)) ∂(μ.prod μ) := by
      simpa only [RCLike.reCLM_apply] using
        (ContinuousLinearMap.integral_comp_comm RCLike.reCLM hint).symm
    rw [hre_int]
    have hmono := integral_mono (RCLike.reCLM.integrable_comp hint) (integrable_const M2) hterm
    simp only [integral_const, smul_eq_mul, RCLike.reCLM_apply] at hmono
    have hprod_real : (μ.prod μ).real Set.univ = μ.real Set.univ * μ.real Set.univ := by
      rw [Measure.real_def, ← Set.univ_prod_univ, Measure.prod_prod, ENNReal.toReal_mul,
        ← Measure.real_def]
    rw [hprod_real] at hmono; simpa only [sq] using hmono

/-- Two-sided continuous pseudo frame potential bounds (Theorem 5.4). -/
theorem continuousPFP_bounds [FiniteDimensional 𝕜 X] {μ : Measure Ω} [SigmaFinite μ]
    {f : Ω → StrongDual 𝕜 X} {τ : Ω → X} (hd : 0 < Module.finrank 𝕜 X)
    (hB : IsContinuousBesselFamily μ f τ) (hnorm : ∀ α, f α (τ α) = 1)
    (hint : Integrable (fun p : Ω × Ω ↦ f p.1 (τ p.2) * f p.2 (τ p.1)) (μ.prod μ))
    (hspec : IsDiagNonnegSpec (continuousFrameOp μ f τ).toLinearMap)
    (hbdd : BddAbove (Set.range fun p : Ω × Ω ↦ ‖f p.1 (τ p.2)‖ ^ 2)) :
    (μ.real Set.univ) ^ 2 / (Module.finrank 𝕜 X : ℝ) ≤ continuousPFP μ f τ ∧
      continuousPFP μ f τ ≤
        (μ.real Set.univ) ^ 2 * sSup (Set.range fun p : Ω × Ω ↦ ‖f p.1 (τ p.2)‖ ^ 2) := by
  obtain ⟨hfin, _⟩ := isFiniteMeasure_of_continuousBessel_eval_one hB hnorm
  have : IsFiniteMeasure μ := hfin
  exact ⟨continuousPFP_lower_bound hd hB hnorm hint hspec, continuousPFP_upper_bound f τ hint hbdd⟩

/-- Sharpness of `f_α(τ_α) = 1` in Theorem 5.4 on `EuclideanSpace ℝ (Fin 2)` with `Measure.count`:
rescaling an orthonormal basis by `1 / 2` yields a bijective `IsContinuousASF` with positive
diagonalizable spectrum and `CPFP(f, τ) = 1 / 8 < 2 = μ(Ω)^2 / d`. -/
theorem continuousPFP_lower_bound_sharpness_unnormalized :
    ∃ (f : Fin 2 → StrongDual ℝ (EuclideanSpace ℝ (Fin 2)))
      (τ : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      (∀ i, τ i ≠ 0) ∧ (∀ i, f i ≠ 0) ∧
      IsContinuousASF (Measure.count : Measure (Fin 2)) f τ ∧
      IsDiagNonnegSpec (continuousFrameOp (Measure.count : Measure (Fin 2)) f τ).toLinearMap ∧
      Integrable (fun p : Fin 2 × Fin 2 ↦ f p.1 (τ p.2) * f p.2 (τ p.1))
        ((Measure.count : Measure (Fin 2)).prod Measure.count) ∧
      continuousPFP (Measure.count : Measure (Fin 2)) f τ <
        ((Measure.count : Measure (Fin 2)).real Set.univ) ^ 2 /
          (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) := by
  let E := EuclideanSpace ℝ (Fin 2)
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let τ : Fin 2 → E := fun i ↦ (1 / 2 : ℝ) • b i
  let f : Fin 2 → StrongDual ℝ E := fun i ↦ innerSL ℝ (τ i)
  have hτ_norm : ∀ i : Fin 2, ‖τ i‖ = 1 / 2 := fun i ↦ by
    simp [τ, norm_smul, b.orthonormal.1 i]
  have hf_apply : ∀ (i : Fin 2) (x : E), f i x = (1 / 2 : ℝ) * ⟪b i, x⟫_ℝ := fun i x ↦ by
    change ⟪(1 / 2 : ℝ) • b i, x⟫_ℝ = _
    rw [real_inner_smul_left]
  have hφ_apply : ∀ (i : Fin 2) (φ : StrongDual ℝ E), φ (τ i) = (1 / 2 : ℝ) * φ (b i) :=
    fun i φ ↦ by
      change φ ((1 / 2 : ℝ) • b i) = _
      rw [map_smul, smul_eq_mul]
  have hS_quarter : ∀ (x : E) (φ : StrongDual ℝ E),
      φ (((1 / 4 : ℝ) • ContinuousLinearMap.id ℝ E) x) =
        ∫ α : Fin 2, f α x * φ (τ α) ∂(Measure.count : Measure (Fin 2)) := fun x φ ↦ by
    rw [integral_fintype Integrable.of_finite, Fin.sum_univ_two]
    simp only [Measure.real_def, Measure.count_singleton, ENNReal.toReal_one, one_smul,
      hf_apply, hφ_apply]
    have hx : x = ⟪b 0, x⟫_ℝ • b 0 + ⟪b 1, x⟫_ℝ • b 1 := by
      have hrepr := (b.sum_repr x).symm
      rw [Fin.sum_univ_two] at hrepr
      simpa [b.repr_apply_apply] using hrepr
    conv_lhs =>
      rw [smul_apply, ContinuousLinearMap.id_apply, hx, map_smul, map_add, map_smul, map_smul,
        smul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring
  obtain ⟨hB, hS⟩ := continuousFrameOp_eq_of_forall_dual_eq
    (μ := (Measure.count : Measure (Fin 2))) (f := f) (τ := τ)
    (S := (1 / 4 : ℝ) • ContinuousLinearMap.id ℝ E)
    (fun _ _ ↦ Integrable.of_finite) hS_quarter
  have htight : IsTightContinuousASF (Measure.count : Measure (Fin 2)) f τ :=
    isTightContinuousASF_iff.mpr ⟨hB, 1 / 4, by norm_num, hS⟩
  refine ⟨f, τ, fun i hz ↦ by have h := hτ_norm i; rw [hz, norm_zero] at h; norm_num at h,
    fun i hz ↦ ?_, htight.isContinuousASF, ?_, Integrable.of_finite, ?_⟩
  · have h := (LinearIsometryEquiv.norm_map (InnerProductSpace.toDual ℝ E) (τ i)).trans (hτ_norm i)
    rw [show InnerProductSpace.toDual ℝ E (τ i) = f i from rfl, hz, norm_zero] at h
    norm_num at h
  · have hlin : (((1 / 4 : ℝ) • ContinuousLinearMap.id ℝ E).toLinearMap) =
        RCLike.ofReal (K := ℝ) (1 / 4) • LinearMap.id := by simp
    rw [hS, hlin]; exact isDiagNonnegSpec_smul_id (by norm_num : (0 : ℝ) ≤ 1 / 4)
  · have h_eval : ∀ i j : Fin 2, f i (τ j) = (1 / 4 : ℝ) * ⟪b i, b j⟫_ℝ := fun i j ↦ by
      rw [hf_apply, show τ j = (1 / 2 : ℝ) • b j from rfl, real_inner_smul_right]; ring
    have h00 : f 0 (τ 0) = 1 / 4 := by
      rw [h_eval, real_inner_self_eq_norm_sq, b.orthonormal.1 0]; norm_num
    have h11 : f 1 (τ 1) = 1 / 4 := by
      rw [h_eval, real_inner_self_eq_norm_sq, b.orthonormal.1 1]; norm_num
    have h01 : f 0 (τ 1) = 0 := by
      rw [h_eval, b.orthonormal.2 (by decide : (0 : Fin 2) ≠ 1), mul_zero]
    have h10 : f 1 (τ 0) = 0 := by
      rw [h_eval, b.orthonormal.2 (by decide : (1 : Fin 2) ≠ 0), mul_zero]
    have hcpfp : continuousPFP (Measure.count : Measure (Fin 2)) f τ = 1 / 8 := by
      rw [continuousPFP_def, MeasureTheory.integral_prod _ Integrable.of_finite]
      simp [integral_fintype Integrable.of_finite, Fin.sum_univ_two, h00, h11, h01, h10]
      norm_num
    have hμ_two : (Measure.count : Measure (Fin 2)).real Set.univ = 2 := by
      simp [Measure.real_def]
    rw [hcpfp, hμ_two, finrank_euclideanSpace_fin]; norm_num

/-- Sharpness of `BddAbove` for the real-valued `sSup` upper bound in Theorem 5.4: when
`‖f_n(τ_m)‖^2` is unbounded on `ℕ × ℕ`, Lean's `Real.sSup_of_not_bddAbove` evaluates `sSup` to `0`
while `CPFP(f, τ) = 1`. -/
theorem continuousPFP_upper_bound_unbounded_sSup :
    ∃ (μ : Measure ℕ) (f : ℕ → StrongDual ℝ (EuclideanSpace ℝ (Fin 1)))
      (τ : ℕ → EuclideanSpace ℝ (Fin 1)),
      IsFiniteMeasure μ ∧ IsContinuousASF μ f τ ∧ (∀ n : ℕ, f n (τ n) = 1) ∧
      IsDiagNonnegSpec (continuousFrameOp μ f τ).toLinearMap ∧
      Integrable (fun p : ℕ × ℕ ↦ f p.1 (τ p.2) * f p.2 (τ p.1)) (μ.prod μ) ∧
      (μ.real Set.univ) ^ 2 * sSup (Set.range fun p : ℕ × ℕ ↦ ‖f p.1 (τ p.2)‖ ^ 2) <
        continuousPFP μ f τ := by
  let w : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1))
  let μ : Measure ℕ := Measure.sum fun n : ℕ ↦ w n • Measure.dirac n
  have hs1 : HasSum (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) 1 := by
    have hs := hasSum_geometric_of_lt_one (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    convert hs.mul_left (1 / 2 : ℝ) using 1
    · ext n; rw [pow_succ', mul_comm]
    · norm_num
  have hμ_univ : μ Set.univ = 1 := by
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_of_mem,
      Set.mem_univ, Pi.one_apply, smul_eq_mul, mul_one, w]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hs1.summable, hs1.tsum_eq,
      ENNReal.ofReal_one]
  have hfin : IsFiniteMeasure μ := ⟨by simp [hμ_univ]⟩
  have : IsFiniteMeasure μ := hfin
  have hμ_real : μ.real Set.univ = 1 := by simp [Measure.real, hμ_univ]
  let E := EuclideanSpace ℝ (Fin 1); let b := EuclideanSpace.basisFun (Fin 1) ℝ; let e₀ : E := b 0
  have he0_inner : ⟪e₀, e₀⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, b.orthonormal.1 0, one_pow]
  let f : ℕ → StrongDual ℝ E := fun n ↦ ((n : ℝ) + 1) • innerSL ℝ e₀
  let τ : ℕ → E := fun n ↦ (((n : ℝ) + 1)⁻¹) • e₀
  have heval : ∀ n m : ℕ, f n (τ m) = ((n : ℝ) + 1) * ((m : ℝ) + 1)⁻¹ := fun n m ↦ by
    simp only [f, τ, smul_apply, innerSL_apply_apply, map_smul, smul_eq_mul, he0_inner]; ring
  have hprod_one : ∀ p : ℕ × ℕ, f p.1 (τ p.2) * f p.2 (τ p.1) = 1 := fun ⟨n, m⟩ ↦ by
    rw [heval, heval]; field_simp [(by positivity : (n : ℝ) + 1 ≠ 0),
      (by positivity : (m : ℝ) + 1 ≠ 0)]
  have hconst : ∀ (x : E) (φ : StrongDual ℝ E) (n : ℕ), f n x * φ (τ n) = φ x := fun x φ n ↦ by
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    have hx : ⟪e₀, x⟫_ℝ • e₀ = x := by
      have hrepr := b.sum_repr x; rw [Fin.sum_univ_one] at hrepr
      rwa [show ⟪e₀, x⟫_ℝ = b.repr x 0 by simpa [e₀] using (b.repr_apply_apply x 0).symm]
    have h1 : f n x * φ (τ n) = ⟪e₀, x⟫_ℝ * φ e₀ := by
      simp only [f, τ, smul_apply, innerSL_apply_apply, map_smul, smul_eq_mul]
      calc ((n : ℝ) + 1) * ⟪e₀, x⟫_ℝ * (((n : ℝ) + 1)⁻¹ * φ e₀)
          = (((n : ℝ) + 1) * ((n : ℝ) + 1)⁻¹) * (⟪e₀, x⟫_ℝ * φ e₀) := by ring
        _ = ⟪e₀, x⟫_ℝ * φ e₀ := by rw [mul_inv_cancel₀ hn, one_mul]
    rw [h1, ← smul_eq_mul, ← map_smul, hx]
  obtain ⟨hB, hS⟩ := continuousFrameOp_eq_of_forall_dual_eq
    (μ := μ) (f := f) (τ := τ) (S := ContinuousLinearMap.id ℝ E)
    (fun x φ ↦ by simp_rw [hconst x φ]; exact integrable_const _)
    (fun x φ ↦ by
      rw [ContinuousLinearMap.id_apply]
      simp_rw [hconst x φ]
      simp [integral_const, hμ_real])
  have hnot_bdd : ¬ BddAbove (Set.range fun p : ℕ × ℕ ↦ ‖f p.1 (τ p.2)‖ ^ 2) := by
    rintro ⟨B, hBnd⟩; obtain ⟨n, hnB⟩ := exists_nat_gt B
    have hle := hBnd ⟨(n, 0), rfl⟩; dsimp only at hle; rw [heval] at hle
    have hval : ‖((n : ℝ) + 1) * ((0 : ℕ) + 1 : ℝ)⁻¹‖ ^ 2 = ((n : ℝ) + 1) ^ 2 := by
      simp [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
    rw [hval] at hle
    have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    nlinarith
  refine ⟨μ, f, τ, hfin, isContinuousASF_iff.mpr ⟨hB, hS ▸ Function.bijective_id⟩,
    fun n ↦ by rw [heval]; exact mul_inv_cancel₀ (by positivity), ?_, ?_, ?_⟩
  · have hid : (ContinuousLinearMap.id ℝ E).toLinearMap = ((1 : ℝ) : ℝ) • LinearMap.id := by simp
    rw [hS, hid]; exact isDiagNonnegSpec_smul_id zero_le_one
  · simp_rw [hprod_one]; exact integrable_const 1
  · rw [Real.sSup_of_not_bddAbove hnot_bdd, mul_zero, continuousPFP_def]
    simp_rw [hprod_one]
    have hprod_real : (μ.prod μ).real Set.univ = 1 := by
      rw [Measure.real_def, ← Set.univ_prod_univ, Measure.prod_prod, ENNReal.toReal_mul,
        ← Measure.real_def, hμ_real, mul_one]
    simp [integral_const, hprod_real]

/-- Equality `CPFP(f, τ) = μ(Ω)^2 / d` holds under `f_α(τ_α) = 1` (`0 < d`, `μ(Ω) ≠ 0`) iff
`(f, τ)` is a tight continuous ASF. -/
theorem continuousPFP_eq_lower_bound_iff_tight [FiniteDimensional 𝕜 X] {μ : Measure Ω}
    [SigmaFinite μ] {f : Ω → StrongDual 𝕜 X} {τ : Ω → X} (hd : 0 < Module.finrank 𝕜 X)
    (hμ : μ.real Set.univ ≠ 0) (hB : IsContinuousBesselFamily μ f τ) (hnorm : ∀ α, f α (τ α) = 1)
    (hint : Integrable (fun p : Ω × Ω ↦ f p.1 (τ p.2) * f p.2 (τ p.1)) (μ.prod μ))
    (hspec : IsDiagNonnegSpec (continuousFrameOp μ f τ).toLinearMap) :
    continuousPFP μ f τ = (μ.real Set.univ) ^ 2 / (Module.finrank 𝕜 X : ℝ) ↔
      IsTightContinuousASF μ f τ := by
  obtain ⟨_, htr⟩ := isFiniteMeasure_of_continuousBessel_eval_one hB hnorm
  have htr_ne : ∫ α, f α (τ α) ∂μ ≠ 0 := fun h0 ↦ hμ (htr.symm.trans (by rw [h0, map_zero]))
  have hiff := (firstOrderContinuous_integral_bound hd hB hint hspec).2.2.2 htr_ne
  rw [htr] at hiff; exact eq_comm.trans hiff

/-- Question 5.5 (lower bound equality): whether `CPFP(f, τ) = μ(Ω)^2 / d` holds iff `(f, τ)` is
a tight continuous ASF across all `σ`-finite measure spaces `(Ω, μ)` (`0 < μ(Ω)`). -/
def ContinuousPFPEqualityCharacterization.{u, v, w} : Prop :=
  ∀ {𝕜 : Type u} {X : Type v} {Ω : Type w} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X] [MeasurableSpace Ω] (μ : Measure Ω) [SigmaFinite μ]
    (f : Ω → StrongDual 𝕜 X) (τ : Ω → X), 0 < Module.finrank 𝕜 X → μ.real Set.univ ≠ 0 →
    IsContinuousBesselFamily μ f τ → (∀ α, f α (τ α) = 1) →
    Integrable (fun p : Ω × Ω ↦ f p.1 (τ p.2) * f p.2 (τ p.1)) (μ.prod μ) →
    IsDiagNonnegSpec (continuousFrameOp μ f τ).toLinearMap →
    (continuousPFP μ f τ = (μ.real Set.univ) ^ 2 / (Module.finrank 𝕜 X : ℝ) ↔
      IsTightContinuousASF μ f τ)

theorem continuousPFPEqualityCharacterization_def.{u, v, w} :
    ContinuousPFPEqualityCharacterization.{u, v, w} = ∀ {𝕜 : Type u} {X : Type v} {Ω : Type w}
      [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X]
      [MeasurableSpace Ω] (μ : Measure Ω) [SigmaFinite μ] (f : Ω → StrongDual 𝕜 X) (τ : Ω → X),
      0 < Module.finrank 𝕜 X → μ.real Set.univ ≠ 0 → IsContinuousBesselFamily μ f τ →
      (∀ α, f α (τ α) = 1) → Integrable (fun p : Ω × Ω ↦ f p.1 (τ p.2) * f p.2 (τ p.1)) (μ.prod μ) →
      IsDiagNonnegSpec (continuousFrameOp μ f τ).toLinearMap →
      (continuousPFP μ f τ = (μ.real Set.univ) ^ 2 / (Module.finrank 𝕜 X : ℝ) ↔
        IsTightContinuousASF μ f τ) := by rfl

@[simp, grind =] theorem continuousPFPEqualityCharacterization_iff.{u, v, w} :
    ContinuousPFPEqualityCharacterization.{u, v, w} ↔ ∀ {𝕜 : Type u} {X : Type v} {Ω : Type w}
      [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X]
      [MeasurableSpace Ω] (μ : Measure Ω) [SigmaFinite μ] (f : Ω → StrongDual 𝕜 X) (τ : Ω → X),
      0 < Module.finrank 𝕜 X → μ.real Set.univ ≠ 0 → IsContinuousBesselFamily μ f τ →
      (∀ α, f α (τ α) = 1) → Integrable (fun p : Ω × Ω ↦ f p.1 (τ p.2) * f p.2 (τ p.1)) (μ.prod μ) →
      IsDiagNonnegSpec (continuousFrameOp μ f τ).toLinearMap →
      (continuousPFP μ f τ = (μ.real Set.univ) ^ 2 / (Module.finrank 𝕜 X : ℝ) ↔
        IsTightContinuousASF μ f τ) := by rfl

/-- Resolution of Question 5.5 for the lower bound of Theorem 5.4 under `0 < μ(Ω)`. -/
theorem continuousPFPEqualityCharacterization.{u, v, w} :
    ContinuousPFPEqualityCharacterization.{u, v, w} := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ hd hμ hB hnorm hint hspec
  exact continuousPFP_eq_lower_bound_iff_tight hd hμ hB hnorm hint hspec

end ContinuousPFP

/-! ### Continuous frame correlation and continuous Grassmannian frames -/

section ContinuousGrassmannian
variable {𝕜 X Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Continuous frame correlation `M(f, τ) = sup_{α ≠ β} ‖f_α(τ_β)‖` (Definition 5.6). -/
noncomputable def continuousFrameCorrelation (f : Ω → StrongDual 𝕜 X) (τ : Ω → X) : ℝ :=
  continuousOffDiagSup (fun α β ↦ ‖f α (τ β)‖)

theorem continuousFrameCorrelation_def (f : Ω → StrongDual 𝕜 X) (τ : Ω → X) :
    continuousFrameCorrelation f τ = continuousOffDiagSup (fun α β ↦ ‖f α (τ β)‖) := by rfl

@[simp, grind =] theorem continuousFrameCorrelation_eq (f : Ω → StrongDual 𝕜 X) (τ : Ω → X) :
    continuousFrameCorrelation f τ = continuousOffDiagSup (fun α β ↦ ‖f α (τ β)‖) := by rfl

variable [MeasurableSpace Ω]

/-- Admissibility predicate for unit-norm normalized continuous ASFs with diagonalizable
nonnegative frame operator and product-integrable cross-correlations (Definition 5.7). -/
def IsUnitDiagNonnegContinuousASF (μ : Measure Ω) (f : Ω → StrongDual 𝕜 X) (τ : Ω → X) : Prop :=
  IsContinuousASF μ f τ ∧ (∀ α, ‖f α‖ = 1) ∧ (∀ α, ‖τ α‖ = 1) ∧ (∀ α, f α (τ α) = 1) ∧
    IsDiagNonnegSpec (continuousFrameOp μ f τ).toLinearMap ∧
    Integrable (fun p : Ω × Ω ↦ f p.1 (τ p.2) * f p.2 (τ p.1)) (μ.prod μ)

theorem isUnitDiagNonnegContinuousASF_def (μ : Measure Ω) (f : Ω → StrongDual 𝕜 X) (τ : Ω → X) :
    IsUnitDiagNonnegContinuousASF μ f τ = (IsContinuousASF μ f τ ∧ (∀ α, ‖f α‖ = 1) ∧
      (∀ α, ‖τ α‖ = 1) ∧ (∀ α, f α (τ α) = 1) ∧
      IsDiagNonnegSpec (continuousFrameOp μ f τ).toLinearMap ∧
      Integrable (fun p : Ω × Ω ↦ f p.1 (τ p.2) * f p.2 (τ p.1)) (μ.prod μ)) := by rfl

@[simp, grind =] theorem isUnitDiagNonnegContinuousASF_iff {μ : Measure Ω}
    {f : Ω → StrongDual 𝕜 X} {τ : Ω → X} : IsUnitDiagNonnegContinuousASF μ f τ ↔
      IsContinuousASF μ f τ ∧ (∀ α, ‖f α‖ = 1) ∧ (∀ α, ‖τ α‖ = 1) ∧ (∀ α, f α (τ α) = 1) ∧
        IsDiagNonnegSpec (continuousFrameOp μ f τ).toLinearMap ∧
        Integrable (fun p : Ω × Ω ↦ f p.1 (τ p.2) * f p.2 (τ p.1)) (μ.prod μ) := by rfl

/-- Continuous Grassmannian frame for `X` on `(Ω, μ)` (Definition 5.7). -/
def IsContinuousGrassmannianFrame (μ : Measure Ω) (f : Ω → StrongDual 𝕜 X) (τ : Ω → X) : Prop :=
  IsUnitDiagNonnegContinuousASF μ f τ ∧ continuousFrameCorrelation f τ =
    sInf {c : ℝ | ∃ (g : Ω → StrongDual 𝕜 X) (ω : Ω → X),
      IsUnitDiagNonnegContinuousASF μ g ω ∧ continuousFrameCorrelation g ω = c}

theorem isContinuousGrassmannianFrame_def (μ : Measure Ω) (f : Ω → StrongDual 𝕜 X) (τ : Ω → X) :
    IsContinuousGrassmannianFrame μ f τ = (IsUnitDiagNonnegContinuousASF μ f τ ∧
      continuousFrameCorrelation f τ = sInf {c : ℝ | ∃ (g : Ω → StrongDual 𝕜 X) (ω : Ω → X),
        IsUnitDiagNonnegContinuousASF μ g ω ∧ continuousFrameCorrelation g ω = c}) := by rfl

@[simp, grind =] theorem isContinuousGrassmannianFrame_iff {μ : Measure Ω}
    {f : Ω → StrongDual 𝕜 X} {τ : Ω → X} : IsContinuousGrassmannianFrame μ f τ ↔
      IsUnitDiagNonnegContinuousASF μ f τ ∧ continuousFrameCorrelation f τ =
        sInf {c : ℝ | ∃ (g : Ω → StrongDual 𝕜 X) (ω : Ω → X),
          IsUnitDiagNonnegContinuousASF μ g ω ∧ continuousFrameCorrelation g ω = c} := by rfl

/-- Equivalence of `IsContinuousGrassmannianFrame` with universal minimality of
`continuousFrameCorrelation`. -/
theorem isContinuousGrassmannianFrame_iff_forall_le {μ : Measure Ω}
    {f : Ω → StrongDual 𝕜 X} {τ : Ω → X} :
    IsContinuousGrassmannianFrame μ f τ ↔ IsUnitDiagNonnegContinuousASF μ f τ ∧
      ∀ (g : Ω → StrongDual 𝕜 X) (ω : Ω → X), IsUnitDiagNonnegContinuousASF μ g ω →
        continuousFrameCorrelation f τ ≤ continuousFrameCorrelation g ω := by
  rw [isContinuousGrassmannianFrame_def]; refine and_congr_right fun hf ↦ ?_
  set S : Set ℝ := {c : ℝ | ∃ (g : Ω → StrongDual 𝕜 X) (ω : Ω → X),
    IsUnitDiagNonnegContinuousASF μ g ω ∧ continuousFrameCorrelation g ω = c}
  have hbdd : BddBelow S := ⟨0, fun _ ⟨g, ω, hg, hEq⟩ ↦
    hEq ▸ continuousOffDiagSup_nonneg_of_unit hg.2.1 hg.2.2.1⟩
  have hmem_f : continuousFrameCorrelation f τ ∈ S := ⟨f, τ, hf, rfl⟩
  exact ⟨fun heq g ω hg ↦ heq ▸ csInf_le hbdd ⟨g, ω, hg, rfl⟩,
    fun hmin ↦ le_antisymm (le_csInf ⟨_, hmem_f⟩ fun _ ⟨g, ω, hg, hEq⟩ ↦ hEq ▸ hmin g ω hg)
      (csInf_le hbdd hmem_f)⟩

/-- Open question (Question 5.8): whether every finite measure space `(Ω, μ)` admitting a
measurable `d`-cell partition of positive-measure parts admits a continuous Grassmannian frame on
`X` (`0 < d`). -/
def ContinuousGrassmannianExistenceClassification.{u, v, w} : Prop :=
  ∀ {𝕜 : Type u} {X : Type v} {Ω : Type w} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X] [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ], 0 < Module.finrank 𝕜 X →
    (∃ (Ω_set : Fin (Module.finrank 𝕜 X) → Set Ω), (∀ j, MeasurableSet (Ω_set j)) ∧
      (Pairwise fun j k ↦ Disjoint (Ω_set j) (Ω_set k)) ∧ (⋃ j, Ω_set j) = Set.univ ∧
      ∀ j, 0 < μ (Ω_set j)) →
    ∃ (f : Ω → StrongDual 𝕜 X) (τ : Ω → X), IsContinuousGrassmannianFrame μ f τ

theorem continuousGrassmannianExistenceClassification_def.{u, v, w} :
    ContinuousGrassmannianExistenceClassification.{u, v, w} = ∀ {𝕜 : Type u} {X : Type v}
      {Ω : Type w} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X]
      [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ], 0 < Module.finrank 𝕜 X →
      (∃ (Ω_set : Fin (Module.finrank 𝕜 X) → Set Ω), (∀ j, MeasurableSet (Ω_set j)) ∧
        (Pairwise fun j k ↦ Disjoint (Ω_set j) (Ω_set k)) ∧ (⋃ j, Ω_set j) = Set.univ ∧
        ∀ j, 0 < μ (Ω_set j)) →
      ∃ (f : Ω → StrongDual 𝕜 X) (τ : Ω → X), IsContinuousGrassmannianFrame μ f τ := by rfl

@[simp, grind =] theorem continuousGrassmannianExistenceClassification_iff.{u, v, w} :
    ContinuousGrassmannianExistenceClassification.{u, v, w} ↔ ∀ {𝕜 : Type u} {X : Type v}
      {Ω : Type w} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X]
      [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ], 0 < Module.finrank 𝕜 X →
      (∃ (Ω_set : Fin (Module.finrank 𝕜 X) → Set Ω), (∀ j, MeasurableSet (Ω_set j)) ∧
        (Pairwise fun j k ↦ Disjoint (Ω_set j) (Ω_set k)) ∧ (⋃ j, Ω_set j) = Set.univ ∧
        ∀ j, 0 < μ (Ω_set j)) →
      ∃ (f : Ω → StrongDual 𝕜 X) (τ : Ω → X), IsContinuousGrassmannianFrame μ f τ := by rfl

end ContinuousGrassmannian

/-! ### Equiangular continuous ASFs, continuous Banach Zauner problem, and Welch equality -/

section ContinuousEquiangularAndZauner
variable {𝕜 X Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- A pair `(f, τ)` is `γ`-equiangular if `0 ≤ γ` and `‖f_α(τ_β)‖ = γ` for all `α ≠ β`
(Definition 5.9). -/
def IsContinuousEquiangular (f : Ω → StrongDual 𝕜 X) (τ : Ω → X) (γ : ℝ) : Prop :=
  0 ≤ γ ∧ ∀ α β : Ω, α ≠ β → ‖f α (τ β)‖ = γ

theorem isContinuousEquiangular_def (f : Ω → StrongDual 𝕜 X) (τ : Ω → X) (γ : ℝ) :
    IsContinuousEquiangular f τ γ = (0 ≤ γ ∧ ∀ α β : Ω, α ≠ β → ‖f α (τ β)‖ = γ) := by rfl

@[simp, grind =] theorem isContinuousEquiangular_iff {f : Ω → StrongDual 𝕜 X} {τ : Ω → X}
    {γ : ℝ} : IsContinuousEquiangular f τ γ ↔
      0 ≤ γ ∧ ∀ α β : Ω, α ≠ β → ‖f α (τ β)‖ = γ := by rfl

/-- Continuous Banach-space Zauner frame property on `(Ω, μ)` for a complex normed space `E`
(Conjecture 5.10). -/
def AdmitsContinuousBanachZaunerFrame {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] : Prop :=
  ∃ (f : Ω → StrongDual ℂ E) (τ : Ω → E) (γ : ℝ), IsTightContinuousASF μ f τ ∧
    IsDiagNonnegSpec (continuousFrameOp μ f τ).toLinearMap ∧
    (∀ α, ‖f α‖ = 1 ∧ ‖τ α‖ = 1 ∧ f α (τ α) = 1) ∧
    Integrable (fun p : Ω × Ω ↦ f p.1 (τ p.2) * f p.2 (τ p.1)) (μ.prod μ) ∧
    IsContinuousEquiangular f τ γ

theorem admitsContinuousBanachZaunerFrame_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] : AdmitsContinuousBanachZaunerFrame μ E =
      ∃ (f : Ω → StrongDual ℂ E) (τ : Ω → E) (γ : ℝ), IsTightContinuousASF μ f τ ∧
        IsDiagNonnegSpec (continuousFrameOp μ f τ).toLinearMap ∧
        (∀ α, ‖f α‖ = 1 ∧ ‖τ α‖ = 1 ∧ f α (τ α) = 1) ∧
        Integrable (fun p : Ω × Ω ↦ f p.1 (τ p.2) * f p.2 (τ p.1)) (μ.prod μ) ∧
        IsContinuousEquiangular f τ γ := by rfl

@[simp, grind =] theorem admitsContinuousBanachZaunerFrame_iff {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] :
    AdmitsContinuousBanachZaunerFrame μ E ↔ ∃ (f : Ω → StrongDual ℂ E) (τ : Ω → E) (γ : ℝ),
      IsTightContinuousASF μ f τ ∧ IsDiagNonnegSpec (continuousFrameOp μ f τ).toLinearMap ∧
      (∀ α, ‖f α‖ = 1 ∧ ‖τ α‖ = 1 ∧ f α (τ α) = 1) ∧
      Integrable (fun p : Ω × Ω ↦ f p.1 (τ p.2) * f p.2 (τ p.1)) (μ.prod μ) ∧
      IsContinuousEquiangular f τ γ := by rfl

/-- Every measure space `(Ω, μ)` of total measure `d^2` and every `d`-dimensional complex normed
space `E` satisfy `AdmitsContinuousBanachZaunerFrame μ E`. -/
def IsContinuousBanachZaunerDimension.{u, w} (d : ℕ) : Prop :=
  ∀ (Ω : Type w) [MeasurableSpace Ω] (μ : Measure Ω), μ.real Set.univ = (d : ℝ) ^ 2 →
    ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E],
      Module.finrank ℂ E = d → AdmitsContinuousBanachZaunerFrame μ E

theorem isContinuousBanachZaunerDimension_def.{u, w} (d : ℕ) :
    IsContinuousBanachZaunerDimension.{u, w} d = (∀ (Ω : Type w) [MeasurableSpace Ω]
      (μ : Measure Ω), μ.real Set.univ = (d : ℝ) ^ 2 → ∀ (E : Type u) [NormedAddCommGroup E]
      [NormedSpace ℂ E] [FiniteDimensional ℂ E],
      Module.finrank ℂ E = d → AdmitsContinuousBanachZaunerFrame μ E) := by rfl

@[simp, grind =] theorem isContinuousBanachZaunerDimension_iff.{u, w} {d : ℕ} :
    IsContinuousBanachZaunerDimension.{u, w} d ↔ ∀ (Ω : Type w) [MeasurableSpace Ω]
      (μ : Measure Ω), μ.real Set.univ = (d : ℝ) ^ 2 → ∀ (E : Type u) [NormedAddCommGroup E]
      [NormedSpace ℂ E] [FiniteDimensional ℂ E],
      Module.finrank ℂ E = d → AdmitsContinuousBanachZaunerFrame μ E := by rfl

/-- Open conjecture (Conjecture 5.10, continuous Zauner's conjecture for Banach spaces): for every
positive integer `d`, `IsContinuousBanachZaunerDimension d` holds. -/
def ContinuousBanachZaunerStatement.{u, w} : Prop :=
  ∀ d : ℕ, 0 < d → IsContinuousBanachZaunerDimension.{u, w} d

theorem continuousBanachZaunerStatement_def.{u, w} : ContinuousBanachZaunerStatement.{u, w} =
    ∀ d : ℕ, 0 < d → IsContinuousBanachZaunerDimension.{u, w} d := by rfl

@[simp, grind =] theorem continuousBanachZaunerStatement_iff.{u, w} :
    ContinuousBanachZaunerStatement.{u, w} ↔
      ∀ d : ℕ, 0 < d → IsContinuousBanachZaunerDimension.{u, w} d := by rfl

/-- Every measure space `(Ω, μ)` of total measure `1` and every `1`-dimensional complex normed
space `E` satisfy `AdmitsContinuousBanachZaunerFrame μ E`. -/
theorem admitsContinuousBanachZaunerFrame_of_finrank_one {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (hμ : μ.real Set.univ = 1) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] (hd : Module.finrank ℂ E = 1) :
    AdmitsContinuousBanachZaunerFrame μ E := by
  have hfin : IsFiniteMeasure μ := ⟨by
    by_contra htop; rw [not_lt, top_le_iff] at htop; simp [Measure.real, htop] at hμ⟩
  have : IsFiniteMeasure μ := hfin
  obtain ⟨b, hb⟩ := TauCeti.exists_isAuerbach_basis (𝕜 := ℂ) (E := E)
  let i₀ : Fin (Module.finrank ℂ E) := ⟨0, by omega⟩
  let f₀ : StrongDual ℂ E := (b.coord i₀).toContinuousLinearMap; let τ₀ : E := b i₀
  have hrepr : ∀ x : E, f₀ x • τ₀ = x := fun x ↦ by
    have huniv : (Finset.univ : Finset (Fin (Module.finrank ℂ E))) = {i₀} := by
      ext i; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff, Fin.ext_iff, i₀]
      have := i.isLt; omega
    have hsum := b.sum_repr x; rwa [huniv, Finset.sum_singleton] at hsum
  let f : Ω → StrongDual ℂ E := fun _ ↦ f₀; let τ : Ω → E := fun _ ↦ τ₀
  have hconst : ∀ (x : E) (φ : StrongDual ℂ E) (α : Ω), f α x * φ (τ α) = φ x := fun x φ _ ↦ by
    change f₀ x * φ τ₀ = φ x; rw [← smul_eq_mul, ← map_smul, hrepr]
  obtain ⟨hB, hS⟩ := continuousFrameOp_eq_of_forall_dual_eq
    (μ := μ) (f := f) (τ := τ) (S := ContinuousLinearMap.id ℂ E)
    (fun x φ ↦ by simp_rw [hconst x φ]; exact integrable_const _)
    (fun x φ ↦ by
      rw [ContinuousLinearMap.id_apply]
      simp_rw [hconst x φ]
      simp [integral_const, hμ])
  have h1 : f₀ τ₀ = 1 := hb.isAuerbachSystem.apply_self i₀
  refine ⟨f, τ, 1, isTightContinuousASF_iff.mpr ⟨hB, 1, one_ne_zero, by simp [hS]⟩, ?_,
    fun _ ↦ ⟨hb.norm_coord i₀, hb.norm_apply i₀, h1⟩,
    by simp_rw [show ∀ p : Ω × Ω, f p.1 (τ p.2) * f p.2 (τ p.1) = 1 from
      fun _ ↦ by simp [f, τ, h1]]; exact integrable_const 1,
    ⟨zero_le_one, fun _ _ _ ↦ by simp [f, τ, h1]⟩⟩
  have hid : (ContinuousLinearMap.id ℂ E).toLinearMap = ((1 : ℝ) : ℂ) • LinearMap.id := by simp
  rw [hS, hid]; exact isDiagNonnegSpec_smul_id zero_le_one

/-- Unconditional verification of `IsContinuousBanachZaunerDimension 1`. -/
theorem isContinuousBanachZaunerDimension_one.{u, w} :
    IsContinuousBanachZaunerDimension.{u, w} 1 := fun _ _ _ hμ _ _ _ _ hd ↦
  admitsContinuousBanachZaunerFrame_of_finrank_one (by simpa using hμ) hd

/-- Continuous Grassmannian Welch lower bound (Theorem 5.11, `(\ref{CEQUIANGULARINEQUALITY})`). -/
theorem continuousGrassmannian_welch_lower_bound [FiniteDimensional 𝕜 X] [MeasurableSpace Ω]
    {μ : Measure Ω} [SigmaFinite μ] {f : Ω → StrongDual 𝕜 X} {τ : Ω → X}
    (hd : 0 < Module.finrank 𝕜 X) (hΔ : MeasurableSet (Set.diagonal Ω))
    (hcompl : 0 < (μ.prod μ) (Set.diagonal Ω)ᶜ) (h : IsUnitDiagNonnegContinuousASF μ f τ) :
    Real.sqrt (((μ.real Set.univ) ^ 2 / (Module.finrank 𝕜 X : ℝ) -
        (μ.prod μ).real (Set.diagonal Ω)) / (μ.prod μ).real (Set.diagonal Ω)ᶜ) ≤
      continuousFrameCorrelation f τ := by
  have hB : IsContinuousBesselFamily μ f τ := (isContinuousASF_iff.mp h.1).1
  obtain ⟨hfin, _⟩ := isFiniteMeasure_of_continuousBessel_eval_one hB h.2.2.2.1
  have : IsFiniteMeasure μ := hfin
  have hc_pos : 0 < (μ.prod μ).real (Set.diagonal Ω)ᶜ :=
    ENNReal.toReal_pos hcompl.ne' (measure_ne_top _ _)
  by_cases hdiag_le :
      (μ.prod μ).real (Set.diagonal Ω) ≤ (μ.real Set.univ) ^ 2 / (Module.finrank 𝕜 X : ℝ)
  · exact (firstOrderContinuous_normalized_bound hd hΔ hcompl hB h.2.2.2.1 h.2.2.2.2.2
      h.2.2.2.2.1 (bddAbove_offDiag_norm_of_unit h.2.1 h.2.2.1)).2 hdiag_le
  · push Not at hdiag_le
    have hnonpos : ((μ.real Set.univ) ^ 2 / (Module.finrank 𝕜 X : ℝ) -
        (μ.prod μ).real (Set.diagonal Ω)) / (μ.prod μ).real (Set.diagonal Ω)ᶜ ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hc_pos.le
    rw [Real.sqrt_eq_zero_of_nonpos hnonpos]
    exact continuousOffDiagSup_nonneg_of_unit h.2.1 h.2.2.1

/-- If `(f, τ)` is `c`-equiangular and `0 < (μ × μ)((Ω × Ω) \ Δ)`, then `M(f, τ) = c`. -/
theorem continuousFrameCorrelation_eq_of_equiangular [MeasurableSpace Ω] {μ : Measure Ω}
    (hcompl : 0 < (μ.prod μ) (Set.diagonal Ω)ᶜ) {f : Ω → StrongDual 𝕜 X} {τ : Ω → X}
    {c : ℝ} (heq : IsContinuousEquiangular f τ c) : continuousFrameCorrelation f τ = c := by
  obtain ⟨α₀, β₀, h₀⟩ := exists_ne_of_compl_diag_pos hcompl
  have hbdd : BddAbove (Function.uncurry (fun α β ↦ ‖f α (τ β)‖) '' {p : Ω × Ω | p.1 ≠ p.2}) :=
    ⟨c, fun _ ⟨⟨α, β⟩, hne, hr⟩ ↦ hr ▸ (heq.2 α β hne).le⟩
  rw [continuousFrameCorrelation_eq]
  exact le_antisymm (continuousOffDiagSup_le ⟨α₀, β₀, h₀⟩ fun α β hαβ ↦ (heq.2 α β hαβ).le)
    ((heq.2 α₀ β₀ h₀).symm.trans_le (le_continuousOffDiagSup hbdd h₀))

/-- Every `γ`-equiangular `IsUnitDiagNonnegContinuousASF` attains equality in Theorem 5.11 and is
a continuous Grassmannian frame. -/
theorem isContinuousGrassmannianFrame_of_equiangular_welch [FiniteDimensional 𝕜 X]
    [MeasurableSpace Ω] {μ : Measure Ω} [SigmaFinite μ] {f : Ω → StrongDual 𝕜 X} {τ : Ω → X}
    (hd : 0 < Module.finrank 𝕜 X) (hΔ : MeasurableSet (Set.diagonal Ω))
    (hcompl : 0 < (μ.prod μ) (Set.diagonal Ω)ᶜ) (hadm : IsUnitDiagNonnegContinuousASF μ f τ)
    (heq : IsContinuousEquiangular f τ
      (Real.sqrt (((μ.real Set.univ) ^ 2 / (Module.finrank 𝕜 X : ℝ) -
        (μ.prod μ).real (Set.diagonal Ω)) / (μ.prod μ).real (Set.diagonal Ω)ᶜ))) :
    continuousFrameCorrelation f τ =
        Real.sqrt (((μ.real Set.univ) ^ 2 / (Module.finrank 𝕜 X : ℝ) -
          (μ.prod μ).real (Set.diagonal Ω)) / (μ.prod μ).real (Set.diagonal Ω)ᶜ) ∧
      IsContinuousGrassmannianFrame μ f τ := by
  have hcorr := continuousFrameCorrelation_eq_of_equiangular hcompl heq
  refine ⟨hcorr, isContinuousGrassmannianFrame_iff_forall_le.mpr ⟨hadm, fun g ω hg ↦ ?_⟩⟩
  rw [hcorr]; exact continuousGrassmannian_welch_lower_bound hd hΔ hcompl hg

/-- Open question (Question 5.12(i)): whether `M(f, τ) = γ` implies `(f, τ)` is `γ`-equiangular. -/
def ContinuousEquiangularEqualityCharacterization.{u, v, w} : Prop :=
  ∀ {𝕜 : Type u} {X : Type v} {Ω : Type w} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X] [MeasurableSpace Ω] (μ : Measure Ω) [SigmaFinite μ]
    (f : Ω → StrongDual 𝕜 X) (τ : Ω → X), 0 < Module.finrank 𝕜 X →
    MeasurableSet (Set.diagonal Ω) → 0 < (μ.prod μ) (Set.diagonal Ω)ᶜ →
    IsUnitDiagNonnegContinuousASF μ f τ →
    continuousFrameCorrelation f τ = Real.sqrt (((μ.real Set.univ) ^ 2 / (Module.finrank 𝕜 X : ℝ) -
      (μ.prod μ).real (Set.diagonal Ω)) / (μ.prod μ).real (Set.diagonal Ω)ᶜ) →
    IsContinuousEquiangular f τ (Real.sqrt (((μ.real Set.univ) ^ 2 / (Module.finrank 𝕜 X : ℝ) -
      (μ.prod μ).real (Set.diagonal Ω)) / (μ.prod μ).real (Set.diagonal Ω)ᶜ))

theorem continuousEquiangularEqualityCharacterization_def.{u, v, w} :
    ContinuousEquiangularEqualityCharacterization.{u, v, w} = ∀ {𝕜 : Type u} {X : Type v}
      {Ω : Type w} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X]
      [MeasurableSpace Ω] (μ : Measure Ω) [SigmaFinite μ] (f : Ω → StrongDual 𝕜 X) (τ : Ω → X),
      0 < Module.finrank 𝕜 X → MeasurableSet (Set.diagonal Ω) → 0 < (μ.prod μ) (Set.diagonal Ω)ᶜ →
      IsUnitDiagNonnegContinuousASF μ f τ →
      continuousFrameCorrelation f τ = Real.sqrt (((μ.real Set.univ) ^ 2 /
        (Module.finrank 𝕜 X : ℝ) - (μ.prod μ).real (Set.diagonal Ω)) /
        (μ.prod μ).real (Set.diagonal Ω)ᶜ) →
      IsContinuousEquiangular f τ (Real.sqrt (((μ.real Set.univ) ^ 2 / (Module.finrank 𝕜 X : ℝ) -
        (μ.prod μ).real (Set.diagonal Ω)) / (μ.prod μ).real (Set.diagonal Ω)ᶜ)) := by rfl

@[simp, grind =] theorem continuousEquiangularEqualityCharacterization_iff.{u, v, w} :
    ContinuousEquiangularEqualityCharacterization.{u, v, w} ↔ ∀ {𝕜 : Type u} {X : Type v}
      {Ω : Type w} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X]
      [MeasurableSpace Ω] (μ : Measure Ω) [SigmaFinite μ] (f : Ω → StrongDual 𝕜 X) (τ : Ω → X),
      0 < Module.finrank 𝕜 X → MeasurableSet (Set.diagonal Ω) → 0 < (μ.prod μ) (Set.diagonal Ω)ᶜ →
      IsUnitDiagNonnegContinuousASF μ f τ →
      continuousFrameCorrelation f τ = Real.sqrt (((μ.real Set.univ) ^ 2 /
        (Module.finrank 𝕜 X : ℝ) - (μ.prod μ).real (Set.diagonal Ω)) /
        (μ.prod μ).real (Set.diagonal Ω)ᶜ) →
      IsContinuousEquiangular f τ (Real.sqrt (((μ.real Set.univ) ^ 2 / (Module.finrank 𝕜 X : ℝ) -
        (μ.prod μ).real (Set.diagonal Ω)) / (μ.prod μ).real (Set.diagonal Ω)ᶜ)) := by rfl

/-- Open question (Question 5.12(ii)): whether equality in the continuous Grassmannian Welch bound
entails a non-trivial relation `R(μ(Ω), dim(X))` between total measure and ambient dimension. -/
def ContinuousEquiangularMeasureDimensionRelation.{u, v, w} : Prop :=
  ∃ R : ℝ → ℕ → Prop, (∀ d : ℕ, 0 < d → ∃ m : ℝ, 0 < m ∧ ¬ R m d) ∧
    ∀ {𝕜 : Type u} {X : Type v} {Ω : Type w} [RCLike 𝕜] [NormedAddCommGroup X]
      [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X] [MeasurableSpace Ω] (μ : Measure Ω) [SigmaFinite μ]
      (f : Ω → StrongDual 𝕜 X) (τ : Ω → X), 0 < Module.finrank 𝕜 X →
      MeasurableSet (Set.diagonal Ω) → 0 < (μ.prod μ) (Set.diagonal Ω)ᶜ →
      IsUnitDiagNonnegContinuousASF μ f τ →
      continuousFrameCorrelation f τ = Real.sqrt (((μ.real Set.univ) ^ 2 /
        (Module.finrank 𝕜 X : ℝ) - (μ.prod μ).real (Set.diagonal Ω)) /
        (μ.prod μ).real (Set.diagonal Ω)ᶜ) → R (μ.real Set.univ) (Module.finrank 𝕜 X)

theorem continuousEquiangularMeasureDimensionRelation_def.{u, v, w} :
    ContinuousEquiangularMeasureDimensionRelation.{u, v, w} = ∃ R : ℝ → ℕ → Prop,
      (∀ d : ℕ, 0 < d → ∃ m : ℝ, 0 < m ∧ ¬ R m d) ∧ ∀ {𝕜 : Type u} {X : Type v} {Ω : Type w}
        [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X]
        [MeasurableSpace Ω] (μ : Measure Ω) [SigmaFinite μ] (f : Ω → StrongDual 𝕜 X) (τ : Ω → X),
        0 < Module.finrank 𝕜 X → MeasurableSet (Set.diagonal Ω) →
        0 < (μ.prod μ) (Set.diagonal Ω)ᶜ → IsUnitDiagNonnegContinuousASF μ f τ →
        continuousFrameCorrelation f τ = Real.sqrt (((μ.real Set.univ) ^ 2 /
          (Module.finrank 𝕜 X : ℝ) - (μ.prod μ).real (Set.diagonal Ω)) /
          (μ.prod μ).real (Set.diagonal Ω)ᶜ) → R (μ.real Set.univ) (Module.finrank 𝕜 X) := by rfl

@[simp, grind =] theorem continuousEquiangularMeasureDimensionRelation_iff.{u, v, w} :
    ContinuousEquiangularMeasureDimensionRelation.{u, v, w} ↔ ∃ R : ℝ → ℕ → Prop,
      (∀ d : ℕ, 0 < d → ∃ m : ℝ, 0 < m ∧ ¬ R m d) ∧ ∀ {𝕜 : Type u} {X : Type v} {Ω : Type w}
        [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X]
        [MeasurableSpace Ω] (μ : Measure Ω) [SigmaFinite μ] (f : Ω → StrongDual 𝕜 X) (τ : Ω → X),
        0 < Module.finrank 𝕜 X → MeasurableSet (Set.diagonal Ω) →
        0 < (μ.prod μ) (Set.diagonal Ω)ᶜ → IsUnitDiagNonnegContinuousASF μ f τ →
        continuousFrameCorrelation f τ = Real.sqrt (((μ.real Set.univ) ^ 2 /
          (Module.finrank 𝕜 X : ℝ) - (μ.prod μ).real (Set.diagonal Ω)) /
          (μ.prod μ).real (Set.diagonal Ω)ᶜ) → R (μ.real Set.univ) (Module.finrank 𝕜 X) := by rfl

end ContinuousEquiangularAndZauner

end Papers.arxiv_2201_00980
