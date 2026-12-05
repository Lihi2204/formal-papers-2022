module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masako Kishida, "Risk-Aware Stability,
   Ultimate Boundedness, and Positive Invariance", arXiv:2204.07329 (v1),
   https://arxiv.org/abs/2204.07329, DOI: https://doi.org/10.1109/TAC.2023.3301817. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.Optimization.DistributionallyRobust.WassersteinTailRisk
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Group.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Papers.arxiv_2204_07329.Defs
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def

/-!
# Preliminaries: CVaR Properties, Coherence, and Quadratic Splitting Inequalities

Formalization of Section II-B (Definition 2.1, Proposition 2.5) and Section II-C (Lemma 2.6) of
Masako Kishida, *"Risk-Aware Stability, Ultimate Boundedness, and Positive Invariance"*
(`arXiv:2204.07329v1`).

## Main declarations

- `Papers.arxiv_2204_07329.cvar_eq_rvExpectedShortfall`: Equivalence between the Rockafellar–
  Uryasev infimum formula `cvar` (`Definition 2.1`) and `ProbabilityTheory.rvExpectedShortfall`.
- `Papers.arxiv_2204_07329.worstCaseCVaR_subadditive`,
  `Papers.arxiv_2204_07329.worstCaseCVaR_posHom`,
  `Papers.arxiv_2204_07329.worstCaseCVaR_monotone`,
  `Papers.arxiv_2204_07329.worstCaseCVaR_translation`, and
  `Papers.arxiv_2204_07329.worstCaseCVaR_isCoherentRiskMeasure`: Coherence properties of
  worst-case CVaR (`Proposition 2.5`, `prop:pro`).
- `Papers.arxiv_2204_07329.two_inner_le_quad`,
  `Papers.arxiv_2204_07329.norm_add_sq_le_of_pos`, and
  `Papers.arxiv_2204_07329.norm_mulVec_add_sq_le`: Parameterized Cauchy–Schwarz / Young
  inequality (`Lemma 2.6`, `lem:ineq`) and norm-squared splitting corollaries.

## Source correspondence

- Definition 2.1 (`root2.tex:153-159`): `cvar_eq_rvExpectedShortfall`.
- Proposition 2.5 (`root2.tex:215-240`, `prop:pro`): `worstCaseCVaR_subadditive`,
  `worstCaseCVaR_posHom`, `worstCaseCVaR_monotone`, `worstCaseCVaR_translation`,
  `worstCaseCVaR_isCoherentRiskMeasure`.
- Lemma 2.6 (`root2.tex:244-249`, `lem:ineq`): `two_inner_le_quad`.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

open MeasureTheory
open scoped Matrix ENNReal NNReal Topology BoundedContinuousFunction

namespace Papers.arxiv_2204_07329

public section

/-! ### 1. Basic Properties of CVaR (`Definition 2.1`) -/

/-- Bridge connecting `cvar P ε L` (`Definition 2.1`) to `ProbabilityTheory.rvExpectedShortfall`
at confidence level `1 - ε`. -/
theorem cvar_eq_rvExpectedShortfall {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {L : Ω → ℝ} (hL : Integrable L P)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    cvar P ε L = ProbabilityTheory.rvExpectedShortfall P (1 - ε) L := by
  have hleast := ChanceConstrained.isLeast_range_cvarShiftObj hL hε
  have hrange : (Set.range fun β : ℝ ↦ β + ε⁻¹ * ∫ ω, max (L ω - β) 0 ∂P) =
      Set.range (ChanceConstrained.cvarShiftObj P L ε) := by
    ext y
    constructor
    · rintro ⟨β, rfl⟩
      refine ⟨-β, ?_⟩
      rw [ChanceConstrained.cvarShiftObj_apply]
      simp only [sub_eq_add_neg]
      ring
    · rintro ⟨t, rfl⟩
      refine ⟨-t, ?_⟩
      rw [ChanceConstrained.cvarShiftObj_apply]
      simp only [sub_neg_eq_add]
      ring
  rw [cvar_def, hrange]
  exact hleast.csInf_eq

/-- For any `β : ℝ`, `cvar P ε L` is bounded above by the Rockafellar–Uryasev objective at `β`. -/
theorem cvar_le_obj {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {L : Ω → ℝ} (hL : Integrable L P)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (β : ℝ) :
    cvar P ε L ≤ β + ε⁻¹ * ∫ ω, max (L ω - β) 0 ∂P := by
  rw [cvar_eq_rvExpectedShortfall hL hε]
  have h := ChanceConstrained.rvExpectedShortfall_le_cvarShiftObj hL hε (-β)
  rw [ChanceConstrained.cvarShiftObj_apply] at h
  simpa [sub_eq_add_neg, add_comm, add_left_comm] using h

/-- Lower bound on `cvar P ε L` from a uniform lower bound on the Rockafellar–Uryasev objective. -/
theorem le_cvar_of_forall_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (ε : ℝ) (L : Ω → ℝ) {c : ℝ}
    (hc : ∀ β : ℝ, c ≤ β + ε⁻¹ * ∫ ω, max (L ω - β) 0 ∂P) :
    c ≤ cvar P ε L := by
  rw [cvar_def]
  exact le_csInf (Set.range_nonempty _) (by rintro _ ⟨β, rfl⟩; exact hc β)

/-- Expectation lower bound `\mathbb{E}_P[L] \leq \text{CVaR}_\varepsilon[L]`. -/
theorem integral_le_cvar {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {L : Ω → ℝ} (hL : Integrable L P)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ ω, L ω ∂P ≤ cvar P ε L := by
  rw [cvar_eq_rvExpectedShortfall hL hε]
  have h1ε : 1 - ε ∈ Set.Ico (0 : ℝ) 1 := ⟨sub_nonneg.mpr hε.2.le, sub_lt_self 1 hε.1⟩
  have hid : Integrable id (P.map L) :=
    (integrable_map_measure aestronglyMeasurable_id hL.aemeasurable).mpr hL
  have h := ProbabilityTheory.integral_le_expectedShortfall hid h1ε
  rw [ProbabilityTheory.rvExpectedShortfall_apply]
  exact (integral_map hL.aemeasurable aestronglyMeasurable_id).symm.trans_le h

/-- CVaR of a constant loss equals the constant. -/
theorem cvar_const {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (c : ℝ) :
    cvar P ε (fun _ : Ω ↦ c) = c := by
  have hint : Integrable (fun _ : Ω ↦ c) P := integrable_const c
  apply le_antisymm
  · have h := cvar_le_obj hint hε c
    simpa using h
  · have h := integral_le_cvar hint hε
    simpa using h

/-- Monotonicity of `cvar` with respect to almost-everywhere loss dominance. -/
theorem cvar_monotone {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {L₁ L₂ : Ω → ℝ}
    (hL₁ : Integrable L₁ P) (hL₂ : Integrable L₂ P)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hle : L₁ ≤ᵐ[P] L₂) :
    cvar P ε L₁ ≤ cvar P ε L₂ := by
  have hε_pos : 0 < ε⁻¹ := inv_pos.mpr hε.1
  apply le_cvar_of_forall_le
  intro β
  have hint₁ : Integrable (fun ω ↦ max (L₁ ω - β) 0) P :=
    (hL₁.sub (integrable_const β)).sup (integrable_const 0)
  have hint₂ : Integrable (fun ω ↦ max (L₂ ω - β) 0) P :=
    (hL₂.sub (integrable_const β)).sup (integrable_const 0)
  have hmono : ∫ ω, max (L₁ ω - β) 0 ∂P ≤ ∫ ω, max (L₂ ω - β) 0 ∂P := by
    refine integral_mono_ae hint₁ hint₂ ?_
    filter_upwards [hle] with ω hω
    exact max_le_max_right 0 (sub_le_sub_right hω β)
  calc
    cvar P ε L₁ ≤ β + ε⁻¹ * ∫ ω, max (L₁ ω - β) 0 ∂P := cvar_le_obj hL₁ hε β
    _ ≤ β + ε⁻¹ * ∫ ω, max (L₂ ω - β) 0 ∂P :=
      add_le_add_right (mul_le_mul_of_nonneg_left hmono hε_pos.le) β

/-- Translation invariance of `cvar`. -/
theorem cvar_add_const {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {L : Ω → ℝ} (hL : Integrable L P)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (c : ℝ) :
    cvar P ε (fun ω ↦ L ω + c) = cvar P ε L + c := by
  have hLc : Integrable (fun ω ↦ L ω + c) P := hL.add (integrable_const c)
  apply le_antisymm
  · rw [← sub_le_iff_le_add]
    apply le_cvar_of_forall_le
    intro β
    have h := cvar_le_obj hLc hε (β + c)
    have hsub : (fun ω ↦ max (L ω + c - (β + c)) 0) = (fun ω ↦ max (L ω - β) 0) := by
      ext ω; ring_nf
    rw [hsub] at h
    linarith
  · apply le_cvar_of_forall_le
    intro β
    have h := cvar_le_obj hL hε (β - c)
    have hsub : (fun ω ↦ max (L ω - (β - c)) 0) = (fun ω ↦ max (L ω + c - β) 0) := by
      ext ω; ring_nf
    rw [hsub] at h
    linarith

/-- Positive homogeneity of `cvar` for `0 ≤ a`. -/
theorem cvar_smul_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {L : Ω → ℝ} (hL : Integrable L P)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) {a : ℝ} (ha : 0 ≤ a) :
    cvar P ε (fun ω ↦ a * L ω) = a * cvar P ε L := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp [cvar_const P hε 0]
  · have haL : Integrable (fun ω ↦ a * L ω) P := hL.const_mul a
    apply le_antisymm
    · rw [mul_comm, ← div_le_iff₀ ha_pos]
      apply le_cvar_of_forall_le
      intro β
      have h := cvar_le_obj haL hε (a * β)
      have hmax : (fun ω ↦ max (a * L ω - a * β) 0) =
          (fun ω ↦ a * max (L ω - β) 0) := by
        ext ω
        rcases le_total (L ω) β with hle | hle
        · rw [max_eq_right (by nlinarith), max_eq_right (by linarith), mul_zero]
        · rw [max_eq_left (by nlinarith), max_eq_left (by linarith)]
          ring
      rw [hmax, integral_const_mul] at h
      rw [div_le_iff₀ ha_pos]
      linarith
    · apply le_cvar_of_forall_le
      intro β
      have h := cvar_le_obj hL hε (β / a)
      have hmax : (fun ω ↦ max (L ω - β / a) 0) =
          (fun ω ↦ a⁻¹ * max (a * L ω - β) 0) := by
        ext ω
        have ha_inv : 0 < a⁻¹ := inv_pos.mpr ha_pos
        have h1 : L ω - β / a = a⁻¹ * (a * L ω - β) := by field_simp
        rw [h1]
        rcases le_total (a * L ω) β with hle | hle
        · rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos ha_inv.le (by linarith)),
            max_eq_right (by linarith), mul_zero]
        · rw [max_eq_left (mul_nonneg ha_inv.le (by linarith)), max_eq_left (by linarith)]
      rw [hmax, integral_const_mul] at h
      have hmul : a * cvar P ε L ≤ a * (β / a + ε⁻¹ * (a⁻¹ * ∫ ω, max (a * L ω - β) 0 ∂P)) :=
        mul_le_mul_of_nonneg_left h ha_pos.le
      have hsimp : a * (β / a + ε⁻¹ * (a⁻¹ * ∫ ω, max (a * L ω - β) 0 ∂P)) =
          β + ε⁻¹ * ∫ ω, max (a * L ω - β) 0 ∂P := by
        field_simp
      linarith

/-- Sub-additivity of `cvar`. -/
theorem cvar_subadditive {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {L₁ L₂ : Ω → ℝ}
    (hL₁ : Integrable L₁ P) (hL₂ : Integrable L₂ P)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    cvar P ε (fun ω ↦ L₁ ω + L₂ ω) ≤ cvar P ε L₁ + cvar P ε L₂ := by
  have hε_pos : 0 < ε⁻¹ := inv_pos.mpr hε.1
  have hL₁₂ : Integrable (fun ω ↦ L₁ ω + L₂ ω) P := hL₁.add hL₂
  have hpair : ∀ β₁ β₂ : ℝ,
      cvar P ε (fun ω ↦ L₁ ω + L₂ ω) ≤
        (β₁ + ε⁻¹ * ∫ ω, max (L₁ ω - β₁) 0 ∂P) +
        (β₂ + ε⁻¹ * ∫ ω, max (L₂ ω - β₂) 0 ∂P) := by
    intro β₁ β₂
    have hint₁ : Integrable (fun ω ↦ max (L₁ ω - β₁) 0) P :=
      (hL₁.sub (integrable_const β₁)).sup (integrable_const 0)
    have hint₂ : Integrable (fun ω ↦ max (L₂ ω - β₂) 0) P :=
      (hL₂.sub (integrable_const β₂)).sup (integrable_const 0)
    have hint₁₂ : Integrable (fun ω ↦ max (L₁ ω + L₂ ω - (β₁ + β₂)) 0) P :=
      (hL₁₂.sub (integrable_const (β₁ + β₂))).sup (integrable_const 0)
    have hpt : ∀ ω, max (L₁ ω + L₂ ω - (β₁ + β₂)) 0 ≤
        max (L₁ ω - β₁) 0 + max (L₂ ω - β₂) 0 := by
      intro ω
      have h1 : L₁ ω - β₁ ≤ max (L₁ ω - β₁) 0 := le_max_left _ _
      have h2 : L₂ ω - β₂ ≤ max (L₂ ω - β₂) 0 := le_max_left _ _
      exact max_le (by linarith) (add_nonneg (le_max_right _ _) (le_max_right _ _))
    have hint_le : ∫ ω, max (L₁ ω + L₂ ω - (β₁ + β₂)) 0 ∂P ≤
        (∫ ω, max (L₁ ω - β₁) 0 ∂P) + (∫ ω, max (L₂ ω - β₂) 0 ∂P) := by
      rw [← integral_add hint₁ hint₂]
      exact integral_mono hint₁₂ (hint₁.add hint₂) hpt
    calc
      cvar P ε (fun ω ↦ L₁ ω + L₂ ω)
        ≤ (β₁ + β₂) + ε⁻¹ * ∫ ω, max (L₁ ω + L₂ ω - (β₁ + β₂)) 0 ∂P :=
          cvar_le_obj hL₁₂ hε (β₁ + β₂)
      _ ≤ (β₁ + β₂) + ε⁻¹ * ((∫ ω, max (L₁ ω - β₁) 0 ∂P) + (∫ ω, max (L₂ ω - β₂) 0 ∂P)) :=
          add_le_add_right (mul_le_mul_of_nonneg_left hint_le hε_pos.le) _
      _ = (β₁ + ε⁻¹ * ∫ ω, max (L₁ ω - β₁) 0 ∂P) +
            (β₂ + ε⁻¹ * ∫ ω, max (L₂ ω - β₂) 0 ∂P) := by ring
  have h1 : ∀ β₂ : ℝ,
      cvar P ε (fun ω ↦ L₁ ω + L₂ ω) - (β₂ + ε⁻¹ * ∫ ω, max (L₂ ω - β₂) 0 ∂P) ≤
        cvar P ε L₁ := by
    intro β₂
    apply le_cvar_of_forall_le
    intro β₁
    linarith [hpair β₁ β₂]
  have h2 : cvar P ε (fun ω ↦ L₁ ω + L₂ ω) - cvar P ε L₁ ≤ cvar P ε L₂ := by
    apply le_cvar_of_forall_le
    intro β₂
    linarith [h1 β₂]
  linarith

/-- Pushforward invariance of `cvar` along a measurable map. -/
theorem cvar_map {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P : Measure Ω₁} {f : Ω₁ → Ω₂} (hf : Measurable f)
    {L : Ω₂ → ℝ} (hL : Integrable L (P.map f)) (ε : ℝ) :
    cvar (P.map f) ε L = cvar P ε (L ∘ f) := by
  have hcont : ∀ β : ℝ, Continuous fun x : ℝ ↦ max (x - β) 0 := fun β ↦ by fun_prop
  simp only [cvar_def]
  congr 1
  ext y
  simp only [Set.mem_range]
  constructor
  · rintro ⟨β, rfl⟩
    refine ⟨β, ?_⟩
    have hm : AEStronglyMeasurable (fun x : Ω₂ ↦ max (L x - β) 0) (P.map f) :=
      (hcont β).aestronglyMeasurable.comp_aemeasurable hL.aemeasurable
    rw [integral_map hf.aemeasurable hm]
    rfl
  · rintro ⟨β, rfl⟩
    refine ⟨β, ?_⟩
    have hm : AEStronglyMeasurable (fun x : Ω₂ ↦ max (L x - β) 0) (P.map f) :=
      (hcont β).aestronglyMeasurable.comp_aemeasurable hL.aemeasurable
    rw [integral_map hf.aemeasurable hm]
    rfl

/-! ### 2. Coherence Properties of Worst-Case CVaR (`Proposition 2.5`) -/

/-- Upper bound on `worstCaseCVaR` from a uniform upper bound on `cvar P ε L`. -/
theorem worstCaseCVaR_le {Ω : Type*} [MeasurableSpace Ω]
    {Pset : Set (Measure Ω)} (hne : Pset.Nonempty) (ε : ℝ) (L : Ω → ℝ)
    {M : ℝ} (hM : ∀ P ∈ Pset, cvar P ε L ≤ M) :
    worstCaseCVaR Pset ε L ≤ M := by
  rw [worstCaseCVaR_def]
  exact csSup_le (hne.image _) (by rintro _ ⟨P, hP, rfl⟩; exact hM P hP)

/-- Lower bound on `worstCaseCVaR` from a single member `P ∈ Pset`. -/
theorem le_worstCaseCVaR {Ω : Type*} [MeasurableSpace Ω]
    {Pset : Set (Measure Ω)} {P : Measure Ω} (hP : P ∈ Pset) (ε : ℝ) (L : Ω → ℝ)
    (hbdd : BddAbove ((fun Q ↦ cvar Q ε L) '' Pset)) :
    cvar P ε L ≤ worstCaseCVaR Pset ε L := by
  rw [worstCaseCVaR_def]
  exact le_csSup hbdd ⟨P, hP, rfl⟩

/-- **Proposition 2.5(a)** (`prop:pro`, Sub-additivity): worst-case CVaR is sub-additive. -/
theorem worstCaseCVaR_subadditive {Ω : Type*} [MeasurableSpace Ω]
    {Pset : Set (Measure Ω)} (hne : Pset.Nonempty)
    (hprob : ∀ P ∈ Pset, IsProbabilityMeasure P)
    {L₁ L₂ : Ω → ℝ} {ε : ℝ}
    (hL₁ : ∀ P ∈ Pset, Integrable L₁ P) (hL₂ : ∀ P ∈ Pset, Integrable L₂ P)
    (hbdd₁ : BddAbove ((fun P ↦ cvar P ε L₁) '' Pset))
    (hbdd₂ : BddAbove ((fun P ↦ cvar P ε L₂) '' Pset))
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    worstCaseCVaR Pset ε (fun ω ↦ L₁ ω + L₂ ω) ≤
      worstCaseCVaR Pset ε L₁ + worstCaseCVaR Pset ε L₂ := by
  apply worstCaseCVaR_le hne
  intro P hP
  have : IsProbabilityMeasure P := hprob P hP
  calc
    cvar P ε (fun ω ↦ L₁ ω + L₂ ω)
      ≤ cvar P ε L₁ + cvar P ε L₂ := cvar_subadditive (hL₁ P hP) (hL₂ P hP) hε
    _ ≤ worstCaseCVaR Pset ε L₁ + worstCaseCVaR Pset ε L₂ :=
      add_le_add (le_worstCaseCVaR hP ε L₁ hbdd₁) (le_worstCaseCVaR hP ε L₂ hbdd₂)

/-- **Proposition 2.5(b)** (`prop:pro`, Positive homogeneity): for `a ≥ 0`,
`\sup_{P \in \mathcal{P}} P\text{-CVaR}_\varepsilon[a L] =
a \sup_{P \in \mathcal{P}} P\text{-CVaR}_\varepsilon[L]`. -/
theorem worstCaseCVaR_posHom {Ω : Type*} [MeasurableSpace Ω]
    {Pset : Set (Measure Ω)} (hne : Pset.Nonempty)
    (hprob : ∀ P ∈ Pset, IsProbabilityMeasure P)
    {L : Ω → ℝ} {ε : ℝ} (hL : ∀ P ∈ Pset, Integrable L P)
    (hbdd : BddAbove ((fun P ↦ cvar P ε L) '' Pset))
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    {a : ℝ} (ha : 0 ≤ a) :
    worstCaseCVaR Pset ε (fun ω ↦ a * L ω) = a * worstCaseCVaR Pset ε L := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp only [zero_mul]
    apply le_antisymm
    · apply worstCaseCVaR_le hne
      intro P hP
      have : IsProbabilityMeasure P := hprob P hP
      simp [cvar_const P hε 0]
    · obtain ⟨P₀, hP₀⟩ := hne
      have : IsProbabilityMeasure P₀ := hprob P₀ hP₀
      have hbdd0 : BddAbove ((fun P ↦ cvar P ε (fun _ ↦ (0 : ℝ))) '' Pset) := by
        refine ⟨0, ?_⟩
        rintro _ ⟨P, hP, rfl⟩
        have : IsProbabilityMeasure P := hprob P hP
        simp [cvar_const P hε 0]
      have h := le_worstCaseCVaR hP₀ ε (fun _ ↦ (0 : ℝ)) hbdd0
      simpa [cvar_const P₀ hε 0] using h
  · apply le_antisymm
    · apply worstCaseCVaR_le hne
      intro P hP
      have : IsProbabilityMeasure P := hprob P hP
      rw [cvar_smul_nonneg (hL P hP) hε ha_pos.le]
      exact mul_le_mul_of_nonneg_left (le_worstCaseCVaR hP ε L hbdd) ha_pos.le
    · rw [mul_comm, ← le_div_iff₀ ha_pos]
      apply worstCaseCVaR_le hne
      intro P hP
      have : IsProbabilityMeasure P := hprob P hP
      rw [le_div_iff₀ ha_pos, mul_comm, ← cvar_smul_nonneg (hL P hP) hε ha_pos.le]
      have hbdd_a : BddAbove ((fun Q ↦ cvar Q ε (fun ω ↦ a * L ω)) '' Pset) := by
        obtain ⟨M, hM⟩ := hbdd
        refine ⟨a * M, ?_⟩
        rintro _ ⟨Q, hQ, rfl⟩
        have : IsProbabilityMeasure Q := hprob Q hQ
        dsimp only
        rw [cvar_smul_nonneg (hL Q hQ) hε ha_pos.le]
        exact mul_le_mul_of_nonneg_left (hM ⟨Q, hQ, rfl⟩) ha_pos.le
      exact le_worstCaseCVaR hP ε (fun ω ↦ a * L ω) hbdd_a

/-- **Proposition 2.5(c)** (`prop:pro`, Monotonicity): if `L₁ ≤ L₂` `P`-a.s. for all `P ∈ Pset`,
then `\sup_{P \in \mathcal{P}} P\text{-CVaR}_\varepsilon[L₁] \leq
\sup_{P \in \mathcal{P}} P\text{-CVaR}_\varepsilon[L₂]`. -/
theorem worstCaseCVaR_monotone {Ω : Type*} [MeasurableSpace Ω]
    {Pset : Set (Measure Ω)} (hne : Pset.Nonempty)
    (hprob : ∀ P ∈ Pset, IsProbabilityMeasure P)
    {L₁ L₂ : Ω → ℝ} {ε : ℝ}
    (hL₁ : ∀ P ∈ Pset, Integrable L₁ P) (hL₂ : ∀ P ∈ Pset, Integrable L₂ P)
    (hbdd₂ : BddAbove ((fun P ↦ cvar P ε L₂) '' Pset))
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hle : ∀ P ∈ Pset, L₁ ≤ᵐ[P] L₂) :
    worstCaseCVaR Pset ε L₁ ≤ worstCaseCVaR Pset ε L₂ := by
  apply worstCaseCVaR_le hne
  intro P hP
  have : IsProbabilityMeasure P := hprob P hP
  exact (cvar_monotone (hL₁ P hP) (hL₂ P hP) hε (hle P hP)).trans
    (le_worstCaseCVaR hP ε L₂ hbdd₂)

/-- **Proposition 2.5(d)** (`prop:pro`, Translation invariance): for a constant `c : ℝ`,
`\sup_{P \in \mathcal{P}} P\text{-CVaR}_\varepsilon[L + c] =
\sup_{P \in \mathcal{P}} P\text{-CVaR}_\varepsilon[L] + c`. -/
theorem worstCaseCVaR_translation {Ω : Type*} [MeasurableSpace Ω]
    {Pset : Set (Measure Ω)} (hne : Pset.Nonempty)
    (hprob : ∀ P ∈ Pset, IsProbabilityMeasure P)
    {L : Ω → ℝ} {ε : ℝ} (hL : ∀ P ∈ Pset, Integrable L P)
    (hbdd : BddAbove ((fun P ↦ cvar P ε L) '' Pset))
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (c : ℝ) :
    worstCaseCVaR Pset ε (fun ω ↦ L ω + c) = worstCaseCVaR Pset ε L + c := by
  have hbdd_c : BddAbove ((fun P ↦ cvar P ε (fun ω ↦ L ω + c)) '' Pset) := by
    obtain ⟨M, hM⟩ := hbdd
    refine ⟨M + c, ?_⟩
    rintro _ ⟨P, hP, rfl⟩
    have : IsProbabilityMeasure P := hprob P hP
    dsimp only
    rw [cvar_add_const (hL P hP) hε c]
    exact add_le_add_left (hM ⟨P, hP, rfl⟩) c
  apply le_antisymm
  · apply worstCaseCVaR_le hne
    intro P hP
    have : IsProbabilityMeasure P := hprob P hP
    rw [cvar_add_const (hL P hP) hε c]
    have h := le_worstCaseCVaR hP ε L hbdd
    linarith
  · rw [← le_sub_iff_add_le]
    apply worstCaseCVaR_le hne
    intro P hP
    have : IsProbabilityMeasure P := hprob P hP
    have h := le_worstCaseCVaR hP ε (fun ω ↦ L ω + c) hbdd_c
    rw [cvar_add_const (hL P hP) hε c] at h
    linarith

/-- **Proposition 2.5** (`prop:pro`): On the space `Ω →ᵇ ℝ` of bounded continuous loss functions,
worst-case CVaR is a `ProbabilityTheory.IsCoherentRiskMeasure` with respect to the unit constant
loss `1 : Ω →ᵇ ℝ`. -/
theorem worstCaseCVaR_isCoherentRiskMeasure {Ω : Type*} [TopologicalSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    {Pset : Set (Measure Ω)} (hne : Pset.Nonempty)
    (hprob : ∀ P ∈ Pset, IsProbabilityMeasure P)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    ProbabilityTheory.IsCoherentRiskMeasure (1 : Ω →ᵇ ℝ)
      (fun L : Ω →ᵇ ℝ ↦ worstCaseCVaR Pset ε L) := by
  have hint : ∀ (L : Ω →ᵇ ℝ) (P : Measure Ω), P ∈ Pset → Integrable (fun ω ↦ L ω) P := by
    intro L P hP
    have : IsProbabilityMeasure P := hprob P hP
    exact L.integrable P
  have hbdd : ∀ (L : Ω →ᵇ ℝ), BddAbove ((fun P ↦ cvar P ε (fun ω ↦ L ω)) '' Pset) := by
    intro L
    refine ⟨‖L‖, ?_⟩
    rintro _ ⟨P, hP, rfl⟩
    have : IsProbabilityMeasure P := hprob P hP
    have hle : (fun ω ↦ L ω) ≤ᵐ[P] (fun _ ↦ ‖L‖) :=
      Filter.Eventually.of_forall fun ω ↦ (le_abs_self (L ω)).trans (L.norm_coe_le_norm ω)
    calc
      cvar P ε (fun ω ↦ L ω) ≤ cvar P ε (fun _ ↦ ‖L‖) :=
        cvar_monotone (hint L P hP) (integrable_const _) hε hle
      _ = ‖L‖ := cvar_const P hε ‖L‖
  rw [ProbabilityTheory.isCoherentRiskMeasure_iff, ProbabilityTheory.isMonetaryRiskMeasure_iff]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro L₁ L₂ hle
    exact worstCaseCVaR_monotone hne hprob (hint L₁) (hint L₂) (hbdd L₂) hε
      fun P _ ↦ Filter.Eventually.of_forall fun ω ↦ hle ω
  · intro L c
    have hfn : (⇑(L + c • (1 : Ω →ᵇ ℝ)) : Ω → ℝ) = fun ω ↦ L ω + c := by
      ext ω
      simp [smul_eq_mul]
    rw [hfn]
    exact worstCaseCVaR_translation hne hprob (hint L) (hbdd L) hε c
  · intro c hc L
    have hfn : (⇑(c • L) : Ω → ℝ) = fun ω ↦ c * L ω := by
      ext ω
      simp [smul_eq_mul]
    rw [hfn]
    exact worstCaseCVaR_posHom hne hprob (hint L) (hbdd L) hε hc
  · intro L₁ L₂
    have hfn : (⇑(L₁ + L₂) : Ω → ℝ) = fun ω ↦ L₁ ω + L₂ ω := by
      ext ω
      simp
    rw [hfn]
    exact worstCaseCVaR_subadditive hne hprob (hint L₁) (hint L₂) (hbdd L₁) (hbdd L₂) hε

/-! ### 3. Parameterized Cauchy–Schwarz / Young Inequality (`Lemma 2.6`) -/

/-- **Lemma 2.6** (`lem:ineq`, Cauchy–Schwarz / Young inequality): for any vectors
`x, y \in \mathbb{R}^n` and scalar `\alpha > 0`,
`2 x^\top y \leq \alpha^2 \|x\|^2 + \alpha^{-2} \|y\|^2`. -/
theorem two_inner_le_quad {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) {α : ℝ} (hα : 0 < α) :
    2 * inner ℝ x y ≤ α ^ 2 * ‖x‖ ^ 2 + α⁻¹ ^ 2 * ‖y‖ ^ 2 := by
  have hnonneg : 0 ≤ ‖α • x - α⁻¹ • y‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hα.le,
    Real.norm_of_nonneg (inv_nonneg.mpr hα.le), inner_smul_left, inner_smul_right] at hnonneg
  simp only [conj_trivial] at hnonneg
  have hcancel : α * (α⁻¹ * inner ℝ x y) = inner ℝ x y := by
    rw [← mul_assoc, mul_inv_cancel₀ hα.ne', one_mul]
  rw [hcancel] at hnonneg
  nlinarith [sq_nonneg α, sq_nonneg α⁻¹]

/-- Norm-squared splitting inequality derived from `two_inner_le_quad`: for any `\alpha > 0`,
`\|x + y\|^2 \leq (1 + \alpha^2) \|x\|^2 + (1 + \alpha^{-2}) \|y\|^2`. -/
theorem norm_add_sq_le_of_pos {n : ℕ} (x y : EuclideanSpace ℝ (Fin n))
    {α : ℝ} (hα : 0 < α) :
    ‖x + y‖ ^ 2 ≤ (1 + α ^ 2) * ‖x‖ ^ 2 + (1 + α⁻¹ ^ 2) * ‖y‖ ^ 2 := by
  rw [norm_add_sq_real]
  linarith [two_inner_le_quad x y hα]

/-- Convex-combination norm-squared bound for a matrix `A` with `Matrix.spectralNorm A < 1`:
`\|A x + y\|^2 \leq \|A\| \|x\|^2 + (1 - \|A\|)^{-1} \|y\|^2` (holding uniformly including
when `\|A\| = 0`). -/
theorem norm_mulVec_add_sq_le {n_x : ℕ} (A : Matrix (Fin n_x) (Fin n_x) ℝ)
    (hA : Matrix.spectralNorm A < 1) (x y : EuclideanSpace ℝ (Fin n_x)) :
    ‖A.toEuclideanLin x + y‖ ^ 2 ≤
      Matrix.spectralNorm A * ‖x‖ ^ 2 + (1 - Matrix.spectralNorm A)⁻¹ * ‖y‖ ^ 2 := by
  have hAnorm_nonneg : 0 ≤ Matrix.spectralNorm A := Matrix.spectralNorm_nonneg A
  have hAx_le : ‖A.toEuclideanLin x‖ ≤ Matrix.spectralNorm A * ‖x‖ :=
    Matrix.norm_toEuclideanLin_le_spectralNorm A x
  have hAx_sq : ‖A.toEuclideanLin x‖ ^ 2 ≤ Matrix.spectralNorm A ^ 2 * ‖x‖ ^ 2 := by
    calc
      ‖A.toEuclideanLin x‖ ^ 2 ≤ (Matrix.spectralNorm A * ‖x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hAx_le 2
      _ = Matrix.spectralNorm A ^ 2 * ‖x‖ ^ 2 := by ring
  rcases hAnorm_nonneg.eq_or_lt with hA0 | hA_pos
  · have hAzero : A = 0 := (Matrix.spectralNorm_eq_zero_iff A).mp hA0.symm
    simp [hAzero]
  · have h1mA : 0 < 1 - Matrix.spectralNorm A := sub_pos.mpr hA
    set α : ℝ := Real.sqrt ((1 - Matrix.spectralNorm A) / Matrix.spectralNorm A)
    have hα_pos : 0 < α := Real.sqrt_pos.mpr (div_pos h1mA hA_pos)
    have hα_sq : α ^ 2 = (1 - Matrix.spectralNorm A) / Matrix.spectralNorm A :=
      Real.sq_sqrt (div_nonneg h1mA.le hA_pos.le)
    have h1pα : (1 + α ^ 2) * Matrix.spectralNorm A ^ 2 = Matrix.spectralNorm A := by
      rw [hα_sq]
      field_simp
      ring
    have h1pα_inv : 1 + α⁻¹ ^ 2 = (1 - Matrix.spectralNorm A)⁻¹ := by
      rw [inv_pow, hα_sq]
      field_simp
      ring
    calc
      ‖A.toEuclideanLin x + y‖ ^ 2
        ≤ (1 + α ^ 2) * ‖A.toEuclideanLin x‖ ^ 2 + (1 + α⁻¹ ^ 2) * ‖y‖ ^ 2 :=
          norm_add_sq_le_of_pos _ _ hα_pos
      _ ≤ (1 + α ^ 2) * (Matrix.spectralNorm A ^ 2 * ‖x‖ ^ 2) +
            (1 + α⁻¹ ^ 2) * ‖y‖ ^ 2 := by
          gcongr
      _ = ((1 + α ^ 2) * Matrix.spectralNorm A ^ 2) * ‖x‖ ^ 2 +
            (1 + α⁻¹ ^ 2) * ‖y‖ ^ 2 := by ring
      _ = Matrix.spectralNorm A * ‖x‖ ^ 2 + (1 - Matrix.spectralNorm A)⁻¹ * ‖y‖ ^ 2 := by
          rw [h1pα, h1pα_inv]

/-- Uniform optimal Young parameter choice covering both positive and zero boundary cases:
for `a, b ≥ 0` and any `η > 0`, there exists `α > 0` such that
`(1 + α^2) a^2 + (1 + α^{-2}) b^2 ≤ (a + b)^2 + η`. -/
theorem exists_pos_quad_split_le {a b η : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hη : 0 < η) :
    ∃ α : ℝ, 0 < α ∧ (1 + α ^ 2) * a ^ 2 + (1 + α⁻¹ ^ 2) * b ^ 2 ≤ (a + b) ^ 2 + η := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · refine ⟨Real.sqrt (b ^ 2 / η + 1), Real.sqrt_pos.mpr (by positivity), ?_⟩
    have hsq : (Real.sqrt (b ^ 2 / η + 1)) ^ 2 = b ^ 2 / η + 1 := Real.sq_sqrt (by positivity)
    have hpos_den : 0 < b ^ 2 / η + 1 := by positivity
    have hle : (b ^ 2 / η + 1)⁻¹ * b ^ 2 ≤ η := by
      rw [← div_eq_inv_mul, div_le_iff₀ hpos_den]
      nlinarith [mul_div_cancel₀ (b ^ 2) hη.ne']
    rw [inv_pow, hsq]
    nlinarith [sq_nonneg b]
  · rcases hb.eq_or_lt with rfl | hb_pos
    · refine ⟨Real.sqrt (η / (a ^ 2 + 1)), Real.sqrt_pos.mpr (by positivity), ?_⟩
      have hsq : (Real.sqrt (η / (a ^ 2 + 1))) ^ 2 = η / (a ^ 2 + 1) := Real.sq_sqrt (by positivity)
      have hpos_den : 0 < a ^ 2 + 1 := by positivity
      have hle : (η / (a ^ 2 + 1)) * a ^ 2 ≤ η := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hpos_den]
        nlinarith [sq_nonneg a]
      rw [hsq]
      nlinarith [sq_nonneg a]
    · refine ⟨Real.sqrt (b / a), Real.sqrt_pos.mpr (div_pos hb_pos ha_pos), ?_⟩
      have hsq : (Real.sqrt (b / a)) ^ 2 = b / a := Real.sq_sqrt (div_nonneg hb_pos.le ha_pos.le)
      rw [inv_pow, hsq]
      have hid : (1 + b / a) * a ^ 2 + (1 + (b / a)⁻¹) * b ^ 2 = (a + b) ^ 2 := by
        field_simp
        ring
      linarith

end

end Papers.arxiv_2204_07329
