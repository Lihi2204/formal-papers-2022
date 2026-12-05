module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julio Backhoff-Veraguas, Clara Unterberger,
   "On the specific relative entropy between martingale diffusions on the line",
   arXiv:2207.03312v2, https://arxiv.org/abs/2207.03312, DOI: https://doi.org/10.1214/23-ecp548.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.FunctionalLimit.BrownianGluing
public import Papers.arxiv_2207_03312.LampertiFlow

import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary

/-!
# Strong Existence, Pathwise Uniqueness, and Uniqueness in Law for Martingale Diffusions

This module establishes strong existence, pathwise uniqueness on `[0, 1]`, and uniqueness in law
for bounded $C^2$ (`Papers.«arxiv-2207.03312».IsBoundedC2Coeff`) martingale diffusions on `[0, 1]`:

1. **Canonical strong solution on glued Wiener space**:
   - `Papers.«arxiv-2207.03312».canonicalDiffProcess` on `(ℕ → C(unitInterval, ℝ),
     stdWienerInfinitePi)` solves `Papers.«arxiv-2207.03312».SolvesMartingaleDiffSDE` and pushes
     forward to `Papers.«arxiv-2207.03312».canonicalDiffLaw σ x`.
2. **Pathwise uniqueness on `[0, 1]` and uniqueness in law**:
   - Any filtered solution `SolvesMartingaleDiffSDE ℱ B S hB σ x M` agrees `S`-almost surely on
     `[0, 1]` with `lampertiPathFlow σ x (aeUnitIntervalRestrict B ·)` and satisfies
     `processUnitLaw S M = canonicalDiffLaw σ x`.

## Main declarations

* `Papers.«arxiv-2207.03312».canonicalDiffProcess`,
  `Papers.«arxiv-2207.03312».solvesMartingaleDiffSDE_canonicalDiffProcess`,
  `Papers.«arxiv-2207.03312».aeUnitIntervalRestrict_apply_toNNReal`,
  `Papers.«arxiv-2207.03312».processUnitLaw_canonicalDiffProcess`,
  `Papers.«arxiv-2207.03312».canonicalDiffLaw_map_grid_eq_process`,
  `Papers.«arxiv-2207.03312».SolvesMartingaleDiffSDE.ae_eq_lampertiPathFlow_on_unitInterval`,
  `Papers.«arxiv-2207.03312».SolvesMartingaleDiffSDE.processUnitLaw_eq_canonicalDiffLaw`.

## Source correspondence

* `arXiv:2207.03312v2` (`Preprint.tex`):
  * Section 1 well-posedness and uniqueness in law (ll. 88–104):
    `solvesMartingaleDiffSDE_canonicalDiffProcess`,
    `SolvesMartingaleDiffSDE.ae_eq_lampertiPathFlow_on_unitInterval`,
    `SolvesMartingaleDiffSDE.processUnitLaw_eq_canonicalDiffLaw`.
-/

public section

namespace Papers.arxiv_2207_03312

open ProbabilityTheory Filter MeasureTheory Set Real TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

noncomputable section

/-! ### 1. Canonical strong solution on glued Wiener space -/

section CanonicalStrongSolution

/-- Canonical strong solution of $dM_t = \sigma(M_t)\,\mathrm{d}B_t$ started at $x$ on the glued
Wiener space `(ℕ → C(unitInterval, ℝ), stdWienerInfinitePi)`. -/
noncomputable def canonicalDiffProcess (σ : ℝ → ℝ) (x : ℝ) (t : ℝ≥0)
    (ω : ℕ → C(unitInterval, ℝ)) : ℝ :=
  lampertiInv σ 0 (pathwiseAdditiveSDESolution (lampertiReducedDrift 0 σ 0)
    (lampertiTransform σ 0 x) (fun s ↦ gluedWienerProcess s ω) t)

/-- Definitional expansion of `canonicalDiffProcess`. -/
theorem canonicalDiffProcess_def (σ : ℝ → ℝ) (x : ℝ) :
    canonicalDiffProcess σ x = fun (t : ℝ≥0) (ω : ℕ → C(unitInterval, ℝ)) ↦
      lampertiInv σ 0 (pathwiseAdditiveSDESolution (lampertiReducedDrift 0 σ 0)
        (lampertiTransform σ 0 x) (fun s ↦ gluedWienerProcess s ω) t) := by
  rfl

/-- Pointwise evaluation of `canonicalDiffProcess`. -/
@[simp, grind =]
theorem canonicalDiffProcess_apply (σ : ℝ → ℝ) (x : ℝ) (t : ℝ≥0)
    (ω : ℕ → C(unitInterval, ℝ)) :
    canonicalDiffProcess σ x t ω =
      lampertiInv σ 0 (pathwiseAdditiveSDESolution (lampertiReducedDrift 0 σ 0)
        (lampertiTransform σ 0 x) (fun s ↦ gluedWienerProcess s ω) t) := by
  rfl

/-- Every path of `canonicalDiffProcess σ x` starts identically at `x` under `IsBoundedC2Coeff`. -/
theorem canonicalDiffProcess_zero {δ L : ℝ} {σ : ℝ → ℝ} (hσ : IsBoundedC2Coeff δ L σ)
    (x : ℝ) (ω : ℕ → C(unitInterval, ℝ)) :
    canonicalDiffProcess σ x 0 ω = x := by
  rw [canonicalDiffProcess_apply, pathwiseAdditiveSDESolution_apply_zero,
    lampertiInv_lampertiTransform hσ.contDiff_one hσ.pos]

/-- Every path of `canonicalDiffProcess σ x` is continuous on `ℝ≥0` under `IsBoundedC2Coeff`. -/
theorem continuous_canonicalDiffProcess {δ L : ℝ} {σ : ℝ → ℝ} (hσ : IsBoundedC2Coeff δ L σ)
    (x : ℝ) (ω : ℕ → C(unitInterval, ℝ)) :
    Continuous (fun t : ℝ≥0 ↦ canonicalDiffProcess σ x t ω) := by
  have hY :=
    (lipschitzWith_lampertiReducedDrift_zero hσ 0)
      |>.solvesPathwiseAdditiveSDE_pathwiseAdditiveSDESolution
        (lampertiTransform σ 0 x) (continuous_gluedWienerProcess ω)
  exact (contDiff_lampertiInv_of_isBoundedC2Coeff hσ 0).continuous.comp hY.continuous

/-- On `[0, 1]`, `canonicalDiffProcess σ x` agrees identically with `lampertiPathFlow σ x` applied
to `unitIntervalRestrict gluedWienerProcess continuous_gluedWienerProcess`. -/
theorem canonicalDiffProcess_eq_lampertiPathFlow {δ L : ℝ} {σ : ℝ → ℝ}
    (hσ : IsBoundedC2Coeff δ L σ) (x : ℝ) (ω : ℕ → C(unitInterval, ℝ)) (t : unitInterval) :
    canonicalDiffProcess σ x (unitInterval.toNNReal t) ω =
      lampertiPathFlow σ x (unitIntervalRestrict gluedWienerProcess continuous_gluedWienerProcess ω)
        t := by
  let b := lampertiReducedDrift 0 σ 0
  let y₀ := lampertiTransform σ 0 x
  let γ := unitIntervalRestrict gluedWienerProcess continuous_gluedWienerProcess ω
  have hlip := lipschitzWith_lampertiReducedDrift_zero hσ 0
  have hK : 0 ≤ (L / (2 * δ)) := div_nonneg hσ.L_pos.le (mul_pos two_pos hσ.delta_pos).le
  have hb : ∀ y₁ y₂, |b y₁ - b y₂| ≤ (L / (2 * δ)) * |y₁ - y₂| := fun y₁ y₂ ↦ by
    have h := hlip.dist_le_mul y₁ y₂
    simpa only [Real.dist_eq, NNReal.coe_mk] using h
  have hsol1 := hlip.solvesPathwiseAdditiveSDE_pathwiseAdditiveSDESolution y₀
    (continuous_gluedWienerProcess ω)
  have hsol2 := hlip.solvesPathwiseAdditiveSDE_pathwiseAdditiveSDESolution y₀
    (continuous_unitPathExtend γ)
  have hΔ : ∀ s ≤ (1 : ℝ≥0),
      |(gluedWienerProcess s ω - gluedWienerProcess 0 ω) -
          (unitPathExtend γ s - unitPathExtend γ 0)| ≤ 0 := fun s hs ↦ by
    have hs1 : unitPathExtend γ s = gluedWienerProcess s ω := by
      rw [unitPathExtend_of_le_one γ hs, unitIntervalRestrict_apply]
      rfl
    have hs0 : unitPathExtend γ 0 = gluedWienerProcess 0 ω := by
      rw [unitPathExtend_zero, unitIntervalRestrict_apply]
      rfl
    rw [hs1, hs0, sub_self, abs_zero]
  have ht1 : unitInterval.toNNReal t ≤ 1 := NNReal.coe_le_coe.mp (unitInterval.le_one t)
  have hle := abs_sub_le_of_solvesPathwiseAdditiveSDE_of_bound hK hb hsol1 hsol2
    (T := 1) (Δ := 0) hΔ ht1
  rw [sub_self, abs_zero, add_zero, mul_zero] at hle
  have heq : pathwiseAdditiveSDESolution b y₀ (fun s ↦ gluedWienerProcess s ω)
        (unitInterval.toNNReal t) =
      pathwiseAdditiveSDESolution b y₀ (unitPathExtend γ) (unitInterval.toNNReal t) :=
    sub_eq_zero.mp (abs_nonpos_iff.mp hle)
  dsimp only [b, y₀, γ] at heq
  rw [canonicalDiffProcess_apply, lampertiPathFlow_apply hσ, heq]

private lemma map_coe_nnvolume_Ioc_zero (T : ℝ≥0) :
    (nnvolume.restrict (Ioc 0 T)).map ((↑) : ℝ≥0 → ℝ) = volume.restrict (Ioc (0 : ℝ) (T : ℝ)) := by
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Ioc (0 : ℝ) (T : ℝ) = Ioc 0 T := by
    ext s
    simp [NNReal.coe_le_coe]
  have hsub : Ioc (0 : ℝ) (T : ℝ) ⊆ Ici (0 : ℝ) := fun _ hx ↦ hx.1.le
  rw [← hpre, ← Measure.restrict_map NNReal.continuous_coe.measurable measurableSet_Ioc,
    map_coe_nnvolume, Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr hsub]

private lemma integrableOn_Ioc_nnvolume_of_continuous {f : ℝ≥0 → ℝ} (hf : Continuous f) (T : ℝ≥0) :
    IntegrableOn f (Ioc 0 T) nnvolume := by
  have he := NNReal.isClosedEmbedding_coe.measurableEmbedding
  have hint : IntegrableOn (fun s : ℝ ↦ f s.toNNReal) (Ioc (0 : ℝ) (T : ℝ)) volume :=
    (hf.comp continuous_real_toNNReal).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [IntegrableOn, ← map_coe_nnvolume_Ioc_zero] at hint
  exact (he.integrable_map_iff.mp hint).congr (.of_forall fun s ↦ by simp [Real.toNNReal_coe])

private lemma integral_Ioc_nnvolume_eq_intervalIntegral {f : ℝ≥0 → ℝ} (T : ℝ≥0) :
    (∫ s in Ioc 0 T, f s ∂nnvolume) = ∫ s in (0 : ℝ)..(T : ℝ), f s.toNNReal := by
  have hmap := NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map
    (μ := nnvolume.restrict (Ioc 0 T)) (g := fun s : ℝ ↦ f s.toNNReal)
  rw [map_coe_nnvolume_Ioc_zero] at hmap
  have hcongr : (∫ s : ℝ≥0 in Ioc 0 T, f (s : ℝ).toNNReal ∂nnvolume) =
      ∫ s in Ioc 0 T, f s ∂nnvolume :=
    integral_congr_ae (.of_forall fun s ↦ by simp [Real.toNNReal_coe])
  rw [intervalIntegral.integral_of_le T.coe_nonneg, hmap, hcongr]

/-- Strong existence theorem: under `IsBoundedC2Coeff δ L σ`, `canonicalDiffProcess σ x` solves
the martingale diffusion SDE $dM_t = \sigma(M_t)\,\mathrm{d}B_t$ driven by `gluedWienerProcess`
relative to its natural filtration on `stdWienerInfinitePi`. -/
theorem solvesMartingaleDiffSDE_canonicalDiffProcess {δ L : ℝ} {σ : ℝ → ℝ}
    (hσ : IsBoundedC2Coeff δ L σ) (x : ℝ) :
    let hm : ∀ t, StronglyMeasurable (gluedWienerProcess t) :=
      fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
    let ℱ := Filtration.natural gluedWienerProcess hm
    let hB := isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hm
    SolvesMartingaleDiffSDE ℱ gluedWienerProcess stdWienerInfinitePi hB σ x
      (canonicalDiffProcess σ x) := by
  intro hm ℱ hB
  let b := lampertiReducedDrift 0 σ 0
  let Λ := lampertiTransform σ 0
  let Ψ := lampertiInv σ 0
  let Y : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ := fun t ω ↦
    pathwiseAdditiveSDESolution b (Λ x) (fun s ↦ gluedWienerProcess s ω) t
  have hlip := lipschitzWith_lampertiReducedDrift_zero hσ 0
  have hb_cont : Continuous b := hlip.continuous
  have hY_adap : StronglyAdapted ℱ Y :=
    hlip.stronglyAdapted_pathwiseAdditiveSDESolution (Λ x)
      (Filtration.stronglyAdapted_natural hm) continuous_gluedWienerProcess
  have hY_cont : ∀ ω, Continuous (fun t ↦ Y t ω) := fun ω ↦
    (hlip.solvesPathwiseAdditiveSDE_pathwiseAdditiveSDESolution (Λ x)
      (continuous_gluedWienerProcess ω)).continuous
  have hY_sp : IsStronglyPredictable ℱ Y := hY_adap.isStronglyPredictable_of_continuous hY_cont
  have hM_adap : Adapted ℱ (canonicalDiffProcess σ x) := fun t ↦
    ((contDiff_lampertiInv_of_isBoundedC2Coeff hσ 0).continuous.comp_stronglyMeasurable
      (hY_adap t)).measurable
  have hM_sp : IsStronglyPredictable ℱ (canonicalDiffProcess σ x) :=
    (stronglyAdapted_iff_adapted.mpr hM_adap).isStronglyPredictable_of_continuous
      (continuous_canonicalDiffProcess hσ x)
  have hY_ito : IsItoProcess ℱ gluedWienerProcess stdWienerInfinitePi Y (fun t ω ↦ b (Y t ω))
      (fun _ _ ↦ 1) := by
    refine ⟨hB, .of_forall continuous_gluedWienerProcess, hY_sp, .of_forall hY_cont,
      hb_cont.comp_stronglyMeasurable hY_sp,
      .of_forall fun ω T ↦ integrableOn_Ioc_nnvolume_of_continuous (hb_cont.comp (hY_cont ω)) T,
      (locallyBrownianIntegrable_const_iff (P := stdWienerInfinitePi)).mpr
        stronglyMeasurable_const, ?_⟩
    have h1 := (hB.localItoIntegral_eq_itoIntegral_indist (.of_forall continuous_gluedWienerProcess)
      ((brownianIntegrable_const_iff (P := stdWienerInfinitePi)).mpr
        ⟨stronglyMeasurable_const, memLp_const 1⟩)).trans
      (hB.itoIntegral_one_indist (.of_forall continuous_gluedWienerProcess))
    filter_upwards [h1] with ω hω1 t
    have hsol := hlip.solvesPathwiseAdditiveSDE_pathwiseAdditiveSDESolution (Λ x)
      (continuous_gluedWienerProcess ω)
    have hY0 : Y 0 ω = Λ x := pathwiseAdditiveSDESolution_apply_zero b (Λ x) _
    have hloc1 : hB.localItoIntegral (fun _ _ ↦ 1) t ω = gluedWienerProcess t ω := hω1 t
    rw [hY0, hloc1, integral_Ioc_nnvolume_eq_intervalIntegral]
    have hsol_eq := hsol.eq_at t
    change Y t ω = Λ x + (∫ s in (0 : ℝ)..(t : ℝ), b (Y s.toNNReal ω)) +
      (gluedWienerProcess t ω - gluedWienerProcess 0 ω) at hsol_eq
    rw [gluedWienerProcess_zero, sub_zero] at hsol_eq
    exact hsol_eq
  have hΨ_ito := hY_ito.comp_contDiff (contDiff_lampertiInv_of_isBoundedC2Coeff hσ 0)
  have hdrift_zero :
      (fun t ω ↦ deriv (lampertiInv σ 0) (Y t ω) * b (Y t ω) +
          (1 / 2) * deriv (deriv (lampertiInv σ 0)) (Y t ω) * (1 : ℝ) ^ 2) =
        0 := by
    ext t ω
    have hd1 : deriv Ψ (Y t ω) = σ (Ψ (Y t ω)) :=
      deriv_lampertiInv_of_isBoundedC2Coeff hσ 0 (Y t ω)
    have hd2 : deriv (deriv Ψ) (Y t ω) = σ (Ψ (Y t ω)) * deriv σ (Ψ (Y t ω)) :=
      deriv_deriv_lampertiInv_of_isBoundedC2Coeff hσ 0 (Y t ω)
    have hbval : b (Y t ω) = -(1 / 2 : ℝ) * deriv σ (Ψ (Y t ω)) :=
      lampertiReducedDrift_zero_apply σ 0 (Y t ω)
    simp only [Pi.zero_apply]
    change deriv Ψ (Y t ω) * b (Y t ω) +
      (1 / 2) * deriv (deriv Ψ) (Y t ω) * (1 : ℝ) ^ 2 = 0
    rw [hd1, hd2, hbval]
    ring
  have hdiff_eq :
      (fun t ω ↦ deriv (lampertiInv σ 0) (Y t ω) * (1 : ℝ)) =
        fun t ω ↦ σ (canonicalDiffProcess σ x t ω) := by
    ext t ω
    rw [mul_one]
    exact deriv_lampertiInv_of_isBoundedC2Coeff hσ 0 (Y t ω)
  rw [hdrift_zero, hdiff_eq] at hΨ_ito
  have hbi_M :
      BrownianIntegrable ℱ stdWienerInfinitePi (fun t ω ↦ σ (canonicalDiffProcess σ x t ω)) :=
    brownianIntegrable_comp_of_isBoundedC2Coeff hσ hM_sp
  have hloc_eq :=
    hB.localItoIntegral_eq_itoIntegral_indist (.of_forall continuous_gluedWienerProcess) hbi_M
  refine SolvesMartingaleDiffSDE.of_adapted_continuous hσ (.of_forall continuous_gluedWienerProcess)
    hM_adap (continuous_canonicalDiffProcess hσ x)
    (.of_forall fun ω ↦ canonicalDiffProcess_zero hσ x ω) fun t _ ↦ ?_
  filter_upwards [hΨ_ito.eq_indist, hloc_eq] with ω hito hloc
  have hit := hito t
  have hloct := hloc t
  have hM0 : lampertiInv σ 0 (Y 0 ω) = x := by
    rw [← canonicalDiffProcess_apply]
    exact canonicalDiffProcess_zero hσ x ω
  have hMt : lampertiInv σ 0 (Y t ω) = canonicalDiffProcess σ x t ω :=
    (canonicalDiffProcess_apply σ x t ω).symm
  simp only [Pi.zero_apply, integral_zero, add_zero] at hit
  rw [hMt, hM0, hloct] at hit
  exact hit

/-- Pointwise `unitInterval.toNNReal` form of `aeUnitIntervalRestrict_apply_of_continuous`. -/
theorem aeUnitIntervalRestrict_apply_toNNReal {Ω : Type*} {M : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hω : Continuous (fun t : ℝ≥0 ↦ M t ω)) (t : unitInterval) :
    aeUnitIntervalRestrict M ω t = M (unitInterval.toNNReal t) ω :=
  aeUnitIntervalRestrict_apply_of_continuous hω t

/-- Pushforward of `canonicalDiffProcess σ x` on `[0, 1]` under `stdWienerInfinitePi` equals
`canonicalDiffLaw σ x`. -/
theorem processUnitLaw_canonicalDiffProcess {δ L : ℝ} {σ : ℝ → ℝ}
    (hσ : IsBoundedC2Coeff δ L σ) (x : ℝ) :
    processUnitLaw stdWienerInfinitePi (canonicalDiffProcess σ x) = canonicalDiffLaw σ x := by
  let γω := unitIntervalRestrict gluedWienerProcess continuous_gluedWienerProcess
  have hlaw : HasLaw γω stdWienerMeasure stdWienerInfinitePi :=
    hasLaw_unitIntervalRestrict_stdWienerMeasure isPreBrownianReal_gluedWienerProcess
      continuous_gluedWienerProcess
  have hcomp : aeUnitIntervalRestrict (canonicalDiffProcess σ x) =
      lampertiPathFlow σ x ∘ γω := by
    ext ω t
    rw [aeUnitIntervalRestrict_apply_toNNReal (continuous_canonicalDiffProcess hσ x ω),
      Function.comp_apply, canonicalDiffProcess_eq_lampertiPathFlow hσ x ω t]
  rw [processUnitLaw_def, hcomp, ← AEMeasurable.map_map_of_aemeasurable
      (continuous_lampertiPathFlow hσ x).measurable.aemeasurable hlaw.aemeasurable,
    hlaw.map_eq, canonicalDiffLaw_def]

/-- Pushing forward `canonicalDiffLaw σ x` along a measurable map `g : C(unitInterval, ℝ) → E`
coincides with pushing forward `stdWienerInfinitePi` along
`g ∘ aeUnitIntervalRestrict (canonicalDiffProcess σ x)`. -/
theorem canonicalDiffLaw_map_grid_eq_process {δ L : ℝ} {σ : ℝ → ℝ} (hσ : IsBoundedC2Coeff δ L σ)
    (x : ℝ) {E : Type*} [MeasurableSpace E] {g : C(unitInterval, ℝ) → E} (hg : Measurable g) :
    (canonicalDiffLaw σ x).map g =
      stdWienerInfinitePi.map (g ∘ aeUnitIntervalRestrict (canonicalDiffProcess σ x)) := by
  have hc := ae_of_all stdWienerInfinitePi (continuous_canonicalDiffProcess hσ x)
  have hm : ∀ t : ℝ≥0, AEMeasurable (canonicalDiffProcess σ x t) stdWienerInfinitePi := by
    let hsp := (solvesMartingaleDiffSDE_canonicalDiffProcess hσ x).adapted
    intro t
    exact ((hsp t).mono ((Filtration.natural _ _).le t) le_rfl).aemeasurable
  rw [← processUnitLaw_canonicalDiffProcess hσ x, processUnitLaw_def,
    AEMeasurable.map_map_of_aemeasurable hg.aemeasurable
      (aemeasurable_aeUnitIntervalRestrict hc hm)]

end CanonicalStrongSolution

/-! ### 2. Pathwise uniqueness on `[0, 1]` and uniqueness in law -/

section Uniqueness

private lemma eq_on_Iic_one_of_dyadic {f g : ℝ≥0 → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hq : ∀ n k : ℕ, k ≤ 2 ^ n → f ((k : ℝ≥0) / 2 ^ n) = g ((k : ℝ≥0) / 2 ^ n)) :
    ∀ t : ℝ≥0, t ≤ 1 → f t = g t := by
  intro t ht
  let k : ℕ → ℕ := fun n ↦ Nat.floor ((t : ℝ) * 2 ^ n)
  have hk_le : ∀ n, k n ≤ 2 ^ n := fun n ↦
    Nat.floor_le_of_le (by
      have hle : (t : ℝ) * 2 ^ n ≤ (2 ^ n : ℝ) :=
        mul_le_of_le_one_left (pow_nonneg (by norm_num) n) (NNReal.coe_le_coe.mpr ht)
      exact_mod_cast hle)
  have hk_lim : Tendsto (fun n ↦ (k n : ℝ≥0) / 2 ^ n) atTop (𝓝 t) := by
    rw [← NNReal.tendsto_coe]
    have hlo : ∀ n : ℕ, (t : ℝ) - (2 : ℝ)⁻¹ ^ n < (((k n : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ) := fun n ↦ by
      have h2pos : (0 : ℝ) < 2 ^ n := by positivity
      have hfl := Nat.lt_floor_add_one ((t : ℝ) * 2 ^ n)
      push_cast [k]
      rw [lt_div_iff₀ h2pos, sub_mul, inv_pow, inv_mul_cancel₀ h2pos.ne']
      linarith
    have hhi : ∀ n : ℕ, (((k n : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ) ≤ t := fun n ↦ by
      have h2pos : (0 : ℝ) < 2 ^ n := by positivity
      push_cast [k]
      rw [div_le_iff₀ h2pos]
      exact Nat.floor_le (by positivity)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds
      (fun n ↦ (hlo n).le) hhi
    simpa using tendsto_const_nhds.sub
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (2 : ℝ)⁻¹ < 1))
  exact tendsto_nhds_unique
    ((hf.tendsto t).comp hk_lim |>.congr fun n ↦ hq n (k n) (hk_le n))
    ((hg.tendsto t).comp hk_lim)

private lemma ae_snd_prod_event {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    {μ : Measure α} {P : Measure Ω} {E : Set Ω}
    (hE : E ∈ ae P) : ∀ᵐ p : α × Ω ∂(μ.prod P), p.2 ∈ E :=
  Measure.quasiMeasurePreserving_snd.ae hE

/-- Pathwise uniqueness on `[0, 1]`: under `IsBoundedC2Coeff δ L σ`, any solution `M` of
`SolvesMartingaleDiffSDE ℱ B S hB σ x M` agrees `S`-almost surely for all `t : unitInterval` with
`lampertiPathFlow σ x (aeUnitIntervalRestrict B ·) t`. -/
theorem SolvesMartingaleDiffSDE.ae_eq_lampertiPathFlow_on_unitInterval
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : ℝ≥0 → Ω → ℝ} {S : Measure Ω} {hB : IsFilteredPreBrownianReal ℱ B S}
    {δ L : ℝ} {σ : ℝ → ℝ} (hσ : IsBoundedC2Coeff δ L σ) {x : ℝ} {M : ℝ≥0 → Ω → ℝ}
    (hM : SolvesMartingaleDiffSDE ℱ B S hB σ x M) :
    ∀ᵐ ω ∂S, ∀ t : unitInterval,
      M (unitInterval.toNNReal t) ω = lampertiPathFlow σ x (aeUnitIntervalRestrict B ω) t := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  let Λ := lampertiTransform σ 0
  let b := lampertiReducedDrift 0 σ 0
  have hlip := lipschitzWith_lampertiReducedDrift_zero hσ 0
  have hb_lip : ∀ y₁ y₂, |b y₁ - b y₂| ≤ (L / (2 * δ)) * |y₁ - y₂| := fun y₁ y₂ ↦ by
    have h := hlip.dist_le_mul y₁ y₂
    simpa only [Real.dist_eq, NNReal.coe_mk] using h
  have hK : 0 ≤ (L / (2 * δ)) := div_nonneg hσ.L_pos.le (mul_pos two_pos hσ.delta_pos).le
  let H : ℝ≥0 → Ω → ℝ := fun s ω ↦ if s ≤ 1 then σ (M s ω) else 0
  have hH : BrownianIntegrable ℱ S H := hM.brownianIntegrable.ite_le_const 1
  let Mtilde : ℝ≥0 → Ω → ℝ := fun t ω ↦ x + hB.itoIntegral H t ω
  have hIto_stop := hB.itoIntegral_indicator_Iic_indist hM.ae_continuous_B hM.brownianIntegrable 1
  have hMtilde_cont : ∀ᵐ ω ∂S, Continuous (fun t ↦ Mtilde t ω) := by
    filter_upwards [hB.ae_continuous_itoIntegral hM.ae_continuous_B hH] with ω hω
    exact continuous_const.add hω
  have hMtilde_dyad : ∀ n k : ℕ, k ≤ 2 ^ n →
      ∀ᵐ ω ∂S, M ((k : ℝ≥0) / 2 ^ n) ω = Mtilde ((k : ℝ≥0) / 2 ^ n) ω := fun n k hk ↦ by
    have hq' : (k : ℝ≥0) / 2 ^ n ≤ 1 := by
      exact div_le_one_of_le₀ (Nat.cast_le.mpr hk |>.trans_eq (by push_cast; rfl)) (by positivity)
    filter_upwards [hM.ae_eq_itoIntegral hq', hIto_stop.ae_eq_eval ((k : ℝ≥0) / 2 ^ n)] with
      ω h1 h2
    change M ((k : ℝ≥0) / 2 ^ n) ω = x + hB.itoIntegral H ((k : ℝ≥0) / 2 ^ n) ω
    rw [h1, h2, min_eq_left hq']
  have hM_eq_Mtilde : ∀ᵐ ω ∂S, ∀ t ≤ (1 : ℝ≥0), M t ω = Mtilde t ω := by
    have hae_q : ∀ᵐ ω ∂S, ∀ n k : ℕ, k ≤ 2 ^ n →
        M ((k : ℝ≥0) / 2 ^ n) ω = Mtilde ((k : ℝ≥0) / 2 ^ n) ω := by
      rw [ae_all_iff]
      intro n
      rw [ae_all_iff]
      intro k
      by_cases hk : k ≤ 2 ^ n
      · exact (hMtilde_dyad n k hk).mono fun ω h _ ↦ h
      · exact .of_forall fun _ h ↦ absurd h hk
    filter_upwards [hM.ae_continuous, hMtilde_cont, hae_q] with ω hcM hcMt hq
    exact eq_on_Iic_one_of_dyadic hcM hcMt hq
  have hMtilde_sp : IsStronglyPredictable ℱ Mtilde :=
    stronglyMeasurable_const.add (hB.isStronglyPredictable_itoIntegral hM.ae_continuous_B hH)
  have hMtilde_ito : IsItoProcess ℱ B S Mtilde 0 H := by
    refine ⟨hB, hM.ae_continuous_B, hMtilde_sp, hMtilde_cont, stronglyMeasurable_const,
      .of_forall fun _ _ ↦ integrableOn_zero, hH.locallyBrownianIntegrable, ?_⟩
    filter_upwards [hB.itoIntegral_zero_ae_eq hM.ae_continuous_B hH,
      hB.localItoIntegral_eq_itoIntegral_indist hM.ae_continuous_B hH] with ω h0 hloc t
    have h0' : hB.itoIntegral H 0 ω = 0 := h0
    have hloc' : hB.localItoIntegral H t ω = hB.itoIntegral H t ω := hloc t
    simp only [Mtilde, Pi.zero_apply, integral_zero, h0', hloc', add_zero]
  have hΛ_ito := hMtilde_ito.comp_contDiff (contDiff_lampertiTransform hσ.contDiff_one hσ.pos 0)
  let Gdiff : ℝ≥0 → Ω → ℝ := fun s ω ↦ deriv Λ (Mtilde s ω) * H s ω
  let I1 : ℝ≥0 → Ω → ℝ := fun s _ ↦ if s ≤ 1 then 1 else 0
  have hGdiff_bi : BrownianIntegrable ℱ S Gdiff := by
    have hsp : IsStronglyPredictable ℱ Gdiff :=
      ((contDiff_lampertiTransform hσ.contDiff_one hσ.pos 0).continuous_deriv
        one_le_two |>.comp_stronglyMeasurable hMtilde_sp).mul hH.isStronglyPredictable
    refine ⟨hsp, fun T ↦ MemLp.of_bound (hsp.mono ℱ.predictable_le_prod).aestronglyMeasurable
        (δ⁻¹ * δ⁻¹) (.of_forall fun p ↦ ?_)⟩
    rw [Real.norm_eq_abs, Function.uncurry_apply_pair, abs_mul,
      deriv_lampertiTransform hσ.contDiff_one hσ.pos 0 (Mtilde p.1 p.2), one_div,
      abs_of_pos (inv_pos.mpr (hσ.pos _))]
    have h1 : (σ (Mtilde p.1 p.2))⁻¹ ≤ δ⁻¹ := inv_anti₀ hσ.delta_pos (hσ.delta_lt _).le
    have h2 : |H p.1 p.2| ≤ δ⁻¹ := by
      dsimp only [H]
      split_ifs
      · rw [abs_of_pos (hσ.pos _)]
        exact (hσ.lt_delta_inv _).le
      · rw [abs_zero]
        exact (inv_pos.mpr hσ.delta_pos).le
    exact mul_le_mul h1 h2 (abs_nonneg _) (inv_pos.mpr hσ.delta_pos).le
  have hGdiff_eq_I1 : ∀ T : ℝ≥0,
      Function.uncurry Gdiff =ᵐ[(timeMeasure T).prod S] Function.uncurry I1 := by
    intro T
    filter_upwards [ae_snd_prod_event (μ := timeMeasure T) hM_eq_Mtilde] with p hp
    change deriv Λ (Mtilde p.1 p.2) * H p.1 p.2 = I1 p.1 p.2
    dsimp only [H, I1]
    split_ifs with hp1
    · rw [← hp p.1 hp1, deriv_lampertiTransform hσ.contDiff_one hσ.pos 0 (M p.1 p.2), one_div,
        inv_mul_cancel₀ (hσ.ne_zero _)]
    · rw [mul_zero]
  have hI1_bi : BrownianIntegrable ℱ S I1 :=
    ((brownianIntegrable_const_iff (P := S)).mpr
      ⟨stronglyMeasurable_const, memLp_const 1⟩).ite_le_const 1
  have hIto_G : hB.localItoIntegral Gdiff ≡ᵐ[S] fun t ω ↦ B (min t 1) ω - B 0 ω := by
    refine (hB.localItoIntegral_eq_itoIntegral_indist hM.ae_continuous_B hGdiff_bi).trans ?_
    refine (hB.itoIntegral_congr_indist hM.ae_continuous_B hGdiff_bi hI1_bi.isStronglyPredictable
      hGdiff_eq_I1).trans ?_
    refine (hB.itoIntegral_indicator_Iic_indist hM.ae_continuous_B
      ((brownianIntegrable_const_iff (P := S)).mpr
        ⟨stronglyMeasurable_const, memLp_const 1⟩) 1).trans ?_
    filter_upwards [hB.itoIntegral_one_indist hM.ae_continuous_B,
      hB.eval_zero_ae_eq_zero] with ω h1 h0 t
    have h0' : B 0 ω = 0 := h0
    have h1' : hB.itoIntegral (fun _ _ ↦ 1) (min t 1) ω = B (min t 1) ω := h1 (min t 1)
    rw [h1', h0', sub_zero]
  filter_upwards [hM.ae_continuous_B, hMtilde_cont, hM_eq_Mtilde,
    hΛ_ito.eq_indist, hIto_G, hB.itoIntegral_zero_ae_eq hM.ae_continuous_B hH] with
    ω hcB hcMt heq hito hG hMt0
  let Z : ℝ≥0 → ℝ := fun t ↦ if t ≤ 1 then Λ (Mtilde t ω)
    else pathwiseAdditiveSDESolution b (Λ (Mtilde 1 ω)) 0 (t - 1)
  have hMt0_val : Mtilde 0 ω = x := by
    change x + hB.itoIntegral H 0 ω = x
    have h0 : hB.itoIntegral H 0 ω = 0 := hMt0
    rw [h0, add_zero]
  have hZ_cont : Continuous Z := by
    have h1_eq : Λ (Mtilde 1 ω) =
        pathwiseAdditiveSDESolution b (Λ (Mtilde 1 ω)) 0 (1 - 1) := by
      simp [tsub_self, pathwiseAdditiveSDESolution_apply_zero]
    have hc1 : Continuous (fun t : ℝ≥0 ↦ Λ (Mtilde t ω)) :=
      (contDiff_lampertiTransform hσ.contDiff_one hσ.pos 0).continuous.comp hcMt
    have hc2 : Continuous (fun t : ℝ≥0 ↦
        pathwiseAdditiveSDESolution b (Λ (Mtilde 1 ω)) 0 (t - 1)) :=
      (hlip.solvesPathwiseAdditiveSDE_pathwiseAdditiveSDESolution (Λ (Mtilde 1 ω))
        continuous_const).continuous.comp (continuous_id.sub continuous_const)
    exact continuous_if_le continuous_id continuous_const hc1.continuousOn hc2.continuousOn
      fun t ht ↦ by subst ht; exact h1_eq
  have hdrift_eq : ∀ s : ℝ≥0, s ≤ 1 →
      (deriv Λ (Mtilde s ω) * (0 : ℝ≥0 → Ω → ℝ) s ω +
          (1 / 2) * deriv (deriv Λ) (Mtilde s ω) * H s ω ^ 2) =
        b (Λ (Mtilde s ω)) := fun s hs ↦ by
    have hms : Mtilde s ω = M s ω := (heq s hs).symm
    have hs_if : H s ω = σ (M s ω) := by simp [H, hs]
    simp only [Pi.zero_apply, mul_zero, zero_add]
    dsimp only [b, Λ]
    rw [hs_if, hms, deriv_deriv_lampertiTransform hσ.contDiff_one hσ.pos 0 (M s ω),
      lampertiReducedDrift_lampertiTransform 0 hσ.contDiff_one hσ.pos 0 (M s ω),
      Pi.zero_apply, zero_div, zero_sub]
    field_simp [hσ.ne_zero (M s ω)]
  have hΛ_step : ∀ t : ℝ≥0, t ≤ 1 →
      Λ (Mtilde t ω) = Λ x + (∫ s in (0 : ℝ)..(t : ℝ), b (Z s.toNNReal)) +
        (unitPathExtend (aeUnitIntervalRestrict B ω) t -
          unitPathExtend (aeUnitIntervalRestrict B ω) 0) := by
    intro t ht
    have hloc := hito t
    have hG_t : hB.localItoIntegral Gdiff t ω = B t ω - B 0 ω := by
      rw [hG t, min_eq_left ht]
    have hdrift_int :
        (∫ s in Ioc 0 t, (deriv Λ (Mtilde s ω) * (0 : ℝ≥0 → Ω → ℝ) s ω +
            (1 / 2) * deriv (deriv Λ) (Mtilde s ω) * H s ω ^ 2) ∂nnvolume) =
          ∫ s in (0 : ℝ)..(t : ℝ), b (Z s.toNNReal) := by
      have hcongr1 :
          (∫ s in Ioc 0 t, (deriv Λ (Mtilde s ω) * (0 : ℝ≥0 → Ω → ℝ) s ω +
              (1 / 2) * deriv (deriv Λ) (Mtilde s ω) * H s ω ^ 2) ∂nnvolume) =
            ∫ s in Ioc 0 t, b (Z s) ∂nnvolume := by
        refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
        have hs1 : s ≤ 1 := hs.2.trans ht
        rw [hdrift_eq s hs1]
        simp [Z, hs1]
      rw [hcongr1, integral_Ioc_nnvolume_eq_intervalIntegral]
    have hw_t : unitPathExtend (aeUnitIntervalRestrict B ω) t -
        unitPathExtend (aeUnitIntervalRestrict B ω) 0 = B t ω - B 0 ω := by
      rw [unitPathExtend_of_le_one _ ht, unitPathExtend_zero,
        aeUnitIntervalRestrict_apply_of_continuous hcB,
        aeUnitIntervalRestrict_apply_of_continuous hcB]
      rfl
    have hG_match : hB.localItoIntegral (fun s ω' ↦ deriv Λ (Mtilde s ω') * H s ω') t ω =
        B t ω - B 0 ω := hG_t
    rw [hMt0_val, hdrift_int, hG_match, ← hw_t] at hloc
    exact hloc
  have hZ_sol :
      SolvesPathwiseAdditiveSDE b (Λ x) (unitPathExtend (aeUnitIntervalRestrict B ω)) Z := by
    refine ⟨hZ_cont, fun t ↦ ?_⟩
    by_cases ht : t ≤ 1
    · simp only [Z, ht, ↓reduceIte]
      exact hΛ_step t ht
    · have ht1 : (1 : ℝ≥0) ≤ t := le_of_not_ge ht
      have hsub : Z t = pathwiseAdditiveSDESolution b (Λ (Mtilde 1 ω)) 0 (t - 1) := by
        simp [Z, ht]
      have hc0 : Continuous (0 : ℝ≥0 → ℝ) := continuous_const
      have htail := (hlip.solvesPathwiseAdditiveSDE_pathwiseAdditiveSDESolution
        (Λ (Mtilde 1 ω)) (w := (0 : ℝ≥0 → ℝ)) hc0).eq_at (t - 1)
      have hZ_right : ∀ r : ℝ≥0, 1 < r →
          Z r = pathwiseAdditiveSDESolution b (Λ (Mtilde 1 ω)) 0 (r - 1) := fun r hr ↦ by
        simp [Z, not_le_of_gt hr]
      have htail_shift :
          ∫ s in (0 : ℝ)..((t - 1 : ℝ≥0) : ℝ),
              b (pathwiseAdditiveSDESolution b (Λ (Mtilde 1 ω)) 0 s.toNNReal) =
            ∫ s in (1 : ℝ)..(t : ℝ), b (Z s.toNNReal) := by
        have hcongr1 :
            ∫ s in (0 : ℝ)..((t - 1 : ℝ≥0) : ℝ),
                b (pathwiseAdditiveSDESolution b (Λ (Mtilde 1 ω)) 0 s.toNNReal) =
              ∫ s in (0 : ℝ)..((t : ℝ) - 1), b (Z (1 + s.toNNReal)) := by
          rw [NNReal.coe_sub ht1]
          refine intervalIntegral.integral_congr fun s hs ↦ ?_
          rw [uIcc_of_le (sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht1))] at hs
          rcases eq_or_lt_of_le hs.1 with rfl | hs0
          · simp [Z]
          · have hgt : (1 : ℝ≥0) < 1 + s.toNNReal :=
              lt_add_of_pos_right 1 (Real.toNNReal_pos.mpr hs0)
            rw [hZ_right _ hgt]
            simp
        have hcongr2 :
            ∫ s in (0 : ℝ)..((t : ℝ) - 1), b (Z (1 + s.toNNReal)) =
              ∫ s in (0 : ℝ)..((t : ℝ) - 1), b (Z (s + 1).toNNReal) := by
          have ht1r : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
          refine intervalIntegral.integral_congr fun s hs ↦ ?_
          rw [uIcc_of_le (sub_nonneg.mpr ht1r)] at hs
          rw [Real.toNNReal_add hs.1 zero_le_one, Real.toNNReal_one, add_comm]
        rw [hcongr1, hcongr2,
          intervalIntegral.integral_comp_add_right (fun r : ℝ ↦ b (Z r.toNNReal)) 1]
        ring_nf
      have hadj : ∫ s in (0 : ℝ)..(t : ℝ), b (Z s.toNNReal) =
          (∫ s in (0 : ℝ)..(1 : ℝ), b (Z s.toNNReal)) +
            ∫ s in (1 : ℝ)..(t : ℝ), b (Z s.toNNReal) :=
        (intervalIntegral.integral_add_adjacent_intervals
          ((hlip.continuous.comp (hZ_cont.comp continuous_real_toNNReal)).intervalIntegrable 0 1)
          ((hlip.continuous.comp (hZ_cont.comp continuous_real_toNNReal)).intervalIntegrable
            1 t)).symm
      have hw_tail : unitPathExtend (aeUnitIntervalRestrict B ω) t =
          unitPathExtend (aeUnitIntervalRestrict B ω) 1 := by
        have h1r : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
        rw [unitPathExtend_apply, unitPathExtend_apply]
        congr 1
        ext
        simp [h1r]
      have h1 := hΛ_step 1 le_rfl
      simp only [NNReal.coe_one] at h1
      have h0t : (0 : ℝ≥0 → ℝ) (t - 1) - (0 : ℝ≥0 → ℝ) 0 = 0 := by simp
      rw [h0t, add_zero] at htail
      rw [hsub, htail, htail_shift, hadj, hw_tail]
      linarith
  have huniq := eq_pathwiseAdditiveSDESolution_of_solvesPathwiseAdditiveSDE hK hb_lip
    (continuous_unitPathExtend (aeUnitIntervalRestrict B ω)) hZ_sol
  intro t
  have ht1 : unitInterval.toNNReal t ≤ 1 := NNReal.coe_le_coe.mp (unitInterval.le_one t)
  have hZt : Z (unitInterval.toNNReal t) =
      pathwiseAdditiveSDESolution b (Λ x) (unitPathExtend (aeUnitIntervalRestrict B ω))
        (unitInterval.toNNReal t) := congrFun huniq (unitInterval.toNNReal t)
  rw [heq (unitInterval.toNNReal t) ht1, lampertiPathFlow_apply hσ, ← hZt]
  dsimp only [Z, Λ]
  simp only [ht1, ↓reduceIte]
  rw [lampertiInv_lampertiTransform hσ.contDiff_one hσ.pos]

/-- Uniqueness in law: under `IsBoundedC2Coeff δ L σ`, the path law `processUnitLaw S M` on
`(C(unitInterval, ℝ), ℱ)` of any solution `M` to `SolvesMartingaleDiffSDE ℱ B S hB σ x M`
equals `canonicalDiffLaw σ x`. -/
theorem SolvesMartingaleDiffSDE.processUnitLaw_eq_canonicalDiffLaw
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : ℝ≥0 → Ω → ℝ} {S : Measure Ω} {hB : IsFilteredPreBrownianReal ℱ B S}
    {δ L : ℝ} {σ : ℝ → ℝ} (hσ : IsBoundedC2Coeff δ L σ) {x : ℝ} {M : ℝ≥0 → Ω → ℝ}
    (hM : SolvesMartingaleDiffSDE ℱ B S hB σ x M) :
    processUnitLaw S M = canonicalDiffLaw σ x := by
  classical
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  let B₀ : ℝ≥0 → Ω → ℝ := fun t ω ↦ if Continuous (fun s ↦ B s ω) then B t ω else 0
  have hB₀_cont : ∀ ω, Continuous (fun t ↦ B₀ t ω) := fun ω ↦ by
    dsimp only [B₀]
    split_ifs with hc
    · exact hc
    · exact continuous_const
  have hB₀_ae : ∀ t : ℝ≥0, B t =ᵐ[S] B₀ t := fun t ↦
    hM.ae_continuous_B.mono fun ω hc ↦ by simp only [B₀, hc, ↓reduceIte]
  have hB₀_pre : IsPreBrownianReal B₀ S := hB.toIsPreBrownianReal.congr hB₀_ae
  have hlaw_B₀ : HasLaw (unitIntervalRestrict B₀ hB₀_cont) stdWienerMeasure S :=
    hasLaw_unitIntervalRestrict_stdWienerMeasure hB₀_pre hB₀_cont
  have hae_B : aeUnitIntervalRestrict B =ᵐ[S] unitIntervalRestrict B₀ hB₀_cont := by
    filter_upwards [hM.ae_continuous_B] with ω hcB
    ext t
    rw [aeUnitIntervalRestrict_apply_of_continuous hcB, unitIntervalRestrict_apply]
    simp only [B₀, hcB, ↓reduceIte]
  have hae_M : aeUnitIntervalRestrict M =ᵐ[S]
      lampertiPathFlow σ x ∘ unitIntervalRestrict B₀ hB₀_cont := by
    filter_upwards [hM.ae_continuous, hM.ae_eq_lampertiPathFlow_on_unitInterval hσ,
      hae_B] with ω hcM hflow hBω
    ext t
    rw [aeUnitIntervalRestrict_apply_toNNReal hcM, hflow t, Function.comp_apply, hBω]
  rw [processUnitLaw_def, Measure.map_congr hae_M, ← AEMeasurable.map_map_of_aemeasurable
      (continuous_lampertiPathFlow hσ x).measurable.aemeasurable hlaw_B₀.aemeasurable,
    hlaw_B₀.map_eq, canonicalDiffLaw_def]

end Uniqueness

end

end Papers.arxiv_2207_03312

end
