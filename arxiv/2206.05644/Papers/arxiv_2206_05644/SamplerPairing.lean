module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ildebrando Magnani, "Monte Carlo with Soft
   Constraints: the Surface Augmented Sampler", arXiv:2206.05644 (v1),
   https://arxiv.org/abs/2206.05644. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Papers.arxiv_2206_05644.SamplerKernel

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Integral
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Probability.Kernel.WithDensity

/-!
# Bilinear Pairings and Bounded Self-Adjointness of the Surface Augmented Sampler

Formalization of the bilinear pairing expansion and bounded self-adjointness of the Surface
Augmented Sampler Markov operator $R$ in Section 5 (Verifying the Invariant Measure) of Ildebrando
Magnani's *Monte Carlo with Soft Constraints: the Surface Augmented Sampler* (`arXiv:2206.05644v1`):
decomposition of the component bilinear pairings $\langle \varphi, R_{ij}^\lambda \psi \rangle_\rho$
into diagonal rejection terms and off-diagonal accepted jump integrals, symmetry of diagonal and
summed off-diagonal pairings via pointwise detailed balance, and self-adjointness of $R$ on
bounded measurable functions and on $C_b(\Omega)$.

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `Papers.arxiv_2206_05644.componentPairing`: component bilinear form
  $\langle \varphi, R_{ij}^\lambda \psi \rangle_\rho$ (Equation (5.5)).

## Main theorems

* `Papers.arxiv_2206_05644.component_pairing_eq`: bilinear pairing expansion (Equation (5.5)).
* `Papers.arxiv_2206_05644.diag_component_symm`, `offDiag_sum_symm`: symmetry of diagonal
  (Equation (5.6)) and summed off-diagonal (Equations (5.7)–(5.11)) pairings.
* `Papers.arxiv_2206_05644.sasKernel_selfAdjoint_boundedMeasurable`,
  `sasKernel_selfAdjoint_boundedContinuous`: self-adjointness of $R$ on bounded measurable
  functions and on $C_b(\Omega)$ (Section 5, following Equation (5.11)).

## Source correspondence

* `arXiv:2206.05644v1`, Section 5 (Verifying the Invariant Measure, Equations (5.4)–(5.11)).
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MeasureTheory

namespace Papers.arxiv_2206_05644

/-! ### 1. Component Bilinear Pairings and Symmetry -/

/-- Component bilinear form
$\langle \varphi, R_{ij}^\lambda \psi \rangle_\rho =
\int \varphi(x) \lambda_{ij}(x) \left(\int \psi(y) R_{ij}(x, dy)\right) \rho(dx)$
(Equation (5.5)). -/
noncomputable def componentPairing {Ω : Type*} [MeasurableSpace Ω]
    (L : LabelProbs) (Ω₁ Ω₂ : Set Ω) (μ₁ μ₂ : Measure Ω) (f₁ f₂ : Ω → ℝ)
    (h : Fin 2 → Fin 2 → Ω → Ω → ℝ) (Z : ℝ) [SFinite μ₁] [SFinite μ₂]
    (i j : Fin 2) (φ ψ : Ω → ℝ) : ℝ :=
  ∫ x, φ x * (labelWeight L Ω₁ Ω₂ i j x *
    ∫ y, ψ y ∂(componentKernel L Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ h i j x))
    ∂(augmentedMeasure Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ Z)

theorem componentPairing_def {Ω : Type*} [MeasurableSpace Ω]
    (L : LabelProbs) (Ω₁ Ω₂ : Set Ω) (μ₁ μ₂ : Measure Ω) (f₁ f₂ : Ω → ℝ)
    (h : Fin 2 → Fin 2 → Ω → Ω → ℝ) (Z : ℝ) [SFinite μ₁] [SFinite μ₂]
    (i j : Fin 2) (φ ψ : Ω → ℝ) :
    componentPairing L Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ h Z i j φ ψ =
      ∫ x, φ x * (labelWeight L Ω₁ Ω₂ i j x *
        ∫ y, ψ y ∂(componentKernel L Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ h i j x))
        ∂(augmentedMeasure Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ Z) := by
  rw [componentPairing]

private lemma norm_bound_nonneg {α : Type*} {φ : α → ℝ} (hφ : ∃ C, ∀ x, ‖φ x‖ ≤ C) :
    ∃ C, 0 ≤ C ∧ ∀ x, ‖φ x‖ ≤ C := by
  obtain ⟨C₀, hC₀⟩ := hφ
  exact ⟨max C₀ 0, le_max_right _ _, fun x ↦ (hC₀ x).trans (le_max_left _ _)⟩

private theorem nonneg_regimeDensity {Ω : Type*} {f₁ f₂ : Ω → ℝ}
    (hf₁ : ∀ x, 0 ≤ f₁ x) (hf₂ : ∀ x, 0 ≤ f₂ x) (k : Fin 2) (x : Ω) :
    0 ≤ regimeDensity f₁ f₂ k x := by
  fin_cases k <;> simp [hf₁ x, hf₂ x]

private theorem labelWeight_eq_zero_of_notMem {Ω : Type*} (L : LabelProbs)
    {Ω₁ Ω₂ : Set Ω} (i j : Fin 2) {x : Ω} (hx : x ∉ regimeSet Ω₁ Ω₂ i) :
    labelWeight L Ω₁ Ω₂ i j x = 0 := by
  rw [labelWeight_apply]
  have hx' : x ∉ if i = 0 then Ω₁ else Ω₂ := by rwa [← regimeSet_def]
  simp [hx']

private theorem isFiniteMeasure_regimeWithDensity {Ω : Type*} [MeasurableSpace Ω]
    {Ω_k : Set Ω} {μ_k : Measure Ω} {f_k : Ω → ℝ}
    (hf_int : IntegrableOn f_k Ω_k μ_k) :
    IsFiniteMeasure ((μ_k.restrict Ω_k).withDensity (fun x ↦ ENNReal.ofReal (f_k x))) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact (lintegral_mono fun x ↦ Real.ofReal_le_eNorm (f_k x)).trans_lt hf_int.2

private theorem isFiniteMeasure_acceptMeasure {Ω : Type*} [MeasurableSpace Ω]
    {Ω_j : Set Ω} {μ_j : Measure Ω} {g : Ω → ℝ≥0∞}
    (hg : ∫⁻ y in Ω_j, g y ∂μ_j ≤ 1) :
    IsFiniteMeasure ((μ_j.restrict Ω_j).withDensity g) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact hg.trans_lt ENNReal.one_lt_top

private theorem acceptIntegral_eq {Ω : Type*} [MeasurableSpace Ω]
    (L : LabelProbs) {Ω₁ Ω₂ : Set Ω} (hΩ₁ : MeasurableSet Ω₁) (hΩ₂ : MeasurableSet Ω₂)
    (μ₁ μ₂ : Measure Ω) {f₁ f₂ : Ω → ℝ} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hf₁_nonneg : ∀ x, 0 ≤ f₁ x) (hf₂_nonneg : ∀ x, 0 ≤ f₂ x)
    {h : Fin 2 → Fin 2 → Ω → Ω → ℝ} (hh : ∀ i j, Measurable (Function.uncurry (h i j)))
    (hh_nonneg : ∀ i j x y, 0 ≤ h i j x y)
    (i j : Fin 2) (x : Ω) (ψ : Ω → ℝ) :
    ∫ y, ψ y ∂(((regimeMeasure μ₁ μ₂ j).restrict (regimeSet Ω₁ Ω₂ j)).withDensity
      (mhProposalKernelDensity L Ω₁ Ω₂ f₁ f₂ h i j x)) =
      ∫ y in regimeSet Ω₁ Ω₂ j,
        (mhAccept (regimeDensity f₁ f₂) (labelWeight L Ω₁ Ω₂) h i j x y * h i j x y) * ψ y
        ∂(regimeMeasure μ₁ μ₂ j) := by
  have hm : Measurable (mhProposalKernelDensity L Ω₁ Ω₂ f₁ f₂ h i j x) :=
    (measurable_mhProposalKernelDensity L hΩ₁ hΩ₂ hf₁ hf₂ hh i j).of_uncurry_left
  rw [integral_withDensity_eq_integral_toReal_smul hm
    (ae_of_all _ fun y ↦ by rw [mhProposalKernelDensity_apply]; exact ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun (measurable_regimeSet hΩ₁ hΩ₂ j) fun y _ ↦ ?_
  rw [mhProposalKernelDensity_apply, ENNReal.toReal_ofReal (mul_nonneg
    (mhAccept_nonneg (nonneg_regimeDensity hf₁_nonneg hf₂_nonneg)
      (labelWeight_nonneg L Ω₁ Ω₂) hh_nonneg i j x y)
    (hh_nonneg i j x y)), smul_eq_mul]

private theorem measurable_acceptProd {Ω : Type*} [MeasurableSpace Ω]
    (L : LabelProbs) {Ω₁ Ω₂ : Set Ω} (hΩ₁ : MeasurableSet Ω₁) (hΩ₂ : MeasurableSet Ω₂)
    {f₁ f₂ : Ω → ℝ} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hf₁_nonneg : ∀ x, 0 ≤ f₁ x) (hf₂_nonneg : ∀ x, 0 ≤ f₂ x)
    {h : Fin 2 → Fin 2 → Ω → Ω → ℝ} (hh : ∀ i j, Measurable (Function.uncurry (h i j)))
    (hh_nonneg : ∀ i j x y, 0 ≤ h i j x y)
    (i j : Fin 2) (x : Ω) :
    Measurable (fun y ↦
      mhAccept (regimeDensity f₁ f₂) (labelWeight L Ω₁ Ω₂) h i j x y * h i j x y) := by
  have h_nn : ∀ y, 0 ≤
      mhAccept (regimeDensity f₁ f₂) (labelWeight L Ω₁ Ω₂) h i j x y * h i j x y := fun y ↦
    mul_nonneg (mhAccept_nonneg (nonneg_regimeDensity hf₁_nonneg hf₂_nonneg)
      (labelWeight_nonneg L Ω₁ Ω₂) hh_nonneg i j x y) (hh_nonneg i j x y)
  have h_eq : (fun y ↦ mhAccept (regimeDensity f₁ f₂) (labelWeight L Ω₁ Ω₂) h i j x y *
      h i j x y) = fun y ↦ (mhProposalKernelDensity L Ω₁ Ω₂ f₁ f₂ h i j x y).toReal :=
    funext fun y ↦ by rw [mhProposalKernelDensity_apply, ENNReal.toReal_ofReal (h_nn y)]
  rw [h_eq]
  exact ((measurable_mhProposalKernelDensity L hΩ₁ hΩ₂ hf₁ hf₂ hh i j).of_uncurry_left
    (x := x)).ennreal_toReal

private theorem acceptIntegral_le_one {Ω : Type*} [MeasurableSpace Ω]
    (L : LabelProbs) {Ω₁ Ω₂ : Set Ω} (hΩ₁ : MeasurableSet Ω₁) (hΩ₂ : MeasurableSet Ω₂)
    (μ₁ μ₂ : Measure Ω) {f₁ f₂ : Ω → ℝ} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hf₁_nonneg : ∀ x, 0 ≤ f₁ x) (hf₂_nonneg : ∀ x, 0 ≤ f₂ x)
    {h : Fin 2 → Fin 2 → Ω → Ω → ℝ} (hh : ∀ i j, Measurable (Function.uncurry (h i j)))
    (hh_nonneg : ∀ i j x y, 0 ≤ h i j x y)
    (h_subprob : ∀ i j, ∀ x ∈ regimeSet Ω₁ Ω₂ i,
      ∫⁻ y in regimeSet Ω₁ Ω₂ j,
        mhProposalKernelDensity L Ω₁ Ω₂ f₁ f₂ h i j x y ∂(regimeMeasure μ₁ μ₂ j) ≤ 1)
    (i j : Fin 2) {x : Ω} (hx : x ∈ regimeSet Ω₁ Ω₂ i) :
    ∫ y in regimeSet Ω₁ Ω₂ j,
      mhAccept (regimeDensity f₁ f₂) (labelWeight L Ω₁ Ω₂) h i j x y * h i j x y
      ∂(regimeMeasure μ₁ μ₂ j) ≤ 1 := by
  have h_nn : ∀ y, 0 ≤
      mhAccept (regimeDensity f₁ f₂) (labelWeight L Ω₁ Ω₂) h i j x y * h i j x y := fun y ↦
    mul_nonneg (mhAccept_nonneg (nonneg_regimeDensity hf₁_nonneg hf₂_nonneg)
      (labelWeight_nonneg L Ω₁ Ω₂) hh_nonneg i j x y) (hh_nonneg i j x y)
  have h_meas := measurable_acceptProd L hΩ₁ hΩ₂ hf₁ hf₂ hf₁_nonneg hf₂_nonneg hh hh_nonneg i j x
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h_nn) h_meas.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h_subprob i j x hx)

private theorem integrable_acceptProd {Ω : Type*} [MeasurableSpace Ω]
    (L : LabelProbs) {Ω₁ Ω₂ : Set Ω} (hΩ₁ : MeasurableSet Ω₁) (hΩ₂ : MeasurableSet Ω₂)
    (μ₁ μ₂ : Measure Ω) {f₁ f₂ : Ω → ℝ} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hf₁_nonneg : ∀ x, 0 ≤ f₁ x) (hf₂_nonneg : ∀ x, 0 ≤ f₂ x)
    {h : Fin 2 → Fin 2 → Ω → Ω → ℝ} (hh : ∀ i j, Measurable (Function.uncurry (h i j)))
    (hh_nonneg : ∀ i j x y, 0 ≤ h i j x y)
    (h_subprob : ∀ i j, ∀ x ∈ regimeSet Ω₁ Ω₂ i,
      ∫⁻ y in regimeSet Ω₁ Ω₂ j,
        mhProposalKernelDensity L Ω₁ Ω₂ f₁ f₂ h i j x y ∂(regimeMeasure μ₁ μ₂ j) ≤ 1)
    (i j : Fin 2) {x : Ω} (hx : x ∈ regimeSet Ω₁ Ω₂ i) :
    Integrable (fun y ↦
      mhAccept (regimeDensity f₁ f₂) (labelWeight L Ω₁ Ω₂) h i j x y * h i j x y)
      ((regimeMeasure μ₁ μ₂ j).restrict (regimeSet Ω₁ Ω₂ j)) := by
  have hm := measurable_acceptProd L hΩ₁ hΩ₂ hf₁ hf₂ hf₁_nonneg hf₂_nonneg hh hh_nonneg i j x
  have h_nn : ∀ y, 0 ≤
      mhAccept (regimeDensity f₁ f₂) (labelWeight L Ω₁ Ω₂) h i j x y * h i j x y := fun y ↦
    mul_nonneg (mhAccept_nonneg (nonneg_regimeDensity hf₁_nonneg hf₂_nonneg)
      (labelWeight_nonneg L Ω₁ Ω₂) hh_nonneg i j x y) (hh_nonneg i j x y)
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  simp_rw [Real.eNorm_eq_ofReal (h_nn _), ← mhProposalKernelDensity_apply]
  exact (h_subprob i j x hx).trans_lt ENNReal.one_lt_top

private theorem norm_integral_accKer_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (hμ : μ Set.univ ≤ 1) {ψ : Ω → ℝ} {Cψ : ℝ}
    (hCψ0 : 0 ≤ Cψ) (hCψ : ∀ y, ‖ψ y‖ ≤ Cψ) :
    ‖∫ y, ψ y ∂μ‖ ≤ Cψ := by
  have : IsFiniteMeasure μ := ⟨hμ.trans_lt ENNReal.one_lt_top⟩
  have h_univ : μ.real Set.univ ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hμ)
  calc
    ‖∫ y, ψ y ∂μ‖ ≤ ∫ y, ‖ψ y‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ _, Cψ ∂μ := integral_mono_of_nonneg
      (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const Cψ) (ae_of_all _ hCψ)
    _ = μ.real Set.univ * Cψ := by simp [smul_eq_mul]
    _ ≤ 1 * Cψ := mul_le_mul_of_nonneg_right h_univ hCψ0
    _ = Cψ := one_mul Cψ

private theorem norm_accKer_term_le {Ω : Type*} [MeasurableSpace Ω]
    (L : LabelProbs) {Ω₁ Ω₂ : Set Ω} (i j : Fin 2)
    (accKer : Kernel Ω Ω) (h_acc_univ : ∀ x ∈ regimeSet Ω₁ Ω₂ i, (accKer x) Set.univ ≤ 1)
    {φ ψ : Ω → ℝ} {Cφ Cψ : ℝ}
    (hCφ0 : 0 ≤ Cφ) (hCφ : ∀ x, ‖φ x‖ ≤ Cφ)
    (hCψ0 : 0 ≤ Cψ) (hCψ : ∀ x, ‖ψ x‖ ≤ Cψ) (x : Ω) :
    ‖φ x * labelWeight L Ω₁ Ω₂ i j x * ∫ y, ψ y ∂(accKer x)‖ ≤ Cφ * Cψ := by
  by_cases hx : x ∈ regimeSet Ω₁ Ω₂ i
  · have h_int_le := norm_integral_accKer_le (h_acc_univ x hx) hCψ0 hCψ
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (labelWeight_nonneg L Ω₁ Ω₂ i j x)]
    calc
      ‖φ x‖ * labelWeight L Ω₁ Ω₂ i j x * ‖∫ y, ψ y ∂(accKer x)‖
        ≤ Cφ * 1 * Cψ := mul_le_mul (mul_le_mul (hCφ x) (labelWeight_le_one L Ω₁ Ω₂ i j x)
          (labelWeight_nonneg L Ω₁ Ω₂ i j x) hCφ0) h_int_le (norm_nonneg _)
          (mul_nonneg hCφ0 zero_le_one)
      _ = Cφ * Cψ := by ring
  · rw [labelWeight_eq_zero_of_notMem L i j hx]; simp [mul_nonneg hCφ0 hCψ0]

private theorem jump_integral_swap {Ω : Type*} [MeasurableSpace Ω]
    (L : LabelProbs) {Ω₁ Ω₂ : Set Ω} (hΩ₁ : MeasurableSet Ω₁) (hΩ₂ : MeasurableSet Ω₂)
    (μ₁ μ₂ : Measure Ω) [SFinite μ₁] [SFinite μ₂]
    {f₁ f₂ : Ω → ℝ} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hf₁_nonneg : ∀ x, 0 ≤ f₁ x) (hf₂_nonneg : ∀ x, 0 ≤ f₂ x)
    (hf₁_int : IntegrableOn f₁ Ω₁ μ₁) (hf₂_int : IntegrableOn f₂ Ω₂ μ₂)
    {h : Fin 2 → Fin 2 → Ω → Ω → ℝ} (hh : ∀ i j, Measurable (Function.uncurry (h i j)))
    (hh_nonneg : ∀ i j x y, 0 ≤ h i j x y)
    (h_subprob : ∀ i j, ∀ x ∈ regimeSet Ω₁ Ω₂ i,
      ∫⁻ y in regimeSet Ω₁ Ω₂ j,
        mhProposalKernelDensity L Ω₁ Ω₂ f₁ f₂ h i j x y ∂(regimeMeasure μ₁ μ₂ j) ≤ 1)
    (i j : Fin 2) {φ ψ : Ω → ℝ}
    (hφ_meas : Measurable φ) (hφ_bdd : ∃ C, ∀ x, ‖φ x‖ ≤ C)
    (hψ_meas : Measurable ψ) (hψ_bdd : ∃ C, ∀ x, ‖ψ x‖ ≤ C) :
    (∫ x in regimeSet Ω₁ Ω₂ i, ∫ y in regimeSet Ω₁ Ω₂ j,
      φ x * ψ y *
        (regimeDensity f₁ f₂ i x * labelWeight L Ω₁ Ω₂ i j x * h i j x y *
          mhAccept (regimeDensity f₁ f₂) (labelWeight L Ω₁ Ω₂) h i j x y)
      ∂(regimeMeasure μ₁ μ₂ j) ∂(regimeMeasure μ₁ μ₂ i)) =
    (∫ x in regimeSet Ω₁ Ω₂ j, ∫ y in regimeSet Ω₁ Ω₂ i,
      φ y * ψ x *
        (regimeDensity f₁ f₂ j x * labelWeight L Ω₁ Ω₂ j i x * h j i x y *
          mhAccept (regimeDensity f₁ f₂) (labelWeight L Ω₁ Ω₂) h j i x y)
      ∂(regimeMeasure μ₁ μ₂ i) ∂(regimeMeasure μ₁ μ₂ j)) := by
  obtain ⟨Cφ, hCφ0, hCφ⟩ := norm_bound_nonneg hφ_bdd
  obtain ⟨Cψ, hCψ0, hCψ⟩ := norm_bound_nonneg hψ_bdd
  let F : Ω × Ω → ℝ := fun p ↦
    φ p.1 * ψ p.2 *
      (regimeDensity f₁ f₂ i p.1 * labelWeight L Ω₁ Ω₂ i j p.1 * h i j p.1 p.2 *
        mhAccept (regimeDensity f₁ f₂) (labelWeight L Ω₁ Ω₂) h i j p.1 p.2)
  have hF_meas : Measurable F := by
    have hfi : Measurable (fun p : Ω × Ω ↦ regimeDensity f₁ f₂ i p.1) :=
      (measurable_regimeDensity hf₁ hf₂ i).comp measurable_fst
    have hwi : Measurable (fun p : Ω × Ω ↦ labelWeight L Ω₁ Ω₂ i j p.1) :=
      (measurable_labelWeight L hΩ₁ hΩ₂ i j).comp measurable_fst
    exact ((hφ_meas.comp measurable_fst).mul (hψ_meas.comp measurable_snd)).mul
      (((hfi.mul hwi).mul (hh i j)).mul (measurable_mhAccept L hΩ₁ hΩ₂ hf₁ hf₂ hh i j))
  have h_dom_bound : ∀ x y, ‖F (x, y)‖ ≤ (Cφ * Cψ * regimeDensity f₁ f₂ i x) *
      (mhAccept (regimeDensity f₁ f₂) (labelWeight L Ω₁ Ω₂) h i j x y * h i j x y) := by
    intro x y
    have hfi0 := nonneg_regimeDensity hf₁_nonneg hf₂_nonneg i x
    have hwi0 := labelWeight_nonneg L Ω₁ Ω₂ i j x
    have hh0 := hh_nonneg i j x y
    have ha0 := mhAccept_nonneg (nonneg_regimeDensity hf₁_nonneg hf₂_nonneg)
      (labelWeight_nonneg L Ω₁ Ω₂) hh_nonneg i j x y
    have h_pos_prod : 0 ≤ regimeDensity f₁ f₂ i x * labelWeight L Ω₁ Ω₂ i j x * h i j x y *
        mhAccept (regimeDensity f₁ f₂) (labelWeight L Ω₁ Ω₂) h i j x y :=
      mul_nonneg (mul_nonneg (mul_nonneg hfi0 hwi0) hh0) ha0
    have h_le : regimeDensity f₁ f₂ i x * labelWeight L Ω₁ Ω₂ i j x * h i j x y *
        mhAccept (regimeDensity f₁ f₂) (labelWeight L Ω₁ Ω₂) h i j x y ≤
        regimeDensity f₁ f₂ i x * 1 * h i j x y *
          mhAccept (regimeDensity f₁ f₂) (labelWeight L Ω₁ Ω₂) h i j x y := by
      gcongr; exact labelWeight_le_one L Ω₁ Ω₂ i j x
    dsimp only [F]
    rw [norm_mul, norm_mul, Real.norm_of_nonneg h_pos_prod]
    calc
      ‖φ x‖ * ‖ψ y‖ * _ ≤ (Cφ * Cψ) *
          (regimeDensity f₁ f₂ i x * 1 * h i j x y *
            mhAccept (regimeDensity f₁ f₂) (labelWeight L Ω₁ Ω₂) h i j x y) :=
        mul_le_mul (mul_le_mul (hCφ x) (hCψ y) (norm_nonneg _) hCφ0) h_le h_pos_prod
          (mul_nonneg hCφ0 hCψ0)
      _ = _ := by ring
  have hF_int : Integrable F
      (((regimeMeasure μ₁ μ₂ i).restrict (regimeSet Ω₁ Ω₂ i)).prod
        ((regimeMeasure μ₁ μ₂ j).restrict (regimeSet Ω₁ Ω₂ j))) := by
    rw [integrable_prod_iff hF_meas.aestronglyMeasurable]
    refine ⟨ae_restrict_mem (measurable_regimeSet hΩ₁ hΩ₂ i) |>.mono fun x hx ↦ ?_, ?_⟩
    · exact ((integrable_acceptProd L hΩ₁ hΩ₂ μ₁ μ₂ hf₁ hf₂ hf₁_nonneg hf₂_nonneg
        hh hh_nonneg h_subprob i j hx).const_mul _).mono'
        (hF_meas.comp measurable_prodMk_left).aestronglyMeasurable
        (ae_of_all _ fun y ↦ h_dom_bound x y)
    · have hf_i_int : IntegrableOn (regimeDensity f₁ f₂ i) (regimeSet Ω₁ Ω₂ i)
          (regimeMeasure μ₁ μ₂ i) := by
        fin_cases i <;> simpa using ‹_›
      refine (hf_i_int.const_mul (Cφ * Cψ)).mono'
        (MeasureTheory.StronglyMeasurable.integral_prod_right' (f := fun p ↦ ‖F p‖)
          hF_meas.norm.stronglyMeasurable).aestronglyMeasurable
        (ae_restrict_mem (measurable_regimeSet hΩ₁ hΩ₂ i) |>.mono fun x hx ↦ ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      calc
        ∫ y in regimeSet Ω₁ Ω₂ j, ‖F (x, y)‖ ∂(regimeMeasure μ₁ μ₂ j)
          ≤ ∫ y in regimeSet Ω₁ Ω₂ j, (Cφ * Cψ * regimeDensity f₁ f₂ i x) *
              (mhAccept (regimeDensity f₁ f₂) (labelWeight L Ω₁ Ω₂) h i j x y * h i j x y)
              ∂(regimeMeasure μ₁ μ₂ j) :=
            integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
              ((integrable_acceptProd L hΩ₁ hΩ₂ μ₁ μ₂ hf₁ hf₂ hf₁_nonneg hf₂_nonneg
                hh hh_nonneg h_subprob i j hx).const_mul _)
              (ae_of_all _ fun y ↦ h_dom_bound x y)
        _ = (Cφ * Cψ * regimeDensity f₁ f₂ i x) * ∫ y in regimeSet Ω₁ Ω₂ j,
              mhAccept (regimeDensity f₁ f₂) (labelWeight L Ω₁ Ω₂) h i j x y * h i j x y
              ∂(regimeMeasure μ₁ μ₂ j) := integral_const_mul _ _
        _ ≤ (Cφ * Cψ * regimeDensity f₁ f₂ i x) * 1 := by
            gcongr
            · exact mul_nonneg (mul_nonneg hCφ0 hCψ0)
                (nonneg_regimeDensity hf₁_nonneg hf₂_nonneg i x)
            · exact acceptIntegral_le_one L hΩ₁ hΩ₂ μ₁ μ₂ hf₁ hf₂ hf₁_nonneg hf₂_nonneg
                hh hh_nonneg h_subprob i j hx
        _ = Cφ * Cψ * regimeDensity f₁ f₂ i x := mul_one _
  calc
    ∫ x in regimeSet Ω₁ Ω₂ i, ∫ y in regimeSet Ω₁ Ω₂ j, F (x, y)
        ∂(regimeMeasure μ₁ μ₂ j) ∂(regimeMeasure μ₁ μ₂ i)
      = ∫ y in regimeSet Ω₁ Ω₂ j, ∫ x in regimeSet Ω₁ Ω₂ i, F (x, y)
          ∂(regimeMeasure μ₁ μ₂ i) ∂(regimeMeasure μ₁ μ₂ j) := integral_integral_swap hF_int
    _ = ∫ x in regimeSet Ω₁ Ω₂ j, ∫ y in regimeSet Ω₁ Ω₂ i,
          φ y * ψ x *
            (regimeDensity f₁ f₂ j x * labelWeight L Ω₁ Ω₂ j i x * h j i x y *
              mhAccept (regimeDensity f₁ f₂) (labelWeight L Ω₁ Ω₂) h j i x y)
          ∂(regimeMeasure μ₁ μ₂ i) ∂(regimeMeasure μ₁ μ₂ j) := by
      refine setIntegral_congr_fun (measurable_regimeSet hΩ₁ hΩ₂ j) fun x _ ↦
        setIntegral_congr_fun (measurable_regimeSet hΩ₁ hΩ₂ i) fun y _ ↦ ?_
      dsimp only [F]
      rw [mhAccept_detailedBalance (nonneg_regimeDensity hf₁_nonneg hf₂_nonneg)
        (labelWeight_nonneg L Ω₁ Ω₂) hh_nonneg i j y x]

private theorem jump_term_eq {Ω : Type*} [MeasurableSpace Ω]
    (L : LabelProbs) {Ω₁ Ω₂ : Set Ω} (h_disj : Disjoint Ω₁ Ω₂)
    (hΩ₁ : MeasurableSet Ω₁) (hΩ₂ : MeasurableSet Ω₂)
    (μ₁ μ₂ : Measure Ω) [SFinite μ₁] [SFinite μ₂]
    {f₁ f₂ : Ω → ℝ} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hf₁_nonneg : ∀ x, 0 ≤ f₁ x) (hf₂_nonneg : ∀ x, 0 ≤ f₂ x)
    (hf₁_int : IntegrableOn f₁ Ω₁ μ₁) (hf₂_int : IntegrableOn f₂ Ω₂ μ₂)
    (Z : ℝ) (hZ : 0 < Z)
    {h : Fin 2 → Fin 2 → Ω → Ω → ℝ} (hh : ∀ i j, Measurable (Function.uncurry (h i j)))
    (hh_nonneg : ∀ i j x y, 0 ≤ h i j x y)
    (h_subprob : ∀ i j, ∀ x ∈ regimeSet Ω₁ Ω₂ i,
      ∫⁻ y in regimeSet Ω₁ Ω₂ j,
        mhProposalKernelDensity L Ω₁ Ω₂ f₁ f₂ h i j x y ∂(regimeMeasure μ₁ μ₂ j) ≤ 1)
    (i j : Fin 2) {φ ψ : Ω → ℝ}
    (hφ_meas : Measurable φ) (hφ_bdd : ∃ C, ∀ x, ‖φ x‖ ≤ C)
    (hψ_meas : Measurable ψ) (hψ_bdd : ∃ C, ∀ x, ‖ψ x‖ ≤ C) :
    (∫ x, φ x * labelWeight L Ω₁ Ω₂ i j x *
      (∫ y in regimeSet Ω₁ Ω₂ j,
        (mhAccept (regimeDensity f₁ f₂) (labelWeight L Ω₁ Ω₂) h i j x y * h i j x y) * ψ y
        ∂(regimeMeasure μ₁ μ₂ j))
      ∂(augmentedMeasure Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ Z)) =
    Z⁻¹ * ∫ x in regimeSet Ω₁ Ω₂ j, ∫ y in regimeSet Ω₁ Ω₂ i,
      φ y * ψ x *
        (regimeDensity f₁ f₂ j x * labelWeight L Ω₁ Ω₂ j i x * h j i x y *
          mhAccept (regimeDensity f₁ f₂) (labelWeight L Ω₁ Ω₂) h j i x y)
      ∂(regimeMeasure μ₁ μ₂ i) ∂(regimeMeasure μ₁ μ₂ j) := by
  obtain ⟨Cφ, hCφ0, hCφ⟩ := norm_bound_nonneg hφ_bdd
  obtain ⟨Cψ, hCψ0, hCψ⟩ := norm_bound_nonneg hψ_bdd
  let accKer : Kernel Ω Ω :=
    Kernel.withDensity ((Kernel.const Ω (regimeMeasure μ₁ μ₂ j)).restrict
      (measurable_regimeSet hΩ₁ hΩ₂ j)) (mhProposalKernelDensity L Ω₁ Ω₂ f₁ f₂ h i j)
  let G : Ω → ℝ := fun x ↦ φ x * labelWeight L Ω₁ Ω₂ i j x * ∫ y, ψ y ∂(accKer x)
  have hG_eq : ∀ x, φ x * labelWeight L Ω₁ Ω₂ i j x *
      (∫ y in regimeSet Ω₁ Ω₂ j,
        (mhAccept (regimeDensity f₁ f₂) (labelWeight L Ω₁ Ω₂) h i j x y * h i j x y) * ψ y
        ∂(regimeMeasure μ₁ μ₂ j)) = G x := by
    intro x
    by_cases hx : x ∈ regimeSet Ω₁ Ω₂ i
    · dsimp only [G, accKer]
      rw [Kernel.withDensity_apply _
          (measurable_mhProposalKernelDensity L hΩ₁ hΩ₂ hf₁ hf₂ hh i j),
        Kernel.restrict_apply, Kernel.const_apply,
        acceptIntegral_eq L hΩ₁ hΩ₂ μ₁ μ₂ hf₁ hf₂ hf₁_nonneg hf₂_nonneg hh hh_nonneg i j x ψ]
    · dsimp only [G]; rw [labelWeight_eq_zero_of_notMem L i j hx]; simp
  simp_rw [hG_eq]
  have hG_meas : Measurable G :=
    (hφ_meas.mul (measurable_labelWeight L hΩ₁ hΩ₂ i j)).mul
      (MeasureTheory.StronglyMeasurable.integral_kernel hψ_meas.stronglyMeasurable).measurable
  have h_acc_univ : ∀ x ∈ regimeSet Ω₁ Ω₂ i, (accKer x) Set.univ ≤ 1 := fun x hx ↦ by
    dsimp only [accKer]
    rw [Kernel.withDensity_apply _ (measurable_mhProposalKernelDensity L hΩ₁ hΩ₂ hf₁ hf₂ hh i j),
      Kernel.restrict_apply, Kernel.const_apply, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ]
    exact h_subprob i j x hx
  have hG_bdd : ∀ x, ‖G x‖ ≤ Cφ * Cψ :=
    norm_accKer_term_le L i j accKer h_acc_univ hCφ0 hCφ hCψ0 hCψ
  let ν₀ := (μ₁.restrict Ω₁).withDensity (fun x ↦ ENNReal.ofReal (f₁ x))
  let ν₁ := (μ₂.restrict Ω₂).withDensity (fun x ↦ ENNReal.ofReal (f₂ x))
  have : IsFiniteMeasure ν₀ := isFiniteMeasure_regimeWithDensity hf₁_int
  have : IsFiniteMeasure ν₁ := isFiniteMeasure_regimeWithDensity hf₂_int
  have hG_int₀ : Integrable G ν₀ :=
    Integrable.of_bound hG_meas.aestronglyMeasurable _ (ae_of_all _ hG_bdd)
  have hG_int₁ : Integrable G ν₁ :=
    Integrable.of_bound hG_meas.aestronglyMeasurable _ (ae_of_all _ hG_bdd)
  rw [augmentedMeasure_def, unnormAugmentedMeasure_def, integral_smul_measure,
    integral_add_measure hG_int₀ hG_int₁, ENNReal.toReal_ofReal (inv_nonneg.mpr hZ.le),
    smul_eq_mul]
  have hν₀ : ∫ x, G x ∂ν₀ = ∫ x in Ω₁, f₁ x * G x ∂μ₁ := by
    dsimp only [ν₀]
    rw [integral_withDensity_eq_integral_toReal_smul hf₁.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine setIntegral_congr_fun hΩ₁ fun x _ ↦ ?_
    rw [ENNReal.toReal_ofReal (hf₁_nonneg x), smul_eq_mul]
  have hν₁ : ∫ x, G x ∂ν₁ = ∫ x in Ω₂, f₂ x * G x ∂μ₂ := by
    dsimp only [ν₁]
    rw [integral_withDensity_eq_integral_toReal_smul hf₂.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine setIntegral_congr_fun hΩ₂ fun x _ ↦ ?_
    rw [ENNReal.toReal_ofReal (hf₂_nonneg x), smul_eq_mul]
  have h_sum_collapse : ∫ x, G x ∂ν₀ + ∫ x, G x ∂ν₁ =
      ∫ x in regimeSet Ω₁ Ω₂ i, regimeDensity f₁ f₂ i x * G x ∂(regimeMeasure μ₁ μ₂ i) := by
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · have h1_zero : ∫ x, G x ∂ν₁ = 0 := by
        rw [hν₁]; refine setIntegral_eq_zero_of_forall_eq_zero fun x hx2 ↦ ?_
        have hx1 : x ∉ regimeSet Ω₁ Ω₂ 0 := by simpa using disjoint_right.mp h_disj hx2
        dsimp only [G]; rw [labelWeight_eq_zero_of_notMem L 0 j hx1]; simp
      simp only [regimeSet_zero, regimeDensity_zero, regimeMeasure_zero, hν₀, h1_zero, add_zero]
    · have h0_zero : ∫ x, G x ∂ν₀ = 0 := by
        rw [hν₀]; refine setIntegral_eq_zero_of_forall_eq_zero fun x hx1 ↦ ?_
        have hx2 : x ∉ regimeSet Ω₁ Ω₂ 1 := by simpa using disjoint_left.mp h_disj hx1
        dsimp only [G]; rw [labelWeight_eq_zero_of_notMem L 1 j hx2]; simp
      simp only [regimeSet_one, regimeDensity_one, regimeMeasure_one, h0_zero, hν₁, zero_add]
  rw [h_sum_collapse]
  congr 1
  have h_inside :
      ∫ x in regimeSet Ω₁ Ω₂ i, regimeDensity f₁ f₂ i x * G x ∂(regimeMeasure μ₁ μ₂ i) =
      ∫ x in regimeSet Ω₁ Ω₂ i, ∫ y in regimeSet Ω₁ Ω₂ j,
        φ x * ψ y *
          (regimeDensity f₁ f₂ i x * labelWeight L Ω₁ Ω₂ i j x * h i j x y *
            mhAccept (regimeDensity f₁ f₂) (labelWeight L Ω₁ Ω₂) h i j x y)
        ∂(regimeMeasure μ₁ μ₂ j) ∂(regimeMeasure μ₁ μ₂ i) := by
    refine setIntegral_congr_fun (measurable_regimeSet hΩ₁ hΩ₂ i) fun x _ ↦ ?_
    rw [← hG_eq x, ← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun (measurable_regimeSet hΩ₁ hΩ₂ j) fun y _ ↦ ?_
    ring
  rw [h_inside]
  exact jump_integral_swap L hΩ₁ hΩ₂ μ₁ μ₂ hf₁ hf₂ hf₁_nonneg hf₂_nonneg
    hf₁_int hf₂_int hh hh_nonneg h_subprob i j hφ_meas ⟨Cφ, hCφ⟩ hψ_meas ⟨Cψ, hCψ⟩

/-- Bilinear pairing expansion for $R_{ij}^\lambda$ (Equation (5.5)):
splits into the diagonal rejection integral over $\rho$ and the swapped jump double integral
over $\mu_j$ and $\mu_i$ via detailed balance (Equation (5.4)). -/
theorem component_pairing_eq {Ω : Type*} [MeasurableSpace Ω]
    (L : LabelProbs) {Ω₁ Ω₂ : Set Ω}
    (h_disj : Disjoint Ω₁ Ω₂) (h_union : Ω₁ ∪ Ω₂ = Set.univ)
    (hΩ₁ : MeasurableSet Ω₁)
    (μ₁ μ₂ : Measure Ω) [SFinite μ₁] [SFinite μ₂]
    {f₁ f₂ : Ω → ℝ} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hf₁_nonneg : ∀ x, 0 ≤ f₁ x) (hf₂_nonneg : ∀ x, 0 ≤ f₂ x)
    (hf₁_int : IntegrableOn f₁ Ω₁ μ₁) (hf₂_int : IntegrableOn f₂ Ω₂ μ₂)
    (Z : ℝ) (hZ : 0 < Z)
    {h : Fin 2 → Fin 2 → Ω → Ω → ℝ} (hh : ∀ i j, Measurable (Function.uncurry (h i j)))
    (hh_nonneg : ∀ i j x y, 0 ≤ h i j x y)
    (h_subprob : ∀ i j, ∀ x ∈ regimeSet Ω₁ Ω₂ i,
      ∫⁻ y in regimeSet Ω₁ Ω₂ j,
        mhProposalKernelDensity L Ω₁ Ω₂ f₁ f₂ h i j x y ∂(regimeMeasure μ₁ μ₂ j) ≤ 1)
    (i j : Fin 2) {φ ψ : Ω → ℝ}
    (hφ_meas : Measurable φ) (hφ_bdd : ∃ C, ∀ x, ‖φ x‖ ≤ C)
    (hψ_meas : Measurable ψ) (hψ_bdd : ∃ C, ∀ x, ‖ψ x‖ ≤ C) :
    componentPairing L Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ h Z i j φ ψ =
      (∫ x, φ x * ψ x * labelWeight L Ω₁ Ω₂ i j x *
        (rejectionProb L Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ h i j x).toReal
        ∂(augmentedMeasure Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ Z)) +
      Z⁻¹ * ∫ x in regimeSet Ω₁ Ω₂ j, ∫ y in regimeSet Ω₁ Ω₂ i,
        φ y * ψ x *
          (regimeDensity f₁ f₂ j x * labelWeight L Ω₁ Ω₂ j i x * h j i x y *
            mhAccept (regimeDensity f₁ f₂) (labelWeight L Ω₁ Ω₂) h j i x y)
        ∂(regimeMeasure μ₁ μ₂ i) ∂(regimeMeasure μ₁ μ₂ j) := by
  have hΩ₂ := measurableSet_snd_of_partition h_disj h_union hΩ₁
  obtain ⟨Cφ, hCφ0, hCφ⟩ := norm_bound_nonneg hφ_bdd
  obtain ⟨Cψ, hCψ0, hCψ⟩ := norm_bound_nonneg hψ_bdd
  have : IsFiniteMeasure (augmentedMeasure Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ Z) :=
    isFiniteMeasure_augmentedMeasure hf₁_int hf₂_int
  let accKer : Kernel Ω Ω :=
    Kernel.withDensity ((Kernel.const Ω (regimeMeasure μ₁ μ₂ j)).restrict
      (measurable_regimeSet hΩ₁ hΩ₂ j)) (mhProposalKernelDensity L Ω₁ Ω₂ f₁ f₂ h i j)
  let T₁ : Ω → ℝ := fun x ↦
    φ x * ψ x * labelWeight L Ω₁ Ω₂ i j x * (rejectionProb L Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ h i j x).toReal
  let T₂ : Ω → ℝ := fun x ↦
    φ x * labelWeight L Ω₁ Ω₂ i j x * ∫ y, ψ y ∂(accKer x)
  have h_accKer_eq : ∀ x, ∫ y, ψ y ∂(accKer x) =
      ∫ y in regimeSet Ω₁ Ω₂ j,
        (mhAccept (regimeDensity f₁ f₂) (labelWeight L Ω₁ Ω₂) h i j x y * h i j x y) * ψ y
        ∂(regimeMeasure μ₁ μ₂ j) := fun x ↦ by
    dsimp only [accKer]
    rw [Kernel.withDensity_apply _ (measurable_mhProposalKernelDensity L hΩ₁ hΩ₂ hf₁ hf₂ hh i j),
      Kernel.restrict_apply, Kernel.const_apply,
      acceptIntegral_eq L hΩ₁ hΩ₂ μ₁ μ₂ hf₁ hf₂ hf₁_nonneg hf₂_nonneg hh hh_nonneg i j x ψ]
  have h_split : ∀ x, φ x * (labelWeight L Ω₁ Ω₂ i j x *
      ∫ y, ψ y ∂(componentKernel L Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ h i j x)) = T₁ x + T₂ x := by
    intro x
    by_cases hx : x ∈ regimeSet Ω₁ Ω₂ i
    · have h_rej_le : rejectionProb L Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ h i j x ≤ 1 := by
        rw [rejectionProb_apply]; exact tsub_le_self
      have : IsFiniteMeasure (rejectionProb L Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ h i j x • Measure.dirac x) :=
        ⟨by rw [smul_apply, smul_eq_mul, measure_univ, mul_one]
            exact h_rej_le.trans_lt ENNReal.one_lt_top⟩
      have : IsFiniteMeasure (((regimeMeasure μ₁ μ₂ j).restrict (regimeSet Ω₁ Ω₂ j)).withDensity
          (mhProposalKernelDensity L Ω₁ Ω₂ f₁ f₂ h i j x)) :=
        isFiniteMeasure_acceptMeasure (h_subprob i j x hx)
      rw [componentKernel_apply_mem L hΩ₁ hΩ₂ μ₁ μ₂ hf₁ hf₂ hh i j hx,
        integral_add_measure
          (Integrable.of_bound hψ_meas.aestronglyMeasurable Cψ (ae_of_all _ hCψ))
          (Integrable.of_bound hψ_meas.aestronglyMeasurable Cψ (ae_of_all _ hCψ)),
        integral_smul_measure, integral_dirac' _ _ hψ_meas.stronglyMeasurable, smul_eq_mul,
        acceptIntegral_eq L hΩ₁ hΩ₂ μ₁ μ₂ hf₁ hf₂ hf₁_nonneg hf₂_nonneg hh hh_nonneg i j x ψ]
      dsimp only [T₁, T₂]; rw [h_accKer_eq x]; ring
    · dsimp only [T₁, T₂]; rw [labelWeight_eq_zero_of_notMem L i j hx]; simp
  have hT₁_meas : Measurable T₁ :=
    (((hφ_meas.mul hψ_meas).mul (measurable_labelWeight L hΩ₁ hΩ₂ i j)).mul
      (measurable_rejectionProb L hΩ₁ hΩ₂ μ₁ μ₂ hf₁ hf₂ hh i j).ennreal_toReal)
  have hT₁_int : Integrable T₁ (augmentedMeasure Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ Z) := by
    refine Integrable.of_bound hT₁_meas.aestronglyMeasurable (Cφ * Cψ) (ae_of_all _ fun x ↦ ?_)
    dsimp only [T₁]
    rw [norm_mul, norm_mul, norm_mul, Real.norm_of_nonneg (labelWeight_nonneg L Ω₁ Ω₂ i j x),
      Real.norm_of_nonneg ENNReal.toReal_nonneg]
    have h_rej_le : (rejectionProb L Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ h i j x).toReal ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simp)
    have h1 : ‖φ x‖ * ‖ψ x‖ ≤ Cφ * Cψ :=
      mul_le_mul (hCφ x) (hCψ x) (norm_nonneg _) hCφ0
    have h2 : labelWeight L Ω₁ Ω₂ i j x *
        (rejectionProb L Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ h i j x).toReal ≤ 1 * 1 :=
      mul_le_mul (labelWeight_le_one L Ω₁ Ω₂ i j x) h_rej_le ENNReal.toReal_nonneg zero_le_one
    calc
      ‖φ x‖ * ‖ψ x‖ * labelWeight L Ω₁ Ω₂ i j x *
          (rejectionProb L Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ h i j x).toReal
        = (‖φ x‖ * ‖ψ x‖) * (labelWeight L Ω₁ Ω₂ i j x *
            (rejectionProb L Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ h i j x).toReal) := by ring
      _ ≤ (Cφ * Cψ) * (1 * 1) := mul_le_mul h1 h2
          (mul_nonneg (labelWeight_nonneg L Ω₁ Ω₂ i j x) ENNReal.toReal_nonneg)
          (mul_nonneg hCφ0 hCψ0)
      _ = Cφ * Cψ := by ring
  have hT₂_meas : Measurable T₂ :=
    (hφ_meas.mul (measurable_labelWeight L hΩ₁ hΩ₂ i j)).mul
      (MeasureTheory.StronglyMeasurable.integral_kernel hψ_meas.stronglyMeasurable).measurable
  have h_acc_univ : ∀ x ∈ regimeSet Ω₁ Ω₂ i, (accKer x) Set.univ ≤ 1 := fun x hx ↦ by
    dsimp only [accKer]
    rw [Kernel.withDensity_apply _ (measurable_mhProposalKernelDensity L hΩ₁ hΩ₂ hf₁ hf₂ hh i j),
      Kernel.restrict_apply, Kernel.const_apply, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ]
    exact h_subprob i j x hx
  have hT₂_int : Integrable T₂ (augmentedMeasure Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ Z) :=
    Integrable.of_bound hT₂_meas.aestronglyMeasurable (Cφ * Cψ) (ae_of_all _
      (norm_accKer_term_le L i j accKer h_acc_univ hCφ0 hCφ hCψ0 hCψ))
  rw [componentPairing_def]
  simp_rw [h_split]
  rw [integral_add hT₁_int hT₂_int]
  congr 1
  simp_rw [T₂, h_accKer_eq]
  exact jump_term_eq L h_disj hΩ₁ hΩ₂ μ₁ μ₂ hf₁ hf₂ hf₁_nonneg hf₂_nonneg
    hf₁_int hf₂_int Z hZ hh hh_nonneg h_subprob i j hφ_meas ⟨Cφ, hCφ⟩ hψ_meas ⟨Cψ, hCψ⟩

/-- Symmetry of diagonal component pairings (Equation (5.6)):
$\langle \varphi, R_{ii}^\lambda \psi \rangle_\rho =
\langle \psi, R_{ii}^\lambda \varphi \rangle_\rho$ for $i \in \{1, 2\}$. -/
theorem diag_component_symm {Ω : Type*} [MeasurableSpace Ω]
    (L : LabelProbs) {Ω₁ Ω₂ : Set Ω}
    (h_disj : Disjoint Ω₁ Ω₂) (h_union : Ω₁ ∪ Ω₂ = Set.univ)
    (hΩ₁ : MeasurableSet Ω₁)
    (μ₁ μ₂ : Measure Ω) [SFinite μ₁] [SFinite μ₂]
    {f₁ f₂ : Ω → ℝ} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hf₁_nonneg : ∀ x, 0 ≤ f₁ x) (hf₂_nonneg : ∀ x, 0 ≤ f₂ x)
    (hf₁_int : IntegrableOn f₁ Ω₁ μ₁) (hf₂_int : IntegrableOn f₂ Ω₂ μ₂)
    (Z : ℝ) (hZ : 0 < Z)
    {h : Fin 2 → Fin 2 → Ω → Ω → ℝ} (hh : ∀ i j, Measurable (Function.uncurry (h i j)))
    (hh_nonneg : ∀ i j x y, 0 ≤ h i j x y)
    (h_subprob : ∀ i j, ∀ x ∈ regimeSet Ω₁ Ω₂ i,
      ∫⁻ y in regimeSet Ω₁ Ω₂ j,
        mhProposalKernelDensity L Ω₁ Ω₂ f₁ f₂ h i j x y ∂(regimeMeasure μ₁ μ₂ j) ≤ 1)
    (i : Fin 2) {φ ψ : Ω → ℝ}
    (hφ_meas : Measurable φ) (hφ_bdd : ∃ C, ∀ x, ‖φ x‖ ≤ C)
    (hψ_meas : Measurable ψ) (hψ_bdd : ∃ C, ∀ x, ‖ψ x‖ ≤ C) :
    componentPairing L Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ h Z i i φ ψ =
      componentPairing L Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ h Z i i ψ φ := by
  have hΩ₂ := measurableSet_snd_of_partition h_disj h_union hΩ₁
  rw [component_pairing_eq L h_disj h_union hΩ₁ μ₁ μ₂ hf₁ hf₂ hf₁_nonneg hf₂_nonneg
      hf₁_int hf₂_int Z hZ hh hh_nonneg h_subprob i i hφ_meas hφ_bdd hψ_meas hψ_bdd,
    component_pairing_eq L h_disj h_union hΩ₁ μ₁ μ₂ hf₁ hf₂ hf₁_nonneg hf₂_nonneg
      hf₁_int hf₂_int Z hZ hh hh_nonneg h_subprob i i hψ_meas hψ_bdd hφ_meas hφ_bdd]
  congr 1
  · refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); ring
  · congr 1
    have h_rhs_comm :
        (∫ x in regimeSet Ω₁ Ω₂ i, ∫ y in regimeSet Ω₁ Ω₂ i,
          ψ y * φ x * (regimeDensity f₁ f₂ i x * labelWeight L Ω₁ Ω₂ i i x * h i i x y *
            mhAccept (regimeDensity f₁ f₂) (labelWeight L Ω₁ Ω₂) h i i x y)
          ∂(regimeMeasure μ₁ μ₂ i) ∂(regimeMeasure μ₁ μ₂ i)) =
        (∫ x in regimeSet Ω₁ Ω₂ i, ∫ y in regimeSet Ω₁ Ω₂ i,
          φ x * ψ y * (regimeDensity f₁ f₂ i x * labelWeight L Ω₁ Ω₂ i i x * h i i x y *
            mhAccept (regimeDensity f₁ f₂) (labelWeight L Ω₁ Ω₂) h i i x y)
          ∂(regimeMeasure μ₁ μ₂ i) ∂(regimeMeasure μ₁ μ₂ i)) := by
      refine setIntegral_congr_fun (measurable_regimeSet hΩ₁ hΩ₂ i) fun x _ ↦
        setIntegral_congr_fun (measurable_regimeSet hΩ₁ hΩ₂ i) fun y _ ↦ by ring
    rw [h_rhs_comm]
    exact (jump_integral_swap L hΩ₁ hΩ₂ μ₁ μ₂ hf₁ hf₂ hf₁_nonneg hf₂_nonneg
      hf₁_int hf₂_int hh hh_nonneg h_subprob i i hφ_meas hφ_bdd hψ_meas hψ_bdd).symm

/-- Symmetry of the sum of off-diagonal component pairings (Equations (5.7)–(5.11)):
$\langle \varphi, R_{12}^\lambda \psi \rangle_\rho +
\langle \varphi, R_{21}^\lambda \psi \rangle_\rho =
\langle \psi, R_{12}^\lambda \varphi \rangle_\rho +
\langle \psi, R_{21}^\lambda \varphi \rangle_\rho$. -/
theorem offDiag_sum_symm {Ω : Type*} [MeasurableSpace Ω]
    (L : LabelProbs) {Ω₁ Ω₂ : Set Ω}
    (h_disj : Disjoint Ω₁ Ω₂) (h_union : Ω₁ ∪ Ω₂ = Set.univ)
    (hΩ₁ : MeasurableSet Ω₁)
    (μ₁ μ₂ : Measure Ω) [SFinite μ₁] [SFinite μ₂]
    {f₁ f₂ : Ω → ℝ} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hf₁_nonneg : ∀ x, 0 ≤ f₁ x) (hf₂_nonneg : ∀ x, 0 ≤ f₂ x)
    (hf₁_int : IntegrableOn f₁ Ω₁ μ₁) (hf₂_int : IntegrableOn f₂ Ω₂ μ₂)
    (Z : ℝ) (hZ : 0 < Z)
    {h : Fin 2 → Fin 2 → Ω → Ω → ℝ} (hh : ∀ i j, Measurable (Function.uncurry (h i j)))
    (hh_nonneg : ∀ i j x y, 0 ≤ h i j x y)
    (h_subprob : ∀ i j, ∀ x ∈ regimeSet Ω₁ Ω₂ i,
      ∫⁻ y in regimeSet Ω₁ Ω₂ j,
        mhProposalKernelDensity L Ω₁ Ω₂ f₁ f₂ h i j x y ∂(regimeMeasure μ₁ μ₂ j) ≤ 1)
    {φ ψ : Ω → ℝ}
    (hφ_meas : Measurable φ) (hφ_bdd : ∃ C, ∀ x, ‖φ x‖ ≤ C)
    (hψ_meas : Measurable ψ) (hψ_bdd : ∃ C, ∀ x, ‖ψ x‖ ≤ C) :
    componentPairing L Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ h Z 0 1 φ ψ +
        componentPairing L Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ h Z 1 0 φ ψ =
      componentPairing L Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ h Z 0 1 ψ φ +
        componentPairing L Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ h Z 1 0 ψ φ := by
  have hΩ₂ := measurableSet_snd_of_partition h_disj h_union hΩ₁
  rw [component_pairing_eq L h_disj h_union hΩ₁ μ₁ μ₂ hf₁ hf₂ hf₁_nonneg hf₂_nonneg
      hf₁_int hf₂_int Z hZ hh hh_nonneg h_subprob 0 1 hφ_meas hφ_bdd hψ_meas hψ_bdd,
    component_pairing_eq L h_disj h_union hΩ₁ μ₁ μ₂ hf₁ hf₂ hf₁_nonneg hf₂_nonneg
      hf₁_int hf₂_int Z hZ hh hh_nonneg h_subprob 1 0 hφ_meas hφ_bdd hψ_meas hψ_bdd,
    component_pairing_eq L h_disj h_union hΩ₁ μ₁ μ₂ hf₁ hf₂ hf₁_nonneg hf₂_nonneg
      hf₁_int hf₂_int Z hZ hh hh_nonneg h_subprob 0 1 hψ_meas hψ_bdd hφ_meas hφ_bdd,
    component_pairing_eq L h_disj h_union hΩ₁ μ₁ μ₂ hf₁ hf₂ hf₁_nonneg hf₂_nonneg
      hf₁_int hf₂_int Z hZ hh hh_nonneg h_subprob 1 0 hψ_meas hψ_bdd hφ_meas hφ_bdd]
  have hd : ∀ i j,
      (∫ x, φ x * ψ x * labelWeight L Ω₁ Ω₂ i j x *
        (rejectionProb L Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ h i j x).toReal
        ∂(augmentedMeasure Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ Z)) =
      (∫ x, ψ x * φ x * labelWeight L Ω₁ Ω₂ i j x *
        (rejectionProb L Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ h i j x).toReal
        ∂(augmentedMeasure Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ Z)) := fun i j ↦
    integral_congr_ae (ae_of_all _ fun x ↦ by ring)
  have hj_cross : ∀ a b,
      (∫ x in regimeSet Ω₁ Ω₂ b, ∫ y in regimeSet Ω₁ Ω₂ a,
        φ y * ψ x * (regimeDensity f₁ f₂ b x * labelWeight L Ω₁ Ω₂ b a x * h b a x y *
          mhAccept (regimeDensity f₁ f₂) (labelWeight L Ω₁ Ω₂) h b a x y)
        ∂(regimeMeasure μ₁ μ₂ a) ∂(regimeMeasure μ₁ μ₂ b)) =
      (∫ x in regimeSet Ω₁ Ω₂ a, ∫ y in regimeSet Ω₁ Ω₂ b,
        ψ y * φ x * (regimeDensity f₁ f₂ a x * labelWeight L Ω₁ Ω₂ a b x * h a b x y *
          mhAccept (regimeDensity f₁ f₂) (labelWeight L Ω₁ Ω₂) h a b x y)
        ∂(regimeMeasure μ₁ μ₂ b) ∂(regimeMeasure μ₁ μ₂ a)) := by
    intro a b
    have h_comm :
        (∫ x in regimeSet Ω₁ Ω₂ a, ∫ y in regimeSet Ω₁ Ω₂ b,
          ψ y * φ x * (regimeDensity f₁ f₂ a x * labelWeight L Ω₁ Ω₂ a b x * h a b x y *
            mhAccept (regimeDensity f₁ f₂) (labelWeight L Ω₁ Ω₂) h a b x y)
          ∂(regimeMeasure μ₁ μ₂ b) ∂(regimeMeasure μ₁ μ₂ a)) =
        (∫ x in regimeSet Ω₁ Ω₂ a, ∫ y in regimeSet Ω₁ Ω₂ b,
          φ x * ψ y * (regimeDensity f₁ f₂ a x * labelWeight L Ω₁ Ω₂ a b x * h a b x y *
            mhAccept (regimeDensity f₁ f₂) (labelWeight L Ω₁ Ω₂) h a b x y)
          ∂(regimeMeasure μ₁ μ₂ b) ∂(regimeMeasure μ₁ μ₂ a)) :=
      setIntegral_congr_fun (measurable_regimeSet hΩ₁ hΩ₂ a) fun x _ ↦
        setIntegral_congr_fun (measurable_regimeSet hΩ₁ hΩ₂ b) fun y _ ↦ by ring
    rw [h_comm]
    exact (jump_integral_swap L hΩ₁ hΩ₂ μ₁ μ₂ hf₁ hf₂ hf₁_nonneg hf₂_nonneg
      hf₁_int hf₂_int hh hh_nonneg h_subprob a b hφ_meas hφ_bdd hψ_meas hψ_bdd).symm
  rw [hd 0 1, hd 1 0, hj_cross 0 1, hj_cross 1 0]
  ring

/-! ### 2. Self-Adjointness on Bounded Measurable and Bounded Continuous Functions -/

private theorem sasKernel_pairing_eq_sum {Ω : Type*} [MeasurableSpace Ω]
    (L : LabelProbs) {Ω₁ Ω₂ : Set Ω}
    (h_disj : Disjoint Ω₁ Ω₂) (h_union : Ω₁ ∪ Ω₂ = Set.univ)
    (hΩ₁ : MeasurableSet Ω₁)
    (μ₁ μ₂ : Measure Ω) [SFinite μ₁] [SFinite μ₂]
    {f₁ f₂ : Ω → ℝ} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hf₁_int : IntegrableOn f₁ Ω₁ μ₁) (hf₂_int : IntegrableOn f₂ Ω₂ μ₂)
    (Z : ℝ)
    {h : Fin 2 → Fin 2 → Ω → Ω → ℝ} (hh : ∀ i j, Measurable (Function.uncurry (h i j)))
    (h_subprob : ∀ i j, ∀ x ∈ regimeSet Ω₁ Ω₂ i,
      ∫⁻ y in regimeSet Ω₁ Ω₂ j,
        mhProposalKernelDensity L Ω₁ Ω₂ f₁ f₂ h i j x y ∂(regimeMeasure μ₁ μ₂ j) ≤ 1)
    {φ ψ : Ω → ℝ}
    (hφ_meas : Measurable φ) (hφ_bdd : ∃ C, ∀ x, ‖φ x‖ ≤ C)
    (hψ_meas : Measurable ψ) (hψ_bdd : ∃ C, ∀ x, ‖ψ x‖ ≤ C) :
    (∫ x, φ x * (∫ y, ψ y ∂(sasKernel L Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ h x))
      ∂(augmentedMeasure Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ Z)) =
      ∑ i : Fin 2, ∑ j : Fin 2, componentPairing L Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ h Z i j φ ψ := by
  have hΩ₂ := measurableSet_snd_of_partition h_disj h_union hΩ₁
  obtain ⟨Cφ, hCφ0, hCφ⟩ := norm_bound_nonneg hφ_bdd
  obtain ⟨Cψ, hCψ0, hCψ⟩ := norm_bound_nonneg hψ_bdd
  have : IsFiniteMeasure (augmentedMeasure Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ Z) :=
    isFiniteMeasure_augmentedMeasure hf₁_int hf₂_int
  have h_comp_markov : ∀ i j, IsMarkovKernel (componentKernel L Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ h i j) :=
    fun i j ↦ isMarkovKernel_componentKernel L hΩ₁ hΩ₂ μ₁ μ₂ hf₁ hf₂ hh i j (h_subprob i j)
  have h_inner : ∀ x, ∫ y, ψ y ∂(sasKernel L Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ h x) =
      ∑ i : Fin 2, ∑ j : Fin 2,
        labelWeight L Ω₁ Ω₂ i j x * ∫ y, ψ y ∂(componentKernel L Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ h i j x) := by
    intro x
    rw [sasKernel_apply L hΩ₁ hΩ₂]
    have h_fin_term : ∀ i j, IsFiniteMeasure
        (ENNReal.ofReal (labelWeight L Ω₁ Ω₂ i j x) •
          componentKernel L Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ h i j x) := fun i j ↦
      ⟨by rw [smul_apply, smul_eq_mul, measure_univ, mul_one]; exact ENNReal.ofReal_lt_top⟩
    have h_int_term : ∀ i j, Integrable ψ
        (ENNReal.ofReal (labelWeight L Ω₁ Ω₂ i j x) •
          componentKernel L Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ h i j x) := fun i j ↦
      Integrable.of_bound hψ_meas.aestronglyMeasurable Cψ (ae_of_all _ hCψ)
    simp only [Fin.sum_univ_two]
    rw [integral_add_measure (h_int_term 0 0 |>.add_measure (h_int_term 0 1))
          (h_int_term 1 0 |>.add_measure (h_int_term 1 1)),
        integral_add_measure (h_int_term 0 0) (h_int_term 0 1),
        integral_add_measure (h_int_term 1 0) (h_int_term 1 1)]
    simp_rw [integral_smul_measure,
      ENNReal.toReal_ofReal (labelWeight_nonneg L Ω₁ Ω₂ _ _ x), smul_eq_mul]
  let T : Fin 2 → Fin 2 → Ω → ℝ := fun i j x ↦
    φ x * (labelWeight L Ω₁ Ω₂ i j x * ∫ y, ψ y ∂(componentKernel L Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ h i j x))
  have h_term_int : ∀ i j, Integrable (T i j) (augmentedMeasure Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ Z) := by
    intro i j
    have hm : Measurable (T i j) :=
      hφ_meas.mul ((measurable_labelWeight L hΩ₁ hΩ₂ i j).mul
        (MeasureTheory.StronglyMeasurable.integral_kernel hψ_meas.stronglyMeasurable).measurable)
    refine Integrable.of_bound hm.aestronglyMeasurable (Cφ * Cψ) (ae_of_all _ fun x ↦ ?_)
    have h_int_le : ‖∫ y, ψ y ∂(componentKernel L Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ h i j x)‖ ≤ Cψ :=
      norm_integral_accKer_le (measure_univ (μ := componentKernel L Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ h i j x)).le
        hCψ0 hCψ
    have h_lw_int : labelWeight L Ω₁ Ω₂ i j x *
        ‖∫ y, ψ y ∂(componentKernel L Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ h i j x)‖ ≤ 1 * Cψ :=
      mul_le_mul (labelWeight_le_one L Ω₁ Ω₂ i j x) h_int_le (norm_nonneg _) zero_le_one
    dsimp only [T]
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (labelWeight_nonneg L Ω₁ Ω₂ i j x)]
    exact (mul_le_mul (hCφ x) h_lw_int
      (mul_nonneg (labelWeight_nonneg L Ω₁ Ω₂ i j x) (norm_nonneg _)) hCφ0).trans_eq (by ring)
  have h01 : Integrable (fun x ↦ T 0 0 x + T 0 1 x) (augmentedMeasure Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ Z) :=
    (h_term_int 0 0).add (h_term_int 0 1)
  have h23 : Integrable (fun x ↦ T 1 0 x + T 1 1 x) (augmentedMeasure Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ Z) :=
    (h_term_int 1 0).add (h_term_int 1 1)
  simp_rw [h_inner, Fin.sum_univ_two, mul_add]
  change (∫ x, (T 0 0 x + T 0 1 x) + (T 1 0 x + T 1 1 x)
    ∂(augmentedMeasure Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ Z)) = _
  rw [integral_add h01 h23, integral_add (h_term_int 0 0) (h_term_int 0 1),
    integral_add (h_term_int 1 0) (h_term_int 1 1)]
  simp only [T, componentPairing_def]

/-- Self-adjointness of the Surface Augmented Sampler transition operator $R$ on bounded
measurable functions (Section 5, following Equation (5.11)):
$\int \varphi(x) (R\psi)(x) \rho(dx) = \int (R\varphi)(x) \psi(x) \rho(dx)$. -/
theorem sasKernel_selfAdjoint_boundedMeasurable {Ω : Type*} [MeasurableSpace Ω]
    (L : LabelProbs) {Ω₁ Ω₂ : Set Ω}
    (h_disj : Disjoint Ω₁ Ω₂) (h_union : Ω₁ ∪ Ω₂ = Set.univ)
    (hΩ₁ : MeasurableSet Ω₁)
    (μ₁ μ₂ : Measure Ω) [SFinite μ₁] [SFinite μ₂]
    {f₁ f₂ : Ω → ℝ} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hf₁_nonneg : ∀ x, 0 ≤ f₁ x) (hf₂_nonneg : ∀ x, 0 ≤ f₂ x)
    (hf₁_int : IntegrableOn f₁ Ω₁ μ₁) (hf₂_int : IntegrableOn f₂ Ω₂ μ₂)
    (Z : ℝ) (hZ : 0 < Z)
    {h : Fin 2 → Fin 2 → Ω → Ω → ℝ} (hh : ∀ i j, Measurable (Function.uncurry (h i j)))
    (hh_nonneg : ∀ i j x y, 0 ≤ h i j x y)
    (h_subprob : ∀ i j, ∀ x ∈ regimeSet Ω₁ Ω₂ i,
      ∫⁻ y in regimeSet Ω₁ Ω₂ j,
        mhProposalKernelDensity L Ω₁ Ω₂ f₁ f₂ h i j x y ∂(regimeMeasure μ₁ μ₂ j) ≤ 1)
    {φ ψ : Ω → ℝ}
    (hφ_meas : Measurable φ) (hφ_bdd : ∃ C, ∀ x, ‖φ x‖ ≤ C)
    (hψ_meas : Measurable ψ) (hψ_bdd : ∃ C, ∀ x, ‖ψ x‖ ≤ C) :
    (∫ x, φ x * (∫ y, ψ y ∂(sasKernel L Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ h x))
      ∂(augmentedMeasure Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ Z)) =
    (∫ x, (∫ y, φ y ∂(sasKernel L Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ h x)) * ψ x
      ∂(augmentedMeasure Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ Z)) := by
  rw [sasKernel_pairing_eq_sum L h_disj h_union hΩ₁ μ₁ μ₂ hf₁ hf₂ hf₁_int hf₂_int Z
      hh h_subprob hφ_meas hφ_bdd hψ_meas hψ_bdd]
  have h_rhs :
      (∫ x, (∫ y, φ y ∂(sasKernel L Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ h x)) * ψ x
        ∂(augmentedMeasure Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ Z)) =
      ∑ i : Fin 2, ∑ j : Fin 2, componentPairing L Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ h Z i j ψ φ := by
    simp_rw [mul_comm (∫ y, φ y ∂(sasKernel L Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ h _)) (ψ _)]
    exact sasKernel_pairing_eq_sum L h_disj h_union hΩ₁ μ₁ μ₂ hf₁ hf₂ hf₁_int hf₂_int Z
      hh h_subprob hψ_meas hψ_bdd hφ_meas hφ_bdd
  rw [h_rhs]
  simp only [Fin.sum_univ_two]
  have h00 := diag_component_symm L h_disj h_union hΩ₁ μ₁ μ₂ hf₁ hf₂ hf₁_nonneg hf₂_nonneg
    hf₁_int hf₂_int Z hZ hh hh_nonneg h_subprob 0 hφ_meas hφ_bdd hψ_meas hψ_bdd
  have h11 := diag_component_symm L h_disj h_union hΩ₁ μ₁ μ₂ hf₁ hf₂ hf₁_nonneg hf₂_nonneg
    hf₁_int hf₂_int Z hZ hh hh_nonneg h_subprob 1 hφ_meas hφ_bdd hψ_meas hψ_bdd
  have hoff := offDiag_sum_symm L h_disj h_union hΩ₁ μ₁ μ₂ hf₁ hf₂ hf₁_nonneg hf₂_nonneg
    hf₁_int hf₂_int Z hZ hh hh_nonneg h_subprob hφ_meas hφ_bdd hψ_meas hψ_bdd
  linarith

/-- Self-adjointness of the Surface Augmented Sampler transition operator $R$ on bounded
continuous functions $C_b(\Omega)$ (Section 5, following Equation (5.11)):
$\int \varphi(x) (R\psi)(x) \rho(dx) = \int (R\varphi)(x) \psi(x) \rho(dx)$. -/
theorem sasKernel_selfAdjoint_boundedContinuous {Ω : Type*} [TopologicalSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    (L : LabelProbs) {Ω₁ Ω₂ : Set Ω}
    (h_disj : Disjoint Ω₁ Ω₂) (h_union : Ω₁ ∪ Ω₂ = Set.univ)
    (hΩ₁ : MeasurableSet Ω₁)
    (μ₁ μ₂ : Measure Ω) [SFinite μ₁] [SFinite μ₂]
    {f₁ f₂ : Ω → ℝ} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hf₁_nonneg : ∀ x, 0 ≤ f₁ x) (hf₂_nonneg : ∀ x, 0 ≤ f₂ x)
    (hf₁_int : IntegrableOn f₁ Ω₁ μ₁) (hf₂_int : IntegrableOn f₂ Ω₂ μ₂)
    (Z : ℝ) (hZ : 0 < Z)
    {h : Fin 2 → Fin 2 → Ω → Ω → ℝ} (hh : ∀ i j, Measurable (Function.uncurry (h i j)))
    (hh_nonneg : ∀ i j x y, 0 ≤ h i j x y)
    (h_subprob : ∀ i j, ∀ x ∈ regimeSet Ω₁ Ω₂ i,
      ∫⁻ y in regimeSet Ω₁ Ω₂ j,
        mhProposalKernelDensity L Ω₁ Ω₂ f₁ f₂ h i j x y ∂(regimeMeasure μ₁ μ₂ j) ≤ 1)
    (φ ψ : BoundedContinuousFunction Ω ℝ) :
    (∫ x, φ x * (∫ y, ψ y ∂(sasKernel L Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ h x))
      ∂(augmentedMeasure Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ Z)) =
    (∫ x, (∫ y, φ y ∂(sasKernel L Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ h x)) * ψ x
      ∂(augmentedMeasure Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ Z)) :=
  sasKernel_selfAdjoint_boundedMeasurable L h_disj h_union hΩ₁ μ₁ μ₂ hf₁ hf₂
    hf₁_nonneg hf₂_nonneg hf₁_int hf₂_int Z hZ hh hh_nonneg h_subprob
    φ.continuous.measurable ⟨‖φ‖, fun x ↦ BoundedContinuousFunction.norm_coe_le_norm φ x⟩
    ψ.continuous.measurable ⟨‖ψ‖, fun x ↦ BoundedContinuousFunction.norm_coe_le_norm ψ x⟩

end Papers.arxiv_2206_05644
