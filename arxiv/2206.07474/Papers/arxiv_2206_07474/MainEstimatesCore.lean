module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lingfeng Li, Xue-cheng Tai, Jiang Yang,
   Quanhui Zhu, "Priori Error Estimate of Deep Mixed Residual Method for Elliptic PDEs",
   arXiv:2206.07474, https://arxiv.org/abs/2206.07474. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_07474.EllipticError
public import Papers.arxiv_2206_07474.RademacherNetworks
public import Papers.arxiv_2206_07474.ReQUApprox

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.MeasureTheory.Integral.Prod
import PaperLib.MeasureTheory.Integral.Interchangeability

/-!
# Core Training Measure, Empirical Minimizer, and Quadrature Bridges (`arXiv:2206.07474`)

Shared infrastructure for `MainNeumannEstimate` and `MainEstimates` on $\Omega = (0, 1)^d$:
product training measure `trainSampleMeasure`, Weierstrass empirical minimizer existence
(`exists_isMinOn_empiricalLoss*_weights`, `exists_isMinOn_empiricalLoss*_netClass`),
$(2d)$-weighted expected loss bridges (`integral_expectedLoss*_weighted_eq`), quadrature
supremum integrability/bounds (`nonneg_sup_image_discrepancy`), Barron-Sobolev $H^1$ bounds,
Jensen rate conversion, uniform box bounds on ReQU loss densities, and parameter-measurability
helpers.

See `Error_MRM_SINUMv0.tex` (`arXiv:2206.07474v1`, §§2.4, 4.3)
and `README.md` (`## Formalization Notes`).
-/

open Bornology Filter MeasureTheory Metric ProbabilityTheory Real Set TauCeti TauCeti.PDE
open scoped BigOperators ContDiff ENNReal Gradient InnerProductSpace Laplacian NNReal Topology
open scoped Papers.arxiv_2206_07474

public section

noncomputable section

namespace Papers.arxiv_2206_07474

private abbrev RVec (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev μInt := unitCubeInteriorProbMeasure
private abbrev μBdry := unitCubeBoundaryProbMeasure

/-! ### Section 1: Product Training Measure and Existence of Empirical Minimizers -/

section TrainingMeasureAndMinimizers

/-- Joint training sample probability measure
$\mathbb{P}_{\mathrm{train}} = \mu_{\mathrm{int}}^{\otimes n} \otimes \mu_{\mathrm{bdry}}^{\otimes
\bar{n}}$ on $((0, 1)^d)^n \times (\partial(0, 1)^d)^{\bar{n}}$. -/
def trainSampleMeasure (d n nBar : ℕ) :
    Measure ((Fin n → EuclideanSpace ℝ (Fin d)) × (Fin nBar → EuclideanSpace ℝ (Fin d))) :=
  (Measure.pi fun _ : Fin n ↦ unitCubeInteriorProbMeasure d).prod
    (Measure.pi fun _ : Fin nBar ↦ unitCubeBoundaryProbMeasure d)

/-- Definitional expansion of `trainSampleMeasure`. -/
theorem trainSampleMeasure_def (d n nBar : ℕ) :
    trainSampleMeasure d n nBar =
      (Measure.pi fun _ : Fin n ↦ unitCubeInteriorProbMeasure d).prod
        (Measure.pi fun _ : Fin nBar ↦ unitCubeBoundaryProbMeasure d) := by rfl

/-- For nonzero dimension `[NeZero d]`, `trainSampleMeasure d n nBar` is a probability measure. -/
scoped instance instIsProbabilityMeasure_trainSampleMeasure (d n nBar : ℕ) [NeZero d] :
    IsProbabilityMeasure (trainSampleMeasure d n nBar) := by
  rw [trainSampleMeasure_def]; infer_instance

/-- Explicit positivity constructor for `IsProbabilityMeasure (trainSampleMeasure d n nBar)`. -/
theorem isProbabilityMeasure_trainSampleMeasure {d : ℕ} (hd : 0 < d) (n nBar : ℕ) :
    IsProbabilityMeasure (trainSampleMeasure d n nBar) := by
  have : NeZero d := ⟨hd.ne'⟩; infer_instance

private lemma continuous_finset_sum_top {ι α : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_mixedIntLoss_weights {d m n : ℕ} {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ (1 : ℕ∞) σ) (f : RVec d → ℝ) (c lam₁ : ℝ) (xInt : Fin n → RVec d) :
    Continuous (fun p : ScalarTwoLayerWeights d m × VecTwoLayerWeights d m ↦
      (n : ℝ)⁻¹ * ∑ i : Fin n,
        (‖∇ (evalScalarTwoLayer σ p.1) (xInt i) - evalVecTwoLayer σ p.2 (xInt i)‖ ^ 2 +
          lam₁ * (-classicalDiv (evalVecTwoLayer σ p.2) (xInt i) +
            c * evalScalarTwoLayer σ p.1 (xInt i) - f (xInt i)) ^ 2)) := by
  have hval := continuous_evalScalarTwoLayer_uncurry (d := d) (m := m) hσ.continuous
  have hgrad := continuous_gradient_evalScalarTwoLayer_uncurry (d := d) (m := m) hσ
  have hvec := continuous_evalVecTwoLayer_uncurry (d := d) (m := m) hσ.continuous
  have hdiv := continuous_classicalDiv_evalVecTwoLayer_uncurry (d := d) (m := m) hσ
  refine continuous_const.mul (continuous_finset_sum_top Finset.univ fun i _ ↦ ?_)
  exact (((hgrad.comp (continuous_fst.prodMk continuous_const)).sub
        (hvec.comp (continuous_snd.prodMk continuous_const))).norm.pow 2).add
    (continuous_const.mul ((((hdiv.comp (continuous_snd.prodMk continuous_const)).neg.add
      (continuous_const.mul (hval.comp (continuous_fst.prodMk continuous_const)))).sub
        continuous_const).pow 2))

private lemma continuous_empiricalLossNeumann_weights {d m n nBar : ℕ} {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ (1 : ℕ∞) σ) (f : RVec d → ℝ) (ν : RVec d → RVec d) (g₁ : RVec d → ℝ)
    (lam₁ lam₂ : ℝ) (xInt : Fin n → RVec d) (xBdry : Fin nBar → RVec d) :
    Continuous (fun p : ScalarTwoLayerWeights d m × VecTwoLayerWeights d m ↦
      empiricalLossNeumann f ν g₁ lam₁ lam₂ xInt xBdry
        (evalScalarTwoLayer σ p.1) (evalVecTwoLayer σ p.2)) := by
  have hvec := continuous_evalVecTwoLayer_uncurry (d := d) (m := m) hσ.continuous
  simp only [empiricalLossNeumann_def, neumannIntLossDensity_def, neumannBdryLossDensity_def,
    pointwiseDiv_def, ← classicalDiv_def]
  have hint := continuous_mixedIntLoss_weights (m := m) hσ f 1 lam₁ xInt
  simp only [one_mul] at hint
  exact hint.add (continuous_const.mul (continuous_finset_sum_top Finset.univ fun i _ ↦
    continuous_const.mul ((((hvec.comp (continuous_snd.prodMk continuous_const)).inner
      continuous_const).sub continuous_const).pow 2)))

private lemma continuous_empiricalLossDirichlet_weights {d m n nBar : ℕ} {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ (1 : ℕ∞) σ) (f g₂ : RVec d → ℝ) (lam₁ lam₂ : ℝ)
    (xInt : Fin n → RVec d) (xBdry : Fin nBar → RVec d) :
    Continuous (fun p : ScalarTwoLayerWeights d m × VecTwoLayerWeights d m ↦
      empiricalLossDirichlet f g₂ lam₁ lam₂ xInt xBdry
        (evalScalarTwoLayer σ p.1) (evalVecTwoLayer σ p.2)) := by
  have hval := continuous_evalScalarTwoLayer_uncurry (d := d) (m := m) hσ.continuous
  simp only [empiricalLossDirichlet_def, dirichletIntLossDensity_def, dirichletBdryLossDensity_def,
    pointwiseDiv_def, ← classicalDiv_def]
  have hint := continuous_mixedIntLoss_weights (m := m) hσ f 0 lam₁ xInt
  simp only [zero_mul, add_zero] at hint
  exact hint.add (continuous_const.mul (continuous_finset_sum_top Finset.univ fun i _ ↦
    continuous_const.mul
      (((hval.comp (continuous_fst.prodMk continuous_const)).sub continuous_const).pow 2)))

/-- **Weierstrass existence of empirical Neumann weight minimizers** on
`scalarWeightBox d m B₁ ×ˢ vecWeightBox d m B₂`. -/
theorem exists_isMinOn_empiricalLossNeumann_weights {d m n nBar : ℕ} {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ (1 : ℕ∞) σ) {B₁ : ℝ} (hB₁ : 0 ≤ B₁) {B₂ : Fin d → ℝ}
    (hB₂ : ∀ j : Fin d, 0 ≤ B₂ j) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (g₁ : EuclideanSpace ℝ (Fin d) → ℝ)
    (lam₁ lam₂ : ℝ) (xInt : Fin n → EuclideanSpace ℝ (Fin d))
    (xBdry : Fin nBar → EuclideanSpace ℝ (Fin d)) :
    ∃ θHat ∈ scalarWeightBox d m B₁, ∃ ΘHat ∈ vecWeightBox d m B₂,
      ∀ θ ∈ scalarWeightBox d m B₁, ∀ Θ ∈ vecWeightBox d m B₂,
        empiricalLossNeumann f ν g₁ lam₁ lam₂ xInt xBdry
            (evalScalarTwoLayer σ θHat) (evalVecTwoLayer σ ΘHat) ≤
          empiricalLossNeumann f ν g₁ lam₁ lam₂ xInt xBdry
            (evalScalarTwoLayer σ θ) (evalVecTwoLayer σ Θ) := by
  obtain ⟨p, hp, hm⟩ := ((isCompact_scalarWeightBox d m B₁).prod
    (isCompact_vecWeightBox d m B₂)).exists_isMinOn
    ((nonempty_scalarWeightBox hB₁).prod (nonempty_vecWeightBox hB₂))
    (continuous_empiricalLossNeumann_weights hσ f ν g₁ lam₁ lam₂ xInt xBdry).continuousOn
  exact ⟨p.1, hp.1, p.2, hp.2, fun θ hθ Θ hΘ ↦ isMinOn_iff.mp hm (θ, Θ) ⟨hθ, hΘ⟩⟩

/-- **Weierstrass existence of empirical Dirichlet weight minimizers** on
`scalarWeightBox d m B₁ ×ˢ vecWeightBox d m B₂`. -/
theorem exists_isMinOn_empiricalLossDirichlet_weights {d m n nBar : ℕ} {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ (1 : ℕ∞) σ) {B₁ : ℝ} (hB₁ : 0 ≤ B₁) {B₂ : Fin d → ℝ}
    (hB₂ : ∀ j : Fin d, 0 ≤ B₂ j) (f g₂ : EuclideanSpace ℝ (Fin d) → ℝ) (lam₁ lam₂ : ℝ)
    (xInt : Fin n → EuclideanSpace ℝ (Fin d)) (xBdry : Fin nBar → EuclideanSpace ℝ (Fin d)) :
    ∃ θHat ∈ scalarWeightBox d m B₁, ∃ ΘHat ∈ vecWeightBox d m B₂,
      ∀ θ ∈ scalarWeightBox d m B₁, ∀ Θ ∈ vecWeightBox d m B₂,
        empiricalLossDirichlet f g₂ lam₁ lam₂ xInt xBdry
            (evalScalarTwoLayer σ θHat) (evalVecTwoLayer σ ΘHat) ≤
          empiricalLossDirichlet f g₂ lam₁ lam₂ xInt xBdry
            (evalScalarTwoLayer σ θ) (evalVecTwoLayer σ Θ) := by
  obtain ⟨p, hp, hm⟩ := ((isCompact_scalarWeightBox d m B₁).prod
    (isCompact_vecWeightBox d m B₂)).exists_isMinOn
    ((nonempty_scalarWeightBox hB₁).prod (nonempty_vecWeightBox hB₂))
    (continuous_empiricalLossDirichlet_weights hσ f g₂ lam₁ lam₂ xInt xBdry).continuousOn
  exact ⟨p.1, hp.1, p.2, hp.2, fun θ hθ Θ hΘ ↦ isMinOn_iff.mp hm (θ, Θ) ⟨hθ, hΘ⟩⟩

/-- Existence of empirical Neumann minimizers in `scalarNetClass ×ˢ vecNetClass`. -/
theorem exists_isMinOn_empiricalLossNeumann_netClass {d m n nBar : ℕ} {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ (1 : ℕ∞) σ) {B₁ : ℝ} (hB₁ : 0 ≤ B₁) {B₂ : Fin d → ℝ}
    (hB₂ : ∀ j : Fin d, 0 ≤ B₂ j) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (g₁ : EuclideanSpace ℝ (Fin d) → ℝ)
    (lam₁ lam₂ : ℝ) (xInt : Fin n → EuclideanSpace ℝ (Fin d))
    (xBdry : Fin nBar → EuclideanSpace ℝ (Fin d)) :
    ∃ φHat ∈ scalarNetClass d m σ B₁, ∃ ψHat ∈ vecNetClass d m σ B₂,
      ∀ φ ∈ scalarNetClass d m σ B₁, ∀ ψ ∈ vecNetClass d m σ B₂,
        empiricalLossNeumann f ν g₁ lam₁ lam₂ xInt xBdry φHat ψHat ≤
          empiricalLossNeumann f ν g₁ lam₁ lam₂ xInt xBdry φ ψ := by
  obtain ⟨θHat, hθHat, ΘHat, hΘHat, hmin⟩ :=
    exists_isMinOn_empiricalLossNeumann_weights hσ hB₁ hB₂ f ν g₁ lam₁ lam₂ xInt xBdry
  refine ⟨evalScalarTwoLayer σ θHat, mem_scalarNetClass_iff.mpr ⟨θHat, hθHat, rfl⟩,
    evalVecTwoLayer σ ΘHat, mem_vecNetClass_iff.mpr ⟨ΘHat, hΘHat, rfl⟩, fun _ hφ _ hψ ↦ ?_⟩
  rcases mem_scalarNetClass_iff.mp hφ with ⟨θ, hθ, rfl⟩
  rcases mem_vecNetClass_iff.mp hψ with ⟨Θ, hΘ, rfl⟩; exact hmin θ hθ Θ hΘ

/-- Existence of empirical Dirichlet minimizers in `scalarNetClass ×ˢ vecNetClass`. -/
theorem exists_isMinOn_empiricalLossDirichlet_netClass {d m n nBar : ℕ} {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ (1 : ℕ∞) σ) {B₁ : ℝ} (hB₁ : 0 ≤ B₁) {B₂ : Fin d → ℝ}
    (hB₂ : ∀ j : Fin d, 0 ≤ B₂ j) (f g₂ : EuclideanSpace ℝ (Fin d) → ℝ) (lam₁ lam₂ : ℝ)
    (xInt : Fin n → EuclideanSpace ℝ (Fin d)) (xBdry : Fin nBar → EuclideanSpace ℝ (Fin d)) :
    ∃ φHat ∈ scalarNetClass d m σ B₁, ∃ ψHat ∈ vecNetClass d m σ B₂,
      ∀ φ ∈ scalarNetClass d m σ B₁, ∀ ψ ∈ vecNetClass d m σ B₂,
        empiricalLossDirichlet f g₂ lam₁ lam₂ xInt xBdry φHat ψHat ≤
          empiricalLossDirichlet f g₂ lam₁ lam₂ xInt xBdry φ ψ := by
  obtain ⟨θHat, hθHat, ΘHat, hΘHat, hmin⟩ :=
    exists_isMinOn_empiricalLossDirichlet_weights hσ hB₁ hB₂ f g₂ lam₁ lam₂ xInt xBdry
  refine ⟨evalScalarTwoLayer σ θHat, mem_scalarNetClass_iff.mpr ⟨θHat, hθHat, rfl⟩,
    evalVecTwoLayer σ ΘHat, mem_vecNetClass_iff.mpr ⟨ΘHat, hΘHat, rfl⟩, fun _ hφ _ hψ ↦ ?_⟩
  rcases mem_scalarNetClass_iff.mp hφ with ⟨θ, hθ, rfl⟩
  rcases mem_vecNetClass_iff.mp hψ with ⟨Θ, hΘ, rfl⟩; exact hmin θ hθ Θ hΘ

private lemma measurable_mixedIntLoss_sample {d m n : ℕ} {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ (1 : ℕ∞) σ) {f : RVec d → ℝ} (hf : Measurable f) (c lam₁ : ℝ)
    (θ : ScalarTwoLayerWeights d m) (Θ : VecTwoLayerWeights d m) :
    Measurable (fun xInt : Fin n → RVec d ↦
      (n : ℝ)⁻¹ * ∑ i : Fin n,
        (‖∇ (evalScalarTwoLayer σ θ) (xInt i) - evalVecTwoLayer σ Θ (xInt i)‖ ^ 2 +
          lam₁ * (-classicalDiv (evalVecTwoLayer σ Θ) (xInt i) +
            c * evalScalarTwoLayer σ θ (xInt i) - f (xInt i)) ^ 2)) := by
  have hφ : Measurable (evalScalarTwoLayer σ θ) :=
    (contDiff_one_evalScalarTwoLayer hσ θ).continuous.measurable
  have hgrad : Measurable (∇ (evalScalarTwoLayer σ θ)) :=
    ((continuous_gradient_evalScalarTwoLayer_uncurry hσ).comp
      (continuous_const.prodMk continuous_id)).measurable
  have hψ : Measurable (evalVecTwoLayer σ Θ) :=
    ((continuous_evalVecTwoLayer_uncurry hσ.continuous).comp
      (continuous_const.prodMk continuous_id)).measurable
  have hdiv : Measurable (classicalDiv (evalVecTwoLayer σ Θ)) :=
    ((continuous_classicalDiv_evalVecTwoLayer_uncurry hσ).comp
      (continuous_const.prodMk continuous_id)).measurable
  refine (Finset.measurable_sum Finset.univ fun i _ ↦ ?_).const_mul (n : ℝ)⁻¹
  have hs : Measurable (fun xInt : Fin n → RVec d ↦ xInt i) := measurable_pi_apply i
  exact (((hgrad.comp hs).sub (hψ.comp hs)).norm.pow_const 2).add
    (((((hdiv.comp hs).neg.add ((hφ.comp hs).const_mul c)).sub
      (hf.comp hs)).pow_const 2).const_mul lam₁)

private lemma measurable_empiricalLossNeumann_sample {d m n nBar : ℕ} {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ (1 : ℕ∞) σ) {f : RVec d → ℝ} (hf : Measurable f)
    {ν : RVec d → RVec d} (hν : Measurable ν) {g₁ : RVec d → ℝ} (hg₁ : Measurable g₁)
    (lam₁ lam₂ : ℝ) (θ : ScalarTwoLayerWeights d m) (Θ : VecTwoLayerWeights d m) :
    Measurable (fun s : (Fin n → RVec d) × (Fin nBar → RVec d) ↦
      empiricalLossNeumann f ν g₁ lam₁ lam₂ s.1 s.2
        (evalScalarTwoLayer σ θ) (evalVecTwoLayer σ Θ)) := by
  have hψ : Measurable (evalVecTwoLayer σ Θ) :=
    ((continuous_evalVecTwoLayer_uncurry hσ.continuous).comp
      (continuous_const.prodMk continuous_id)).measurable
  simp only [empiricalLossNeumann_def, neumannIntLossDensity_def, neumannBdryLossDensity_def,
    pointwiseDiv_def, ← classicalDiv_def]
  refine Measurable.add ?_ ((Finset.measurable_sum Finset.univ fun i _ ↦ ?_).const_mul (nBar : ℝ)⁻¹)
  · simpa only [Function.comp_def, one_mul] using
      (measurable_mixedIntLoss_sample (n := n) hσ hf 1 lam₁ θ Θ).comp measurable_fst
  · have hs : Measurable (fun s : (Fin n → RVec d) × (Fin nBar → RVec d) ↦ s.2 i) :=
      (measurable_pi_apply i).comp measurable_snd
    exact (((continuous_inner.measurable.comp ((hψ.comp hs).prodMk (hν.comp hs))).sub
      (hg₁.comp hs)).pow_const 2).const_mul lam₂

private lemma measurable_empiricalLossDirichlet_sample {d m n nBar : ℕ} {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ (1 : ℕ∞) σ) {f : RVec d → ℝ} (hf : Measurable f)
    {g₂ : RVec d → ℝ} (hg₂ : Measurable g₂) (lam₁ lam₂ : ℝ)
    (θ : ScalarTwoLayerWeights d m) (Θ : VecTwoLayerWeights d m) :
    Measurable (fun s : (Fin n → RVec d) × (Fin nBar → RVec d) ↦
      empiricalLossDirichlet f g₂ lam₁ lam₂ s.1 s.2
        (evalScalarTwoLayer σ θ) (evalVecTwoLayer σ Θ)) := by
  have hφ : Measurable (evalScalarTwoLayer σ θ) :=
    (contDiff_one_evalScalarTwoLayer hσ θ).continuous.measurable
  simp only [empiricalLossDirichlet_def, dirichletIntLossDensity_def, dirichletBdryLossDensity_def,
    pointwiseDiv_def, ← classicalDiv_def]
  refine Measurable.add ?_ ((Finset.measurable_sum Finset.univ fun i _ ↦ ?_).const_mul (nBar : ℝ)⁻¹)
  · simpa only [Function.comp_def, zero_mul, add_zero] using
      (measurable_mixedIntLoss_sample (n := n) hσ hf 0 lam₁ θ Θ).comp measurable_fst
  · have hs : Measurable (fun s : (Fin n → RVec d) × (Fin nBar → RVec d) ↦ s.2 i) :=
      (measurable_pi_apply i).comp measurable_snd
    exact (((hφ.comp hs).sub (hg₂.comp hs)).pow_const 2).const_mul lam₂

/-- **Carathéodory measurable selection of empirical Neumann weight minimizers** on
`scalarWeightBox d m B₁ ×ˢ vecWeightBox d m B₂`: yields Borel-measurable selectors `θHat, ΘHat`
of the training sample `(xInt, xBdry)` attaining the empirical minimum at every sample tuple. -/
theorem exists_measurable_isMinOn_empiricalLossNeumann_weights {d m n nBar : ℕ} {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ (1 : ℕ∞) σ) {B₁ : ℝ} (hB₁ : 0 ≤ B₁) {B₂ : Fin d → ℝ}
    (hB₂ : ∀ j : Fin d, 0 ≤ B₂ j) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f)
    {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hν : Measurable ν)
    {g₁ : EuclideanSpace ℝ (Fin d) → ℝ} (hg₁ : Measurable g₁) (lam₁ lam₂ : ℝ) :
    ∃ (θHat : (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin nBar → EuclideanSpace ℝ (Fin d)) →
          ScalarTwoLayerWeights d m)
       (ΘHat : (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin nBar → EuclideanSpace ℝ (Fin d)) →
          VecTwoLayerWeights d m),
      Measurable θHat ∧ Measurable ΘHat ∧
      (∀ s, θHat s ∈ scalarWeightBox d m B₁) ∧
      (∀ s, ΘHat s ∈ vecWeightBox d m B₂) ∧
      ∀ s, ∀ θ ∈ scalarWeightBox d m B₁, ∀ Θ ∈ vecWeightBox d m B₂,
        empiricalLossNeumann f ν g₁ lam₁ lam₂ s.1 s.2
            (evalScalarTwoLayer σ (θHat s)) (evalVecTwoLayer σ (ΘHat s)) ≤
          empiricalLossNeumann f ν g₁ lam₁ lam₂ s.1 s.2
            (evalScalarTwoLayer σ θ) (evalVecTwoLayer σ Θ) := by
  have : BorelSpace (VecTwoLayerWeights d m) := Pi.borelSpace
  have : BorelSpace (ScalarTwoLayerWeights d m × VecTwoLayerWeights d m) := Prod.borelSpace
  obtain ⟨mStar, hm_meas, hm_mem, hm_min⟩ :=
    MeasureTheory.exists_measurable_isMinOn_of_isCompact
      (𝒳 := (Fin n → RVec d) × (Fin nBar → RVec d))
      (𝒜 := ScalarTwoLayerWeights d m × VecTwoLayerWeights d m)
      ((nonempty_scalarWeightBox hB₁).prod (nonempty_vecWeightBox hB₂))
      ((isCompact_scalarWeightBox d m B₁).prod (isCompact_vecWeightBox d m B₂))
      (F := fun s p ↦ empiricalLossNeumann f ν g₁ lam₁ lam₂ s.1 s.2
        (evalScalarTwoLayer σ p.1) (evalVecTwoLayer σ p.2))
      (fun p _ ↦ measurable_empiricalLossNeumann_sample hσ hf hν hg₁ lam₁ lam₂ p.1 p.2)
      (fun s ↦ (continuous_empiricalLossNeumann_weights hσ f ν g₁ lam₁ lam₂ s.1 s.2).continuousOn)
  exact ⟨fun s ↦ (mStar s).1, fun s ↦ (mStar s).2,
    measurable_fst.comp hm_meas, measurable_snd.comp hm_meas,
    fun s ↦ (hm_mem s).1, fun s ↦ (hm_mem s).2,
    fun s θ hθ Θ hΘ ↦ isMinOn_iff.mp (hm_min s) (θ, Θ) ⟨hθ, hΘ⟩⟩

/-- **Carathéodory measurable selection of empirical Dirichlet weight minimizers** on
`scalarWeightBox d m B₁ ×ˢ vecWeightBox d m B₂`: yields Borel-measurable selectors `θHat, ΘHat`
of the training sample `(xInt, xBdry)` attaining the empirical minimum at every sample tuple. -/
theorem exists_measurable_isMinOn_empiricalLossDirichlet_weights {d m n nBar : ℕ} {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ (1 : ℕ∞) σ) {B₁ : ℝ} (hB₁ : 0 ≤ B₁) {B₂ : Fin d → ℝ}
    (hB₂ : ∀ j : Fin d, 0 ≤ B₂ j) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f)
    {g₂ : EuclideanSpace ℝ (Fin d) → ℝ} (hg₂ : Measurable g₂) (lam₁ lam₂ : ℝ) :
    ∃ (θHat : (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin nBar → EuclideanSpace ℝ (Fin d)) →
          ScalarTwoLayerWeights d m)
       (ΘHat : (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin nBar → EuclideanSpace ℝ (Fin d)) →
          VecTwoLayerWeights d m),
      Measurable θHat ∧ Measurable ΘHat ∧
      (∀ s, θHat s ∈ scalarWeightBox d m B₁) ∧
      (∀ s, ΘHat s ∈ vecWeightBox d m B₂) ∧
      ∀ s, ∀ θ ∈ scalarWeightBox d m B₁, ∀ Θ ∈ vecWeightBox d m B₂,
        empiricalLossDirichlet f g₂ lam₁ lam₂ s.1 s.2
            (evalScalarTwoLayer σ (θHat s)) (evalVecTwoLayer σ (ΘHat s)) ≤
          empiricalLossDirichlet f g₂ lam₁ lam₂ s.1 s.2
            (evalScalarTwoLayer σ θ) (evalVecTwoLayer σ Θ) := by
  have : BorelSpace (VecTwoLayerWeights d m) := Pi.borelSpace
  have : BorelSpace (ScalarTwoLayerWeights d m × VecTwoLayerWeights d m) := Prod.borelSpace
  obtain ⟨mStar, hm_meas, hm_mem, hm_min⟩ :=
    MeasureTheory.exists_measurable_isMinOn_of_isCompact
      (𝒳 := (Fin n → RVec d) × (Fin nBar → RVec d))
      (𝒜 := ScalarTwoLayerWeights d m × VecTwoLayerWeights d m)
      ((nonempty_scalarWeightBox hB₁).prod (nonempty_vecWeightBox hB₂))
      ((isCompact_scalarWeightBox d m B₁).prod (isCompact_vecWeightBox d m B₂))
      (F := fun s p ↦ empiricalLossDirichlet f g₂ lam₁ lam₂ s.1 s.2
        (evalScalarTwoLayer σ p.1) (evalVecTwoLayer σ p.2))
      (fun p _ ↦ measurable_empiricalLossDirichlet_sample hσ hf hg₂ lam₁ lam₂ p.1 p.2)
      (fun s ↦ (continuous_empiricalLossDirichlet_weights hσ f g₂ lam₁ lam₂ s.1 s.2).continuousOn)
  exact ⟨fun s ↦ (mStar s).1, fun s ↦ (mStar s).2,
    measurable_fst.comp hm_meas, measurable_snd.comp hm_meas,
    fun s ↦ (hm_mem s).1, fun s ↦ (hm_mem s).2,
    fun s θ hθ Θ hΘ ↦ isMinOn_iff.mp (hm_min s) (θ, Θ) ⟨hθ, hΘ⟩⟩

end TrainingMeasureAndMinimizers

/-! ### Section 2: Quadrature Discrepancy, Product Integration, and Sobolev Helpers -/

section QuadratureAndJensenHelpers

/-- Borel measurability of the gradient and Laplacian of any scalar function on $\mathbb{R}^d$. -/
theorem measurable_gradient_and_laplacian {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    Measurable (∇ u) ∧ Measurable (Δ u) := by
  refine ⟨(InnerProductSpace.toDual ℝ (RVec d)).symm.continuous.measurable.comp
      (measurable_fderiv ℝ u), ?_⟩
  rw [show Δ u = fun x ↦ ∑ i : Fin d,
      fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.basisFun (Fin d) ℝ i : RVec d)
        (EuclideanSpace.basisFun (Fin d) ℝ i : RVec d) by
    ext x
    rw [congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
      (f := u) (EuclideanSpace.basisFun (Fin d) ℝ)) x]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]]
  exact Finset.measurable_sum Finset.univ fun i _ ↦
    ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.basisFun (Fin d) ℝ i : RVec d)).continuous.comp
      ((ContinuousLinearMap.apply ℝ (RVec d →L[ℝ] ℝ)
        (EuclideanSpace.basisFun (Fin d) ℝ i : RVec d)).continuous)).measurable.comp
      (measurable_fderiv ℝ (fderiv ℝ u))

/-- Integral representation of `expectedLossNeumann` with $(2d)$-rescaled boundary penalty. -/
theorem integral_expectedLossNeumann_weighted_eq {d : ℕ} (hd : 0 < d)
    {f g₁ : EuclideanSpace ℝ (Fin d) → ℝ}
    {fLp : Lp ℝ 2 (volume.restrict (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))))}
    (hf_ae : (fLp : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d)))] f)
    {g₁Lp : Lp ℝ 2
      (euclideanSurfaceMeasure (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))))}
    (hg₁_ae : (g₁Lp : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[euclideanSurfaceMeasure (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d)))] g₁)
    (lam₁ lam₂ : ℝ) {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ (1 : ℕ∞) φ)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hψ : ∀ j : Fin d, ContDiff ℝ (1 : ℕ∞) (fun x ↦ ψ x j)) :
    expectedLossNeumann hd (isBoundedLipschitzDomain_unitCubeOpens hd) fLp g₁Lp
        lam₁ lam₂ (w1pOfContDiff1 (isBounded_unitCubeOpens d) hφ)
        (sobolevH1VecOfContDiff1 (isBounded_unitCubeOpens d) hψ) =
      (∫ x, neumannIntLossDensity f lam₁ φ ψ x ∂unitCubeInteriorProbMeasure d) +
        ∫ y, neumannBdryLossDensity (unitCubeOuterNormal d) g₁
          (2 * (d : ℝ) * lam₂) ψ y ∂unitCubeBoundaryProbMeasure d := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [expectedLossNeumann_def, integral_unitCubeInteriorProbMeasure_eq,
    integral_neumannIntLossDensity_eq (isBounded_unitCubeOpens d) hf_ae lam₁ hφ hψ
      (w1pOfContDiff1_value_ae (isBounded_unitCubeOpens d) hφ)
      (sobolevH1VecOfContDiff1_value_ae (isBounded_unitCubeOpens d) hψ),
    integral_unitCubeBoundaryProbMeasure_eq,
    integral_neumannBdryLossDensity_eq hd (isBoundedLipschitzDomain_unitCubeOpens hd)
      hg₁_ae (2 * (d : ℝ) * lam₂) hψ
      (sobolevH1VecOfContDiff1_value_ae (isBounded_unitCubeOpens d) hψ)]
  field_simp [hd_ne]

/-- Integral representation of `expectedLossDirichlet` with $(2d)$-rescaled boundary penalty. -/
theorem integral_expectedLossDirichlet_weighted_eq {d : ℕ} (hd : 0 < d)
    {f g₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    {fLp : Lp ℝ 2 (volume.restrict (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))))}
    (hf_ae : (fLp : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d)))] f)
    {g₂Lp : Lp ℝ 2
      (euclideanSurfaceMeasure (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))))}
    (hg₂_ae : (g₂Lp : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[euclideanSurfaceMeasure (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d)))] g₂)
    (lam₁ lam₂ : ℝ) {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ (1 : ℕ∞) φ)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hψ : ∀ j : Fin d, ContDiff ℝ (1 : ℕ∞) (fun x ↦ ψ x j)) :
    expectedLossDirichlet hd (isBoundedLipschitzDomain_unitCubeOpens hd) fLp g₂Lp
        lam₁ lam₂ (w1pOfContDiff1 (isBounded_unitCubeOpens d) hφ)
        (sobolevH1VecOfContDiff1 (isBounded_unitCubeOpens d) hψ) =
      (∫ x, dirichletIntLossDensity f lam₁ φ ψ x ∂unitCubeInteriorProbMeasure d) +
        ∫ y, dirichletBdryLossDensity g₂ (2 * (d : ℝ) * lam₂) φ y
          ∂unitCubeBoundaryProbMeasure d := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [expectedLossDirichlet_def, integral_unitCubeInteriorProbMeasure_eq,
    integral_dirichletIntLossDensity_eq (isBounded_unitCubeOpens d) hf_ae lam₁ hφ hψ
      (w1pOfContDiff1_value_ae (isBounded_unitCubeOpens d) hφ)
      (sobolevH1VecOfContDiff1_value_ae (isBounded_unitCubeOpens d) hψ),
    integral_unitCubeBoundaryProbMeasure_eq,
    integral_dirichletBdryLossDensity_eq hd (isBoundedLipschitzDomain_unitCubeOpens hd)
      hg₂_ae (2 * (d : ℝ) * lam₂) hφ (w1pOfContDiff1_value_ae (isBounded_unitCubeOpens d) hφ)]
  field_simp [hd_ne]

private lemma ae_all_pi_of_compl_null {α κ : Type*} [MeasurableSpace α] [Fintype κ]
    {P : Measure α} [IsProbabilityMeasure P] {S : Set α} (hS : MeasurableSet S) (hPS : P Sᶜ = 0) :
    ∀ᵐ x : κ → α ∂Measure.pi (fun _ : κ ↦ P), ∀ i : κ, x i ∈ S :=
  ae_all_iff.mpr fun i ↦ by
    rw [ae_iff]; change (Measure.pi fun _ : κ ↦ P) ((fun x : κ → α ↦ x i) ⁻¹' Sᶜ) = 0
    rwa [← Measure.map_apply (measurable_pi_apply i) hS.compl,
      (measurePreserving_eval (fun _ : κ ↦ P) i).map_eq]

/-- Integrability of the supremum empirical quadrature discrepancy for a bounded separable class. -/
theorem integrable_sup_image_discrepancy {α ι : Type*} [MeasurableSpace α] {n : ℕ}
    (hn : 0 < n) {P : Measure α} [IsProbabilityMeasure P] {S : Set α} (hS : MeasurableSet S)
    (hPS : P Sᶜ = 0) (U : Set ι) (ℓ : ι → α → ℝ)
    (hℒ : IsSeparableMeasurableClass S (ℓ '' U)) {M : ℝ} (hM : 0 ≤ M)
    (hbdd : ∀ u ∈ U, ∀ a ∈ S, |ℓ u a| ≤ M) :
    Integrable (fun x : Fin n → α ↦
        sSup ((fun u ↦ |(∫ a, ℓ u a ∂P) - empiricalExpectation x (ℓ u)|) '' U))
      (Measure.pi fun _ : Fin n ↦ P) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  rcases (isSeparableMeasurableClass_def S (ℓ '' U)).mp hℒ with
    ⟨hmeas, ℒ₀, hℒ₀_sub, hℒ₀_cnt, hℒ₀_app⟩
  have hae : (fun x : Fin n → α ↦
      sSup ((fun u ↦ |(∫ a, ℓ u a ∂P) - empiricalExpectation x (ℓ u)|) '' U))
      =ᵐ[Measure.pi fun _ : Fin n ↦ P] empiricalSupDiscrepancy P (S.indicator '' ℒ₀) := by
    filter_upwards [ae_all_pi_of_compl_null (κ := Fin n) hS hPS] with x hx
    have h1 : sSup ((fun u ↦ |(∫ a, ℓ u a ∂P) - empiricalExpectation x (ℓ u)|) '' U) =
        empiricalSupDiscrepancy P (ℓ '' U) x := by
      rw [empiricalSupDiscrepancy_def, ← image_comp]
      exact congrArg sSup (image_congr fun _ _ ↦ abs_sub_comm _ _)
    rw [h1]
    exact empiricalSupDiscrepancy_eq_indicator_skeleton hPS hmeas hℒ₀_sub hℒ₀_app hM
      (by rintro _ ⟨u, hu, rfl⟩; exact hbdd u hu) hx
  refine (integrable_empiricalSupDiscrepancy_of_bdd (P := P) (κ := Fin n)
    (hℒ₀_cnt.image S.indicator) (fun _ ⟨f, hf, h⟩ ↦ h ▸ (hmeas f (hℒ₀_sub hf)).indicator hS)
    hM ?_).congr hae.symm
  rintro _ ⟨f, hf, rfl⟩ a
  by_cases ha : a ∈ S
  · simpa [Set.indicator_of_mem ha] using
      (by rcases hℒ₀_sub hf with ⟨u, hu, rfl⟩; exact hbdd u hu a ha)
  · simpa [Set.indicator_of_notMem ha] using hM

/-- Pointwise nonnegativity of the supremum empirical quadrature discrepancy. -/
theorem nonneg_sup_image_discrepancy {α ι : Type*} [MeasurableSpace α] {n : ℕ}
    {P : Measure α} (U : Set ι) (ℓ : ι → α → ℝ) (x : Fin n → α) :
    0 ≤ sSup ((fun u ↦ |(∫ a, ℓ u a ∂P) - empiricalExpectation x (ℓ u)|) '' U) :=
  Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ abs_nonneg _

/-- Upper bound `BddAbove` for the empirical quadrature discrepancy image on support points. -/
theorem bddAbove_sup_image_discrepancy {α ι : Type*} [MeasurableSpace α] {n : ℕ}
    {P : Measure α} [IsProbabilityMeasure P] {S : Set α} (hPS : P Sᶜ = 0)
    (U : Set ι) (ℓ : ι → α → ℝ) (hℒ : IsSeparableMeasurableClass S (ℓ '' U))
    {M : ℝ} (hM : 0 ≤ M) (hbdd : ∀ u ∈ U, ∀ a ∈ S, |ℓ u a| ≤ M) (x : Fin n → α)
    (hx : ∀ i : Fin n, x i ∈ S) :
    BddAbove ((fun u ↦ |(∫ a, ℓ u a ∂P) - empiricalExpectation x (ℓ u)|) '' U) := by
  have hmeas := ((isSeparableMeasurableClass_def S (ℓ '' U)).mp hℒ).1
  refine ⟨2 * M, fun _ ⟨u, hu, h⟩ ↦ h ▸ ?_⟩
  have hint_le : |∫ a, ℓ u a ∂P| ≤ M := by
    have hint_u : Integrable (ℓ u) P := Integrable.of_bound
      (hmeas (ℓ u) ⟨u, hu, rfl⟩).aestronglyMeasurable M
      ((ae_iff.mpr hPS).mono fun a ha ↦ (Real.norm_eq_abs _).trans_le (hbdd u hu a ha))
    exact abs_integral_le_integral_abs.trans ((integral_mono_ae hint_u.abs (integrable_const M)
      ((ae_iff.mpr hPS).mono fun a ha ↦ hbdd u hu a ha)).trans_eq
      (by rw [integral_const, probReal_univ, one_smul]))
  have hemp_le : |empiricalExpectation x (ℓ u)| ≤ M := by
    simp only [empiricalExpectation_def, Fintype.card_fin]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using hM
    · have hp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      rw [abs_mul, abs_of_pos (inv_pos.mpr hp)]
      exact (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun i _ ↦ hbdd u hu (x i) (hx i)).trans_eq (by simp)))
        (inv_nonneg.mpr hp.le)).trans_eq (inv_mul_cancel_left₀ hp.ne' M)
  linarith [abs_sub (∫ a, ℓ u a ∂P) (empiricalExpectation x (ℓ u))]

/-- Almost every training sample `(s.1, s.2)` lies coordinatewise in `S_i × S_b`. -/
theorem ae_trainSample_mem_support {d n nBar : ℕ} (hd : 0 < d)
    {S_i : Set (EuclideanSpace ℝ (Fin d))} (hSi : MeasurableSet S_i)
    (hPi : unitCubeInteriorProbMeasure d S_iᶜ = 0)
    {S_b : Set (EuclideanSpace ℝ (Fin d))} (hSb : MeasurableSet S_b)
    (hPb : unitCubeBoundaryProbMeasure d S_bᶜ = 0) :
    ∀ᵐ s : (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin nBar → EuclideanSpace ℝ (Fin d))
      ∂trainSampleMeasure d n nBar,
      (∀ i : Fin n, s.1 i ∈ S_i) ∧ (∀ j : Fin nBar, s.2 j ∈ S_b) := by
  have := isProbabilityMeasure_unitCubeBoundaryProbMeasure hd
  have h1 := ae_all_pi_of_compl_null (κ := Fin n) (P := μInt d) hSi hPi
  have h2 := ae_all_pi_of_compl_null (κ := Fin nBar) (P := μBdry d) hSb hPb
  rw [trainSampleMeasure_def, Filter.Eventually, mem_ae_iff]
  have hsub : {s : (Fin n → RVec d) × (Fin nBar → RVec d) |
      (∀ i : Fin n, s.1 i ∈ S_i) ∧ (∀ j : Fin nBar, s.2 j ∈ S_b)}ᶜ ⊆
      ({x : Fin n → RVec d | ∀ i : Fin n, x i ∈ S_i}ᶜ ×ˢ univ) ∪
      (univ ×ˢ {y : Fin nBar → RVec d | ∀ j : Fin nBar, y j ∈ S_b}ᶜ) := fun ⟨_, _⟩ hs ↦ by
    simp only [mem_compl_iff, mem_ofPred_eq, not_and_or] at hs
    exact hs.elim (fun hx ↦ Or.inl ⟨hx, mem_univ _⟩) (fun hy ↦ Or.inr ⟨mem_univ _, hy⟩)
  refine measure_mono_null hsub (measure_union_null ?_ ?_)
  · rw [Measure.prod_prod, mem_ae_iff.mp h1, zero_mul]
  · rw [Measure.prod_prod, mem_ae_iff.mp h2, mul_zero]

/-- Product-measure expectation identity for `A * (2 * (D₁ s.1 + D₂ s.2) + B)`. -/
theorem integral_trainSample_linear_bound {d n nBar : ℕ} (hd : 0 < d)
    {D₁ : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ}
    (hD1_int : Integrable D₁ (Measure.pi fun _ : Fin n ↦ unitCubeInteriorProbMeasure d))
    {D₂ : (Fin nBar → EuclideanSpace ℝ (Fin d)) → ℝ}
    (hD2_int : Integrable D₂ (Measure.pi fun _ : Fin nBar ↦ unitCubeBoundaryProbMeasure d))
    (A B : ℝ) :
    Integrable (fun s :
        (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin nBar → EuclideanSpace ℝ (Fin d)) ↦
        A * (2 * (D₁ s.1 + D₂ s.2) + B)) (trainSampleMeasure d n nBar) ∧
    (∫ s, A * (2 * (D₁ s.1 + D₂ s.2) + B) ∂trainSampleMeasure d n nBar) =
      A * (2 * ((∫ x, D₁ x ∂Measure.pi fun _ : Fin n ↦ unitCubeInteriorProbMeasure d) +
        (∫ y, D₂ y ∂Measure.pi fun _ : Fin nBar ↦ unitCubeBoundaryProbMeasure d)) + B) := by
  have := isProbabilityMeasure_unitCubeBoundaryProbMeasure hd
  let μ₁ := Measure.pi fun _ : Fin n ↦ μInt d
  let μ₂ := Measure.pi fun _ : Fin nBar ↦ μBdry d
  have h1 : Integrable (fun s : (Fin n → RVec d) × (Fin nBar → RVec d) ↦ D₁ s.1) (μ₁.prod μ₂) :=
    hD1_int.comp_fst μ₂
  have h2 : Integrable (fun s : (Fin n → RVec d) × (Fin nBar → RVec d) ↦ D₂ s.2) (μ₁.prod μ₂) :=
    hD2_int.comp_snd μ₁
  have h12 : Integrable (fun s : (Fin n → RVec d) × (Fin nBar → RVec d) ↦ D₁ s.1 + D₂ s.2)
      (μ₁.prod μ₂) := h1.add h2
  refine ⟨by rw [trainSampleMeasure_def]; exact ((h12.const_mul 2).add
    (integrable_const B)).const_mul A, ?_⟩
  rw [trainSampleMeasure_def]
  change (∫ s, A * (2 * (D₁ s.1 + D₂ s.2) + B) ∂μ₁.prod μ₂) = _
  rw [integral_const_mul, integral_add (h12.const_mul 2) (integrable_const B), integral_const_mul,
    integral_add h1 h2, integral_const, probReal_univ, one_smul,
    MeasureTheory.integral_prod _ h1, MeasureTheory.integral_prod _ h2]
  dsimp only [μ₁, μ₂]; simp [integral_const, probReal_univ]

/-- Squared $H^1((0, 1)^d)$ norm bound for $v \in \mathcal{B}^3((0, 1)^d)$. -/
theorem norm_w1pOfMemBarron_three_le {d : ℕ} {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : MemBarron (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))) 3 v) :
    ‖w1pOfMemBarron (isBounded_unitCubeOpens d) (by norm_num : (1 : ℝ) ≤ 3) hv‖ ^ 2 ≤
      2 * barronNorm (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))) 3 v ^ 2 := by
  let Ω := unitCubeOpens d; let hΩb := isBounded_unitCubeOpens d
  let w := w1pOfMemBarron hΩb (by norm_num : (1 : ℝ) ≤ 3) hv
  let Bv := barronNorm (Ω : Set (RVec d)) 3 v
  have : IsProbabilityMeasure (volume.restrict (Ω : Set (RVec d))) := by
    rw [← unitCubeInteriorProbMeasure_def]; infer_instance
  have hv_sq : ‖W1p.value w‖ ^ 2 ≤ Bv ^ 2 := by
    rw [← W1p.integral_value_sq_eq_norm_value_sq]
    refine (integral_mono_ae (Lp.memLp _).integrable_sq (integrable_const (Bv ^ 2)) ?_).trans_eq
      (by simp [integral_const, probReal_univ])
    filter_upwards [w1pOfMemBarron_value_ae hΩb (by norm_num) hv,
      ae_restrict_mem Ω.isOpen.measurableSet] with x hxw hx
    rw [hxw]
    exact (sq_abs (v x)).symm.trans_le
      (pow_le_pow_left₀ (abs_nonneg _) (abs_apply_le_barronNorm (by norm_num) hv hx) 2)
  obtain ⟨f, hf, _⟩ := exists_isBarronDensityOn_lt zero_lt_one hv
  obtain ⟨hf1, hf2, hfrep⟩ := (isBarronDensityOn_def _ _ _ _).mp hf
  have hcd1 : ContDiff ℝ (1 : ℕ∞) (barronEval f) := contDiff_barronEval (k := 1) (by norm_num) hf
  have hgrad_cont : ContinuousOn (∇ (barronEval f)) (closure (Ω : Set (RVec d))) :=
    ((InnerProductSpace.toDual ℝ (RVec d)).symm.continuous.comp
      (hcd1.continuous_fderiv one_ne_zero)).continuousOn
  have hbe_mem : MemBarron (Ω : Set (RVec d)) 3 (barronEval f) :=
    (memBarron_def _ _ _).mpr ⟨f, (isBarronDensityOn_def _ _ _ _).mpr
      ⟨hf1, hf2, fun y hy ↦ by rw [hf.barronEval_eq hy]; exact hfrep y hy⟩⟩
  have hbe_norm : barronNorm (Ω : Set (RVec d)) 3 (barronEval f) ≤ Bv := by
    refine le_of_forall_pos_lt_add fun η hη ↦ ?_
    obtain ⟨g, hg, hgu⟩ := exists_isBarronDensityOn_lt hη hv
    obtain ⟨hg1, hg2, hgrep⟩ := (isBarronDensityOn_def _ _ _ _).mp hg
    exact (barronNorm_le_of_isBarronDensityOn ((isBarronDensityOn_def _ _ _ _).mpr
      ⟨hg1, hg2, fun y hy ↦ by rw [hf.barronEval_eq hy]; exact hgrep y hy⟩)).trans_lt hgu
  have hg_sq : ‖W1p.gradient w‖ ^ 2 ≤ Bv ^ 2 := by
    rw [← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
    refine (integral_mono_ae ((Lp.memLp (W1p.gradient w)).norm.integrable_sq)
      (integrable_const (Bv ^ 2)) ?_).trans_eq (by simp [integral_const, probReal_univ])
    filter_upwards [w1pOfMemBarron_gradient_ae hΩb (by norm_num) hv,
      ae_restrict_mem Ω.isOpen.measurableSet] with x hxg hx
    have heq_g : ∇ v x = ∇ (barronEval f) x :=
      (Filter.eventuallyEq_of_mem (Ω.isOpen.mem_nhds hx)
        fun y hy ↦ (hf.barronEval_eq hy).symm).gradient_eq
    rw [hxg, heq_g]
    exact (pow_le_pow_left₀ (norm_nonneg _) ((norm_gradient_le_barronNorm_of_mem_closure
      (by norm_num) hgrad_cont hbe_mem (subset_closure hx)).trans hbe_norm) 2)
  rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]; linarith

/-- $H^1((0, 1)^d; \mathbb{R}^d)$ norm bound for $\nabla u$ when $u \in \mathcal{B}^4((0, 1)^d)$. -/
theorem norm_gradToSobolevH1Vec_unitCube_le {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : MemBarron (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))) 4 u)
    (hu_c2 : IsClassicalC2OnClosure (unitCubeOpens d) u) :
    ‖hu_c2.gradToSobolevH1Vec (isBounded_unitCubeOpens d)‖ ≤
      Real.sqrt (2 * (d : ℝ)) *
        barronNorm (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))) 4 u := by
  let Ω : Set (RVec d) := unitCubeOpens d; let hΩb := isBounded_unitCubeOpens d
  let B := barronNorm Ω 4 u
  have hB : 0 ≤ B := barronNorm_nonneg Ω 4 u
  have hgu := memVecBarron_gradient_of_memBarron_add_one (Ω := unitCubeOpens d) (s := 3)
    (by norm_num) ((by norm_num : (3 : ℝ) + 1 = 4).symm ▸ hu)
  rw [show (3 : ℝ) + 1 = 4 by norm_num] at hgu
  have hug_eq : hu_c2.gradToSobolevH1Vec hΩb =
      sobolevH1VecOfMemVecBarron hΩb (by norm_num : (1 : ℝ) ≤ 3) hgu.1 :=
    (hu_c2.eq_gradToSobolevH1Vec_of_value_ae hΩb fun j ↦ by
      rw [sobolevH1VecOfMemVecBarron_apply]
      exact w1pOfMemBarron_value_ae hΩb (by norm_num : (1 : ℝ) ≤ 3)
        ((memVecBarron_iff _ _ _).mp hgu.1 j)).symm
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [hug_eq, PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (by positivity)]
  refine (Finset.sum_le_sum (g := fun _ : Fin d ↦ 2 * B ^ 2) fun j _ ↦ ?_).trans_eq
    (by simp; ring)
  rw [sobolevH1VecOfMemVecBarron_apply]
  have hcj : barronNorm Ω 3 (fun x ↦ ∇ u x j) ≤ B :=
    (barronNorm_coord_le_vecBarronNorm Ω 3 (∇ u) j).trans hgu.2
  exact (norm_w1pOfMemBarron_three_le ((memVecBarron_iff _ _ _).mp hgu.1 j)).trans
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (barronNorm_nonneg Ω 3 _) hcj 2) zero_le_two)

/-- Jensen's inequality for $\sqrt{\cdot}$ on nonnegative integrable random variables. -/
theorem jensen_sqrt_integral_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {Z : α → ℝ} (hZ_meas : AEStronglyMeasurable Z μ)
    (hZ_nn : ∀ x, 0 ≤ Z x) (hZ_int : Integrable Z μ) :
    (∫ x, Real.sqrt (Z x) ∂μ) ≤ Real.sqrt (∫ x, Z x ∂μ) := by
  have hsqrt_int : Integrable (fun x ↦ Real.sqrt (Z x)) μ :=
    ((integrable_const (1 : ℝ)).add hZ_int).mono'
      (Real.continuous_sqrt.comp_aestronglyMeasurable hZ_meas)
      (.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Pi.add_apply]
        exact Real.sqrt_le_iff.mpr ⟨by linarith [hZ_nn x], by nlinarith [hZ_nn x]⟩)
  have hj := Real.strictConcaveOn_sqrt.concaveOn.neg.map_integral_le
    Real.continuous_sqrt.neg.continuousOn isClosed_Ici (.of_forall hZ_nn) hZ_int hsqrt_int.neg
  simp only [Pi.neg_apply] at hj; rw [integral_neg] at hj; linarith

private lemma sqrt_add_le_sqrt_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b :=
  Real.sqrt_le_iff.mpr ⟨by positivity, by
    nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b]⟩

/-- Algebraic rate conversion from $m^{-1} + n^{-1/2}$ to $m^{-1/2} + n^{-1/4}$ for Theorem 2.5. -/
theorem dirichlet_jensen_rate_alg {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {I B K₁₀ K₂ C_A C_Q : ℝ} (hB : 0 ≤ B) (hK₁₀ : 0 ≤ K₁₀) (hK₂ : 0 ≤ K₂)
    (hCA : 0 ≤ C_A) (hCQ : 0 ≤ C_Q)
    (hI_le : I ≤ C_A * B ^ 2 / (m : ℝ) + C_Q * B ^ 2 / Real.sqrt (n : ℝ)) :
    (K₁₀ * B) * Real.sqrt I + K₂ * I ≤
      (K₁₀ * Real.sqrt C_A + K₂ * C_A) * B ^ 2 / Real.sqrt (m : ℝ) +
        (K₁₀ * Real.sqrt C_Q + K₂ * C_Q) * B ^ 2 / (n : ℝ) ^ (1 / 4 : ℝ) := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hsqrt_I : Real.sqrt I ≤
      Real.sqrt C_A * B / Real.sqrt (m : ℝ) + Real.sqrt C_Q * B / (n : ℝ) ^ (1 / 4 : ℝ) := by
    refine (Real.sqrt_le_sqrt hI_le).trans
      ((sqrt_add_le_sqrt_add_sqrt (by positivity) (by positivity)).trans ?_)
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul hCA, Real.sqrt_sq hB,
      Real.sqrt_div (by positivity), Real.sqrt_mul hCQ, Real.sqrt_sq hB,
      Real.sqrt_eq_rpow (n : ℝ), Real.sqrt_eq_rpow ((n : ℝ) ^ (1 / 2 : ℝ)),
      ← Real.rpow_mul hn_pos.le]
    norm_num
  have hlin_I : I ≤ C_A * B ^ 2 / Real.sqrt (m : ℝ) + C_Q * B ^ 2 / (n : ℝ) ^ (1 / 4 : ℝ) := by
    have hm_div : (m : ℝ)⁻¹ ≤ (Real.sqrt (m : ℝ))⁻¹ :=
      inv_anti₀ (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩)
    have hn_div : (Real.sqrt (n : ℝ))⁻¹ ≤ ((n : ℝ) ^ (1 / 4 : ℝ))⁻¹ := by
      refine inv_anti₀ (Real.rpow_pos_of_pos hn_pos _) ?_
      rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
    simpa [div_eq_mul_inv] using hI_le.trans (add_le_add
      (mul_le_mul_of_nonneg_left hm_div (by positivity))
      (mul_le_mul_of_nonneg_left hn_div (by positivity)))
  exact (add_le_add (mul_le_mul_of_nonneg_left hsqrt_I (mul_nonneg hK₁₀ hB))
    (mul_le_mul_of_nonneg_left hlin_I hK₂)).trans_eq (by ring)

private lemma bdd_mixedIntLossDensity_box {d m : ℕ} {B B₁ : ℝ} {B₂ : Fin d → ℝ}
    (hB₁ : B₁ ≤ B) (hB₂ : ∀ j : Fin d, B₂ j ≤ B) {lam₁ : ℝ} (hlam₁ : 0 ≤ lam₁)
    {f : RVec d → ℝ} {S : Set (RVec d)} (hS_box : ∀ x ∈ S, ∀ j : Fin d, |x j| ≤ 1)
    (hf_S : ∀ x ∈ S, |f x| ≤ B) {θ : ScalarTwoLayerWeights d m}
    (hθ : θ ∈ scalarWeightBox d m B₁) {Θ : VecTwoLayerWeights d m}
    (hΘ : Θ ∈ vecWeightBox d m B₂) {x : RVec d} (hx : x ∈ S) (c : ℝ) (hc : |c| ≤ 1) :
    |‖∇ (evalScalarTwoLayer requ θ) x - evalVecTwoLayer requ Θ x‖ ^ 2 +
        lam₁ * (-pointwiseDiv (evalVecTwoLayer requ Θ) x +
          c * evalScalarTwoLayer requ θ x - f x) ^ 2| ≤
      (d : ℝ) * ((2 + 8 * (Real.sqrt d + 1) ^ 2 + 8 * (2 * (Real.sqrt d + 1))) * B) ^ 2 +
        lam₁ * ((1 + (2 + 8 * (Real.sqrt d + 1) ^ 2 +
          8 * (d : ℝ) * (2 * (Real.sqrt d + 1)))) * B) ^ 2 := by
  have hσ := isAdmissibleActivation_requ d
  have hl₀ : 0 ≤ (Real.sqrt d + 1) ^ 2 := by positivity
  have hl₁ : 0 ≤ 2 * (Real.sqrt d + 1) := by positivity
  have hθB := scalarWeightBox_mono hB₁ hθ; have hΘB := vecWeightBox_mono hB₂ hΘ
  have hx_box := hS_box x hx
  have hB0 : 0 ≤ B := (abs_nonneg (f x)).trans (hf_S x hx)
  rw [pointwiseDiv_def, ← classicalDiv_def]
  have hgrad_sq : ‖∇ (evalScalarTwoLayer requ θ) x - evalVecTwoLayer requ Θ x‖ ^ 2 ≤
      (d : ℝ) * ((2 + 8 * (Real.sqrt d + 1) ^ 2 + 8 * (2 * (Real.sqrt d + 1))) * B) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine (Finset.sum_le_sum (g := fun _ : Fin d ↦
        ((2 + 8 * (Real.sqrt d + 1) ^ 2 + 8 * (2 * (Real.sqrt d + 1))) * B) ^ 2)
      fun j _ ↦ ?_).trans_eq (by simp)
    rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, evalVecTwoLayer_apply]
    exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by
      linarith [abs_gradient_evalScalarTwoLayer_apply_le hσ hθB hx_box j,
        abs_evalScalarTwoLayer_le hσ (mem_vecWeightBox_iff.mp hΘB j) hx_box])) 2)
  have heq_lin : |-classicalDiv (evalVecTwoLayer requ Θ) x +
      c * evalScalarTwoLayer requ θ x - f x| ≤
      (1 + (2 + 8 * (Real.sqrt d + 1) ^ 2 + 8 * (d : ℝ) * (2 * (Real.sqrt d + 1)))) * B := by
    have hdiv := abs_classicalDiv_evalVecTwoLayer_le hσ (fun _ ↦ le_rfl) hΘB hx_box
    have hcval : |c * evalScalarTwoLayer requ θ x| ≤ (2 + 8 * (Real.sqrt d + 1) ^ 2) * B := by
      rw [abs_mul]; exact (mul_le_mul hc (abs_evalScalarTwoLayer_le hσ hθB hx_box)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have htri : |-classicalDiv (evalVecTwoLayer requ Θ) x + c * evalScalarTwoLayer requ θ x - f x| ≤
        |classicalDiv (evalVecTwoLayer requ Θ) x| + |c * evalScalarTwoLayer requ θ x| + |f x| :=
      (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans_eq (by rw [abs_neg])) le_rfl)
    linarith [hf_S x hx]
  have heq_sq : lam₁ * (-classicalDiv (evalVecTwoLayer requ Θ) x +
      c * evalScalarTwoLayer requ θ x - f x) ^ 2 ≤
      lam₁ * ((1 + (2 + 8 * (Real.sqrt d + 1) ^ 2 +
        8 * (d : ℝ) * (2 * (Real.sqrt d + 1)))) * B) ^ 2 :=
    mul_le_mul_of_nonneg_left ((sq_abs _).symm.trans_le
      (pow_le_pow_left₀ (abs_nonneg _) heq_lin 2)) hlam₁
  rw [abs_of_nonneg (by positivity)]; linarith

/-- Uniform pointwise bound on `neumannIntLossDensity` on $S \subseteq [-1, 1]^d$. -/
theorem bdd_neumannIntLossDensity_box {d m : ℕ} {B B₁ : ℝ} {B₂ : Fin d → ℝ}
    (hB₁ : B₁ ≤ B) (hB₂ : ∀ j : Fin d, B₂ j ≤ B) {lam₁ : ℝ} (hlam₁ : 0 ≤ lam₁)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS_box : ∀ x ∈ S, ∀ j : Fin d, |x j| ≤ 1) (hf_S : ∀ x ∈ S, |f x| ≤ B)
    {θ : ScalarTwoLayerWeights d m} (hθ : θ ∈ scalarWeightBox d m B₁)
    {Θ : VecTwoLayerWeights d m} (hΘ : Θ ∈ vecWeightBox d m B₂)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ S) :
    |neumannIntLossDensity f lam₁ (evalScalarTwoLayer requ θ) (evalVecTwoLayer requ Θ) x| ≤
      (d : ℝ) * ((2 + 8 * (Real.sqrt d + 1) ^ 2 + 8 * (2 * (Real.sqrt d + 1))) * B) ^ 2 +
        lam₁ * ((1 + (2 + 8 * (Real.sqrt d + 1) ^ 2 +
          8 * (d : ℝ) * (2 * (Real.sqrt d + 1)))) * B) ^ 2 := by
  simpa only [neumannIntLossDensity_def, one_mul] using
    bdd_mixedIntLossDensity_box hB₁ hB₂ hlam₁ hS_box hf_S hθ hΘ hx 1 (by norm_num)

/-- Uniform pointwise bound on `dirichletIntLossDensity` on $S \subseteq [-1, 1]^d$. -/
theorem bdd_dirichletIntLossDensity_box {d m : ℕ} {B B₁ : ℝ} {B₂ : Fin d → ℝ}
    (hB₁ : B₁ ≤ B) (hB₂ : ∀ j : Fin d, B₂ j ≤ B) {lam₁ : ℝ} (hlam₁ : 0 ≤ lam₁)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS_box : ∀ x ∈ S, ∀ j : Fin d, |x j| ≤ 1) (hf_S : ∀ x ∈ S, |f x| ≤ B)
    {θ : ScalarTwoLayerWeights d m} (hθ : θ ∈ scalarWeightBox d m B₁)
    {Θ : VecTwoLayerWeights d m} (hΘ : Θ ∈ vecWeightBox d m B₂)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ S) :
    |dirichletIntLossDensity f lam₁ (evalScalarTwoLayer requ θ) (evalVecTwoLayer requ Θ) x| ≤
      (d : ℝ) * ((2 + 8 * (Real.sqrt d + 1) ^ 2 + 8 * (2 * (Real.sqrt d + 1))) * B) ^ 2 +
        lam₁ * ((1 + (2 + 8 * (Real.sqrt d + 1) ^ 2 +
          8 * (d : ℝ) * (2 * (Real.sqrt d + 1)))) * B) ^ 2 := by
  simpa only [dirichletIntLossDensity_def, zero_mul, add_zero] using
    bdd_mixedIntLossDensity_box hB₁ hB₂ hlam₁ hS_box hf_S hθ hΘ hx 0 (by norm_num)

/-- Uniform pointwise bound on `neumannBdryLossDensity` on $S \subseteq [-1, 1]^d$. -/
theorem bdd_neumannBdryLossDensity_box {d m : ℕ} {B : ℝ} {B₂ : Fin d → ℝ}
    (hB₂ : ∀ j : Fin d, B₂ j ≤ B) {lam₂ : ℝ} (hlam₂ : 0 ≤ lam₂)
    {g₁ : EuclideanSpace ℝ (Fin d) → ℝ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS_box : ∀ y ∈ S, ∀ j : Fin d, |y j| ≤ 1) (hg₁_S : ∀ y ∈ S, |g₁ y| ≤ B)
    {Θ : VecTwoLayerWeights d m} (hΘ : Θ ∈ vecWeightBox d m B₂)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ S) :
    |neumannBdryLossDensity (unitCubeOuterNormal d) g₁ lam₂ (evalVecTwoLayer requ Θ) y| ≤
      lam₂ * ((1 + (d : ℝ) * (2 + 8 * (Real.sqrt d + 1) ^ 2)) * B) ^ 2 := by
  have hσ := isAdmissibleActivation_requ d
  have hl₀ : 0 ≤ (Real.sqrt d + 1) ^ 2 := by positivity
  rw [neumannBdryLossDensity_def, abs_mul, abs_of_nonneg hlam₂, abs_sq, ← sq_abs]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ?_ 2) hlam₂
  have hinn : |⟪evalVecTwoLayer requ Θ y, unitCubeOuterNormal d y⟫_ℝ| ≤
      (d : ℝ) * (2 + 8 * (Real.sqrt d + 1) ^ 2) * B := by
    rw [PiLp.inner_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ : Fin d ↦
        (2 + 8 * (Real.sqrt d + 1) ^ 2) * B) fun j _ ↦ ?_).trans_eq (by simp; ring))
    rw [RCLike.inner_apply, conj_trivial, abs_mul, evalVecTwoLayer_apply]
    exact (mul_le_mul (abs_unitCubeOuterNormal_coord_le_one d y j)
      (abs_evalScalarTwoLayer_le hσ (mem_vecWeightBox_iff.mp (vecWeightBox_mono hB₂ hΘ) j)
        (hS_box y hy)) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  linarith [abs_sub (⟪evalVecTwoLayer requ Θ y, unitCubeOuterNormal d y⟫_ℝ) (g₁ y), hg₁_S y hy]

/-- Uniform pointwise bound on `dirichletBdryLossDensity` on $S \subseteq [-1, 1]^d$. -/
theorem bdd_dirichletBdryLossDensity_box {d m : ℕ} {B B₁ : ℝ}
    (hB₁ : B₁ ≤ B) {lam₂ : ℝ} (hlam₂ : 0 ≤ lam₂)
    {g₂ : EuclideanSpace ℝ (Fin d) → ℝ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS_box : ∀ y ∈ S, ∀ j : Fin d, |y j| ≤ 1) (hg₂_S : ∀ y ∈ S, |g₂ y| ≤ B)
    {θ : ScalarTwoLayerWeights d m} (hθ : θ ∈ scalarWeightBox d m B₁)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ S) :
    |dirichletBdryLossDensity g₂ lam₂ (evalScalarTwoLayer requ θ) y| ≤
      lam₂ * ((1 + (2 + 8 * (Real.sqrt d + 1) ^ 2)) * B) ^ 2 := by
  have hl₀ : 0 ≤ (Real.sqrt d + 1) ^ 2 := by positivity
  rw [dirichletBdryLossDensity_def, abs_mul, abs_of_nonneg hlam₂, abs_sq, ← sq_abs]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ?_ 2) hlam₂
  linarith [abs_sub (evalScalarTwoLayer requ θ y) (g₂ y), hg₂_S y hy,
    abs_evalScalarTwoLayer_le (isAdmissibleActivation_requ d) (scalarWeightBox_mono hB₁ hθ)
      (hS_box y hy)]

/-- Extracts a measurable full-measure support set $S \subseteq [0, 1]^d$ on which $|f| \le B$. -/
theorem unitCube_support_of_ae {d : ℕ} {P : Measure (EuclideanSpace ℝ (Fin d))}
    (hP : P (unitClosedCube d)ᶜ = 0) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    {B : ℝ} (hf_ae : ∀ᵐ x ∂P, |f x| ≤ B) :
    ∃ S : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet S ∧ P Sᶜ = 0 ∧
      (∀ x ∈ S, ∀ j : Fin d, |x j| ≤ 1) ∧ (∀ x ∈ S, |f x| ≤ B) :=
  ⟨unitClosedCube d ∩ {x | |f x| ≤ B}, (measurableSet_unitClosedCube d).inter
    (measurableSet_le (continuous_abs.measurable.comp hf_meas) measurable_const),
    by rw [compl_inter]; exact measure_union_null hP (ae_iff.mp hf_ae),
    fun _ hx j ↦ abs_coord_le_one_of_mem_unitClosedCube hx.1 j, fun _ hx ↦ hx.2⟩

/-- Global $C^1(\mathbb{R}^d)$ regularity of every element of `scalarReQUClass`. -/
theorem contDiff_one_of_mem_scalarReQUClass {d m : ℕ} {u φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : φ ∈ scalarReQUClass (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))) m u) :
    ContDiff ℝ (1 : ℕ∞) φ := by
  obtain ⟨θ, _, rfl⟩ := mem_scalarReQUClass_iff.mp hφ
  exact contDiff_one_evalScalarTwoLayer contDiff_one_requ θ

/-- Coordinatewise $C^1(\mathbb{R}^d)$ regularity of every element of `vecNetClass d m requ B₂`. -/
theorem contDiff_one_of_mem_vecNetClass {d m : ℕ} {B₂ : Fin d → ℝ}
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hψ : ψ ∈ vecNetClass d m requ B₂) :
    ∀ j : Fin d, ContDiff ℝ (1 : ℕ∞) (fun x ↦ ψ x j) := by
  obtain ⟨Θ, _, rfl⟩ := mem_vecNetClass_iff.mp hψ
  exact contDiff_one_evalVecTwoLayer_coord contDiff_one_requ Θ

/-- Quantitative infimum approximation bounds $E_2$ and $E_4$ over `scalarReQUClass` and
`vecNetClass` for $u \in \mathcal{B}^4((0, 1)^d)$. -/
theorem requ_approx_inf_bounds {d m : ℕ} (hd : 0 < d) (hm : 0 < m)
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : MemBarron (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))) 4 u)
    (hu_c2 : IsClassicalC2OnClosure (unitCubeOpens d) u) {B₂ : Fin d → ℝ}
    (hW_grad : vecReQUClass (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))) m (∇ u) ⊆
      vecNetClass d m requ B₂) :
    let Ω := unitCubeOpens d
    let hΩb := isBounded_unitCubeOpens d
    let B := barronNorm (Ω : Set (EuclideanSpace ℝ (Fin d))) 4 u
    let uStar := hu_c2.toW1p hΩb
    let ug := hu_c2.gradToSobolevH1Vec hΩb
    (⨅ ψ : {ψ // ψ ∈ vecNetClass d m requ B₂},
        ‖HDiv.ofSobolevH1VecL (sobolevH1VecOfContDiff1 hΩb
          (contDiff_one_of_mem_vecNetClass ψ.2) - ug)‖ ^ 2 +
        ‖sobolevH1VecOfContDiff1 hΩb (contDiff_one_of_mem_vecNetClass ψ.2) - ug‖ ^ 2) +
      (⨅ φ : {φ // φ ∈ scalarReQUClass (Ω : Set (EuclideanSpace ℝ (Fin d))) m u},
        ‖w1pOfContDiff1 hΩb (contDiff_one_of_mem_scalarReQUClass φ.2) - uStar‖ ^ 2) ≤
      ((d : ℝ) + 2) * (8 * (d : ℝ) + 32 * Real.sqrt d + 26) ^ 2 * B ^ 2 / (m : ℝ) ∧
    (⨅ ψ : {ψ // ψ ∈ vecNetClass d m requ B₂},
        ‖HDiv.ofSobolevH1VecL (sobolevH1VecOfContDiff1 hΩb
          (contDiff_one_of_mem_vecNetClass ψ.2) - ug)‖ ^ 2) +
      (⨅ φ : {φ // φ ∈ scalarReQUClass (Ω : Set (EuclideanSpace ℝ (Fin d))) m u},
        ‖w1pOfContDiff1 hΩb (contDiff_one_of_mem_scalarReQUClass φ.2) - uStar‖ ^ 2) ≤
      ((d : ℝ) + 1) * (8 * (d : ℝ) + 32 * Real.sqrt d + 26) ^ 2 * B ^ 2 / (m : ℝ) := by
  intro Ω hΩb B uStar ug
  obtain ⟨u_m, hu_m_mem, _, hu_m_bd⟩ :=
    requ_approx_scalar_barron_sq hm (hu.mono (by norm_num))
  obtain ⟨ψ_m, hψ_m_grad, _, _, hψ_m_h1, hψ_m_hdiv⟩ :=
    requ_approx_gradient_barron_four hd hm hu
  let K := (8 * (d : ℝ) + 32 * Real.sqrt d + 26) ^ 2 * B ^ 2
  have hV_term : (⨅ φ : {φ // φ ∈ scalarReQUClass (Ω : Set (RVec d)) m u},
      ‖w1pOfContDiff1 hΩb (contDiff_one_of_mem_scalarReQUClass φ.2) - uStar‖ ^ 2) ≤
      K / (m : ℝ) := by
    refine (ciInf_le ⟨0, by rintro _ ⟨_, rfl⟩; positivity⟩ ⟨u_m, hu_m_mem⟩).trans ?_
    dsimp only [uStar]
    rw [norm_sub_rev, (hu_c2.eq_toW1p_of_value_ae hΩb
      (w1pOfMemBarron_value_ae hΩb (by norm_num : (1 : ℝ) ≤ 3) (hu.mono (by norm_num)))).symm]
    exact hu_m_bd.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (barronNorm_nonneg _ 3 u) (barronNorm_mono (by norm_num) hu) 2)
      (sq_nonneg _)) (Nat.cast_nonneg m))
  have hgu := memVecBarron_gradient_of_memBarron_add_one (Ω := Ω) (s := 3) (by norm_num)
    ((by norm_num : (3 : ℝ) + 1 = 4).symm ▸ hu)
  have hug_eq : ug = sobolevH1VecOfMemVecBarron hΩb (by norm_num : (1 : ℝ) ≤ 3) hgu.1 :=
    (hu_c2.eq_gradToSobolevH1Vec_of_value_ae hΩb fun j ↦ by
      rw [sobolevH1VecOfMemVecBarron_apply]
      exact w1pOfMemBarron_value_ae hΩb (by norm_num : (1 : ℝ) ≤ 3)
        ((memVecBarron_iff _ _ _).mp hgu.1 j)).symm
  let ψS := sobolevH1VecOfContDiff1 hΩb (contDiff_one_of_mem_vecNetClass (hW_grad hψ_m_grad))
  have h1 : ‖HDiv.ofSobolevH1VecL (sobolevH1VecOfMemVecBarron hΩb (by norm_num) hgu.1) -
      HDiv.ofSobolevH1VecL ψS‖ ^ 2 ≤ (d : ℝ) * K / (m : ℝ) := by
    dsimp only [K, B, Ω]; rw [← mul_assoc]; convert hψ_m_hdiv using 4
  have h2 : ‖sobolevH1VecOfMemVecBarron hΩb (by norm_num) hgu.1 - ψS‖ ^ 2 ≤ K / (m : ℝ) := by
    dsimp only [K, B, Ω]; convert hψ_m_h1 using 4
  have hW1 : (⨅ ψ : {ψ // ψ ∈ vecNetClass d m requ B₂},
        ‖HDiv.ofSobolevH1VecL (sobolevH1VecOfContDiff1 hΩb
          (contDiff_one_of_mem_vecNetClass ψ.2) - ug)‖ ^ 2 +
        ‖sobolevH1VecOfContDiff1 hΩb (contDiff_one_of_mem_vecNetClass ψ.2) - ug‖ ^ 2) ≤
      ((d : ℝ) + 1) * K / (m : ℝ) := by
    refine (ciInf_le ⟨0, by rintro _ ⟨_, rfl⟩; positivity⟩ ⟨ψ_m, hW_grad hψ_m_grad⟩).trans ?_
    rw [hug_eq, map_sub, norm_sub_rev, norm_sub_rev ψS]
    nlinarith [show (d : ℝ) * K / (m : ℝ) + K / (m : ℝ) = ((d : ℝ) + 1) * K / (m : ℝ) by ring]
  have hW2 : (⨅ ψ : {ψ // ψ ∈ vecNetClass d m requ B₂},
        ‖HDiv.ofSobolevH1VecL (sobolevH1VecOfContDiff1 hΩb
          (contDiff_one_of_mem_vecNetClass ψ.2) - ug)‖ ^ 2) ≤ (d : ℝ) * K / (m : ℝ) := by
    refine (ciInf_le ⟨0, by rintro _ ⟨_, rfl⟩; positivity⟩ ⟨ψ_m, hW_grad hψ_m_grad⟩).trans ?_
    rw [hug_eq, map_sub, norm_sub_rev]; exact h1
  refine ⟨(add_le_add hW1 hV_term).trans_eq ?_, (add_le_add hW2 hV_term).trans_eq ?_⟩ <;>
    · dsimp only [K]; ring

/-- Measurability of the squared $H^1((0, 1)^d)$ error with respect to scalar ReQU parameters. -/
theorem measurable_w1p_evalScalarTwoLayer_sub_norm_sq {d m : ℕ}
    (hΩb : Bornology.IsBounded (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))))
    (uStar : W1p volume (unitCubeOpens d) 2) :
    Measurable (fun θ : ScalarTwoLayerWeights d m ↦
      ‖w1pOfContDiff1 hΩb (contDiff_one_evalScalarTwoLayer contDiff_one_requ θ) - uStar‖ ^ 2) := by
  have hc : Continuous (fun θ : ScalarTwoLayerWeights d m ↦
      ‖w1pOfContDiff1 hΩb (contDiff_one_evalScalarTwoLayer contDiff_one_requ θ) - uStar‖ ^ 2) :=
    ((continuous_w1p_evalScalarTwoLayer hΩb contDiff_one_requ).sub continuous_const).norm.pow 2
  have : OpensMeasurableSpace (ScalarTwoLayerWeights d m) := inferInstance
  exact hc.measurable

/-- Measurability of the squared $H(\mathrm{div}; (0, 1)^d)$ error with respect to vector ReQU
parameters. -/
theorem measurable_hdiv_evalVecTwoLayer_sub_norm_sq {d m : ℕ}
    (hΩb : Bornology.IsBounded (unitCubeOpens d : Set (EuclideanSpace ℝ (Fin d))))
    (ug : SobolevH1Vec (unitCubeOpens d)) :
    Measurable (fun Θ : VecTwoLayerWeights d m ↦
      ‖HDiv.ofSobolevH1VecL (sobolevH1VecOfContDiff1 hΩb
        (contDiff_one_evalVecTwoLayer_coord contDiff_one_requ Θ)) -
        HDiv.ofSobolevH1VecL ug‖ ^ 2) := by
  have hc : Continuous (fun Θ : VecTwoLayerWeights d m ↦
      ‖HDiv.ofSobolevH1VecL (sobolevH1VecOfContDiff1 hΩb
        (contDiff_one_evalVecTwoLayer_coord contDiff_one_requ Θ)) -
        HDiv.ofSobolevH1VecL ug‖ ^ 2) :=
    ((HDiv.ofSobolevH1VecL.continuous.comp
      (continuous_sobolevH1Vec_evalVecTwoLayer hΩb contDiff_one_requ)).sub
      continuous_const).norm.pow 2
  have : SecondCountableTopology (ScalarTwoLayerWeights d m) := inferInstance
  have : BorelSpace (ScalarTwoLayerWeights d m) := inferInstance
  have : BorelSpace (VecTwoLayerWeights d m) := Pi.borelSpace
  have : OpensMeasurableSpace (VecTwoLayerWeights d m) := inferInstance
  exact hc.measurable

end QuadratureAndJensenHelpers

end Papers.arxiv_2206_07474
