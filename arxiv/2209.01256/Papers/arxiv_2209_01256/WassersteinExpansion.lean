module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erhan Bayraktar, Ibrahim Ekren, Xin Zhang,
   "A PDE approach for regret bounds under partial monitoring", arXiv:2209.01256,
   https://arxiv.org/abs/2209.01256. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_01256.RescalingDPP

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Wasserstein Differential Calculus and First-Order Expansion

This module formalizes Wasserstein $C^1$ and $C^2$ regularity predicates on
$\mathcal{P}_2(\mathbb{R}^K)$ (Definition 3.1), linear and nonlinear quadratic non-vacuity
witnesses, pushforward directional derivatives along constant shifts, shift-equivariance simplex
identities, conditional expectation shift vectors $\mathcal{V}_{a, \pm i}$, and the first-order
Wasserstein Taylor expansion (Proposition 3.1) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2209_01256.IsWassersteinC1`, `Papers.arxiv_2209_01256.IsWassersteinC2`:
  Wasserstein $C^1$ and $C^2$ regularity predicates on $\mathcal{P}_2(\mathbb{R}^K)$.
- `Papers.arxiv_2209_01256.expectMatrix`, `Papers.arxiv_2209_01256.expectDoubleMatrix`,
  `Papers.arxiv_2209_01256.expectVec`: measure-bracket expectations $[m]$.
- `Papers.arxiv_2209_01256.isWassersteinC2_integral`,
  `Papers.arxiv_2209_01256.isWassersteinC2_sq_integral`,
  `Papers.arxiv_2209_01256.isWassersteinC2_sq_integral_sin`: linear and nonlinear quadratic
  $\mathcal{C}^2$ witnesses.
- `Papers.arxiv_2209_01256.hasDerivAt_shiftWasserstein_of_isWassersteinC1`,
  `Papers.arxiv_2209_01256.inner_onesVec_expectVec_Dmu_eq_one_of_shift`: directional derivative
  along constant shifts and simplex-sum identity $\langle \mathbf{1}, D_m u(m, [m]) \rangle = 1$.
- `Papers.arxiv_2209_01256.advMeanShiftPos`, `Papers.arxiv_2209_01256.advMeanShiftNeg`,
  `Papers.arxiv_2209_01256.tendsto_firstOrder_pos`,
  `Papers.arxiv_2209_01256.tendsto_firstOrder_neg`,
  `Papers.arxiv_2209_01256.tendsto_firstOrder_weighted_pos`,
  `Papers.arxiv_2209_01256.tendsto_firstOrder_weighted_neg`: conditional expectation shift vectors
  and Proposition 3.1.
-/

public section

noncomputable section

open MeasureTheory Filter Metric Set
open scoped Topology NNReal ENNReal InnerProductSpace BigOperators

namespace Papers.arxiv_2209_01256

private abbrev E (K : ℕ) : Type := EuclideanSpace ℝ (Fin K)
private abbrev P₂ (K : ℕ) : Type := TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K))
private abbrev Prob (K : ℕ) : Type := ProbabilityMeasure (EuclideanSpace ℝ (Fin K))
private abbrev Meas (K : ℕ) : Type := Measure (EuclideanSpace ℝ (Fin K))
private abbrev Mat (K : ℕ) : Type := Matrix (Fin K) (Fin K) ℝ

/-! ### Section 2: Wasserstein $C^1 / C^2$ Calculus, Witnesses, and Expansions -/

section WassersteinCalculus

/-- Wasserstein $C^1$ regularity predicate for a functional $u : \mathcal{P}_2(\mathbb{R}^K)
\to \mathbb{R}$ with linear derivative $\delta u$ and intrinsic derivative $D_m u$. -/
@[expose] def IsWassersteinC1 {K : ℕ}
    (u : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)) → ℝ)
    (δu : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)) →
      EuclideanSpace ℝ (Fin K) → ℝ)
    (Dmu : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)) →
      EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K)) : Prop :=
  HasWassersteinLinearDeriv u δu ∧
  Continuous (Function.uncurry δu) ∧
  (∀ m x, HasFDerivAt (δu m) (innerSL ℝ (Dmu m x)) x) ∧
  Continuous (Function.uncurry Dmu) ∧
  ∀ m₀, ∃ r > 0, ∃ C ≥ 0, ∀ m ∈ Metric.ball m₀ r, ∀ x, ‖Dmu m x‖ ≤ C * (1 + ‖x‖ ^ 2)

/-- Unfolding formula for `IsWassersteinC1`. -/
lemma isWassersteinC1_def {K : ℕ}
    (u : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)) → ℝ)
    (δu : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)) →
      EuclideanSpace ℝ (Fin K) → ℝ)
    (Dmu : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)) →
      EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K)) :
    IsWassersteinC1 u δu Dmu = (HasWassersteinLinearDeriv u δu ∧
      Continuous (Function.uncurry δu) ∧
      (∀ m x, HasFDerivAt (δu m) (innerSL ℝ (Dmu m x)) x) ∧
      Continuous (Function.uncurry Dmu) ∧
      ∀ m₀, ∃ r > 0, ∃ C ≥ 0,
        ∀ m ∈ Metric.ball m₀ r, ∀ x, ‖Dmu m x‖ ≤ C * (1 + ‖x‖ ^ 2)) := rfl

/-- Characterization of `IsWassersteinC1`. -/
@[simp, grind =]
lemma isWassersteinC1_iff {K : ℕ}
    (u : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)) → ℝ)
    (δu : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)) →
      EuclideanSpace ℝ (Fin K) → ℝ)
    (Dmu : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)) →
      EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K)) :
    IsWassersteinC1 u δu Dmu ↔ (HasWassersteinLinearDeriv u δu ∧
      Continuous (Function.uncurry δu) ∧
      (∀ m x, HasFDerivAt (δu m) (innerSL ℝ (Dmu m x)) x) ∧
      Continuous (Function.uncurry Dmu) ∧
      ∀ m₀, ∃ r > 0, ∃ C ≥ 0,
        ∀ m ∈ Metric.ball m₀ r, ∀ x, ‖Dmu m x‖ ≤ C * (1 + ‖x‖ ^ 2)) := Iff.rfl

/-- Wasserstein $C^2$ regularity predicate for a functional $u : \mathcal{P}_2(\mathbb{R}^K)
\to \mathbb{R}$ with derivatives $(\delta u, D_m u, \delta D_m u, D_x D_m u, D^2_{mm} u)$. -/
@[expose] def IsWassersteinC2 {K : ℕ}
    (u : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)) → ℝ)
    (δu : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)) →
      EuclideanSpace ℝ (Fin K) → ℝ)
    (Dmu : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)) →
      EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K))
    (d2δu : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)) →
      EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K) → Fin K → ℝ)
    (DxDmu : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)) →
      EuclideanSpace ℝ (Fin K) → Matrix (Fin K) (Fin K) ℝ)
    (D2mmu : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)) →
      EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K) →
      Matrix (Fin K) (Fin K) ℝ) : Prop :=
  IsWassersteinC1 u δu Dmu ∧
  (∀ m x, HasFDerivAt (Dmu m) (Matrix.toEuclideanLin (DxDmu m x)).toContinuousLinearMap x) ∧
  Continuous (Function.uncurry DxDmu) ∧
  (∀ m₀, ∃ r > 0, ∃ C ≥ 0, ∀ m ∈ Metric.ball m₀ r, ∀ x p q,
    |DxDmu m x p q| ≤ C * (1 + ‖x‖ ^ 2)) ∧
  (∀ (p : Fin K) x, HasWassersteinLinearDeriv (fun m ↦ Dmu m x p) (fun m y ↦ d2δu m x y p)) ∧
  Continuous (fun q : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)) ×
    EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K) ↦ d2δu q.1 q.2.1 q.2.2) ∧
  (∀ m x y p, HasFDerivAt (fun y' ↦ d2δu m x y' p)
    (innerSL ℝ (WithLp.toLp 2 (fun q ↦ D2mmu m x y p q))) y) ∧
  Continuous (fun q : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)) ×
    EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K) ↦ D2mmu q.1 q.2.1 q.2.2) ∧
  ∀ m₀, ∃ r > 0, ∃ C ≥ 0, ∀ m ∈ Metric.ball m₀ r, ∀ x y p q,
    |D2mmu m x y p q| ≤ C * (1 + ‖x‖ ^ 2 + ‖y‖ ^ 2)

/-- Unfolding formula for `IsWassersteinC2`. -/
lemma isWassersteinC2_def {K : ℕ}
    (u : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)) → ℝ)
    (δu : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)) →
      EuclideanSpace ℝ (Fin K) → ℝ)
    (Dmu : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)) →
      EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K))
    (d2δu : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)) →
      EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K) → Fin K → ℝ)
    (DxDmu : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)) →
      EuclideanSpace ℝ (Fin K) → Matrix (Fin K) (Fin K) ℝ)
    (D2mmu : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)) →
      EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K) →
      Matrix (Fin K) (Fin K) ℝ) :
    IsWassersteinC2 u δu Dmu d2δu DxDmu D2mmu =
      (IsWassersteinC1 u δu Dmu ∧
      (∀ m x, HasFDerivAt (Dmu m) (Matrix.toEuclideanLin (DxDmu m x)).toContinuousLinearMap x) ∧
      Continuous (Function.uncurry DxDmu) ∧
      (∀ m₀, ∃ r > 0, ∃ C ≥ 0, ∀ m ∈ Metric.ball m₀ r, ∀ x p q,
        |DxDmu m x p q| ≤ C * (1 + ‖x‖ ^ 2)) ∧
      (∀ (p : Fin K) x,
        HasWassersteinLinearDeriv (fun m ↦ Dmu m x p) (fun m y ↦ d2δu m x y p)) ∧
      Continuous (fun q : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)) ×
        EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K) ↦ d2δu q.1 q.2.1 q.2.2) ∧
      (∀ m x y p, HasFDerivAt (fun y' ↦ d2δu m x y' p)
        (innerSL ℝ (WithLp.toLp 2 (fun q ↦ D2mmu m x y p q))) y) ∧
      Continuous (fun q : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)) ×
        EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K) ↦ D2mmu q.1 q.2.1 q.2.2) ∧
      ∀ m₀, ∃ r > 0, ∃ C ≥ 0, ∀ m ∈ Metric.ball m₀ r, ∀ x y p q,
        |D2mmu m x y p q| ≤ C * (1 + ‖x‖ ^ 2 + ‖y‖ ^ 2)) := rfl

/-- Characterization of `IsWassersteinC2`. -/
@[simp, grind =]
lemma isWassersteinC2_iff {K : ℕ}
    (u : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)) → ℝ)
    (δu : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)) →
      EuclideanSpace ℝ (Fin K) → ℝ)
    (Dmu : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)) →
      EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K))
    (d2δu : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)) →
      EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K) → Fin K → ℝ)
    (DxDmu : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)) →
      EuclideanSpace ℝ (Fin K) → Matrix (Fin K) (Fin K) ℝ)
    (D2mmu : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)) →
      EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K) →
      Matrix (Fin K) (Fin K) ℝ) :
    IsWassersteinC2 u δu Dmu d2δu DxDmu D2mmu ↔
      (IsWassersteinC1 u δu Dmu ∧
      (∀ m x, HasFDerivAt (Dmu m) (Matrix.toEuclideanLin (DxDmu m x)).toContinuousLinearMap x) ∧
      Continuous (Function.uncurry DxDmu) ∧
      (∀ m₀, ∃ r > 0, ∃ C ≥ 0, ∀ m ∈ Metric.ball m₀ r, ∀ x p q,
        |DxDmu m x p q| ≤ C * (1 + ‖x‖ ^ 2)) ∧
      (∀ (p : Fin K) x,
        HasWassersteinLinearDeriv (fun m ↦ Dmu m x p) (fun m y ↦ d2δu m x y p)) ∧
      Continuous (fun q : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)) ×
        EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K) ↦ d2δu q.1 q.2.1 q.2.2) ∧
      (∀ m x y p, HasFDerivAt (fun y' ↦ d2δu m x y' p)
        (innerSL ℝ (WithLp.toLp 2 (fun q ↦ D2mmu m x y p q))) y) ∧
      Continuous (fun q : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)) ×
        EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K) ↦ D2mmu q.1 q.2.1 q.2.2) ∧
      ∀ m₀, ∃ r > 0, ∃ C ≥ 0, ∀ m ∈ Metric.ball m₀ r, ∀ x y p q,
        |D2mmu m x y p q| ≤ C * (1 + ‖x‖ ^ 2 + ‖y‖ ^ 2)) := Iff.rfl

/-- Entrywise expectation $\int M(x) \, dm(x)$ of a matrix-valued function. -/
@[expose] def expectMatrix {K : ℕ}
    (M : EuclideanSpace ℝ (Fin K) → Matrix (Fin K) (Fin K) ℝ)
    (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K))) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun p q ↦ ∫ x, M x p q ∂(m : Measure (EuclideanSpace ℝ (Fin K)))

/-- Unfolding formula for `expectMatrix`. -/
lemma expectMatrix_def {K : ℕ}
    (M : EuclideanSpace ℝ (Fin K) → Matrix (Fin K) (Fin K) ℝ)
    (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K))) :
    expectMatrix M m =
      Matrix.of fun p q ↦ ∫ x, M x p q ∂(m : Measure (EuclideanSpace ℝ (Fin K))) := rfl

/-- Entry formula for `expectMatrix`. -/
@[simp, grind =]
lemma expectMatrix_apply {K : ℕ}
    (M : EuclideanSpace ℝ (Fin K) → Matrix (Fin K) (Fin K) ℝ)
    (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K))) (p q : Fin K) :
    expectMatrix M m p q = ∫ x, M x p q ∂(m : Measure (EuclideanSpace ℝ (Fin K))) := rfl

/-- Entrywise double expectation $\int\int M(x, y) \, dm(y) \, dm(x)$ of a matrix-valued
function of two variables. -/
@[expose] def expectDoubleMatrix {K : ℕ}
    (M : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K) → Matrix (Fin K) (Fin K) ℝ)
    (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K))) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun p q ↦
    ∫ x, ∫ y, M x y p q ∂(m : Measure (EuclideanSpace ℝ (Fin K)))
      ∂(m : Measure (EuclideanSpace ℝ (Fin K)))

/-- Unfolding formula for `expectDoubleMatrix`. -/
lemma expectDoubleMatrix_def {K : ℕ}
    (M : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K) → Matrix (Fin K) (Fin K) ℝ)
    (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K))) :
    expectDoubleMatrix M m = Matrix.of fun p q ↦
      ∫ x, ∫ y, M x y p q ∂(m : Measure (EuclideanSpace ℝ (Fin K)))
        ∂(m : Measure (EuclideanSpace ℝ (Fin K))) := rfl

/-- Entry formula for `expectDoubleMatrix`. -/
@[simp, grind =]
lemma expectDoubleMatrix_apply {K : ℕ}
    (M : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K) → Matrix (Fin K) (Fin K) ℝ)
    (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K))) (p q : Fin K) :
    expectDoubleMatrix M m p q =
      ∫ x, ∫ y, M x y p q ∂(m : Measure (EuclideanSpace ℝ (Fin K)))
        ∂(m : Measure (EuclideanSpace ℝ (Fin K))) := rfl

private lemma integrable_quad_growth {K : ℕ} (m : P₂ K) {f : E K → ℝ}
    (hcont : Continuous f) {C : ℝ} (hbd : ∀ x, |f x| ≤ C * (1 + ‖x‖ ^ 2)) :
    Integrable f ((m : Prob K) : Meas K) := by
  have hmem : MemLp (id : E K → E K) 2 ((m : Prob K) : Meas K) := m.hasFiniteMoment.memLp_id
  have hsq : Integrable (fun x : E K ↦ ‖x‖ ^ 2) ((m : Prob K) : Meas K) := by
    simpa [Real.rpow_two] using hmem.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  refine ((integrable_const (1 : ℝ)).add hsq |>.const_mul C).mono'
    hcont.aestronglyMeasurable (.of_forall fun x ↦ ?_)
  simpa [Real.norm_eq_abs] using hbd x

private lemma hasWassersteinLinearDeriv_integral {K : ℕ} {φ : E K → ℝ}
    (hcont : Continuous φ) {C : ℝ} (hbd : ∀ x, |φ x| ≤ C * (1 + ‖x‖ ^ 2)) :
    HasWassersteinLinearDeriv
      (fun m : P₂ K ↦ ∫ x, φ x ∂((m : Prob K) : Meas K)) (fun _ x ↦ φ x) := by
  intro μ ν
  refine ⟨fun s _ ↦ ⟨integrable_quad_growth μ hcont hbd,
    integrable_quad_growth ν hcont hbd⟩, intervalIntegrable_const, ?_⟩
  simp

/-- Linear expectation functionals $\mu \mapsto \int \varphi \, d\mu$ are $C^2$ on
$\mathcal{P}_2(\mathbb{R}^K)$ whenever $\varphi \in C^2$ satisfies quadratic growth. -/
theorem isWassersteinC2_integral {K : ℕ} {φ : EuclideanSpace ℝ (Fin K) → ℝ}
    {grad : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K)}
    {hess : EuclideanSpace ℝ (Fin K) → Matrix (Fin K) (Fin K) ℝ}
    (hφ_grad : ∀ x, HasFDerivAt φ (innerSL ℝ (grad x)) x)
    (hgrad_hess : ∀ x, HasFDerivAt grad (Matrix.toEuclideanLin (hess x)).toContinuousLinearMap x)
    (hhess_cont : Continuous hess) {C : ℝ} (hC : 0 ≤ C)
    (hgrowth : ∀ x, |φ x| + ‖grad x‖ ≤ C * (1 + ‖x‖ ^ 2))
    (hhess_growth : ∀ x p q, |hess x p q| ≤ C * (1 + ‖x‖ ^ 2)) :
    IsWassersteinC2 (fun m : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)) ↦
        ∫ x, φ x ∂((m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K))) :
          Measure (EuclideanSpace ℝ (Fin K))))
      (fun _ x ↦ φ x) (fun _ x ↦ grad x) (fun _ _ _ _ ↦ 0) (fun _ x ↦ hess x)
      (fun _ _ _ ↦ 0) := by
  have hφ_cont : Continuous φ := continuous_iff_continuousAt.mpr fun x ↦ (hφ_grad x).continuousAt
  have hgrad_cont : Continuous grad :=
    continuous_iff_continuousAt.mpr fun x ↦ (hgrad_hess x).continuousAt
  have hφ_bd : ∀ x, |φ x| ≤ C * (1 + ‖x‖ ^ 2) := fun x ↦
    le_trans (le_add_of_nonneg_right (norm_nonneg _)) (hgrowth x)
  have hgrad_bd : ∀ x, ‖grad x‖ ≤ C * (1 + ‖x‖ ^ 2) := fun x ↦
    le_trans (le_add_of_nonneg_left (abs_nonneg _)) (hgrowth x)
  rw [isWassersteinC2_iff, isWassersteinC1_iff]
  refine ⟨⟨hasWassersteinLinearDeriv_integral hφ_cont hφ_bd,
    hφ_cont.comp continuous_snd, fun _ x ↦ hφ_grad x, hgrad_cont.comp continuous_snd,
    fun _ ↦ ⟨1, one_pos, C, hC, fun _ _ x ↦ hgrad_bd x⟩⟩,
    fun _ x ↦ hgrad_hess x, hhess_cont.comp continuous_snd,
    fun _ ↦ ⟨1, one_pos, C, hC, fun _ _ x p q ↦ hhess_growth x p q⟩,
    fun p x ↦ hasWassersteinLinearDeriv_const (grad x p), continuous_const,
    fun _ _ y _ ↦ ?_, continuous_const,
    fun _ ↦ ⟨1, one_pos, 0, le_rfl, fun _ _ _ _ _ _ ↦ by simp⟩⟩
  have h0 : WithLp.toLp 2 (fun _ : Fin K ↦ (0 : ℝ)) = 0 := by ext; rfl
  simp only [Matrix.zero_apply, h0, map_zero]
  exact hasFDerivAt_const _ y

private lemma continuous_wassersteinIntegral_of_lipschitz {K : ℕ} {φ : E K → ℝ}
    (hcont : Continuous φ) {M₁ : ℝ} (hM₁ : 0 ≤ M₁)
    (hlip : ∀ x y, |φ x - φ y| ≤ M₁ * ‖x - y‖)
    (hint : ∀ m : P₂ K, Integrable φ ((m : Prob K) : Meas K)) :
    Continuous (fun m : P₂ K ↦ ∫ x, φ x ∂((m : Prob K) : Meas K)) := by
  rw [Metric.continuous_iff]
  intro m ε hε
  refine ⟨ε / (M₁ + 1), div_pos hε (by positivity), fun ν hν ↦ ?_⟩
  rw [Real.dist_eq]
  have hbound : ∀ δ > 0,
      |∫ x, φ x ∂((ν : Prob K) : Meas K) - ∫ x, φ x ∂((m : Prob K) : Meas K)| ≤
        M₁ * (dist ν m + δ) := fun δ hδ ↦ by
    have hne := TauCeti.WassersteinSpace.wassersteinEDist_ne_top measurable_edist ν m
    obtain ⟨π, hπ, hπlt⟩ := TauCeti.wassersteinEDist_lt_iff.1
      (ENNReal.lt_add_right hne (ENNReal.ofReal_pos.2 hδ).ne')
    have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
    have hf1 : Integrable (fun z : E K × E K ↦ φ z.1) π :=
      hπ.measurePreserving_fst.integrable_comp_of_integrable (hint ν)
    have hf2 : Integrable (fun z : E K × E K ↦ φ z.2) π :=
      hπ.measurePreserving_snd.integrable_comp_of_integrable (hint m)
    have hmeas_norm : AEStronglyMeasurable (fun z : E K × E K ↦ ‖z.1 - z.2‖) π :=
      (continuous_norm.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable
    have hEq := eLpNorm_congr_eNorm_ae (p := 2) hmeas_norm measurable_edist.aestronglyMeasurable
      (.of_forall fun z : E K × E K ↦ by simp [eDist_eq_eNorm_sub])
    have hdist_lp2 : MemLp (fun z : E K × E K ↦ ‖z.1 - z.2‖) 2 π := by
      rw [memLp_iff, hEq]; exact lt_of_lt_of_le hπlt le_top
    have hcs : ∫ z : E K × E K, ‖z.1 - z.2‖ ∂π ≤ dist ν m + δ := by
      have hmul := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
        (μ := π) (f := fun z : E K × E K ↦ ‖z.1 - z.2‖) (g := fun _ ↦ (1 : ℝ))
        (.of_forall fun z ↦ norm_nonneg _) (.of_forall fun _ ↦ zero_le_one)
        (by simpa [ENNReal.ofReal_ofNat] using hdist_lp2)
        (by simpa [ENNReal.ofReal_ofNat] using memLp_const (1 : ℝ))
      simp only [mul_one, integral_const, probReal_univ, smul_eq_mul,
        Real.rpow_two, one_pow, Real.one_rpow] at hmul
      have hl2 : (∫ z : E K × E K, ‖z.1 - z.2‖ ^ 2 ∂π) ^ (1 / 2 : ℝ) ≤ dist ν m + δ := by
        have hr : (∫ z : E K × E K, ‖z.1 - z.2‖ ^ 2 ∂π) ^ (1 / 2 : ℝ) =
            (eLpNorm (fun z : E K × E K ↦ ‖z.1 - z.2‖) 2 π).toReal := by
          rw [hdist_lp2.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
            ENNReal.toReal_ofReal (by positivity)]
          simp
        rw [hr, hEq, TauCeti.WassersteinSpace.dist_def]
        have htop : TauCeti.wassersteinEDist 2 ((ν : Prob K) : Meas K) ((m : Prob K) : Meas K) +
            ENNReal.ofReal δ ≠ (∞ : ℝ≥0∞) := ENNReal.add_ne_top.2 ⟨hne, ENNReal.ofReal_ne_top⟩
        rw [← ENNReal.toReal_ofReal hδ.le, ← ENNReal.toReal_add hne ENNReal.ofReal_ne_top]
        exact ENNReal.toReal_mono htop hπlt.le
      exact hmul.trans hl2
    calc |∫ x, φ x ∂((ν : Prob K) : Meas K) - ∫ x, φ x ∂((m : Prob K) : Meas K)|
        = |∫ z : E K × E K, (φ z.1 - φ z.2) ∂π| := by
          rw [← hπ.integral_comp_fst hcont.aestronglyMeasurable,
            ← hπ.integral_comp_snd hcont.aestronglyMeasurable, ← integral_sub hf1 hf2]
      _ ≤ ∫ z : E K × E K, |φ z.1 - φ z.2| ∂π := abs_integral_le_integral_abs
      _ ≤ ∫ z : E K × E K, M₁ * ‖z.1 - z.2‖ ∂π :=
          integral_mono (hf1.sub hf2).abs (hdist_lp2.integrable one_le_two |>.const_mul M₁)
            fun z ↦ hlip z.1 z.2
      _ = M₁ * ∫ z : E K × E K, ‖z.1 - z.2‖ ∂π := integral_const_mul _ _
      _ ≤ M₁ * (dist ν m + δ) := mul_le_mul_of_nonneg_left hcs hM₁
  have hle : |∫ x, φ x ∂((ν : Prob K) : Meas K) - ∫ x, φ x ∂((m : Prob K) : Meas K)| ≤
      M₁ * dist ν m := by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    have h1 := hbound (δ / (M₁ + 1)) (div_pos hδ (by positivity))
    nlinarith [mul_le_mul_of_nonneg_left (show δ / (M₁ + 1) ≤ δ / (M₁ + 1) from le_rfl) hM₁,
      div_mul_cancel₀ δ (by positivity : M₁ + 1 ≠ 0)]
  calc |∫ x, φ x ∂((ν : Prob K) : Meas K) - ∫ x, φ x ∂((m : Prob K) : Meas K)|
      ≤ M₁ * dist ν m := hle
    _ < (M₁ + 1) * (ε / (M₁ + 1)) := by
        by_cases h0 : dist ν m = 0
        · rw [h0, mul_zero]; positivity
        · have hpos : 0 < dist ν m := lt_of_le_of_ne dist_nonneg (Ne.symm h0)
          calc M₁ * dist ν m < (M₁ + 1) * dist ν m := by nlinarith
            _ < (M₁ + 1) * (ε / (M₁ + 1)) := mul_lt_mul_of_pos_left hν (by positivity)
    _ = ε := mul_div_cancel₀ _ (by positivity)

/-- Nonlinear quadratic functionals $\mu \mapsto (\int \varphi \, d\mu)^2$ are $C^2$ on
$\mathcal{P}_2(\mathbb{R}^K)$ when $\varphi, \nabla\varphi, \nabla^2\varphi$ are continuous and
bounded. -/
theorem isWassersteinC2_sq_integral {K : ℕ} {φ : EuclideanSpace ℝ (Fin K) → ℝ}
    {grad : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K)}
    {hess : EuclideanSpace ℝ (Fin K) → Matrix (Fin K) (Fin K) ℝ}
    (hφ_grad : ∀ x, HasFDerivAt φ (innerSL ℝ (grad x)) x)
    (hgrad_hess : ∀ x, HasFDerivAt grad (Matrix.toEuclideanLin (hess x)).toContinuousLinearMap x)
    (hhess_cont : Continuous hess) {M₀ M₁ M₂ : ℝ}
    (hM₀ : ∀ x, |φ x| ≤ M₀) (hM₁ : ∀ x, ‖grad x‖ ≤ M₁)
    (hM₂ : ∀ x p q, |hess x p q| ≤ M₂) :
    IsWassersteinC2
      (fun m : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)) ↦
        (∫ x, φ x ∂((m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K))) :
          Measure (EuclideanSpace ℝ (Fin K)))) ^ 2)
      (fun m x ↦ 2 * (∫ z, φ z ∂((m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K))) :
          Measure (EuclideanSpace ℝ (Fin K)))) * φ x)
      (fun m x ↦ (2 * ∫ z, φ z ∂((m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K))) :
          Measure (EuclideanSpace ℝ (Fin K)))) • grad x)
      (fun _ x y p ↦ 2 * grad x p * φ y)
      (fun m x ↦ (2 * ∫ z, φ z ∂((m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K))) :
          Measure (EuclideanSpace ℝ (Fin K)))) • hess x)
      (fun _ x y ↦ Matrix.of fun p q ↦ 2 * grad x p * grad y q) := by
  let I : P₂ K → ℝ := fun m ↦ ∫ x, φ x ∂((m : Prob K) : Meas K)
  change IsWassersteinC2 (fun m ↦ I m ^ 2) (fun m x ↦ 2 * I m * φ x)
    (fun m x ↦ (2 * I m) • grad x) (fun _ x y p ↦ 2 * grad x p * φ y)
    (fun m x ↦ (2 * I m) • hess x) (fun _ x y ↦ Matrix.of fun p q ↦ 2 * grad x p * grad y q)
  rw [isWassersteinC2_iff, isWassersteinC1_iff]
  have hM₀_nn : 0 ≤ M₀ := (abs_nonneg _).trans (hM₀ 0)
  have hM₁_nn : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ 0)
  have h1_quad : ∀ x : E K, 1 ≤ 1 + ‖x‖ ^ 2 := fun x ↦ le_add_of_nonneg_right (sq_nonneg _)
  have hφ_cont : Continuous φ := continuous_iff_continuousAt.mpr fun x ↦ (hφ_grad x).continuousAt
  have hgrad_cont : Continuous grad :=
    continuous_iff_continuousAt.mpr fun x ↦ (hgrad_hess x).continuousAt
  have hφ_quad : ∀ x, |φ x| ≤ M₀ * (1 + ‖x‖ ^ 2) := fun x ↦
    (hM₀ x).trans (le_mul_of_one_le_right hM₀_nn (h1_quad x))
  have hint_φ : ∀ m : P₂ K, Integrable φ ((m : Prob K) : Meas K) :=
    fun m ↦ integrable_quad_growth m hφ_cont hφ_quad
  have hI_bd : ∀ m : P₂ K, |I m| ≤ M₀ := fun m ↦
    abs_integral_le_integral_abs.trans
      ((integral_mono (hint_φ m).abs (integrable_const M₀) hM₀).trans_eq (by simp))
  have hlip : ∀ x y, |φ x - φ y| ≤ M₁ * ‖x - y‖ := fun x y ↦ by
    simpa [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z _ ↦ (hφ_grad z).hasFDerivWithinAt)
      (fun z _ ↦ ContinuousLinearMap.opNorm_le_bound _ hM₁_nn fun w ↦ by
        simpa [Real.norm_eq_abs] using (abs_real_inner_le_norm (grad z) w).trans
          (mul_le_mul_of_nonneg_right (hM₁ z) (norm_nonneg w)))
      (mem_univ y) (mem_univ x)
  have hI_cont : Continuous I :=
    continuous_wassersteinIntegral_of_lipschitz hφ_cont hM₁_nn hlip hint_φ
  have hlin_sq : HasWassersteinLinearDeriv (fun m ↦ I m ^ 2) (fun m x ↦ 2 * I m * φ x) := by
    intro μ ν
    have heq : ∀ s : ℝ,
        (∫ x, 2 * I (wassersteinConvexComb s μ ν) * φ x ∂((ν : Prob K) : Meas K) -
          ∫ x, 2 * I (wassersteinConvexComb s μ ν) * φ x ∂((μ : Prob K) : Meas K)) =
        2 * I (wassersteinConvexComb s μ ν) * (I ν - I μ) := fun _ ↦ by
      rw [integral_const_mul, integral_const_mul, ← mul_sub]
    refine ⟨fun s _ ↦ ⟨(hint_φ μ).const_mul _, (hint_φ ν).const_mul _⟩, ?_, ?_⟩
    · simp_rw [heq]
      exact (((continuous_const.mul (hI_cont.comp (continuous_wassersteinConvexComb.comp
        (continuous_id.prodMk (continuous_const (y := (μ, ν))))))).mul
          continuous_const)).intervalIntegrable 0 1
    · simp_rw [heq]
      have hcongr : ∫ s in (0 : ℝ)..1, 2 * I (wassersteinConvexComb s μ ν) * (I ν - I μ) =
          ∫ s in (0 : ℝ)..1, 2 * ((1 - s) * I μ + s * I ν) * (I ν - I μ) :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [Set.uIcc_of_le zero_le_one] at hs
          dsimp only [I]; rw [integral_wassersteinConvexComb hs (hint_φ μ) (hint_φ ν)]
      rw [hcongr]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
        (f := fun s : ℝ ↦ ((1 - s) * I μ + s * I ν) ^ 2)
        (f' := fun s : ℝ ↦ 2 * ((1 - s) * I μ + s * I ν) * (I ν - I μ))
        (fun s _ ↦ ((((hasDerivAt_id s).const_sub 1 |>.mul_const (I μ)).add
          ((hasDerivAt_id s).mul_const (I ν))).pow 2).congr_deriv (by dsimp; ring))
        ((by continuity : Continuous
          (fun s : ℝ ↦ 2 * ((1 - s) * I μ + s * I ν) * (I ν - I μ))).intervalIntegrable 0 1)
      linarith
  have hcoord : ∀ (v : E K) (p : Fin K), |v p| ≤ ‖v‖ := fun v p ↦ by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v p
  refine ⟨⟨hlin_sq,
    ((continuous_const.mul (hI_cont.comp continuous_fst)).mul (hφ_cont.comp continuous_snd)),
    fun m x ↦ by rw [map_smul]; exact (hφ_grad x).const_smul (2 * I m),
    (continuous_const.mul (hI_cont.comp continuous_fst)).smul (hgrad_cont.comp continuous_snd),
    fun _ ↦ ⟨1, one_pos, 2 * M₀ * M₁, by positivity, fun m _ x ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2)]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (hI_bd m) zero_le_two) (hM₁ x)
        (norm_nonneg _) (by positivity)).trans
        (le_mul_of_one_le_right (by positivity) (h1_quad x))⟩⟩,
    fun m x ↦ ((hgrad_hess x).const_smul (2 * I m)).congr_fderiv (by ext v p; simp),
    (continuous_const.mul (hI_cont.comp continuous_fst)).smul (hhess_cont.comp continuous_snd),
    fun _ ↦ ⟨1, one_pos, 2 * M₀ * max 0 M₂, by positivity, fun m _ x p q ↦ by
      simp only [Matrix.smul_apply, smul_eq_mul, abs_mul,
        abs_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2)]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (hI_bd m) zero_le_two)
        ((hM₂ x p q).trans (le_max_right 0 M₂)) (abs_nonneg _) (by positivity)).trans
        (le_mul_of_one_le_right (by positivity) (h1_quad x))⟩,
    fun p x ↦ ((hasWassersteinLinearDeriv_integral hφ_cont hφ_quad).const_mul
      (2 * grad x p)).congr (fun m ↦ by dsimp [I]; ring) (fun _ _ ↦ rfl),
    continuous_pi fun p ↦ (continuous_const.mul (((EuclideanSpace.proj p).continuous.comp
      (hgrad_cont.comp (continuous_fst.comp continuous_snd))))).mul
      (hφ_cont.comp (continuous_snd.comp continuous_snd)),
    fun _ x y p ↦ by
      have hlp : WithLp.toLp 2 (fun q : Fin K ↦ 2 * grad x p * grad y q) =
          (2 * grad x p) • grad y := by ext q; simp [mul_assoc]
      simp only [Matrix.of_apply, hlp, map_smul]; exact (hφ_grad y).const_smul (2 * grad x p),
    continuous_matrix fun p q ↦ (continuous_const.mul (((EuclideanSpace.proj p).continuous.comp
      (hgrad_cont.comp (continuous_fst.comp continuous_snd))))).mul
      (((EuclideanSpace.proj q).continuous.comp
        (hgrad_cont.comp (continuous_snd.comp continuous_snd)))),
    fun _ ↦ ⟨1, one_pos, 2 * M₁ ^ 2, by positivity, fun _ _ x y p q ↦ by
      simp only [Matrix.of_apply, abs_mul, abs_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2)]
      have hp : |grad x p| ≤ M₁ := (hcoord (grad x) p).trans (hM₁ x)
      have hq : |grad y q| ≤ M₁ := (hcoord (grad y) q).trans (hM₁ y)
      calc 2 * |grad x p| * |grad y q| ≤ 2 * M₁ * M₁ :=
            mul_le_mul (mul_le_mul_of_nonneg_left hp zero_le_two) hq (abs_nonneg _) (by positivity)
        _ = 2 * M₁ ^ 2 := by ring
        _ ≤ 2 * M₁ ^ 2 * (1 + ‖x‖ ^ 2 + ‖y‖ ^ 2) :=
            le_mul_of_one_le_right (by positivity) (by linarith [sq_nonneg ‖x‖, sq_nonneg ‖y‖])⟩⟩

/-- Concrete nonlinear $C^2$ witness $m \mapsto (\int \sin(x_0) \, dm)^2$ on
$\mathcal{P}_2(\mathbb{R}^K)$ for $0 < K$, having nonzero second Wasserstein derivative
$D^2_{mm} u(m, 0, 0)_{0, 0} = 2$. -/
theorem isWassersteinC2_sq_integral_sin {K : ℕ} (hK : 0 < K) :
    IsWassersteinC2
      (fun m : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)) ↦
        (∫ x, Real.sin (x ⟨0, hK⟩)
          ∂((m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K))) :
            Measure (EuclideanSpace ℝ (Fin K)))) ^ 2)
      (fun m x ↦ 2 * (∫ z, Real.sin (z ⟨0, hK⟩)
          ∂((m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K))) :
            Measure (EuclideanSpace ℝ (Fin K)))) * Real.sin (x ⟨0, hK⟩))
      (fun m x ↦ (2 * ∫ z, Real.sin (z ⟨0, hK⟩)
          ∂((m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K))) :
            Measure (EuclideanSpace ℝ (Fin K)))) •
        (Real.cos (x ⟨0, hK⟩) • basisVec K ⟨0, hK⟩))
      (fun _ x y p ↦ 2 * (Real.cos (x ⟨0, hK⟩) • basisVec K ⟨0, hK⟩) p *
        Real.sin (y ⟨0, hK⟩))
      (fun m x ↦ (2 * ∫ z, Real.sin (z ⟨0, hK⟩)
          ∂((m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K))) :
            Measure (EuclideanSpace ℝ (Fin K)))) •
        Matrix.of fun p q ↦ if p = ⟨0, hK⟩ ∧ q = ⟨0, hK⟩ then -Real.sin (x ⟨0, hK⟩) else 0)
      (fun _ x y ↦ Matrix.of fun p q ↦
        if p = ⟨0, hK⟩ ∧ q = ⟨0, hK⟩ then
          2 * Real.cos (x ⟨0, hK⟩) * Real.cos (y ⟨0, hK⟩)
        else 0) := by
  let i₀ : Fin K := ⟨0, hK⟩
  have hproj : ∀ x : E K, HasFDerivAt (fun z : E K ↦ z i₀) (innerSL ℝ (basisVec K i₀)) x := by
    intro x
    have heq : (fun z : E K ↦ z i₀) = (innerSL ℝ (basisVec K i₀)) := by
      ext z; simp [innerSL_apply_apply, PiLp.inner_apply, basisVec_apply]
    rw [heq]; exact (innerSL ℝ (basisVec K i₀)).hasFDerivAt
  have hφ_grad : ∀ x : E K, HasFDerivAt (fun z : E K ↦ Real.sin (z i₀))
      (innerSL ℝ (Real.cos (x i₀) • basisVec K i₀)) x := fun x ↦ by
    rw [map_smul]; exact (Real.hasDerivAt_sin (x i₀)).comp_hasFDerivAt x (hproj x)
  have hgrad_hess : ∀ x : E K, HasFDerivAt (fun z : E K ↦ Real.cos (z i₀) • basisVec K i₀)
      (Matrix.toEuclideanLin (Matrix.of fun p q : Fin K ↦
        if p = i₀ ∧ q = i₀ then -Real.sin (x i₀) else 0)).toContinuousLinearMap x := fun x ↦ by
    refine (((Real.hasDerivAt_cos (x i₀)).comp_hasFDerivAt x (hproj x)).smul_const
      (basisVec K i₀)).congr_fderiv ?_
    ext w p
    simp only [ContinuousLinearMap.smulRight_apply, smul_apply,
      innerSL_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Matrix.of_apply, basisVec_apply, PiLp.smul_apply, smul_eq_mul]
    by_cases hp : p = i₀
    · subst hp; simp
    · simp [hp]
  have hhess_cont : Continuous (fun x : E K ↦ Matrix.of fun p q : Fin K ↦
      if p = i₀ ∧ q = i₀ then -Real.sin (x i₀) else 0) :=
    continuous_matrix fun p q ↦ by
      simp only [Matrix.of_apply]; split_ifs
      · exact (Real.continuous_sin.comp (EuclideanSpace.proj i₀).continuous).neg
      · exact continuous_const
  have hmain := isWassersteinC2_sq_integral hφ_grad hgrad_hess hhess_cont
    (M₀ := 1) (M₁ := 1) (M₂ := 1) (fun _ ↦ Real.abs_sin_le_one _)
    (fun x ↦ by
      rw [norm_smul, Real.norm_eq_abs, show ‖basisVec K i₀‖ = 1 by
        rw [EuclideanSpace.norm_eq]; simp [basisVec_apply]]
      simpa using Real.abs_cos_le_one (x i₀))
    (fun x _ _ ↦ by
      simp only [Matrix.of_apply]; split_ifs
      · simpa using Real.abs_sin_le_one (x i₀)
      · simp)
  dsimp only [i₀] at hmain
  convert hmain using 1
  ext _ x y p q; simp only [Matrix.of_apply, PiLp.smul_apply, smul_eq_mul, basisVec_apply]
  by_cases hp : p = ⟨0, hK⟩ <;> by_cases hq : q = ⟨0, hK⟩ <;> simp [hp, hq, mul_assoc]

/-- Coordinatewise expectation $V([m]) = \int V(x) \, dm(x) \in \mathbb{R}^K$ of a vector field
$V : \mathbb{R}^K \to \mathbb{R}^K$. -/
@[expose] def expectVec {K : ℕ}
    (V : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K))
    (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K))) :
    EuclideanSpace ℝ (Fin K) :=
  WithLp.toLp 2 (fun i ↦ ∫ x, V x i ∂(m : Measure (EuclideanSpace ℝ (Fin K))))

/-- Unfolding formula for `expectVec`. -/
lemma expectVec_def {K : ℕ}
    (V : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K))
    (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K))) :
    expectVec V m =
      WithLp.toLp 2 (fun i ↦ ∫ x, V x i ∂(m : Measure (EuclideanSpace ℝ (Fin K)))) := rfl

/-- Coordinate evaluation of `expectVec`. -/
@[simp, grind =]
lemma expectVec_apply {K : ℕ}
    (V : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K))
    (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K))) (i : Fin K) :
    expectVec V m i = ∫ x, V x i ∂(m : Measure (EuclideanSpace ℝ (Fin K))) := rfl

private lemma inner_expectVec_right {K : ℕ} {V : E K → E K} {m : Prob K}
    (hV : ∀ i, Integrable (fun x ↦ V x i) (m : Meas K)) (v : E K) :
    ⟪v, expectVec V m⟫_ℝ = ∫ x, ⟪v, V x⟫_ℝ ∂(m : Meas K) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, expectVec_apply]
  simp_rw [← integral_mul_const]
  have hsum : ∀ s : Finset (Fin K),
      ∑ i ∈ s, ∫ x, V x i * v i ∂(m : Meas K) =
        ∫ x, ∑ i ∈ s, V x i * v i ∂(m : Meas K) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
        simp_rw [Finset.sum_insert hi]
        have h_int : Integrable (fun x ↦ ∑ j ∈ s, V x j * v j) (m : Meas K) := by
          clear ih hi i
          induction s using Finset.induction_on with
          | empty => exact integrable_zero _ _ _
          | insert j s' hj ih' =>
              simp_rw [Finset.sum_insert hj]
              exact ((hV j).mul_const (v j)).add ih'
        rw [ih, integral_add ((hV i).mul_const (v i)) h_int]
  exact hsum Finset.univ

private lemma dist_wassersteinConvexComb_left_le {K : ℕ} (s : ℝ) (μ ν : P₂ K) :
    dist (wassersteinConvexComb s μ ν) μ ≤ dist ν μ := by
  let t := max 0 (min 1 s)
  have ht : t ∈ Set.Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have heq : wassersteinConvexComb s μ ν = wassersteinConvexComb t μ ν := by
    apply TauCeti.WassersteinSpace.ext; apply ProbabilityMeasure.toMeasure_injective
    rw [wassersteinConvexComb_toMeasure, wassersteinConvexComb_toMeasure_of_mem_Icc ht]
  rw [heq]
  exact le_of_sq_le_sq ((dist_wassersteinConvexComb_left_sq_le ht μ ν).trans
    (mul_le_of_le_one_left (sq_nonneg _) ht.2)) dist_nonneg

private lemma dist_shiftWasserstein_le {K : ℕ} (w : E K) (m : P₂ K) :
    dist (shiftWasserstein w m) m ≤ ‖w‖ := by
  let μ : Meas K := ((m : Prob K) : Meas K)
  have : IsProbabilityMeasure μ := (m : Prob K).prop
  have hed : TauCeti.wassersteinEDist 2 ((shiftWasserstein w m : Prob K) : Meas K) μ ≤
      ENNReal.ofReal ‖w‖ := by
    rw [coe_shiftWasserstein, TauCeti.wassersteinEDist_comm measurable_edist,
      toMeasure_shiftMeasure]
    refine (TauCeti.wassersteinEDist_map_le measurable_edist
      (continuous_add_const w).measurable.aemeasurable 2).trans ?_
    have hconst : eLpNorm (fun _ : E K ↦ ENNReal.ofReal ‖w‖) 2 μ = ENNReal.ofReal ‖w‖ := by
      rw [eLpNorm_const _ two_ne_zero (IsProbabilityMeasure.ne_zero μ)]; simp
    have hmeas : AEStronglyMeasurable (fun x : E K ↦ edist x (x + w)) μ :=
      (continuous_edist.comp (continuous_id.prodMk (continuous_add_const w))).aestronglyMeasurable
    refine (eLpNorm_mono_eNorm hmeas fun x ↦ ?_).trans_eq hconst
    simp [eDist_eq_eNorm_sub, ← ofReal_norm]
  rw [TauCeti.WassersteinSpace.dist_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hed).trans_eq
    (ENNReal.toReal_ofReal (norm_nonneg w))

private lemma one_add_norm_add_smul_sq_le {K : ℕ} (x v : E K) {t : ℝ} (ht : |t| ≤ 1) :
    1 + ‖x + t • v‖ ^ 2 ≤ (2 + 2 * ‖v‖ ^ 2) * (1 + ‖x‖ ^ 2) := by
  have h1 : ‖x + t • v‖ ≤ ‖x‖ + ‖v‖ :=
    (norm_add_le x (t • v)).trans <| by
      rw [norm_smul, Real.norm_eq_abs]
      linarith [mul_le_of_le_one_left (norm_nonneg v) ht]
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) h1 2, sq_nonneg (‖x‖ - ‖v‖), sq_nonneg ‖v‖]

private lemma sub_eq_intervalIntegral_grad {K : ℕ} {g : E K → ℝ} {G : E K → E K}
    (hg : ∀ z, HasFDerivAt g (innerSL ℝ (G z)) z) (hG_cont : Continuous G)
    (x w : E K) (h : ℝ) :
    g (x + h • w) - g x = h * ∫ θ in (0 : ℝ)..1, ⟪w, G (x + (θ * h) • w)⟫_ℝ := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (f := fun θ : ℝ ↦ g (x + (θ * h) • w))
    (f' := fun θ : ℝ ↦ h * ⟪w, G (x + (θ * h) • w)⟫_ℝ)
    (fun θ _ ↦ by
      have hd1 : HasDerivAt (fun t : ℝ ↦ x + (t * h) • w) (h • w) θ := by
        simpa [one_mul] using (((hasDerivAt_id θ).mul_const h).smul_const w).const_add x
      refine ((hg (x + (θ * h) • w)).comp_hasDerivAt θ hd1).congr_deriv ?_
      simp [innerSL_apply_apply, real_inner_comm])
    ((continuous_const.mul (continuous_const.inner (hG_cont.comp (continuous_const.add
      ((continuous_id.mul continuous_const).smul continuous_const))))).intervalIntegrable 0 1)
  rw [← intervalIntegral.integral_const_mul, hftc]; simp

private lemma sum_euclidean_apply' {ι : Type*} {K : ℕ} (s : Finset ι)
    (f : ι → E K) (k : Fin K) : (∑ i ∈ s, f i) k = ∑ i ∈ s, f i k :=
  map_sum (EuclideanSpace.proj k) f s

private lemma integrable_Dmu_coord {K : ℕ} {u : P₂ K → ℝ} {δu : P₂ K → E K → ℝ}
    {Dmu : P₂ K → E K → E K} (hu : IsWassersteinC1 u δu Dmu) (μ ν : P₂ K) (i : Fin K) :
    Integrable (fun x ↦ Dmu μ x i) ((ν : Prob K) : Meas K) := by
  obtain ⟨r, hr, C, _, hbd⟩ := hu.2.2.2.2 μ
  refine integrable_quad_growth ν
    ((EuclideanSpace.proj i).continuous.comp (hu.2.2.2.1.comp
      (continuous_const.prodMk continuous_id))) (C := C) fun x ↦ ?_
  have hcoord : ‖Dmu μ x i‖ ≤ ‖Dmu μ x‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (Dmu μ x) i
  exact hcoord.trans (hbd μ (Metric.mem_ball_self hr) x)

private lemma tendsto_firstOrder_inner_cont {K : ℕ}
    {G : P₂ K → E K → E K} (hG_cont : Continuous (Function.uncurry G))
    (m : P₂ K) (w : E K) :
    Continuous (fun p : ((P₂ K × ℝ) × ℝ) × E K ↦ ∫ θ in (0 : ℝ)..1,
      ⟪w, G (wassersteinConvexComb p.1.2 m p.1.1.1) (p.2 + (θ * p.1.1.2) • w)⟫_ℝ) := by
  have hp1 : Continuous (fun q : (((P₂ K × ℝ) × ℝ) × E K) × ℝ ↦ q.1.1.1.1) :=
    continuous_fst.comp (continuous_fst.comp (continuous_fst.comp continuous_fst))
  have hp2 : Continuous (fun q : (((P₂ K × ℝ) × ℝ) × E K) × ℝ ↦ q.1.1.1.2) :=
    continuous_snd.comp (continuous_fst.comp (continuous_fst.comp continuous_fst))
  have hs : Continuous (fun q : (((P₂ K × ℝ) × ℝ) × E K) × ℝ ↦ q.1.1.2) :=
    continuous_snd.comp (continuous_fst.comp continuous_fst)
  have hx : Continuous (fun q : (((P₂ K × ℝ) × ℝ) × E K) × ℝ ↦ q.1.2) :=
    continuous_snd.comp continuous_fst
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun p : ((P₂ K × ℝ) × ℝ) × E K ↦ fun θ : ℝ ↦
      ⟪w, G (wassersteinConvexComb p.1.2 m p.1.1.1) (p.2 + (θ * p.1.1.2) • w)⟫_ℝ)
    (continuous_const.inner (hG_cont.comp
      ((continuous_wassersteinConvexComb.comp
          (hs.prodMk ((continuous_const (y := m)).prodMk hp1))).prodMk
        (hx.add ((continuous_snd.mul hp2).smul continuous_const))))) 0 1

private lemma tendsto_firstOrder_mid_cont {K : ℕ}
    {G : P₂ K → E K → E K} (hG_cont : Continuous (Function.uncurry G))
    (m : P₂ K) {r C : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ μ ∈ Metric.ball m r, ∀ x, ‖G μ x‖ ≤ C * (1 + ‖x‖ ^ 2)) (w : E K)
    (U : Set (P₂ K × ℝ)) (hU : U ⊆ Metric.ball m r ×ˢ Metric.closedBall (0 : ℝ) 1) :
    Continuous (fun qs : U × ℝ ↦
      ∫ x, (∫ θ in (0 : ℝ)..1,
        ⟪w, G (wassersteinConvexComb qs.2 m qs.1.1.1) (x + (θ * qs.1.1.2) • w)⟫_ℝ)
      ∂((m : Prob K) : Meas K)) := by
  have hg₁ := tendsto_firstOrder_inner_cont hG_cont m w
  have hg₁_pair : Continuous (fun p : (U × ℝ) × E K ↦
      ∫ θ in (0 : ℝ)..1,
        ⟪w, G (wassersteinConvexComb p.1.2 m p.1.1.1.1) (p.2 + (θ * p.1.1.1.2) • w)⟫_ℝ) :=
    hg₁.comp (((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk
      (continuous_snd.comp continuous_fst)).prodMk continuous_snd)
  have hB_int : Integrable (fun x : E K ↦
      (‖w‖ * C * (2 + 2 * ‖w‖ ^ 2)) * (1 + ‖x‖ ^ 2)) ((m : Prob K) : Meas K) :=
    integrable_quad_growth m (continuous_const.mul (continuous_const.add
      (continuous_norm.pow 2))) fun x ↦ by
      rw [abs_of_nonneg (by positivity : 0 ≤ (‖w‖ * C * (2 + 2 * ‖w‖ ^ 2)) * (1 + ‖x‖ ^ 2))]
  exact MeasureTheory.continuous_of_dominated
    (fun qs ↦ (hg₁_pair.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (fun qs ↦ .of_forall fun x ↦ by
      have hmem := hU qs.1.2
      have hq1 : dist qs.1.1.1 m < r := hmem.1
      have hq2 : |qs.1.1.2| ≤ 1 := by simpa [Real.dist_eq] using hmem.2
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (0 : ℝ)) (b := 1) (C := (‖w‖ * C * (2 + 2 * ‖w‖ ^ 2)) * (1 + ‖x‖ ^ 2))
        (f := fun θ ↦ ⟪w, G (wassersteinConvexComb qs.2 m qs.1.1.1)
          (x + (θ * qs.1.1.2) • w)⟫_ℝ) fun θ hθ ↦ by
          rw [Set.uIoc_of_le zero_le_one] at hθ
          have ht : |θ * qs.1.1.2| ≤ 1 := by
            rw [abs_mul, abs_of_pos hθ.1]; nlinarith [hθ.2, abs_nonneg qs.1.1.2]
          have hball : wassersteinConvexComb qs.2 m qs.1.1.1 ∈ Metric.ball m r :=
            Metric.mem_ball.2 ((dist_wassersteinConvexComb_left_le _ _ _).trans_lt hq1)
          rw [Real.norm_eq_abs]
          calc |⟪w, G (wassersteinConvexComb qs.2 m qs.1.1.1) (x + (θ * qs.1.1.2) • w)⟫_ℝ|
              ≤ ‖w‖ * ‖G (wassersteinConvexComb qs.2 m qs.1.1.1)
                  (x + (θ * qs.1.1.2) • w)‖ := abs_real_inner_le_norm _ _
            _ ≤ ‖w‖ * (C * (1 + ‖x + (θ * qs.1.1.2) • w‖ ^ 2)) :=
                mul_le_mul_of_nonneg_left (hbd _ hball _) (norm_nonneg w)
            _ ≤ ‖w‖ * (C * ((2 + 2 * ‖w‖ ^ 2) * (1 + ‖x‖ ^ 2))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                  (one_add_norm_add_smul_sq_le x w ht) hC) (norm_nonneg w)
            _ = (‖w‖ * C * (2 + 2 * ‖w‖ ^ 2)) * (1 + ‖x‖ ^ 2) := by ring
      rw [sub_zero, abs_one, mul_one] at hnorm
      exact hnorm)
    hB_int (.of_forall fun x ↦ hg₁_pair.comp (continuous_id.prodMk continuous_const))

private lemma tendsto_firstOrder_at_zero {K : ℕ}
    {G : P₂ K → E K → E K} (m : P₂ K) (w : E K)
    (hG_int : ∀ i, Integrable (fun x ↦ G m x i) ((m : Prob K) : Meas K)) :
    (∫ s in (0 : ℝ)..1, ∫ x,
      (∫ θ in (0 : ℝ)..1, ⟪w, G (wassersteinConvexComb s m m) (x + (θ * (0 : ℝ)) • w)⟫_ℝ)
      ∂((m : Prob K) : Meas K)) = ⟪w, expectVec (G m) (m : Prob K)⟫_ℝ := by
  have hinner : (fun s : ℝ ↦ ∫ x,
      (∫ θ in (0 : ℝ)..1, ⟪w, G (wassersteinConvexComb s m m) (x + (θ * (0 : ℝ)) • w)⟫_ℝ)
      ∂((m : Prob K) : Meas K)) = fun _ ↦ ⟪w, expectVec (G m) (m : Prob K)⟫_ℝ :=
    funext fun s ↦ by
      have hx : (fun x : E K ↦ ∫ θ in (0 : ℝ)..1,
          ⟪w, G (wassersteinConvexComb s m m) (x + (θ * (0 : ℝ)) • w)⟫_ℝ) =
          fun x ↦ ⟪w, G m x⟫_ℝ :=
        funext fun x ↦ by
          have hθx : (fun θ : ℝ ↦
              ⟪w, G (wassersteinConvexComb s m m) (x + (θ * (0 : ℝ)) • w)⟫_ℝ) =
              fun _ ↦ ⟪w, G m x⟫_ℝ :=
            funext fun θ ↦ by rw [wassersteinConvexComb_self, mul_zero, zero_smul, add_zero]
          rw [hθx, intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul]
      rw [hx, inner_expectVec_right hG_int w]
  rw [hinner, intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul]

private lemma tendsto_firstOrder_outer_contOn {K : ℕ}
    {G : P₂ K → E K → E K} (hG_cont : Continuous (Function.uncurry G))
    (m : P₂ K) {r C : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ μ ∈ Metric.ball m r, ∀ x, ‖G μ x‖ ≤ C * (1 + ‖x‖ ^ 2)) (w : E K) :
    ContinuousOn (fun p : P₂ K × ℝ ↦ ∫ s in (0 : ℝ)..1, ∫ x,
      (∫ θ in (0 : ℝ)..1, ⟪w, G (wassersteinConvexComb s m p.1) (x + (θ * p.2) • w)⟫_ℝ)
      ∂((m : Prob K) : Meas K)) (Metric.ball m r ×ˢ Metric.closedBall (0 : ℝ) 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (tendsto_firstOrder_mid_cont hG_cont m hC hbd w _ Subset.rfl) 0 1

private lemma tendsto_firstOrder_core {K : ℕ} {ι : Type*} {l : Filter ι}
    {G : P₂ K → E K → E K} (hG_cont : Continuous (Function.uncurry G))
    (hG_growth : ∀ m₀, ∃ r > 0, ∃ C ≥ 0, ∀ μ ∈ Metric.ball m₀ r, ∀ x,
      ‖G μ x‖ ≤ C * (1 + ‖x‖ ^ 2))
    (m : P₂ K) {ν : ι → P₂ K} (hν : Tendsto ν l (𝓝 m))
    {η : ι → ℝ} (hη : Tendsto η l (𝓝 0)) (w : E K) :
    Tendsto (fun idx ↦ ∫ s in (0 : ℝ)..1, ∫ x,
      (∫ θ in (0 : ℝ)..1,
        ⟪w, G (wassersteinConvexComb s m (ν idx)) (x + (θ * η idx) • w)⟫_ℝ)
      ∂((m : Prob K) : Meas K)) l (𝓝 ⟪w, expectVec (G m) (m : Prob K)⟫_ℝ) := by
  obtain ⟨r, hr, C, hC, hbd⟩ := hG_growth m
  have hG_int : ∀ i, Integrable (fun x ↦ G m x i) ((m : Prob K) : Meas K) := fun i ↦
    integrable_quad_growth m
      ((EuclideanSpace.proj i).continuous.comp (hG_cont.comp
        (continuous_const.prodMk continuous_id)))
      fun x ↦ by
        have hcoord : ‖G m x i‖ ≤ ‖G m x‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (G m x) i
        exact hcoord.trans (hbd m (Metric.mem_ball_self hr) x)
  have hU_nhds : Metric.ball m r ×ˢ Metric.closedBall (0 : ℝ) 1 ∈ 𝓝 (m, (0 : ℝ)) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod (Metric.ball_mem_nhds m hr) (Metric.closedBall_mem_nhds 0 one_pos)
  have hcomp :=
    ((tendsto_firstOrder_outer_contOn hG_cont m hC hbd w).continuousAt hU_nhds).tendsto.comp
      (hν.prodMk_nhds hη)
  dsimp only at hcomp
  rw [← tendsto_firstOrder_at_zero m w hG_int]
  exact hcomp

/-- Pushforward directional derivative along constant shifts (`BEZ_verification_sep1.tex` L458):
for $u \in \mathcal{C}^1(\mathcal{P}_2(\mathbb{R}^K))$,
$\left.\frac{d}{dh}\right|_{h=0} u((\mathrm{Id} + h v)_\# m) = \langle v, D_m u(m, [m]) \rangle$.
-/
theorem hasDerivAt_shiftWasserstein_of_isWassersteinC1 {K : ℕ}
    {u : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)) → ℝ}
    {δu : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)) →
      EuclideanSpace ℝ (Fin K) → ℝ}
    {Dmu : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)) →
      EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K)}
    (hu : IsWassersteinC1 u δu Dmu)
    (m : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)))
    (v : EuclideanSpace ℝ (Fin K)) :
    HasDerivAt (fun h : ℝ ↦ u (shiftWasserstein (h • v) m))
      ⟪v, expectVec (Dmu m) (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K)))⟫_ℝ 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hshift0 : shiftWasserstein ((0 : ℝ) • v) m = m := by
    apply TauCeti.WassersteinSpace.ext; simp
  have hν_nhds : Tendsto (fun h : ℝ ↦ shiftWasserstein (h • v) m) (𝓝 0) (𝓝 m) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg)
      (fun h ↦ (dist_shiftWasserstein_le (h • v) m).trans_eq
        (by rw [norm_smul, Real.norm_eq_abs])) ?_
    simpa using (continuous_abs.tendsto (0 : ℝ)).mul_const ‖v‖
  have hν : Tendsto (fun h : ℝ ↦ shiftWasserstein (h • v) m) (𝓝[≠] 0) (𝓝 m) :=
    hν_nhds.mono_left nhdsWithin_le_nhds
  have hη : Tendsto (fun h : ℝ ↦ h) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  obtain ⟨r, hr, C, hC, hbd⟩ := hu.2.2.2.2 m
  refine (tendsto_firstOrder_core hu.2.2.2.1 hu.2.2.2.2 m hν hη v).congr' ?_
  filter_upwards [self_mem_nhdsWithin, hν.eventually (Metric.ball_mem_nhds m hr),
    hη.eventually (Metric.closedBall_mem_nhds 0 one_pos)] with h hh_ne hball hh1
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hh_ne
  simp only [zero_add, hshift0, smul_eq_mul]
  have hh_abs : |h| ≤ 1 := by simpa [Real.dist_eq] using hh1
  rw [(hu.1 m (shiftWasserstein (h • v) m)).2.2]
  have hcongr : ∫ s in (0 : ℝ)..1,
      (∫ x, δu (wassersteinConvexComb s m (shiftWasserstein (h • v) m)) x
          ∂((shiftWasserstein (h • v) m : Prob K) : Meas K) -
        ∫ x, δu (wassersteinConvexComb s m (shiftWasserstein (h • v) m)) x
          ∂((m : Prob K) : Meas K)) =
      ∫ s in (0 : ℝ)..1, h * ∫ x,
        (∫ θ in (0 : ℝ)..1,
          ⟪v, Dmu (wassersteinConvexComb s m (shiftWasserstein (h • v) m))
            (x + (θ * h) • v)⟫_ℝ) ∂((m : Prob K) : Meas K) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [Set.uIcc_of_le zero_le_one] at hs
      let μ_s := wassersteinConvexComb s m (shiftWasserstein (h • v) m)
      have hδ_cont : Continuous (δu μ_s) :=
        hu.2.1.comp (continuous_const.prodMk continuous_id)
      have hD_cont : Continuous (Dmu μ_s) :=
        hu.2.2.2.1.comp (continuous_const.prodMk continuous_id)
      rw [coe_shiftWasserstein, integral_shiftMeasure (m : Prob K) (h • v)
        hδ_cont.aestronglyMeasurable]
      have hf_m := hu.1.integrable_left m (shiftWasserstein (h • v) m) hs
      have hμ_ball : μ_s ∈ Metric.ball m r :=
        Metric.mem_ball.2 ((dist_wassersteinConvexComb_left_le s m _).trans_lt hball)
      let g : E K → ℝ := fun x ↦ ∫ θ in (0 : ℝ)..1, ⟪v, Dmu μ_s (x + (θ * h) • v)⟫_ℝ
      have hg_cont : Continuous g :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (continuous_const.inner (hD_cont.comp (continuous_fst.add
            ((continuous_snd.mul continuous_const).smul continuous_const)))) 0 1
      have hg_int : Integrable g ((m : Prob K) : Meas K) :=
        integrable_quad_growth m hg_cont (C := ‖v‖ * C * (2 + 2 * ‖v‖ ^ 2)) fun x ↦ by
          have hle := intervalIntegral.norm_integral_le_of_norm_le_const
            (a := (0 : ℝ)) (b := 1) (C := ‖v‖ * C * (2 + 2 * ‖v‖ ^ 2) * (1 + ‖x‖ ^ 2))
            fun θ hθ ↦ by
              rw [Set.uIoc_of_le zero_le_one] at hθ
              have ht : |θ * h| ≤ 1 := by
                rw [abs_mul, abs_of_pos hθ.1]; nlinarith [hθ.2, abs_nonneg h]
              rw [Real.norm_eq_abs]
              calc |⟪v, Dmu μ_s (x + (θ * h) • v)⟫_ℝ|
                  ≤ ‖v‖ * ‖Dmu μ_s (x + (θ * h) • v)‖ := abs_real_inner_le_norm _ _
                _ ≤ ‖v‖ * (C * (1 + ‖x + (θ * h) • v‖ ^ 2)) :=
                    mul_le_mul_of_nonneg_left (hbd _ hμ_ball _) (norm_nonneg v)
                _ ≤ ‖v‖ * (C * ((2 + 2 * ‖v‖ ^ 2) * (1 + ‖x‖ ^ 2))) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                      (one_add_norm_add_smul_sq_le x v ht) hC) (norm_nonneg v)
                _ = ‖v‖ * C * (2 + 2 * ‖v‖ ^ 2) * (1 + ‖x‖ ^ 2) := by ring
          rw [sub_zero, abs_one, mul_one] at hle
          exact hle
      have hrew : (fun x : E K ↦ δu μ_s (x + h • v)) = fun x ↦ δu μ_s x + h * g x :=
        funext fun x ↦ eq_add_of_sub_eq'
          (sub_eq_intervalIntegral_grad (hu.2.2.1 μ_s) hD_cont x v h)
      rw [hrew, integral_add hf_m (hg_int.const_mul h), integral_const_mul, add_sub_cancel_left]
  rw [hcongr, intervalIntegral.integral_const_mul, inv_mul_cancel_left₀ hh_ne]

/-- Shift-equivariance directional identity $\langle \mathbf{1}, D_m u(m, [m]) \rangle = 1$
(`BEZ_verification_sep1.tex` L555–556). -/
theorem inner_onesVec_expectVec_Dmu_eq_one_of_shift {K : ℕ}
    {u : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)) → ℝ}
    {δu : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)) →
      EuclideanSpace ℝ (Fin K) → ℝ}
    {Dmu : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)) →
      EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K)}
    (hu : IsWassersteinC1 u δu Dmu)
    (m : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)))
    (hshift : ∀ h : ℝ, u (shiftWasserstein (h • onesVec K) m) = u m + h) :
    ⟪onesVec K, expectVec (Dmu m) (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K)))⟫_ℝ = 1 := by
  have hd1 := hasDerivAt_shiftWasserstein_of_isWassersteinC1 hu m (onesVec K)
  have hd2 : HasDerivAt (fun h : ℝ ↦ u (shiftWasserstein (h • onesVec K) m)) 1 0 := by
    simp_rw [hshift]; simpa using (hasDerivAt_id (0 : ℝ)).const_add (u m)
  exact hd1.unique hd2

/-- Coordinate-sum form $\sum_{i=1}^K D_m u(m, [m])_i = 1$ of
`inner_onesVec_expectVec_Dmu_eq_one_of_shift` (`BEZ_verification_sep1.tex` L555–556). -/
theorem sum_expectVec_Dmu_eq_one_of_shift {K : ℕ}
    {u : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)) → ℝ}
    {δu : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)) →
      EuclideanSpace ℝ (Fin K) → ℝ}
    {Dmu : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)) →
      EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K)}
    (hu : IsWassersteinC1 u δu Dmu)
    (m : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)))
    (hshift : ∀ h : ℝ, u (shiftWasserstein (h • onesVec K) m) = u m + h) :
    ∑ i : Fin K,
      expectVec (Dmu m) (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K))) i = 1 := by
  have h := inner_onesVec_expectVec_Dmu_eq_one_of_shift hu m hshift
  simpa [PiLp.inner_apply] using h

/-- Positive-signal adversary mean-shift vector
$\mathcal{V}_{a, i} = \sum_{j : i \in j} \frac{a(j)}{\hat{a}(i)} e_{j^c} \in \mathbb{R}^K$
(`BEZ_verification_sep1.tex` L472). -/
@[expose] def advMeanShiftPos {K : ℕ} (a : AdvDist K) (i : Fin K) : EuclideanSpace ℝ (Fin K) :=
  ∑ j ∈ Finset.univ.filter (fun j : Finset (Fin K) ↦ i ∈ j),
    (a.1 j / hatAdv a (i, true)) • subsetVec K jᶜ

/-- Unfolding formula for `advMeanShiftPos`. -/
lemma advMeanShiftPos_def {K : ℕ} (a : AdvDist K) (i : Fin K) :
    advMeanShiftPos a i =
      ∑ j ∈ Finset.univ.filter (fun j : Finset (Fin K) ↦ i ∈ j),
        (a.1 j / hatAdv a (i, true)) • subsetVec K jᶜ := rfl

/-- Coordinate evaluation of `advMeanShiftPos`. -/
@[simp, grind =]
lemma advMeanShiftPos_apply {K : ℕ} (a : AdvDist K) (i k : Fin K) :
    advMeanShiftPos a i k =
      ∑ j ∈ Finset.univ.filter (fun j : Finset (Fin K) ↦ i ∈ j),
        (a.1 j / hatAdv a (i, true)) * subsetVec K jᶜ k := by
  rw [advMeanShiftPos_def, sum_euclidean_apply']; simp

/-- Negative-signal adversary mean-shift vector
$\mathcal{V}_{a, -i} = \sum_{j : i \notin j} \frac{a(j)}{\hat{a}(-i)} e_j \in \mathbb{R}^K$
(`BEZ_verification_sep1.tex` L472). -/
@[expose] def advMeanShiftNeg {K : ℕ} (a : AdvDist K) (i : Fin K) : EuclideanSpace ℝ (Fin K) :=
  ∑ j ∈ Finset.univ.filter (fun j : Finset (Fin K) ↦ i ∉ j),
    (a.1 j / hatAdv a (i, false)) • subsetVec K j

/-- Unfolding formula for `advMeanShiftNeg`. -/
lemma advMeanShiftNeg_def {K : ℕ} (a : AdvDist K) (i : Fin K) :
    advMeanShiftNeg a i =
      ∑ j ∈ Finset.univ.filter (fun j : Finset (Fin K) ↦ i ∉ j),
        (a.1 j / hatAdv a (i, false)) • subsetVec K j := rfl

/-- Coordinate evaluation of `advMeanShiftNeg`. -/
@[simp, grind =]
lemma advMeanShiftNeg_apply {K : ℕ} (a : AdvDist K) (i k : Fin K) :
    advMeanShiftNeg a i k =
      ∑ j ∈ Finset.univ.filter (fun j : Finset (Fin K) ↦ i ∉ j),
        (a.1 j / hatAdv a (i, false)) * subsetVec K j k := by
  rw [advMeanShiftNeg_def, sum_euclidean_apply']; simp

/-- Weighted positive-signal mean-shift identity $\hat{a}(i) \mathcal{V}_{a, i} =
\sum_{j : i \in j} a(j) e_{j^c}$ when $0 < \hat{a}(i)$. -/
lemma hatAdv_smul_advMeanShiftPos {K : ℕ} (a : AdvDist K) (i : Fin K)
    (hy : 0 < hatAdv a (i, true)) :
    hatAdv a (i, true) • advMeanShiftPos a i =
      ∑ j ∈ Finset.univ.filter (fun j : Finset (Fin K) ↦ i ∈ j),
        a.1 j • subsetVec K jᶜ := by
  rw [advMeanShiftPos_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_smul, mul_div_cancel₀ _ hy.ne']

/-- Weighted negative-signal mean-shift identity $\hat{a}(-i) \mathcal{V}_{a, -i} =
\sum_{j : i \notin j} a(j) e_j$ when $0 < \hat{a}(-i)$. -/
lemma hatAdv_smul_advMeanShiftNeg {K : ℕ} (a : AdvDist K) (i : Fin K)
    (hy : 0 < hatAdv a (i, false)) :
    hatAdv a (i, false) • advMeanShiftNeg a i =
      ∑ j ∈ Finset.univ.filter (fun j : Finset (Fin K) ↦ i ∉ j),
        a.1 j • subsetVec K j := by
  rw [advMeanShiftNeg_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_smul, mul_div_cancel₀ _ hy.ne']

private lemma sum_weights_sigSet {K : ℕ} {a : AdvDist K} {y : Signal K} (hy : 0 < hatAdv a y) :
    ∑ j ∈ Finset.univ.filter (fun j : Finset (Fin K) ↦ signalOf y.1 j = y),
      a.1 j / hatAdv a y = 1 := by
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, ← hatAdv_def, mul_inv_cancel₀ hy.ne']

private lemma expectVec_id_updateBelief_signal {K : ℕ} (m : P₂ K) (a : AdvDist K)
    {y : Signal K} (hy : 0 < hatAdv a y) :
    expectVec id (updateBelief (m : Prob K) a y) - expectVec id (m : Prob K) =
      ∑ j ∈ Finset.univ.filter (fun j : Finset (Fin K) ↦ signalOf y.1 j = y),
        (a.1 j / hatAdv a y) • stepVec y.1 j := by
  ext k
  have hk_int : Integrable (fun x : E K ↦ x k) ((m : Prob K) : Meas K) :=
    integrable_quad_growth m (EuclideanSpace.proj k).continuous (C := 1) fun x ↦ by
      have h1 : |x k| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x k
      nlinarith [sq_nonneg (‖x‖ - 1)]
  simp only [PiLp.sub_apply, expectVec_apply, id_eq]
  rw [integral_updateBelief_of_pos (m : Prob K) hy fun j _ ↦ by
    rw [toMeasure_shiftMeasure]
    exact (integrable_map_measure (EuclideanSpace.proj k).continuous.aestronglyMeasurable
      (continuous_add_const _).measurable.aemeasurable).2
      (hk_int.add (integrable_const (stepVec y.1 j k)))]
  have hsum : ∑ j ∈ Finset.univ.filter (fun j ↦ signalOf y.1 j = y),
      (a.1 j / hatAdv a y) * ∫ x, x k ∂(shiftMeasure (m : Prob K) (stepVec y.1 j) : Meas K) =
      (∫ x, x k ∂((m : Prob K) : Meas K)) +
        ∑ j ∈ Finset.univ.filter (fun j ↦ signalOf y.1 j = y),
          (a.1 j / hatAdv a y) * stepVec y.1 j k := by
    calc _ = ∑ j ∈ Finset.univ.filter (fun j ↦ signalOf y.1 j = y),
          (a.1 j / hatAdv a y) * ((∫ x, x k ∂((m : Prob K) : Meas K)) + stepVec y.1 j k) :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [integral_shiftMeasure (f := fun x : E K ↦ x k) (m : Prob K) (stepVec y.1 j)
              (EuclideanSpace.proj k).continuous.aestronglyMeasurable]
            simp only [PiLp.add_apply]
            rw [integral_add hk_int (integrable_const _), integral_const]; simp
      _ = _ := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_weights_sigSet hy,
            one_mul]
  rw [hsum, add_sub_cancel_left, sum_euclidean_apply']; simp

/-- Conditional expectation shift under positive signal $Y = i$ (`BEZ_verification_sep1.tex`
Remark L475–477): $\mathbb{E}[X' \mid Y = i] - \mathbb{E}[X] = -\mathcal{V}_{a, i}$. -/
theorem expectVec_id_updateBelief_pos {K : ℕ}
    (m : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)))
    (a : AdvDist K) (i : Fin K) (hy : 0 < hatAdv a (i, true)) :
    expectVec id (updateBelief (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K))) a (i, true)) -
        expectVec id (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K))) =
      -advMeanShiftPos a i := by
  rw [expectVec_id_updateBelief_signal m a hy, advMeanShiftPos_def, ← Finset.sum_neg_distrib]
  have hfil : Finset.univ.filter (fun j : Finset (Fin K) ↦ signalOf i j = (i, true)) =
      Finset.univ.filter (fun j : Finset (Fin K) ↦ i ∈ j) := by ext j; simp [signalOf_def]
  rw [hfil]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  rw [stepVec_of_mem hj, smul_neg]

/-- Conditional expectation shift under negative signal $Y = -i$ (`BEZ_verification_sep1.tex`
Remark L475–477): $\mathbb{E}[X' \mid Y = -i] - \mathbb{E}[X] = \mathcal{V}_{a, -i}$. -/
theorem expectVec_id_updateBelief_neg {K : ℕ}
    (m : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)))
    (a : AdvDist K) (i : Fin K) (hy : 0 < hatAdv a (i, false)) :
    expectVec id (updateBelief (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K))) a (i, false)) -
        expectVec id (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K))) =
      advMeanShiftNeg a i := by
  rw [expectVec_id_updateBelief_signal m a hy, advMeanShiftNeg_def]
  have hfil : Finset.univ.filter (fun j : Finset (Fin K) ↦ signalOf i j = (i, false)) =
      Finset.univ.filter (fun j : Finset (Fin K) ↦ i ∉ j) := by ext j; simp [signalOf_def]
  rw [hfil]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  rw [stepVec_of_not_mem hj]

private lemma tendsto_inv_sqrt_nat :
    Tendsto (fun T : ℕ ↦ (Real.sqrt (T : ℝ))⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

private lemma diff_integral_rescaledUpdate_eq {K T : ℕ} (hT : 0 < T) (m : P₂ K)
    {a : AdvDist K} {y : Signal K} (hy : 0 < hatAdv a y)
    {g : E K → ℝ} {G : E K → E K} (hg : ∀ z, HasFDerivAt g (innerSL ℝ (G z)) z)
    (hG_cont : Continuous G) {C : ℝ} (hC : 0 ≤ C)
    (hG_bd : ∀ x, ‖G x‖ ≤ C * (1 + ‖x‖ ^ 2))
    (hg_m : Integrable g ((m : Prob K) : Meas K))
    (hg_up : Integrable g ((rescaledUpdateW m a y T : Prob K) : Meas K)) :
    ∫ x, g x ∂((rescaledUpdateW m a y T : Prob K) : Meas K) -
        ∫ x, g x ∂((m : Prob K) : Meas K) =
      (Real.sqrt T)⁻¹ * ∑ j ∈ Finset.univ.filter (fun j : Finset (Fin K) ↦ signalOf y.1 j = y),
        (a.1 j / hatAdv a y) * ∫ x,
          (∫ θ in (0 : ℝ)..1, ⟪stepVec y.1 j, G (x + (θ * (Real.sqrt T)⁻¹) • stepVec y.1 j)⟫_ℝ)
          ∂((m : Prob K) : Meas K) := by
  have hg_cont : Continuous g := continuous_iff_continuousAt.mpr fun x ↦ (hg x).continuousAt
  have hh_le : |(Real.sqrt (T : ℝ))⁻¹| ≤ 1 := by
    rw [abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    exact inv_le_one_of_one_le₀ (Real.le_sqrt_of_sq_le (by exact_mod_cast hT))
  rw [coe_rescaledUpdateW] at hg_up ⊢
  rw [integral_rescaledUpdate_of_pos hT (m : Prob K) hy hg_cont hg_up]
  have h1 : ∫ x, g x ∂((m : Prob K) : Meas K) =
      ∑ j ∈ Finset.univ.filter (fun j : Finset (Fin K) ↦ signalOf y.1 j = y),
        (a.1 j / hatAdv a y) * ∫ x, g x ∂((m : Prob K) : Meas K) := by
    rw [← Finset.sum_mul, sum_weights_sigSet hy, one_mul]
  conv_lhs => rhs; rw [h1]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let w := stepVec y.1 j
  let h := (Real.sqrt (T : ℝ))⁻¹
  let ψ : E K → ℝ := fun x ↦ ∫ θ in (0 : ℝ)..1, ⟪w, G (x + (θ * h) • w)⟫_ℝ
  have hψ_cont : Continuous ψ :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (continuous_const.inner (hG_cont.comp (continuous_fst.add
        ((continuous_snd.mul continuous_const).smul continuous_const)))) 0 1
  have hψ_int : Integrable ψ ((m : Prob K) : Meas K) :=
    integrable_quad_growth m hψ_cont (C := ‖w‖ * C * (2 + 2 * ‖w‖ ^ 2)) fun x ↦ by
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (0 : ℝ)) (b := 1) (C := ‖w‖ * C * (2 + 2 * ‖w‖ ^ 2) * (1 + ‖x‖ ^ 2)) fun θ hθ ↦ by
          rw [Set.uIoc_of_le zero_le_one] at hθ
          have ht : |θ * h| ≤ 1 := by
            rw [abs_mul, abs_of_pos hθ.1]; nlinarith [hθ.2, abs_nonneg h]
          rw [Real.norm_eq_abs]
          calc |⟪w, G (x + (θ * h) • w)⟫_ℝ|
              ≤ ‖w‖ * ‖G (x + (θ * h) • w)‖ := abs_real_inner_le_norm _ _
            _ ≤ ‖w‖ * (C * (1 + ‖x + (θ * h) • w‖ ^ 2)) :=
                mul_le_mul_of_nonneg_left (hG_bd _) (norm_nonneg w)
            _ ≤ ‖w‖ * (C * ((2 + 2 * ‖w‖ ^ 2) * (1 + ‖x‖ ^ 2))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                  (one_add_norm_add_smul_sq_le x w ht) hC) (norm_nonneg w)
            _ = ‖w‖ * C * (2 + 2 * ‖w‖ ^ 2) * (1 + ‖x‖ ^ 2) := by ring
      rw [sub_zero, abs_one, mul_one] at hle
      exact hle
  have hrew : (fun x : E K ↦ g (x + h • w)) = fun x ↦ g x + h * ψ x :=
    funext fun x ↦ eq_add_of_sub_eq' (sub_eq_intervalIntegral_grad hg hG_cont x w h)
  rw [hrew, integral_add hg_m (hψ_int.const_mul h), integral_const_mul]
  ring

private lemma tendsto_firstOrder_signal {K : ℕ}
    {u : P₂ K → ℝ} {δu : P₂ K → E K → ℝ} {Dmu : P₂ K → E K → E K}
    (hu : IsWassersteinC1 u δu Dmu) (m : P₂ K) (a : AdvDist K)
    {y : Signal K} (hy : 0 < hatAdv a y) :
    Tendsto (fun T : ℕ ↦ Real.sqrt T * (u (rescaledUpdateW m a y T) - u m)) atTop
      (𝓝 ⟪∑ j ∈ Finset.univ.filter (fun j : Finset (Fin K) ↦ signalOf y.1 j = y),
        (a.1 j / hatAdv a y) • stepVec y.1 j, expectVec (Dmu m) (m : Prob K)⟫_ℝ) := by
  let S := Finset.univ.filter (fun j : Finset (Fin K) ↦ signalOf y.1 j = y)
  have hν := tendsto_rescaledUpdateW m hy
  obtain ⟨r, hr, C, hC, hbd⟩ := hu.2.2.2.2 m
  have hlim : Tendsto (fun T : ℕ ↦ ∑ j ∈ S, (a.1 j / hatAdv a y) *
      ∫ s in (0 : ℝ)..1, ∫ x,
        (∫ θ in (0 : ℝ)..1,
          ⟪stepVec y.1 j, Dmu (wassersteinConvexComb s m (rescaledUpdateW m a y T))
            (x + (θ * (Real.sqrt T)⁻¹) • stepVec y.1 j)⟫_ℝ)
        ∂((m : Prob K) : Meas K)) atTop
      (𝓝 (∑ j ∈ S, (a.1 j / hatAdv a y) *
        ⟪stepVec y.1 j, expectVec (Dmu m) (m : Prob K)⟫_ℝ)) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
        simp_rw [Finset.sum_insert hj]
        exact ((tendsto_firstOrder_core hu.2.2.2.1 hu.2.2.2.2 m hν tendsto_inv_sqrt_nat
          (stepVec y.1 j)).const_mul _).add ih
  have hinner : (∑ j ∈ S, (a.1 j / hatAdv a y) *
      ⟪stepVec y.1 j, expectVec (Dmu m) (m : Prob K)⟫_ℝ) =
      ⟪∑ j ∈ S, (a.1 j / hatAdv a y) • stepVec y.1 j, expectVec (Dmu m) (m : Prob K)⟫_ℝ := by
    rw [sum_inner]; refine Finset.sum_congr rfl fun j _ ↦ (real_inner_smul_left _ _ _).symm
  rw [← hinner]
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1, hν.eventually (Metric.ball_mem_nhds m hr)]
    with T hT hball
  have hsqrt_ne : Real.sqrt (T : ℝ) ≠ 0 :=
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hT)).ne'
  rw [(hu.1 m (rescaledUpdateW m a y T)).2.2]
  have hstep : ∀ (j : Finset (Fin K)) (s : ℝ),
      Continuous (fun x : E K ↦ ∫ θ in (0 : ℝ)..1,
        ⟪stepVec y.1 j, Dmu (wassersteinConvexComb s m (rescaledUpdateW m a y T))
          (x + (θ * (Real.sqrt T)⁻¹) • stepVec y.1 j)⟫_ℝ) := fun j s ↦
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (continuous_const.inner (hu.2.2.2.1.comp (continuous_const.prodMk
        (continuous_fst.add ((continuous_snd.mul continuous_const).smul continuous_const))))) 0 1
  have hint_j : ∀ j ∈ S, IntervalIntegrable (fun s : ℝ ↦ (a.1 j / hatAdv a y) * ∫ x,
      (∫ θ in (0 : ℝ)..1,
        ⟪stepVec y.1 j, Dmu (wassersteinConvexComb s m (rescaledUpdateW m a y T))
          (x + (θ * (Real.sqrt T)⁻¹) • stepVec y.1 j)⟫_ℝ)
      ∂((m : Prob K) : Meas K)) volume 0 1 := fun j _ ↦ by
    let w := stepVec y.1 j
    let c₀ : ℝ := ‖w‖ * C * (2 + 2 * ‖w‖ ^ 2)
    have hB_int : Integrable (fun x : E K ↦ c₀ * (1 + ‖x‖ ^ 2)) ((m : Prob K) : Meas K) :=
      integrable_quad_growth m (continuous_const.mul (continuous_const.add
        (continuous_norm.pow 2))) fun x ↦ by
        rw [abs_of_nonneg (by positivity : 0 ≤ c₀ * (1 + ‖x‖ ^ 2))]
    have hh_le : |(Real.sqrt (T : ℝ))⁻¹| ≤ 1 := by
      rw [abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      exact inv_le_one_of_one_le₀ (Real.le_sqrt_of_sq_le (by exact_mod_cast hT))
    set μ₁ : P₂ K := rescaledUpdateW m a y T
    have hc_s : Continuous (fun s : ℝ ↦ ∫ x,
        (∫ θ in (0 : ℝ)..1,
          ⟪w, Dmu (wassersteinConvexComb s m μ₁) (x + (θ * (Real.sqrt T)⁻¹) • w)⟫_ℝ)
        ∂((m : Prob K) : Meas K)) :=
      MeasureTheory.continuous_of_dominated (fun s ↦ (hstep j s).aestronglyMeasurable)
        (fun s ↦ .of_forall fun x ↦ by
          have hμ : wassersteinConvexComb s m μ₁ ∈ Metric.ball m r :=
            Metric.mem_ball.2 ((dist_wassersteinConvexComb_left_le s m _).trans_lt hball)
          have hle := intervalIntegral.norm_integral_le_of_norm_le_const
            (a := (0 : ℝ)) (b := 1) (C := c₀ * (1 + ‖x‖ ^ 2)) fun θ hθ ↦ by
              rw [Set.uIoc_of_le zero_le_one] at hθ
              have ht : |θ * (Real.sqrt T)⁻¹| ≤ 1 := by
                rw [abs_mul, abs_of_pos hθ.1]; nlinarith [hθ.2, abs_nonneg (Real.sqrt (T : ℝ))⁻¹]
              rw [Real.norm_eq_abs]
              calc |⟪w, Dmu (wassersteinConvexComb s m μ₁) (x + (θ * (Real.sqrt T)⁻¹) • w)⟫_ℝ|
                  ≤ ‖w‖ * ‖Dmu (wassersteinConvexComb s m μ₁)
                      (x + (θ * (Real.sqrt T)⁻¹) • w)‖ := abs_real_inner_le_norm _ _
                _ ≤ ‖w‖ * (C * (1 + ‖x + (θ * (Real.sqrt T)⁻¹) • w‖ ^ 2)) :=
                    mul_le_mul_of_nonneg_left (hbd _ hμ _) (norm_nonneg w)
                _ ≤ ‖w‖ * (C * ((2 + 2 * ‖w‖ ^ 2) * (1 + ‖x‖ ^ 2))) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                      (one_add_norm_add_smul_sq_le x w ht) hC) (norm_nonneg w)
                _ = c₀ * (1 + ‖x‖ ^ 2) := by dsimp [c₀]; ring
          rw [Real.norm_eq_abs]
          simpa using hle)
        hB_int (.of_forall fun x ↦
          intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            (f := fun s θ ↦
              ⟪w, Dmu (wassersteinConvexComb s m μ₁) (x + (θ * (Real.sqrt T)⁻¹) • w)⟫_ℝ)
            (continuous_const.inner (hu.2.2.2.1.comp
              ((continuous_wassersteinConvexComb.comp
                  (continuous_fst.prodMk (continuous_const (y := (m, μ₁))))).prodMk
                (continuous_const.add
                  ((continuous_snd.mul continuous_const).smul continuous_const)))))
            0 1)
    exact (continuous_const.mul hc_s).intervalIntegrable 0 1
  have hcongr : ∫ s in (0 : ℝ)..1,
      (∫ x, δu (wassersteinConvexComb s m (rescaledUpdateW m a y T)) x
          ∂((rescaledUpdateW m a y T : Prob K) : Meas K) -
        ∫ x, δu (wassersteinConvexComb s m (rescaledUpdateW m a y T)) x
          ∂((m : Prob K) : Meas K)) =
      (Real.sqrt T)⁻¹ * ∫ s in (0 : ℝ)..1, ∑ j ∈ S, (a.1 j / hatAdv a y) * ∫ x,
        (∫ θ in (0 : ℝ)..1,
          ⟪stepVec y.1 j, Dmu (wassersteinConvexComb s m (rescaledUpdateW m a y T))
            (x + (θ * (Real.sqrt T)⁻¹) • stepVec y.1 j)⟫_ℝ)
        ∂((m : Prob K) : Meas K) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hs
    have hμ : wassersteinConvexComb s m (rescaledUpdateW m a y T) ∈ Metric.ball m r :=
      Metric.mem_ball.2 ((dist_wassersteinConvexComb_left_le s m _).trans_lt hball)
    exact diff_integral_rescaledUpdate_eq hT m hy
      (hu.2.2.1 _) (hu.2.2.2.1.comp (continuous_const.prodMk continuous_id)) hC (hbd _ hμ)
      (hu.1.integrable_left m _ hs) (hu.1.integrable_right m _ hs)
  have hsum_int : ∀ (s₀ : Finset (Finset (Fin K))),
      (∀ j ∈ s₀, IntervalIntegrable (fun s : ℝ ↦ (a.1 j / hatAdv a y) * ∫ x,
        (∫ θ in (0 : ℝ)..1,
          ⟪stepVec y.1 j, Dmu (wassersteinConvexComb s m (rescaledUpdateW m a y T))
            (x + (θ * (Real.sqrt T)⁻¹) • stepVec y.1 j)⟫_ℝ)
        ∂((m : Prob K) : Meas K)) volume 0 1) →
      (∫ s in (0 : ℝ)..1, ∑ j ∈ s₀, (a.1 j / hatAdv a y) * ∫ x,
        (∫ θ in (0 : ℝ)..1,
          ⟪stepVec y.1 j, Dmu (wassersteinConvexComb s m (rescaledUpdateW m a y T))
            (x + (θ * (Real.sqrt T)⁻¹) • stepVec y.1 j)⟫_ℝ)
        ∂((m : Prob K) : Meas K)) =
      ∑ j ∈ s₀, ∫ s in (0 : ℝ)..1, (a.1 j / hatAdv a y) * ∫ x,
        (∫ θ in (0 : ℝ)..1,
          ⟪stepVec y.1 j, Dmu (wassersteinConvexComb s m (rescaledUpdateW m a y T))
            (x + (θ * (Real.sqrt T)⁻¹) • stepVec y.1 j)⟫_ℝ)
        ∂((m : Prob K) : Meas K) := by
    intro s₀
    induction s₀ using Finset.induction_on with
    | empty => intro _; simp
    | @insert j s hj ih =>
        intro hs₀
        have hj' := hs₀ j (Finset.mem_insert_self j s)
        have hs' : ∀ k ∈ s, IntervalIntegrable (fun x_1 : ℝ ↦ (a.1 k / hatAdv a y) * ∫ x,
            (∫ θ in (0 : ℝ)..1,
              ⟪stepVec y.1 k, Dmu (wassersteinConvexComb x_1 m (rescaledUpdateW m a y T))
                (x + (θ * (Real.sqrt T)⁻¹) • stepVec y.1 k)⟫_ℝ)
            ∂((m : Prob K) : Meas K)) volume 0 1 :=
          fun k hk ↦ hs₀ k (Finset.mem_insert_of_mem hk)
        have hsum_s : IntervalIntegrable (fun x_1 : ℝ ↦ ∑ k ∈ s, (a.1 k / hatAdv a y) * ∫ x,
            (∫ θ in (0 : ℝ)..1,
              ⟪stepVec y.1 k, Dmu (wassersteinConvexComb x_1 m (rescaledUpdateW m a y T))
                (x + (θ * (Real.sqrt T)⁻¹) • stepVec y.1 k)⟫_ℝ)
            ∂((m : Prob K) : Meas K)) volume 0 1 := by
          clear ih hs₀ hj' j hj
          induction s using Finset.induction_on with
          | empty => simp
          | insert k s' hk ih' =>
              simp_rw [Finset.sum_insert hk]
              exact (hs' k (Finset.mem_insert_self k s')).add
                (ih' fun k₀ hk₀ ↦ hs' k₀ (Finset.mem_insert_of_mem hk₀))
        simp_rw [Finset.sum_insert hj]
        rw [intervalIntegral.integral_add hj' hsum_s, ih hs']
  rw [hcongr, ← mul_assoc, mul_inv_cancel₀ hsqrt_ne, one_mul, hsum_int S hint_j]
  exact Finset.sum_congr rfl fun j _ ↦ (intervalIntegral.integral_const_mul _ _).symm

/-- Proposition 3.1 (positive signal): first-order Wasserstein expansion
$\lim_{T \to \infty} \sqrt{T}(u(A^{a, m}_{i, \sqrt{T}}) - u(m)) =
-\langle \mathcal{V}_{a, i}, D_m u(m, [m]) \rangle$ when $0 < \hat{a}(i)$. -/
theorem tendsto_firstOrder_pos {K : ℕ}
    {u : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)) → ℝ}
    {δu : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)) →
      EuclideanSpace ℝ (Fin K) → ℝ}
    {Dmu : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)) →
      EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K)}
    (hu : IsWassersteinC1 u δu Dmu)
    (m : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)))
    (a : AdvDist K) (i : Fin K) (hy : 0 < hatAdv a (i, true)) :
    Tendsto (fun T : ℕ ↦ Real.sqrt T * (u (rescaledUpdateW m a (i, true) T) - u m)) atTop
      (𝓝 (-⟪advMeanShiftPos a i,
        expectVec (Dmu m) (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K)))⟫_ℝ)) := by
  have heq : (∑ j ∈ Finset.univ.filter (fun j : Finset (Fin K) ↦ signalOf i j = (i, true)),
      (a.1 j / hatAdv a (i, true)) • stepVec i j) = -advMeanShiftPos a i := by
    rw [advMeanShiftPos_def, ← Finset.sum_neg_distrib,
      show Finset.univ.filter (fun j : Finset (Fin K) ↦ signalOf i j = (i, true)) =
        Finset.univ.filter (fun j : Finset (Fin K) ↦ i ∈ j) from by ext j; simp [signalOf_def]]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rw [stepVec_of_mem hj, smul_neg]
  rw [← inner_neg_left, ← heq]
  exact tendsto_firstOrder_signal hu m a hy

/-- Proposition 3.1 (negative signal): first-order Wasserstein expansion
$\lim_{T \to \infty} \sqrt{T}(u(A^{a, m}_{-i, \sqrt{T}}) - u(m)) =
\langle \mathcal{V}_{a, -i}, D_m u(m, [m]) \rangle$ when $0 < \hat{a}(-i)$. -/
theorem tendsto_firstOrder_neg {K : ℕ}
    {u : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)) → ℝ}
    {δu : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)) →
      EuclideanSpace ℝ (Fin K) → ℝ}
    {Dmu : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)) →
      EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K)}
    (hu : IsWassersteinC1 u δu Dmu)
    (m : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)))
    (a : AdvDist K) (i : Fin K) (hy : 0 < hatAdv a (i, false)) :
    Tendsto (fun T : ℕ ↦ Real.sqrt T * (u (rescaledUpdateW m a (i, false) T) - u m)) atTop
      (𝓝 ⟪advMeanShiftNeg a i,
        expectVec (Dmu m) (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K)))⟫_ℝ) := by
  have heq : (∑ j ∈ Finset.univ.filter (fun j : Finset (Fin K) ↦ signalOf i j = (i, false)),
      (a.1 j / hatAdv a (i, false)) • stepVec i j) = advMeanShiftNeg a i := by
    rw [advMeanShiftNeg_def,
      show Finset.univ.filter (fun j : Finset (Fin K) ↦ signalOf i j = (i, false)) =
        Finset.univ.filter (fun j : Finset (Fin K) ↦ i ∉ j) from by ext j; simp [signalOf_def]]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rw [stepVec_of_not_mem hj]
  rw [← heq]
  exact tendsto_firstOrder_signal hu m a hy

/-- Unconditional $\hat{a}(i)$-weighted first-order Wasserstein expansion for all $a$. -/
theorem tendsto_firstOrder_weighted_pos {K : ℕ}
    {u : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)) → ℝ}
    {δu : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)) →
      EuclideanSpace ℝ (Fin K) → ℝ}
    {Dmu : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)) →
      EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K)}
    (hu : IsWassersteinC1 u δu Dmu)
    (m : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)))
    (a : AdvDist K) (i : Fin K) :
    Tendsto (fun T : ℕ ↦
      hatAdv a (i, true) * (Real.sqrt T * (u (rescaledUpdateW m a (i, true) T) - u m))) atTop
      (𝓝 (-(hatAdv a (i, true) * ⟪advMeanShiftPos a i,
        expectVec (Dmu m) (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K)))⟫_ℝ))) := by
  by_cases hy0 : hatAdv a (i, true) = 0
  · simp [hy0]
  · have hy : 0 < hatAdv a (i, true) := lt_of_le_of_ne (hatAdv_nonneg a (i, true)) (Ne.symm hy0)
    simpa [mul_neg] using (tendsto_firstOrder_pos hu m a i hy).const_mul (hatAdv a (i, true))

/-- Unconditional $\hat{a}(-i)$-weighted first-order Wasserstein expansion for all $a$. -/
theorem tendsto_firstOrder_weighted_neg {K : ℕ}
    {u : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)) → ℝ}
    {δu : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)) →
      EuclideanSpace ℝ (Fin K) → ℝ}
    {Dmu : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)) →
      EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K)}
    (hu : IsWassersteinC1 u δu Dmu)
    (m : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)))
    (a : AdvDist K) (i : Fin K) :
    Tendsto (fun T : ℕ ↦
      hatAdv a (i, false) * (Real.sqrt T * (u (rescaledUpdateW m a (i, false) T) - u m))) atTop
      (𝓝 (hatAdv a (i, false) * ⟪advMeanShiftNeg a i,
        expectVec (Dmu m) (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K)))⟫_ℝ)) := by
  by_cases hy0 : hatAdv a (i, false) = 0
  · simp [hy0]
  · have hy : 0 < hatAdv a (i, false) := lt_of_le_of_ne (hatAdv_nonneg a (i, false)) (Ne.symm hy0)
    exact (tendsto_firstOrder_neg hu m a i hy).const_mul (hatAdv a (i, false))

end WassersteinCalculus

end Papers.arxiv_2209_01256
