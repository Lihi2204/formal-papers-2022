module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mitas Ray, Dmitriy Drusvyatskiy, Maryam
   Fazel, Lillian J. Ratliff, "Decision-Dependent Risk Minimization in Geometrically Decaying
   Dynamic Environments", arXiv:2204.08281 (v1), https://arxiv.org/abs/2204.08281. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Papers.arxiv_2204_08281.ZerothOrderSmoothness

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Borel

/-!
# Epoch-Based Zeroth-Order Algorithm, Dynamic Bias, and Convergence Rates

This module formalizes Algorithm 1 (epoch-based zeroth-order optimization in geometrically decaying
dynamic environments) over its canonical finite-horizon sample-path probability space and proves
the repaired dynamic gradient-bias bound, repaired expected squared-distance convergence bound, and
repaired finite-sample epoch threshold for `arXiv:2204.08281v1` under literal `(1 - δ) • X`
projection (`1 ≤ r`), proved in Lean with standard Lean axioms. Standing-assumption-compliant
counterexamples to the unamended zeroth-order statements and to `0 < r < 1` under literal
`(1 - δ) • X` live in `Papers.arxiv_2204_08281.ZerothOrderCounterexamples`, and the
`(1 - δ / r) • X` rescaled companion removing `1 ≤ r` lives in
`Papers.arxiv_2204_08281.ZerothOrderRescaled`.

## Main declarations

- `Papers.arxiv_2204_08281.zoHistSpace`, `Papers.arxiv_2204_08281.zoIter`,
  `Papers.arxiv_2204_08281.zoDist`, `Papers.arxiv_2204_08281.zoPathLaw`,
  `Papers.arxiv_2204_08281.maxWasserstein1On`: canonical sample-path space, decision iterates,
  environment laws, adapted Giry path measure, and worst-case initial Wasserstein distance
  `W̄(p₀) = sup_{x ∈ X} W₁(p₀, D(x))`.
- `Papers.arxiv_2204_08281.norm_gradient_smoothedEpochRisk_sub_smoothedRisk_le_of_bound`,
  `Papers.arxiv_2204_08281.zo_dynamic_bias_repaired`: single-epoch and multi-epoch dynamic
  gradient bias bounds with the dimensional smoothing factor `d / δ` and geometric drift control.
- `Papers.arxiv_2204_08281.zo_convergence_repaired`,
  `Papers.arxiv_2204_08281.zo_sample_complexity_repaired`: sharp repaired convergence rate and
  target-accuracy epoch complexity for `1 ≤ r` and `0 < δ ≤ 1` (see `ZerothOrderRescaled` for
  arbitrary `r > 0`).

## Source correspondence

- Section 3.1 & Algorithm 1 (`2022aaai_final.tex:125–141`, `results_empirical.tex:39–70`):
  `zoHistSpace`, `zoIter`, `zoDist`, `zoPathLaw`, `maxWasserstein1On`,
  `zo_dynamic_bias_repaired`, `zo_convergence_repaired`, `zo_sample_complexity_repaired`.
- Appendix B.2–B.4 (`2022aaai_final.tex:252–319`, `389–455`): Wasserstein drift induction,
  projected stochastic gradient recursion, and finite-time rate derivation.

## Formalization Notes

- Section 3.1, Lemma 2 (`results_empirical.tex:41–46`, `2022aaai_final.tex:255–318`): omits the
  spherical smoothing prefactor `d / δ`, drops the `i = 1` drift term via `(i - 1)`, and omits the
  query perturbation `2 δ`, and under Algorithm 1's literal unscaled `(1 - δ) • X` projection
  requires `1 ≤ r` (`exists_counterexample_zo_dynamic_bias_small_r`); repaired for `1 ≤ r` in
  `zo_dynamic_bias_repaired` and for arbitrary `r > 0` (via `(1 - δ / r) • X`) in
  `ZerothOrderRescaled.zo_dynamic_bias_rescaled`.
- Section 3.1, Theorem 1 and Corollary 1 (`results_empirical.tex:52–68`,
  `2022aaai_final.tex:390–454`): inherit the unguarded `δ ≤ r` regime of Lemma 8, the Lemma 2
  epoch-length denominator, the Lemma 9 `t₀ = 0` factor of `2`, and `(a + b)^2 ≤ 2 a^2 + 2 b^2`, as
  well as `1 ≤ r` under unscaled `(1 - δ) • X`; repaired in `zo_convergence_repaired` and
  `zo_sample_complexity_repaired` (`1 ≤ r`), and in `ZerothOrderRescaled.zo_convergence_rescaled`
  and `ZerothOrderRescaled.zo_sample_complexity_rescaled` (`0 < r`), with counterexamples in
  `Papers.arxiv_2204_08281.ZerothOrderCounterexamples`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module PaperLib.Optimization.FirstOrder ProbabilityTheory Set
  TauCeti.Probability Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal Pointwise

namespace Papers.arxiv_2204_08281

/-! ### 1. Algorithm 1: sample-path space, iterates, dynamic distributions, and Giry path law -/

section Algorithm1

universe u v

/-- Finite-horizon sample-path history space `(sphere (0 : E) 1 × Z)^t` of Algorithm 1. -/
@[expose, nolint defsWithUnderscore]
def zoHistSpace (E : Type u) (Z : Type v) [NormedAddCommGroup E] : ℕ → Type (max u v)
  | 0 => PUnit
  | t + 1 => zoHistSpace E Z t × (sphere (0 : E) 1 × Z)

/-- Definitional unfolding of `zoHistSpace` at `0`. -/
theorem zoHistSpace_zero (E : Type u) (Z : Type v) [NormedAddCommGroup E] :
    zoHistSpace E Z 0 = PUnit := by rfl

/-- Definitional unfolding of `zoHistSpace` at `t + 1`. -/
theorem zoHistSpace_succ (E : Type u) (Z : Type v) [NormedAddCommGroup E] (t : ℕ) :
    zoHistSpace E Z (t + 1) = (zoHistSpace E Z t × (sphere (0 : E) 1 × Z)) := by rfl

/-- Product measurable space structure on `zoHistSpace E Z t`. -/
@[nolint defsWithUnderscore]
instance instMeasurableSpaceZoHistSpace (E : Type u) (Z : Type v) [NormedAddCommGroup E]
    [MeasurableSpace E] [MeasurableSpace Z] : ∀ t : ℕ, MeasurableSpace (zoHistSpace E Z t)
  | 0 => inferInstanceAs (MeasurableSpace PUnit)
  | t + 1 => @Prod.instMeasurableSpace (zoHistSpace E Z t) (sphere (0 : E) 1 × Z)
      (instMeasurableSpaceZoHistSpace E Z t) inferInstance

/-- Probability measure transport across `zoHistSpace_succ` from a `compProd` equality. -/
theorem isProbabilityMeasure_of_eq_compProd {E : Type u} {Z : Type v}
    [NormedAddCommGroup E] [MeasurableSpace E] [MeasurableSpace Z]
    {k : ℕ} {μ : Measure (zoHistSpace E Z (k + 1))}
    {μ₀ : Measure (zoHistSpace E Z k)} [IsProbabilityMeasure μ₀]
    {κ : Kernel (zoHistSpace E Z k) (sphere (0 : E) 1 × Z)} [IsMarkovKernel κ]
    (h : (μ : Measure (zoHistSpace E Z k × (sphere (0 : E) 1 × Z))) = μ₀ ⊗ₘ κ) :
    IsProbabilityMeasure μ := by
  dsimp only [zoHistSpace, instMeasurableSpaceZoHistSpace] at h ⊢
  rw [h]
  infer_instance

/-- Iterated `compProd` integration across `zoHistSpace_succ`. -/
theorem integral_zoHistSpace_eq_compProd {E : Type u} {Z : Type v}
    [NormedAddCommGroup E] [MeasurableSpace E] [MeasurableSpace Z]
    {k : ℕ} {μ : Measure (zoHistSpace E Z (k + 1))}
    {μ₀ : Measure (zoHistSpace E Z k)}
    {κ : Kernel (zoHistSpace E Z k) (sphere (0 : E) 1 × Z)}
    [SFinite μ₀] [IsSFiniteKernel κ]
    (h : (μ : Measure (zoHistSpace E Z k × (sphere (0 : E) 1 × Z))) = μ₀ ⊗ₘ κ)
    {F : zoHistSpace E Z (k + 1) → ℝ} (hF : Integrable F μ) :
    (∫ w, F w ∂μ) = ∫ w₀, (∫ vz, F (w₀, vz) ∂κ w₀) ∂μ₀ := by
  dsimp only [zoHistSpace, instMeasurableSpaceZoHistSpace] at F h hF ⊢
  rw [h] at hF ⊢
  exact Measure.integral_compProd hF

/-- Almost-everywhere fiber integrability across `zoHistSpace_succ`. -/
theorem integrable_zoHistSpace_compProd_snd {E : Type u} {Z : Type v}
    [NormedAddCommGroup E] [MeasurableSpace E] [MeasurableSpace Z]
    {k : ℕ} {μ : Measure (zoHistSpace E Z (k + 1))}
    {μ₀ : Measure (zoHistSpace E Z k)}
    {κ : Kernel (zoHistSpace E Z k) (sphere (0 : E) 1 × Z)}
    [SFinite μ₀] [IsSFiniteKernel κ]
    (h : (μ : Measure (zoHistSpace E Z k × (sphere (0 : E) 1 × Z))) = μ₀ ⊗ₘ κ)
    {F : zoHistSpace E Z (k + 1) → ℝ} (hF : Integrable F μ) :
    ∀ᵐ w₀ ∂μ₀, Integrable (fun vz ↦ F (w₀, vz)) (κ w₀) := by
  dsimp only [zoHistSpace, instMeasurableSpaceZoHistSpace] at F h hF ⊢
  rw [h] at hF
  exact ((Measure.integrable_compProd_iff hF.aestronglyMeasurable).mp hF).1

/-- Integrability of the fiberwise `‖·‖` integral across `zoHistSpace_succ`. -/
theorem integrable_zoHistSpace_compProd_intNorm {E : Type u} {Z : Type v}
    [NormedAddCommGroup E] [MeasurableSpace E] [MeasurableSpace Z]
    {k : ℕ} {μ : Measure (zoHistSpace E Z (k + 1))}
    {μ₀ : Measure (zoHistSpace E Z k)}
    {κ : Kernel (zoHistSpace E Z k) (sphere (0 : E) 1 × Z)}
    [SFinite μ₀] [IsSFiniteKernel κ]
    (h : (μ : Measure (zoHistSpace E Z k × (sphere (0 : E) 1 × Z))) = μ₀ ⊗ₘ κ)
    {F : zoHistSpace E Z (k + 1) → ℝ} (hF : Integrable F μ) :
    Integrable (fun w₀ ↦ ∫ vz, ‖F (w₀, vz)‖ ∂κ w₀) μ₀ := by
  dsimp only [zoHistSpace, instMeasurableSpaceZoHistSpace] at F h hF ⊢
  rw [h] at hF
  exact ((Measure.integrable_compProd_iff hF.aestronglyMeasurable).mp hF).2

/-- Post-update decision iterate `x_{k+1}` after `k` completed epochs on `zoHistSpace E Z k`. -/
@[nolint defsWithUnderscore]
noncomputable def zoPreIter {E : Type u} {Z : Type v} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (X : Set E) (δ : ℝ) (η : ℕ → ℝ)
    (ℓ : E → Z → ℝ) (x₁ : E) : ∀ k : ℕ, zoHistSpace E Z k → E
  | 0 => fun _ ↦ x₁
  | k + 1 => fun w ↦
      let x := zoPreIter X δ η ℓ x₁ k w.1
      projSet ((1 - δ) • X)
        (x - η (k + 1) • zoGradEst (finrank ℝ E) δ ℓ x (w.2.1 : E) w.2.2)

/-- Definitional unfolding of `zoPreIter` at `0`. -/
@[simp]
theorem zoPreIter_zero {E : Type u} {Z : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (X : Set E) (δ : ℝ) (η : ℕ → ℝ) (ℓ : E → Z → ℝ) (x₁ : E)
    (w : zoHistSpace E Z 0) : zoPreIter X δ η ℓ x₁ 0 w = x₁ := by rfl

/-- Definitional unfolding of `zoPreIter` at `k + 1`. -/
theorem zoPreIter_succ {E : Type u} {Z : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (X : Set E) (δ : ℝ) (η : ℕ → ℝ) (ℓ : E → Z → ℝ) (x₁ : E)
    (k : ℕ) (w : zoHistSpace E Z (k + 1)) :
    zoPreIter X δ η ℓ x₁ (k + 1) w =
      projSet ((1 - δ) • X) (zoPreIter X δ η ℓ x₁ k w.1 -
        η (k + 1) • zoGradEst (finrank ℝ E) δ ℓ
          (zoPreIter X δ η ℓ x₁ k w.1) (w.2.1 : E) w.2.2) := by rfl

/-- Decision iterate `x_t` of Algorithm 1 at 1-indexed epoch `t` on `zoHistSpace E Z t`. -/
@[nolint defsWithUnderscore]
noncomputable def zoIter {E : Type u} {Z : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (X : Set E) (δ : ℝ) (η : ℕ → ℝ) (ℓ : E → Z → ℝ) (x₁ : E) :
    ∀ t : ℕ, zoHistSpace E Z t → E
  | 0 => fun _ ↦ x₁
  | k + 1 => fun w ↦ zoPreIter X δ η ℓ x₁ k w.1

/-- Definitional unfolding of `zoIter` at `1`. -/
@[simp]
theorem zoIter_one {E : Type u} {Z : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (X : Set E) (δ : ℝ) (η : ℕ → ℝ) (ℓ : E → Z → ℝ) (x₁ : E)
    (w : zoHistSpace E Z 1) : zoIter X δ η ℓ x₁ 1 w = x₁ := by rfl

/-- Definitional unfolding of `zoIter` at `k + 1`. -/
theorem zoIter_succ {E : Type u} {Z : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (X : Set E) (δ : ℝ) (η : ℕ → ℝ) (ℓ : E → Z → ℝ) (x₁ : E)
    (k : ℕ) (w : zoHistSpace E Z (k + 1)) :
    zoIter X δ η ℓ x₁ (k + 1) w = zoPreIter X δ η ℓ x₁ k w.1 := by rfl

/-- Environment distribution `p_k` of Algorithm 1 after `k` epochs on `zoHistSpace E Z k`. -/
@[nolint defsWithUnderscore]
noncomputable def zoDist {E : Type u} {Z : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace Z] (X : Set E) (δ lam : ℝ) (n : ℕ → ℕ)
    (η : ℕ → ℝ) (p₀ : Measure Z) (ℓ : E → Z → ℝ) (D : E → Measure Z) (x₁ : E) :
    ∀ k : ℕ, zoHistSpace E Z k → Measure Z
  | 0 => fun _ ↦ p₀
  | k + 1 => fun w ↦
      transitionIter lam D (n (k + 1)) (zoDist X δ lam n η p₀ ℓ D x₁ k w.1)
        (zoPreIter X δ η ℓ x₁ k w.1 + δ • (w.2.1 : E))

/-- Definitional unfolding of `zoDist` at `0`. -/
@[simp]
theorem zoDist_zero {E : Type u} {Z : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace Z] (X : Set E) (δ lam : ℝ) (n : ℕ → ℕ)
    (η : ℕ → ℝ) (p₀ : Measure Z) (ℓ : E → Z → ℝ) (D : E → Measure Z) (x₁ : E)
    (w : zoHistSpace E Z 0) : zoDist X δ lam n η p₀ ℓ D x₁ 0 w = p₀ := by rfl

/-- Definitional unfolding of `zoDist` at `k + 1`. -/
theorem zoDist_succ {E : Type u} {Z : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace Z] (X : Set E) (δ lam : ℝ) (n : ℕ → ℕ)
    (η : ℕ → ℝ) (p₀ : Measure Z) (ℓ : E → Z → ℝ) (D : E → Measure Z) (x₁ : E)
    (k : ℕ) (w : zoHistSpace E Z (k + 1)) :
    zoDist X δ lam n η p₀ ℓ D x₁ (k + 1) w =
      transitionIter lam D (n (k + 1)) (zoDist X δ lam n η p₀ ℓ D x₁ k w.1)
        (zoPreIter X δ η ℓ x₁ k w.1 + δ • (w.2.1 : E)) := by rfl

/-- Step-`(k + 1)` observation measure map `(w, v) ↦ T^{n_{k+1}}(p_k(w), x_{k+1}(w) + δ v)`. -/
@[nolint defsWithUnderscore]
noncomputable def zoObsMeasureMap {E : Type u} {Z : Type v} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace Z] (X : Set E) (δ lam : ℝ)
    (n : ℕ → ℕ) (η : ℕ → ℝ) (p₀ : Measure Z) (ℓ : E → Z → ℝ) (D : E → Measure Z) (x₁ : E)
    (k : ℕ) (p : zoHistSpace E Z k × sphere (0 : E) 1) : Measure Z :=
  transitionIter lam D (n (k + 1)) (zoDist X δ lam n η p₀ ℓ D x₁ k p.1)
    (zoPreIter X δ η ℓ x₁ k p.1 + δ • (p.2 : E))

/-- Adapted Giry sample-path measure `zoPathLaw` of Algorithm 1 on `zoHistSpace E Z t`. -/
@[nolint defsWithUnderscore]
noncomputable def zoPathLaw {E : Type u} {Z : Type v} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Z] (X : Set E) (δ lam : ℝ) (n : ℕ → ℕ) (η : ℕ → ℝ) (p₀ : Measure Z)
    (ℓ : E → Z → ℝ) (D : E → Measure Z) (x₁ : E) :
    ∀ t : ℕ, Measure (zoHistSpace E Z t)
  | 0 => Measure.dirac PUnit.unit
  | k + 1 =>
      let zMap := zoObsMeasureMap X δ lam n η p₀ ℓ D x₁ k
      @dite _ (Measurable zMap) (Classical.propDecidable _)
        (fun hm ↦
          (zoPathLaw X δ lam n η p₀ ℓ D x₁ k) ⊗ₘ
            ((Kernel.const (zoHistSpace E Z k) (uniformSphereMeasure E)) ⊗ₖ
              ({ toFun := zMap, measurable' := hm } :
                Kernel (zoHistSpace E Z k × sphere (0 : E) 1) Z)))
        (fun _ ↦ 0)

/-- Definitional unfolding of `zoPathLaw` at `0`. -/
@[simp]
theorem zoPathLaw_zero {E : Type u} {Z : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Z]
    (X : Set E) (δ lam : ℝ) (n : ℕ → ℕ) (η : ℕ → ℝ) (p₀ : Measure Z)
    (ℓ : E → Z → ℝ) (D : E → Measure Z) (x₁ : E) :
    zoPathLaw X δ lam n η p₀ ℓ D x₁ 0 = Measure.dirac PUnit.unit := by rfl

/-- Worst-case initial Wasserstein-1 distance `W̄(p₀) = sSup { w : ℝ | ∃ x ∈ X, w = W₁(p₀, D x) }`.
-/
@[nolint defsWithUnderscore]
noncomputable def maxWasserstein1On {E : Type u} {Z : Type v} [MeasurableSpace Z]
    [PseudoMetricSpace Z] (X : Set E) (D : E → Measure Z) (p₀ : Measure Z) : ℝ :=
  sSup { w : ℝ | ∃ x ∈ X, w = wasserstein1 p₀ (D x) }

/-- Definitional unfolding of `maxWasserstein1On`. -/
theorem maxWasserstein1On_def {E : Type u} {Z : Type v} [MeasurableSpace Z] [PseudoMetricSpace Z]
    (X : Set E) (D : E → Measure Z) (p₀ : Measure Z) :
    maxWasserstein1On X D p₀ = sSup { w : ℝ | ∃ x ∈ X, w = wasserstein1 p₀ (D x) } := by rfl

/-- Agreement `maxWasserstein1On X D p₀ = maxWasserstein1 X D p₀`. -/
@[simp]
theorem maxWasserstein1On_eq_maxWasserstein1 {E : Type u} {Z : Type v} [MeasurableSpace Z]
    [PseudoMetricSpace Z] (X : Set E) (D : E → Measure Z) (p₀ : Measure Z) :
    maxWasserstein1On X D p₀ = maxWasserstein1 X D p₀ := by
  rw [maxWasserstein1On_def, maxWasserstein1_def]; congr 1; ext w; simp [eq_comm]

section Properties

variable {E : Type u} {Z : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Pointwise upper bound `wasserstein1 p₀ (D x) ≤ maxWasserstein1On X D p₀` for `x ∈ X`. -/
theorem wasserstein1_le_maxWasserstein1On {X : Set E} {r R L β ξ γ : ℝ} {ℓ : E → Z → ℝ}
    {D : E → Measure Z} {p₀ : Measure Z} [CompleteSpace E] (hX : IsDecisionSet X r R)
    (hStand : StandingAssumptions X ℓ D L β ξ γ) (hp₀ : IsFiniteFirstMomentProb p₀)
    {x : E} (hx : x ∈ X) :
    wasserstein1 p₀ (D x) ≤ maxWasserstein1On X D p₀ := by
  rw [maxWasserstein1On_eq_maxWasserstein1]
  exact wasserstein1_le_maxWasserstein1
    (bddAbove_wasserstein1_image (Metric.isBounded_closedBall.subset hX.subset_closedBall)
      hStand.gamma_pos.le hp₀ (fun y _ ↦ hStand.prob_D y)
      (fun y hy y' hy' ↦ hStand.wasserstein1_D_le hy hy')) hx

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [InnerProductSpace ℝ Z]
  [CompleteSpace Z] [BorelSpace Z] [SecondCountableTopology Z] in
/-- Nonnegativity `0 ≤ maxWasserstein1On X D p₀`. -/
theorem maxWasserstein1On_nonneg (X : Set E) (D : E → Measure Z) (p₀ : Measure Z) :
    0 ≤ maxWasserstein1On X D p₀ := by
  rw [maxWasserstein1On_eq_maxWasserstein1]; exact maxWasserstein1_nonneg X D p₀

omit [MeasurableSpace E] [BorelSpace E] [BorelSpace Z] [SecondCountableTopology Z]
  [FiniteDimensional ℝ E] in
private lemma continuous_uncurry_loss {X : Set E} {L β ξ γ : ℝ} {ℓ : E → Z → ℝ}
    {D : E → Measure Z} [CompleteSpace E] (hStand : StandingAssumptions X ℓ D L β ξ γ) :
    Continuous (fun p : E × Z ↦ ℓ p.1 p.2) := by
  refine (LipschitzWith.of_dist_le_mul (K := ⟨2 * L, by linarith [hStand.L_nonneg]⟩)
    fun p q ↦ ?_).continuous
  rw [Real.dist_eq]
  have h1 := hStand.abs_loss_sub_left p.1 q.1 p.2
  have h2 := hStand.abs_loss_sub_right q.1 p.2 q.2
  have hn1 : ‖p.1 - q.1‖ ≤ dist p q := by
    rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]; exact le_max_left _ _
  have hn2 : ‖p.2 - q.2‖ ≤ dist p q := by
    rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]; exact le_max_right _ _
  calc |ℓ p.1 p.2 - ℓ q.1 q.2|
      ≤ |ℓ p.1 p.2 - ℓ q.1 p.2| + |ℓ q.1 p.2 - ℓ q.1 q.2| := abs_sub_le _ _ _
    _ ≤ L * ‖p.1 - q.1‖ + L * ‖p.2 - q.2‖ := add_le_add h1 h2
    _ ≤ L * dist p q + L * dist p q :=
        add_le_add (mul_le_mul_of_nonneg_left hn1 hStand.L_nonneg)
          (mul_le_mul_of_nonneg_left hn2 hStand.L_nonneg)
    _ = (2 * L) * dist p q := by ring

omit [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  [CompleteSpace Z] [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z] in
/-- Every iterate `zoPreIter X δ η ℓ x₁ k w` lies in `(1 - δ) • X` when `x₁ ∈ (1 - δ) • X`. -/
theorem zoPreIter_mem {X : Set E} {r R δ : ℝ} (hX : IsDecisionSet X r R) (η : ℕ → ℝ)
    (ℓ : E → Z → ℝ) {x₁ : E} (hx₁ : x₁ ∈ (1 - δ) • X) :
    ∀ (k : ℕ) (w : zoHistSpace E Z k), zoPreIter X δ η ℓ x₁ k w ∈ (1 - δ) • X
  | 0, _ => hx₁
  | k + 1, w => zoPreIter_succ X δ η ℓ x₁ k w ▸
      projSet_mem (hX.one_sub_smul_nonempty δ) (hX.isClosed_one_sub_smul δ)
        (hX.convex_one_sub_smul δ) _

omit [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  [CompleteSpace Z] [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z] in
/-- Every iterate `zoIter X δ η ℓ x₁ t w` lies in `(1 - δ) • X` when `x₁ ∈ (1 - δ) • X`. -/
theorem zoIter_mem {X : Set E} {r R δ : ℝ} (hX : IsDecisionSet X r R) (η : ℕ → ℝ)
    (ℓ : E → Z → ℝ) {x₁ : E} (hx₁ : x₁ ∈ (1 - δ) • X) :
    ∀ (t : ℕ) (w : zoHistSpace E Z t), zoIter X δ η ℓ x₁ t w ∈ (1 - δ) • X
  | 0, _ => hx₁
  | k + 1, w => zoPreIter_mem hX η ℓ hx₁ k w.1

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology Z] in
/-- Every dynamic law `zoDist ... k w` has finite first moment and mass 1 when `0 ≤ lam ≤ 1` and
`IsFiniteFirstMomentProb p₀`. -/
theorem isFiniteFirstMomentProb_zoDist {X : Set E} {L β ξ γ lam : ℝ} (δ : ℝ) (n : ℕ → ℕ)
    (η : ℕ → ℝ) {p₀ : Measure Z} {ℓ : E → Z → ℝ} {D : E → Measure Z}
    (hStand : StandingAssumptions X ℓ D L β ξ γ)
    (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1) (hp₀ : IsFiniteFirstMomentProb p₀) (x₁ : E) :
    ∀ (k : ℕ) (w : zoHistSpace E Z k),
      IsFiniteFirstMomentProb (zoDist X δ lam n η p₀ ℓ D x₁ k w)
  | 0, _ => hp₀
  | k + 1, w => zoDist_succ X δ lam n η p₀ ℓ D x₁ k w ▸
      isFiniteFirstMomentProb_transitionIter hlam₀ hlam₁ (n (k + 1))
        (isFiniteFirstMomentProb_zoDist δ n η hStand hlam₀ hlam₁ hp₀ x₁ k w.1)
        (hStand.prob_D _)

private lemma measurable_const_smul_measure {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (c : ℝ≥0∞) {μ : α → Measure β} (hμ : Measurable μ) :
    Measurable (fun a ↦ c • μ a) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  simp only [smul_apply, smul_eq_mul]; exact ((Measure.measurable_coe hs).comp hμ).const_mul c

omit [FiniteDimensional ℝ E] in
/-- `x ↦ D x` is measurable from the subtype `X` into `Measure Z` under `StandingAssumptions`. -/
theorem measurable_dist_on_decisionSet {X : Set E} {L β ξ γ : ℝ} {ℓ : E → Z → ℝ}
    {D : E → Measure Z} [CompleteSpace E] (hStand : StandingAssumptions X ℓ D L β ξ γ) :
    Measurable (fun x : X ↦ D x) := by
  have _ : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
  let P : X → ProbabilityMeasure Z := fun x ↦ ⟨D x, (hStand.prob_D x).isProbabilityMeasure⟩
  let Φ : X → TauCeti.WassersteinSpace 1 Z := fun x ↦
    TauCeti.WassersteinSpace.mk (P x) (hStand.prob_D x).hasFiniteMoment
  have hcoe (x : X) : ((Φ x : ProbabilityMeasure Z) : Measure Z) = D x :=
    congrArg Subtype.val (TauCeti.WassersteinSpace.coe_mk (P x) _)
  have hlip : LipschitzWith (Real.toNNReal γ) Φ :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [TauCeti.WassersteinSpace.dist_def, ← wasserstein1_def, hcoe, hcoe, Subtype.dist_eq,
        dist_eq_norm, Real.coe_toNNReal γ hStand.gamma_pos.le]
      exact hStand.wasserstein1_D_le x.2 y.2
  have hfun : (fun x : X ↦ D x) =
      Subtype.val ∘ TauCeti.WassersteinSpace.toProbabilityMeasure ∘ Φ :=
    funext fun x ↦ (hcoe x).symm
  rw [hfun]
  exact measurable_subtype_coe.comp
    (TauCeti.WassersteinSpace.continuous_toProbabilityMeasure.comp
      hlip.continuous).measurable_probabilityMeasure

omit [SecondCountableTopology Z] in
/-- Measurability of `zoPreIter X δ η ℓ x₁ k` for every `k : ℕ`. -/
theorem measurable_zoPreIter {X : Set E} {r R L β ξ γ : ℝ} (δ : ℝ) (η : ℕ → ℝ)
    {ℓ : E → Z → ℝ} {D : E → Measure Z} (hX : IsDecisionSet X r R)
    (hStand : StandingAssumptions X ℓ D L β ξ γ) (x₁ : E) :
    ∀ k : ℕ, Measurable (zoPreIter X δ η ℓ x₁ k)
  | 0 => measurable_const
  | k + 1 => by
      have ih := measurable_zoPreIter δ η hX hStand x₁ k
      have hproj_m := measurable_projSet (hX.one_sub_smul_nonempty δ)
        (hX.isClosed_one_sub_smul δ) (hX.convex_one_sub_smul δ)
      have hx : Measurable (fun w : zoHistSpace E Z (k + 1) ↦ zoPreIter X δ η ℓ x₁ k w.1) :=
        ih.comp measurable_fst
      have hv : Measurable (fun w : zoHistSpace E Z (k + 1) ↦ (w.2.1 : E)) :=
        measurable_subtype_coe.comp (measurable_fst.comp measurable_snd)
      have hz : Measurable (fun w : zoHistSpace E Z (k + 1) ↦ w.2.2) :=
        measurable_snd.comp measurable_snd
      have hval := (continuous_uncurry_loss hStand).measurable.comp
        ((hx.add (hv.const_smul δ)).prodMk hz)
      have hest : Measurable (fun w : zoHistSpace E Z (k + 1) ↦
          zoGradEst (finrank ℝ E) δ ℓ (zoPreIter X δ η ℓ x₁ k w.1) (w.2.1 : E) w.2.2) := by
        simp_rw [zoGradEst_def]
        exact (hval.smul hv).const_smul ((finrank ℝ E : ℝ) / δ)
      rw [funext (zoPreIter_succ _ _ _ _ _ k)]
      exact hproj_m.comp (hx.sub (hest.const_smul (η (k + 1))))

omit [InnerProductSpace ℝ Z] [CompleteSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
  [NormedAddCommGroup Z] [BorelSpace E] in
/-- Measurability of `zoObsMeasureMap` when `0 ≤ lam ≤ 1` and `(w, v) ↦ D(x_{k+1} w + δ v)` is
measurable at every step `k`. -/
theorem measurable_zoObsMeasureMap_of_query {X : Set E} {lam δ : ℝ} (n : ℕ → ℕ)
    (η : ℕ → ℝ) (p₀ : Measure Z) {ℓ : E → Z → ℝ} {D : E → Measure Z} {x₁ : E}
    (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1)
    (hDq : ∀ k : ℕ, Measurable (fun p : zoHistSpace E Z k × sphere (0 : E) 1 ↦
      D (zoPreIter X δ η ℓ x₁ k p.1 + δ • (p.2 : E)))) :
    ∀ k : ℕ, Measurable (zoObsMeasureMap X δ lam n η p₀ ℓ D x₁ k) := by
  have hobs_of_dist (k : ℕ) (hdk : Measurable (zoDist X δ lam n η p₀ ℓ D x₁ k)) :
      Measurable (zoObsMeasureMap X δ lam n η p₀ ℓ D x₁ k) := by
    have hfun : zoObsMeasureMap X δ lam n η p₀ ℓ D x₁ k = fun p ↦
        ENNReal.ofReal (lam ^ n (k + 1)) • zoDist X δ lam n η p₀ ℓ D x₁ k p.1 +
          ENNReal.ofReal (1 - lam ^ n (k + 1)) •
            D (zoPreIter X δ η ℓ x₁ k p.1 + δ • (p.2 : E)) :=
      funext fun p ↦ by simp [zoObsMeasureMap, transitionIter_eq_closedForm hlam₀ hlam₁]
    rw [hfun]
    exact (measurable_const_smul_measure _ (hdk.comp measurable_fst)).add
      (measurable_const_smul_measure _ (hDq k))
  have hd : ∀ k : ℕ, Measurable (zoDist X δ lam n η p₀ ℓ D x₁ k) := fun k ↦ by
    induction k with
    | zero => exact measurable_const
    | succ k ih =>
      exact (hobs_of_dist k ih).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  exact fun k ↦ hobs_of_dist k (hd k)

/-- Measurability of `zoObsMeasureMap` when `1 ≤ r`, `0 ≤ δ ≤ 1`, and `0 ≤ lam ≤ 1`. -/
theorem measurable_zoObsMeasureMap_of_le_one {X : Set E} {r R L β ξ γ δ lam : ℝ} (n : ℕ → ℕ)
    (η : ℕ → ℝ) (p₀ : Measure Z) {ℓ : E → Z → ℝ} {D : E → Measure Z} {x₁ : E}
    (hX : IsDecisionSet X r R) (hr : 1 ≤ r) (hStand : StandingAssumptions X ℓ D L β ξ γ)
    (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1)
    (hx₁ : x₁ ∈ (1 - δ) • X) :
    ∀ k : ℕ, Measurable (zoObsMeasureMap X δ lam n η p₀ ℓ D x₁ k) := by
  have hD_X := measurable_dist_on_decisionSet hStand
  refine measurable_zoObsMeasureMap_of_query n η p₀ hlam₀ hlam₁ fun k ↦ ?_
  have hq_mem (p : zoHistSpace E Z k × sphere (0 : E) 1) :
      zoPreIter X δ η ℓ x₁ k p.1 + δ • (p.2 : E) ∈ X :=
    hX.add_smul_mem_of_one_le_r hr hδ₀ hδ₁ (zoPreIter_mem hX η ℓ hx₁ k p.1)
      (sphere_subset_closedBall p.2.2)
  have hq_meas : Measurable (fun p : zoHistSpace E Z k × sphere (0 : E) 1 ↦
      (⟨zoPreIter X δ η ℓ x₁ k p.1 + δ • (p.2 : E), hq_mem p⟩ : X)) :=
    (((measurable_zoPreIter δ η hX hStand x₁ k).comp measurable_fst).add
      ((measurable_subtype_coe.comp measurable_snd).const_smul δ)).subtype_mk
  exact hD_X.comp hq_meas

omit [SecondCountableTopology Z] in
/-- Measurability of `zoObsMeasureMap` when `D : E → Measure Z` is globally measurable. -/
theorem measurable_zoObsMeasureMap_of_measurable_D {X : Set E} {r R L β ξ γ δ lam : ℝ}
    (n : ℕ → ℕ) (η : ℕ → ℝ) (p₀ : Measure Z) {ℓ : E → Z → ℝ} {D : E → Measure Z} {x₁ : E}
    (hX : IsDecisionSet X r R) (hStand : StandingAssumptions X ℓ D L β ξ γ)
    (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1) (hD : Measurable D) :
    ∀ k : ℕ, Measurable (zoObsMeasureMap X δ lam n η p₀ ℓ D x₁ k) :=
  measurable_zoObsMeasureMap_of_query n η p₀ hlam₀ hlam₁ fun k ↦
    hD.comp (((measurable_zoPreIter δ η hX hStand x₁ k).comp measurable_fst).add
      ((measurable_subtype_coe.comp measurable_snd).const_smul δ))

omit [InnerProductSpace ℝ Z] [CompleteSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
  [NormedAddCommGroup Z] [BorelSpace E] in
private noncomputable def zoObsKernel (X : Set E) (δ lam : ℝ) (n : ℕ → ℕ) (η : ℕ → ℝ)
    (p₀ : Measure Z) (ℓ : E → Z → ℝ) (D : E → Measure Z) (x₁ : E) (k : ℕ)
    (hm : Measurable (zoObsMeasureMap X δ lam n η p₀ ℓ D x₁ k)) :
    Kernel (zoHistSpace E Z k × sphere (0 : E) 1) Z :=
  { toFun := zoObsMeasureMap X δ lam n η p₀ ℓ D x₁ k, measurable' := hm }

omit [InnerProductSpace ℝ Z] [CompleteSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
  [NormedAddCommGroup Z] in
/-- Exact Giry `compProd` unfolding of `zoPathLaw` at step `k + 1`. -/
theorem zoPathLaw_succ_eq_compProd {X : Set E} {δ lam : ℝ} {n : ℕ → ℕ} {η : ℕ → ℝ}
    {p₀ : Measure Z} {ℓ : E → Z → ℝ} {D : E → Measure Z} {x₁ : E} {k : ℕ}
    (hm : Measurable (zoObsMeasureMap X δ lam n η p₀ ℓ D x₁ k)) :
    (zoPathLaw X δ lam n η p₀ ℓ D x₁ (k + 1) :
        Measure (zoHistSpace E Z k × (sphere (0 : E) 1 × Z))) =
      (zoPathLaw X δ lam n η p₀ ℓ D x₁ k) ⊗ₘ
        ((Kernel.const (zoHistSpace E Z k) (uniformSphereMeasure E)) ⊗ₖ
          ({ toFun := zoObsMeasureMap X δ lam n η p₀ ℓ D x₁ k, measurable' := hm } :
            Kernel (zoHistSpace E Z k × sphere (0 : E) 1) Z)) := by
  classical
  dsimp only [zoHistSpace, zoPathLaw]
  exact dite_eq_left hm

omit [InnerProductSpace ℝ Z] [CompleteSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
  [NormedAddCommGroup Z] in
private lemma zoPathLaw_succ_eq_compProd_kernel {X : Set E} {δ lam : ℝ} {n : ℕ → ℕ}
    {η : ℕ → ℝ} {p₀ : Measure Z} {ℓ : E → Z → ℝ} {D : E → Measure Z} {x₁ : E} {k : ℕ}
    (hm : Measurable (zoObsMeasureMap X δ lam n η p₀ ℓ D x₁ k)) :
    (zoPathLaw X δ lam n η p₀ ℓ D x₁ (k + 1) :
        Measure (zoHistSpace E Z k × (sphere (0 : E) 1 × Z))) =
      (zoPathLaw X δ lam n η p₀ ℓ D x₁ k) ⊗ₘ
        ((Kernel.const (zoHistSpace E Z k) (uniformSphereMeasure E)) ⊗ₖ
          zoObsKernel X δ lam n η p₀ ℓ D x₁ k hm) :=
  zoPathLaw_succ_eq_compProd hm

omit [BorelSpace E] [SecondCountableTopology Z] in
private lemma isMarkovKernel_zoObsKernel {X : Set E} {L β ξ γ δ lam : ℝ}
    {n : ℕ → ℕ} {η : ℕ → ℝ} {p₀ : Measure Z} {ℓ : E → Z → ℝ} {D : E → Measure Z} {x₁ : E}
    (hStand : StandingAssumptions X ℓ D L β ξ γ) (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1)
    (hp₀ : IsFiniteFirstMomentProb p₀) {k : ℕ}
    (hm : Measurable (zoObsMeasureMap X δ lam n η p₀ ℓ D x₁ k)) :
    IsMarkovKernel (zoObsKernel X δ lam n η p₀ ℓ D x₁ k hm) :=
  ⟨fun p ↦ (isFiniteFirstMomentProb_transitionIter hlam₀ hlam₁ (n (k + 1))
    (isFiniteFirstMomentProb_zoDist δ n η hStand hlam₀ hlam₁ hp₀ x₁ k p.1)
    (hStand.prob_D _)).isProbabilityMeasure⟩

omit [SecondCountableTopology Z] in
/-- `zoPathLaw` is a probability measure at every horizon `t : ℕ` when `[Nontrivial E]`. -/
theorem isProbabilityMeasure_zoPathLaw [Nontrivial E] {X : Set E} {L β ξ γ δ lam : ℝ}
    {n : ℕ → ℕ} {η : ℕ → ℝ} {p₀ : Measure Z} {ℓ : E → Z → ℝ} {D : E → Measure Z} {x₁ : E}
    (hStand : StandingAssumptions X ℓ D L β ξ γ) (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1)
    (hp₀ : IsFiniteFirstMomentProb p₀)
    (hm : ∀ k : ℕ, Measurable (zoObsMeasureMap X δ lam n η p₀ ℓ D x₁ k)) :
    ∀ t : ℕ, IsProbabilityMeasure (zoPathLaw X δ lam n η p₀ ℓ D x₁ t)
  | 0 => Measure.dirac.isProbabilityMeasure
  | k + 1 => by
      have _ := isProbabilityMeasure_zoPathLaw hStand hlam₀ hlam₁ hp₀ hm k
      have _ := isMarkovKernel_zoObsKernel hStand hlam₀ hlam₁ hp₀ (hm k)
      dsimp only [zoHistSpace, instMeasurableSpaceZoHistSpace]
      rw [zoPathLaw_succ_eq_compProd_kernel (hm k)]
      infer_instance

omit [SecondCountableTopology Z] in
/-- Iterated expectation (tower property) for `zoPathLaw` at step `k + 1`. -/
theorem integral_zoPathLaw_succ [Nontrivial E] {X : Set E} {L β ξ γ δ lam : ℝ}
    {n : ℕ → ℕ} {η : ℕ → ℝ} {p₀ : Measure Z} {ℓ : E → Z → ℝ} {D : E → Measure Z} {x₁ : E}
    (hStand : StandingAssumptions X ℓ D L β ξ γ) (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1)
    (hp₀ : IsFiniteFirstMomentProb p₀)
    (hm : ∀ j : ℕ, Measurable (zoObsMeasureMap X δ lam n η p₀ ℓ D x₁ j)) (k : ℕ)
    {F : zoHistSpace E Z (k + 1) → ℝ}
    (hF : Integrable F (zoPathLaw X δ lam n η p₀ ℓ D x₁ (k + 1))) :
    (∫ w, F w ∂zoPathLaw X δ lam n η p₀ ℓ D x₁ (k + 1)) =
      ∫ w₀, (∫ v : sphere (0 : E) 1,
        (∫ z, F (w₀, (v, z)) ∂transitionIter lam D (n (k + 1))
          (zoDist X δ lam n η p₀ ℓ D x₁ k w₀) (zoPreIter X δ η ℓ x₁ k w₀ + δ • (v : E)))
        ∂uniformSphereMeasure E) ∂zoPathLaw X δ lam n η p₀ ℓ D x₁ k := by
  have _ := isProbabilityMeasure_zoPathLaw hStand hlam₀ hlam₁ hp₀ hm k
  have _ := isMarkovKernel_zoObsKernel hStand hlam₀ hlam₁ hp₀ (hm k)
  dsimp only [zoHistSpace, instMeasurableSpaceZoHistSpace] at F hF ⊢
  rw [zoPathLaw_succ_eq_compProd_kernel (hm k)] at hF ⊢
  rw [Measure.integral_compProd hF]
  refine integral_congr_ae ?_
  filter_upwards [((Measure.integrable_compProd_iff hF.aestronglyMeasurable).mp hF).1] with w₀ hF_w₀
  rw [ProbabilityTheory.integral_compProd hF_w₀]
  rfl

end Properties

end Algorithm1

/-! ### 2. Dynamic gradient bias (Lemma 2, sharp repair) -/

section DynamicBias

variable {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]

/-- Pointwise-supremum form of the single-epoch gradient bias bound: if
`wasserstein1 pPrev (D (x + δ • v)) ≤ W` for all unit vectors `v`, then
`‖∇ L_t^δ(x) - ∇ L^δ(x)‖ ≤ (d / δ) * L * lam^n * W`. -/
theorem norm_gradient_smoothedEpochRisk_sub_smoothedRisk_le_of_bound [Nontrivial E] {X : Set E}
    {ℓ : E → Z → ℝ} {D : E → Measure Z} {L β ξ γ G H δ lam W : ℝ} (n : ℕ) {pPrev : Measure Z}
    (hStand : StandingAssumptions X ℓ D L β ξ γ) (hSmooth : IsSmoothPerformativeRisk ℓ D G H)
    (hδ : 0 < δ) (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1) (hpPrev : IsFiniteFirstMomentProb pPrev)
    (x : E) (hW : ∀ v : sphere (0 : E) 1, wasserstein1 pPrev (D (x + δ • (v : E))) ≤ W) :
    ‖gradient (smoothedEpochRisk δ lam n pPrev ℓ D) x - gradient (smoothedRisk δ ℓ D) x‖ ≤
      ((finrank ℝ E : ℝ) / δ) * L * lam ^ n * W := by
  have _ : IsProbabilityMeasure (uniformSphereMeasure E) := inferInstance
  have hcont_pr := hSmooth.contDiff.continuous
  have hf_cont := continuous_expectedLoss_transitionIter hStand hcont_pr hlam₀ hlam₁ n hpPrev
  have hfun1 : smoothedEpochRisk δ lam n pPrev ℓ D = NonsmoothOptimization.ballSmoothedFun δ
      (fun y ↦ expectedLoss ℓ (transitionIter lam D n pPrev y) y) :=
    funext (smoothedEpochRisk_def δ lam n pPrev ℓ D)
  have hfun2 : smoothedRisk δ ℓ D =
      NonsmoothOptimization.ballSmoothedFun δ (performativeRisk ℓ D) :=
    funext (smoothedRisk_def δ ℓ D)
  rw [hfun1, hfun2,
    NonsmoothOptimization.gradient_ballSmoothedFun_onePoint_of_continuous hf_cont hδ x,
    NonsmoothOptimization.gradient_ballSmoothedFun_onePoint_of_continuous hcont_pr hδ x,
    ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hδ.le)]
  have hint_sphere (g : sphere (0 : E) 1 → E) (hg : Continuous g) :
      Integrable g (uniformSphereMeasure E) := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
    exact Integrable.of_bound hg.aestronglyMeasurable C (.of_forall fun v ↦ hC v (mem_univ v))
  have hv_val : Continuous (fun v : sphere (0 : E) 1 ↦ (v : E)) := continuous_subtype_val
  have hv_shift : Continuous (fun v : sphere (0 : E) 1 ↦ x + δ • (v : E)) :=
    continuous_const.add (continuous_const.smul hv_val)
  have hi1 := hint_sphere (fun v ↦
      expectedLoss ℓ (transitionIter lam D n pPrev (x + δ • (v : E))) (x + δ • (v : E)) • (v : E))
    ((hf_cont.comp hv_shift).smul hv_val)
  have hi2 := hint_sphere (fun v ↦ performativeRisk ℓ D (x + δ • (v : E)) • (v : E))
    ((hcont_pr.comp hv_shift).smul hv_val)
  rw [← integral_sub hi1 hi2]
  have hpt (v : sphere (0 : E) 1) :
      ‖expectedLoss ℓ (transitionIter lam D n pPrev (x + δ • (v : E))) (x + δ • (v : E)) • (v : E) -
          performativeRisk ℓ D (x + δ • (v : E)) • (v : E)‖ ≤ L * lam ^ n * W := by
    set y := x + δ • (v : E)
    rw [← sub_smul, norm_smul, norm_eq_of_mem_sphere v, mul_one, Real.norm_eq_abs]
    have hdiff : expectedLoss ℓ (transitionIter lam D n pPrev y) y - performativeRisk ℓ D y =
        lam ^ n * (expectedLoss ℓ pPrev y - expectedLoss ℓ (D y) y) := by
      have heq := expectedLoss_transitionIter_eq hStand hlam₀ hlam₁ n hpPrev y
      rw [performativeRisk_eq_expectedLoss] at heq ⊢; linarith
    rw [hdiff, abs_mul, abs_of_nonneg (pow_nonneg hlam₀ n)]
    have hkr : |expectedLoss ℓ pPrev y - expectedLoss ℓ (D y) y| ≤
        L * wasserstein1 pPrev (D y) := by
      rw [expectedLoss_def, expectedLoss_def]
      exact abs_integral_sub_integral_le_mul_wasserstein1 hpPrev (hStand.prob_D y) hStand.L_nonneg
        fun z₁ z₂ ↦ by simpa [dist_eq_norm] using hStand.abs_loss_sub_right y z₁ z₂
    calc lam ^ n * |expectedLoss ℓ pPrev y - expectedLoss ℓ (D y) y|
        ≤ lam ^ n * (L * wasserstein1 pPrev (D y)) :=
          mul_le_mul_of_nonneg_left hkr (pow_nonneg hlam₀ n)
      _ ≤ lam ^ n * (L * W) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hW v) hStand.L_nonneg) (pow_nonneg hlam₀ n)
      _ = L * lam ^ n * W := by ring
  have hint_norm : ‖∫ v : sphere (0 : E) 1,
      (expectedLoss ℓ (transitionIter lam D n pPrev (x + δ • (v : E)))
          (x + δ • (v : E)) • (v : E) -
        performativeRisk ℓ D (x + δ • (v : E)) • (v : E)) ∂uniformSphereMeasure E‖ ≤
      L * lam ^ n * W :=
    (norm_integral_le_of_norm_le (integrable_const (L * lam ^ n * W))
      (.of_forall hpt)).trans_eq (by simp)
  calc ((finrank ℝ E : ℝ) / δ) * _
      ≤ ((finrank ℝ E : ℝ) / δ) * (L * lam ^ n * W) :=
        mul_le_mul_of_nonneg_left hint_norm (div_nonneg (Nat.cast_nonneg _) hδ.le)
    _ = ((finrank ℝ E : ℝ) / δ) * L * lam ^ n * W := by ring

omit [MeasurableSpace E] [BorelSpace E] in
/-- **Pathwise Wasserstein drift bound along Algorithm 1**. -/
theorem wasserstein1_zoDist_le {X : Set E} {r R L β ξ γ ℓStar δ lam : ℝ} {n : ℕ → ℕ}
    {η : ℕ → ℝ} {p₀ : Measure Z} {ℓ : E → Z → ℝ} {D : E → Measure Z} {x₁ : E}
    (hX : IsDecisionSet X r R) (hr : 1 ≤ r) (hStand : StandingAssumptions X ℓ D L β ξ γ)
    (hBdd : IsBoundedLossOn X ℓ ℓStar) (hα : 0 < ξ - 2 * γ * β) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hlam₀ : 0 ≤ lam) (hlam₁ : lam < 1) (hx₁ : x₁ ∈ (1 - δ) • X)
    (hp₀ : IsFiniteFirstMomentProb p₀)
    (hη_nn : ∀ s : ℕ, 1 ≤ s → 0 ≤ η s)
    (hη_le : ∀ s : ℕ, 1 ≤ s → η s ≤ 4 / (ξ - 2 * γ * β))
    (hn_pos : ∀ s : ℕ, 1 ≤ s → 1 ≤ n s) :
    ∀ (k : ℕ) (w : zoHistSpace E Z k) (v : sphere (0 : E) 1),
      wasserstein1 (zoDist X δ lam n η p₀ ℓ D x₁ k w)
        (D (zoPreIter X δ η ℓ x₁ k w + δ • (v : E))) ≤
      maxWasserstein1On X D p₀ +
        (γ / (1 - lam)) *
          (4 * (finrank ℝ E : ℝ) * ℓStar / ((ξ - 2 * γ * β) * δ) + 2 * δ) := by
  set α := ξ - 2 * γ * β
  set Δ := 4 * (finrank ℝ E : ℝ) * ℓStar / (α * δ) + 2 * δ
  have hΔ_nn : 0 ≤ Δ := by have := hBdd.nonneg; positivity
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam₁
  have hW₀_nn := maxWasserstein1On_nonneg X D p₀
  intro k
  induction k with
  | zero =>
    intro w v; rw [zoDist_zero, zoPreIter_zero]
    have hq := hX.add_smul_mem_of_one_le_r hr hδ₀.le hδ₁ hx₁ (sphere_subset_closedBall v.2)
    linarith [wasserstein1_le_maxWasserstein1On hX hStand hp₀ hq,
      mul_nonneg (div_nonneg hStand.gamma_pos.le h1lam.le) hΔ_nn]
  | succ k ih =>
    intro w v
    set x_k := zoPreIter X δ η ℓ x₁ k w.1
    set x_next := zoPreIter X δ η ℓ x₁ (k + 1) w
    set p_k := zoDist X δ lam n η p₀ ℓ D x₁ k w.1
    set q₀ := x_k + δ • (w.2.1 : E)
    set q₁ := x_next + δ • (v : E)
    have hx_k := zoPreIter_mem hX η ℓ hx₁ k w.1
    have hx_next := zoPreIter_mem hX η ℓ hx₁ (k + 1) w
    have hq₀ := hX.add_smul_mem_of_one_le_r hr hδ₀.le hδ₁ hx_k (sphere_subset_closedBall w.2.1.2)
    have hq₁ := hX.add_smul_mem_of_one_le_r hr hδ₀.le hδ₁ hx_next (sphere_subset_closedBall v.2)
    have hp_k := isFiniteFirstMomentProb_zoDist δ n η hStand hlam₀ hlam₁.le hp₀ x₁ k w.1
    have hp_next := isFiniteFirstMomentProb_zoDist δ n η hStand hlam₀ hlam₁.le hp₀ x₁ (k + 1) w
    have htri := wasserstein1_triangle hp_next (hStand.prob_D q₀) (hStand.prob_D q₁)
    rw [zoDist_succ] at htri ⊢
    have hpow : lam ^ n (k + 1) ≤ lam := by
      simpa using pow_le_pow_of_le_one hlam₀ hlam₁.le (hn_pos (k + 1) (by omega))
    have hpart1 : wasserstein1 (transitionIter lam D (n (k + 1)) p_k q₀) (D q₀) ≤
        lam * (maxWasserstein1On X D p₀ + (γ / (1 - lam)) * Δ) :=
      (wasserstein1_transitionIter_self_le hlam₀ hlam₁.le (n (k + 1)) hp_k
        (hStand.prob_D q₀)).trans
        ((mul_le_mul_of_nonneg_right hpow (wasserstein1_nonneg _ _)).trans
          (mul_le_mul_of_nonneg_left (ih w.1 w.2.1) hlam₀))
    have hstep_x : ‖x_k - x_next‖ ≤ 4 * (finrank ℝ E : ℝ) * ℓStar / (α * δ) := by
      have hproj := norm_projSet_sub_projSet_le (hX.one_sub_smul_nonempty δ)
        (hX.isClosed_one_sub_smul δ) (hX.convex_one_sub_smul δ) x_k
        (x_k - η (k + 1) • zoGradEst (finrank ℝ E) δ ℓ x_k (w.2.1 : E) w.2.2)
      rw [projSet_eq_self_of_mem hx_k,
        show x_k - (x_k - η (k + 1) • zoGradEst (finrank ℝ E) δ ℓ x_k (w.2.1 : E) w.2.2) =
          η (k + 1) • zoGradEst (finrank ℝ E) δ ℓ x_k (w.2.1 : E) w.2.2 by abel,
        norm_smul, Real.norm_of_nonneg (hη_nn (k + 1) (by omega))] at hproj
      have hgest := hBdd.norm_zoGradEst_le (finrank ℝ E) hX hr hδ₀ hδ₁ hx_k w.2.1 w.2.2
      calc ‖x_k - x_next‖
          ≤ η (k + 1) * ‖zoGradEst (finrank ℝ E) δ ℓ x_k (w.2.1 : E) w.2.2‖ := hproj
        _ ≤ (4 / α) * (((finrank ℝ E : ℝ) / δ) * ℓStar) :=
            mul_le_mul (hη_le (k + 1) (by omega)) hgest (norm_nonneg _) (by positivity)
        _ = 4 * (finrank ℝ E : ℝ) * ℓStar / (α * δ) := by field_simp [hα.ne', hδ₀.ne']
    have hstep_v : ‖δ • (w.2.1 : E) - δ • (v : E)‖ ≤ 2 * δ := by
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg hδ₀.le]
      have hv_sum : ‖(w.2.1 : E) - (v : E)‖ ≤ 2 :=
        (norm_sub_le _ _).trans_eq (by
          rw [norm_eq_of_mem_sphere w.2.1, norm_eq_of_mem_sphere v]; norm_num)
      linarith [mul_le_mul_of_nonneg_left hv_sum hδ₀.le]
    have hq_diff : ‖q₀ - q₁‖ ≤ Δ := by
      rw [show q₀ - q₁ = (x_k - x_next) + (δ • (w.2.1 : E) - δ • (v : E)) by dsimp [q₀, q₁]; abel]
      exact (norm_add_le _ _).trans (add_le_add hstep_x hstep_v)
    have hpart2 : wasserstein1 (D q₀) (D q₁) ≤ γ * Δ :=
      (hStand.wasserstein1_D_le hq₀ hq₁).trans
        (mul_le_mul_of_nonneg_left hq_diff hStand.gamma_pos.le)
    have halg : lam * (γ / (1 - lam)) * Δ + γ * Δ = (γ / (1 - lam)) * Δ := by
      field_simp [h1lam.ne']; ring
    linarith [mul_le_of_le_one_left hW₀_nn hlam₁.le]

/-- **Repaired Lemma 2 (`zo_dynamic_bias_repaired`)**: for every epoch `t = k + 1 ≥ 1` and sample
path `w` under literal `(1 - δ) • X` projection (`1 ≤ r`, `0 < δ ≤ 1`), the dynamic gradient bias
between `smoothedEpochRisk` and `smoothedRisk` at `x_{k+1}(w)` is bounded by
`(d / δ) * L * lam^(n (k + 1)) * (W̄(p₀) + (γ / (1 - lam)) * (4 d ℓ_* / (α δ) + 2 δ))`
(see `ZerothOrderRescaled.zo_dynamic_bias_rescaled` for all `r > 0`). -/
theorem zo_dynamic_bias_repaired [Nontrivial E] {X : Set E} {r R L β ξ γ G H ℓStar δ lam : ℝ}
    {n : ℕ → ℕ} {η : ℕ → ℝ} {p₀ : Measure Z} {ℓ : E → Z → ℝ} {D : E → Measure Z} {x₁ : E}
    (hX : IsDecisionSet X r R) (hr : 1 ≤ r) (hStand : StandingAssumptions X ℓ D L β ξ γ)
    (hSmooth : IsSmoothPerformativeRisk ℓ D G H) (hBdd : IsBoundedLossOn X ℓ ℓStar)
    (hα : 0 < ξ - 2 * γ * β) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hlam₀ : 0 ≤ lam) (hlam₁ : lam < 1) (hx₁ : x₁ ∈ (1 - δ) • X)
    (hp₀ : IsFiniteFirstMomentProb p₀)
    (hη : ∀ s : ℕ, 1 ≤ s → η s = 4 / ((ξ - 2 * γ * β) * (s : ℝ)))
    (hn_pos : ∀ s : ℕ, 1 ≤ s → 1 ≤ n s) (k : ℕ) (w : zoHistSpace E Z k) :
    ‖gradient (smoothedEpochRisk δ lam (n (k + 1)) (zoDist X δ lam n η p₀ ℓ D x₁ k w) ℓ D)
        (zoPreIter X δ η ℓ x₁ k w) -
      gradient (smoothedRisk δ ℓ D) (zoPreIter X δ η ℓ x₁ k w)‖ ≤
      ((finrank ℝ E : ℝ) / δ) * L * lam ^ n (k + 1) *
        (maxWasserstein1On X D p₀ +
          (γ / (1 - lam)) *
            (4 * (finrank ℝ E : ℝ) * ℓStar / ((ξ - 2 * γ * β) * δ) + 2 * δ)) := by
  have hη_nn (s : ℕ) (hs : 1 ≤ s) : 0 ≤ η s := by rw [hη s hs]; positivity
  have hη_le (s : ℕ) (hs : 1 ≤ s) : η s ≤ 4 / (ξ - 2 * γ * β) := by
    rw [hη s hs]
    have hs1 : (1 : ℝ) ≤ (s : ℝ) := Nat.one_le_cast.mpr hs
    exact div_le_div_of_nonneg_left (by norm_num) hα (by nlinarith)
  exact norm_gradient_smoothedEpochRisk_sub_smoothedRisk_le_of_bound (n (k + 1)) hStand hSmooth
    hδ₀ hlam₀ hlam₁.le (isFiniteFirstMomentProb_zoDist δ n η hStand hlam₀ hlam₁.le hp₀ x₁ k w)
    (zoPreIter X δ η ℓ x₁ k w)
    (wasserstein1_zoDist_le hX hr hStand hBdd hα hδ₀ hδ₁ hlam₀ hlam₁ hx₁ hp₀ hη_nn hη_le hn_pos k w)

end DynamicBias

/-! ### 3. Repaired Theorem 1 (expected convergence rate) and Repaired Corollary 1 -/

section ConvergenceAndComplexity

variable {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [BorelSpace Z]
  [SecondCountableTopology Z] in
/-- Convex-geometric bound `(ξ - 2 * γ * β) * ‖w‖ ≤ 4 * ℓStar` for every `w ∈ X` when `1 ≤ r`. -/
theorem alpha_mul_norm_le_four_mul_ellStar [CompleteSpace E] {X : Set E}
    {r R L β ξ γ ℓStar : ℝ} {ℓ : E → Z → ℝ} {D : E → Measure Z}
    (hX : IsDecisionSet X r R) (hr : 1 ≤ r) (hStand : StandingAssumptions X ℓ D L β ξ γ)
    (hBdd : IsBoundedLossOn X ℓ ℓStar) {w : E} (hw : w ∈ X) :
    (ξ - 2 * γ * β) * ‖w‖ ≤ 4 * ℓStar := by
  have h2γβ : 0 ≤ 2 * γ * β :=
    mul_nonneg (mul_nonneg zero_le_two hStand.gamma_pos.le) hStand.beta_nonneg
  by_cases hw0 : w = 0
  · subst hw0; rw [norm_zero, mul_zero]; linarith [hBdd.nonneg]
  · have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have hr_pos := hX.r_pos
    have hsum_pos : 0 < ‖w‖ + r := by positivity
    set y : E := -(r / ‖w‖) • w
    have hy_mem : y ∈ X := hX.closedBall_subset (by
      rw [Metric.mem_closedBall, dist_zero_right]
      dsimp only [y]
      rw [norm_smul, norm_neg, Real.norm_of_nonneg (div_nonneg hr_pos.le hnw.le),
        div_mul_cancel₀ _ hnw.ne'])
    set a := r / (‖w‖ + r)
    set b := ‖w‖ / (‖w‖ + r)
    have ha : 0 ≤ a := div_nonneg hr_pos.le hsum_pos.le
    have hb : 0 ≤ b := div_nonneg hnw.le hsum_pos.le
    have hab : a + b = 1 := by dsimp [a, b]; field_simp [hsum_pos.ne']; ring
    have hcomb : a • w + b • y = 0 := by
      have hcoef : a - b * (r / ‖w‖) = 0 := by
        dsimp [a, b]; field_simp [hnw.ne', hsum_pos.ne']; ring
      calc a • w + b • y = (a - b * (r / ‖w‖)) • w := by dsimp [y]; module
        _ = 0 := by rw [hcoef, zero_smul]
    have hdiff_norm : ‖w - y‖ = ‖w‖ + r := by
      have hw_sub : w - y = ((‖w‖ + r) / ‖w‖) • w := by
        have hcoef : 1 + r / ‖w‖ = (‖w‖ + r) / ‖w‖ := by field_simp [hnw.ne']
        calc w - y = (1 + r / ‖w‖) • w := by dsimp [y]; module
          _ = ((‖w‖ + r) / ‖w‖) • w := by rw [hcoef]
      rw [hw_sub, norm_smul, Real.norm_of_nonneg (div_nonneg hsum_pos.le hnw.le),
        div_mul_cancel₀ _ hnw.ne']
    have _ : IsProbabilityMeasure (D 0) := (hStand.prob_D 0).isProbabilityMeasure
    obtain ⟨z₀⟩ := nonempty_of_isProbabilityMeasure (D 0)
    have hsc := (hStand.strongConvexOn z₀).2 hw hy_mem ha hb hab
    rw [hcomb, hdiff_norm, smul_eq_mul, smul_eq_mul] at hsc
    dsimp only at hsc
    have hprod : a * b * (ξ / 2 * (‖w‖ + r) ^ 2) = ξ * r * ‖w‖ / 2 := by
      dsimp [a, b]; field_simp [hsum_pos.ne']
    rw [hprod] at hsc
    have h0_ge : -ℓStar ≤ ℓ 0 z₀ := (abs_le.mp (hBdd.abs_le hX.zero_mem z₀)).1
    have hw_le : ℓ w z₀ ≤ ℓStar := (abs_le.mp (hBdd.abs_le hw z₀)).2
    have hy_le : ℓ y z₀ ≤ ℓStar := (abs_le.mp (hBdd.abs_le hy_mem z₀)).2
    have hlin : a * ℓ w z₀ + b * ℓ y z₀ ≤ ℓStar := by
      calc a * ℓ w z₀ + b * ℓ y z₀ ≤ a * ℓStar + b * ℓStar :=
            add_le_add (mul_le_mul_of_nonneg_left hw_le ha) (mul_le_mul_of_nonneg_left hy_le hb)
        _ = ℓStar := by linear_combination ℓStar * hab
    have hξrw : ξ * r * ‖w‖ ≤ 4 * ℓStar := by linarith
    have hξw : ξ * ‖w‖ ≤ ξ * r * ‖w‖ := by
      have := mul_le_mul_of_nonneg_left hr hStand.xi_pos.le
      simpa [mul_one] using mul_le_mul_of_nonneg_right this hnw.le
    exact (mul_le_mul_of_nonneg_right (by linarith) hnw.le).trans (hξw.trans hξrw)

omit [MeasurableSpace E] [BorelSpace E] [BorelSpace Z] [SecondCountableTopology Z] in
/-- Strictly positive loss bound `0 < ℓStar` whenever `[Nontrivial E]` and `1 ≤ r`. -/
theorem ellStar_pos_of_nontrivial [Nontrivial E] {X : Set E} {r R L β ξ γ ℓStar : ℝ}
    {ℓ : E → Z → ℝ} {D : E → Measure Z} (hX : IsDecisionSet X r R) (hr : 1 ≤ r)
    (hStand : StandingAssumptions X ℓ D L β ξ γ) (hBdd : IsBoundedLossOn X ℓ ℓStar)
    (hα : 0 < ξ - 2 * γ * β) : 0 < ℓStar := by
  obtain ⟨u, hu⟩ := exists_norm_eq E one_pos.le
  have hru_mem : r • u ∈ X := hX.closedBall_subset (by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hX.r_pos.le, hu,
      mul_one])
  have hbound := alpha_mul_norm_le_four_mul_ellStar hX hr hStand hBdd hru_mem
  rw [norm_smul, Real.norm_of_nonneg hX.r_pos.le, hu, mul_one] at hbound
  linarith [mul_pos hα hX.r_pos]

omit [MeasurableSpace E] [BorelSpace E] [BorelSpace Z] [SecondCountableTopology Z] in
/-- Strictly positive Lipschitz constant `0 < L` whenever `[Nontrivial E]`. -/
theorem L_pos_of_nontrivial [Nontrivial E] {X : Set E} {r R L β ξ γ : ℝ}
    {ℓ : E → Z → ℝ} {D : E → Measure Z} (hX : IsDecisionSet X r R)
    (hStand : StandingAssumptions X ℓ D L β ξ γ) : 0 < L := by
  obtain ⟨u, hu⟩ := exists_norm_eq E one_pos.le
  have hr_pos := hX.r_pos
  have hx₁ : r • u ∈ X := hX.closedBall_subset (by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hr_pos.le, hu,
      mul_one])
  have hx₂ : -(r • u) ∈ X := hX.closedBall_subset (by
    rw [Metric.mem_closedBall, dist_zero_right, norm_neg, norm_smul, Real.norm_of_nonneg hr_pos.le,
      hu, mul_one])
  have _ : IsProbabilityMeasure (D 0) := (hStand.prob_D 0).isProbabilityMeasure
  obtain ⟨z₀⟩ := nonempty_of_isProbabilityMeasure (D 0)
  have hsc := (hStand.strongConvexOn z₀).2 hx₁ hx₂ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [show (1 / 2 : ℝ) • (r • u) + (1 / 2 : ℝ) • -(r • u) = 0 by module,
    show r • u - -(r • u) = (2 * r) • u by module, norm_smul,
    Real.norm_of_nonneg (by positivity), hu, mul_one, smul_eq_mul, smul_eq_mul] at hsc
  dsimp only at hsc
  have hlip1 := hStand.abs_loss_sub_left (r • u) 0 z₀
  have hlip2 := hStand.abs_loss_sub_left (-(r • u)) 0 z₀
  rw [sub_zero, norm_smul, Real.norm_of_nonneg hr_pos.le, hu, mul_one] at hlip1
  rw [sub_zero, norm_neg, norm_smul, Real.norm_of_nonneg hr_pos.le, hu, mul_one] at hlip2
  have hpos : 0 < (1 / 2 : ℝ) * (1 / 2) * (ξ / 2 * (2 * r) ^ 2) := by
    have := hStand.xi_pos; positivity
  exact pos_of_mul_pos_left
    (by linarith [(le_abs_self _).trans hlip1, (le_abs_self _).trans hlip2] : 0 < L * r) hr_pos.le

omit [SecondCountableTopology Z] in
/-- Square-integrability of `zoIter X δ η ℓ x₁ t - y` under `zoPathLaw`. -/
theorem integrable_sq_zoIter [Nontrivial E] {X : Set E} {r R L β ξ γ δ lam : ℝ}
    {n : ℕ → ℕ} {η : ℕ → ℝ} {p₀ : Measure Z} {ℓ : E → Z → ℝ} {D : E → Measure Z} {x₁ : E}
    (hX : IsDecisionSet X r R) (hStand : StandingAssumptions X ℓ D L β ξ γ)
    (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1) (hx₁ : x₁ ∈ (1 - δ) • X)
    (hp₀ : IsFiniteFirstMomentProb p₀)
    (hm : ∀ k : ℕ, Measurable (zoObsMeasureMap X δ lam n η p₀ ℓ D x₁ k))
    (t : ℕ) (y : E) :
    Integrable (fun w ↦ ‖zoIter X δ η ℓ x₁ t w - y‖ ^ 2)
      (zoPathLaw X δ lam n η p₀ ℓ D x₁ t) := by
  have _ := isProbabilityMeasure_zoPathLaw hStand hlam₀ hlam₁ hp₀ hm t
  have hsmul_cont : Continuous (fun x : E ↦ (1 - δ) • x) := by fun_prop
  obtain ⟨M_S, hM_S⟩ := (hX.isCompact.image hsmul_cont).isBounded.exists_norm_le
  have hmeas : Measurable (zoIter X δ η ℓ x₁ t) := by
    cases t with
    | zero => exact measurable_const
    | succ k => exact (measurable_zoPreIter δ η hX hStand x₁ k).comp measurable_fst
  refine Integrable.of_bound (((hmeas.sub measurable_const).norm).pow_const 2).aestronglyMeasurable
    ((M_S + ‖y‖) ^ 2) (.of_forall fun w ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _)
    ((norm_sub_le _ _).trans (add_le_add (hM_S _ (zoIter_mem hX η ℓ hx₁ t w)) le_rfl)) 2

/-- **General expected squared-distance contraction to a strongly convex minimizer on
`(1 - δ) • X`**. -/
theorem zo_expected_sq_dist_le [Nontrivial E] {X : Set E} {r R L β ξ γ G H δ lam μ_sc G_est : ℝ}
    {n : ℕ → ℕ} {η : ℕ → ℝ} {p₀ : Measure Z} {ℓ : E → Z → ℝ} {D : E → Measure Z}
    {x₁ xBar : E}
    (hX : IsDecisionSet X r R) (hStand : StandingAssumptions X ℓ D L β ξ γ)
    (hSmooth : IsSmoothPerformativeRisk ℓ D G H)
    (hδ : 0 < δ) (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1)
    (hx₁ : x₁ ∈ (1 - δ) • X) (hp₀ : IsFiniteFirstMomentProb p₀)
    (hm : ∀ k : ℕ, Measurable (zoObsMeasureMap X δ lam n η p₀ ℓ D x₁ k))
    (hμ : 0 < μ_sc) (hGest : 0 < G_est)
    (hsc : StrongConvexOn ((1 - δ) • X) μ_sc (smoothedRisk δ ℓ D))
    (hopt : Performative.IsFirstOrderOptimalOn ((1 - δ) • X)
      (gradient (smoothedRisk δ ℓ D)) xBar)
    (hη : ∀ s : ℕ, 1 ≤ s → η s = 2 / (μ_sc * (s : ℝ)))
    (hest_le : ∀ (k : ℕ) (w₀ : zoHistSpace E Z k) (v : sphere (0 : E) 1) (z : Z),
      ‖zoGradEst (finrank ℝ E) δ ℓ (zoPreIter X δ η ℓ x₁ k w₀) (v : E) z‖ ≤ G_est)
    (hbias_le : ∀ (k : ℕ) (w₀ : zoHistSpace E Z k),
      ‖gradient (smoothedEpochRisk δ lam (n (k + 1)) (zoDist X δ lam n η p₀ ℓ D x₁ k w₀) ℓ D)
          (zoPreIter X δ η ℓ x₁ k w₀) -
        gradient (smoothedRisk δ ℓ D) (zoPreIter X δ η ℓ x₁ k w₀)‖ ^ 2 ≤
      η (k + 1) * μ_sc * G_est ^ 2) :
    ∀ t : ℕ, 1 ≤ t →
      (∫ w, ‖zoIter X δ η ℓ x₁ t w - xBar‖ ^ 2
          ∂zoPathLaw X δ lam n η p₀ ℓ D x₁ t) ≤
        max (‖x₁ - xBar‖ ^ 2) (16 * G_est ^ 2 / μ_sc ^ 2) / (t : ℝ) := by
  have hprob (t : ℕ) : IsProbabilityMeasure (zoPathLaw X δ lam n η p₀ ℓ D x₁ t) :=
    isProbabilityMeasure_zoPathLaw hStand hlam₀ hlam₁ hp₀ hm t
  have hS_closed := hX.isClosed_one_sub_smul δ
  have hS_conv := hX.convex_one_sub_smul δ
  have hS_ne := hX.one_sub_smul_nonempty δ
  have hsmul_cont : Continuous (fun x : E ↦ (1 - δ) • x) := by fun_prop
  obtain ⟨M_S, hM_S⟩ := (hX.isCompact.image hsmul_cont).isBounded.exists_norm_le
  have hint_pre (k : ℕ) :
      Integrable (fun w ↦ ‖zoPreIter X δ η ℓ x₁ k w - xBar‖ ^ 2)
        (zoPathLaw X δ lam n η p₀ ℓ D x₁ k) := by
    have _ := hprob k
    have hmeas : Measurable (fun w ↦ ‖zoPreIter X δ η ℓ x₁ k w - xBar‖ ^ 2) :=
      (((measurable_zoPreIter δ η hX hStand x₁ k).sub measurable_const).norm).pow_const 2
    refine Integrable.of_bound hmeas.aestronglyMeasurable ((M_S + ‖xBar‖) ^ 2)
      (.of_forall fun w ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((norm_sub_le _ _).trans (add_le_add (hM_S _ (zoPreIter_mem hX η ℓ hx₁ k w)) le_rfl)) 2
  have hiter_eq_pre (k : ℕ) :
      (∫ w, ‖zoIter X δ η ℓ x₁ (k + 1) w - xBar‖ ^ 2
          ∂zoPathLaw X δ lam n η p₀ ℓ D x₁ (k + 1)) =
      (∫ w₀, ‖zoPreIter X δ η ℓ x₁ k w₀ - xBar‖ ^ 2
          ∂zoPathLaw X δ lam n η p₀ ℓ D x₁ k) := by
    have _ : IsProbabilityMeasure (uniformSphereMeasure E) := inferInstance
    rw [integral_zoPathLaw_succ hStand hlam₀ hlam₁ hp₀ hm k
      (integrable_sq_zoIter hX hStand hlam₀ hlam₁ hx₁ hp₀ hm (k + 1) xBar)]
    refine integral_congr_ae (.of_forall fun w₀ ↦ ?_)
    have hz_eq (v : sphere (0 : E) 1) :
        (∫ z, ‖zoIter X δ η ℓ x₁ (k + 1) (w₀, (v, z)) - xBar‖ ^ 2
          ∂transitionIter lam D (n (k + 1))
            (zoDist X δ lam n η p₀ ℓ D x₁ k w₀) (zoPreIter X δ η ℓ x₁ k w₀ + δ • (v : E))) =
        ‖zoPreIter X δ η ℓ x₁ k w₀ - xBar‖ ^ 2 := by
      have _ : IsProbabilityMeasure (transitionIter lam D (n (k + 1))
          (zoDist X δ lam n η p₀ ℓ D x₁ k w₀) (zoPreIter X δ η ℓ x₁ k w₀ + δ • (v : E))) :=
        (isFiniteFirstMomentProb_transitionIter hlam₀ hlam₁ (n (k + 1))
          (isFiniteFirstMomentProb_zoDist δ n η hStand hlam₀ hlam₁ hp₀ x₁ k w₀)
          (hStand.prob_D _)).isProbabilityMeasure
      change (∫ _z, ‖zoPreIter X δ η ℓ x₁ k w₀ - xBar‖ ^ 2 ∂_) = _
      rw [integral_const, probReal_univ, one_smul]
    simp_rw [hz_eq]
    rw [integral_const, probReal_univ, one_smul]
  let Dseq : ℕ → ℝ := fun s ↦
    ∫ w, ‖zoIter X δ η ℓ x₁ s w - xBar‖ ^ 2 ∂zoPathLaw X δ lam n η p₀ ℓ D x₁ s
  have hD_nn (s : ℕ) (_ : 1 ≤ s) : 0 ≤ Dseq s := integral_nonneg fun _ ↦ sq_nonneg _
  have hD1 : Dseq 1 = ‖x₁ - xBar‖ ^ 2 := by
    have _ := hprob 0
    dsimp [Dseq]; rw [hiter_eq_pre 0]
    simp_rw [zoPreIter_zero]
    rw [integral_const, probReal_univ, one_smul]
  set a := 8 * G_est ^ 2 / μ_sc ^ 2
  have ha_pos : 0 < a := by positivity
  have hloss_cont := continuous_uncurry_loss hStand
  have hrec (s : ℕ) (hs : 1 ≤ s) :
      Dseq (s + 1) ≤ (1 - 2 / ((s : ℝ) + 0)) * Dseq s + a / ((s : ℝ) + 0) ^ 2 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
    dsimp [Dseq]; rw [hiter_eq_pre (k + 1), hiter_eq_pre k]
    have _ := hprob k
    have _ := isMarkovKernel_zoObsKernel hStand hlam₀ hlam₁ hp₀ (hm k)
    let κ₁ := Kernel.const (zoHistSpace E Z k) (uniformSphereMeasure E)
    let κ := κ₁ ⊗ₖ zoObsKernel X δ lam n η p₀ ℓ D x₁ k (hm k)
    have hpre1 := hint_pre (k + 1)
    dsimp only [zoHistSpace, instMeasurableSpaceZoHistSpace] at hpre1 ⊢
    rw [zoPathLaw_succ_eq_compProd_kernel (hm k)] at hpre1 ⊢
    rw [Measure.integral_compProd hpre1]
    set η_s := η (k + 1)
    have hη_eq : η_s = 2 / (μ_sc * ((k + 1 : ℕ) : ℝ)) := hη (k + 1) (by omega)
    have hs_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hη_pos : 0 < η_s := by rw [hη_eq]; positivity
    have hstep_pt (w₀ : zoHistSpace E Z k) :
        (∫ vz, ‖zoPreIter X δ η ℓ x₁ (k + 1) (w₀, vz) - xBar‖ ^ 2 ∂κ w₀) ≤
        (1 - 2 / ((k + 1 : ℕ) : ℝ)) * ‖zoPreIter X δ η ℓ x₁ k w₀ - xBar‖ ^ 2 +
          a / ((k + 1 : ℕ) : ℝ) ^ 2 := by
      have _ : IsProbabilityMeasure (κ w₀) := IsMarkovKernel.isProbabilityMeasure w₀
      set x_s := zoPreIter X δ η ℓ x₁ k w₀
      set p_prev := zoDist X δ lam n η p₀ ℓ D x₁ k w₀
      have hx_s := zoPreIter_mem hX η ℓ hx₁ k w₀
      have hp_prev := isFiniteFirstMomentProb_zoDist δ n η hStand hlam₀ hlam₁ hp₀ x₁ k w₀
      have hxBar_self : projSet ((1 - δ) • X) xBar = xBar := projSet_eq_self_of_mem hopt.1
      have hpt (vz : sphere (0 : E) 1 × Z) :
          ‖zoPreIter X δ η ℓ x₁ (k + 1) (w₀, vz) - xBar‖ ^ 2 ≤
            ‖x_s - xBar‖ ^ 2 -
              2 * η_s * ((innerSL ℝ (x_s - xBar))
                (zoGradEst (finrank ℝ E) δ ℓ x_s (vz.1 : E) vz.2)) +
              η_s ^ 2 * G_est ^ 2 := by
        change ‖projSet ((1 - δ) • X)
            (x_s - η_s • zoGradEst (finrank ℝ E) δ ℓ x_s (vz.1 : E) vz.2) - xBar‖ ^ 2 ≤ _
        rw [innerSL_apply_apply, real_inner_comm]
        have hne := norm_projSet_sub_projSet_le hS_ne hS_closed hS_conv
          (x_s - η_s • zoGradEst (finrank ℝ E) δ ℓ x_s (vz.1 : E) vz.2) xBar
        rw [hxBar_self] at hne
        have hsq_le : ‖projSet ((1 - δ) • X)
            (x_s - η_s • zoGradEst (finrank ℝ E) δ ℓ x_s (vz.1 : E) vz.2) - xBar‖ ^ 2 ≤
            ‖(x_s - xBar) - η_s • zoGradEst (finrank ℝ E) δ ℓ x_s (vz.1 : E) vz.2‖ ^ 2 := by
          rw [show x_s - η_s • zoGradEst (finrank ℝ E) δ ℓ x_s (vz.1 : E) vz.2 - xBar =
            (x_s - xBar) - η_s • zoGradEst (finrank ℝ E) δ ℓ x_s (vz.1 : E) vz.2 by abel] at hne
          exact pow_le_pow_left₀ (norm_nonneg _) hne 2
        have hexp : ‖(x_s - xBar) - η_s • zoGradEst (finrank ℝ E) δ ℓ x_s (vz.1 : E) vz.2‖ ^ 2 =
            ‖x_s - xBar‖ ^ 2 -
              2 * η_s * ⟪zoGradEst (finrank ℝ E) δ ℓ x_s (vz.1 : E) vz.2, x_s - xBar⟫_ℝ +
              η_s ^ 2 * ‖zoGradEst (finrank ℝ E) δ ℓ x_s (vz.1 : E) vz.2‖ ^ 2 := by
          rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hη_pos.le,
            real_inner_smul_right, real_inner_comm]; ring
        have hgest_sq := pow_le_pow_left₀ (norm_nonneg _) (hest_le k w₀ vz.1 vz.2) 2
        linarith [mul_le_mul_of_nonneg_left hgest_sq (sq_nonneg η_s)]
      have hlhs_int : Integrable
          (fun vz ↦ ‖zoPreIter X δ η ℓ x₁ (k + 1) (w₀, vz) - xBar‖ ^ 2) (κ w₀) := by
        have hm_vz : Measurable (fun vz : sphere (0 : E) 1 × Z ↦
            ‖zoPreIter X δ η ℓ x₁ (k + 1) (w₀, vz) - xBar‖ ^ 2) :=
          ((((measurable_zoPreIter δ η hX hStand x₁ (k + 1)).comp
            (measurable_const.prodMk measurable_id)).sub measurable_const).norm).pow_const 2
        refine Integrable.of_bound hm_vz.aestronglyMeasurable ((M_S + ‖xBar‖) ^ 2)
          (.of_forall fun vz ↦ ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
          (add_le_add (hM_S _ (zoPreIter_mem hX η ℓ hx₁ (k + 1) (w₀, vz))) le_rfl)) 2
      have hgest_int : Integrable
          (fun vz : sphere (0 : E) 1 × Z ↦ zoGradEst (finrank ℝ E) δ ℓ x_s (vz.1 : E) vz.2)
          (κ w₀) := by
        have hv_m : Measurable (fun vz : sphere (0 : E) 1 × Z ↦ (vz.1 : E)) :=
          measurable_subtype_coe.comp measurable_fst
        have hm_g : Measurable
            (fun vz : sphere (0 : E) 1 × Z ↦ zoGradEst (finrank ℝ E) δ ℓ x_s (vz.1 : E) vz.2) := by
          simp_rw [zoGradEst_def]
          exact ((hloss_cont.measurable.comp
            ((measurable_const.add (hv_m.const_smul δ)).prodMk measurable_snd)).smul
            hv_m).const_smul _
        exact Integrable.of_bound hm_g.aestronglyMeasurable G_est
          (.of_forall fun vz ↦ hest_le k w₀ vz.1 vz.2)
      have hmono := integral_mono_ae hlhs_int
        ((integrable_const _).sub
          (((innerSL ℝ (x_s - xBar)).integrable_comp hgest_int).const_mul (2 * η_s)) |>.add
          (integrable_const _)) (.of_forall fun vz ↦ hpt vz)
      have h_unbiased : (∫ vz, zoGradEst (finrank ℝ E) δ ℓ x_s (vz.1 : E) vz.2 ∂κ w₀) =
          gradient (smoothedEpochRisk δ lam (n (k + 1)) p_prev ℓ D) x_s := by
        rw [ProbabilityTheory.integral_compProd hgest_int]
        exact integral_zoGradEst_eq_gradient_smoothedEpochRisk (n (k + 1)) hStand hSmooth hδ
          hlam₀ hlam₁ hp_prev x_s
      have hlin_in : (∫ vz, (innerSL ℝ (x_s - xBar))
          (zoGradEst (finrank ℝ E) δ ℓ x_s (vz.1 : E) vz.2) ∂κ w₀) =
          ⟪gradient (smoothedEpochRisk δ lam (n (k + 1)) p_prev ℓ D) x_s, x_s - xBar⟫_ℝ := by
        have hcomm : (∫ vz, (innerSL ℝ (x_s - xBar))
            (zoGradEst (finrank ℝ E) δ ℓ x_s (vz.1 : E) vz.2) ∂κ w₀) =
            (innerSL ℝ (x_s - xBar)) (∫ vz, zoGradEst (finrank ℝ E) δ ℓ x_s (vz.1 : E) vz.2
              ∂κ w₀) :=
          (innerSL ℝ (x_s - xBar)).integral_comp_comm hgest_int
        rw [hcomm, h_unbiased, innerSL_apply_apply, real_inner_comm]
      rw [integral_add' ((integrable_const _).sub
            (((innerSL ℝ (x_s - xBar)).integrable_comp hgest_int).const_mul (2 * η_s)))
            (integrable_const _),
        integral_sub' (integrable_const _)
          (((innerSL ℝ (x_s - xBar)).integrable_comp hgest_int).const_mul (2 * η_s)),
        integral_const_mul, hlin_in, integral_const, integral_const, probReal_univ, one_smul,
        one_smul] at hmono
      set g_ep := gradient (smoothedEpochRisk δ lam (n (k + 1)) p_prev ℓ D) x_s
      set g_sm := gradient (smoothedRisk δ ℓ D) x_s
      set e_s := g_ep - g_sm
      have htan := (strongConvexOn_iff_tangent_le_of_hasGradientAt hS_conv
        (fun z _ ↦ (differentiable_smoothedRisk hSmooth δ z).hasGradientAt)).mp hsc
      have htan1 := htan xBar hopt.1 x_s hx_s
      have htan2 := htan x_s hx_s xBar hopt.1
      rw [norm_sub_rev xBar x_s, show xBar - x_s = -(x_s - xBar) by abel, inner_neg_right] at htan2
      have hg_sm_lb : μ_sc * ‖x_s - xBar‖ ^ 2 ≤ ⟪g_sm, x_s - xBar⟫_ℝ := by
        linarith [hopt.2 x_s hx_s]
      have hyoung : -2 * η_s * ⟪e_s, x_s - xBar⟫_ℝ ≤
          (η_s / μ_sc) * ‖e_s‖ ^ 2 + (η_s * μ_sc) * ‖x_s - xBar‖ ^ 2 := by
        have hcs : -⟪e_s, x_s - xBar⟫_ℝ ≤ ‖e_s‖ * ‖x_s - xBar‖ := by
          rw [← inner_neg_left]; exact (real_inner_le_norm _ _).trans_eq (by rw [norm_neg])
        have h2ab : μ_sc * (2 * (‖e_s‖ * ‖x_s - xBar‖)) ≤
            ‖e_s‖ ^ 2 + μ_sc ^ 2 * ‖x_s - xBar‖ ^ 2 := by
          nlinarith [sq_nonneg (‖e_s‖ - μ_sc * ‖x_s - xBar‖)]
        have h2ab' : 2 * (‖e_s‖ * ‖x_s - xBar‖) ≤
            ‖e_s‖ ^ 2 / μ_sc + μ_sc * ‖x_s - xBar‖ ^ 2 := by
          have hdiv := div_le_div_of_nonneg_right h2ab hμ.le
          have h1 : μ_sc * (2 * (‖e_s‖ * ‖x_s - xBar‖)) / μ_sc =
              2 * (‖e_s‖ * ‖x_s - xBar‖) := mul_div_cancel_left₀ _ hμ.ne'
          have h2 : (‖e_s‖ ^ 2 + μ_sc ^ 2 * ‖x_s - xBar‖ ^ 2) / μ_sc =
              ‖e_s‖ ^ 2 / μ_sc + μ_sc * ‖x_s - xBar‖ ^ 2 := by field_simp [hμ.ne']
          rwa [h1, h2] at hdiv
        calc -2 * η_s * ⟪e_s, x_s - xBar⟫_ℝ
            = η_s * (2 * (-⟪e_s, x_s - xBar⟫_ℝ)) := by ring
          _ ≤ η_s * (2 * (‖e_s‖ * ‖x_s - xBar‖)) :=
              mul_le_mul_of_nonneg_left (by linarith) hη_pos.le
          _ ≤ η_s * (‖e_s‖ ^ 2 / μ_sc + μ_sc * ‖x_s - xBar‖ ^ 2) :=
              mul_le_mul_of_nonneg_left h2ab' hη_pos.le
          _ = (η_s / μ_sc) * ‖e_s‖ ^ 2 + (η_s * μ_sc) * ‖x_s - xBar‖ ^ 2 := by ring
      have hgep_split : ⟪g_ep, x_s - xBar⟫_ℝ = ⟪g_sm, x_s - xBar⟫_ℝ + ⟪e_s, x_s - xBar⟫_ℝ := by
        rw [show g_ep = g_sm + e_s by dsimp [e_s]; abel, inner_add_left]
      have hbias_term : (η_s / μ_sc) * ‖e_s‖ ^ 2 ≤ η_s ^ 2 * G_est ^ 2 :=
        (mul_le_mul_of_nonneg_left (hbias_le k w₀) (div_nonneg hη_pos.le hμ.le)).trans_eq
          (by dsimp only [η_s]; field_simp [hμ.ne'])
      have hcoef1 : (1 - 2 / ((k + 1 : ℕ) : ℝ)) * ‖x_s - xBar‖ ^ 2 =
          ‖x_s - xBar‖ ^ 2 - η_s * μ_sc * ‖x_s - xBar‖ ^ 2 := by
        rw [hη_eq]; field_simp [hμ.ne', hs_pos.ne']
      have hcoef2 : a / ((k + 1 : ℕ) : ℝ) ^ 2 = 2 * η_s ^ 2 * G_est ^ 2 := by
        dsimp [a]; rw [hη_eq]; field_simp [hμ.ne', hs_pos.ne']; ring
      rw [hgep_split] at hmono
      rw [hcoef1, hcoef2]
      linarith [mul_le_mul_of_nonneg_left hg_sm_lb hη_pos.le]
    have hlhs_w : Integrable
        (fun w₀ ↦ ∫ vz, ‖zoPreIter X δ η ℓ x₁ (k + 1) (w₀, vz) - xBar‖ ^ 2 ∂κ w₀)
        (zoPathLaw X δ lam n η p₀ ℓ D x₁ k) := by
      simpa [Real.norm_of_nonneg (sq_nonneg _)] using
        ((Measure.integrable_compProd_iff hpre1.aestronglyMeasurable).mp hpre1).2
    have hmono_w := integral_mono_ae hlhs_w
      (((hint_pre k).const_mul _).add (integrable_const _)) (.of_forall hstep_pt)
    rw [integral_add' ((hint_pre k).const_mul _) (integrable_const _),
      integral_const_mul, integral_const, probReal_univ, one_smul] at hmono_w
    simpa [add_zero] using hmono_w
  intro t ht
  have htech := technical_convergence_repaired hD_nn le_rfl ha_pos hrec t ht
  rw [add_zero, one_mul, hD1, show 2 * a = 16 * G_est ^ 2 / μ_sc ^ 2 by dsimp [a]; ring,
    add_zero] at htech
  exact htech

/-- **Repaired Theorem 1 (`zo_convergence_repaired`)**: under `1 ≤ r`, `0 < δ ≤ 1`,
`H * δ ≤ (ξ - 2 * γ * β) / 2`, `0 < lam < 1`, `x₁ ∈ (1 - δ) • X`, `η t = 4 / (α t)`, `1 ≤ n t`,
and the repaired epoch-length lower bound (restoring `d / δ` and geometric drift), Algorithm 1
under literal `(1 - δ) • X` projection achieves the `O(d^2 / (t α^2 δ^2) + δ^2)` expected
squared distance to `performativeOpt X ℓ D` (see `ZerothOrderRescaled.zo_convergence_rescaled`
for all `r > 0`). -/
theorem zo_convergence_repaired [Nontrivial E] {X : Set E} {r R L β ξ γ G H ℓStar δ lam : ℝ}
    {n : ℕ → ℕ} {η : ℕ → ℝ} {p₀ : Measure Z} {ℓ : E → Z → ℝ} {D : E → Measure Z} {x₁ : E}
    (hX : IsDecisionSet X r R) (hr : 1 ≤ r) (hStand : StandingAssumptions X ℓ D L β ξ γ)
    (hMix : IsMixtureDominant X ℓ D) (hSmooth : IsSmoothPerformativeRisk ℓ D G H)
    (hBdd : IsBoundedLossOn X ℓ ℓStar) (hα : 0 < ξ - 2 * γ * β)
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (hδH : H * δ ≤ (ξ - 2 * γ * β) / 2)
    (hlam₀ : 0 < lam) (hlam₁ : lam < 1)
    (hx₁ : x₁ ∈ (1 - δ) • X) (hp₀ : IsFiniteFirstMomentProb p₀)
    (hη : ∀ t : ℕ, 1 ≤ t → η t = 4 / ((ξ - 2 * γ * β) * (t : ℝ)))
    (hn_pos : ∀ t : ℕ, 1 ≤ t → 1 ≤ n t)
    (hn : ∀ t : ℕ, 1 ≤ t →
      Real.log ((((finrank ℝ E : ℝ) / δ) *
          (maxWasserstein1On X D p₀ +
            (γ / (1 - lam)) *
              (4 * (finrank ℝ E : ℝ) * ℓStar / ((ξ - 2 * γ * β) * δ) + 2 * δ))) /
        Real.sqrt (η t * ((ξ - 2 * γ * β) / L ^ 2) *
          (ℓStar ^ 2 * (finrank ℝ E : ℝ) ^ 2 / (4 * δ ^ 2)))) /
        Real.log (1 / lam) ≤ (n t : ℝ)) :
    ∀ t : ℕ, 1 ≤ t →
      (∫ w, ‖zoIter X δ η ℓ x₁ t w - performativeOpt X ℓ D‖ ^ 2
          ∂zoPathLaw X δ lam n η p₀ ℓ D x₁ t) ≤
        2 * max ((ξ - 2 * γ * β) ^ 2 * δ ^ 2 * ‖x₁ - perturbedOpt X δ ℓ D‖ ^ 2)
            (64 * (finrank ℝ E : ℝ) ^ 2 * ℓStar ^ 2) /
          ((t : ℝ) * (ξ - 2 * γ * β) ^ 2 * δ ^ 2) +
        2 * δ ^ 2 * ((1 + G / (ξ - 2 * γ * β)) * ‖performativeOpt X ℓ D‖ +
          G / (ξ - 2 * γ * β)) ^ 2 := by
  set α := ξ - 2 * γ * β
  set d : ℝ := (finrank ℝ E : ℝ)
  have hd_pos : 0 < d := Nat.cast_pos.mpr Module.finrank_pos
  have hL_pos : 0 < L := L_pos_of_nontrivial hX hStand
  have hℓ_pos : 0 < ℓStar := ellStar_pos_of_nontrivial hX hr hStand hBdd hα
  have hδH_lt : H * δ < α := by linarith
  have hm := measurable_zoObsMeasureMap_of_le_one n η p₀ hX hr hStand hδ₀.le hδ₁ hlam₀.le hlam₁.le
    hx₁
  set xBar := perturbedOpt X δ ℓ D
  set xStar := performativeOpt X ℓ D
  have hscX := strongConvexOn_smoothedRisk (c := 1 / 2) hX.convex hStand hMix hSmooth hδ₀.le
    (by linarith)
  have hsc : StrongConvexOn ((1 - δ) • X) (α / 2) (smoothedRisk δ ℓ D) :=
    ⟨hX.convex_one_sub_smul δ, fun u hu v hv a b ha hb hab ↦ by
      have h := hscX.2 (hX.one_sub_smul_subset hδ₀.le hδ₁ hu)
        (hX.one_sub_smul_subset hδ₀.le hδ₁ hv) ha hb hab
      convert h using 2; ring⟩
  have hopt := isFirstOrderOptimalOn_perturbedOpt hX hStand hMix hSmooth hδ₀.le hδ₁ hδH_lt
  set G_est := (d / δ) * ℓStar
  have hGest_pos : 0 < G_est := by positivity
  have hη' (s : ℕ) (hs : 1 ≤ s) : η s = 2 / ((α / 2) * (s : ℝ)) := by
    rw [hη s hs]; field_simp [hα.ne']; ring
  have hest_le (k : ℕ) (w₀ : zoHistSpace E Z k) (v : sphere (0 : E) 1) (z : Z) :
      ‖zoGradEst (finrank ℝ E) δ ℓ (zoPreIter X δ η ℓ x₁ k w₀) (v : E) z‖ ≤ G_est :=
    hBdd.norm_zoGradEst_le (finrank ℝ E) hX hr hδ₀ hδ₁ (zoPreIter_mem hX η ℓ hx₁ k w₀) v z
  have hbias_le (k : ℕ) (w₀ : zoHistSpace E Z k) :
      ‖gradient (smoothedEpochRisk δ lam (n (k + 1)) (zoDist X δ lam n η p₀ ℓ D x₁ k w₀) ℓ D)
          (zoPreIter X δ η ℓ x₁ k w₀) -
        gradient (smoothedRisk δ ℓ D) (zoPreIter X δ η ℓ x₁ k w₀)‖ ^ 2 ≤
      η (k + 1) * (α / 2) * G_est ^ 2 := by
    have hdb := zo_dynamic_bias_repaired hX hr hStand hSmooth hBdd hα hδ₀ hδ₁ hlam₀.le hlam₁
      hx₁ hp₀ hη hn_pos k w₀
    set W_max := maxWasserstein1On X D p₀ +
      (γ / (1 - lam)) * (4 * d * ℓStar / (α * δ) + 2 * δ)
    set A := (d / δ) * W_max
    have hW₀_nn := maxWasserstein1On_nonneg X D p₀
    have h1lam : 0 < 1 - lam := sub_pos.mpr hlam₁
    have hA_pos : 0 < A := by have := hStand.gamma_pos; positivity
    have hη_pos : 0 < η (k + 1) := by rw [hη (k + 1) (by omega)]; positivity
    set B_sq := η (k + 1) * (α / L ^ 2) * (ℓStar ^ 2 * d ^ 2 / (4 * δ ^ 2))
    have hB_sq_pos : 0 < B_sq := by positivity
    set B := Real.sqrt B_sq
    have hB_pos : 0 < B := Real.sqrt_pos.mpr hB_sq_pos
    have hlog_pos : 0 < Real.log (1 / lam) := Real.log_pos (one_lt_one_div hlam₀ hlam₁)
    have hn_k := (div_le_iff₀ hlog_pos).mp (hn (k + 1) (by omega))
    rw [← Real.log_pow] at hn_k
    have hdiv_le := (Real.log_le_log_iff (div_pos hA_pos hB_pos)
      (pow_pos (one_div_pos.mpr hlam₀) _)).mp hn_k
    rw [one_div_pow] at hdiv_le
    have hpow_pos : 0 < lam ^ n (k + 1) := pow_pos hlam₀ _
    have hlamA : lam ^ n (k + 1) * A ≤ B := by
      have h1 : A ≤ 1 / lam ^ n (k + 1) * B := by
        have := mul_le_mul_of_nonneg_right hdiv_le hB_pos.le
        rwa [div_mul_cancel₀ _ hB_pos.ne'] at this
      exact (mul_le_mul_of_nonneg_left h1 hpow_pos.le).trans_eq (by field_simp [hpow_pos.ne'])
    have hnorm_e : ‖gradient (smoothedEpochRisk δ lam (n (k + 1))
        (zoDist X δ lam n η p₀ ℓ D x₁ k w₀) ℓ D) (zoPreIter X δ η ℓ x₁ k w₀) -
        gradient (smoothedRisk δ ℓ D) (zoPreIter X δ η ℓ x₁ k w₀)‖ ≤ L * B := by
      have hrew : ((finrank ℝ E : ℝ) / δ) * L * lam ^ n (k + 1) * W_max =
          L * (lam ^ n (k + 1) * A) := by dsimp [A, d]; ring
      exact (hdb.trans_eq hrew).trans (mul_le_mul_of_nonneg_left hlamA hL_pos.le)
    calc _ ≤ (L * B) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm_e 2
      _ = L ^ 2 * B_sq := by rw [mul_pow, Real.sq_sqrt hB_sq_pos.le]
      _ = η (k + 1) * α * (G_est ^ 2 / 4) := by
          dsimp [B_sq, G_est]; field_simp [hL_pos.ne', hδ₀.ne']
      _ ≤ η (k + 1) * (α / 2) * G_est ^ 2 := by
          have : α * (G_est ^ 2 / 4) ≤ (α / 2) * G_est ^ 2 := by nlinarith [sq_nonneg G_est]
          linarith [mul_le_mul_of_nonneg_left this hη_pos.le]
  have hmain := zo_expected_sq_dist_le hX hStand hSmooth hδ₀ hlam₀.le hlam₁.le hx₁ hp₀ hm
    (half_pos hα) hGest_pos hsc hopt hη' hest_le hbias_le
  intro t ht
  have _ := isProbabilityMeasure_zoPathLaw hStand hlam₀.le hlam₁.le hp₀ hm t
  have hint_x := integrable_sq_zoIter hX hStand hlam₀.le hlam₁.le hx₁ hp₀ hm t
  have hpt_tri (w : zoHistSpace E Z t) :
      ‖zoIter X δ η ℓ x₁ t w - xStar‖ ^ 2 ≤
        2 * ‖zoIter X δ η ℓ x₁ t w - xBar‖ ^ 2 + 2 * ‖xStar - xBar‖ ^ 2 := by
    have h1 : ‖zoIter X δ η ℓ x₁ t w - xStar‖ ≤
        ‖zoIter X δ η ℓ x₁ t w - xBar‖ + ‖xStar - xBar‖ := by
      simpa [norm_sub_rev xBar xStar] using
        norm_sub_le_norm_sub_add_norm_sub (zoIter X δ η ℓ x₁ t w) xBar xStar
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
      (by nlinarith [sq_nonneg (‖zoIter X δ η ℓ x₁ t w - xBar‖ - ‖xStar - xBar‖)])
  have hint_mono := integral_mono_ae (hint_x xStar)
    (((hint_x xBar).const_mul 2).add (integrable_const (2 * ‖xStar - xBar‖ ^ 2)))
    (.of_forall hpt_tri)
  rw [integral_add' ((hint_x xBar).const_mul 2) (integrable_const _),
    integral_const_mul, integral_const, probReal_univ, one_smul] at hint_mono
  have hdist_sq : ‖xStar - xBar‖ ^ 2 ≤ δ ^ 2 * ((1 + G / α) * ‖xStar‖ + G / α) ^ 2 := by
    simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _)
      (norm_performativeOpt_sub_perturbedOpt_le hX hStand hMix hSmooth hδ₀.le hδ₁ hδH_lt) 2
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpos_αδ : 0 < α ^ 2 * δ ^ 2 := by positivity
  have hmax_rewrite :
      max (‖x₁ - xBar‖ ^ 2) (16 * G_est ^ 2 / (α / 2) ^ 2) / (t : ℝ) =
        max (α ^ 2 * δ ^ 2 * ‖x₁ - xBar‖ ^ 2) (64 * d ^ 2 * ℓStar ^ 2) /
          ((t : ℝ) * α ^ 2 * δ ^ 2) := by
    have h16 : 16 * G_est ^ 2 / (α / 2) ^ 2 = (64 * d ^ 2 * ℓStar ^ 2) / (α ^ 2 * δ ^ 2) := by
      dsimp [G_est]; field_simp [hα.ne', hδ₀.ne']; ring
    rw [h16]
    have hmul := mul_max_of_nonneg (‖x₁ - xBar‖ ^ 2)
      ((64 * d ^ 2 * ℓStar ^ 2) / (α ^ 2 * δ ^ 2)) hpos_αδ.le
    rw [mul_div_cancel₀ _ hpos_αδ.ne'] at hmul
    rw [← hmul]; field_simp [ht_pos.ne', hpos_αδ.ne']
  have h1 : (∫ w, ‖zoIter X δ η ℓ x₁ t w - xBar‖ ^ 2 ∂zoPathLaw X δ lam n η p₀ ℓ D x₁ t) ≤
      max (α ^ 2 * δ ^ 2 * ‖x₁ - xBar‖ ^ 2) (64 * d ^ 2 * ℓStar ^ 2) /
        ((t : ℝ) * α ^ 2 * δ ^ 2) := (hmain t ht).trans_eq hmax_rewrite
  calc (∫ w, ‖zoIter X δ η ℓ x₁ t w - xStar‖ ^ 2 ∂zoPathLaw X δ lam n η p₀ ℓ D x₁ t)
      ≤ 2 * (∫ w, ‖zoIter X δ η ℓ x₁ t w - xBar‖ ^ 2 ∂zoPathLaw X δ lam n η p₀ ℓ D x₁ t) +
          2 * ‖xStar - xBar‖ ^ 2 := hint_mono
    _ ≤ 2 * (max (α ^ 2 * δ ^ 2 * ‖x₁ - xBar‖ ^ 2) (64 * d ^ 2 * ℓStar ^ 2) /
          ((t : ℝ) * α ^ 2 * δ ^ 2)) +
          2 * (δ ^ 2 * ((1 + G / α) * ‖xStar‖ + G / α) ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 zero_le_two)
          (mul_le_mul_of_nonneg_left hdist_sq zero_le_two)
    _ = _ := by ring

/-- **Repaired Corollary 1 (`zo_sample_complexity_repaired`)**: under the hypotheses of
`zo_convergence_repaired` (`1 ≤ r` and literal `(1 - δ) • X` projection), fixing
`0 < ε < 4 * ((1 + G / α) * R + G / α)^2` and setting `δ = α * √(ε / 4) / ((α + G) * R + G)`
(with `H * δ ≤ α / 2`) yields `E[‖x_t - x*‖^2] ≤ ε` for every epoch `t` above the repaired
threshold (see `ZerothOrderRescaled.zo_sample_complexity_rescaled` for all `r > 0`). -/
theorem zo_sample_complexity_repaired [Nontrivial E] {X : Set E}
    {r R L β ξ γ G H ℓStar ε δ lam : ℝ}
    {n : ℕ → ℕ} {η : ℕ → ℝ} {p₀ : Measure Z} {ℓ : E → Z → ℝ} {D : E → Measure Z} {x₁ : E}
    (hX : IsDecisionSet X r R) (hr : 1 ≤ r) (hStand : StandingAssumptions X ℓ D L β ξ γ)
    (hMix : IsMixtureDominant X ℓ D) (hSmooth : IsSmoothPerformativeRisk ℓ D G H)
    (hBdd : IsBoundedLossOn X ℓ ℓStar) (hα : 0 < ξ - 2 * γ * β)
    (hε₀ : 0 < ε) (hε₁ : ε < 4 * ((1 + G / (ξ - 2 * γ * β)) * R + G / (ξ - 2 * γ * β)) ^ 2)
    (hδ_eq : δ = (ξ - 2 * γ * β) * Real.sqrt (ε / 4) / (((ξ - 2 * γ * β) + G) * R + G))
    (hδH : H * δ ≤ (ξ - 2 * γ * β) / 2) (hlam₀ : 0 < lam) (hlam₁ : lam < 1)
    (hx₁ : x₁ ∈ (1 - δ) • X) (hp₀ : IsFiniteFirstMomentProb p₀)
    (hη : ∀ t : ℕ, 1 ≤ t → η t = 4 / ((ξ - 2 * γ * β) * (t : ℝ)))
    (hn_pos : ∀ t : ℕ, 1 ≤ t → 1 ≤ n t)
    (hn : ∀ t : ℕ, 1 ≤ t →
      Real.log ((((finrank ℝ E : ℝ) / δ) *
          (maxWasserstein1On X D p₀ +
            (γ / (1 - lam)) *
              (4 * (finrank ℝ E : ℝ) * ℓStar / ((ξ - 2 * γ * β) * δ) + 2 * δ))) /
        Real.sqrt (η t * ((ξ - 2 * γ * β) / L ^ 2) *
          (ℓStar ^ 2 * (finrank ℝ E : ℝ) ^ 2 / (4 * δ ^ 2)))) /
        Real.log (1 / lam) ≤ (n t : ℝ))
    {t : ℕ}
    (ht : max (16 * (ξ - 2 * γ * β) ^ 2 * ε * R ^ 2)
        (1024 * (((ξ - 2 * γ * β) + G) * R + G) ^ 2 * ℓStar ^ 2 * (finrank ℝ E : ℝ) ^ 2) /
        ((ξ - 2 * γ * β) ^ 4 * ε ^ 2) ≤ (t : ℝ)) :
    (∫ w, ‖zoIter X δ η ℓ x₁ t w - performativeOpt X ℓ D‖ ^ 2
        ∂zoPathLaw X δ lam n η p₀ ℓ D x₁ t) ≤ ε := by
  set α := ξ - 2 * γ * β
  set d : ℝ := (finrank ℝ E : ℝ)
  set D_den := (α + G) * R + G
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (hr.trans hX.r_le_R)
  have hG_nn := hSmooth.G_nonneg
  have hD_pos : 0 < D_den := by dsimp [D_den]; positivity
  have hD_div : (1 + G / α) * R + G / α = D_den / α := by
    dsimp [D_den]; field_simp [hα.ne']
  have hδ₀ : 0 < δ := by rw [hδ_eq]; positivity
  have hδ₁ : δ ≤ 1 := by
    rw [hδ_eq, div_le_one hD_pos]
    rw [hD_div] at hε₁
    have hsqrt_le : Real.sqrt (ε / 4) ≤ D_den / α :=
      (Real.sqrt_le_sqrt (by linarith : ε / 4 ≤ (D_den / α) ^ 2)).trans_eq
        (Real.sqrt_sq (by positivity))
    have := mul_le_mul_of_nonneg_left hsqrt_le hα.le
    rwa [mul_div_cancel₀ _ hα.ne'] at this
  have hℓ_pos : 0 < ℓStar := ellStar_pos_of_nontrivial hX hr hStand hBdd hα
  have hd_ge1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr Module.finrank_pos
  have ht_pos_real : 0 < (t : ℝ) :=
    (div_pos ((by positivity : 0 < 16 * α ^ 2 * ε * R ^ 2).trans_le (le_max_left _ _))
      (by positivity)).trans_le ht
  have ht_ge1 : 1 ≤ t := by
    by_contra hlt; have ht0 : t = 0 := by omega
    subst ht0; simp at ht_pos_real
  have hconv := zo_convergence_repaired hX hr hStand hMix hSmooth hBdd hα hδ₀ hδ₁ hδH
    hlam₀ hlam₁ hx₁ hp₀ hη hn_pos hn t ht_ge1
  set xBar := perturbedOpt X δ ℓ D
  set xStar := performativeOpt X ℓ D
  have hx₁_X : x₁ ∈ X := hX.one_sub_smul_subset hδ₀.le hδ₁ hx₁
  have hxBar_X : xBar ∈ X := hX.one_sub_smul_subset hδ₀.le hδ₁
    (perturbedOpt_mem hX hStand hMix hSmooth hδ₀.le hδ₁ (by linarith))
  have hα_diff : α * ‖x₁ - xBar‖ ≤ 8 * ℓStar := by
    calc α * ‖x₁ - xBar‖ ≤ α * ‖x₁‖ + α * ‖xBar‖ := by
          linarith [mul_le_mul_of_nonneg_left (norm_sub_le x₁ xBar) hα.le]
      _ ≤ 4 * ℓStar + 4 * ℓStar := add_le_add
          (alpha_mul_norm_le_four_mul_ellStar hX hr hStand hBdd hx₁_X)
          (alpha_mul_norm_le_four_mul_ellStar hX hr hStand hBdd hxBar_X)
      _ = 8 * ℓStar := by ring
  have hmax_le : max (α ^ 2 * δ ^ 2 * ‖x₁ - xBar‖ ^ 2) (64 * d ^ 2 * ℓStar ^ 2) ≤
      64 * d ^ 2 * ℓStar ^ 2 := by
    refine max_le ?_ le_rfl
    have hsq1 := pow_le_pow_left₀ (by positivity) hα_diff 2
    have hδd : δ ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ hδ₀.le (hδ₁.trans hd_ge1) 2
    calc α ^ 2 * δ ^ 2 * ‖x₁ - xBar‖ ^ 2 = δ ^ 2 * (α * ‖x₁ - xBar‖) ^ 2 := by ring
      _ ≤ d ^ 2 * (8 * ℓStar) ^ 2 := mul_le_mul hδd hsq1 (sq_nonneg _) (sq_nonneg d)
      _ = 64 * d ^ 2 * ℓStar ^ 2 := by ring
  have hδ_sq : δ ^ 2 = α ^ 2 * (ε / 4) / D_den ^ 2 := by
    rw [hδ_eq, div_pow, mul_pow, Real.sq_sqrt (by positivity)]
  have hterm1 : 2 * max (α ^ 2 * δ ^ 2 * ‖x₁ - xBar‖ ^ 2) (64 * d ^ 2 * ℓStar ^ 2) /
      ((t : ℝ) * α ^ 2 * δ ^ 2) ≤ ε / 2 := by
    have ht_b2 : 1024 * D_den ^ 2 * ℓStar ^ 2 * d ^ 2 / (α ^ 4 * ε ^ 2) ≤ (t : ℝ) :=
      (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)).trans ht
    rw [div_le_iff₀ (by positivity)]
    calc 2 * max (α ^ 2 * δ ^ 2 * ‖x₁ - xBar‖ ^ 2) (64 * d ^ 2 * ℓStar ^ 2)
        ≤ 128 * d ^ 2 * ℓStar ^ 2 := by linarith
      _ = (ε / 2) * ((1024 * D_den ^ 2 * ℓStar ^ 2 * d ^ 2 / (α ^ 4 * ε ^ 2)) *
            α ^ 2 * (α ^ 2 * (ε / 4) / D_den ^ 2)) := by
            field_simp [hα.ne', hε₀.ne', hD_pos.ne']; ring
      _ ≤ (ε / 2) * ((t : ℝ) * α ^ 2 * δ ^ 2) := by
            rw [← hδ_sq]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            linarith [mul_le_mul_of_nonneg_right ht_b2 (by positivity : 0 ≤ α ^ 2 * δ ^ 2)]
  have hterm2 : 2 * δ ^ 2 * ((1 + G / α) * ‖xStar‖ + G / α) ^ 2 ≤ ε / 2 := by
    have hxStar_R : ‖xStar‖ ≤ R :=
      hX.norm_le (performativeOpt_isPerformativelyOptimal hX hStand hMix hα).mem
    have hlin_le : (1 + G / α) * ‖xStar‖ + G / α ≤ D_den / α := by
      rw [← hD_div]; linarith [mul_le_mul_of_nonneg_left hxStar_R (by positivity : 0 ≤ 1 + G / α)]
    calc 2 * δ ^ 2 * ((1 + G / α) * ‖xStar‖ + G / α) ^ 2
        ≤ 2 * δ ^ 2 * (D_den / α) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlin_le 2) (by positivity)
      _ = 2 * (α ^ 2 * (ε / 4) / D_den ^ 2) * (D_den / α) ^ 2 := by rw [hδ_sq]
      _ = ε / 2 := by field_simp [hα.ne', hD_pos.ne']; ring
  linarith

end ConvergenceAndComplexity

end Papers.arxiv_2204_08281
