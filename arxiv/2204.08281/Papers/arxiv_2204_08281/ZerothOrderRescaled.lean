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

public import Papers.arxiv_2204_08281.ZerothOrder

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Arbitrary-`r > 0` Rescaled-Projection Zeroth-Order Formalization

This module provides the arbitrary-`r > 0` companion to `Papers.arxiv_2204_08281.ZerothOrder`
(`prelims.tex:15`, `results_empirical.tex:39–68`) by replacing Algorithm 1's literal unscaled
projection onto `(1 - δ) • X` with the Flaxman–Kalai–McMahan rescaled projection onto
`(1 - δ / r) • X`. Whereas literal `(1 - δ) • X` projection requires `1 ≤ r` and `0 < δ ≤ 1`
(witnessed by `Papers.arxiv_2204_08281.ZerothOrderCounterexamples`), rescaling the shrunk set to
`(1 - δ / r) • X` keeps every query `x_t + δ • v_t` inside `X` for **every** `r > 0` and
`0 < δ ≤ r`, yielding:

- `Papers.arxiv_2204_08281.zoPreIterScaled`, `Papers.arxiv_2204_08281.zoIterScaled`,
  `Papers.arxiv_2204_08281.zoDistScaled`, `Papers.arxiv_2204_08281.zoPathLawScaled`:
  rescaled Algorithm 1 iterates and constructive Giry sample-path laws.
- `Papers.arxiv_2204_08281.perturbedOptScaled`,
  `Papers.arxiv_2204_08281.norm_performativeOpt_sub_perturbedOptScaled_le`:
  perturbed minimizer on `(1 - δ / r) • X` and sharp `r > 0` distance bound
  `‖x* - x̄_r^δ‖ ≤ δ ((1 + G / α) / r * ‖x*‖ + G / α)` (`Lemma 8`).
- `Papers.arxiv_2204_08281.zo_dynamic_bias_rescaled`: dynamic gradient-bias bound (`Lemma 2`) for
  all `r > 0` and `0 < δ ≤ r`.
- `Papers.arxiv_2204_08281.zo_convergence_rescaled`: repaired Theorem 1 convergence bound for all
  `r > 0` and `0 < δ ≤ min r (α / (2 H))`.
- `Papers.arxiv_2204_08281.zo_sample_complexity_rescaled`: repaired Corollary 1 sample complexity
  for all `r > 0`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module PaperLib.Optimization.FirstOrder ProbabilityTheory Set
  TauCeti.Probability Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal Pointwise

namespace Papers.arxiv_2204_08281

/-! ### 1. Rescaled Algorithm 1 on `(1 - δ / r) • X` -/

section RescaledAlgorithm1

universe u v

/-- Rescaled post-update decision iterate `x_{k+1}` projecting onto `(1 - δ / r) • X`. -/
@[nolint defsWithUnderscore]
noncomputable def zoPreIterScaled {E : Type u} {Z : Type v} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (X : Set E) (r δ : ℝ) (η : ℕ → ℝ)
    (ℓ : E → Z → ℝ) (x₁ : E) : ∀ k : ℕ, zoHistSpace E Z k → E
  | 0 => fun _ ↦ x₁
  | k + 1 => fun w ↦
      let x := zoPreIterScaled X r δ η ℓ x₁ k w.1
      projSet ((1 - δ / r) • X)
        (x - η (k + 1) • zoGradEst (finrank ℝ E) δ ℓ x (w.2.1 : E) w.2.2)

/-- Definitional unfolding of `zoPreIterScaled` at `0`. -/
@[simp]
theorem zoPreIterScaled_zero {E : Type u} {Z : Type v} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (X : Set E) (r δ : ℝ) (η : ℕ → ℝ)
    (ℓ : E → Z → ℝ) (x₁ : E) (w : zoHistSpace E Z 0) :
    zoPreIterScaled X r δ η ℓ x₁ 0 w = x₁ := by rfl

/-- Definitional unfolding of `zoPreIterScaled` at `k + 1`. -/
theorem zoPreIterScaled_succ {E : Type u} {Z : Type v} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (X : Set E) (r δ : ℝ) (η : ℕ → ℝ)
    (ℓ : E → Z → ℝ) (x₁ : E) (k : ℕ) (w : zoHistSpace E Z (k + 1)) :
    zoPreIterScaled X r δ η ℓ x₁ (k + 1) w =
      projSet ((1 - δ / r) • X) (zoPreIterScaled X r δ η ℓ x₁ k w.1 -
        η (k + 1) • zoGradEst (finrank ℝ E) δ ℓ
          (zoPreIterScaled X r δ η ℓ x₁ k w.1) (w.2.1 : E) w.2.2) := by rfl

/-- Rescaled Algorithm 1 decision iterate `x_t` at 1-indexed epoch `t`. -/
@[nolint defsWithUnderscore]
noncomputable def zoIterScaled {E : Type u} {Z : Type v} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (X : Set E) (r δ : ℝ) (η : ℕ → ℝ)
    (ℓ : E → Z → ℝ) (x₁ : E) : ∀ t : ℕ, zoHistSpace E Z t → E
  | 0 => fun _ ↦ x₁
  | k + 1 => fun w ↦ zoPreIterScaled X r δ η ℓ x₁ k w.1

/-- Definitional unfolding of `zoIterScaled` at `1`. -/
@[simp]
theorem zoIterScaled_one {E : Type u} {Z : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (X : Set E) (r δ : ℝ) (η : ℕ → ℝ) (ℓ : E → Z → ℝ) (x₁ : E)
    (w : zoHistSpace E Z 1) : zoIterScaled X r δ η ℓ x₁ 1 w = x₁ := by rfl

/-- Definitional unfolding of `zoIterScaled` at `k + 1`. -/
theorem zoIterScaled_succ {E : Type u} {Z : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (X : Set E) (r δ : ℝ) (η : ℕ → ℝ) (ℓ : E → Z → ℝ) (x₁ : E)
    (k : ℕ) (w : zoHistSpace E Z (k + 1)) :
    zoIterScaled X r δ η ℓ x₁ (k + 1) w = zoPreIterScaled X r δ η ℓ x₁ k w.1 := by rfl

/-- Environment distribution `p_k` of rescaled Algorithm 1 after `k` epochs. -/
@[nolint defsWithUnderscore]
noncomputable def zoDistScaled {E : Type u} {Z : Type v} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace Z]
    (X : Set E) (r δ lam : ℝ) (n : ℕ → ℕ) (η : ℕ → ℝ) (p₀ : Measure Z) (ℓ : E → Z → ℝ)
    (D : E → Measure Z) (x₁ : E) : ∀ k : ℕ, zoHistSpace E Z k → Measure Z
  | 0 => fun _ ↦ p₀
  | k + 1 => fun w ↦
      transitionIter lam D (n (k + 1)) (zoDistScaled X r δ lam n η p₀ ℓ D x₁ k w.1)
        (zoPreIterScaled X r δ η ℓ x₁ k w.1 + δ • (w.2.1 : E))

/-- Definitional unfolding of `zoDistScaled` at `0`. -/
@[simp]
theorem zoDistScaled_zero {E : Type u} {Z : Type v} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace Z]
    (X : Set E) (r δ lam : ℝ) (n : ℕ → ℕ) (η : ℕ → ℝ) (p₀ : Measure Z) (ℓ : E → Z → ℝ)
    (D : E → Measure Z) (x₁ : E) (w : zoHistSpace E Z 0) :
    zoDistScaled X r δ lam n η p₀ ℓ D x₁ 0 w = p₀ := by rfl

/-- Definitional unfolding of `zoDistScaled` at `k + 1`. -/
theorem zoDistScaled_succ {E : Type u} {Z : Type v} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace Z]
    (X : Set E) (r δ lam : ℝ) (n : ℕ → ℕ) (η : ℕ → ℝ) (p₀ : Measure Z) (ℓ : E → Z → ℝ)
    (D : E → Measure Z) (x₁ : E) (k : ℕ) (w : zoHistSpace E Z (k + 1)) :
    zoDistScaled X r δ lam n η p₀ ℓ D x₁ (k + 1) w =
      transitionIter lam D (n (k + 1)) (zoDistScaled X r δ lam n η p₀ ℓ D x₁ k w.1)
        (zoPreIterScaled X r δ η ℓ x₁ k w.1 + δ • (w.2.1 : E)) := by rfl

/-- Step-`(k + 1)` observation measure map for rescaled Algorithm 1. -/
@[nolint defsWithUnderscore]
noncomputable def zoObsMeasureMapScaled {E : Type u} {Z : Type v} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace Z]
    (X : Set E) (r δ lam : ℝ) (n : ℕ → ℕ) (η : ℕ → ℝ) (p₀ : Measure Z) (ℓ : E → Z → ℝ)
    (D : E → Measure Z) (x₁ : E) (k : ℕ) (p : zoHistSpace E Z k × sphere (0 : E) 1) :
    Measure Z :=
  transitionIter lam D (n (k + 1)) (zoDistScaled X r δ lam n η p₀ ℓ D x₁ k p.1)
    (zoPreIterScaled X r δ η ℓ x₁ k p.1 + δ • (p.2 : E))

/-- Adapted Giry sample-path measure `zoPathLawScaled` of rescaled Algorithm 1. -/
@[nolint defsWithUnderscore]
noncomputable def zoPathLawScaled {E : Type u} {Z : Type v} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Z] (X : Set E) (r δ lam : ℝ) (n : ℕ → ℕ) (η : ℕ → ℝ) (p₀ : Measure Z)
    (ℓ : E → Z → ℝ) (D : E → Measure Z) (x₁ : E) :
    ∀ t : ℕ, Measure (zoHistSpace E Z t)
  | 0 => Measure.dirac PUnit.unit
  | k + 1 =>
      let zMap := zoObsMeasureMapScaled X r δ lam n η p₀ ℓ D x₁ k
      @dite _ (Measurable zMap) (Classical.propDecidable _)
        (fun hm ↦
          (zoPathLawScaled X r δ lam n η p₀ ℓ D x₁ k) ⊗ₘ
            ((Kernel.const (zoHistSpace E Z k) (uniformSphereMeasure E)) ⊗ₖ
              ({ toFun := zMap, measurable' := hm } :
                Kernel (zoHistSpace E Z k × sphere (0 : E) 1) Z)))
        (fun _ ↦ 0)

/-- Definitional unfolding of `zoPathLawScaled` at `0`. -/
@[simp]
theorem zoPathLawScaled_zero {E : Type u} {Z : Type v} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Z] (X : Set E) (r δ lam : ℝ) (n : ℕ → ℕ) (η : ℕ → ℝ) (p₀ : Measure Z)
    (ℓ : E → Z → ℝ) (D : E → Measure Z) (x₁ : E) :
    zoPathLawScaled X r δ lam n η p₀ ℓ D x₁ 0 = Measure.dirac PUnit.unit := by rfl

section Properties

variable {E : Type u} {Z : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]

omit [MeasurableSpace E] [BorelSpace E] [BorelSpace Z] [SecondCountableTopology Z]
  [FiniteDimensional ℝ E] in
private lemma continuous_uncurry_loss_scaled {X : Set E} {L β ξ γ : ℝ} {ℓ : E → Z → ℝ}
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
/-- Every iterate `zoPreIterScaled X r δ η ℓ x₁ k w` lies in `(1 - δ / r) • X`. -/
theorem zoPreIterScaled_mem {X : Set E} {r R δ : ℝ} (hX : IsDecisionSet X r R) (η : ℕ → ℝ)
    (ℓ : E → Z → ℝ) {x₁ : E} (hx₁ : x₁ ∈ (1 - δ / r) • X) :
    ∀ (k : ℕ) (w : zoHistSpace E Z k), zoPreIterScaled X r δ η ℓ x₁ k w ∈ (1 - δ / r) • X
  | 0, _ => hx₁
  | k + 1, w => zoPreIterScaled_succ X r δ η ℓ x₁ k w ▸
      projSet_mem (hX.one_sub_smul_nonempty (δ / r)) (hX.isClosed_one_sub_smul (δ / r))
        (hX.convex_one_sub_smul (δ / r)) _

omit [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  [CompleteSpace Z] [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z] in
/-- Every iterate `zoIterScaled X r δ η ℓ x₁ t w` lies in `(1 - δ / r) • X`. -/
theorem zoIterScaled_mem {X : Set E} {r R δ : ℝ} (hX : IsDecisionSet X r R) (η : ℕ → ℝ)
    (ℓ : E → Z → ℝ) {x₁ : E} (hx₁ : x₁ ∈ (1 - δ / r) • X) :
    ∀ (t : ℕ) (w : zoHistSpace E Z t), zoIterScaled X r δ η ℓ x₁ t w ∈ (1 - δ / r) • X
  | 0, _ => hx₁
  | k + 1, w => zoPreIterScaled_mem hX η ℓ hx₁ k w.1

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology Z] in
/-- Every dynamic law `zoDistScaled ... k w` has finite first moment and mass 1. -/
theorem isFiniteFirstMomentProb_zoDistScaled {X : Set E} {L β ξ γ lam : ℝ} (r δ : ℝ)
    (n : ℕ → ℕ) (η : ℕ → ℝ) {p₀ : Measure Z} {ℓ : E → Z → ℝ} {D : E → Measure Z}
    (hStand : StandingAssumptions X ℓ D L β ξ γ)
    (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1) (hp₀ : IsFiniteFirstMomentProb p₀) (x₁ : E) :
    ∀ (k : ℕ) (w : zoHistSpace E Z k),
      IsFiniteFirstMomentProb (zoDistScaled X r δ lam n η p₀ ℓ D x₁ k w)
  | 0, _ => hp₀
  | k + 1, w => zoDistScaled_succ X r δ lam n η p₀ ℓ D x₁ k w ▸
      isFiniteFirstMomentProb_transitionIter hlam₀ hlam₁ (n (k + 1))
        (isFiniteFirstMomentProb_zoDistScaled r δ n η hStand hlam₀ hlam₁ hp₀ x₁ k w.1)
        (hStand.prob_D _)

private lemma measurable_const_smul_measure_scaled {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (c : ℝ≥0∞) {μ : α → Measure β} (hμ : Measurable μ) :
    Measurable (fun a ↦ c • μ a) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  simp only [smul_apply, smul_eq_mul]; exact ((Measure.measurable_coe hs).comp hμ).const_mul c

omit [SecondCountableTopology Z] in
/-- Measurability of `zoPreIterScaled X r δ η ℓ x₁ k` for every `k : ℕ`. -/
theorem measurable_zoPreIterScaled {X : Set E} {r R L β ξ γ : ℝ} (δ : ℝ) (η : ℕ → ℝ)
    {ℓ : E → Z → ℝ} {D : E → Measure Z} (hX : IsDecisionSet X r R)
    (hStand : StandingAssumptions X ℓ D L β ξ γ) (x₁ : E) :
    ∀ k : ℕ, Measurable (zoPreIterScaled X r δ η ℓ x₁ k)
  | 0 => measurable_const
  | k + 1 => by
      have ih := measurable_zoPreIterScaled δ η hX hStand x₁ k
      have hproj_m := measurable_projSet (hX.one_sub_smul_nonempty (δ / r))
        (hX.isClosed_one_sub_smul (δ / r)) (hX.convex_one_sub_smul (δ / r))
      have hx : Measurable (fun w : zoHistSpace E Z (k + 1) ↦
          zoPreIterScaled X r δ η ℓ x₁ k w.1) := ih.comp measurable_fst
      have hv : Measurable (fun w : zoHistSpace E Z (k + 1) ↦ (w.2.1 : E)) :=
        measurable_subtype_coe.comp (measurable_fst.comp measurable_snd)
      have hz : Measurable (fun w : zoHistSpace E Z (k + 1) ↦ w.2.2) :=
        measurable_snd.comp measurable_snd
      have hval := (continuous_uncurry_loss_scaled hStand).measurable.comp
        ((hx.add (hv.const_smul δ)).prodMk hz)
      have hest : Measurable (fun w : zoHistSpace E Z (k + 1) ↦
          zoGradEst (finrank ℝ E) δ ℓ (zoPreIterScaled X r δ η ℓ x₁ k w.1) (w.2.1 : E) w.2.2) := by
        simp_rw [zoGradEst_def]
        exact (hval.smul hv).const_smul ((finrank ℝ E : ℝ) / δ)
      rw [funext (zoPreIterScaled_succ _ _ _ _ _ _ k)]
      exact hproj_m.comp (hx.sub (hest.const_smul (η (k + 1))))

/-- Measurability of `zoObsMeasureMapScaled` for arbitrary `r > 0` and `0 ≤ δ ≤ r`. -/
theorem measurable_zoObsMeasureMapScaled {X : Set E} {r R L β ξ γ δ lam : ℝ} (n : ℕ → ℕ)
    (η : ℕ → ℝ) (p₀ : Measure Z) {ℓ : E → Z → ℝ} {D : E → Measure Z} {x₁ : E}
    (hX : IsDecisionSet X r R) (hStand : StandingAssumptions X ℓ D L β ξ γ)
    (hδ₀ : 0 ≤ δ) (hδr : δ ≤ r) (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1)
    (hx₁ : x₁ ∈ (1 - δ / r) • X) :
    ∀ k : ℕ, Measurable (zoObsMeasureMapScaled X r δ lam n η p₀ ℓ D x₁ k) := by
  have hD_X := measurable_dist_on_decisionSet hStand
  have hDq : ∀ k : ℕ, Measurable (fun p : zoHistSpace E Z k × sphere (0 : E) 1 ↦
      D (zoPreIterScaled X r δ η ℓ x₁ k p.1 + δ • (p.2 : E))) := fun k ↦ by
    have hq_mem (p : zoHistSpace E Z k × sphere (0 : E) 1) :
        zoPreIterScaled X r δ η ℓ x₁ k p.1 + δ • (p.2 : E) ∈ X :=
      hX.add_smul_mem_of_div_r hδ₀ hδr (zoPreIterScaled_mem hX η ℓ hx₁ k p.1)
        (sphere_subset_closedBall p.2.2)
    have hq_meas : Measurable (fun p : zoHistSpace E Z k × sphere (0 : E) 1 ↦
        (⟨zoPreIterScaled X r δ η ℓ x₁ k p.1 + δ • (p.2 : E), hq_mem p⟩ : X)) :=
      (((measurable_zoPreIterScaled δ η hX hStand x₁ k).comp measurable_fst).add
        ((measurable_subtype_coe.comp measurable_snd).const_smul δ)).subtype_mk
    exact hD_X.comp hq_meas
  have hobs_of_dist (k : ℕ) (hdk : Measurable (zoDistScaled X r δ lam n η p₀ ℓ D x₁ k)) :
      Measurable (zoObsMeasureMapScaled X r δ lam n η p₀ ℓ D x₁ k) := by
    have hfun : zoObsMeasureMapScaled X r δ lam n η p₀ ℓ D x₁ k = fun p ↦
        ENNReal.ofReal (lam ^ n (k + 1)) • zoDistScaled X r δ lam n η p₀ ℓ D x₁ k p.1 +
          ENNReal.ofReal (1 - lam ^ n (k + 1)) •
            D (zoPreIterScaled X r δ η ℓ x₁ k p.1 + δ • (p.2 : E)) :=
      funext fun p ↦ by simp [zoObsMeasureMapScaled, transitionIter_eq_closedForm hlam₀ hlam₁]
    rw [hfun]
    exact (measurable_const_smul_measure_scaled _ (hdk.comp measurable_fst)).add
      (measurable_const_smul_measure_scaled _ (hDq k))
  have hd : ∀ k : ℕ, Measurable (zoDistScaled X r δ lam n η p₀ ℓ D x₁ k) := fun k ↦ by
    induction k with
    | zero => exact measurable_const
    | succ k ih =>
      exact (hobs_of_dist k ih).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  exact fun k ↦ hobs_of_dist k (hd k)

omit [InnerProductSpace ℝ Z] [CompleteSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
  [NormedAddCommGroup Z] [BorelSpace E] in
private noncomputable def zoObsKernelScaled (X : Set E) (r δ lam : ℝ) (n : ℕ → ℕ)
    (η : ℕ → ℝ) (p₀ : Measure Z) (ℓ : E → Z → ℝ) (D : E → Measure Z) (x₁ : E) (k : ℕ)
    (hm : Measurable (zoObsMeasureMapScaled X r δ lam n η p₀ ℓ D x₁ k)) :
    Kernel (zoHistSpace E Z k × sphere (0 : E) 1) Z :=
  { toFun := zoObsMeasureMapScaled X r δ lam n η p₀ ℓ D x₁ k, measurable' := hm }

omit [InnerProductSpace ℝ Z] [CompleteSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
  [NormedAddCommGroup Z] in
/-- Exact Giry `compProd` unfolding of `zoPathLawScaled` at step `k + 1`. -/
theorem zoPathLawScaled_succ_eq_compProd {X : Set E} {r δ lam : ℝ} {n : ℕ → ℕ} {η : ℕ → ℝ}
    {p₀ : Measure Z} {ℓ : E → Z → ℝ} {D : E → Measure Z} {x₁ : E} {k : ℕ}
    (hm : Measurable (zoObsMeasureMapScaled X r δ lam n η p₀ ℓ D x₁ k)) :
    (zoPathLawScaled X r δ lam n η p₀ ℓ D x₁ (k + 1) :
        Measure (zoHistSpace E Z k × (sphere (0 : E) 1 × Z))) =
      (zoPathLawScaled X r δ lam n η p₀ ℓ D x₁ k) ⊗ₘ
        ((Kernel.const (zoHistSpace E Z k) (uniformSphereMeasure E)) ⊗ₖ
          ({ toFun := zoObsMeasureMapScaled X r δ lam n η p₀ ℓ D x₁ k,
             measurable' := hm } : Kernel (zoHistSpace E Z k × sphere (0 : E) 1) Z)) := by
  classical
  dsimp only [zoPathLawScaled]
  exact dite_eq_left hm

omit [InnerProductSpace ℝ Z] [CompleteSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
  [NormedAddCommGroup Z] in
private lemma zoPathLawScaled_succ_eq_compProd_kernel {X : Set E} {r δ lam : ℝ} {n : ℕ → ℕ}
    {η : ℕ → ℝ} {p₀ : Measure Z} {ℓ : E → Z → ℝ} {D : E → Measure Z} {x₁ : E} {k : ℕ}
    (hm : Measurable (zoObsMeasureMapScaled X r δ lam n η p₀ ℓ D x₁ k)) :
    (zoPathLawScaled X r δ lam n η p₀ ℓ D x₁ (k + 1) :
        Measure (zoHistSpace E Z k × (sphere (0 : E) 1 × Z))) =
      (zoPathLawScaled X r δ lam n η p₀ ℓ D x₁ k) ⊗ₘ
        ((Kernel.const (zoHistSpace E Z k) (uniformSphereMeasure E)) ⊗ₖ
          zoObsKernelScaled X r δ lam n η p₀ ℓ D x₁ k hm) :=
  zoPathLawScaled_succ_eq_compProd hm

omit [BorelSpace E] [SecondCountableTopology Z] in
private lemma isMarkovKernel_zoObsKernelScaled {X : Set E} {L β ξ γ r δ lam : ℝ}
    {n : ℕ → ℕ} {η : ℕ → ℝ} {p₀ : Measure Z} {ℓ : E → Z → ℝ} {D : E → Measure Z} {x₁ : E}
    (hStand : StandingAssumptions X ℓ D L β ξ γ) (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1)
    (hp₀ : IsFiniteFirstMomentProb p₀) {k : ℕ}
    (hm : Measurable (zoObsMeasureMapScaled X r δ lam n η p₀ ℓ D x₁ k)) :
    IsMarkovKernel (zoObsKernelScaled X r δ lam n η p₀ ℓ D x₁ k hm) :=
  ⟨fun p ↦ (isFiniteFirstMomentProb_transitionIter hlam₀ hlam₁ (n (k + 1))
    (isFiniteFirstMomentProb_zoDistScaled r δ n η hStand hlam₀ hlam₁ hp₀ x₁ k p.1)
    (hStand.prob_D _)).isProbabilityMeasure⟩

omit [SecondCountableTopology Z] in
/-- `zoPathLawScaled` is a probability measure at every horizon `t : ℕ` when `[Nontrivial E]`. -/
theorem isProbabilityMeasure_zoPathLawScaled [Nontrivial E] {X : Set E} {L β ξ γ r δ lam : ℝ}
    {n : ℕ → ℕ} {η : ℕ → ℝ} {p₀ : Measure Z} {ℓ : E → Z → ℝ} {D : E → Measure Z} {x₁ : E}
    (hStand : StandingAssumptions X ℓ D L β ξ γ) (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1)
    (hp₀ : IsFiniteFirstMomentProb p₀)
    (hm : ∀ k : ℕ, Measurable (zoObsMeasureMapScaled X r δ lam n η p₀ ℓ D x₁ k)) :
    ∀ t : ℕ, IsProbabilityMeasure (zoPathLawScaled X r δ lam n η p₀ ℓ D x₁ t)
  | 0 => Measure.dirac.isProbabilityMeasure
  | k + 1 => by
      have _ := isProbabilityMeasure_zoPathLawScaled hStand hlam₀ hlam₁ hp₀ hm k
      have _ := isMarkovKernel_zoObsKernelScaled hStand hlam₀ hlam₁ hp₀ (hm k)
      exact isProbabilityMeasure_of_eq_compProd (zoPathLawScaled_succ_eq_compProd_kernel (hm k))

omit [SecondCountableTopology Z] in
/-- Iterated expectation (tower property) for `zoPathLawScaled` at step `k + 1`. -/
theorem integral_zoPathLawScaled_succ [Nontrivial E] {X : Set E} {L β ξ γ r δ lam : ℝ}
    {n : ℕ → ℕ} {η : ℕ → ℝ} {p₀ : Measure Z} {ℓ : E → Z → ℝ} {D : E → Measure Z} {x₁ : E}
    (hStand : StandingAssumptions X ℓ D L β ξ γ) (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1)
    (hp₀ : IsFiniteFirstMomentProb p₀)
    (hm : ∀ j : ℕ, Measurable (zoObsMeasureMapScaled X r δ lam n η p₀ ℓ D x₁ j)) (k : ℕ)
    {F : zoHistSpace E Z (k + 1) → ℝ}
    (hF : Integrable F (zoPathLawScaled X r δ lam n η p₀ ℓ D x₁ (k + 1))) :
    (∫ w, F w ∂zoPathLawScaled X r δ lam n η p₀ ℓ D x₁ (k + 1)) =
      ∫ w₀, (∫ v : sphere (0 : E) 1,
        (∫ z, F (w₀, (v, z)) ∂transitionIter lam D (n (k + 1))
          (zoDistScaled X r δ lam n η p₀ ℓ D x₁ k w₀)
          (zoPreIterScaled X r δ η ℓ x₁ k w₀ + δ • (v : E)))
        ∂uniformSphereMeasure E) ∂zoPathLawScaled X r δ lam n η p₀ ℓ D x₁ k := by
  have _ := isProbabilityMeasure_zoPathLawScaled hStand hlam₀ hlam₁ hp₀ hm k
  have _ := isMarkovKernel_zoObsKernelScaled hStand hlam₀ hlam₁ hp₀ (hm k)
  rw [integral_zoHistSpace_eq_compProd (zoPathLawScaled_succ_eq_compProd_kernel (hm k)) hF]
  refine integral_congr_ae ?_
  filter_upwards [integrable_zoHistSpace_compProd_snd
    (zoPathLawScaled_succ_eq_compProd_kernel (hm k)) hF] with w₀ hF_w₀
  rw [ProbabilityTheory.integral_compProd hF_w₀]
  rfl

end Properties

end RescaledAlgorithm1

/-! ### 2. Arbitrary-`r > 0` dynamic gradient bias (`Lemma 2`, rescaled projection) -/

section RescaledDynamicBias

variable {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]

omit [MeasurableSpace E] [BorelSpace E] in
/-- **Pathwise Wasserstein drift bound along rescaled Algorithm 1** for arbitrary `r > 0` and
`0 < δ ≤ r`. -/
theorem wasserstein1_zoDistScaled_le {X : Set E} {r R L β ξ γ ℓStar δ lam : ℝ} {n : ℕ → ℕ}
    {η : ℕ → ℝ} {p₀ : Measure Z} {ℓ : E → Z → ℝ} {D : E → Measure Z} {x₁ : E}
    (hX : IsDecisionSet X r R) (hStand : StandingAssumptions X ℓ D L β ξ γ)
    (hBdd : IsBoundedLossOn X ℓ ℓStar) (hα : 0 < ξ - 2 * γ * β) (hδ₀ : 0 < δ) (hδr : δ ≤ r)
    (hlam₀ : 0 ≤ lam) (hlam₁ : lam < 1) (hx₁ : x₁ ∈ (1 - δ / r) • X)
    (hp₀ : IsFiniteFirstMomentProb p₀)
    (hη_nn : ∀ s : ℕ, 1 ≤ s → 0 ≤ η s)
    (hη_le : ∀ s : ℕ, 1 ≤ s → η s ≤ 4 / (ξ - 2 * γ * β))
    (hn_pos : ∀ s : ℕ, 1 ≤ s → 1 ≤ n s) :
    ∀ (k : ℕ) (w : zoHistSpace E Z k) (v : sphere (0 : E) 1),
      wasserstein1 (zoDistScaled X r δ lam n η p₀ ℓ D x₁ k w)
        (D (zoPreIterScaled X r δ η ℓ x₁ k w + δ • (v : E))) ≤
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
    intro w v; rw [zoDistScaled_zero, zoPreIterScaled_zero]
    have hq := hX.add_smul_mem_of_div_r hδ₀.le hδr hx₁ (sphere_subset_closedBall v.2)
    linarith [wasserstein1_le_maxWasserstein1On hX hStand hp₀ hq,
      mul_nonneg (div_nonneg hStand.gamma_pos.le h1lam.le) hΔ_nn]
  | succ k ih =>
    intro w v
    set x_k := zoPreIterScaled X r δ η ℓ x₁ k w.1
    set x_next := zoPreIterScaled X r δ η ℓ x₁ (k + 1) w
    set p_k := zoDistScaled X r δ lam n η p₀ ℓ D x₁ k w.1
    set q₀ := x_k + δ • (w.2.1 : E)
    set q₁ := x_next + δ • (v : E)
    have hx_k := zoPreIterScaled_mem hX η ℓ hx₁ k w.1
    have hx_next := zoPreIterScaled_mem hX η ℓ hx₁ (k + 1) w
    have hq₀ := hX.add_smul_mem_of_div_r hδ₀.le hδr hx_k (sphere_subset_closedBall w.2.1.2)
    have hq₁ := hX.add_smul_mem_of_div_r hδ₀.le hδr hx_next (sphere_subset_closedBall v.2)
    have hp_k := isFiniteFirstMomentProb_zoDistScaled r δ n η hStand hlam₀ hlam₁.le hp₀ x₁ k w.1
    have hp_next := isFiniteFirstMomentProb_zoDistScaled r δ n η hStand hlam₀ hlam₁.le hp₀ x₁
      (k + 1) w
    have htri := wasserstein1_triangle hp_next (hStand.prob_D q₀) (hStand.prob_D q₁)
    rw [zoDistScaled_succ] at htri ⊢
    have hpow : lam ^ n (k + 1) ≤ lam := by
      simpa using pow_le_pow_of_le_one hlam₀ hlam₁.le (hn_pos (k + 1) (by omega))
    have hpart1 : wasserstein1 (transitionIter lam D (n (k + 1)) p_k q₀) (D q₀) ≤
        lam * (maxWasserstein1On X D p₀ + (γ / (1 - lam)) * Δ) :=
      (wasserstein1_transitionIter_self_le hlam₀ hlam₁.le (n (k + 1)) hp_k
        (hStand.prob_D q₀)).trans
        ((mul_le_mul_of_nonneg_right hpow (wasserstein1_nonneg _ _)).trans
          (mul_le_mul_of_nonneg_left (ih w.1 w.2.1) hlam₀))
    have hstep_x : ‖x_k - x_next‖ ≤ 4 * (finrank ℝ E : ℝ) * ℓStar / (α * δ) := by
      have hproj := norm_projSet_sub_projSet_le (hX.one_sub_smul_nonempty (δ / r))
        (hX.isClosed_one_sub_smul (δ / r)) (hX.convex_one_sub_smul (δ / r)) x_k
        (x_k - η (k + 1) • zoGradEst (finrank ℝ E) δ ℓ x_k (w.2.1 : E) w.2.2)
      rw [projSet_eq_self_of_mem hx_k,
        show x_k - (x_k - η (k + 1) • zoGradEst (finrank ℝ E) δ ℓ x_k (w.2.1 : E) w.2.2) =
          η (k + 1) • zoGradEst (finrank ℝ E) δ ℓ x_k (w.2.1 : E) w.2.2 by abel,
        norm_smul, Real.norm_of_nonneg (hη_nn (k + 1) (by omega))] at hproj
      have hgest : ‖zoGradEst (finrank ℝ E) δ ℓ x_k (w.2.1 : E) w.2.2‖ ≤
          ((finrank ℝ E : ℝ) / δ) * ℓStar := by
        rw [zoGradEst_def, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
          Real.norm_eq_abs, norm_eq_of_mem_sphere w.2.1, mul_one]
        exact mul_le_mul_of_nonneg_left (hBdd.abs_le hq₀ _) (by positivity)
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

/-- **Arbitrary-`r > 0` Lemma 2 (`zo_dynamic_bias_rescaled`)**: under `(1 - δ / r) • X`
projection, for every `r > 0`, `0 < δ ≤ r`, `0 ≤ lam < 1`, `x₁ ∈ (1 - δ / r) • X`,
`η s = 4 / (α s)`, and `1 ≤ n s`, the dynamic gradient bias satisfies the sharp bound
`(d / δ) * L * lam^(n (k + 1)) * (W̄(p₀) + (γ / (1 - lam)) * (4 d ℓ_* / (α δ) + 2 δ))`. -/
theorem zo_dynamic_bias_rescaled [Nontrivial E] {X : Set E} {r R L β ξ γ G H ℓStar δ lam : ℝ}
    {n : ℕ → ℕ} {η : ℕ → ℝ} {p₀ : Measure Z} {ℓ : E → Z → ℝ} {D : E → Measure Z} {x₁ : E}
    (hX : IsDecisionSet X r R) (hStand : StandingAssumptions X ℓ D L β ξ γ)
    (hSmooth : IsSmoothPerformativeRisk ℓ D G H) (hBdd : IsBoundedLossOn X ℓ ℓStar)
    (hα : 0 < ξ - 2 * γ * β) (hδ₀ : 0 < δ) (hδr : δ ≤ r)
    (hlam₀ : 0 ≤ lam) (hlam₁ : lam < 1) (hx₁ : x₁ ∈ (1 - δ / r) • X)
    (hp₀ : IsFiniteFirstMomentProb p₀)
    (hη : ∀ s : ℕ, 1 ≤ s → η s = 4 / ((ξ - 2 * γ * β) * (s : ℝ)))
    (hn_pos : ∀ s : ℕ, 1 ≤ s → 1 ≤ n s) (k : ℕ) (w : zoHistSpace E Z k) :
    ‖gradient (smoothedEpochRisk δ lam (n (k + 1))
        (zoDistScaled X r δ lam n η p₀ ℓ D x₁ k w) ℓ D)
        (zoPreIterScaled X r δ η ℓ x₁ k w) -
      gradient (smoothedRisk δ ℓ D) (zoPreIterScaled X r δ η ℓ x₁ k w)‖ ≤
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
    hδ₀ hlam₀ hlam₁.le
    (isFiniteFirstMomentProb_zoDistScaled r δ n η hStand hlam₀ hlam₁.le hp₀ x₁ k w)
    (zoPreIterScaled X r δ η ℓ x₁ k w)
    (wasserstein1_zoDistScaled_le hX hStand hBdd hα hδ₀ hδr hlam₀ hlam₁ hx₁ hp₀ hη_nn hη_le
      hn_pos k w)

end RescaledDynamicBias

/-! ### 3. Rescaled perturbed minimizer (`Lemma 8`), Theorem 1, and Corollary 1 for `r > 0` -/

section RescaledPerturbedOpt

/-- Selected minimizer `x̄_r^δ` of `smoothedRisk δ ℓ D` over `(1 - δ / r) • X`, or `0` if none
exists. -/
@[nolint defsWithUnderscore]
noncomputable def perturbedOptScaled {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Z]
    (X : Set E) (r δ : ℝ) (ℓ : E → Z → ℝ) (D : E → Measure Z) : E :=
  @dite _ (∃ x : E, x ∈ (1 - δ / r) • X ∧ IsMinOn (smoothedRisk δ ℓ D) ((1 - δ / r) • X) x)
    (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0)

/-- Definitional unfolding of `perturbedOptScaled`. -/
theorem perturbedOptScaled_def {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Z]
    (X : Set E) (r δ : ℝ) (ℓ : E → Z → ℝ) (D : E → Measure Z) :
    perturbedOptScaled X r δ ℓ D =
      @dite _ (∃ x : E, x ∈ (1 - δ / r) • X ∧ IsMinOn (smoothedRisk δ ℓ D) ((1 - δ / r) • X) x)
        (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0) := by rfl

variable {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  [CompleteSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z] [SecondCountableTopology Z]
  {ℓ : E → Z → ℝ} {D : E → Measure Z}

/-- Existence and uniqueness of the minimizer of `smoothedRisk δ ℓ D` on `(1 - δ / r) • X`
for arbitrary `r > 0`, `0 ≤ δ ≤ r`, and `H * δ < ξ - 2 * γ * β`. -/
theorem existsUnique_isMinOn_smoothedRisk_rescaled {X : Set E} {r R L β ξ γ G H δ : ℝ}
    (hX : IsDecisionSet X r R) (hStand : StandingAssumptions X ℓ D L β ξ γ)
    (hMix : IsMixtureDominant X ℓ D) (hSmooth : IsSmoothPerformativeRisk ℓ D G H)
    (hδ₀ : 0 ≤ δ) (hδr : δ ≤ r) (hδH : H * δ < ξ - 2 * γ * β) :
    ∃! x : E, x ∈ (1 - δ / r) • X ∧ IsMinOn (smoothedRisk δ ℓ D) ((1 - δ / r) • X) x := by
  have hα : 0 < ξ - 2 * γ * β := lt_of_le_of_lt (mul_nonneg hSmooth.H_nonneg hδ₀) hδH
  have hδr₀ : 0 ≤ δ / r := div_nonneg hδ₀ hX.r_pos.le
  have hδr₁ : δ / r ≤ 1 := (div_le_one hX.r_pos).mpr hδr
  have hS_sub : (1 - δ / r) • X ⊆ X := hX.one_sub_smul_subset hδr₀ hδr₁
  have hS_comp : IsCompact ((1 - δ / r) • X) :=
    hX.isCompact.image (continuous_const.smul continuous_id)
  have hscX := strongConvexOn_smoothedRisk_sub hX.convex hStand hMix hSmooth hδ₀
  have hscS : StrongConvexOn ((1 - δ / r) • X) (ξ - 2 * γ * β - H * δ) (smoothedRisk δ ℓ D) :=
    ⟨hX.convex_one_sub_smul (δ / r),
      fun u hu v hv a b ha hb hab ↦ hscX.2 (hS_sub hu) (hS_sub hv) ha hb hab⟩
  obtain ⟨x₀, hx₀, hmin₀⟩ :=
    hS_comp.exists_isMinOn (hX.one_sub_smul_nonempty (δ / r))
      (differentiable_smoothedRisk hSmooth δ).continuous.continuousOn
  exact ⟨x₀, ⟨hx₀, hmin₀⟩, fun y hy ↦
    Performative.eq_of_isMinOn_of_strongConvexOn (sub_pos.mpr hδH) hscS hy.1 hx₀ hy.2 hmin₀⟩

/-- Membership `perturbedOptScaled X r δ ℓ D ∈ (1 - δ / r) • X`. -/
theorem perturbedOptScaled_mem {X : Set E} {r R L β ξ γ G H δ : ℝ}
    (hX : IsDecisionSet X r R) (hStand : StandingAssumptions X ℓ D L β ξ γ)
    (hMix : IsMixtureDominant X ℓ D) (hSmooth : IsSmoothPerformativeRisk ℓ D G H)
    (hδ₀ : 0 ≤ δ) (hδr : δ ≤ r) (hδH : H * δ < ξ - 2 * γ * β) :
    perturbedOptScaled X r δ ℓ D ∈ (1 - δ / r) • X := by
  have hex : ∃ x : E, x ∈ (1 - δ / r) • X ∧ IsMinOn (smoothedRisk δ ℓ D) ((1 - δ / r) • X) x :=
    (existsUnique_isMinOn_smoothedRisk_rescaled hX hStand hMix hSmooth hδ₀ hδr hδH).exists
  rw [perturbedOptScaled_def, dite_eq_left hex]
  exact hex.choose_spec.1

/-- Minimality `IsMinOn (smoothedRisk δ ℓ D) ((1 - δ / r) • X) (perturbedOptScaled X r δ ℓ D)`. -/
theorem perturbedOptScaled_isMinOn {X : Set E} {r R L β ξ γ G H δ : ℝ}
    (hX : IsDecisionSet X r R) (hStand : StandingAssumptions X ℓ D L β ξ γ)
    (hMix : IsMixtureDominant X ℓ D) (hSmooth : IsSmoothPerformativeRisk ℓ D G H)
    (hδ₀ : 0 ≤ δ) (hδr : δ ≤ r) (hδH : H * δ < ξ - 2 * γ * β) :
    IsMinOn (smoothedRisk δ ℓ D) ((1 - δ / r) • X) (perturbedOptScaled X r δ ℓ D) := by
  have hex : ∃ x : E, x ∈ (1 - δ / r) • X ∧ IsMinOn (smoothedRisk δ ℓ D) ((1 - δ / r) • X) x :=
    (existsUnique_isMinOn_smoothedRisk_rescaled hX hStand hMix hSmooth hδ₀ hδr hδH).exists
  rw [perturbedOptScaled_def, dite_eq_left hex]
  exact hex.choose_spec.2

/-- First-order variational optimality of `perturbedOptScaled X r δ ℓ D` on `(1 - δ / r) • X`. -/
theorem isFirstOrderOptimalOn_perturbedOptScaled {X : Set E} {r R L β ξ γ G H δ : ℝ}
    (hX : IsDecisionSet X r R) (hStand : StandingAssumptions X ℓ D L β ξ γ)
    (hMix : IsMixtureDominant X ℓ D) (hSmooth : IsSmoothPerformativeRisk ℓ D G H)
    (hδ₀ : 0 ≤ δ) (hδr : δ ≤ r) (hδH : H * δ < ξ - 2 * γ * β) :
    Performative.IsFirstOrderOptimalOn ((1 - δ / r) • X) (gradient (smoothedRisk δ ℓ D))
      (perturbedOptScaled X r δ ℓ D) :=
  Performative.isFirstOrderOptimalOn_of_isMinOn (hX.convex_one_sub_smul (δ / r))
    (perturbedOptScaled_mem hX hStand hMix hSmooth hδ₀ hδr hδH)
    (perturbedOptScaled_isMinOn hX hStand hMix hSmooth hδ₀ hδr hδH)
    (hasGradientAt_iff_hasFDerivAt_innerSL.mp
      ((differentiable_smoothedRisk hSmooth δ _).hasGradientAt))

/-- **Arbitrary-`r > 0` distance bound between `performativeOpt` and `perturbedOptScaled`**
(`lem:distance_between_opt` under `(1 - δ / r) • X`): for all `r > 0`, `0 ≤ δ ≤ r`, and
`H * δ < ξ - 2 * γ * β`,
`‖x* - x̄_r^δ‖ ≤ δ * (((1 + G / α) / r) * ‖x*‖ + G / α)` where `α = ξ - 2 * γ * β`. -/
theorem norm_performativeOpt_sub_perturbedOptScaled_le {X : Set E} {r R L β ξ γ G H δ : ℝ}
    (hX : IsDecisionSet X r R) (hStand : StandingAssumptions X ℓ D L β ξ γ)
    (hMix : IsMixtureDominant X ℓ D) (hSmooth : IsSmoothPerformativeRisk ℓ D G H)
    (hδ₀ : 0 ≤ δ) (hδr : δ ≤ r) (hδH : H * δ < ξ - 2 * γ * β) :
    ‖performativeOpt X ℓ D - perturbedOptScaled X r δ ℓ D‖ ≤
      δ * (((1 + G / (ξ - 2 * γ * β)) / r) * ‖performativeOpt X ℓ D‖ +
        G / (ξ - 2 * γ * β)) := by
  set α := ξ - 2 * γ * β
  have hα : 0 < α := lt_of_le_of_lt (mul_nonneg hSmooth.H_nonneg hδ₀) hδH
  have hr_pos := hX.r_pos
  have hδr₀ : 0 ≤ δ / r := div_nonneg hδ₀ hr_pos.le
  have hδr₁ : δ / r ≤ 1 := (div_le_one hr_pos).mpr hδr
  set xStar := performativeOpt X ℓ D; set xBar := perturbedOptScaled X r δ ℓ D
  have hxStar_opt := performativeOpt_isPerformativelyOptimal hX hStand hMix hα
  have hxBar_mem := perturbedOptScaled_mem hX hStand hMix hSmooth hδ₀ hδr hδH
  rcases eq_or_lt_of_le hδr₁ with h_eq_one | hδr_lt_one
  · have hδ_eq_r : δ = r := (div_eq_one_iff_eq hr_pos.ne').mp h_eq_one
    have hxBar0 : xBar = 0 := by rwa [h_eq_one, sub_self, zero_smul_set hX.nonempty] at hxBar_mem
    rw [hxBar0, sub_zero]
    have hdiv_r : δ * (((1 + G / α) / r) * ‖xStar‖ + G / α) =
        (1 + G / α) * ‖xStar‖ + δ * (G / α) := by
      rw [hδ_eq_r]; field_simp [hr_pos.ne']
    rw [hdiv_r]
    nlinarith [div_nonneg hSmooth.G_nonneg hα.le, norm_nonneg xStar]
  · set τ := 1 - δ / r; have hτ : 0 < τ := sub_pos.mpr hδr_lt_one
    obtain ⟨xTilde, hxTilde_mem, hxTilde_min⟩ :=
      (hX.isCompact.image (continuous_const.smul continuous_id)).exists_isMinOn
        (hX.one_sub_smul_nonempty (δ / r)) hSmooth.contDiff.continuous.continuousOn
    have hscX := strongConvexOn_performativeRisk hX.convex hStand hMix
    have hscτ : StrongConvexOn (τ • X) α (performativeRisk ℓ D) :=
      ⟨hX.convex_one_sub_smul (δ / r), fun u hu v hv a b ha hb hab ↦
        hscX.2 (hX.one_sub_smul_subset hδr₀ hδr₁ hu) (hX.one_sub_smul_subset hδr₀ hδr₁ hv)
          ha hb hab⟩
    have hfo_τxStar : Performative.IsFirstOrderOptimalOn (τ • X)
        (fun _ ↦ gradient (performativeRisk ℓ D) xStar) (τ • xStar) := by
      rw [← neg_mem_convexNormalCone_iff_isFirstOrderOptimalOn, convexNormalCone_smul_pos hτ,
        neg_mem_convexNormalCone_iff_isFirstOrderOptimalOn]
      exact Performative.isFirstOrderOptimalOn_of_isMinOn hX.convex hxStar_opt.mem
        hxStar_opt.isMinOn (hasGradientAt_iff_hasFDerivAt_innerSL.mp
          (hSmooth.differentiable xStar).hasGradientAt)
    have hfo_xTilde : Performative.IsFirstOrderOptimalOn (τ • X)
        (gradient (performativeRisk ℓ D)) xTilde :=
      Performative.isFirstOrderOptimalOn_of_isMinOn (hX.convex_one_sub_smul (δ / r)) hxTilde_mem
        hxTilde_min (hasGradientAt_iff_hasFDerivAt_innerSL.mp
          (hSmooth.differentiable xTilde).hasGradientAt)
    have hgrad_shift : ‖gradient (performativeRisk ℓ D) (τ • xStar) -
        gradient (performativeRisk ℓ D) xStar‖ ≤ G * ((δ / r) * ‖xStar‖) :=
      (hSmooth.lip_gradient _ _).trans_eq (by
        rw [show τ • xStar - xStar = -((δ / r) • xStar) by dsimp [τ]; module, norm_neg,
          norm_smul, Real.norm_of_nonneg hδr₀])
    have h1 := Performative.norm_sub_le_of_isFirstOrderOptimalOn_strongConvex hα hscτ
      (hasGradientAt_iff_hasFDerivAt_innerSL.mp (hSmooth.differentiable xTilde).hasGradientAt)
      (hasGradientAt_iff_hasFDerivAt_innerSL.mp (hSmooth.differentiable (τ • xStar)).hasGradientAt)
      hfo_xTilde hfo_τxStar hgrad_shift
    have hpart1 : ‖xStar - xTilde‖ ≤ (δ / r) * (1 + G / α) * ‖xStar‖ := by
      calc ‖xStar - xTilde‖ = ‖(xStar - τ • xStar) - (xTilde - τ • xStar)‖ := by abel_nf
        _ ≤ ‖xStar - τ • xStar‖ + ‖xTilde - τ • xStar‖ := norm_sub_le _ _
        _ ≤ (δ / r) * ‖xStar‖ + (G * ((δ / r) * ‖xStar‖)) / α := by
            rw [show xStar - τ • xStar = (δ / r) • xStar by dsimp [τ]; module, norm_smul,
              Real.norm_of_nonneg hδr₀]; linarith [h1]
        _ = (δ / r) * (1 + G / α) * ‖xStar‖ := by ring
    have hpart2 := Performative.norm_sub_le_of_isFirstOrderOptimalOn_strongConvex hα hscτ
      (hasGradientAt_iff_hasFDerivAt_innerSL.mp (hSmooth.differentiable xTilde).hasGradientAt)
      (hasGradientAt_iff_hasFDerivAt_innerSL.mp (hSmooth.differentiable xBar).hasGradientAt)
      hfo_xTilde (isFirstOrderOptimalOn_perturbedOptScaled hX hStand hMix hSmooth hδ₀ hδr hδH)
      (norm_gradient_performativeRisk_sub_smoothedRisk_le hSmooth hδ₀ xBar)
    calc ‖xStar - xBar‖ ≤ ‖xStar - xTilde‖ + ‖xTilde - xBar‖ :=
          norm_sub_le_norm_sub_add_norm_sub xStar xTilde xBar
      _ ≤ (δ / r) * (1 + G / α) * ‖xStar‖ + (G * δ) / α := add_le_add hpart1 hpart2
      _ = δ * (((1 + G / α) / r) * ‖xStar‖ + G / α) := by ring

end RescaledPerturbedOpt

section RescaledConvergenceAndComplexity

variable {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [BorelSpace Z]
  [SecondCountableTopology Z] in
/-- Arbitrary-`r > 0` convex-geometric bound `(ξ - 2 * γ * β) * r * ‖w‖ ≤ 4 * ℓStar` for every
`w ∈ X`. -/
theorem alpha_mul_r_norm_le_four_mul_ellStar [CompleteSpace E] {X : Set E}
    {r R L β ξ γ ℓStar : ℝ} {ℓ : E → Z → ℝ} {D : E → Measure Z}
    (hX : IsDecisionSet X r R) (hStand : StandingAssumptions X ℓ D L β ξ γ)
    (hBdd : IsBoundedLossOn X ℓ ℓStar) {w : E} (hw : w ∈ X) :
    (ξ - 2 * γ * β) * r * ‖w‖ ≤ 4 * ℓStar := by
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
    have hle_ξ : (ξ - 2 * γ * β) * r ≤ ξ * r :=
      mul_le_mul_of_nonneg_right (by linarith) hr_pos.le
    exact (mul_le_mul_of_nonneg_right hle_ξ hnw.le).trans hξrw

omit [MeasurableSpace E] [BorelSpace E] [BorelSpace Z] [SecondCountableTopology Z] in
/-- Strictly positive loss bound `0 < ℓStar` for arbitrary `r > 0` whenever `[Nontrivial E]`. -/
theorem ellStar_pos_of_nontrivial_rescaled [Nontrivial E] {X : Set E} {r R L β ξ γ ℓStar : ℝ}
    {ℓ : E → Z → ℝ} {D : E → Measure Z} (hX : IsDecisionSet X r R)
    (hStand : StandingAssumptions X ℓ D L β ξ γ) (hBdd : IsBoundedLossOn X ℓ ℓStar)
    (hα : 0 < ξ - 2 * γ * β) : 0 < ℓStar := by
  obtain ⟨u, hu⟩ := exists_norm_eq E one_pos.le
  have hru_mem : r • u ∈ X := hX.closedBall_subset (by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hX.r_pos.le, hu,
      mul_one])
  have hbound := alpha_mul_r_norm_le_four_mul_ellStar hX hStand hBdd hru_mem
  rw [norm_smul, Real.norm_of_nonneg hX.r_pos.le, hu, mul_one] at hbound
  have hr2 : 0 < (ξ - 2 * γ * β) * r * r := by have := hX.r_pos; positivity
  linarith

omit [SecondCountableTopology Z] in
/-- Square-integrability of `zoIterScaled X r δ η ℓ x₁ t - y` under `zoPathLawScaled`. -/
theorem integrable_sq_zoIterScaled [Nontrivial E] {X : Set E} {r R L β ξ γ δ lam : ℝ}
    {n : ℕ → ℕ} {η : ℕ → ℝ} {p₀ : Measure Z} {ℓ : E → Z → ℝ} {D : E → Measure Z} {x₁ : E}
    (hX : IsDecisionSet X r R) (hStand : StandingAssumptions X ℓ D L β ξ γ)
    (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1) (hx₁ : x₁ ∈ (1 - δ / r) • X)
    (hp₀ : IsFiniteFirstMomentProb p₀)
    (hm : ∀ k : ℕ, Measurable (zoObsMeasureMapScaled X r δ lam n η p₀ ℓ D x₁ k))
    (t : ℕ) (y : E) :
    Integrable (fun w ↦ ‖zoIterScaled X r δ η ℓ x₁ t w - y‖ ^ 2)
      (zoPathLawScaled X r δ lam n η p₀ ℓ D x₁ t) := by
  have _ := isProbabilityMeasure_zoPathLawScaled hStand hlam₀ hlam₁ hp₀ hm t
  have hsmul_cont : Continuous (fun x : E ↦ (1 - δ / r) • x) := by fun_prop
  obtain ⟨M_S, hM_S⟩ := (hX.isCompact.image hsmul_cont).isBounded.exists_norm_le
  have hmeas : Measurable (zoIterScaled X r δ η ℓ x₁ t) := by
    cases t with
    | zero => exact measurable_const
    | succ k => exact (measurable_zoPreIterScaled δ η hX hStand x₁ k).comp measurable_fst
  refine Integrable.of_bound (((hmeas.sub measurable_const).norm).pow_const 2).aestronglyMeasurable
    ((M_S + ‖y‖) ^ 2) (.of_forall fun w ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _)
    ((norm_sub_le _ _).trans (add_le_add (hM_S _ (zoIterScaled_mem hX η ℓ hx₁ t w)) le_rfl)) 2

/-- General expected squared-distance contraction to a strongly convex minimizer on
`(1 - δ / r) • X`. -/
theorem zo_expected_sq_dist_scaled_le [Nontrivial E]
    {X : Set E} {r R L β ξ γ G H δ lam μ_sc G_est : ℝ}
    {n : ℕ → ℕ} {η : ℕ → ℝ} {p₀ : Measure Z} {ℓ : E → Z → ℝ} {D : E → Measure Z}
    {x₁ xBar : E}
    (hX : IsDecisionSet X r R) (hStand : StandingAssumptions X ℓ D L β ξ γ)
    (hSmooth : IsSmoothPerformativeRisk ℓ D G H)
    (hδ : 0 < δ) (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1)
    (hx₁ : x₁ ∈ (1 - δ / r) • X) (hp₀ : IsFiniteFirstMomentProb p₀)
    (hm : ∀ k : ℕ, Measurable (zoObsMeasureMapScaled X r δ lam n η p₀ ℓ D x₁ k))
    (hμ : 0 < μ_sc) (hGest : 0 < G_est)
    (hsc : StrongConvexOn ((1 - δ / r) • X) μ_sc (smoothedRisk δ ℓ D))
    (hopt : Performative.IsFirstOrderOptimalOn ((1 - δ / r) • X)
      (gradient (smoothedRisk δ ℓ D)) xBar)
    (hη : ∀ s : ℕ, 1 ≤ s → η s = 2 / (μ_sc * (s : ℝ)))
    (hest_le : ∀ (k : ℕ) (w₀ : zoHistSpace E Z k) (v : sphere (0 : E) 1) (z : Z),
      ‖zoGradEst (finrank ℝ E) δ ℓ (zoPreIterScaled X r δ η ℓ x₁ k w₀) (v : E) z‖ ≤ G_est)
    (hbias_le : ∀ (k : ℕ) (w₀ : zoHistSpace E Z k),
      ‖gradient (smoothedEpochRisk δ lam (n (k + 1))
          (zoDistScaled X r δ lam n η p₀ ℓ D x₁ k w₀) ℓ D)
          (zoPreIterScaled X r δ η ℓ x₁ k w₀) -
        gradient (smoothedRisk δ ℓ D) (zoPreIterScaled X r δ η ℓ x₁ k w₀)‖ ^ 2 ≤
      η (k + 1) * μ_sc * G_est ^ 2) :
    ∀ t : ℕ, 1 ≤ t →
      (∫ w, ‖zoIterScaled X r δ η ℓ x₁ t w - xBar‖ ^ 2
          ∂zoPathLawScaled X r δ lam n η p₀ ℓ D x₁ t) ≤
        max (‖x₁ - xBar‖ ^ 2) (16 * G_est ^ 2 / μ_sc ^ 2) / (t : ℝ) := by
  have hprob (t : ℕ) : IsProbabilityMeasure (zoPathLawScaled X r δ lam n η p₀ ℓ D x₁ t) :=
    isProbabilityMeasure_zoPathLawScaled hStand hlam₀ hlam₁ hp₀ hm t
  have hS_closed := hX.isClosed_one_sub_smul (δ / r)
  have hS_conv := hX.convex_one_sub_smul (δ / r)
  have hS_ne := hX.one_sub_smul_nonempty (δ / r)
  have hsmul_cont : Continuous (fun x : E ↦ (1 - δ / r) • x) := by fun_prop
  obtain ⟨M_S, hM_S⟩ := (hX.isCompact.image hsmul_cont).isBounded.exists_norm_le
  have hint_pre (k : ℕ) :
      Integrable (fun w ↦ ‖zoPreIterScaled X r δ η ℓ x₁ k w - xBar‖ ^ 2)
        (zoPathLawScaled X r δ lam n η p₀ ℓ D x₁ k) := by
    have _ := hprob k
    have hmeas : Measurable (fun w ↦ ‖zoPreIterScaled X r δ η ℓ x₁ k w - xBar‖ ^ 2) :=
      (((measurable_zoPreIterScaled δ η hX hStand x₁ k).sub measurable_const).norm).pow_const 2
    refine Integrable.of_bound hmeas.aestronglyMeasurable ((M_S + ‖xBar‖) ^ 2)
      (.of_forall fun w ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((norm_sub_le _ _).trans (add_le_add (hM_S _ (zoPreIterScaled_mem hX η ℓ hx₁ k w)) le_rfl)) 2
  have hiter_eq_pre (k : ℕ) :
      (∫ w, ‖zoIterScaled X r δ η ℓ x₁ (k + 1) w - xBar‖ ^ 2
          ∂zoPathLawScaled X r δ lam n η p₀ ℓ D x₁ (k + 1)) =
      (∫ w₀, ‖zoPreIterScaled X r δ η ℓ x₁ k w₀ - xBar‖ ^ 2
          ∂zoPathLawScaled X r δ lam n η p₀ ℓ D x₁ k) := by
    have _ : IsProbabilityMeasure (uniformSphereMeasure E) := inferInstance
    rw [integral_zoPathLawScaled_succ hStand hlam₀ hlam₁ hp₀ hm k
      (integrable_sq_zoIterScaled hX hStand hlam₀ hlam₁ hx₁ hp₀ hm (k + 1) xBar)]
    refine integral_congr_ae (.of_forall fun w₀ ↦ ?_)
    have hz_eq (v : sphere (0 : E) 1) :
        (∫ z, ‖zoIterScaled X r δ η ℓ x₁ (k + 1) (w₀, (v, z)) - xBar‖ ^ 2
          ∂transitionIter lam D (n (k + 1))
            (zoDistScaled X r δ lam n η p₀ ℓ D x₁ k w₀)
            (zoPreIterScaled X r δ η ℓ x₁ k w₀ + δ • (v : E))) =
        ‖zoPreIterScaled X r δ η ℓ x₁ k w₀ - xBar‖ ^ 2 := by
      have _ : IsProbabilityMeasure (transitionIter lam D (n (k + 1))
          (zoDistScaled X r δ lam n η p₀ ℓ D x₁ k w₀)
          (zoPreIterScaled X r δ η ℓ x₁ k w₀ + δ • (v : E))) :=
        (isFiniteFirstMomentProb_transitionIter hlam₀ hlam₁ (n (k + 1))
          (isFiniteFirstMomentProb_zoDistScaled r δ n η hStand hlam₀ hlam₁ hp₀ x₁ k w₀)
          (hStand.prob_D _)).isProbabilityMeasure
      change (∫ _z, ‖zoPreIterScaled X r δ η ℓ x₁ k w₀ - xBar‖ ^ 2 ∂_) = _
      rw [integral_const, probReal_univ, one_smul]
    simp_rw [hz_eq]
    rw [integral_const, probReal_univ, one_smul]
  let Dseq : ℕ → ℝ := fun s ↦
    ∫ w, ‖zoIterScaled X r δ η ℓ x₁ s w - xBar‖ ^ 2 ∂zoPathLawScaled X r δ lam n η p₀ ℓ D x₁ s
  have hD_nn (s : ℕ) (_ : 1 ≤ s) : 0 ≤ Dseq s := integral_nonneg fun _ ↦ sq_nonneg _
  have hD1 : Dseq 1 = ‖x₁ - xBar‖ ^ 2 := by
    have _ := hprob 0
    dsimp [Dseq]; rw [hiter_eq_pre 0]
    simp_rw [zoPreIterScaled_zero]
    rw [integral_const, probReal_univ, one_smul]
  set a := 8 * G_est ^ 2 / μ_sc ^ 2
  have ha_pos : 0 < a := by positivity
  have hloss_cont := continuous_uncurry_loss_scaled hStand
  have hrec (s : ℕ) (hs : 1 ≤ s) :
      Dseq (s + 1) ≤ (1 - 2 / ((s : ℝ) + 0)) * Dseq s + a / ((s : ℝ) + 0) ^ 2 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
    dsimp [Dseq]; rw [hiter_eq_pre (k + 1), hiter_eq_pre k]
    have _ := hprob k
    have _ := isMarkovKernel_zoObsKernelScaled hStand hlam₀ hlam₁ hp₀ (hm k)
    let κ₁ := Kernel.const (zoHistSpace E Z k) (uniformSphereMeasure E)
    let κ := κ₁ ⊗ₖ zoObsKernelScaled X r δ lam n η p₀ ℓ D x₁ k (hm k)
    have hpre1 := hint_pre (k + 1)
    rw [integral_zoHistSpace_eq_compProd (zoPathLawScaled_succ_eq_compProd_kernel (hm k)) hpre1]
    set η_s := η (k + 1)
    have hη_eq : η_s = 2 / (μ_sc * ((k + 1 : ℕ) : ℝ)) := hη (k + 1) (by omega)
    have hs_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hη_pos : 0 < η_s := by rw [hη_eq]; positivity
    have hstep_pt (w₀ : zoHistSpace E Z k) :
        (∫ vz, ‖zoPreIterScaled X r δ η ℓ x₁ (k + 1) (w₀, vz) - xBar‖ ^ 2 ∂κ w₀) ≤
        (1 - 2 / ((k + 1 : ℕ) : ℝ)) * ‖zoPreIterScaled X r δ η ℓ x₁ k w₀ - xBar‖ ^ 2 +
          a / ((k + 1 : ℕ) : ℝ) ^ 2 := by
      have _ : IsProbabilityMeasure (κ w₀) := IsMarkovKernel.isProbabilityMeasure w₀
      set x_s := zoPreIterScaled X r δ η ℓ x₁ k w₀
      set p_prev := zoDistScaled X r δ lam n η p₀ ℓ D x₁ k w₀
      have hx_s := zoPreIterScaled_mem hX η ℓ hx₁ k w₀
      have hp_prev := isFiniteFirstMomentProb_zoDistScaled r δ n η hStand hlam₀ hlam₁ hp₀ x₁ k w₀
      have hxBar_self : projSet ((1 - δ / r) • X) xBar = xBar := projSet_eq_self_of_mem hopt.1
      have hpt (vz : sphere (0 : E) 1 × Z) :
          ‖zoPreIterScaled X r δ η ℓ x₁ (k + 1) (w₀, vz) - xBar‖ ^ 2 ≤
            ‖x_s - xBar‖ ^ 2 -
              2 * η_s * ((innerSL ℝ (x_s - xBar))
                (zoGradEst (finrank ℝ E) δ ℓ x_s (vz.1 : E) vz.2)) +
              η_s ^ 2 * G_est ^ 2 := by
        change ‖projSet ((1 - δ / r) • X)
            (x_s - η_s • zoGradEst (finrank ℝ E) δ ℓ x_s (vz.1 : E) vz.2) - xBar‖ ^ 2 ≤ _
        rw [innerSL_apply_apply, real_inner_comm]
        have hne := norm_projSet_sub_projSet_le hS_ne hS_closed hS_conv
          (x_s - η_s • zoGradEst (finrank ℝ E) δ ℓ x_s (vz.1 : E) vz.2) xBar
        rw [hxBar_self] at hne
        have hsq_le : ‖projSet ((1 - δ / r) • X)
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
          (fun vz ↦ ‖zoPreIterScaled X r δ η ℓ x₁ (k + 1) (w₀, vz) - xBar‖ ^ 2) (κ w₀) := by
        have hm_vz : Measurable (fun vz : sphere (0 : E) 1 × Z ↦
            ‖zoPreIterScaled X r δ η ℓ x₁ (k + 1) (w₀, vz) - xBar‖ ^ 2) :=
          ((((measurable_zoPreIterScaled δ η hX hStand x₁ (k + 1)).comp
            (measurable_const.prodMk measurable_id)).sub measurable_const).norm).pow_const 2
        refine Integrable.of_bound hm_vz.aestronglyMeasurable ((M_S + ‖xBar‖) ^ 2)
          (.of_forall fun vz ↦ ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
          (add_le_add (hM_S _ (zoPreIterScaled_mem hX η ℓ hx₁ (k + 1) (w₀, vz))) le_rfl)) 2
      have hgest_int : Integrable
          (fun vz : sphere (0 : E) 1 × Z ↦ zoGradEst (finrank ℝ E) δ ℓ x_s (vz.1 : E) vz.2)
          (κ w₀) := by
        have hv_m : Measurable (fun vz : sphere (0 : E) 1 × Z ↦ (vz.1 : E)) :=
          measurable_subtype_coe.comp measurable_fst
        have hm_g : Measurable
            (fun vz : sphere (0 : E) 1 × Z ↦
              zoGradEst (finrank ℝ E) δ ℓ x_s (vz.1 : E) vz.2) := by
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
        (fun w₀ ↦ ∫ vz, ‖zoPreIterScaled X r δ η ℓ x₁ (k + 1) (w₀, vz) - xBar‖ ^ 2 ∂κ w₀)
        (zoPathLawScaled X r δ lam n η p₀ ℓ D x₁ k) := by
      simpa [Real.norm_of_nonneg (sq_nonneg _)] using
        integrable_zoHistSpace_compProd_intNorm
          (zoPathLawScaled_succ_eq_compProd_kernel (hm k)) hpre1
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

/-- **Arbitrary-`r > 0` Theorem 1 (`zo_convergence_rescaled`)**: under `(1 - δ / r) • X`
projection, for **every** `r > 0` (with no `1 ≤ r` assumption), `0 < δ ≤ r`,
`H * δ ≤ (ξ - 2 * γ * β) / 2`, `0 < lam < 1`, `x₁ ∈ (1 - δ / r) • X`, `η t = 4 / (α t)`,
`1 ≤ n t`, and the repaired epoch-length lower bound, rescaled Algorithm 1 achieves the
`O(d^2 / (t α^2 δ^2) + δ^2)` expected squared distance to `performativeOpt X ℓ D`. -/
theorem zo_convergence_rescaled [Nontrivial E] {X : Set E} {r R L β ξ γ G H ℓStar δ lam : ℝ}
    {n : ℕ → ℕ} {η : ℕ → ℝ} {p₀ : Measure Z} {ℓ : E → Z → ℝ} {D : E → Measure Z} {x₁ : E}
    (hX : IsDecisionSet X r R) (hStand : StandingAssumptions X ℓ D L β ξ γ)
    (hMix : IsMixtureDominant X ℓ D) (hSmooth : IsSmoothPerformativeRisk ℓ D G H)
    (hBdd : IsBoundedLossOn X ℓ ℓStar) (hα : 0 < ξ - 2 * γ * β)
    (hδ₀ : 0 < δ) (hδr : δ ≤ r) (hδH : H * δ ≤ (ξ - 2 * γ * β) / 2)
    (hlam₀ : 0 < lam) (hlam₁ : lam < 1)
    (hx₁ : x₁ ∈ (1 - δ / r) • X) (hp₀ : IsFiniteFirstMomentProb p₀)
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
      (∫ w, ‖zoIterScaled X r δ η ℓ x₁ t w - performativeOpt X ℓ D‖ ^ 2
          ∂zoPathLawScaled X r δ lam n η p₀ ℓ D x₁ t) ≤
        2 * max ((ξ - 2 * γ * β) ^ 2 * δ ^ 2 * ‖x₁ - perturbedOptScaled X r δ ℓ D‖ ^ 2)
            (64 * (finrank ℝ E : ℝ) ^ 2 * ℓStar ^ 2) /
          ((t : ℝ) * (ξ - 2 * γ * β) ^ 2 * δ ^ 2) +
        2 * δ ^ 2 * (((1 + G / (ξ - 2 * γ * β)) / r) * ‖performativeOpt X ℓ D‖ +
          G / (ξ - 2 * γ * β)) ^ 2 := by
  set α := ξ - 2 * γ * β
  set d : ℝ := (finrank ℝ E : ℝ)
  have hd_pos : 0 < d := Nat.cast_pos.mpr Module.finrank_pos
  have hL_pos : 0 < L := L_pos_of_nontrivial hX hStand
  have hℓ_pos : 0 < ℓStar := ellStar_pos_of_nontrivial_rescaled hX hStand hBdd hα
  have hδH_lt : H * δ < α := by linarith
  have hδr₀ : 0 ≤ δ / r := div_nonneg hδ₀.le hX.r_pos.le
  have hδr₁ : δ / r ≤ 1 := (div_le_one hX.r_pos).mpr hδr
  have hm := measurable_zoObsMeasureMapScaled n η p₀ hX hStand hδ₀.le hδr hlam₀.le hlam₁.le hx₁
  set xBar := perturbedOptScaled X r δ ℓ D
  set xStar := performativeOpt X ℓ D
  have hscX := strongConvexOn_smoothedRisk (c := 1 / 2) hX.convex hStand hMix hSmooth hδ₀.le
    (by linarith)
  have hsc : StrongConvexOn ((1 - δ / r) • X) (α / 2) (smoothedRisk δ ℓ D) :=
    ⟨hX.convex_one_sub_smul (δ / r), fun u hu v hv a b ha hb hab ↦ by
      have h := hscX.2 (hX.one_sub_smul_subset hδr₀ hδr₁ hu)
        (hX.one_sub_smul_subset hδr₀ hδr₁ hv) ha hb hab
      convert h using 2; ring⟩
  have hopt := isFirstOrderOptimalOn_perturbedOptScaled hX hStand hMix hSmooth hδ₀.le hδr hδH_lt
  set G_est := (d / δ) * ℓStar
  have hGest_pos : 0 < G_est := by positivity
  have hη' (s : ℕ) (hs : 1 ≤ s) : η s = 2 / ((α / 2) * (s : ℝ)) := by
    rw [hη s hs]; field_simp [hα.ne']; ring
  have hest_le (k : ℕ) (w₀ : zoHistSpace E Z k) (v : sphere (0 : E) 1) (z : Z) :
      ‖zoGradEst (finrank ℝ E) δ ℓ (zoPreIterScaled X r δ η ℓ x₁ k w₀) (v : E) z‖ ≤ G_est := by
    have hq_mem : zoPreIterScaled X r δ η ℓ x₁ k w₀ + δ • (v : E) ∈ X :=
      hX.add_smul_mem_of_div_r hδ₀.le hδr (zoPreIterScaled_mem hX η ℓ hx₁ k w₀)
        (sphere_subset_closedBall v.2)
    rw [zoGradEst_def, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
      Real.norm_eq_abs, norm_eq_of_mem_sphere v, mul_one]
    exact mul_le_mul_of_nonneg_left (hBdd.abs_le hq_mem z) (by positivity)
  have hbias_le (k : ℕ) (w₀ : zoHistSpace E Z k) :
      ‖gradient (smoothedEpochRisk δ lam (n (k + 1))
          (zoDistScaled X r δ lam n η p₀ ℓ D x₁ k w₀) ℓ D)
          (zoPreIterScaled X r δ η ℓ x₁ k w₀) -
        gradient (smoothedRisk δ ℓ D) (zoPreIterScaled X r δ η ℓ x₁ k w₀)‖ ^ 2 ≤
      η (k + 1) * (α / 2) * G_est ^ 2 := by
    have hdb := zo_dynamic_bias_rescaled hX hStand hSmooth hBdd hα hδ₀ hδr hlam₀.le hlam₁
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
        (zoDistScaled X r δ lam n η p₀ ℓ D x₁ k w₀) ℓ D)
        (zoPreIterScaled X r δ η ℓ x₁ k w₀) -
        gradient (smoothedRisk δ ℓ D) (zoPreIterScaled X r δ η ℓ x₁ k w₀)‖ ≤ L * B := by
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
  have hmain := zo_expected_sq_dist_scaled_le hX hStand hSmooth hδ₀ hlam₀.le hlam₁.le hx₁ hp₀ hm
    (half_pos hα) hGest_pos hsc hopt hη' hest_le hbias_le
  intro t ht
  have _ := isProbabilityMeasure_zoPathLawScaled hStand hlam₀.le hlam₁.le hp₀ hm t
  have hint_x := integrable_sq_zoIterScaled hX hStand hlam₀.le hlam₁.le hx₁ hp₀ hm t
  have hpt_tri (w : zoHistSpace E Z t) :
      ‖zoIterScaled X r δ η ℓ x₁ t w - xStar‖ ^ 2 ≤
        2 * ‖zoIterScaled X r δ η ℓ x₁ t w - xBar‖ ^ 2 + 2 * ‖xStar - xBar‖ ^ 2 := by
    have h1 : ‖zoIterScaled X r δ η ℓ x₁ t w - xStar‖ ≤
        ‖zoIterScaled X r δ η ℓ x₁ t w - xBar‖ + ‖xStar - xBar‖ := by
      simpa [norm_sub_rev xBar xStar] using
        norm_sub_le_norm_sub_add_norm_sub (zoIterScaled X r δ η ℓ x₁ t w) xBar xStar
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
      (by nlinarith [sq_nonneg (‖zoIterScaled X r δ η ℓ x₁ t w - xBar‖ - ‖xStar - xBar‖)])
  have hint_mono := integral_mono_ae (hint_x xStar)
    (((hint_x xBar).const_mul 2).add (integrable_const (2 * ‖xStar - xBar‖ ^ 2)))
    (.of_forall hpt_tri)
  rw [integral_add' ((hint_x xBar).const_mul 2) (integrable_const _),
    integral_const_mul, integral_const, probReal_univ, one_smul] at hint_mono
  have hdist_sq : ‖xStar - xBar‖ ^ 2 ≤
      δ ^ 2 * (((1 + G / α) / r) * ‖xStar‖ + G / α) ^ 2 := by
    simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _)
      (norm_performativeOpt_sub_perturbedOptScaled_le hX hStand hMix hSmooth hδ₀.le hδr hδH_lt) 2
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
  have h1 : (∫ w, ‖zoIterScaled X r δ η ℓ x₁ t w - xBar‖ ^ 2
      ∂zoPathLawScaled X r δ lam n η p₀ ℓ D x₁ t) ≤
      max (α ^ 2 * δ ^ 2 * ‖x₁ - xBar‖ ^ 2) (64 * d ^ 2 * ℓStar ^ 2) /
        ((t : ℝ) * α ^ 2 * δ ^ 2) := (hmain t ht).trans_eq hmax_rewrite
  calc (∫ w, ‖zoIterScaled X r δ η ℓ x₁ t w - xStar‖ ^ 2
        ∂zoPathLawScaled X r δ lam n η p₀ ℓ D x₁ t)
      ≤ 2 * (∫ w, ‖zoIterScaled X r δ η ℓ x₁ t w - xBar‖ ^ 2
          ∂zoPathLawScaled X r δ lam n η p₀ ℓ D x₁ t) +
          2 * ‖xStar - xBar‖ ^ 2 := hint_mono
    _ ≤ 2 * (max (α ^ 2 * δ ^ 2 * ‖x₁ - xBar‖ ^ 2) (64 * d ^ 2 * ℓStar ^ 2) /
          ((t : ℝ) * α ^ 2 * δ ^ 2)) +
          2 * (δ ^ 2 * (((1 + G / α) / r) * ‖xStar‖ + G / α) ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 zero_le_two)
          (mul_le_mul_of_nonneg_left hdist_sq zero_le_two)
    _ = _ := by ring

/-- **Arbitrary-`r > 0` Corollary 1 (`zo_sample_complexity_rescaled`)**: under `(1 - δ / r) • X`
projection, for **every** `r > 0` (no `1 ≤ r` assumption), fixing
`0 < ε < 4 * r^2 * (((1 + G / α) / r) * R + G / α)^2` and setting
`δ = α * √(ε / 4) / (((α + G) / r) * R + G)` (with `H * δ ≤ α / 2`) yields
`E[‖x_t - x*‖^2] ≤ ε` for every epoch `t` above the repaired threshold. -/
theorem zo_sample_complexity_rescaled [Nontrivial E] {X : Set E}
    {r R L β ξ γ G H ℓStar ε δ lam : ℝ}
    {n : ℕ → ℕ} {η : ℕ → ℝ} {p₀ : Measure Z} {ℓ : E → Z → ℝ} {D : E → Measure Z} {x₁ : E}
    (hX : IsDecisionSet X r R) (hStand : StandingAssumptions X ℓ D L β ξ γ)
    (hMix : IsMixtureDominant X ℓ D) (hSmooth : IsSmoothPerformativeRisk ℓ D G H)
    (hBdd : IsBoundedLossOn X ℓ ℓStar) (hα : 0 < ξ - 2 * γ * β)
    (hε₀ : 0 < ε)
    (hε₁ : ε < 4 * r ^ 2 * (((1 + G / (ξ - 2 * γ * β)) / r) * R + G / (ξ - 2 * γ * β)) ^ 2)
    (hδ_eq : δ = (ξ - 2 * γ * β) * Real.sqrt (ε / 4) /
      ((((ξ - 2 * γ * β) + G) / r) * R + G))
    (hδH : H * δ ≤ (ξ - 2 * γ * β) / 2) (hlam₀ : 0 < lam) (hlam₁ : lam < 1)
    (hx₁ : x₁ ∈ (1 - δ / r) • X) (hp₀ : IsFiniteFirstMomentProb p₀)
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
        (1024 * ((((ξ - 2 * γ * β) + G) / r) * R + G) ^ 2 * ℓStar ^ 2 * (finrank ℝ E : ℝ) ^ 2) /
        ((ξ - 2 * γ * β) ^ 4 * ε ^ 2) ≤ (t : ℝ)) :
    (∫ w, ‖zoIterScaled X r δ η ℓ x₁ t w - performativeOpt X ℓ D‖ ^ 2
        ∂zoPathLawScaled X r δ lam n η p₀ ℓ D x₁ t) ≤ ε := by
  set α := ξ - 2 * γ * β
  set d : ℝ := (finrank ℝ E : ℝ)
  set D_den := ((α + G) / r) * R + G
  have hr_pos := hX.r_pos
  have hR_pos := hX.R_pos
  have hG_nn := hSmooth.G_nonneg
  have hD_pos : 0 < D_den := by dsimp [D_den]; positivity
  have hD_div : ((1 + G / α) / r) * R + G / α = D_den / α := by
    dsimp [D_den]; field_simp [hα.ne', hr_pos.ne']
  have hδ₀ : 0 < δ := by rw [hδ_eq]; positivity
  have hδr : δ ≤ r := by
    rw [hδ_eq, div_le_iff₀ hD_pos]
    rw [hD_div] at hε₁
    have hsqrt_le : Real.sqrt (ε / 4) ≤ r * (D_den / α) :=
      (Real.sqrt_le_sqrt (by linarith : ε / 4 ≤ (r * (D_den / α)) ^ 2)).trans_eq
        (Real.sqrt_sq (by positivity))
    have := mul_le_mul_of_nonneg_left hsqrt_le hα.le
    calc α * Real.sqrt (ε / 4) ≤ α * (r * (D_den / α)) := this
      _ = r * D_den := by field_simp [hα.ne']
  have hδr₀ : 0 ≤ δ / r := div_nonneg hδ₀.le hr_pos.le
  have hδr₁ : δ / r ≤ 1 := (div_le_one hr_pos).mpr hδr
  have hℓ_pos : 0 < ℓStar := ellStar_pos_of_nontrivial_rescaled hX hStand hBdd hα
  have hd_ge1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr Module.finrank_pos
  have ht_pos_real : 0 < (t : ℝ) :=
    (div_pos ((by positivity : 0 < 16 * α ^ 2 * ε * R ^ 2).trans_le (le_max_left _ _))
      (by positivity)).trans_le ht
  have ht_ge1 : 1 ≤ t := by
    by_contra hlt; have ht0 : t = 0 := by omega
    subst ht0; simp at ht_pos_real
  have hconv := zo_convergence_rescaled hX hStand hMix hSmooth hBdd hα hδ₀ hδr hδH
    hlam₀ hlam₁ hx₁ hp₀ hη hn_pos hn t ht_ge1
  set xBar := perturbedOptScaled X r δ ℓ D
  set xStar := performativeOpt X ℓ D
  have hx₁_X : x₁ ∈ X := hX.one_sub_smul_subset hδr₀ hδr₁ hx₁
  have hxBar_X : xBar ∈ X := hX.one_sub_smul_subset hδr₀ hδr₁
    (perturbedOptScaled_mem hX hStand hMix hSmooth hδ₀.le hδr (by linarith))
  have hαδ_diff : α * δ * ‖x₁ - xBar‖ ≤ 8 * ℓStar := by
    have h1 : α * δ * ‖x₁‖ ≤ α * r * ‖x₁‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδr hα.le) (norm_nonneg _)
    have h2 : α * δ * ‖xBar‖ ≤ α * r * ‖xBar‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδr hα.le) (norm_nonneg _)
    calc α * δ * ‖x₁ - xBar‖ ≤ α * δ * ‖x₁‖ + α * δ * ‖xBar‖ := by
          linarith [mul_le_mul_of_nonneg_left (norm_sub_le x₁ xBar) (mul_nonneg hα.le hδ₀.le)]
      _ ≤ α * r * ‖x₁‖ + α * r * ‖xBar‖ := add_le_add h1 h2
      _ ≤ 4 * ℓStar + 4 * ℓStar := add_le_add
          (alpha_mul_r_norm_le_four_mul_ellStar hX hStand hBdd hx₁_X)
          (alpha_mul_r_norm_le_four_mul_ellStar hX hStand hBdd hxBar_X)
      _ = 8 * ℓStar := by ring
  have hmax_le : max (α ^ 2 * δ ^ 2 * ‖x₁ - xBar‖ ^ 2) (64 * d ^ 2 * ℓStar ^ 2) ≤
      64 * d ^ 2 * ℓStar ^ 2 := by
    refine max_le ?_ le_rfl
    have hsq1 := pow_le_pow_left₀ (by positivity) hαδ_diff 2
    have h1d : (1 : ℝ) ≤ d ^ 2 := by nlinarith [hd_ge1]
    calc α ^ 2 * δ ^ 2 * ‖x₁ - xBar‖ ^ 2 = (α * δ * ‖x₁ - xBar‖) ^ 2 := by ring
      _ ≤ (8 * ℓStar) ^ 2 := hsq1
      _ = 1 * (64 * ℓStar ^ 2) := by ring
      _ ≤ d ^ 2 * (64 * ℓStar ^ 2) := mul_le_mul_of_nonneg_right h1d (by positivity)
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
  have hterm2 : 2 * δ ^ 2 * (((1 + G / α) / r) * ‖xStar‖ + G / α) ^ 2 ≤ ε / 2 := by
    have hxStar_R : ‖xStar‖ ≤ R :=
      hX.norm_le (performativeOpt_isPerformativelyOptimal hX hStand hMix hα).mem
    have hlin_le : ((1 + G / α) / r) * ‖xStar‖ + G / α ≤ D_den / α := by
      rw [← hD_div]
      linarith [mul_le_mul_of_nonneg_left hxStar_R (by positivity : 0 ≤ (1 + G / α) / r)]
    calc 2 * δ ^ 2 * (((1 + G / α) / r) * ‖xStar‖ + G / α) ^ 2
        ≤ 2 * δ ^ 2 * (D_den / α) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlin_le 2) (by positivity)
      _ = 2 * (α ^ 2 * (ε / 4) / D_den ^ 2) * (D_den / α) ^ 2 := by rw [hδ_sq]
      _ = ε / 2 := by field_simp [hα.ne', hD_pos.ne']; ring
  linarith

end RescaledConvergenceAndComplexity

end Papers.arxiv_2204_08281
