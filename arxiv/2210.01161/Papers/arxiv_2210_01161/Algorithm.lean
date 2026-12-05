module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Taha Toghani, César A. Uribe,
   "Unbounded Gradients in Federated Learning with Buffered Asynchronous Aggregation",
   arXiv:2210.01161 (v1), https://arxiv.org/abs/2210.01161v1. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2210_01161.Preliminaries

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Probability.Independence.Integration

/-!
# Problem Setup, FedBuff Algorithm, Assumptions, and Mini-Batch Variance

Formalization of Section 2 of Toghani and Uribe (*Unbounded Gradients in Federated Learning with
Buffered Asynchronous Aggregation*, `arXiv:2210.01161v1`), defining the federated objective,
the buffered asynchronous stochastic gradient algorithm (`FedBuff`), Assumptions 1–4 and Remark 2,
and the mini-batch stochastic gradient variance bound.

## Main declarations

- **Problem setup**:
  `Papers.arxiv_2210_01161.localObjective`,
  `Papers.arxiv_2210_01161.globalObjective`,
  `Papers.arxiv_2210_01161.batchObjective`,
  `Papers.arxiv_2210_01161.gradient_batchObjective_eq`,
  `Papers.arxiv_2210_01161.gradient_localObjective_eq`,
  `Papers.arxiv_2210_01161.gradient_globalObjective_eq`,
  `Papers.arxiv_2210_01161.hasLipschitzGrad_globalObjective`.
- **FedBuff iterates & counterfactual coupling trajectory**:
  `Papers.arxiv_2210_01161.localIterate`,
  `Papers.arxiv_2210_01161.clientUpdate`,
  `Papers.arxiv_2210_01161.serverIterate`,
  `Papers.arxiv_2210_01161.serverIterateWithout`,
  `Papers.arxiv_2210_01161.clientUpdate_eq_sum`,
  `Papers.arxiv_2210_01161.serverIterate_eq_serverIterateWithout`.
- **Assumptions & stochastic sampling law**:
  `Papers.arxiv_2210_01161.BoundedStaleness`,
  `Papers.arxiv_2210_01161.SmoothObjectives`,
  `Papers.arxiv_2210_01161.BoundedVariance`,
  `Papers.arxiv_2210_01161.BoundedPopulationDiversity`,
  `Papers.arxiv_2210_01161.UniformBoundedHeterogeneity`,
  `Papers.arxiv_2210_01161.DifferentiableStochasticLoss`,
  `Papers.arxiv_2210_01161.IndependentFedBuffSampling`.
- **Mini-batch unbiasedness & variance reduction**:
  `Papers.arxiv_2210_01161.batch_gradient_unbiased`,
  `Papers.arxiv_2210_01161.batch_gradient_variance_le`.

## Source correspondence

- Equations `(1)`–`(2)`: `localObjective`, `globalObjective`, `batchObjective`.
- Algorithms `1`–`2` and Equation `(11)`:
  `localIterate`, `clientUpdate`, `serverIterate`.
- Assumptions `1`–`4` (`\label{assump:staleness}`, Equations `(3)`–`(8)`)
  and Remark `2` (Equation `(9)`): `BoundedStaleness`, `SmoothObjectives`, `BoundedVariance`,
  `BoundedPopulationDiversity`, `UniformBoundedHeterogeneity`.
- Equation `(7)`: `batch_gradient_variance_le`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace Topology ENNReal

namespace Papers.arxiv_2210_01161

/-! ### Federated objectives and gradient identities -/

section Objectives

/-- Client `i`'s local expected cost function `f_i(w) = 𝔼_{ξ ∼ p_i} [ℓ_i(w, ξ)]`. -/
noncomputable def localObjective {n d : ℕ} {S : Fin n → Type*} [∀ i, MeasurableSpace (S i)]
    (p : ∀ i, Measure (S i)) (ℓ : ∀ i, EuclideanSpace ℝ (Fin d) → S i → ℝ)
    (i : Fin n) (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ ξ, ℓ i w ξ ∂(p i)

/-- Evaluation lemma for `localObjective`. -/
theorem localObjective_apply {n d : ℕ} {S : Fin n → Type*} [∀ i, MeasurableSpace (S i)]
    (p : ∀ i, Measure (S i)) (ℓ : ∀ i, EuclideanSpace ℝ (Fin d) → S i → ℝ)
    (i : Fin n) (w : EuclideanSpace ℝ (Fin d)) :
    localObjective p ℓ i w = ∫ ξ, ℓ i w ξ ∂(p i) := rfl

/-- Global average objective `f(w) = (1 / n) * ∑ i, f_i(w)`. -/
noncomputable def globalObjective (n : ℕ) {d : ℕ} {S : Fin n → Type*}
    [∀ i, MeasurableSpace (S i)]
    (p : ∀ i, Measure (S i)) (ℓ : ∀ i, EuclideanSpace ℝ (Fin d) → S i → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, localObjective p ℓ i w

/-- Evaluation lemma for `globalObjective`. -/
theorem globalObjective_apply (n : ℕ) {d : ℕ} {S : Fin n → Type*} [∀ i, MeasurableSpace (S i)]
    (p : ∀ i, Measure (S i)) (ℓ : ∀ i, EuclideanSpace ℝ (Fin d) → S i → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    globalObjective n p ℓ w = (n : ℝ)⁻¹ * ∑ i : Fin n, localObjective p ℓ i w := rfl

/-- Empirical mini-batch objective `f̃_i(w, D_i) = |D_i|⁻¹ * ∑ ξ ∈ D_i, ℓ_i(w, ξ)`. -/
noncomputable def batchObjective {d : ℕ} {S : Type*}
    (ℓ : EuclideanSpace ℝ (Fin d) → S → ℝ) (m : ℕ)
    (w : EuclideanSpace ℝ (Fin d)) (ξ : Fin m → S) : ℝ :=
  (m : ℝ)⁻¹ * ∑ r : Fin m, ℓ w (ξ r)

/-- Evaluation lemma for `batchObjective`. -/
theorem batchObjective_apply {d : ℕ} {S : Type*}
    (ℓ : EuclideanSpace ℝ (Fin d) → S → ℝ) (m : ℕ)
    (w : EuclideanSpace ℝ (Fin d)) (ξ : Fin m → S) :
    batchObjective ℓ m w ξ = (m : ℝ)⁻¹ * ∑ r : Fin m, ℓ w (ξ r) := rfl

/-- Measurability of the per-sample gradient `ξ ↦ ∇_w ℓ(w, ξ)` on `EuclideanSpace ℝ (Fin d)` when
`ℓ(·, ξ)` is differentiable everywhere and `ℓ(w, ·)` is measurable for every `w`. -/
theorem measurable_gradient_of_differentiable {d : ℕ} {S : Type*} [MeasurableSpace S]
    {ℓ : EuclideanSpace ℝ (Fin d) → S → ℝ}
    (h_diff : ∀ w ξ, DifferentiableAt ℝ (fun u ↦ ℓ u ξ) w)
    (h_meas : ∀ w, Measurable (fun ξ ↦ ℓ w ξ))
    (w : EuclideanSpace ℝ (Fin d)) :
    Measurable (fun ξ ↦ gradient (fun u ↦ ℓ u ξ) w) := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let approx : ℕ → S → EuclideanSpace ℝ (Fin d) := fun k ξ ↦
    ∑ j : Fin d, (((k : ℝ) + 1) * (ℓ (w + ((k : ℝ) + 1)⁻¹ • b j) ξ - ℓ w ξ)) • b j
  have h_approx_meas : ∀ k, Measurable (approx k) := fun k ↦ by
    refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
    exact ((measurable_const.mul ((h_meas _).sub (h_meas _))).smul_const (b j))
  have h_tendsto : ∀ ξ, Tendsto (fun k ↦ approx k ξ) atTop (𝓝 (gradient (fun u ↦ ℓ u ξ) w)) := by
    intro ξ
    have h_sum : gradient (fun u ↦ ℓ u ξ) w =
        ∑ j : Fin d, ⟪b j, gradient (fun u ↦ ℓ u ξ) w⟫_ℝ • b j := by
      simp_rw [← OrthonormalBasis.repr_apply_apply]
      exact (b.sum_repr_symm (gradient (fun u ↦ ℓ u ξ) w)).symm
    rw [h_sum]
    have h_coord : ∀ j : Fin d, Tendsto
        (fun k : ℕ ↦ (((k : ℝ) + 1) * (ℓ (w + ((k : ℝ) + 1)⁻¹ • b j) ξ - ℓ w ξ)) • b j)
        atTop (𝓝 (⟪b j, gradient (fun u ↦ ℓ u ξ) w⟫_ℝ • b j)) := by
      intro j
      refine Tendsto.smul_const ?_ (b j)
      have h_inner : ⟪b j, gradient (fun u ↦ ℓ u ξ) w⟫_ℝ =
          fderiv ℝ (fun u ↦ ℓ u ξ) w (b j) := by
        rw [real_inner_comm, inner_gradient_left]
      rw [h_inner]
      have hφ : HasDerivAt (fun t : ℝ ↦ w + t • b j) (b j) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (b j)).const_add w
      have hdiff0 : HasFDerivAt (fun u ↦ ℓ u ξ)
          (fderiv ℝ (fun u ↦ ℓ u ξ) w) (w + (0 : ℝ) • b j) := by
        simpa using (h_diff w ξ).hasFDerivAt
      have hcomp := hdiff0.comp_hasDerivAt 0 hφ
      have hslope := hcomp.tendsto_slope_zero
      have hseq : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝[≠] (0 : ℝ)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Eventually.of_forall fun k ↦ inv_ne_zero (by positivity)⟩
        exact tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      refine (hslope.comp hseq).congr' (Eventually.of_forall fun k ↦ by simp)
    have h_fin : ∀ s : Finset (Fin d), Tendsto
        (fun k : ℕ ↦ ∑ j ∈ s, (((k : ℝ) + 1) * (ℓ (w + ((k : ℝ) + 1)⁻¹ • b j) ξ - ℓ w ξ)) • b j)
        atTop (𝓝 (∑ j ∈ s, ⟪b j, gradient (fun u ↦ ℓ u ξ) w⟫_ℝ • b j)) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact (h_coord a).add ih
    exact h_fin Finset.univ
  exact measurable_of_tendsto_metrizable h_approx_meas (tendsto_pi_nhds.mpr h_tendsto)

/-- Joint measurability of `(w, ξ) ↦ ∇_w ℓ(w, ξ)` when `w ↦ ∇_w ℓ(w, ξ)` is continuous for each
`ξ` and `ξ ↦ ℓ(w, ξ)` is measurable for each `w`. -/
theorem measurable_uncurry_gradient {d : ℕ} {S : Type*} [MeasurableSpace S]
    {ℓ : EuclideanSpace ℝ (Fin d) → S → ℝ}
    (h_diff : ∀ w ξ, DifferentiableAt ℝ (fun u ↦ ℓ u ξ) w)
    (h_cont : ∀ ξ, Continuous (fun w ↦ gradient (fun u ↦ ℓ u ξ) w))
    (h_meas : ∀ w, Measurable (fun ξ ↦ ℓ w ξ)) :
    Measurable (Function.uncurry (fun w ξ ↦ gradient (fun u ↦ ℓ u ξ) w)) :=
  measurable_uncurry_of_continuous_measurable h_cont
    (measurable_gradient_of_differentiable h_diff h_meas)

/-- Gradient of the empirical mini-batch objective equals the average of the per-sample
gradients. -/
theorem gradient_batchObjective_eq {d : ℕ} {S : Type*}
    {ℓ : EuclideanSpace ℝ (Fin d) → S → ℝ} (m : ℕ)
    (h_diff : ∀ w ξ, DifferentiableAt ℝ (fun u ↦ ℓ u ξ) w)
    (w : EuclideanSpace ℝ (Fin d)) (ξ : Fin m → S) :
    gradient (fun u ↦ batchObjective ℓ m u ξ) w =
      (m : ℝ)⁻¹ • ∑ r : Fin m, gradient (fun u ↦ ℓ u (ξ r)) w := by
  have hgrad : ∀ r : Fin m,
      HasGradientAt (fun u ↦ ℓ u (ξ r)) (gradient (fun u ↦ ℓ u (ξ r)) w) w :=
    fun r ↦ (h_diff w (ξ r)).hasGradientAt
  have hsum : HasFDerivAt (fun u ↦ ∑ r : Fin m, ℓ u (ξ r))
      (∑ r : Fin m, innerSL ℝ (gradient (fun u ↦ ℓ u (ξ r)) w)) w :=
    HasFDerivAt.fun_sum fun r _ ↦ (hgrad r).hasFDerivAt
  have hsmul : HasFDerivAt (fun u ↦ (m : ℝ)⁻¹ * ∑ r : Fin m, ℓ u (ξ r))
      ((m : ℝ)⁻¹ • ∑ r : Fin m, innerSL ℝ (gradient (fun u ↦ ℓ u (ξ r)) w)) w :=
    hsum.const_smul (m : ℝ)⁻¹
  have hdual : ((m : ℝ)⁻¹ • ∑ r : Fin m, innerSL ℝ (gradient (fun u ↦ ℓ u (ξ r)) w)) =
      innerSL ℝ ((m : ℝ)⁻¹ • ∑ r : Fin m, gradient (fun u ↦ ℓ u (ξ r)) w) := by
    ext v
    simp
  have hfun : (fun u ↦ batchObjective ℓ m u ξ) =
      fun u ↦ (m : ℝ)⁻¹ * ∑ r : Fin m, ℓ u (ξ r) := funext fun u ↦ batchObjective_apply ℓ m u ξ
  rw [hfun]
  exact (hasGradientAt_iff_hasFDerivAt.2 (hdual ▸ hsmul)).gradient

/-- Gradient of the global objective equals the average of the local gradients when each local
objective is differentiable. -/
theorem gradient_globalObjective_eq (n : ℕ) {d : ℕ} {S : Fin n → Type*}
    [∀ i, MeasurableSpace (S i)]
    (p : ∀ i, Measure (S i)) (ℓ : ∀ i, EuclideanSpace ℝ (Fin d) → S i → ℝ)
    (h_diff : ∀ i w, DifferentiableAt ℝ (localObjective p ℓ i) w)
    (w : EuclideanSpace ℝ (Fin d)) :
    gradient (globalObjective n p ℓ) w =
      (n : ℝ)⁻¹ • ∑ i : Fin n, gradient (localObjective p ℓ i) w := by
  have hsum : HasFDerivAt (fun u ↦ ∑ i : Fin n, localObjective p ℓ i u)
      (∑ i : Fin n, innerSL ℝ (gradient (localObjective p ℓ i) w)) w :=
    HasFDerivAt.fun_sum fun i _ ↦ (h_diff i w).hasGradientAt.hasFDerivAt
  have hsmul : HasFDerivAt (fun u ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, localObjective p ℓ i u)
      ((n : ℝ)⁻¹ • ∑ i : Fin n, innerSL ℝ (gradient (localObjective p ℓ i) w)) w :=
    hsum.const_smul (n : ℝ)⁻¹
  have hdual : ((n : ℝ)⁻¹ • ∑ i : Fin n, innerSL ℝ (gradient (localObjective p ℓ i) w)) =
      innerSL ℝ ((n : ℝ)⁻¹ • ∑ i : Fin n, gradient (localObjective p ℓ i) w) := by
    ext v
    simp
  have hfun : globalObjective n p ℓ =
      fun u ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, localObjective p ℓ i u :=
    funext (globalObjective_apply n p ℓ)
  rw [hfun]
  exact (hasGradientAt_iff_hasFDerivAt.2 (hdual ▸ hsmul)).gradient

end Objectives

/-! ### FedBuff client and server iterations -/

section AlgorithmDefs

/-- Local client SGD trajectory `w_{i, 0}, ..., w_{i, Q}` starting from `w` with local stepsize
`η` and `Q` mini-batches. -/
noncomputable def localIterate {d Q : ℕ} {S : Type*}
    (ℓ : EuclideanSpace ℝ (Fin d) → S → ℝ) (η : ℝ) (m : ℕ)
    (w : EuclideanSpace ℝ (Fin d)) (batches : Fin Q → Fin m → S) :
    ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => w
  | q + 1 =>
      let u := localIterate ℓ η m w batches q
      if hq : q < Q then
        u - η • gradient (fun x ↦ batchObjective ℓ m x (batches ⟨q, hq⟩)) u
      else u

/-- Initial value of `localIterate`. -/
@[simp]
theorem localIterate_zero {d Q : ℕ} {S : Type*}
    (ℓ : EuclideanSpace ℝ (Fin d) → S → ℝ) (η : ℝ) (m : ℕ)
    (w : EuclideanSpace ℝ (Fin d)) (batches : Fin Q → Fin m → S) :
    localIterate ℓ η m w batches 0 = w := rfl

/-- Step recurrence for `localIterate` at any step `q : ℕ`. -/
theorem localIterate_succ {d Q : ℕ} {S : Type*}
    (ℓ : EuclideanSpace ℝ (Fin d) → S → ℝ) (η : ℝ) (m : ℕ)
    (w : EuclideanSpace ℝ (Fin d)) (batches : Fin Q → Fin m → S) (q : ℕ) :
    localIterate ℓ η m w batches (q + 1) =
      if hq : q < Q then
        localIterate ℓ η m w batches q -
          η • gradient (fun x ↦ batchObjective ℓ m x (batches ⟨q, hq⟩))
            (localIterate ℓ η m w batches q)
      else localIterate ℓ η m w batches q := rfl

/-- Step recurrence for `localIterate` at index `q : Fin Q`. -/
theorem localIterate_succ_fin {d Q : ℕ} {S : Type*}
    (ℓ : EuclideanSpace ℝ (Fin d) → S → ℝ) (η : ℝ) (m : ℕ)
    (w : EuclideanSpace ℝ (Fin d)) (batches : Fin Q → Fin m → S) (q : Fin Q) :
    localIterate ℓ η m w batches (q.1 + 1) =
      localIterate ℓ η m w batches q.1 -
        η • gradient (fun x ↦ batchObjective ℓ m x (batches q))
          (localIterate ℓ η m w batches q.1) := by
  simp [localIterate, q.2]

/-- Client update `Δ_i = w_{i, 0} - w_{i, Q}` broadcast to the server. -/
noncomputable def clientUpdate {d Q : ℕ} {S : Type*}
    (ℓ : EuclideanSpace ℝ (Fin d) → S → ℝ) (η : ℝ) (m : ℕ)
    (w : EuclideanSpace ℝ (Fin d)) (batches : Fin Q → Fin m → S) :
    EuclideanSpace ℝ (Fin d) :=
  w - localIterate ℓ η m w batches Q

/-- Evaluation lemma for `clientUpdate`. -/
theorem clientUpdate_apply {d Q : ℕ} {S : Type*}
    (ℓ : EuclideanSpace ℝ (Fin d) → S → ℝ) (η : ℝ) (m : ℕ)
    (w : EuclideanSpace ℝ (Fin d)) (batches : Fin Q → Fin m → S) :
    clientUpdate ℓ η m w batches = w - localIterate ℓ η m w batches Q := rfl

/-- Telescoping representation of `clientUpdate` as `η • ∑ q : Fin Q, ∇ f̃(w_q, D_q)`. -/
theorem clientUpdate_eq_sum {d Q : ℕ} {S : Type*}
    (ℓ : EuclideanSpace ℝ (Fin d) → S → ℝ) (η : ℝ) (m : ℕ)
    (w : EuclideanSpace ℝ (Fin d)) (batches : Fin Q → Fin m → S) :
    clientUpdate ℓ η m w batches =
      η • ∑ q : Fin Q, gradient (fun x ↦ batchObjective ℓ m x (batches q))
        (localIterate ℓ η m w batches q.1) := by
  have htel : ∀ (k : ℕ) (hk : k ≤ Q),
      w - localIterate ℓ η m w batches k =
        η • ∑ q : Fin k, gradient
          (fun x ↦ batchObjective ℓ m x (batches ⟨q.1, Nat.lt_of_lt_of_le q.2 hk⟩))
          (localIterate ℓ η m w batches q.1) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hk_lt : k < Q := by omega
      have ih' := ih (by omega)
      have hstep : localIterate ℓ η m w batches (k + 1) =
          localIterate ℓ η m w batches k -
            η • gradient (fun x ↦ batchObjective ℓ m x (batches ⟨k, hk_lt⟩))
              (localIterate ℓ η m w batches k) :=
        localIterate_succ_fin ℓ η m w batches ⟨k, hk_lt⟩
      rw [hstep, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, smul_add, ← ih']
      abel
  simpa [clientUpdate] using htel Q le_rfl

/-- Server iterate sequence `w^t` of FedBuff. The download timestamp is guarded via
`min (delay t i ω) t` for structural recursion and coincides with `delay t i ω` whenever
`delay t i ω ≤ t`. -/
noncomputable def serverIterate {n d Q K : ℕ} {S : Fin n → Type*} {Ω : Type*}
    (ℓ : ∀ i, EuclideanSpace ℝ (Fin d) → S i → ℝ) (b : Fin n → ℕ)
    (η β : ℝ) (w₀ : EuclideanSpace ℝ (Fin d))
    (clientSel : ℕ → Fin K → Ω → Fin n) (delay : ℕ → Fin n → Ω → ℕ)
    (batches : ℕ → ∀ i : Fin n, Fin Q → Fin (b i) → Ω → S i)
    (ω : Ω) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => w₀
  | t + 1 =>
      let w := serverIterate ℓ b η β w₀ clientSel delay batches ω t
      w - β • ∑ k : Fin K,
        let i := clientSel t k ω
        let s := min (delay t i ω) t
        clientUpdate (ℓ i) η (b i)
          (serverIterate ℓ b η β w₀ clientSel delay batches ω s)
          (fun q r ↦ batches s i q r ω)

/-- Initial server parameter `w^0`. -/
@[simp]
theorem serverIterate_zero {n d Q K : ℕ} {S : Fin n → Type*} {Ω : Type*}
    (ℓ : ∀ i, EuclideanSpace ℝ (Fin d) → S i → ℝ) (b : Fin n → ℕ)
    (η β : ℝ) (w₀ : EuclideanSpace ℝ (Fin d))
    (clientSel : ℕ → Fin K → Ω → Fin n) (delay : ℕ → Fin n → Ω → ℕ)
    (batches : ℕ → ∀ i : Fin n, Fin Q → Fin (b i) → Ω → S i)
    (ω : Ω) :
    serverIterate ℓ b η β w₀ clientSel delay batches ω 0 = w₀ := by
  simp [serverIterate]

/-- Step recurrence for `serverIterate`. -/
theorem serverIterate_succ {n d Q K : ℕ} {S : Fin n → Type*} {Ω : Type*}
    (ℓ : ∀ i, EuclideanSpace ℝ (Fin d) → S i → ℝ) (b : Fin n → ℕ)
    (η β : ℝ) (w₀ : EuclideanSpace ℝ (Fin d))
    (clientSel : ℕ → Fin K → Ω → Fin n) (delay : ℕ → Fin n → Ω → ℕ)
    (batches : ℕ → ∀ i : Fin n, Fin Q → Fin (b i) → Ω → S i)
    (ω : Ω) (t : ℕ) :
    serverIterate ℓ b η β w₀ clientSel delay batches ω (t + 1) =
      serverIterate ℓ b η β w₀ clientSel delay batches ω t -
        β • ∑ k : Fin K,
          let i := clientSel t k ω
          let s := min (delay t i ω) t
          clientUpdate (ℓ i) η (b i)
            (serverIterate ℓ b η β w₀ clientSel delay batches ω s)
            (fun q r ↦ batches s i q r ω) := by
  rw [serverIterate.eq_2]

/-- Server update recurrence under causal download timestamps `delay t i ω ≤ t`. -/
theorem serverIterate_succ_of_delay_le {n d Q K : ℕ} {S : Fin n → Type*} {Ω : Type*}
    (ℓ : ∀ i, EuclideanSpace ℝ (Fin d) → S i → ℝ) (b : Fin n → ℕ)
    (η β : ℝ) (w₀ : EuclideanSpace ℝ (Fin d))
    (clientSel : ℕ → Fin K → Ω → Fin n) (delay : ℕ → Fin n → Ω → ℕ)
    (batches : ℕ → ∀ i : Fin n, Fin Q → Fin (b i) → Ω → S i)
    (ω : Ω) (t : ℕ) (hdelay : ∀ i, delay t i ω ≤ t) :
    serverIterate ℓ b η β w₀ clientSel delay batches ω (t + 1) =
      serverIterate ℓ b η β w₀ clientSel delay batches ω t -
        β • ∑ k : Fin K,
          let i := clientSel t k ω
          let s := delay t i ω
          clientUpdate (ℓ i) η (b i)
            (serverIterate ℓ b η β w₀ clientSel delay batches ω s)
            (fun q r ↦ batches s i q r ω) := by
  rw [serverIterate_succ]
  congr 2
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only
  rw [min_eq_left (hdelay (clientSel t k ω))]

/-- Counterfactual server iterate trajectory skipping updates originating from client `i₀` at
download round `s₀`, used to establish independence from `batches s₀ i₀` on `{delay t i₀ = s₀}`.
-/
noncomputable def serverIterateWithout {n d Q K : ℕ} {S : Fin n → Type*} {Ω : Type*}
    (ℓ : ∀ i, EuclideanSpace ℝ (Fin d) → S i → ℝ) (b : Fin n → ℕ)
    (η β : ℝ) (w₀ : EuclideanSpace ℝ (Fin d))
    (clientSel : ℕ → Fin K → Ω → Fin n) (delay : ℕ → Fin n → Ω → ℕ)
    (batches : ℕ → ∀ i : Fin n, Fin Q → Fin (b i) → Ω → S i)
    (i₀ : Fin n) (s₀ : ℕ) (ω : Ω) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => w₀
  | t + 1 =>
      let w := serverIterateWithout ℓ b η β w₀ clientSel delay batches i₀ s₀ ω t
      w - β • ∑ k : Fin K,
        let i := clientSel t k ω
        let s := min (delay t i ω) t
        if i = i₀ ∧ s = s₀ then 0
        else clientUpdate (ℓ i) η (b i)
          (serverIterateWithout ℓ b η β w₀ clientSel delay batches i₀ s₀ ω s)
          (fun q r ↦ batches s i q r ω)

/-- Initial counterfactual server parameter. -/
@[simp]
theorem serverIterateWithout_zero {n d Q K : ℕ} {S : Fin n → Type*} {Ω : Type*}
    (ℓ : ∀ i, EuclideanSpace ℝ (Fin d) → S i → ℝ) (b : Fin n → ℕ)
    (η β : ℝ) (w₀ : EuclideanSpace ℝ (Fin d))
    (clientSel : ℕ → Fin K → Ω → Fin n) (delay : ℕ → Fin n → Ω → ℕ)
    (batches : ℕ → ∀ i : Fin n, Fin Q → Fin (b i) → Ω → S i)
    (i₀ : Fin n) (s₀ : ℕ) (ω : Ω) :
    serverIterateWithout ℓ b η β w₀ clientSel delay batches i₀ s₀ ω 0 = w₀ := by
  simp [serverIterateWithout]

/-- Step recurrence for `serverIterateWithout`. -/
theorem serverIterateWithout_succ {n d Q K : ℕ} {S : Fin n → Type*} {Ω : Type*}
    (ℓ : ∀ i, EuclideanSpace ℝ (Fin d) → S i → ℝ) (b : Fin n → ℕ)
    (η β : ℝ) (w₀ : EuclideanSpace ℝ (Fin d))
    (clientSel : ℕ → Fin K → Ω → Fin n) (delay : ℕ → Fin n → Ω → ℕ)
    (batches : ℕ → ∀ i : Fin n, Fin Q → Fin (b i) → Ω → S i)
    (i₀ : Fin n) (s₀ : ℕ) (ω : Ω) (t : ℕ) :
    serverIterateWithout ℓ b η β w₀ clientSel delay batches i₀ s₀ ω (t + 1) =
      serverIterateWithout ℓ b η β w₀ clientSel delay batches i₀ s₀ ω t -
        β • ∑ k : Fin K,
          let i := clientSel t k ω
          let s := min (delay t i ω) t
          if i = i₀ ∧ s = s₀ then 0
          else clientUpdate (ℓ i) η (b i)
            (serverIterateWithout ℓ b η β w₀ clientSel delay batches i₀ s₀ ω s)
            (fun q r ↦ batches s i q r ω) := by
  rw [serverIterateWithout.eq_2]

/-- Pathwise coincidence of `serverIterate` and `serverIterateWithout` up to round `t` whenever
`(i₀, s₀)` was never consumed before round `t`. -/
theorem serverIterate_eq_serverIterateWithout {n d Q K : ℕ} {S : Fin n → Type*} {Ω : Type*}
    (ℓ : ∀ i, EuclideanSpace ℝ (Fin d) → S i → ℝ) (b : Fin n → ℕ)
    (η β : ℝ) (w₀ : EuclideanSpace ℝ (Fin d))
    (clientSel : ℕ → Fin K → Ω → Fin n) (delay : ℕ → Fin n → Ω → ℕ)
    (batches : ℕ → ∀ i : Fin n, Fin Q → Fin (b i) → Ω → S i)
    (i₀ : Fin n) (s₀ : ℕ) (ω : Ω) (t : ℕ)
    (h_unused : ∀ r < t, ∀ k : Fin K, clientSel r k ω = i₀ → min (delay r i₀ ω) r ≠ s₀) :
    ∀ r ≤ t, serverIterate ℓ b η β w₀ clientSel delay batches ω r =
      serverIterateWithout ℓ b η β w₀ clientSel delay batches i₀ s₀ ω r := by
  intro r hr
  induction r using Nat.strongRecOn with
  | ind r ih =>
    cases r with
    | zero => simp
    | succ m =>
      have hm_le : m ≤ t := Nat.le_of_succ_le hr
      have hm_lt : m < t := hr
      rw [serverIterate_succ, serverIterateWithout_succ, ih m (Nat.lt_succ_self m) hm_le]
      congr 2
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only
      have hne : ¬ (clientSel m k ω = i₀ ∧ min (delay m (clientSel m k ω) ω) m = s₀) := by
        rintro ⟨hi, hs⟩
        rw [hi] at hs
        exact h_unused m hm_lt k hi hs
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hne h))]
      rw [ih (min (delay m (clientSel m k ω) ω) m)
        (Nat.lt_succ_of_le (min_le_right _ _)) ((min_le_right _ _).trans hm_le)]

end AlgorithmDefs

/-! ### Assumptions 1–4, Remark 2, and stochastic sampling law -/

section Assumptions

/-- **Bounded Staleness**: for all clients `i` and server rounds `t`, the download timestamp
satisfies `delay t i ω ≤ t` and `t - delay t i ω ≤ τ`, the server receives updates uniformly from
`Fin n`, and previously consumed `(i, s)` updates are never reused at later rounds. -/
def BoundedStaleness {n K : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (τ : ℕ) (clientSel : ℕ → Fin K → Ω → Fin n) (delay : ℕ → Fin n → Ω → ℕ) : Prop :=
  (∀ t i ω, delay t i ω ≤ t) ∧
  (∀ t i ω, t - delay t i ω ≤ τ) ∧
  (∀ t k (i : Fin n), μ {ω | clientSel t k ω = i} = (n : ℝ≥0∞)⁻¹) ∧
  (∀ r t k i ω, r < t → clientSel r k ω = i → delay r i ω < delay t i ω)

/-- Unfolding characterization of `BoundedStaleness`. -/
theorem boundedStaleness_iff {n K : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (τ : ℕ) (clientSel : ℕ → Fin K → Ω → Fin n) (delay : ℕ → Fin n → Ω → ℕ) :
    BoundedStaleness μ τ clientSel delay ↔
      (∀ t i ω, delay t i ω ≤ t) ∧
      (∀ t i ω, t - delay t i ω ≤ τ) ∧
      (∀ t k (i : Fin n), μ {ω | clientSel t k ω = i} = (n : ℝ≥0∞)⁻¹) ∧
      (∀ r t k i ω, r < t → clientSel r k ω = i → delay r i ω < delay t i ω) :=
  Iff.rfl

/-- **Smoothness**: `0 < L`, each local objective `f_i` is `L`-smooth in the sense of
`TauCeti.HasLipschitzGrad`, and the global objective `f` is bounded below by `f_star`. -/
def SmoothObjectives {n d : ℕ} {S : Fin n → Type*} [∀ i, MeasurableSpace (S i)]
    (p : ∀ i, Measure (S i)) (ℓ : ∀ i, EuclideanSpace ℝ (Fin d) → S i → ℝ)
    (L f_star : ℝ) : Prop :=
  0 < L ∧
  (∀ i, TauCeti.HasLipschitzGrad L (localObjective p ℓ i)
    (fun w ↦ gradient (localObjective p ℓ i) w)) ∧
  (∀ w, f_star ≤ globalObjective n p ℓ w)

/-- Unfolding characterization of `SmoothObjectives`. -/
theorem smoothObjectives_iff {n d : ℕ} {S : Fin n → Type*} [∀ i, MeasurableSpace (S i)]
    (p : ∀ i, Measure (S i)) (ℓ : ∀ i, EuclideanSpace ℝ (Fin d) → S i → ℝ)
    (L f_star : ℝ) :
    SmoothObjectives p ℓ L f_star ↔
      0 < L ∧
      (∀ i, TauCeti.HasLipschitzGrad L (localObjective p ℓ i)
        (fun w ↦ gradient (localObjective p ℓ i) w)) ∧
      (∀ w, f_star ≤ globalObjective n p ℓ w) :=
  Iff.rfl

/-- Derives `SmoothObjectives` from per-client lower bounds `f_i_star i ≤ f_i(w)`. -/
theorem smoothObjectives_of_local_lower_bounds {n d : ℕ} {S : Fin n → Type*}
    [∀ i, MeasurableSpace (S i)]
    (p : ∀ i, Measure (S i)) (ℓ : ∀ i, EuclideanSpace ℝ (Fin d) → S i → ℝ)
    (L : ℝ) (hL : 0 < L)
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad L (localObjective p ℓ i)
      (fun w ↦ gradient (localObjective p ℓ i) w))
    (f_i_star : Fin n → ℝ) (hlow : ∀ i w, f_i_star i ≤ localObjective p ℓ i w) :
    SmoothObjectives p ℓ L ((n : ℝ)⁻¹ * ∑ i : Fin n, f_i_star i) := by
  refine ⟨hL, hsmooth, fun w ↦ ?_⟩
  rw [globalObjective_apply]
  gcongr with i
  exact hlow i w

/-- Under `SmoothObjectives`, the global objective `f` is also `L`-smooth. -/
theorem hasLipschitzGrad_globalObjective {n d : ℕ} (hn : 0 < n)
    {S : Fin n → Type*} [∀ i, MeasurableSpace (S i)]
    {p : ∀ i, Measure (S i)} {ℓ : ∀ i, EuclideanSpace ℝ (Fin d) → S i → ℝ}
    {L f_star : ℝ} (hsmooth : SmoothObjectives p ℓ L f_star) :
    TauCeti.HasLipschitzGrad L (globalObjective n p ℓ)
      (fun w ↦ gradient (globalObjective n p ℓ) w) := by
  obtain ⟨hL, hloc, _⟩ := hsmooth
  have hdiff_loc : ∀ i w, DifferentiableAt ℝ (localObjective p ℓ i) w :=
    fun i w ↦ (hloc i).hasFDerivAt w |>.differentiableAt
  refine ⟨hL.le, fun w ↦ ?_, fun w u ↦ ?_⟩
  · have hsum : HasFDerivAt (fun x ↦ ∑ i : Fin n, localObjective p ℓ i x)
        (∑ i : Fin n, innerSL ℝ (gradient (localObjective p ℓ i) w)) w :=
      HasFDerivAt.fun_sum fun i _ ↦ (hloc i).hasFDerivAt w
    have hsmul : HasFDerivAt (fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, localObjective p ℓ i x)
        ((n : ℝ)⁻¹ • ∑ i : Fin n, innerSL ℝ (gradient (localObjective p ℓ i) w)) w :=
      hsum.const_smul (n : ℝ)⁻¹
    have hdual : ((n : ℝ)⁻¹ • ∑ i : Fin n, innerSL ℝ (gradient (localObjective p ℓ i) w)) =
        innerSL ℝ (gradient (globalObjective n p ℓ) w) := by
      rw [gradient_globalObjective_eq n p ℓ hdiff_loc w]
      ext v
      simp
    have hfun : globalObjective n p ℓ =
        fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, localObjective p ℓ i x :=
      funext (globalObjective_apply n p ℓ)
    rw [← hdual, hfun]
    exact hsmul
  · dsimp only
    rw [gradient_globalObjective_eq n p ℓ hdiff_loc w,
      gradient_globalObjective_eq n p ℓ hdiff_loc u, ← smul_sub, ← Finset.sum_sub_distrib,
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
    calc
      (n : ℝ)⁻¹ * ‖∑ i : Fin n,
          (gradient (localObjective p ℓ i) w - gradient (localObjective p ℓ i) u)‖
        ≤ (n : ℝ)⁻¹ * ∑ i : Fin n,
            ‖gradient (localObjective p ℓ i) w - gradient (localObjective p ℓ i) u‖ := by
          gcongr
          exact norm_sum_le Finset.univ _
      _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, L * ‖w - u‖ := by
          gcongr with i
          exact (hloc i).lipschitz w u
      _ = L * ‖w - u‖ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_mul]

/-- **Bounded Variance**: `0 ≤ σ` and the single-sample stochastic gradient variance
`𝔼_{ξ ∼ p_i} ‖∇ ℓ_i(w, ξ) - ∇ f_i(w)‖^2 ≤ σ^2` for all clients `i` and parameters `w`. -/
def BoundedVariance {n d : ℕ} {S : Fin n → Type*} [∀ i, MeasurableSpace (S i)]
    (p : ∀ i, Measure (S i)) (ℓ : ∀ i, EuclideanSpace ℝ (Fin d) → S i → ℝ)
    (σ : ℝ) : Prop :=
  0 ≤ σ ∧
  (∀ i w, Integrable
    (fun ξ ↦ ‖gradient (fun u ↦ ℓ i u ξ) w - gradient (localObjective p ℓ i) w‖ ^ 2) (p i)) ∧
  (∀ i w, (∫ ξ, ‖gradient (fun u ↦ ℓ i u ξ) w - gradient (localObjective p ℓ i) w‖ ^ 2 ∂(p i)) ≤
    σ ^ 2)

/-- Unfolding characterization of `BoundedVariance`. -/
theorem boundedVariance_iff {n d : ℕ} {S : Fin n → Type*} [∀ i, MeasurableSpace (S i)]
    (p : ∀ i, Measure (S i)) (ℓ : ∀ i, EuclideanSpace ℝ (Fin d) → S i → ℝ)
    (σ : ℝ) :
    BoundedVariance p ℓ σ ↔
      0 ≤ σ ∧
      (∀ i w, Integrable
        (fun ξ ↦ ‖gradient (fun u ↦ ℓ i u ξ) w - gradient (localObjective p ℓ i) w‖ ^ 2) (p i)) ∧
      (∀ i w, (∫ ξ, ‖gradient (fun u ↦ ℓ i u ξ) w - gradient (localObjective p ℓ i) w‖ ^ 2 ∂(p i)) ≤
        σ ^ 2) :=
  Iff.rfl

/-- **Bounded Population Diversity**: `0 ≤ γ` and for all `w`,
`(1 / n) * ∑ i, ‖∇ f_i(w) - ∇ f(w)‖^2 ≤ γ^2`. -/
def BoundedPopulationDiversity {n d : ℕ} {S : Fin n → Type*} [∀ i, MeasurableSpace (S i)]
    (p : ∀ i, Measure (S i)) (ℓ : ∀ i, EuclideanSpace ℝ (Fin d) → S i → ℝ)
    (γ : ℝ) : Prop :=
  0 ≤ γ ∧
  ∀ w, (n : ℝ)⁻¹ * ∑ i : Fin n,
    ‖gradient (localObjective p ℓ i) w - gradient (globalObjective n p ℓ) w‖ ^ 2 ≤ γ ^ 2

/-- Unfolding characterization of `BoundedPopulationDiversity`. -/
theorem boundedPopulationDiversity_iff {n d : ℕ} {S : Fin n → Type*} [∀ i, MeasurableSpace (S i)]
    (p : ∀ i, Measure (S i)) (ℓ : ∀ i, EuclideanSpace ℝ (Fin d) → S i → ℝ)
    (γ : ℝ) :
    BoundedPopulationDiversity p ℓ γ ↔
      0 ≤ γ ∧
      ∀ w, (n : ℝ)⁻¹ * ∑ i : Fin n,
        ‖gradient (localObjective p ℓ i) w - gradient (globalObjective n p ℓ) w‖ ^ 2 ≤ γ ^ 2 :=
  Iff.rfl

/-- **Uniform Bounded Heterogeneity**: `0 ≤ γ` and for all `i, w`,
`‖∇ f_i(w) - ∇ f(w)‖^2 ≤ γ^2`. -/
def UniformBoundedHeterogeneity {n d : ℕ} {S : Fin n → Type*} [∀ i, MeasurableSpace (S i)]
    (p : ∀ i, Measure (S i)) (ℓ : ∀ i, EuclideanSpace ℝ (Fin d) → S i → ℝ)
    (γ : ℝ) : Prop :=
  0 ≤ γ ∧
  ∀ i w, ‖gradient (localObjective p ℓ i) w - gradient (globalObjective n p ℓ) w‖ ^ 2 ≤ γ ^ 2

/-- Unfolding characterization of `UniformBoundedHeterogeneity`. -/
theorem uniformBoundedHeterogeneity_iff {n d : ℕ} {S : Fin n → Type*}
    [∀ i, MeasurableSpace (S i)]
    (p : ∀ i, Measure (S i)) (ℓ : ∀ i, EuclideanSpace ℝ (Fin d) → S i → ℝ)
    (γ : ℝ) :
    UniformBoundedHeterogeneity p ℓ γ ↔
      0 ≤ γ ∧
      ∀ i w,
        ‖gradient (localObjective p ℓ i) w - gradient (globalObjective n p ℓ) w‖ ^ 2 ≤ γ ^ 2 :=
  Iff.rfl

/-- Uniform bounded heterogeneity implies bounded population diversity with the same `γ` when
`0 < n`. -/
theorem boundedPopulationDiversity_of_uniform {n d : ℕ} (hn : 0 < n)
    {S : Fin n → Type*} [∀ i, MeasurableSpace (S i)]
    {p : ∀ i, Measure (S i)} {ℓ : ∀ i, EuclideanSpace ℝ (Fin d) → S i → ℝ} {γ : ℝ}
    (hunif : UniformBoundedHeterogeneity p ℓ γ) :
    BoundedPopulationDiversity p ℓ γ := by
  refine ⟨hunif.1, fun w ↦ ?_⟩
  calc
    (n : ℝ)⁻¹ * ∑ i : Fin n,
        ‖gradient (localObjective p ℓ i) w - gradient (globalObjective n p ℓ) w‖ ^ 2
      ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, γ ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hunif.2 i w) (by positivity)
    _ = γ ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_mul]

/-- Standing stochastic differentiability and dominated-gradient regularity ensuring
`∇_w 𝔼[ℓ_i(w, ξ)] = 𝔼[∇_w ℓ_i(w, ξ)]` and joint measurability of gradients. -/
def DifferentiableStochasticLoss {n d : ℕ} {S : Fin n → Type*} [∀ i, MeasurableSpace (S i)]
    (p : ∀ i, Measure (S i)) (ℓ : ∀ i, EuclideanSpace ℝ (Fin d) → S i → ℝ) : Prop :=
  (∀ i w ξ, DifferentiableAt ℝ (fun u ↦ ℓ i u ξ) w) ∧
  (∀ i ξ, Continuous (fun w ↦ gradient (fun u ↦ ℓ i u ξ) w)) ∧
  (∀ i w, Measurable (fun ξ ↦ ℓ i w ξ)) ∧
  (∀ i w, Integrable (fun ξ ↦ ℓ i w ξ) (p i)) ∧
  (∀ (i) (w₀ : EuclideanSpace ℝ (Fin d)), ∃ r > 0, ∃ B : S i → ℝ, Integrable B (p i) ∧
    ∀ ξ, ∀ w ∈ Metric.ball w₀ r, ‖gradient (fun u ↦ ℓ i u ξ) w‖ ≤ B ξ)

/-- Unfolding characterization of `DifferentiableStochasticLoss`. -/
theorem differentiableStochasticLoss_iff {n d : ℕ} {S : Fin n → Type*}
    [∀ i, MeasurableSpace (S i)]
    (p : ∀ i, Measure (S i)) (ℓ : ∀ i, EuclideanSpace ℝ (Fin d) → S i → ℝ) :
    DifferentiableStochasticLoss p ℓ ↔
      (∀ i w ξ, DifferentiableAt ℝ (fun u ↦ ℓ i u ξ) w) ∧
      (∀ i ξ, Continuous (fun w ↦ gradient (fun u ↦ ℓ i u ξ) w)) ∧
      (∀ i w, Measurable (fun ξ ↦ ℓ i w ξ)) ∧
      (∀ i w, Integrable (fun ξ ↦ ℓ i w ξ) (p i)) ∧
      (∀ (i) (w₀ : EuclideanSpace ℝ (Fin d)), ∃ r > 0, ∃ B : S i → ℝ, Integrable B (p i) ∧
        ∀ ξ, ∀ w ∈ Metric.ball w₀ r, ‖gradient (fun u ↦ ℓ i u ξ) w‖ ≤ B ξ) :=
  Iff.rfl

/-- Under `DifferentiableStochasticLoss`, `∇ f_i(w) = 𝔼_{ξ ∼ p_i}[∇_w ℓ_i(w, ξ)]`. -/
theorem gradient_localObjective_eq {n d : ℕ} {S : Fin n → Type*} [∀ i, MeasurableSpace (S i)]
    {p : ∀ i, Measure (S i)} {ℓ : ∀ i, EuclideanSpace ℝ (Fin d) → S i → ℝ}
    (hreg : DifferentiableStochasticLoss p ℓ) (i : Fin n) (w : EuclideanSpace ℝ (Fin d)) :
    gradient (localObjective p ℓ i) w = ∫ ξ, gradient (fun u ↦ ℓ i u ξ) w ∂(p i) := by
  have hfun : localObjective p ℓ i = fun u ↦ ∫ ξ, ℓ i u ξ ∂(p i) :=
    funext (localObjective_apply p ℓ i)
  rw [hfun]
  exact gradient_integral_eq (hreg.1 i) (hreg.2.2.2.1 i)
    (fun u ↦ (measurable_gradient_of_differentiable
      (hreg.1 i) (hreg.2.2.1 i) u).aestronglyMeasurable)
    (hreg.2.2.2.2 i) w

/-- Independent i.i.d. mini-batch sampling and non-anticipative client reception law for FedBuff.
-/
def IndependentFedBuffSampling {n Q K : ℕ} {S : Fin n → Type*}
    [∀ i, MeasurableSpace (S i)] (p : ∀ i, Measure (S i))
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (b : Fin n → ℕ) (clientSel : ℕ → Fin K → Ω → Fin n)
    (delay : ℕ → Fin n → Ω → ℕ)
    (batches : ℕ → ∀ i : Fin n, Fin Q → Fin (b i) → Ω → S i) : Prop :=
  (∀ t k, Measurable (clientSel t k)) ∧
  (∀ t i, Measurable (delay t i)) ∧
  (∀ s i q r, Measurable (batches s i q r)) ∧
  iIndepFun (fun idx : (ℕ × Σ i : Fin n, Fin Q × Fin (b i)) ↦
    batches idx.1 idx.2.1 idx.2.2.1 idx.2.2.2) μ ∧
  (∀ s i q r, Measure.map (batches s i q r) μ = p i) ∧
  IndepFun (fun ω ↦ (fun t k ↦ clientSel t k ω, fun t i ↦ delay t i ω))
    (fun ω (idx : ℕ × Σ i : Fin n, Fin Q × Fin (b i)) ↦
      batches idx.1 idx.2.1 idx.2.2.1 idx.2.2.2 ω) μ ∧
  (∀ t k, IndepFun (clientSel t k)
    (fun ω ↦ (fun r : Fin t ↦ fun k' ↦ clientSel r k' ω,
      fun r : Fin (t + 1) ↦ fun i ↦ delay r i ω,
      fun s : Fin (t + 1) ↦ fun i q r ↦ batches s i q r ω)) μ)

/-- Unfolding characterization of `IndependentFedBuffSampling`. -/
theorem independentFedBuffSampling_iff {n Q K : ℕ} {S : Fin n → Type*}
    [∀ i, MeasurableSpace (S i)] (p : ∀ i, Measure (S i))
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (b : Fin n → ℕ) (clientSel : ℕ → Fin K → Ω → Fin n)
    (delay : ℕ → Fin n → Ω → ℕ)
    (batches : ℕ → ∀ i : Fin n, Fin Q → Fin (b i) → Ω → S i) :
    IndependentFedBuffSampling p μ b clientSel delay batches ↔
      (∀ t k, Measurable (clientSel t k)) ∧
      (∀ t i, Measurable (delay t i)) ∧
      (∀ s i q r, Measurable (batches s i q r)) ∧
      iIndepFun (fun idx : (ℕ × Σ i : Fin n, Fin Q × Fin (b i)) ↦
        batches idx.1 idx.2.1 idx.2.2.1 idx.2.2.2) μ ∧
      (∀ s i q r, Measure.map (batches s i q r) μ = p i) ∧
      IndepFun (fun ω ↦ (fun t k ↦ clientSel t k ω, fun t i ↦ delay t i ω))
        (fun ω (idx : ℕ × Σ i : Fin n, Fin Q × Fin (b i)) ↦
          batches idx.1 idx.2.1 idx.2.2.1 idx.2.2.2 ω) μ ∧
      (∀ t k, IndepFun (clientSel t k)
        (fun ω ↦ (fun r : Fin t ↦ fun k' ↦ clientSel r k' ω,
          fun r : Fin (t + 1) ↦ fun i ↦ delay r i ω,
          fun s : Fin (t + 1) ↦ fun i q r ↦ batches s i q r ω)) μ) :=
  Iff.rfl

end Assumptions

/-! ### Mini-batch stochastic gradient unbiasedness and variance reduction -/

section BatchVariance

/-- Unbiasedness of a mini-batch stochastic gradient at a fixed parameter `w`:
`𝔼[∇ f̃_i(w, D_i)] = ∇ f_i(w)`. -/
theorem batch_gradient_unbiased {n d : ℕ} {S : Fin n → Type*} [∀ i, MeasurableSpace (S i)]
    {p : ∀ i, Measure (S i)}
    {ℓ : ∀ i, EuclideanSpace ℝ (Fin d) → S i → ℝ}
    (hreg : DifferentiableStochasticLoss p ℓ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (i : Fin n) {m : ℕ} (hm : 0 < m)
    {ξ : Fin m → Ω → S i}
    (hξ_meas : ∀ r, Measurable (ξ r))
    (hξ_law : ∀ r, Measure.map (ξ r) μ = p i)
    (w : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ω ↦ gradient (fun u ↦ batchObjective (ℓ i) m u (fun r ↦ ξ r ω)) w) μ ∧
      (∫ ω, gradient (fun u ↦ batchObjective (ℓ i) m u (fun r ↦ ξ r ω)) w ∂μ) =
        gradient (localObjective p ℓ i) w := by
  let g : S i → EuclideanSpace ℝ (Fin d) := fun x ↦ gradient (fun u ↦ ℓ i u x) w
  have hg_meas : StronglyMeasurable g :=
    (measurable_gradient_of_differentiable (hreg.1 i) (hreg.2.2.1 i) w).stronglyMeasurable
  obtain ⟨r0, hr0, B, hB_int, hB_bound⟩ := hreg.2.2.2.2 i w
  have hg_int : Integrable g (p i) := by
    refine ⟨hg_meas.aestronglyMeasurable, ?_⟩
    exact (hB_int.mono' hg_meas.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ hB_bound x w (Metric.mem_ball_self hr0))).2
  have hbatch := batch_integral_eq hg_meas hg_int hm hξ_meas hξ_law
  have heq : (fun ω ↦ gradient (fun u ↦ batchObjective (ℓ i) m u (fun r ↦ ξ r ω)) w) =
      fun ω ↦ (m : ℝ)⁻¹ • ∑ r : Fin m, g (ξ r ω) :=
    funext fun ω ↦ gradient_batchObjective_eq m (hreg.1 i) w (fun r ↦ ξ r ω)
  rw [heq, gradient_localObjective_eq hreg i w]
  exact hbatch

/-- Mini-batch stochastic gradient variance bound
`𝔼[‖∇ f̃_i(w, D_i) - ∇ f_i(w)‖^2] ≤ σ^2 / m ≤ σ^2 / b_min` for `0 < b_min ≤ m`. -/
theorem batch_gradient_variance_le {n d : ℕ} {S : Fin n → Type*} [∀ i, MeasurableSpace (S i)]
    {p : ∀ i, Measure (S i)}
    {ℓ : ∀ i, EuclideanSpace ℝ (Fin d) → S i → ℝ}
    (hreg : DifferentiableStochasticLoss p ℓ)
    {σ : ℝ} (hvar : BoundedVariance p ℓ σ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (i : Fin n) {bmin m : ℕ} (hbmin : 0 < bmin) (hm : bmin ≤ m)
    {ξ : Fin m → Ω → S i}
    (hξ_meas : ∀ r, Measurable (ξ r))
    (hξ_ind : iIndepFun ξ μ)
    (hξ_law : ∀ r, Measure.map (ξ r) μ = p i)
    (w : EuclideanSpace ℝ (Fin d)) :
    Integrable
        (fun ω ↦ ‖gradient (fun u ↦ batchObjective (ℓ i) m u (fun r ↦ ξ r ω)) w -
          gradient (localObjective p ℓ i) w‖ ^ 2) μ ∧
      (∫ ω, ‖gradient (fun u ↦ batchObjective (ℓ i) m u (fun r ↦ ξ r ω)) w -
          gradient (localObjective p ℓ i) w‖ ^ 2 ∂μ) ≤ σ ^ 2 / m ∧
      (∫ ω, ‖gradient (fun u ↦ batchObjective (ℓ i) m u (fun r ↦ ξ r ω)) w -
          gradient (localObjective p ℓ i) w‖ ^ 2 ∂μ) ≤ σ ^ 2 / bmin := by
  have hm_pos : 0 < m := lt_of_lt_of_le hbmin hm
  let g : S i → EuclideanSpace ℝ (Fin d) := fun x ↦ gradient (fun u ↦ ℓ i u x) w
  have hg_meas : StronglyMeasurable g :=
    (measurable_gradient_of_differentiable (hreg.1 i) (hreg.2.2.1 i) w).stronglyMeasurable
  obtain ⟨r0, hr0, B, hB_int, hB_bound⟩ := hreg.2.2.2.2 i w
  have hg_int : Integrable g (p i) := by
    refine ⟨hg_meas.aestronglyMeasurable, ?_⟩
    exact (hB_int.mono' hg_meas.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ hB_bound x w (Metric.mem_ball_self hr0))).2
  have hgrad_loc : (∫ y, g y ∂(p i)) = gradient (localObjective p ℓ i) w :=
    (gradient_localObjective_eq hreg i w).symm
  have hg_sq : Integrable (fun x ↦ ‖g x - ∫ y, g y ∂(p i)‖ ^ 2) (p i) := by
    simpa [g, hgrad_loc] using hvar.2.1 i w
  have hvar_p : (∫ x, ‖g x - ∫ y, g y ∂(p i)‖ ^ 2 ∂(p i)) ≤ σ ^ 2 := by
    simpa [g, hgrad_loc] using hvar.2.2 i w
  have hred := batch_norm_sq_sub_integral_le
    hg_meas hg_int hg_sq hvar_p hm_pos hξ_meas hξ_ind hξ_law
  have heq : (fun ω ↦ ‖gradient (fun u ↦ batchObjective (ℓ i) m u (fun r ↦ ξ r ω)) w -
      gradient (localObjective p ℓ i) w‖ ^ 2) =
      fun ω ↦ ‖(m : ℝ)⁻¹ • ∑ r : Fin m, g (ξ r ω) - ∫ y, g y ∂(p i)‖ ^ 2 := by
    ext ω
    rw [gradient_batchObjective_eq m (hreg.1 i) w (fun r ↦ ξ r ω), hgrad_loc]
  rw [heq]
  refine ⟨hred.1, hred.2, hred.2.trans ?_⟩
  exact div_le_div_of_nonneg_left (sq_nonneg σ) (Nat.cast_pos.mpr hbmin) (Nat.cast_le.mpr hm)

end BatchVariance

end Papers.arxiv_2210_01161
