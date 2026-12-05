module

/- Source paper attribution (adapted work):
Manuel Berkemeier, Sebastian Peitz, "Multi-Objective Trust-Region Filter Method for Nonlinear
Constraints using Inexact Gradients", arXiv:2208.12094 (v1, 2022-08-25),
https://arxiv.org/abs/2208.12094. Copyright © 2022 Manuel Berkemeier, Sebastian Peitz.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (CC BY 4.0 Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the authors or licensor is implied. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2208_12094.Optimality

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Fully Linear Models and Equivalent Norms for Multi-Objective Trust-Region Methods

Formalization of uniformly equivalent norms, covering sets, smoothness with Lipschitz gradients,
fully linear scalar and vector models, enlarged trust-region error bounds, and maximum-scalarization
model error bounds from Manuel Berkemeier and Sebastian Peitz, *Multi-Objective Trust-Region Filter
Method for Nonlinear Constraints using Inexact Gradients* (`arXiv:2208.12094v1`).

## Main declarations

- **Norms, uniform equivalence, and trust-region balls**:
  `Papers.arxiv_2208_12094.normTwoSeminorm`,
  `Papers.arxiv_2208_12094.normInfSeminorm_le_normTwoSeminorm`,
  `Papers.arxiv_2208_12094.normTwoSeminorm_le_sqrt_mul_normInfSeminorm`,
  `Papers.arxiv_2208_12094.IsEquivNorm`,
  `Papers.arxiv_2208_12094.IsEquivNorm.pairwise`,
  `Papers.arxiv_2208_12094.isEquivNorm_of_ball`,
  `Papers.arxiv_2208_12094.IsUniformlyEquivNorms`,
  `Papers.arxiv_2208_12094.remark_equivalent_norms_counterexample`,
  `Papers.arxiv_2208_12094.trustRegionBall`,
  `Papers.arxiv_2208_12094.convex_trustRegionBall`,
  `Papers.arxiv_2208_12094.IsEquivNorm.isCompact_trustRegionBall`.
- **Covering and smoothness assumptions**:
  `Papers.arxiv_2208_12094.coveringSet`,
  `Papers.arxiv_2208_12094.HasCoveringRadii`,
  `Papers.arxiv_2208_12094.trustRegionBall_subset_coveringSet`,
  `Papers.arxiv_2208_12094.IsSmoothLipGradOn`,
  `Papers.arxiv_2208_12094.IsSmoothLipGradFamilyOn`,
  `Papers.arxiv_2208_12094.IsProblemSmoothOn`,
  `Papers.arxiv_2208_12094.abs_sub_sub_inner_gradient_le`.
- **Fully linear models and enlarged trust regions**:
  `Papers.arxiv_2208_12094.IsFullyLinearOn`,
  `Papers.arxiv_2208_12094.IsFullyLinearClassWith`,
  `Papers.arxiv_2208_12094.IsFullyLinearClass`,
  `Papers.arxiv_2208_12094.IsFullyLinearVecOn`,
  `Papers.arxiv_2208_12094.isFullyLinearVecOn_of_components`,
  `Papers.arxiv_2208_12094.isFullyLinearVecClass_of_components`,
  `Papers.arxiv_2208_12094.isFullyLinearOn_enlarged`,
  `Papers.arxiv_2208_12094.isFullyLinearOn_enlarged_normTwo`,
  `Papers.arxiv_2208_12094.isFullyLinearOn_enlarged_counterexample`,
  `Papers.arxiv_2208_12094.IsInterpolatingAt`,
  `Papers.arxiv_2208_12094.IsInterpolatingVecAt`,
  `Papers.arxiv_2208_12094.IsEnlargedConstants`,
  `Papers.arxiv_2208_12094.IsFullyLinearProblemModels`,
  `Papers.arxiv_2208_12094.IsFullyLinearProblemModels.enlarged`.
- **Maximum scalarization error bound and intended-domain witness**:
  `Papers.arxiv_2208_12094.abs_maxScalar_sub_maxScalar_le`,
  `Papers.arxiv_2208_12094.abs_maxScalar_sub_le`,
  `Papers.arxiv_2208_12094.maxScalar_eq_of_interpolating`,
  `Papers.arxiv_2208_12094.exists_fullyLinearProblemModels_witness`.

## Source correspondence

Anchored to `trm_filters.tex` (`arXiv:2208.12094v1`):

- `\label{ass:covering}`: `coveringSet`, `HasCoveringRadii`,
  `trustRegionBall_subset_coveringSet`.
- `\label{ass:lipschitz_gradients_true}`: `IsSmoothLipGradOn`, `IsSmoothLipGradFamilyOn`,
  `IsProblemSmoothOn`.
- `\label{def:fully_linear_models}`: `IsFullyLinearOn`, `IsFullyLinearClassWith`,
  `IsFullyLinearClass` (error bounds and global Lipschitz gradient condition).
- `\label{def:fully_linear_vector_models}`: `IsFullyLinearVecOn`,
  `isFullyLinearVecOn_of_components`, `isFullyLinearVecClass_of_components`.
- `\label{thm:fully_linear_enlarged_trust_region}`: `isFullyLinearOn_enlarged`,
  `isFullyLinearOn_enlarged_normTwo`, `isFullyLinearOn_enlarged_counterexample`.
- `\label{ass:fully_linear_models}`: `IsInterpolatingAt`, `IsInterpolatingVecAt`,
  `IsEnlargedConstants`, `IsFullyLinearProblemModels`,
  `IsFullyLinearProblemModels.enlarged`.
- `\label{ass:equivalent_norms}`: `IsEquivNorm`, `IsUniformlyEquivNorms`,
  `isEquivNorm_of_ball`.
- `\label{remark:equivalent_norms}`: `IsEquivNorm.pairwise`,
  `remark_equivalent_norms_counterexample`.
- `\label{eqn:fully_linear_scalarization}`: `abs_maxScalar_sub_maxScalar_le`,
  `abs_maxScalar_sub_le`.

## Formalization Notes

1. **`\label{remark:equivalent_norms}`**: the source states that two norms
   `c`-equivalent to the Euclidean norm are pairwise equivalent with constants `1 / c ^ 2` and
   `c`; the true symmetric upper constant is `c ^ 2` (`IsEquivNorm.pairwise`), which the paper
   uses later in its appendix. `remark_equivalent_norms_counterexample` refutes the literal
   upper constant `c` on `ℝ¹` for `c = 2`.
2. **`\label{thm:fully_linear_enlarged_trust_region}`**: the source states
   `L^{\hat f} + L^f ≤ e` instead of `L^{\hat f} + L^f ≤ \dot e` (and for general
   `c`-equivalent trust-region norms, `c * (L^{\hat f} + L^f) ≤ \dot e` and `c * \dot e / 2 ≤ e`),
   and implicitly requires the enlarged ball to remain in the smooth domain.
   `isFullyLinearOn_enlarged_counterexample` exhibits a smooth function and globally Lipschitz
   gradient model satisfying `L^{\hat f} + L^f ≤ e` and `\dot e / 2 ≤ e` whose gradient error
   exceeds `\dot e * \tilde Δ` on the enlarged ball.
3. **`\label{ass:equivalent_norms}`**: states norm equivalence for
   `x ∈ \mathcal{C}(\mathcal{X})`, whereas the algorithm applies equivalence to arbitrary step
   vectors and differences; `isEquivNorm_of_ball` shows that equivalence on any centered ball
   extends globally by homogeneity.
-/

@[expose] public section

open Filter Set
open scoped InnerProductSpace NNReal Topology

namespace Papers.arxiv_2208_12094

section EquivalentNorms

/-- The Euclidean `ℓ₂` norm on `EuclideanSpace ℝ (Fin n)` packaged as a `Seminorm`. -/
noncomputable def normTwoSeminorm (n : ℕ) : Seminorm ℝ (EuclideanSpace ℝ (Fin n)) :=
  Seminorm.of (fun x ↦ ‖x‖) norm_add_le (fun a x ↦ by rw [norm_smul, Real.norm_eq_abs])

lemma normTwoSeminorm_def (n : ℕ) :
    ⇑(normTwoSeminorm n) = fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ := rfl

@[simp, grind =]
lemma normTwoSeminorm_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    normTwoSeminorm n x = ‖x‖ := rfl

/-- The `ℓ_∞` norm is bounded above by the Euclidean `ℓ₂` norm on `ℝ^n`. -/
theorem normInfSeminorm_le_normTwoSeminorm (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    normInfSeminorm n x ≤ normTwoSeminorm n x := by
  rw [normInfSeminorm_apply, normTwoSeminorm_apply, pi_norm_le_iff_of_nonneg (norm_nonneg x)]
  exact fun i ↦ PiLp.norm_apply_le x i

/-- The Euclidean `ℓ₂` norm is bounded above by `√n` times the `ℓ_∞` norm on `ℝ^n`. -/
theorem normTwoSeminorm_le_sqrt_mul_normInfSeminorm (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    normTwoSeminorm n x ≤ Real.sqrt n * normInfSeminorm n x :=
  norm_le_sqrt_mul_normInfSeminorm x

/-- A seminorm `ν` on `EuclideanSpace ℝ (Fin n)` is `c`-equivalent to the Euclidean norm if
`1 ≤ c` and `(1 / c) * ν x ≤ ‖x‖ ≤ c * ν x` for all `x`. -/
def IsEquivNorm {n : ℕ} (c : ℝ) (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin n))) : Prop :=
  1 ≤ c ∧ ∀ x, (1 / c) * ν x ≤ ‖x‖ ∧ ‖x‖ ≤ c * ν x

lemma isEquivNorm_def {n : ℕ} (c : ℝ) (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin n))) :
    IsEquivNorm c ν ↔ 1 ≤ c ∧ ∀ x, (1 / c) * ν x ≤ ‖x‖ ∧ ‖x‖ ≤ c * ν x := Iff.rfl

namespace IsEquivNorm

variable {n : ℕ} {c : ℝ} {ν : Seminorm ℝ (EuclideanSpace ℝ (Fin n))}

lemma one_le (h : IsEquivNorm c ν) : 1 ≤ c := h.1
lemma pos (h : IsEquivNorm c ν) : 0 < c := by linarith [h.1]
lemma inv_mul_le_norm (h : IsEquivNorm c ν) (x : EuclideanSpace ℝ (Fin n)) :
    (1 / c) * ν x ≤ ‖x‖ := (h.2 x).1
lemma norm_le_mul (h : IsEquivNorm c ν) (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ ≤ c * ν x := (h.2 x).2
lemma le_mul_norm (h : IsEquivNorm c ν) (x : EuclideanSpace ℝ (Fin n)) :
    ν x ≤ c * ‖x‖ := by
  have h1 := mul_le_mul_of_nonneg_left (h.inv_mul_le_norm x) h.pos.le
  rwa [← mul_assoc, mul_one_div_cancel h.pos.ne', one_mul] at h1
lemma inv_mul_norm_le (h : IsEquivNorm c ν) (x : EuclideanSpace ℝ (Fin n)) :
    (1 / c) * ‖x‖ ≤ ν x := by
  have h1 := mul_le_mul_of_nonneg_left (h.norm_le_mul x) (div_nonneg zero_le_one h.pos.le)
  rwa [← mul_assoc, one_div_mul_cancel h.pos.ne', one_mul] at h1

/-- Monotonicity of `IsEquivNorm` in the equivalence constant `c`. -/
theorem mono (h : IsEquivNorm c ν) {c₂ : ℝ} (hc : c ≤ c₂) : IsEquivNorm c₂ ν := by
  refine ⟨h.1.trans hc, fun x ↦ ⟨?_, ?_⟩⟩
  · exact (mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le h.pos hc)
      (apply_nonneg ν x)).trans (h.inv_mul_le_norm x)
  · exact (h.norm_le_mul x).trans (mul_le_mul_of_nonneg_right hc (apply_nonneg ν x))

/-- A seminorm equivalent to the Euclidean norm vanishes only at `0`. -/
theorem eq_zero_iff (h : IsEquivNorm c ν) {x : EuclideanSpace ℝ (Fin n)} :
    ν x = 0 ↔ x = 0 := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ by simp [hx]⟩
  have hnorm : ‖x‖ ≤ 0 := by simpa [hx] using h.norm_le_mul x
  exact norm_eq_zero.mp (le_antisymm hnorm (norm_nonneg x))

/-- A seminorm equivalent to the Euclidean norm is strictly positive away from `0`. -/
theorem pos_of_ne_zero (h : IsEquivNorm c ν) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    0 < ν x :=
  lt_of_le_of_ne (apply_nonneg ν x) (fun h0 ↦ hx (h.eq_zero_iff.mp h0.symm))

/-- A `c`-equivalent seminorm is `c`-Lipschitz with respect to the Euclidean metric. -/
theorem lipschitzWith (h : IsEquivNorm c ν) : LipschitzWith (Real.toNNReal c) ν := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have h1 : ν x - ν y ≤ ν (x - y) := by
    have htri := map_add_le_add ν (x - y) y
    rw [sub_add_cancel] at htri
    linarith
  have h2 : ν y - ν x ≤ ν (x - y) := by
    have htri := map_add_le_add ν (y - x) x
    rw [sub_add_cancel, show y - x = -(x - y) by abel, map_neg_eq_map] at htri
    linarith
  calc dist (ν x) (ν y) = |ν x - ν y| := Real.dist_eq _ _
    _ ≤ ν (x - y) := abs_sub_le_iff.mpr ⟨h1, h2⟩
    _ ≤ c * ‖x - y‖ := h.le_mul_norm (x - y)
    _ = (Real.toNNReal c : ℝ) * dist x y := by rw [Real.coe_toNNReal c h.pos.le, dist_eq_norm]

/-- A `c`-equivalent seminorm is continuous. -/
theorem continuous (h : IsEquivNorm c ν) : Continuous ν :=
  h.lipschitzWith.continuous

/-- Pairwise equivalence of two `c`-equivalent seminorms with sharp constants `1 / c ^ 2` and
`c ^ 2`. -/
theorem pairwise {ν₁ ν₂ : Seminorm ℝ (EuclideanSpace ℝ (Fin n))}
    (h₁ : IsEquivNorm c ν₁) (h₂ : IsEquivNorm c ν₂) (x : EuclideanSpace ℝ (Fin n)) :
    (1 / c ^ 2) * ν₁ x ≤ ν₂ x ∧ ν₂ x ≤ c ^ 2 * ν₁ x := by
  have hc0 : 0 ≤ 1 / c := div_nonneg zero_le_one h₁.pos.le
  refine ⟨?_, ?_⟩
  · calc (1 / c ^ 2) * ν₁ x = (1 / c) * ((1 / c) * ν₁ x) := by ring
      _ ≤ (1 / c) * ‖x‖ := mul_le_mul_of_nonneg_left (h₁.inv_mul_le_norm x) hc0
      _ ≤ ν₂ x := h₂.inv_mul_norm_le x
  · calc ν₂ x ≤ c * ‖x‖ := h₂.le_mul_norm x
      _ ≤ c * (c * ν₁ x) := mul_le_mul_of_nonneg_left (h₁.norm_le_mul x) h₁.pos.le
      _ = c ^ 2 * ν₁ x := by ring

end IsEquivNorm

/-- The Euclidean norm is `1`-equivalent to itself. -/
theorem isEquivNorm_normTwoSeminorm (n : ℕ) : IsEquivNorm 1 (normTwoSeminorm n) := by
  refine ⟨le_rfl, fun x ↦ ⟨?_, ?_⟩⟩ <;> simp

/-- The `ℓ_∞` norm on `ℝ^n` is `(max 1 √n)`-equivalent to the Euclidean norm for every `n : ℕ`. -/
theorem isEquivNorm_normInfSeminorm (n : ℕ) :
    IsEquivNorm (max 1 (Real.sqrt n)) (normInfSeminorm n) := by
  have hmax : 1 ≤ max 1 (Real.sqrt n) := le_max_left 1 _
  have hpos : 0 < max 1 (Real.sqrt n) := by linarith
  refine ⟨hmax, fun x ↦ ⟨?_, ?_⟩⟩
  · calc (1 / max 1 (Real.sqrt n)) * normInfSeminorm n x
        ≤ 1 * normInfSeminorm n x :=
          mul_le_mul_of_nonneg_right ((div_le_one hpos).mpr hmax) (apply_nonneg _ _)
      _ = normInfSeminorm n x := one_mul _
      _ ≤ normTwoSeminorm n x := normInfSeminorm_le_normTwoSeminorm n x
  · calc ‖x‖ = normTwoSeminorm n x := rfl
      _ ≤ Real.sqrt n * normInfSeminorm n x := normTwoSeminorm_le_sqrt_mul_normInfSeminorm n x
      _ ≤ max 1 (Real.sqrt n) * normInfSeminorm n x :=
          mul_le_mul_of_nonneg_right (le_max_right 1 _) (apply_nonneg _ _)

/-- For positive dimension `0 < n`, the `ℓ_∞` norm on `ℝ^n` is `√n`-equivalent to `‖·‖₂`. -/
theorem isEquivNorm_normInfSeminorm_of_pos {n : ℕ} (hn : 0 < n) :
    IsEquivNorm (Real.sqrt n) (normInfSeminorm n) := by
  have hsqrt : 1 ≤ Real.sqrt n := by simpa using Real.sqrt_le_sqrt (Nat.one_le_cast.mpr hn)
  simpa [max_eq_right hsqrt] using isEquivNorm_normInfSeminorm n

/-- Equivalence of a seminorm `ν` to the Euclidean norm on a centered ball of positive radius
extends globally by positive homogeneity. -/
theorem isEquivNorm_of_ball {n : ℕ} {c r : ℝ} (hc : 1 ≤ c) (hr : 0 < r)
    {ν : Seminorm ℝ (EuclideanSpace ℝ (Fin n))}
    (hball : ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r,
      (1 / c) * ν y ≤ ‖y‖ ∧ ‖y‖ ≤ c * ν y) :
    IsEquivNorm c ν := by
  refine ⟨hc, fun x ↦ ?_⟩
  by_cases hx : x = 0
  · simp [hx]
  · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let t : ℝ := r / ‖x‖
    have ht : 0 < t := div_pos hr hnx
    have hy := hball (t • x) (by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.le,
        div_mul_cancel₀ _ hnx.ne'])
    rw [map_smul_eq_mul, norm_smul, Real.norm_of_nonneg ht.le] at hy
    refine ⟨(mul_le_mul_iff_right₀ ht).mp (by linarith [hy.1]),
      (mul_le_mul_iff_right₀ ht).mp (by linarith [hy.2])⟩

/-- A sequence of trust-region and problem norms is uniformly `c`-equivalent if `1 ≤ c` and every
norm in both sequences is `c`-equivalent to the Euclidean norm. -/
def IsUniformlyEquivNorms {n : ℕ} (c : ℝ)
    (νTr νProb : ℕ → Seminorm ℝ (EuclideanSpace ℝ (Fin n))) : Prop :=
  1 ≤ c ∧ ∀ k : ℕ, IsEquivNorm c (νTr k) ∧ IsEquivNorm c (νProb k)

lemma isUniformlyEquivNorms_def {n : ℕ} (c : ℝ)
    (νTr νProb : ℕ → Seminorm ℝ (EuclideanSpace ℝ (Fin n))) :
    IsUniformlyEquivNorms c νTr νProb ↔
      1 ≤ c ∧ ∀ k : ℕ, IsEquivNorm c (νTr k) ∧ IsEquivNorm c (νProb k) := Iff.rfl

namespace IsUniformlyEquivNorms

variable {n : ℕ} {c : ℝ} {νTr νProb : ℕ → Seminorm ℝ (EuclideanSpace ℝ (Fin n))}

lemma one_le (h : IsUniformlyEquivNorms c νTr νProb) : 1 ≤ c := h.1
lemma tr (h : IsUniformlyEquivNorms c νTr νProb) (k : ℕ) : IsEquivNorm c (νTr k) := (h.2 k).1
lemma prob (h : IsUniformlyEquivNorms c νTr νProb) (k : ℕ) : IsEquivNorm c (νProb k) := (h.2 k).2

/-- Pairwise equivalence between the trust-region and problem norms at iteration `k`. -/
theorem pairwise_tr_prob (h : IsUniformlyEquivNorms c νTr νProb) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (1 / c ^ 2) * νTr k x ≤ νProb k x ∧ νProb k x ≤ c ^ 2 * νTr k x :=
  (h.tr k).pairwise (h.prob k) x

end IsUniformlyEquivNorms

/-- Counterexample refuting the literal upper constant `c` in pairwise norm equivalence: on `ℝ¹`,
`ν₁ = 2 ‖·‖₂` and `ν₂ = (1 / 2) ‖·‖₂` are both `2`-equivalent to `‖·‖₂`, yet `ν₁ e₀ = 4 ν₂ e₀`
exceeds `2 ν₂ e₀`. -/
theorem remark_equivalent_norms_counterexample :
    ∃ ν₁ ν₂ : Seminorm ℝ (EuclideanSpace ℝ (Fin 1)),
      IsEquivNorm 2 ν₁ ∧ IsEquivNorm 2 ν₂ ∧
        ∃ x : EuclideanSpace ℝ (Fin 1), ν₁ x = 4 * ν₂ x ∧ ¬ ν₁ x ≤ 2 * ν₂ x := by
  let ν₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin 1)) := (2 : ℝ≥0) • normTwoSeminorm 1
  let ν₂ : Seminorm ℝ (EuclideanSpace ℝ (Fin 1)) := ((1 / 2 : ℝ≥0)) • normTwoSeminorm 1
  have hν₁_eq : ∀ y, ν₁ y = 2 * ‖y‖ := fun y ↦ by
    change ((2 : ℝ≥0) : ℝ) * ‖y‖ = 2 * ‖y‖; norm_num
  have hν₂_eq : ∀ y, ν₂ y = (1 / 2 : ℝ) * ‖y‖ := fun y ↦ by
    change (((1 / 2 : ℝ≥0) : ℝ) * ‖y‖) = (1 / 2 : ℝ) * ‖y‖; norm_num
  have hν₁ : IsEquivNorm 2 ν₁ := ⟨by norm_num, fun y ↦ by
    rw [hν₁_eq]; constructor <;> linarith [norm_nonneg y]⟩
  have hν₂ : IsEquivNorm 2 ν₂ := ⟨by norm_num, fun y ↦ by
    rw [hν₂_eq]; constructor <;> linarith [norm_nonneg y]⟩
  let x : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hx : ‖x‖ = 1 := by simp [x, PiLp.norm_single]
  have h1 : ν₁ x = 2 := by rw [hν₁_eq, hx, mul_one]
  have h2 : ν₂ x = 1 / 2 := by rw [hν₂_eq, hx, mul_one]
  exact ⟨ν₁, ν₂, hν₁, hν₂, x, by linarith, by linarith⟩

/-- The closed trust-region ball `{y | ν (y - x) ≤ Δ}` centered at `x` with radius `Δ` for
seminorm `ν`. -/
def trustRegionBall {n : ℕ} (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) (Δ : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {y | ν (y - x) ≤ Δ}

lemma trustRegionBall_def {n : ℕ} (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) (Δ : ℝ) :
    trustRegionBall ν x Δ = {y | ν (y - x) ≤ Δ} := rfl

@[simp, grind =]
lemma mem_trustRegionBall_iff {n : ℕ} (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin n)))
    (x y : EuclideanSpace ℝ (Fin n)) (Δ : ℝ) :
    y ∈ trustRegionBall ν x Δ ↔ ν (y - x) ≤ Δ := Iff.rfl

/-- The center `x` belongs to any trust-region ball of nonnegative radius. -/
theorem self_mem_trustRegionBall {n : ℕ} (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    x ∈ trustRegionBall ν x Δ := by
  simpa using hΔ

/-- Trust-region balls are monotone in the radius `Δ`. -/
theorem trustRegionBall_mono {n : ℕ} (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) {Δ₁ Δ₂ : ℝ} (h : Δ₁ ≤ Δ₂) :
    trustRegionBall ν x Δ₁ ⊆ trustRegionBall ν x Δ₂ :=
  fun _ hy ↦ le_trans hy h

/-- Under the Euclidean norm, `trustRegionBall` coincides with `Metric.closedBall`. -/
theorem trustRegionBall_normTwoSeminorm {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (Δ : ℝ) :
    trustRegionBall (normTwoSeminorm n) x Δ = Metric.closedBall x Δ := by
  ext y; simp [Metric.mem_closedBall, dist_eq_norm]

/-- Every trust-region ball defined by a seminorm `ν` is convex. -/
theorem convex_trustRegionBall {n : ℕ} (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) (Δ : ℝ) :
    Convex ℝ (trustRegionBall ν x Δ) := by
  intro y hy z hz a b ha hb hab
  rw [mem_trustRegionBall_iff] at hy hz ⊢
  have hsub : (a • y + b • z) - x = a • (y - x) + b • (z - x) := by
    calc (a • y + b • z) - x = a • y + b • z - (a + b) • x := by rw [hab, one_smul]
      _ = a • (y - x) + b • (z - x) := by simp only [add_smul, smul_sub]; abel
  rw [hsub]
  calc ν (a • (y - x) + b • (z - x))
      ≤ ν (a • (y - x)) + ν (b • (z - x)) := map_add_le_add ν _ _
    _ = a * ν (y - x) + b * ν (z - x) := by
        rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ ≤ a * Δ + b * Δ := add_le_add
        (mul_le_mul_of_nonneg_left hy ha) (mul_le_mul_of_nonneg_left hz hb)
    _ = Δ := by rw [← add_mul, hab, one_mul]

namespace IsEquivNorm

variable {n : ℕ} {c : ℝ} {ν : Seminorm ℝ (EuclideanSpace ℝ (Fin n))}

/-- A trust-region ball for a `c`-equivalent seminorm is closed. -/
theorem isClosed_trustRegionBall (h : IsEquivNorm c ν) (x : EuclideanSpace ℝ (Fin n)) (Δ : ℝ) :
    IsClosed (trustRegionBall ν x Δ) :=
  isClosed_le (h.continuous.comp (continuous_id.sub continuous_const)) continuous_const

/-- A `ν`-trust-region ball of radius `Δ` lies inside the Euclidean closed ball of radius
`c * Δ`. -/
theorem trustRegionBall_subset_closedBall (h : IsEquivNorm c ν)
    (x : EuclideanSpace ℝ (Fin n)) (Δ : ℝ) :
    trustRegionBall ν x Δ ⊆ Metric.closedBall x (c * Δ) := by
  intro y hy
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact (h.norm_le_mul (y - x)).trans (mul_le_mul_of_nonneg_left hy h.pos.le)

/-- The Euclidean closed ball of radius `Δ / c` lies inside the `ν`-trust-region ball of radius
`Δ`. -/
theorem closedBall_subset_trustRegionBall (h : IsEquivNorm c ν)
    (x : EuclideanSpace ℝ (Fin n)) (Δ : ℝ) :
    Metric.closedBall x (Δ / c) ⊆ trustRegionBall ν x Δ := by
  intro y hy
  rw [Metric.mem_closedBall, dist_eq_norm] at hy
  rw [mem_trustRegionBall_iff]
  calc ν (y - x) ≤ c * ‖y - x‖ := h.le_mul_norm (y - x)
    _ ≤ c * (Δ / c) := mul_le_mul_of_nonneg_left hy h.pos.le
    _ = Δ := mul_div_cancel₀ Δ h.pos.ne'

/-- A trust-region ball for a `c`-equivalent seminorm is bounded. -/
theorem isBounded_trustRegionBall (h : IsEquivNorm c ν) (x : EuclideanSpace ℝ (Fin n)) (Δ : ℝ) :
    Bornology.IsBounded (trustRegionBall ν x Δ) :=
  Metric.isBounded_closedBall.subset (h.trustRegionBall_subset_closedBall x Δ)

/-- A trust-region ball for a `c`-equivalent seminorm in `ℝ^n` is compact. -/
theorem isCompact_trustRegionBall (h : IsEquivNorm c ν) (x : EuclideanSpace ℝ (Fin n)) (Δ : ℝ) :
    IsCompact (trustRegionBall ν x Δ) :=
  Metric.isCompact_of_isClosed_isBounded (h.isClosed_trustRegionBall x Δ)
    (h.isBounded_trustRegionBall x Δ)

end IsEquivNorm

end EquivalentNorms

section CoveringAndSmoothness

/-- The a posteriori covering set `⋃ k, B_{ν_k}(x_k; ΔBar_k)` containing all algorithm
trust-region balls. -/
def coveringSet {n : ℕ} (xSeq : ℕ → EuclideanSpace ℝ (Fin n))
    (νSeq : ℕ → Seminorm ℝ (EuclideanSpace ℝ (Fin n))) (ΔBarSeq : ℕ → ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  ⋃ k : ℕ, trustRegionBall (νSeq k) (xSeq k) (ΔBarSeq k)

lemma coveringSet_def {n : ℕ} (xSeq : ℕ → EuclideanSpace ℝ (Fin n))
    (νSeq : ℕ → Seminorm ℝ (EuclideanSpace ℝ (Fin n))) (ΔBarSeq : ℕ → ℝ) :
    coveringSet xSeq νSeq ΔBarSeq = ⋃ k : ℕ, trustRegionBall (νSeq k) (xSeq k) (ΔBarSeq k) := rfl

@[simp, grind =]
lemma mem_coveringSet_iff {n : ℕ} (xSeq : ℕ → EuclideanSpace ℝ (Fin n))
    (νSeq : ℕ → Seminorm ℝ (EuclideanSpace ℝ (Fin n))) (ΔBarSeq : ℕ → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    y ∈ coveringSet xSeq νSeq ΔBarSeq ↔ ∃ k : ℕ, νSeq k (y - xSeq k) ≤ ΔBarSeq k := by
  simp [coveringSet_def]

/-- Radii admissibility condition for the covering assumption: `0 < ΔMax` and
`0 < ΔSeq k ≤ ΔBarSeq k < ΔMax` for every iteration `k`. -/
def HasCoveringRadii (ΔMax : ℝ) (ΔSeq ΔBarSeq : ℕ → ℝ) : Prop :=
  0 < ΔMax ∧ ∀ k : ℕ, 0 < ΔSeq k ∧ ΔSeq k ≤ ΔBarSeq k ∧ ΔBarSeq k < ΔMax

lemma hasCoveringRadii_def (ΔMax : ℝ) (ΔSeq ΔBarSeq : ℕ → ℝ) :
    HasCoveringRadii ΔMax ΔSeq ΔBarSeq ↔
      0 < ΔMax ∧ ∀ k : ℕ, 0 < ΔSeq k ∧ ΔSeq k ≤ ΔBarSeq k ∧ ΔBarSeq k < ΔMax := Iff.rfl

namespace HasCoveringRadii

variable {ΔMax : ℝ} {ΔSeq ΔBarSeq : ℕ → ℝ}

lemma ΔMax_pos (h : HasCoveringRadii ΔMax ΔSeq ΔBarSeq) : 0 < ΔMax := h.1
lemma Δ_pos (h : HasCoveringRadii ΔMax ΔSeq ΔBarSeq) (k : ℕ) : 0 < ΔSeq k := (h.2 k).1
lemma Δ_le_ΔBar (h : HasCoveringRadii ΔMax ΔSeq ΔBarSeq) (k : ℕ) : ΔSeq k ≤ ΔBarSeq k :=
  (h.2 k).2.1
lemma ΔBar_lt_ΔMax (h : HasCoveringRadii ΔMax ΔSeq ΔBarSeq) (k : ℕ) : ΔBarSeq k < ΔMax :=
  (h.2 k).2.2

end HasCoveringRadii

/-- Each preliminary trust-region ball is contained in `coveringSet`, hence so is each main
trust-region ball when `ΔSeq k ≤ ΔBarSeq k`. -/
theorem trustRegionBall_subset_coveringSet {n : ℕ}
    (xSeq : ℕ → EuclideanSpace ℝ (Fin n))
    (νSeq : ℕ → Seminorm ℝ (EuclideanSpace ℝ (Fin n))) (ΔSeq ΔBarSeq : ℕ → ℝ)
    {ΔMax : ℝ} (hcov : HasCoveringRadii ΔMax ΔSeq ΔBarSeq) (k : ℕ) :
    trustRegionBall (νSeq k) (xSeq k) (ΔSeq k) ⊆ coveringSet xSeq νSeq ΔBarSeq :=
  (trustRegionBall_mono (νSeq k) (xSeq k) (hcov.Δ_le_ΔBar k)).trans
    (Set.subset_iUnion (fun j ↦ trustRegionBall (νSeq j) (xSeq j) (ΔBarSeq j)) k)

/-- Every iterate `xSeq k` belongs to `coveringSet` under `HasCoveringRadii`. -/
theorem iterate_mem_coveringSet {n : ℕ}
    (xSeq : ℕ → EuclideanSpace ℝ (Fin n))
    (νSeq : ℕ → Seminorm ℝ (EuclideanSpace ℝ (Fin n))) (ΔSeq ΔBarSeq : ℕ → ℝ)
    {ΔMax : ℝ} (hcov : HasCoveringRadii ΔMax ΔSeq ΔBarSeq) (k : ℕ) :
    xSeq k ∈ coveringSet xSeq νSeq ΔBarSeq :=
  trustRegionBall_subset_coveringSet xSeq νSeq ΔSeq ΔBarSeq hcov k
    (self_mem_trustRegionBall (νSeq k) (xSeq k) (hcov.Δ_pos k).le)

/-- A scalar function `f` is twice continuously differentiable on an open domain containing `S` and
has `L`-Lipschitz gradient on `S` with `0 < L`. -/
def IsSmoothLipGradOn {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (S : Set (EuclideanSpace ℝ (Fin n))) (L : ℝ) : Prop :=
  0 < L ∧ ∃ U : Set (EuclideanSpace ℝ (Fin n)),
    IsOpen U ∧ S ⊆ U ∧ ContDiffOn ℝ 2 f U ∧ LipschitzOnWith (Real.toNNReal L) (gradient f) S

lemma isSmoothLipGradOn_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (S : Set (EuclideanSpace ℝ (Fin n))) (L : ℝ) :
    IsSmoothLipGradOn f S L ↔
      0 < L ∧ ∃ U : Set (EuclideanSpace ℝ (Fin n)),
        IsOpen U ∧ S ⊆ U ∧ ContDiffOn ℝ 2 f U ∧
          LipschitzOnWith (Real.toNNReal L) (gradient f) S := Iff.rfl

namespace IsSmoothLipGradOn

variable {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {S : Set (EuclideanSpace ℝ (Fin n))} {L : ℝ}

lemma L_pos (h : IsSmoothLipGradOn f S L) : 0 < L := h.1

lemma lipschitzOnWith (h : IsSmoothLipGradOn f S L) :
    LipschitzOnWith (Real.toNNReal L) (gradient f) S := by
  rcases h.2 with ⟨_, _, _, _, hlip⟩; exact hlip

lemma differentiableAt (h : IsSmoothLipGradOn f S L) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ S) :
    DifferentiableAt ℝ f x := by
  rcases h.2 with ⟨U, hU, hSU, hC2, _⟩
  exact (hC2.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds (hSU hx))

lemma differentiableOn (h : IsSmoothLipGradOn f S L) : DifferentiableOn ℝ f S :=
  fun _ hx ↦ (h.differentiableAt hx).differentiableWithinAt

/-- Restriction of `IsSmoothLipGradOn` to a subset `S' ⊆ S`. -/
theorem mono (h : IsSmoothLipGradOn f S L) {S' : Set (EuclideanSpace ℝ (Fin n))} (hsub : S' ⊆ S) :
    IsSmoothLipGradOn f S' L := by
  rcases h.2 with ⟨U, hU, hSU, hC2, hlip⟩
  exact ⟨h.1, U, hU, hsub.trans hSU, hC2, hlip.mono hsub⟩

end IsSmoothLipGradOn

/-- Every component function in a finite family `F : Fin m → E → ℝ` satisfies
`IsSmoothLipGradOn (F l) S L` with positive constant `L`. -/
def IsSmoothLipGradFamilyOn {n m : ℕ} (F : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (S : Set (EuclideanSpace ℝ (Fin n))) (L : ℝ) : Prop :=
  0 < L ∧ ∀ l : Fin m, IsSmoothLipGradOn (F l) S L

lemma isSmoothLipGradFamilyOn_def {n m : ℕ} (F : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (S : Set (EuclideanSpace ℝ (Fin n))) (L : ℝ) :
    IsSmoothLipGradFamilyOn F S L ↔ 0 < L ∧ ∀ l : Fin m, IsSmoothLipGradOn (F l) S L := Iff.rfl

/-- Smoothness and Lipschitz-gradient hypothesis for objective, inequality, and equality
functions on `S`. -/
def IsProblemSmoothOn {n K P M : ℕ}
    (f : Fin K → EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin P → EuclideanSpace ℝ (Fin n) → ℝ)
    (h : Fin M → EuclideanSpace ℝ (Fin n) → ℝ)
    (S : Set (EuclideanSpace ℝ (Fin n))) (Lf Lg Lh : ℝ) : Prop :=
  IsSmoothLipGradFamilyOn f S Lf ∧
    IsSmoothLipGradFamilyOn g S Lg ∧
    IsSmoothLipGradFamilyOn h S Lh

lemma isProblemSmoothOn_def {n K P M : ℕ}
    (f : Fin K → EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin P → EuclideanSpace ℝ (Fin n) → ℝ)
    (h : Fin M → EuclideanSpace ℝ (Fin n) → ℝ)
    (S : Set (EuclideanSpace ℝ (Fin n))) (Lf Lg Lh : ℝ) :
    IsProblemSmoothOn f g h S Lf Lg Lh ↔
      IsSmoothLipGradFamilyOn f S Lf ∧
        IsSmoothLipGradFamilyOn g S Lg ∧
        IsSmoothLipGradFamilyOn h S Lh := Iff.rfl

private lemma segment_mem_of_convex {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC : Convex ℝ C) {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ C) (hy : y ∈ C)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    x + t • (y - x) ∈ C := by
  have heq : x + t • (y - x) = (1 - t) • x + t • y := by rw [smul_sub, sub_smul, one_smul]; abel
  rw [heq]; exact hC hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

private lemma hasDerivAt_comp_segment {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x y : EuclideanSpace ℝ (Fin n)} {t : ℝ} (hf : DifferentiableAt ℝ f (x + t • (y - x))) :
    HasDerivAt (fun τ : ℝ ↦ f (x + τ • (y - x))) ⟪gradient f (x + t • (y - x)), y - x⟫_ℝ t := by
  have hline : HasDerivAt (fun τ : ℝ ↦ x + τ • (y - x)) (y - x) t := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const (y - x)).const_add x
  have hfd := hf.hasGradientAt.hasFDerivAt.comp_hasDerivAt t hline
  simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using hfd

/-- Descent / first-order Taylor remainder bound for a function differentiable on a convex set `C`
with `L`-Lipschitz gradient on `C`. -/
theorem abs_sub_sub_inner_gradient_le {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin n))} {L : ℝ}
    (hC : Convex ℝ C) (hL : 0 ≤ L)
    (hdiff : ∀ z ∈ C, DifferentiableAt ℝ f z)
    (hlip : LipschitzOnWith (Real.toNNReal L) (gradient f) C)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ C) (hy : y ∈ C) :
    |f y - f x - ⟪gradient f x, y - x⟫_ℝ| ≤ (L / 2) * ‖y - x‖ ^ 2 := by
  let r : ℝ → ℝ := fun t ↦ f (x + t • (y - x)) - f x - t * ⟪gradient f x, y - x⟫_ℝ
  let r' : ℝ → ℝ := fun t ↦ ⟪gradient f (x + t • (y - x)) - gradient f x, y - x⟫_ℝ
  have hr_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt r (r' t) t := fun t ht ↦ by
    have hf_d := hasDerivAt_comp_segment (hdiff _ (segment_mem_of_convex hC hx hy ht))
    have ht_d : HasDerivAt (fun τ : ℝ ↦ τ * ⟪gradient f x, y - x⟫_ℝ) ⟪gradient f x, y - x⟫_ℝ t := by
      simpa only [id_eq, one_mul] using (hasDerivAt_id t).mul_const _
    refine ((hf_d.sub_const (f x)).sub ht_d).congr_deriv ?_
    simp only [r', inner_sub_left]
  let B : ℝ → ℝ := fun t ↦ (L / 2) * ‖y - x‖ ^ 2 * t ^ 2
  let B' : ℝ → ℝ := fun t ↦ L * ‖y - x‖ ^ 2 * t
  have hB : ∀ t : ℝ, HasDerivAt B (B' t) t := fun t ↦ by
    have hsq : HasDerivAt (fun τ : ℝ ↦ τ ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    convert hsq.const_mul ((L / 2) * ‖y - x‖ ^ 2) using 1
    simp only [B']; ring
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖r' t‖ ≤ B' t := fun t ht ↦ by
    have ht_cc : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ico_subset_Icc_self ht
    have hgrad_dist :=
      hlip.dist_le_mul (x + t • (y - x)) (segment_mem_of_convex hC hx hy ht_cc) x hx
    rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg ht_cc.1, Real.coe_toNNReal L hL] at hgrad_dist
    have hcs : ‖r' t‖ ≤ ‖gradient f (x + t • (y - x)) - gradient f x‖ * ‖y - x‖ := by
      simpa only [r', Real.norm_eq_abs] using
        abs_real_inner_le_norm (gradient f (x + t • (y - x)) - gradient f x) (y - x)
    calc ‖r' t‖ ≤ (L * (t * ‖y - x‖)) * ‖y - x‖ :=
          hcs.trans (mul_le_mul_of_nonneg_right hgrad_dist (norm_nonneg _))
      _ = B' t := by simp only [B']; ring
  have hres := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun t ht ↦ (hr_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hr_deriv t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (by simp [r, B]) hB hbound (Set.right_mem_Icc.mpr zero_le_one)
  simpa only [r, B, one_smul, add_sub_cancel, one_mul, one_pow, mul_one,
    Real.norm_eq_abs] using hres

/-- Specialization of `abs_sub_sub_inner_gradient_le` to `IsSmoothLipGradOn` on a convex set. -/
theorem IsSmoothLipGradOn.abs_sub_sub_inner_gradient_le {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {C : Set (EuclideanSpace ℝ (Fin n))} {L : ℝ}
    (hf : IsSmoothLipGradOn f C L) (hC : Convex ℝ C)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ C) (hy : y ∈ C) :
    |f y - f x - ⟪gradient f x, y - x⟫_ℝ| ≤ (L / 2) * ‖y - x‖ ^ 2 :=
  Papers.arxiv_2208_12094.abs_sub_sub_inner_gradient_le hC hf.L_pos.le
    (fun _ hz ↦ hf.differentiableAt hz) hf.lipschitzOnWith hx hy

end CoveringAndSmoothness

section FullyLinearModels

/-- A scalar model `m` is fully linear for `f` on `B_ν(x; Δ) ∩ S` with constants `(e, edot, Lhat)`
when `0 < e, edot, Lhat`, `m` is differentiable with globally `Lhat`-Lipschitz gradient, and the
gradient and value errors on `B_ν(x; Δ) ∩ S` are bounded by `edot * Δ` and `e * Δ ^ 2`. -/
def IsFullyLinearOn {n : ℕ} (f m : EuclideanSpace ℝ (Fin n) → ℝ)
    (S : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) (Δ : ℝ)
    (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin n))) (e edot Lhat : ℝ) : Prop :=
  0 < e ∧ 0 < edot ∧ 0 < Lhat ∧
    Differentiable ℝ m ∧
    LipschitzWith (Real.toNNReal Lhat) (gradient m) ∧
    ∀ ξ ∈ trustRegionBall ν x Δ ∩ S,
      ‖gradient f ξ - gradient m ξ‖ ≤ edot * Δ ∧ |f ξ - m ξ| ≤ e * Δ ^ 2

lemma isFullyLinearOn_def {n : ℕ} (f m : EuclideanSpace ℝ (Fin n) → ℝ)
    (S : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) (Δ : ℝ)
    (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin n))) (e edot Lhat : ℝ) :
    IsFullyLinearOn f m S x Δ ν e edot Lhat ↔
      0 < e ∧ 0 < edot ∧ 0 < Lhat ∧
        Differentiable ℝ m ∧
        LipschitzWith (Real.toNNReal Lhat) (gradient m) ∧
        ∀ ξ ∈ trustRegionBall ν x Δ ∩ S,
          ‖gradient f ξ - gradient m ξ‖ ≤ edot * Δ ∧ |f ξ - m ξ| ≤ e * Δ ^ 2 := Iff.rfl

namespace IsFullyLinearOn

variable {n : ℕ} {f m : EuclideanSpace ℝ (Fin n) → ℝ} {S : Set (EuclideanSpace ℝ (Fin n))}
  {x : EuclideanSpace ℝ (Fin n)} {Δ : ℝ} {ν : Seminorm ℝ (EuclideanSpace ℝ (Fin n))}
  {e edot Lhat : ℝ}

lemma e_pos (h : IsFullyLinearOn f m S x Δ ν e edot Lhat) : 0 < e := h.1
lemma edot_pos (h : IsFullyLinearOn f m S x Δ ν e edot Lhat) : 0 < edot := h.2.1
lemma Lhat_pos (h : IsFullyLinearOn f m S x Δ ν e edot Lhat) : 0 < Lhat := h.2.2.1
lemma differentiable (h : IsFullyLinearOn f m S x Δ ν e edot Lhat) : Differentiable ℝ m := h.2.2.2.1
lemma lipschitzWith (h : IsFullyLinearOn f m S x Δ ν e edot Lhat) :
    LipschitzWith (Real.toNNReal Lhat) (gradient m) := h.2.2.2.2.1
lemma gradient_error_le (h : IsFullyLinearOn f m S x Δ ν e edot Lhat)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ∈ trustRegionBall ν x Δ ∩ S) :
    ‖gradient f ξ - gradient m ξ‖ ≤ edot * Δ := (h.2.2.2.2.2 ξ hξ).1
lemma value_error_le (h : IsFullyLinearOn f m S x Δ ν e edot Lhat)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ∈ trustRegionBall ν x Δ ∩ S) :
    |f ξ - m ξ| ≤ e * Δ ^ 2 := (h.2.2.2.2.2 ξ hξ).2

/-- Monotonicity of `IsFullyLinearOn` in the error and Lipschitz constants for `0 ≤ Δ`. -/
theorem mono_constants (h : IsFullyLinearOn f m S x Δ ν e edot Lhat) (hΔ : 0 ≤ Δ)
    {e' edot' Lhat' : ℝ} (he : e ≤ e') (hedot : edot ≤ edot') (hL : Lhat ≤ Lhat') :
    IsFullyLinearOn f m S x Δ ν e' edot' Lhat' := by
  refine ⟨lt_of_lt_of_le h.e_pos he, lt_of_lt_of_le h.edot_pos hedot,
    lt_of_lt_of_le h.Lhat_pos hL, h.differentiable,
    h.lipschitzWith.weaken (Real.toNNReal_le_toNNReal hL), fun ξ hξ ↦ ⟨?_, ?_⟩⟩
  · exact (h.gradient_error_le hξ).trans (mul_le_mul_of_nonneg_right hedot hΔ)
  · exact (h.value_error_le hξ).trans (mul_le_mul_of_nonneg_right he (sq_nonneg Δ))

end IsFullyLinearOn

/-- A class `M` of surrogate models is fully linear for `f` on `S` with fixed constants
`(e, edot, Lhat)` up to radius `ΔMax` if every `(x, Δ)` with `x ∈ S` and `0 < Δ ≤ ΔMax` admits a
model `m ∈ M` satisfying `IsFullyLinearOn`. -/
def IsFullyLinearClassWith {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (M : Set (EuclideanSpace ℝ (Fin n) → ℝ))
    (S : Set (EuclideanSpace ℝ (Fin n))) (ΔMax : ℝ)
    (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin n))) (e edot Lhat : ℝ) : Prop :=
  0 < e ∧ 0 < edot ∧ 0 < Lhat ∧
    ∀ Δ ∈ Set.Ioc 0 ΔMax, ∀ x ∈ S, ∃ m ∈ M, IsFullyLinearOn f m S x Δ ν e edot Lhat

lemma isFullyLinearClassWith_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (M : Set (EuclideanSpace ℝ (Fin n) → ℝ))
    (S : Set (EuclideanSpace ℝ (Fin n))) (ΔMax : ℝ)
    (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin n))) (e edot Lhat : ℝ) :
    IsFullyLinearClassWith f M S ΔMax ν e edot Lhat ↔
      0 < e ∧ 0 < edot ∧ 0 < Lhat ∧
        ∀ Δ ∈ Set.Ioc 0 ΔMax, ∀ x ∈ S, ∃ m ∈ M, IsFullyLinearOn f m S x Δ ν e edot Lhat :=
  Iff.rfl

/-- Existence of uniform constants `(e, edot, Lhat)` making `M` a fully linear model class for `f`
on `S` up to radius `ΔMax`. -/
def IsFullyLinearClass {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (M : Set (EuclideanSpace ℝ (Fin n) → ℝ))
    (S : Set (EuclideanSpace ℝ (Fin n))) (ΔMax : ℝ)
    (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ e edot Lhat, IsFullyLinearClassWith f M S ΔMax ν e edot Lhat

lemma isFullyLinearClass_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (M : Set (EuclideanSpace ℝ (Fin n) → ℝ))
    (S : Set (EuclideanSpace ℝ (Fin n))) (ΔMax : ℝ)
    (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin n))) :
    IsFullyLinearClass f M S ΔMax ν ↔
      ∃ e edot Lhat, IsFullyLinearClassWith f M S ΔMax ν e edot Lhat := Iff.rfl

/-- A vector-valued model `m : Fin K → E → ℝ` is fully linear for `f` on `B_ν(x; Δ) ∩ S` with
constants `(e, edot, Lhat)` if `0 < e, edot, Lhat` and every component is fully linear. -/
def IsFullyLinearVecOn {n K : ℕ} (f m : Fin K → EuclideanSpace ℝ (Fin n) → ℝ)
    (S : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) (Δ : ℝ)
    (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin n))) (e edot Lhat : ℝ) : Prop :=
  0 < e ∧ 0 < edot ∧ 0 < Lhat ∧
    ∀ l : Fin K, IsFullyLinearOn (f l) (m l) S x Δ ν e edot Lhat

lemma isFullyLinearVecOn_def {n K : ℕ} (f m : Fin K → EuclideanSpace ℝ (Fin n) → ℝ)
    (S : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) (Δ : ℝ)
    (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin n))) (e edot Lhat : ℝ) :
    IsFullyLinearVecOn f m S x Δ ν e edot Lhat ↔
      0 < e ∧ 0 < edot ∧ 0 < Lhat ∧
        ∀ l : Fin K, IsFullyLinearOn (f l) (m l) S x Δ ν e edot Lhat := Iff.rfl

/-- Componentwise fully linear models combine into a vector-valued fully linear model using the
componentwise maxima of the constants. -/
theorem isFullyLinearVecOn_of_components {n K : ℕ} [NeZero K]
    {f m : Fin K → EuclideanSpace ℝ (Fin n) → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)} {Δ : ℝ}
    {ν : Seminorm ℝ (EuclideanSpace ℝ (Fin n))}
    {eVec edotVec LhatVec : Fin K → ℝ}
    (hΔ : 0 ≤ Δ)
    (hcomp : ∀ l : Fin K, IsFullyLinearOn (f l) (m l) S x Δ ν (eVec l) (edotVec l) (LhatVec l)) :
    IsFullyLinearVecOn f m S x Δ ν
      (Finset.univ.sup' Finset.univ_nonempty eVec)
      (Finset.univ.sup' Finset.univ_nonempty edotVec)
      (Finset.univ.sup' Finset.univ_nonempty LhatVec) := by
  have he : 0 < Finset.univ.sup' Finset.univ_nonempty eVec :=
    lt_of_lt_of_le (hcomp 0).e_pos (Finset.le_sup' eVec (Finset.mem_univ 0))
  have hedot : 0 < Finset.univ.sup' Finset.univ_nonempty edotVec :=
    lt_of_lt_of_le (hcomp 0).edot_pos (Finset.le_sup' edotVec (Finset.mem_univ 0))
  have hLhat : 0 < Finset.univ.sup' Finset.univ_nonempty LhatVec :=
    lt_of_lt_of_le (hcomp 0).Lhat_pos (Finset.le_sup' LhatVec (Finset.mem_univ 0))
  refine ⟨he, hedot, hLhat, fun l ↦ (hcomp l).mono_constants hΔ ?_ ?_ ?_⟩
  · exact Finset.le_sup' eVec (Finset.mem_univ l)
  · exact Finset.le_sup' edotVec (Finset.mem_univ l)
  · exact Finset.le_sup' LhatVec (Finset.mem_univ l)

/-- Product of componentwise fully linear model classes is a vector-valued fully linear model
class with componentwise maximum constants. -/
theorem isFullyLinearVecClass_of_components {n K : ℕ} [NeZero K]
    {f : Fin K → EuclideanSpace ℝ (Fin n) → ℝ}
    {M : Fin K → Set (EuclideanSpace ℝ (Fin n) → ℝ)}
    {S : Set (EuclideanSpace ℝ (Fin n))} {ΔMax : ℝ}
    {ν : Seminorm ℝ (EuclideanSpace ℝ (Fin n))}
    {eVec edotVec LhatVec : Fin K → ℝ}
    (hcomp : ∀ l : Fin K,
      IsFullyLinearClassWith (f l) (M l) S ΔMax ν (eVec l) (edotVec l) (LhatVec l)) :
    ∀ Δ ∈ Set.Ioc 0 ΔMax, ∀ x ∈ S,
      ∃ m : Fin K → EuclideanSpace ℝ (Fin n) → ℝ,
        (∀ l : Fin K, m l ∈ M l) ∧
        IsFullyLinearVecOn f m S x Δ ν
          (Finset.univ.sup' Finset.univ_nonempty eVec)
          (Finset.univ.sup' Finset.univ_nonempty edotVec)
          (Finset.univ.sup' Finset.univ_nonempty LhatVec) := by
  intro Δ hΔ x hx
  choose m hm_mem hm_fl using fun l ↦ (hcomp l).2.2.2 Δ hΔ x hx
  exact ⟨m, hm_mem, isFullyLinearVecOn_of_components hΔ.1.le hm_fl⟩

private lemma enlarged_value_bound_on_segment {n : ℕ}
    {f m : EuclideanSpace ℝ (Fin n) → ℝ} {S : Set (EuclideanSpace ℝ (Fin n))}
    {ν : Seminorm ℝ (EuclideanSpace ℝ (Fin n))}
    {x y ξ : EuclideanSpace ℝ (Fin n)} {Δ Δtilde c Lf Lhat e edot : ℝ}
    (hf : IsSmoothLipGradOn f S Lf) (hsub : trustRegionBall ν x Δtilde ⊆ S)
    (hm_diff : Differentiable ℝ m) (hm_lip : LipschitzWith (Real.toNNReal Lhat) (gradient m))
    (hLhat : 0 < Lhat) (hy_ball : y ∈ trustRegionBall ν x Δtilde)
    (hξ_ball : ξ ∈ trustRegionBall ν x Δtilde)
    (hgrad_y : ‖gradient f y - gradient m y‖ ≤ edot * Δ)
    (hval_y : |f y - m y| ≤ e * Δ ^ 2)
    (hξy_norm : ‖ξ - y‖ ≤ c * (Δtilde - Δ))
    (hc_pos : 0 < c) (hΔ_nonneg : 0 ≤ Δ) (hΔ_le : Δ ≤ Δtilde) (hedot_pos : 0 < edot)
    (hc1 : c * (Lf + Lhat) ≤ edot) (hc2 : c * edot / 2 ≤ e) :
    |f ξ - m ξ| ≤ e * Δtilde ^ 2 := by
  let r : ℝ → ℝ := fun t ↦ (f (y + t • (ξ - y)) - m (y + t • (ξ - y))) - (f y - m y)
  let r' : ℝ → ℝ := fun t ↦
    ⟪gradient f (y + t • (ξ - y)) - gradient m (y + t • (ξ - y)), ξ - y⟫_ℝ
  have hconv := convex_trustRegionBall ν x Δtilde
  have hr_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt r (r' t) t := fun t ht ↦ by
    have hpt : y + t • (ξ - y) ∈ S := hsub (segment_mem_of_convex hconv hy_ball hξ_ball ht)
    have hf_d := hasDerivAt_comp_segment (hf.differentiableAt hpt)
    have hm_d := hasDerivAt_comp_segment (hm_diff (y + t • (ξ - y)))
    refine ((hf_d.sub hm_d).sub_const (f y - m y)).congr_deriv ?_
    simp only [r', inner_sub_left]
  let a1 : ℝ := edot * Δ * ‖ξ - y‖
  let a2 : ℝ := (Lf + Lhat) / 2 * ‖ξ - y‖ ^ 2
  let B : ℝ → ℝ := fun t ↦ a1 * t + a2 * t ^ 2
  let B' : ℝ → ℝ := fun t ↦ a1 + (Lf + Lhat) * ‖ξ - y‖ ^ 2 * t
  have hB : ∀ t : ℝ, HasDerivAt B (B' t) t := fun t ↦ by
    have h1 : HasDerivAt (fun τ : ℝ ↦ a1 * τ) a1 t := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul a1
    have h2 : HasDerivAt (fun τ : ℝ ↦ a2 * τ ^ 2) ((Lf + Lhat) * ‖ξ - y‖ ^ 2 * t) t := by
      have hsq : HasDerivAt (fun τ : ℝ ↦ τ ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
      convert hsq.const_mul a2 using 1
      simp only [a2]; ring
    convert h1.add h2 using 1
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖r' t‖ ≤ B' t := fun t ht ↦ by
    have ht_cc : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ico_subset_Icc_self ht
    have hpt_S : y + t • (ξ - y) ∈ S := hsub (segment_mem_of_convex hconv hy_ball hξ_ball ht_cc)
    have hgf := hf.lipschitzOnWith.dist_le_mul (y + t • (ξ - y)) hpt_S y (hsub hy_ball)
    have hgm := hm_lip.dist_le_mul (y + t • (ξ - y)) y
    rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg ht_cc.1, Real.coe_toNNReal Lf hf.L_pos.le] at hgf
    rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg ht_cc.1, Real.coe_toNNReal Lhat hLhat.le] at hgm
    have htri : gradient f (y + t • (ξ - y)) - gradient m (y + t • (ξ - y)) =
        (gradient f (y + t • (ξ - y)) - gradient f y) + (gradient f y - gradient m y) -
          (gradient m (y + t • (ξ - y)) - gradient m y) := by abel
    have hgrad_t : ‖gradient f (y + t • (ξ - y)) - gradient m (y + t • (ξ - y))‖ ≤
        edot * Δ + (Lf + Lhat) * (t * ‖ξ - y‖) := by
      rw [htri]
      have h1 := norm_sub_le ((gradient f (y + t • (ξ - y)) - gradient f y) +
          (gradient f y - gradient m y)) (gradient m (y + t • (ξ - y)) - gradient m y)
      have h2 := norm_add_le (gradient f (y + t • (ξ - y)) - gradient f y)
        (gradient f y - gradient m y)
      linarith
    have hcs : ‖r' t‖ ≤
        ‖gradient f (y + t • (ξ - y)) - gradient m (y + t • (ξ - y))‖ * ‖ξ - y‖ := by
      simpa only [r', Real.norm_eq_abs] using
        abs_real_inner_le_norm (gradient f (y + t • (ξ - y)) - gradient m (y + t • (ξ - y)))
          (ξ - y)
    calc ‖r' t‖ ≤ (edot * Δ + (Lf + Lhat) * (t * ‖ξ - y‖)) * ‖ξ - y‖ :=
          hcs.trans (mul_le_mul_of_nonneg_right hgrad_t (norm_nonneg _))
      _ = B' t := by simp only [B', a1]; ring
  have hr1 := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun t ht ↦ (hr_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hr_deriv t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (by simp [r, B]) hB hbound (Set.right_mem_Icc.mpr zero_le_one)
  have hr1' : |(f ξ - m ξ) - (f y - m y)| ≤
      edot * Δ * ‖ξ - y‖ + (Lf + Lhat) / 2 * ‖ξ - y‖ ^ 2 := by
    simpa only [r, B, a1, a2, one_smul, add_sub_cancel, mul_one, one_pow,
      Real.norm_eq_abs] using hr1
  have hsq_norm : ‖ξ - y‖ ^ 2 ≤ (c * (Δtilde - Δ)) ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (ξ - y), mul_nonneg hc_pos.le (sub_nonneg.mpr hΔ_le)])
      hξy_norm
  have hc_edot : c * edot ≤ 2 * e := by linarith
  have hc2_lip : c ^ 2 * (Lf + Lhat) / 2 ≤ e := by
    have hmul : c ^ 2 * (Lf + Lhat) ≤ c * edot := by
      calc c ^ 2 * (Lf + Lhat) = c * (c * (Lf + Lhat)) := by ring
        _ ≤ c * edot := mul_le_mul_of_nonneg_left hc1 hc_pos.le
    linarith
  calc |f ξ - m ξ| = |((f ξ - m ξ) - (f y - m y)) + (f y - m y)| := by ring_nf
    _ ≤ |(f ξ - m ξ) - (f y - m y)| + |f y - m y| := abs_add_le _ _
    _ ≤ (edot * Δ * ‖ξ - y‖ + (Lf + Lhat) / 2 * ‖ξ - y‖ ^ 2) + e * Δ ^ 2 :=
        add_le_add hr1' hval_y
    _ ≤ (edot * Δ * (c * (Δtilde - Δ)) +
          (Lf + Lhat) / 2 * (c * (Δtilde - Δ)) ^ 2) + e * Δ ^ 2 := by
        gcongr
        linarith [hf.L_pos, hLhat]
    _ = e * Δ ^ 2 + (c * edot) * Δ * (Δtilde - Δ) +
          (c ^ 2 * (Lf + Lhat) / 2) * (Δtilde - Δ) ^ 2 := by ring
    _ ≤ e * Δ ^ 2 + (2 * e) * Δ * (Δtilde - Δ) + e * (Δtilde - Δ) ^ 2 := by gcongr
    _ = e * Δtilde ^ 2 := by ring

/-- Enlarged trust-region lemma for general `c`-equivalent trust-region norms: if `m` is fully
linear on `B_ν(x; Δ)` and `c * (Lf + Lhat) ≤ edot`, `c * edot / 2 ≤ e`, then `m` stays fully
linear on `B_ν(x; Δtilde)` for every `Δtilde ≥ Δ` whose ball lies in `S`. -/
theorem isFullyLinearOn_enlarged {n : ℕ}
    {f m : EuclideanSpace ℝ (Fin n) → ℝ} {S : Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} {Δ Δtilde c Lf e edot Lhat : ℝ}
    {ν : Seminorm ℝ (EuclideanSpace ℝ (Fin n))}
    (hf : IsSmoothLipGradOn f S Lf)
    (hsub : trustRegionBall ν x Δtilde ⊆ S)
    (hν : IsEquivNorm c ν)
    (hΔ : 0 < Δ) (hΔle : Δ ≤ Δtilde)
    (hm : IsFullyLinearOn f m S x Δ ν e edot Lhat)
    (hc1 : c * (Lf + Lhat) ≤ edot) (hc2 : c * edot / 2 ≤ e) :
    IsFullyLinearOn f m S x Δtilde ν e edot Lhat := by
  refine ⟨hm.e_pos, hm.edot_pos, hm.Lhat_pos, hm.differentiable, hm.lipschitzWith, ?_⟩
  intro ξ hξ
  have hξ_ball : ξ ∈ trustRegionBall ν x Δtilde := hξ.1
  by_cases hle : ν (ξ - x) ≤ Δ
  · have hξ_small : ξ ∈ trustRegionBall ν x Δ ∩ S := ⟨hle, hξ.2⟩
    refine ⟨?_, ?_⟩
    · exact (hm.gradient_error_le hξ_small).trans (mul_le_mul_of_nonneg_left hΔle hm.edot_pos.le)
    · have hΔ_sq : Δ ^ 2 ≤ Δtilde ^ 2 := sq_le_sq' (by linarith) hΔle
      exact (hm.value_error_le hξ_small).trans (mul_le_mul_of_nonneg_left hΔ_sq hm.e_pos.le)
  · push Not at hle
    have hνξ_pos : 0 < ν (ξ - x) := lt_trans hΔ hle
    let r : ℝ := Δ / ν (ξ - x)
    have hr_pos : 0 < r := div_pos hΔ hνξ_pos
    have hr_lt_one : r < 1 := (div_lt_one hνξ_pos).mpr hle
    let y : EuclideanSpace ℝ (Fin n) := x + r • (ξ - x)
    have hy_ν : ν (y - x) = Δ := by
      rw [add_sub_cancel_left, map_smul_eq_mul, Real.norm_of_nonneg hr_pos.le]
      exact div_mul_cancel₀ Δ hνξ_pos.ne'
    have hy_small : y ∈ trustRegionBall ν x Δ ∩ S := ⟨hy_ν.le, hsub (hy_ν.le.trans hΔle)⟩
    have hξy_ν : ν (ξ - y) = ν (ξ - x) - Δ := by
      rw [show ξ - y = (1 - r) • (ξ - x) by simp only [y, smul_sub, sub_smul, one_smul]; abel,
        map_smul_eq_mul, Real.norm_of_nonneg (sub_nonneg.mpr hr_lt_one.le)]
      calc (1 - Δ / ν (ξ - x)) * ν (ξ - x)
          = ν (ξ - x) - (Δ / ν (ξ - x)) * ν (ξ - x) := by ring
        _ = ν (ξ - x) - Δ := by rw [div_mul_cancel₀ Δ hνξ_pos.ne']
    have hξy_ν_le : ν (ξ - y) ≤ Δtilde - Δ := by rw [hξy_ν]; exact sub_le_sub_right hξ_ball Δ
    have hξy_norm : ‖ξ - y‖ ≤ c * (Δtilde - Δ) :=
      (hν.norm_le_mul (ξ - y)).trans (mul_le_mul_of_nonneg_left hξy_ν_le hν.pos.le)
    have hgrad_y : ‖gradient f y - gradient m y‖ ≤ edot * Δ := hm.gradient_error_le hy_small
    have hval_y : |f y - m y| ≤ e * Δ ^ 2 := hm.value_error_le hy_small
    refine ⟨?_, ?_⟩
    · have hgf := hf.lipschitzOnWith.dist_le_mul ξ hξ.2 y hy_small.2
      have hgm := hm.lipschitzWith.dist_le_mul ξ y
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal Lf hf.L_pos.le] at hgf
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal Lhat hm.Lhat_pos.le] at hgm
      have htri : gradient f ξ - gradient m ξ =
          (gradient f ξ - gradient f y) + (gradient f y - gradient m y) -
            (gradient m ξ - gradient m y) := by abel
      rw [htri]
      have h1 := norm_sub_le ((gradient f ξ - gradient f y) + (gradient f y - gradient m y))
        (gradient m ξ - gradient m y)
      have h2 := norm_add_le (gradient f ξ - gradient f y) (gradient f y - gradient m y)
      have h3 : (Lf + Lhat) * ‖ξ - y‖ ≤ (Lf + Lhat) * (c * (Δtilde - Δ)) :=
        mul_le_mul_of_nonneg_left hξy_norm (by linarith [hf.L_pos, hm.Lhat_pos])
      have h4 : (c * (Lf + Lhat)) * (Δtilde - Δ) ≤ edot * (Δtilde - Δ) :=
        mul_le_mul_of_nonneg_right hc1 (sub_nonneg.mpr hΔle)
      linarith
    · exact enlarged_value_bound_on_segment hf hsub hm.differentiable hm.lipschitzWith hm.Lhat_pos
        (hy_ν.le.trans hΔle) hξ_ball hgrad_y hval_y hξy_norm hν.pos hΔ.le hΔle hm.edot_pos hc1 hc2

/-- Enlarged trust-region lemma for the Euclidean trust-region norm (`c = 1`), under the repaired
condition `Lf + Lhat ≤ edot` and `edot / 2 ≤ e`. -/
theorem isFullyLinearOn_enlarged_normTwo {n : ℕ}
    {f m : EuclideanSpace ℝ (Fin n) → ℝ} {S : Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} {Δ Δtilde Lf e edot Lhat : ℝ}
    (hf : IsSmoothLipGradOn f S Lf)
    (hsub : trustRegionBall (normTwoSeminorm n) x Δtilde ⊆ S)
    (hΔ : 0 < Δ) (hΔle : Δ ≤ Δtilde)
    (hm : IsFullyLinearOn f m S x Δ (normTwoSeminorm n) e edot Lhat)
    (h1 : Lf + Lhat ≤ edot) (h2 : edot / 2 ≤ e) :
    IsFullyLinearOn f m S x Δtilde (normTwoSeminorm n) e edot Lhat :=
  isFullyLinearOn_enlarged hf hsub (isEquivNorm_normTwoSeminorm n) hΔ hΔle hm
    (by simpa using h1) (by simpa using h2)

/-- Vector-valued enlarged trust-region lemma for `c`-equivalent norms. -/
theorem isFullyLinearVecOn_enlarged {n K : ℕ}
    {f m : Fin K → EuclideanSpace ℝ (Fin n) → ℝ} {S : Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} {Δ Δtilde c Lf e edot Lhat : ℝ}
    {ν : Seminorm ℝ (EuclideanSpace ℝ (Fin n))}
    (hf : IsSmoothLipGradFamilyOn f S Lf)
    (hsub : trustRegionBall ν x Δtilde ⊆ S)
    (hν : IsEquivNorm c ν) (hΔ : 0 < Δ) (hΔle : Δ ≤ Δtilde)
    (hm : IsFullyLinearVecOn f m S x Δ ν e edot Lhat)
    (hc1 : c * (Lf + Lhat) ≤ edot) (hc2 : c * edot / 2 ≤ e) :
    IsFullyLinearVecOn f m S x Δtilde ν e edot Lhat :=
  ⟨hm.1, hm.2.1, hm.2.2.1, fun l ↦
    isFullyLinearOn_enlarged (hf.2 l) hsub hν hΔ hΔle (hm.2.2.2 l) hc1 hc2⟩

private noncomputable def bumpCubic (t : ℝ) : ℝ := t ^ 3 / (1 + t ^ 2)

private noncomputable def bumpCubicDeriv (t : ℝ) : ℝ := (t ^ 4 + 3 * t ^ 2) / (1 + t ^ 2) ^ 2

private lemma hasDerivAt_bumpCubic (t : ℝ) :
    HasDerivAt bumpCubic (bumpCubicDeriv t) t := by
  have hden_ne : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
  have hnum : HasDerivAt (fun s : ℝ ↦ s ^ 3) (3 * t ^ 2) t := by
    simpa using hasDerivAt_pow 3 t
  have hden : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * t) t := by
    simpa using ((hasDerivAt_pow 2 t).const_add (1 : ℝ))
  refine (hnum.div hden hden_ne).congr_deriv ?_
  simp only [bumpCubicDeriv]; field_simp [hden_ne]; ring

private lemma lipschitzWith_bumpCubicDeriv : LipschitzWith 3 bumpCubicDeriv := by
  have hdiff : Differentiable ℝ bumpCubicDeriv := fun t ↦ by
    have hnum : DifferentiableAt ℝ (fun s : ℝ ↦ s ^ 4 + 3 * s ^ 2) t :=
      ((differentiableAt_pow 4).add ((differentiableAt_pow 2).const_mul 3))
    have hden : DifferentiableAt ℝ (fun s : ℝ ↦ (1 + s ^ 2) ^ 2) t :=
      ((differentiableAt_const 1).add (differentiableAt_pow 2)).pow 2
    exact hnum.div hden (by positivity)
  refine lipschitzWith_of_nnNorm_deriv_le hdiff fun t ↦ ?_
  have hden_ne : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
  have hnum : HasDerivAt (fun s : ℝ ↦ s ^ 4 + 3 * s ^ 2) (4 * t ^ 3 + 6 * t) t := by
    have h4 : HasDerivAt (fun s : ℝ ↦ s ^ 4) (4 * t ^ 3) t := by simpa using hasDerivAt_pow 4 t
    have h2 : HasDerivAt (fun s : ℝ ↦ 3 * s ^ 2) (6 * t) t := by
      have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
      convert hsq.const_mul 3 using 1; ring
    exact h4.add h2
  have hden : HasDerivAt (fun s : ℝ ↦ (1 + s ^ 2) ^ 2) (4 * t * (1 + t ^ 2)) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t).const_add (1 : ℝ)
    convert h1.pow 2 using 1; ring
  have hd : HasDerivAt bumpCubicDeriv (2 * t * (3 - t ^ 2) / (1 + t ^ 2) ^ 3) t := by
    refine (hnum.div hden (by positivity)).congr_deriv ?_
    field_simp [hden_ne]; ring
  rw [hd.deriv, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, NNReal.coe_ofNat]
  have h2t : |2 * t| ≤ 1 + t ^ 2 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (t + 1), sq_nonneg (t - 1)]
  have h3t : |3 - t ^ 2| ≤ 3 * (1 + t ^ 2) := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg t]
  have hnum_bd : |2 * t * (3 - t ^ 2)| ≤ 3 * (1 + t ^ 2) ^ 2 := by
    rw [abs_mul]
    calc |2 * t| * |3 - t ^ 2| ≤ (1 + t ^ 2) * (3 * (1 + t ^ 2)) := by gcongr
      _ = 3 * (1 + t ^ 2) ^ 2 := by ring
  rw [abs_div, abs_of_pos (by positivity : 0 < (1 + t ^ 2) ^ 3)]
  rw [div_le_iff₀ (by positivity)]
  calc |2 * t * (3 - t ^ 2)| ≤ 3 * (1 + t ^ 2) ^ 2 := hnum_bd
    _ ≤ 3 * (1 + t ^ 2) ^ 3 := by
        gcongr
        · linarith [sq_nonneg t]
        · norm_num

/-- Counterexample demonstrating that the literal condition `Lf + Lhat ≤ e` and `edot / 2 ≤ e`
(without `Lf + Lhat ≤ edot`) does not imply full linearity on an enlarged Euclidean trust-region
ball: on `ℝ¹`, `f(x) = bumpCubic(x₀)` and `m(x) = -bumpCubic(x₀)` satisfy `IsSmoothLipGradOn`
with `Lf = 3` on `S = B₂(0; 1)` and `IsFullyLinearOn` on `B₂(0; 1/10)` with `(e, edot, Lhat) =
(10, 1, 3)` (so `Lf + Lhat = 6 ≤ 10 = e` and `edot / 2 = 1 / 2 ≤ 10 = e`), yet fail the gradient
bound on `B₂(0; 1)`. -/
theorem isFullyLinearOn_enlarged_counterexample :
    ∃ (f m : EuclideanSpace ℝ (Fin 1) → ℝ) (S : Set (EuclideanSpace ℝ (Fin 1))),
      let ν := normTwoSeminorm 1
      let x : EuclideanSpace ℝ (Fin 1) := 0
      let Δ : ℝ := 1 / 10
      let Δtilde : ℝ := 1
      let e : ℝ := 10
      let edot : ℝ := 1
      let Lf : ℝ := 3
      let Lhat : ℝ := 3
      IsSmoothLipGradOn f S Lf ∧
        trustRegionBall ν x Δtilde ⊆ S ∧
        0 < Δ ∧ Δ ≤ Δtilde ∧
        IsFullyLinearOn f m S x Δ ν e edot Lhat ∧
        Lf + Lhat ≤ e ∧ edot / 2 ≤ e ∧
        ¬ IsFullyLinearOn f m S x Δtilde ν e edot Lhat := by
  let coord : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0 |>.comp
      (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).toContinuousLinearMap
  have hcoord : ∀ v : EuclideanSpace ℝ (Fin 1), coord v = v 0 := fun _ ↦ rfl
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun v ↦ bumpCubic (v 0)
  let m : EuclideanSpace ℝ (Fin 1) → ℝ := fun v ↦ -bumpCubic (v 0)
  let S : Set (EuclideanSpace ℝ (Fin 1)) := trustRegionBall (normTwoSeminorm 1) 0 1
  have hsingle_norm : ‖(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))‖ = 1 := by
    simp [PiLp.norm_single]
  have hcoord_le : ∀ v w : EuclideanSpace ℝ (Fin 1), |v 0 - w 0| ≤ ‖v - w‖ := fun v w ↦ by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (v - w) 0
  have hgrad_f : ∀ v : EuclideanSpace ℝ (Fin 1),
      gradient f v = bumpCubicDeriv (v 0) • EuclideanSpace.single 0 1 := fun v ↦ by
    have hf_eq : f = bumpCubic ∘ coord := rfl
    have hfd : HasFDerivAt f (bumpCubicDeriv (v 0) • coord) v := by
      rw [hf_eq]
      exact (hasDerivAt_bumpCubic (v 0)).comp_hasFDerivAt v coord.hasFDerivAt
    refine (hasGradientAt_iff_hasFDerivAt.mpr ?_).gradient
    convert hfd using 1
    ext w
    simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left, hcoord]
  have hgrad_m : ∀ v : EuclideanSpace ℝ (Fin 1),
      gradient m v = (-bumpCubicDeriv (v 0)) • EuclideanSpace.single 0 1 := fun v ↦ by
    have hm_eq : m = fun u ↦ -f u := rfl
    have hfd : HasFDerivAt m (-(bumpCubicDeriv (v 0) • coord)) v := by
      have hf_eq : f = bumpCubic ∘ coord := rfl
      exact ((hasDerivAt_bumpCubic (v 0)).comp_hasFDerivAt v coord.hasFDerivAt).neg
    refine (hasGradientAt_iff_hasFDerivAt.mpr ?_).gradient
    convert hfd using 1
    ext w
    simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left, hcoord]
  have hf_lip : LipschitzWith (Real.toNNReal 3) (gradient f) := by
    refine LipschitzWith.of_dist_le_mul fun v w ↦ ?_
    rw [dist_eq_norm, hgrad_f v, hgrad_f w, ← sub_smul, norm_smul, hsingle_norm, mul_one,
      Real.norm_eq_abs]
    have hl := lipschitzWith_bumpCubicDeriv.dist_le_mul (v 0) (w 0)
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_ofNat] at hl
    calc |bumpCubicDeriv (v 0) - bumpCubicDeriv (w 0)| ≤ 3 * |v 0 - w 0| := hl
      _ ≤ (Real.toNNReal 3 : ℝ) * dist v w := by
          rw [Real.coe_toNNReal 3 (by norm_num), dist_eq_norm]; gcongr; exact hcoord_le v w
  have hm_lip : LipschitzWith (Real.toNNReal 3) (gradient m) := by
    refine LipschitzWith.of_dist_le_mul fun v w ↦ ?_
    rw [dist_eq_norm, hgrad_m v, hgrad_m w, ← sub_smul, norm_smul, hsingle_norm, mul_one,
      Real.norm_eq_abs, show -bumpCubicDeriv (v 0) - -bumpCubicDeriv (w 0) =
        -(bumpCubicDeriv (v 0) - bumpCubicDeriv (w 0)) by ring, abs_neg]
    have hl := lipschitzWith_bumpCubicDeriv.dist_le_mul (v 0) (w 0)
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_ofNat] at hl
    calc |bumpCubicDeriv (v 0) - bumpCubicDeriv (w 0)| ≤ 3 * |v 0 - w 0| := hl
      _ ≤ (Real.toNNReal 3 : ℝ) * dist v w := by
          rw [Real.coe_toNNReal 3 (by norm_num), dist_eq_norm]; gcongr; exact hcoord_le v w
  have hf_C2 : ContDiff ℝ 2 f := by
    have hf_eq : f = fun v ↦ (coord v) ^ 3 / (1 + (coord v) ^ 2) := rfl
    rw [hf_eq]
    exact ((coord.contDiff.pow 3).div (contDiff_const.add (coord.contDiff.pow 2))
      (fun _ ↦ by positivity))
  have hf_smooth : IsSmoothLipGradOn f S 3 :=
    ⟨by norm_num, Set.univ, isOpen_univ, Set.subset_univ _,
      hf_C2.contDiffOn, hf_lip.lipschitzOnWith⟩
  have hm_diff : Differentiable ℝ m := (hf_C2.differentiable (by norm_num)).neg
  have hm_small : IsFullyLinearOn f m S 0 (1 / 10) (normTwoSeminorm 1) 10 1 3 := by
    refine ⟨by norm_num, by norm_num, by norm_num, hm_diff, hm_lip, fun ξ hξ ↦ ?_⟩
    have hξ0 : |ξ 0| ≤ 1 / 10 := by
      have hξ_norm : ‖ξ‖ ≤ 1 / 10 := by simpa [normTwoSeminorm_apply] using hξ.1
      simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le ξ 0).trans hξ_norm
    have hsq : (ξ 0) ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := by nlinarith [abs_le.mp hξ0]
    refine ⟨?_, ?_⟩
    · rw [hgrad_f ξ, hgrad_m ξ, ← sub_smul, norm_smul, hsingle_norm, mul_one,
        sub_neg_eq_add, ← two_smul ℝ, norm_smul, Real.norm_of_nonneg (by norm_num),
        Real.norm_of_nonneg (by unfold bumpCubicDeriv; positivity)]
      have hnum : (ξ 0) ^ 4 + 3 * (ξ 0) ^ 2 ≤ (1 / 10 : ℝ) ^ 4 + 3 * (1 / 10 : ℝ) ^ 2 := by
        have h4 : (ξ 0) ^ 4 ≤ (1 / 10 : ℝ) ^ 4 := by nlinarith [sq_nonneg (ξ 0)]
        linarith
      have hden : (1 : ℝ) ≤ (1 + (ξ 0) ^ 2) ^ 2 := by nlinarith [sq_nonneg (ξ 0)]
      have hdiv : bumpCubicDeriv (ξ 0) ≤ (ξ 0) ^ 4 + 3 * (ξ 0) ^ 2 :=
        div_le_self (by positivity) hden
      linarith
    · simp only [f, m, bumpCubic, sub_neg_eq_add]
      have hcub : |(ξ 0) ^ 3| ≤ (1 / 10 : ℝ) ^ 3 := by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hξ0 3
      have hden : (1 : ℝ) ≤ 1 + (ξ 0) ^ 2 := by linarith [sq_nonneg (ξ 0)]
      calc |(ξ 0) ^ 3 / (1 + (ξ 0) ^ 2) + (ξ 0) ^ 3 / (1 + (ξ 0) ^ 2)|
          = 2 * |(ξ 0) ^ 3| / (1 + (ξ 0) ^ 2) := by
            rw [← two_mul, abs_mul, abs_div, abs_of_pos (by norm_num),
              abs_of_pos (by positivity : 0 < 1 + (ξ 0) ^ 2)]; ring
        _ ≤ 2 * |(ξ 0) ^ 3| := div_le_self (by positivity) hden
        _ ≤ 2 * (1 / 10 : ℝ) ^ 3 := by gcongr
        _ ≤ 10 * (1 / 10 : ℝ) ^ 2 := by norm_num
  have hm_not_large : ¬ IsFullyLinearOn f m S 0 1 (normTwoSeminorm 1) 10 1 3 := by
    intro h
    let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    have he0_ball : e0 ∈ trustRegionBall (normTwoSeminorm 1) 0 1 ∩ S :=
      ⟨by simp [normTwoSeminorm_apply, e0, hsingle_norm],
        by simp [S, normTwoSeminorm_apply, e0, hsingle_norm]⟩
    have herr := h.gradient_error_le he0_ball
    have he0_0 : e0 0 = 1 := by simp [e0]
    rw [hgrad_f e0, hgrad_m e0, ← sub_smul, norm_smul, hsingle_norm, mul_one,
      sub_neg_eq_add, he0_0] at herr
    norm_num [bumpCubicDeriv] at herr
  exact ⟨f, m, S, hf_smooth, Subset.rfl, by norm_num, by norm_num, hm_small,
    by norm_num, by norm_num, hm_not_large⟩

/-- A model `m` interpolates `f` at `x` when `m x = f x`. -/
def IsInterpolatingAt {n : ℕ} (f m : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Prop := m x = f x

lemma isInterpolatingAt_def {n : ℕ} (f m : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : IsInterpolatingAt f m x ↔ m x = f x := Iff.rfl

/-- A vector-valued model `m` interpolates `f` at `x` when every component satisfies
`m l x = f l x`. -/
def IsInterpolatingVecAt {n K : ℕ} (f m : Fin K → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Prop := ∀ l : Fin K, IsInterpolatingAt (f l) (m l) x

lemma isInterpolatingVecAt_def {n K : ℕ} (f m : Fin K → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    IsInterpolatingVecAt f m x ↔ ∀ l : Fin K, m l x = f l x := Iff.rfl

/-- Repaired global constant condition for the enlarged trust-region lemma with `c`-equivalent
trust-region norms: `c * (L + Lhat) ≤ edot` and `c * edot / 2 ≤ e`. -/
def IsEnlargedConstants (c L Lhat e edot : ℝ) : Prop :=
  c * (L + Lhat) ≤ edot ∧ c * edot / 2 ≤ e

lemma isEnlargedConstants_def (c L Lhat e edot : ℝ) :
    IsEnlargedConstants c L Lhat e edot ↔ c * (L + Lhat) ≤ edot ∧ c * edot / 2 ≤ e := Iff.rfl

/-- Assumption bundling fully linear, interpolating vector surrogate sequences for objectives `f`,
inequality constraints `g`, and equality constraints `h` with enlarged-trust-region constants. -/
def IsFullyLinearProblemModels {n K P M : ℕ}
    (f : Fin K → EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin P → EuclideanSpace ℝ (Fin n) → ℝ)
    (h : Fin M → EuclideanSpace ℝ (Fin n) → ℝ)
    (mf : ℕ → Fin K → EuclideanSpace ℝ (Fin n) → ℝ)
    (mg : ℕ → Fin P → EuclideanSpace ℝ (Fin n) → ℝ)
    (mh : ℕ → Fin M → EuclideanSpace ℝ (Fin n) → ℝ)
    (S : Set (EuclideanSpace ℝ (Fin n)))
    (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) (ΔSeq : ℕ → ℝ)
    (νSeq : ℕ → Seminorm ℝ (EuclideanSpace ℝ (Fin n)))
    (c Lf Lg Lh ef edotF LhatF eg edotG LhatG eh edotH LhatH : ℝ) : Prop :=
  IsEnlargedConstants c Lf LhatF ef edotF ∧
    IsEnlargedConstants c Lg LhatG eg edotG ∧
    IsEnlargedConstants c Lh LhatH eh edotH ∧
    ∀ k : ℕ,
      IsFullyLinearVecOn f (mf k) S (xSeq k) (ΔSeq k) (νSeq k) ef edotF LhatF ∧
      IsFullyLinearVecOn g (mg k) S (xSeq k) (ΔSeq k) (νSeq k) eg edotG LhatG ∧
      IsFullyLinearVecOn h (mh k) S (xSeq k) (ΔSeq k) (νSeq k) eh edotH LhatH ∧
      IsInterpolatingVecAt f (mf k) (xSeq k) ∧
      IsInterpolatingVecAt g (mg k) (xSeq k) ∧
      IsInterpolatingVecAt h (mh k) (xSeq k)

lemma isFullyLinearProblemModels_def {n K P M : ℕ}
    (f : Fin K → EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin P → EuclideanSpace ℝ (Fin n) → ℝ)
    (h : Fin M → EuclideanSpace ℝ (Fin n) → ℝ)
    (mf : ℕ → Fin K → EuclideanSpace ℝ (Fin n) → ℝ)
    (mg : ℕ → Fin P → EuclideanSpace ℝ (Fin n) → ℝ)
    (mh : ℕ → Fin M → EuclideanSpace ℝ (Fin n) → ℝ)
    (S : Set (EuclideanSpace ℝ (Fin n)))
    (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) (ΔSeq : ℕ → ℝ)
    (νSeq : ℕ → Seminorm ℝ (EuclideanSpace ℝ (Fin n)))
    (c Lf Lg Lh ef edotF LhatF eg edotG LhatG eh edotH LhatH : ℝ) :
    IsFullyLinearProblemModels f g h mf mg mh S xSeq ΔSeq νSeq
        c Lf Lg Lh ef edotF LhatF eg edotG LhatG eh edotH LhatH ↔
      IsEnlargedConstants c Lf LhatF ef edotF ∧
        IsEnlargedConstants c Lg LhatG eg edotG ∧
        IsEnlargedConstants c Lh LhatH eh edotH ∧
        ∀ k : ℕ,
          IsFullyLinearVecOn f (mf k) S (xSeq k) (ΔSeq k) (νSeq k) ef edotF LhatF ∧
          IsFullyLinearVecOn g (mg k) S (xSeq k) (ΔSeq k) (νSeq k) eg edotG LhatG ∧
          IsFullyLinearVecOn h (mh k) S (xSeq k) (ΔSeq k) (νSeq k) eh edotH LhatH ∧
          IsInterpolatingVecAt f (mf k) (xSeq k) ∧
          IsInterpolatingVecAt g (mg k) (xSeq k) ∧
          IsInterpolatingVecAt h (mh k) (xSeq k) := Iff.rfl

/-- Under the covering, smoothness, norm-equivalence, and global constant assumptions, the models
of `IsFullyLinearProblemModels` remain fully linear on the enlarged preliminary trust-region balls
`B_{ν_k}(x_k; ΔBar_k)`. -/
theorem IsFullyLinearProblemModels.enlarged {n K P M : ℕ}
    {f : Fin K → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin P → EuclideanSpace ℝ (Fin n) → ℝ}
    {h : Fin M → EuclideanSpace ℝ (Fin n) → ℝ}
    {mf : ℕ → Fin K → EuclideanSpace ℝ (Fin n) → ℝ}
    {mg : ℕ → Fin P → EuclideanSpace ℝ (Fin n) → ℝ}
    {mh : ℕ → Fin M → EuclideanSpace ℝ (Fin n) → ℝ}
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} {ΔSeq ΔBarSeq : ℕ → ℝ} {ΔMax : ℝ}
    {νTr νProb : ℕ → Seminorm ℝ (EuclideanSpace ℝ (Fin n))}
    {c Lf Lg Lh ef edotF LhatF eg edotG LhatG eh edotH LhatH : ℝ}
    (hcov : HasCoveringRadii ΔMax ΔSeq ΔBarSeq)
    (hsmooth : IsProblemSmoothOn f g h (coveringSet xSeq νTr ΔBarSeq) Lf Lg Lh)
    (hnorms : IsUniformlyEquivNorms c νTr νProb)
    (hmodels : IsFullyLinearProblemModels f g h mf mg mh (coveringSet xSeq νTr ΔBarSeq)
      xSeq ΔSeq νTr c Lf Lg Lh ef edotF LhatF eg edotG LhatG eh edotH LhatH)
    (k : ℕ) :
    let S := coveringSet xSeq νTr ΔBarSeq
    IsFullyLinearVecOn f (mf k) S (xSeq k) (ΔBarSeq k) (νTr k) ef edotF LhatF ∧
      IsFullyLinearVecOn g (mg k) S (xSeq k) (ΔBarSeq k) (νTr k) eg edotG LhatG ∧
      IsFullyLinearVecOn h (mh k) S (xSeq k) (ΔBarSeq k) (νTr k) eh edotH LhatH := by
  have hsub : trustRegionBall (νTr k) (xSeq k) (ΔBarSeq k) ⊆ coveringSet xSeq νTr ΔBarSeq :=
    Set.subset_iUnion (fun j ↦ trustRegionBall (νTr j) (xSeq j) (ΔBarSeq j)) k
  rcases hmodels with ⟨hcf, hcg, hch, hk⟩
  rcases hk k with ⟨hmf, hmg, hmh, _⟩
  refine ⟨⟨hmf.1, hmf.2.1, hmf.2.2.1, fun l ↦ ?_⟩,
    ⟨hmg.1, hmg.2.1, hmg.2.2.1, fun l ↦ ?_⟩,
    ⟨hmh.1, hmh.2.1, hmh.2.2.1, fun l ↦ ?_⟩⟩
  · exact isFullyLinearOn_enlarged (hsmooth.1.2 l) hsub (hnorms.tr k)
      (hcov.Δ_pos k) (hcov.Δ_le_ΔBar k) (hmf.2.2.2 l) hcf.1 hcf.2
  · exact isFullyLinearOn_enlarged (hsmooth.2.1.2 l) hsub (hnorms.tr k)
      (hcov.Δ_pos k) (hcov.Δ_le_ΔBar k) (hmg.2.2.2 l) hcg.1 hcg.2
  · exact isFullyLinearOn_enlarged (hsmooth.2.2.2 l) hsub (hnorms.tr k)
      (hcov.Δ_pos k) (hcov.Δ_le_ΔBar k) (hmh.2.2.2 l) hch.1 hch.2

end FullyLinearModels

section ScalarizationAndWitness

/-- Componentwise uniform approximation `|f_l(ξ) - m_l(ξ)| ≤ C` transfers directly to the maximum
scalarization `|Φ[f](ξ) - Φ[m](ξ)| ≤ C`. -/
theorem abs_maxScalar_sub_maxScalar_le {n K : ℕ} [NeZero K]
    {f m : Fin K → EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n)} {C : ℝ}
    (h : ∀ l : Fin K, |f l ξ - m l ξ| ≤ C) :
    |maxScalar f ξ - maxScalar m ξ| ≤ C := by
  have h1 : maxScalar f ξ ≤ maxScalar m ξ + C := maxScalar_le_iff.mpr fun l ↦ by
    linarith [(abs_sub_le_iff.mp (h l)).1, le_maxScalar m ξ l]
  have h2 : maxScalar m ξ ≤ maxScalar f ξ + C := maxScalar_le_iff.mpr fun l ↦ by
    linarith [(abs_sub_le_iff.mp (h l)).2, le_maxScalar f ξ l]
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Scalarization error bound for a fully linear vector objective model:
`|Φ[f](ξ) - Φ[m](ξ)| ≤ ef * Δ ^ 2` for all `ξ ∈ B_ν(x; Δ) ∩ S`. -/
theorem abs_maxScalar_sub_le {n K : ℕ} [NeZero K]
    {f m : Fin K → EuclideanSpace ℝ (Fin n) → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin n))} {x ξ : EuclideanSpace ℝ (Fin n)}
    {Δ ef edotF LhatF : ℝ} {ν : Seminorm ℝ (EuclideanSpace ℝ (Fin n))}
    (hm : IsFullyLinearVecOn f m S x Δ ν ef edotF LhatF)
    (hξ : ξ ∈ trustRegionBall ν x Δ ∩ S) :
    |maxScalar f ξ - maxScalar m ξ| ≤ ef * Δ ^ 2 :=
  abs_maxScalar_sub_maxScalar_le fun l ↦ (hm.2.2.2 l).value_error_le hξ

/-- Interpolating vector models preserve the maximum scalarization value at the center `x`. -/
theorem maxScalar_eq_of_interpolating {n K : ℕ} [NeZero K]
    {f m : Fin K → EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (h : IsInterpolatingVecAt f m x) : maxScalar m x = maxScalar f x := by
  simp only [maxScalar_def]; congr 1; ext l; exact h l

private lemma hasGradientAt_affine {n : ℕ} (u x0 z : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    HasGradientAt (fun w : EuclideanSpace ℝ (Fin n) ↦ ⟪u, w - x0⟫_ℝ + r) u z := by
  have h1 := ((hasFDerivAt_const u z).inner ℝ ((hasFDerivAt_id z).sub_const x0)).add
    (hasFDerivAt_const r z)
  rw [hasGradientAt_iff_hasFDerivAt]
  refine h1.congr_fderiv ?_
  ext w
  simp [fderivInnerCLM_apply, InnerProductSpace.toDual_apply_apply]

private lemma isSmoothLipGradOn_half_norm_sq {n : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin n))) (a : EuclideanSpace ℝ (Fin n)) :
    IsSmoothLipGradOn (fun z : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖z - a‖ ^ 2) S 1 := by
  have hgrad : ∀ v : EuclideanSpace ℝ (Fin n),
      HasGradientAt (fun z : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖z - a‖ ^ 2)
        (v - a) v := fun v ↦ by
    have hfn : (fun z : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖z - a‖ ^ 2) =
        fun z ↦ (1 / 2 : ℝ) * ⟪z - a, z - a⟫_ℝ := by ext z; rw [real_inner_self_eq_norm_sq]
    rw [hfn, hasGradientAt_iff_hasFDerivAt]
    have hsub : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ z - a)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) v := (hasFDerivAt_id v).sub_const a
    refine ((hsub.inner ℝ hsub).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
    ext w
    rw [smul_apply, smul_eq_mul, ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.prod_apply, fderivInnerCLM_apply, ContinuousLinearMap.id_apply,
      InnerProductSpace.toDual_apply_apply, real_inner_comm w (v - a)]
    ring
  refine ⟨by norm_num, Set.univ, isOpen_univ, Set.subset_univ _, ?_, ?_⟩
  · have hfn : (fun z : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖z - a‖ ^ 2) =
        fun z ↦ (1 / 2 : ℝ) * ⟪z - a, z - a⟫_ℝ := by ext z; rw [real_inner_self_eq_norm_sq]
    rw [hfn]
    exact (contDiff_const.mul ((contDiff_id.sub contDiff_const).inner ℝ
      (contDiff_id.sub contDiff_const))).contDiffOn
  · have hgrad_eq : gradient (fun z : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖z - a‖ ^ 2) =
        fun z ↦ z - a := funext fun z ↦ (hgrad z).gradient
    rw [hgrad_eq]
    exact (LipschitzWith.of_dist_le_mul fun u w ↦ by simp [dist_eq_norm]).lipschitzOnWith

private lemma isSmoothLipGradOn_affine {n : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    IsSmoothLipGradOn (fun z : EuclideanSpace ℝ (Fin n) ↦ ⟪u, z⟫_ℝ - r) S 1 := by
  refine ⟨by norm_num, Set.univ, isOpen_univ, Set.subset_univ _, ?_, ?_⟩
  · exact ((contDiff_const.inner ℝ contDiff_id).sub contDiff_const).contDiffOn
  · have hgrad_eq : gradient (fun z : EuclideanSpace ℝ (Fin n) ↦ ⟪u, z⟫_ℝ - r) = fun _ ↦ u := by
      funext z
      have hfn : (fun w : EuclideanSpace ℝ (Fin n) ↦ ⟪u, w⟫_ℝ - r) =
          fun w ↦ ⟪u, w - 0⟫_ℝ + (-r) := by ext w; simp [sub_eq_add_neg]
      rw [hfn]; exact (hasGradientAt_affine u 0 z (-r)).gradient
    rw [hgrad_eq]
    exact ((LipschitzWith.const u).weaken (by norm_num)).lipschitzOnWith

private lemma isFullyLinearOn_linTaylor {n : ℕ} {c Δ : ℝ}
    {ν : Seminorm ℝ (EuclideanSpace ℝ (Fin n))} {S : Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hν : IsEquivNorm c ν) (hΔ : 0 < Δ) (hsub : trustRegionBall ν x Δ ⊆ S)
    (hφ : IsSmoothLipGradOn φ S 1) :
    let m : EuclideanSpace ℝ (Fin n) → ℝ := fun ξ ↦ φ x + ⟪gradient φ x, ξ - x⟫_ℝ
    IsFullyLinearOn φ m S x Δ ν (max 1 (c ^ 2 / 2)) (c * 1) 1 ∧
      IsInterpolatingAt φ m x := by
  intro m
  have hm_fn : m = fun w ↦ ⟪gradient φ x, w - x⟫_ℝ + φ x := by ext w; simp [m, add_comm]
  have hgrad_m : ∀ ξ, gradient m ξ = gradient φ x := fun ξ ↦ by
    rw [hm_fn]; exact (hasGradientAt_affine (gradient φ x) x ξ (φ x)).gradient
  have hdiff_m : Differentiable ℝ m := fun ξ ↦ by
    rw [hm_fn]; exact (hasGradientAt_affine (gradient φ x) x ξ (φ x)).differentiableAt
  have hlip_m : LipschitzWith (Real.toNNReal 1) (gradient m) := by
    rw [show gradient m = fun _ ↦ gradient φ x from funext hgrad_m]
    exact (LipschitzWith.const _).weaken (by norm_num)
  have hx_S : x ∈ S := hsub (self_mem_trustRegionBall ν x hΔ.le)
  have hfl : IsFullyLinearOn φ m S x Δ ν (max 1 (c ^ 2 / 2)) (c * 1) 1 := by
    refine ⟨by positivity, by linarith [hν.pos], by norm_num, hdiff_m, hlip_m, fun ξ hξ ↦ ?_⟩
    have hξ_norm : ‖ξ - x‖ ≤ c * Δ :=
      (hν.norm_le_mul (ξ - x)).trans (mul_le_mul_of_nonneg_left hξ.1 hν.pos.le)
    refine ⟨?_, ?_⟩
    · rw [hgrad_m ξ]
      have hl := hφ.lipschitzOnWith.dist_le_mul ξ hξ.2 x hx_S
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal 1 (by norm_num), one_mul] at hl
      exact hl.trans (hξ_norm.trans (by nlinarith [hν.pos, hΔ]))
    · have htay := (hφ.mono hsub).abs_sub_sub_inner_gradient_le
        (convex_trustRegionBall ν x Δ) (self_mem_trustRegionBall ν x hΔ.le) hξ.1
      have hsq : ‖ξ - x‖ ^ 2 ≤ (c * Δ) ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (ξ - x), hν.pos, hΔ]) hξ_norm
      have hrhs : (1 / 2 : ℝ) * ‖ξ - x‖ ^ 2 ≤ max 1 (c ^ 2 / 2) * Δ ^ 2 := by
        calc (1 / 2 : ℝ) * ‖ξ - x‖ ^ 2
            ≤ (1 / 2 : ℝ) * (c * Δ) ^ 2 := by gcongr
          _ = (c ^ 2 / 2) * Δ ^ 2 := by ring
          _ ≤ max 1 (c ^ 2 / 2) * Δ ^ 2 := by gcongr; exact le_max_right _ _
      simpa only [m, sub_sub] using htay.trans hrhs
  exact ⟨hfl, by simp [IsInterpolatingAt, m]⟩

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` with `K = 2` quadratic objectives, `P = 1`
linear inequality constraint, `M = 1` linear equality constraint, `ℓ_∞` trust-region norm
(`c = √2`), Taylor-linearized models, and enlarged constants satisfying `HasCoveringRadii`,
`IsProblemSmoothOn`, `IsUniformlyEquivNorms`, and `IsFullyLinearProblemModels`. -/
theorem exists_fullyLinearProblemModels_witness :
    ∃ (f : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (g : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (h : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (mf : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (mg : ℕ → Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (mh : ℕ → Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (xSeq : ℕ → EuclideanSpace ℝ (Fin 2)) (ΔSeq ΔBarSeq : ℕ → ℝ) (ΔMax : ℝ)
      (νTr νProb : ℕ → Seminorm ℝ (EuclideanSpace ℝ (Fin 2)))
      (c Lf Lg Lh ef edotF LhatF eg edotG LhatG eh edotH LhatH : ℝ),
      HasCoveringRadii ΔMax ΔSeq ΔBarSeq ∧
        IsProblemSmoothOn f g h (coveringSet xSeq νTr ΔBarSeq) Lf Lg Lh ∧
        IsUniformlyEquivNorms c νTr νProb ∧
        IsFullyLinearProblemModels f g h mf mg mh (coveringSet xSeq νTr ΔBarSeq)
          xSeq ΔSeq νTr c Lf Lg Lh ef edotF LhatF eg edotG LhatG eh edotH LhatH := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let f : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ :=
    ![fun v ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2, fun v ↦ (1 / 2 : ℝ) * ‖v - e0‖ ^ 2]
  let g : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ := ![fun v ↦ ⟪e0, v⟫_ℝ - 1]
  let h : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ := ![fun v ↦ ⟪e1, v⟫_ℝ - 0]
  let linTaylor : (EuclideanSpace ℝ (Fin 2) → ℝ) → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) → ℝ := fun φ x ξ ↦ φ x + ⟪gradient φ x, ξ - x⟫_ℝ
  let xSeq : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  let ΔSeq : ℕ → ℝ := fun _ ↦ 1 / 2
  let ΔBarSeq : ℕ → ℝ := fun _ ↦ 1
  let νTr : ℕ → Seminorm ℝ (EuclideanSpace ℝ (Fin 2)) := fun _ ↦ normInfSeminorm 2
  let νProb : ℕ → Seminorm ℝ (EuclideanSpace ℝ (Fin 2)) := fun _ ↦ normTwoSeminorm 2
  let S := coveringSet xSeq νTr ΔBarSeq
  have hcov : HasCoveringRadii 2 ΔSeq ΔBarSeq :=
    ⟨by norm_num, fun _ ↦ ⟨by norm_num, by norm_num, by norm_num⟩⟩
  have hc_inf : IsEquivNorm (Real.sqrt 2) (normInfSeminorm 2) :=
    isEquivNorm_normInfSeminorm_of_pos (by norm_num)
  have hnorms : IsUniformlyEquivNorms (Real.sqrt 2) νTr νProb :=
    ⟨hc_inf.one_le, fun _ ↦ ⟨hc_inf, (isEquivNorm_normTwoSeminorm 2).mono hc_inf.one_le⟩⟩
  have hsmooth : IsProblemSmoothOn f g h S 1 1 1 := by
    have hf0 : f 0 = fun v ↦ (1 / 2 : ℝ) * ‖v - 0‖ ^ 2 := by ext v; simp [f]
    have hf1 : f 1 = fun v ↦ (1 / 2 : ℝ) * ‖v - e0‖ ^ 2 := by ext v; simp [f]
    have hg0 : g 0 = fun v ↦ ⟪e0, v⟫_ℝ - 1 := by ext v; simp [g]
    have hh0 : h 0 = fun v ↦ ⟪e1, v⟫_ℝ - 0 := by ext v; simp [h]
    refine ⟨⟨by norm_num, fun l ↦ ?_⟩, ⟨by norm_num, fun l ↦ ?_⟩, ⟨by norm_num, fun l ↦ ?_⟩⟩
    · fin_cases l
      · exact hf0 ▸ isSmoothLipGradOn_half_norm_sq S 0
      · exact hf1 ▸ isSmoothLipGradOn_half_norm_sq S e0
    · fin_cases l; exact hg0 ▸ isSmoothLipGradOn_affine S e0 1
    · fin_cases l; exact hh0 ▸ isSmoothLipGradOn_affine S e1 0
  have hfl : ∀ φ : EuclideanSpace ℝ (Fin 2) → ℝ, IsSmoothLipGradOn φ S 1 → ∀ k : ℕ,
      IsFullyLinearOn φ (linTaylor φ (xSeq k)) S (xSeq k) (ΔSeq k) (νTr k)
        2 (2 * Real.sqrt 2) 1 ∧ IsInterpolatingAt φ (linTaylor φ (xSeq k)) (xSeq k) := by
    intro φ hφ k
    have hbase := isFullyLinearOn_linTaylor hc_inf (hcov.Δ_pos k)
      (trustRegionBall_subset_coveringSet xSeq νTr ΔSeq ΔBarSeq hcov k) hφ
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have he_le : max 1 ((Real.sqrt 2) ^ 2 / 2) ≤ 2 := by rw [hsq2]; norm_num
    have hed_le : Real.sqrt 2 * 1 ≤ 2 * Real.sqrt 2 := by linarith [hc_inf.pos]
    exact ⟨hbase.1.mono_constants (hcov.Δ_pos k).le he_le hed_le le_rfl, hbase.2⟩
  have hconst : IsEnlargedConstants (Real.sqrt 2) 1 1 2 (2 * Real.sqrt 2) := by
    refine ⟨le_of_eq (by ring), le_of_eq ?_⟩
    calc Real.sqrt 2 * (2 * Real.sqrt 2) / 2 = (Real.sqrt 2) ^ 2 := by ring
      _ = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨f, g, h, (fun k l ↦ linTaylor (f l) (xSeq k)),
    (fun k l ↦ linTaylor (g l) (xSeq k)), (fun k l ↦ linTaylor (h l) (xSeq k)),
    xSeq, ΔSeq, ΔBarSeq, 2, νTr, νProb,
    Real.sqrt 2, 1, 1, 1, 2, 2 * Real.sqrt 2, 1, 2, 2 * Real.sqrt 2, 1, 2, 2 * Real.sqrt 2, 1,
    hcov, hsmooth, hnorms, hconst, hconst, hconst, fun k ↦ ?_⟩
  exact ⟨⟨by norm_num, by positivity, by norm_num, fun l ↦ (hfl (f l) (hsmooth.1.2 l) k).1⟩,
    ⟨by norm_num, by positivity, by norm_num, fun l ↦ (hfl (g l) (hsmooth.2.1.2 l) k).1⟩,
    ⟨by norm_num, by positivity, by norm_num, fun l ↦ (hfl (h l) (hsmooth.2.2.2 l) k).1⟩,
    fun l ↦ (hfl (f l) (hsmooth.1.2 l) k).2,
    fun l ↦ (hfl (g l) (hsmooth.2.1.2 l) k).2,
    fun l ↦ (hfl (h l) (hsmooth.2.2.2 l) k).2⟩

end ScalarizationAndWitness

end Papers.arxiv_2208_12094
