module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Ferber, Taoan Huang, Daochen Zha,
   Martin Schubert, Benoit Steiner, Bistra Dilkina, Yuandong Tian, "SurCo: Learning Linear
   Surrogates For Combinatorial Nonlinear Optimization Problems", arXiv:2210.12547 (v2),
   https://arxiv.org/abs/2210.12547. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.IntegerProgramming.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Convex.Combination
import Mathlib.Topology.Order.Compact

/-!
# Problem Specification and SurCo Linear Surrogate Formulations

This module formalizes the mathematical problem specification (Section 2) and the three linear
surrogate optimization methods (`SurCo-zero`, `SurCo-prior`, and `SurCo-hybrid`, Section 3 and
Appendix C) from Ferber et al., *SurCo: Learning Linear Surrogates For Combinatorial Nonlinear
Optimization Problems* (`arXiv:2210.12547v2`).

## Main declarations

- `IsCombinatorialOptSolution`: optimality of `x ∈ Ω y` for the nonlinear cost `f(·; y)`.
- `milpFeasibleSet`: MILP feasible region `{x | A *ᵥ x ≤ b ∧ x ∈ ℤⁿ}` embedded into
  `EuclideanSpace ℝ (Fin n)`.
- `HasDifferentiableCost`: differentiable cost function assumption (`f(·; y)` differentiable on
  `EuclideanSpace ℝ (Fin n)` for every `y ∈ Y`).
- `IsLinearSurrogateMinimizer`, `IsSurrogateOptimizer`, `canonicalSurrogateOptimizer`,
  `exists_extremePoint_linearSurrogateMinimizer_of_isCompact`, `extremeSurrogateOptimizer`:
  linear surrogate minimizers `arg min_{x ∈ Ω} ⟨c, x⟩` and existence of extreme-point minimizers
  on nonempty compact regions.
- `not_unique_linearSurrogateMinimizer_of_notMem_extremePoints`,
  `mem_extremePoints_of_unique_linearSurrogateMinimizer`, `mem_extremePoints_convexHull_of_binary`:
  formalization of the vertex limitation remark showing that linear surrogates can only uniquely
  select extreme points of `conv(Ω)`, while binary feasible sets consist exclusively of extreme
  points.
- `surcoZeroLoss`, `hasGradientAt_surcoZeroLoss`,
  `hasGradientAt_surcoZeroLoss_of_hasDifferentiableCost`, `surcoZeroGradStep`,
  `surcoZeroTrajectory`: on-the-fly surrogate optimization (`SurCo-zero`), chain-rule gradient,
  and feasibility along all iterates.
- `surcoPriorRegLoss`, `surcoPriorLoss`, `surcoPriorDeploy`, `surcoPriorRegLoss_zero`,
  `surcoPriorRegLoss_diag`, `norm_sub_cHat_le_of_surcoPriorRegLoss_le`,
  `surcoPriorLoss_le_surcoPriorRegLoss_of_lipschitz`: offline surrogate training (`SurCo-prior`)
  with `λ`-regularization, independent decomposition at `λ = 0`, unregularized objective along
  `cᵢ = ĉ(yᵢ; θ)`, and exact-penalty forcing as `λ → +∞`.
- `surcoHybridTrajectory`: hybrid offline-plus-online fine-tuning (`SurCo-hybrid`).

## Source correspondence

- Section 2 (`02_problem.tex:20-45`, Problem Specification and Differentiable Cost Assumption):
  `IsCombinatorialOptSolution`, `HasDifferentiableCost`,
  `hasGradientAt_surcoZeroLoss_of_hasDifferentiableCost`.
- Section 3.1 (`03_methodology.tex:23-44`, `SurCo-zero` and Vertex Limitation):
  `milpFeasibleSet`, `IsLinearSurrogateMinimizer`, `IsSurrogateOptimizer`,
  `canonicalSurrogateOptimizer`, `exists_extremePoint_linearSurrogateMinimizer_of_isCompact`,
  `extremeSurrogateOptimizer`, `surrogateOptimizer_mem`,
  `not_unique_linearSurrogateMinimizer_of_notMem_extremePoints`,
  `mem_extremePoints_of_unique_linearSurrogateMinimizer`,
  `mem_extremePoints_convexHull_of_binary`, `surcoZeroLoss`, `hasGradientAt_surcoZeroLoss`,
  `surcoZeroGradStep`, `surcoZeroTrajectory`.
- Section 3.2 (`03_methodology.tex:54-90`, `SurCo-prior`):
  `surcoPriorRegLoss`, `surcoPriorLoss`, `surcoPriorDeploy`, `surcoPriorRegLoss_zero`,
  `surcoPriorRegLoss_diag`, `sum_obj_le_surcoPriorRegLoss`,
  `norm_sub_cHat_le_of_surcoPriorRegLoss_le`,
  `surcoPriorLoss_le_surcoPriorRegLoss_of_lipschitz`.
- Section 3.3 (`03_methodology.tex:94-96`, `SurCo-hybrid`) and Appendix C
  (`00_main.tex:402-476`, Algorithms 1–4): `surcoHybridTrajectory`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2210_12547

open scoped InnerProductSpace

section ProblemSpecification

/-- A vector `x` is an optimal solution to the parametric combinatorial nonlinear optimization
problem `min_{x ∈ Ω(y)} f(x; y)` for instance `y` when `x ∈ Ω y` and `f x y ≤ f x' y` for all
`x' ∈ Ω y`. -/
def IsCombinatorialOptSolution {Y : Type*} {n : ℕ}
    (Ω : Y → Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → Y → ℝ) (y : Y)
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  x ∈ Ω y ∧ ∀ x' ∈ Ω y, f x y ≤ f x' y

/-- Unfolding lemma for `IsCombinatorialOptSolution`. -/
lemma isCombinatorialOptSolution_def {Y : Type*} {n : ℕ}
    (Ω : Y → Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → Y → ℝ) (y : Y)
    (x : EuclideanSpace ℝ (Fin n)) :
    IsCombinatorialOptSolution Ω f y x ↔
      x ∈ Ω y ∧ ∀ x' ∈ Ω y, f x y ≤ f x' y :=
  Iff.rfl

/-- Mixed-integer linear programming feasible region `{x ∈ ℝⁿ | A x ≤ b, x ∈ ℤⁿ}` represented in
`EuclideanSpace ℝ (Fin n)` via `Matrix.halfspacePolyhedron` and `intPoints`. -/
def milpFeasibleSet {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  WithLp.ofLp ⁻¹' (A.halfspacePolyhedron b ∩ intPoints (Fin n))

/-- Membership characterization for `milpFeasibleSet`. -/
@[simp]
lemma mem_milpFeasibleSet_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ milpFeasibleSet A b ↔
      (∀ i : Fin m, (∑ j : Fin n, A i j * x j) ≤ b i) ∧
      (∀ j : Fin n, ∃ z : ℤ, x j = (z : ℝ)) := by
  unfold milpFeasibleSet
  simp only [Set.mem_preimage, Set.mem_inter_iff,
    Matrix.mem_halfspacePolyhedron_iff, mem_intPoints_iff]
  refine and_congr ?_ ?_
  · simp [Pi.le_def, Matrix.mulVec, dotProduct]
  · refine forall_congr' fun j ↦ exists_congr fun z ↦ ?_
    exact eq_comm

/-- Differentiable cost function assumption: for every instance `y ∈ Y_set`, the cost function
`x ↦ f x y` is Fréchet differentiable on `EuclideanSpace ℝ (Fin n)`, so both `f(x; y)` and its
gradient `∂f/∂x` are well-defined during optimization. -/
def HasDifferentiableCost {Y : Type*} {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → Y → ℝ) (Y_set : Set Y) : Prop :=
  ∀ y ∈ Y_set, Differentiable ℝ (fun x : EuclideanSpace ℝ (Fin n) ↦ f x y)

/-- Unfolding lemma for `HasDifferentiableCost`. -/
lemma hasDifferentiableCost_def {Y : Type*} {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → Y → ℝ) (Y_set : Set Y) :
    HasDifferentiableCost f Y_set ↔
      ∀ y ∈ Y_set, Differentiable ℝ (fun x : EuclideanSpace ℝ (Fin n) ↦ f x y) :=
  Iff.rfl

end ProblemSpecification

section LinearSurrogates

/-- A point `x` is a linear surrogate minimizer on `Ω` for cost vector `c` when `x ∈ Ω` and
`⟪c, x⟫_ℝ ≤ ⟪c, x'⟫_ℝ` for all `x' ∈ Ω`. -/
def IsLinearSurrogateMinimizer {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Ω : Set E) (c x : E) : Prop :=
  x ∈ Ω ∧ ∀ x' ∈ Ω, ⟪c, x⟫_ℝ ≤ ⟪c, x'⟫_ℝ

/-- Unfolding lemma for `IsLinearSurrogateMinimizer`. -/
@[simp]
lemma isLinearSurrogateMinimizer_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (Ω : Set E) (c x : E) :
    IsLinearSurrogateMinimizer Ω c x ↔ x ∈ Ω ∧ ∀ x' ∈ Ω, ⟪c, x⟫_ℝ ≤ ⟪c, x'⟫_ℝ :=
  Iff.rfl

/-- A map `g : E → E` is a surrogate optimizer for feasible region `Ω` if for every linear cost
vector `c`, `g c` minimizes `⟪c, ·⟫_ℝ` over `Ω`. -/
def IsSurrogateOptimizer {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Ω : Set E) (g : E → E) : Prop :=
  ∀ c : E, IsLinearSurrogateMinimizer Ω c (g c)

@[simp]
lemma isSurrogateOptimizer_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Ω : Set E) (g : E → E) :
    IsSurrogateOptimizer Ω g ↔ ∀ c : E, IsLinearSurrogateMinimizer Ω c (g c) :=
  Iff.rfl

/-- Every surrogate optimizer automatically produces feasible solutions in `Ω`. -/
theorem surrogateOptimizer_mem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Ω : Set E} {g : E → E} (hg : IsSurrogateOptimizer Ω g) (c : E) :
    g c ∈ Ω :=
  (hg c).1

/-- Any nonempty compact feasible set `Ω` admits a linear surrogate minimizer for every cost `c`. -/
theorem exists_linearSurrogateMinimizer_of_isCompact {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Ω : Set E} (hΩ : IsCompact Ω) (hne : Ω.Nonempty) (c : E) :
    ∃ x : E, IsLinearSurrogateMinimizer Ω c x := by
  have hcont : ContinuousOn (fun x : E ↦ ⟪c, x⟫_ℝ) Ω :=
    (continuous_const.inner continuous_id).continuousOn
  obtain ⟨x, hxΩ, hmin⟩ := hΩ.exists_isMinOn hne hcont
  exact ⟨x, hxΩ, fun x' hx' ↦ hmin hx'⟩

/-- Canonical choice of surrogate optimizer on a nonempty compact feasible region `Ω`. -/
noncomputable def canonicalSurrogateOptimizer {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (Ω : Set E) (hΩ : IsCompact Ω) (hne : Ω.Nonempty) (c : E) : E :=
  Classical.choose (exists_linearSurrogateMinimizer_of_isCompact hΩ hne c)

/-- Specification of `canonicalSurrogateOptimizer`: it is a valid surrogate optimizer for `Ω`. -/
theorem isSurrogateOptimizer_canonicalSurrogateOptimizer {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (Ω : Set E) (hΩ : IsCompact Ω) (hne : Ω.Nonempty) :
    IsSurrogateOptimizer Ω (canonicalSurrogateOptimizer Ω hΩ hne) :=
  fun c ↦ Classical.choose_spec (exists_linearSurrogateMinimizer_of_isCompact hΩ hne c)

private lemma inner_eq_of_convex_combination_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {t : Finset E} {w : E → ℝ} (hw : ∀ y ∈ t, 0 ≤ w y)
    (hsum : ∑ y ∈ t, w y = 1) {c x₀ : E}
    (hle : ∀ y ∈ t, ⟪c, x₀⟫_ℝ ≤ ⟪c, y⟫_ℝ)
    (heq : ⟪c, ∑ y ∈ t, w y • y⟫_ℝ = ⟪c, x₀⟫_ℝ) :
    ∀ y ∈ t, w y ≠ 0 → ⟪c, y⟫_ℝ = ⟪c, x₀⟫_ℝ := by
  intro y hy hwy
  have hpos : 0 < w y := lt_of_le_of_ne (hw y hy) (Ne.symm hwy)
  by_contra hne
  have hlt : ⟪c, x₀⟫_ℝ < ⟪c, y⟫_ℝ := lt_of_le_of_ne (hle y hy) (Ne.symm hne)
  have hsum_lt : (∑ z ∈ t, w z * ⟪c, x₀⟫_ℝ) < ∑ z ∈ t, w z * ⟪c, z⟫_ℝ := by
    refine Finset.sum_lt_sum (fun z hz ↦ mul_le_mul_of_nonneg_left (hle z hz) (hw z hz)) ?_
    exact ⟨y, hy, mul_lt_mul_of_pos_left hlt hpos⟩
  have hleft : ∑ z ∈ t, w z * ⟪c, x₀⟫_ℝ = ⟪c, x₀⟫_ℝ := by
    rw [← Finset.sum_mul, hsum, one_mul]
  have hright : ∑ z ∈ t, w z * ⟪c, z⟫_ℝ = ⟪c, ∑ z ∈ t, w z • z⟫_ℝ := by
    simp [inner_sum, real_inner_smul_right]
  linarith

/-- Limitation of linear surrogates: if `x₀ ∈ Ω` is not an extreme point of the convex hull of `Ω`,
then no linear surrogate cost `c` can uniquely minimize `⟪c, ·⟫_ℝ` at `x₀` over `Ω`; whenever `x₀`
is a linear surrogate minimizer, a distinct point `x₁ ∈ Ω` achieves the exact same surrogate
cost. -/
theorem not_unique_linearSurrogateMinimizer_of_notMem_extremePoints {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Ω : Set E} {x₀ : E}
    (hx₀ : x₀ ∈ Ω) (hnot : x₀ ∉ (convexHull ℝ Ω).extremePoints ℝ) (c : E)
    (hmin : IsLinearSurrogateMinimizer Ω c x₀) :
    ∃ x₁ ∈ Ω, x₁ ≠ x₀ ∧ IsLinearSurrogateMinimizer Ω c x₁ := by
  have hx₀_hull : x₀ ∈ convexHull ℝ Ω := subset_convexHull ℝ Ω hx₀
  rw [mem_extremePoints] at hnot
  push Not at hnot
  obtain ⟨u, hu, v, hv, huv, hne_uv⟩ := hnot hx₀_hull
  have hle_hull : ∀ y ∈ convexHull ℝ Ω, ⟪c, x₀⟫_ℝ ≤ ⟪c, y⟫_ℝ := by
    change convexHull ℝ Ω ⊆ {y : E | ⟪c, x₀⟫_ℝ ≤ ⟪c, y⟫_ℝ}
    refine convexHull_min (fun y hy ↦ hmin.2 y hy) ?_
    intro p hp q hq s t hs ht hst
    change ⟪c, x₀⟫_ℝ ≤ ⟪c, s • p + t • q⟫_ℝ
    have hp1 : s * ⟪c, x₀⟫_ℝ ≤ s * ⟪c, p⟫_ℝ := mul_le_mul_of_nonneg_left hp hs
    have hq1 : t * ⟪c, x₀⟫_ℝ ≤ t * ⟪c, q⟫_ℝ := mul_le_mul_of_nonneg_left hq ht
    have hst1 : (s + t) * ⟪c, x₀⟫_ℝ = ⟪c, x₀⟫_ℝ := by rw [hst, one_mul]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    linarith
  obtain ⟨a, b, ha, hb, hab, huv_eq⟩ := huv
  have hau : ⟪c, x₀⟫_ℝ ≤ ⟪c, u⟫_ℝ := hle_hull u hu
  have hbv : ⟪c, x₀⟫_ℝ ≤ ⟪c, v⟫_ℝ := hle_hull v hv
  have hcomb_eq : a * ⟪c, u⟫_ℝ + b * ⟪c, v⟫_ℝ = ⟪c, x₀⟫_ℝ := by
    have h1 : ⟪c, a • u + b • v⟫_ℝ = ⟪c, x₀⟫_ℝ := congrArg (⟪c, ·⟫_ℝ) huv_eq
    simpa [inner_add_right, real_inner_smul_right] using h1
  have hu_eq : ⟪c, u⟫_ℝ = ⟪c, x₀⟫_ℝ := by
    by_contra hne
    have hlt : ⟪c, x₀⟫_ℝ < ⟪c, u⟫_ℝ := lt_of_le_of_ne hau (Ne.symm hne)
    have h1 : a * ⟪c, x₀⟫_ℝ < a * ⟪c, u⟫_ℝ := mul_lt_mul_of_pos_left hlt ha
    have h2 : b * ⟪c, x₀⟫_ℝ ≤ b * ⟪c, v⟫_ℝ := mul_le_mul_of_nonneg_left hbv hb.le
    have h3 : (a + b) * ⟪c, x₀⟫_ℝ = ⟪c, x₀⟫_ℝ := by rw [hab, one_mul]
    linarith
  have hv_eq : ⟪c, v⟫_ℝ = ⟪c, x₀⟫_ℝ := by
    by_contra hne
    have hlt : ⟪c, x₀⟫_ℝ < ⟪c, v⟫_ℝ := lt_of_le_of_ne hbv (Ne.symm hne)
    have h1 : a * ⟪c, x₀⟫_ℝ ≤ a * ⟪c, u⟫_ℝ := mul_le_mul_of_nonneg_left hau ha.le
    have h2 : b * ⟪c, x₀⟫_ℝ < b * ⟪c, v⟫_ℝ := mul_lt_mul_of_pos_left hlt hb
    have h3 : (a + b) * ⟪c, x₀⟫_ℝ = ⟪c, x₀⟫_ℝ := by rw [hab, one_mul]
    linarith
  obtain ⟨y, hy_hull, hy_ne, hy_inner⟩ :
      ∃ y ∈ convexHull ℝ Ω, y ≠ x₀ ∧ ⟪c, y⟫_ℝ = ⟪c, x₀⟫_ℝ := by
    by_cases huy : u = x₀
    · refine ⟨v, hv, ?_, hv_eq⟩
      intro hvy
      exact hne_uv huy hvy
    · exact ⟨u, hu, huy, hu_eq⟩
  rw [convexHull_eq_union_convexHull_finite_subsets] at hy_hull
  simp only [Set.mem_iUnion, exists_prop] at hy_hull
  obtain ⟨t, htΩ, hy_t⟩ := hy_hull
  rw [Finset.convexHull_eq] at hy_t
  obtain ⟨w, hw, hsum, rfl⟩ := hy_t
  rw [Finset.centerMass_eq_of_sum_1 _ _ hsum] at hy_ne hy_inner
  simp only [id_eq] at hy_ne hy_inner
  have hex : ∃ z ∈ t, w z ≠ 0 ∧ z ≠ x₀ := by
    by_contra h_all
    push Not at h_all
    have h_eq_x₀ : (∑ z ∈ t, w z • z) = x₀ := by
      calc (∑ z ∈ t, w z • z)
          = ∑ z ∈ t, w z • x₀ := by
              refine Finset.sum_congr rfl fun z hz ↦ ?_
              by_cases hwz : w z = 0
              · simp [hwz]
              · simp [h_all z hz hwz]
        _ = (∑ z ∈ t, w z) • x₀ := by rw [Finset.sum_smul]
        _ = x₀ := by rw [hsum, one_smul]
    exact hy_ne h_eq_x₀
  obtain ⟨z, hz_mem, hwz, hz_ne⟩ := hex
  have hz_eq : ⟪c, z⟫_ℝ = ⟪c, x₀⟫_ℝ :=
    inner_eq_of_convex_combination_le hw hsum (fun p hp ↦ hmin.2 p (htΩ hp)) hy_inner z hz_mem hwz
  refine ⟨z, htΩ hz_mem, hz_ne, htΩ hz_mem, fun x' hx' ↦ ?_⟩
  rw [hz_eq]
  exact hmin.2 x' hx'

/-- Any point `x₀ ∈ Ω` that is the unique minimizer of a linear surrogate `⟪c, ·⟫_ℝ` over `Ω`
must be an extreme point of `convexHull ℝ Ω`. -/
theorem mem_extremePoints_of_unique_linearSurrogateMinimizer {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Ω : Set E} {c x₀ : E}
    (hmin : IsLinearSurrogateMinimizer Ω c x₀)
    (huniq : ∀ x₁ ∈ Ω, IsLinearSurrogateMinimizer Ω c x₁ → x₁ = x₀) :
    x₀ ∈ (convexHull ℝ Ω).extremePoints ℝ := by
  by_contra hnot
  obtain ⟨x₁, hx₁, hne, hmin₁⟩ :=
    not_unique_linearSurrogateMinimizer_of_notMem_extremePoints hmin.1 hnot c hmin
  exact hne (huniq x₁ hx₁ hmin₁)

/-- On any nonempty compact feasible region `Ω` in a real inner product space, every linear
surrogate cost `c` attains its minimum over `Ω` at an extreme point of `convexHull ℝ Ω`. -/
theorem exists_extremePoint_linearSurrogateMinimizer_of_isCompact {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Ω : Set E}
    (hΩ : IsCompact Ω) (hne : Ω.Nonempty) (c : E) :
    ∃ v : E, IsLinearSurrogateMinimizer Ω c v ∧ v ∈ (convexHull ℝ Ω).extremePoints ℝ := by
  obtain ⟨x₀, hx₀⟩ := exists_linearSurrogateMinimizer_of_isCompact hΩ hne c
  let M : Set E := {x ∈ Ω | ⟪c, x⟫_ℝ ≤ ⟪c, x₀⟫_ℝ}
  have hM_closed : IsClosed {x : E | ⟪c, x⟫_ℝ ≤ ⟪c, x₀⟫_ℝ} :=
    isClosed_le (continuous_const.inner continuous_id) continuous_const
  have hM_compact : IsCompact M := hΩ.inter_right hM_closed
  have hM_ne : M.Nonempty := ⟨x₀, hx₀.1, le_rfl⟩
  have hnorm_cont : ContinuousOn (fun x : E ↦ ‖x‖ ^ 2) M :=
    (continuous_norm.pow 2).continuousOn
  obtain ⟨v, hvM, hv_max⟩ := hM_compact.exists_isMaxOn hM_ne hnorm_cont
  have hv_min : IsLinearSurrogateMinimizer Ω c v :=
    ⟨hvM.1, fun x' hx' ↦ hvM.2.trans (hx₀.2 x' hx')⟩
  have hv_eq_x₀ : ⟪c, v⟫_ℝ = ⟪c, x₀⟫_ℝ := le_antisymm hvM.2 (hx₀.2 v hvM.1)
  have hle_hull : ∀ y ∈ convexHull ℝ Ω, ⟪c, v⟫_ℝ ≤ ⟪c, y⟫_ℝ := by
    change convexHull ℝ Ω ⊆ {y : E | ⟪c, v⟫_ℝ ≤ ⟪c, y⟫_ℝ}
    refine convexHull_min (fun y hy ↦ hv_min.2 y hy) ?_
    intro p hp q hq s t hs ht hst
    change ⟪c, v⟫_ℝ ≤ ⟪c, s • p + t • q⟫_ℝ
    have hp1 : s * ⟪c, v⟫_ℝ ≤ s * ⟪c, p⟫_ℝ := mul_le_mul_of_nonneg_left hp hs
    have hq1 : t * ⟪c, v⟫_ℝ ≤ t * ⟪c, q⟫_ℝ := mul_le_mul_of_nonneg_left hq ht
    have hst1 : (s + t) * ⟪c, v⟫_ℝ = ⟪c, v⟫_ℝ := by rw [hst, one_mul]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    linarith
  have hnorm_hull : ∀ y ∈ convexHull ℝ Ω, ⟪c, y⟫_ℝ = ⟪c, v⟫_ℝ → ‖y‖ ≤ ‖v‖ := by
    intro y hy hy_eq
    rw [convexHull_eq_union_convexHull_finite_subsets] at hy
    simp only [Set.mem_iUnion, exists_prop] at hy
    obtain ⟨t, htΩ, hy_t⟩ := hy
    rw [Finset.convexHull_eq] at hy_t
    obtain ⟨w, hw, hsum, rfl⟩ := hy_t
    rw [Finset.centerMass_eq_of_sum_1 _ _ hsum] at hy_eq ⊢
    simp only [id_eq] at hy_eq ⊢
    have hz_eq := inner_eq_of_convex_combination_le hw hsum
      (fun p hp ↦ hv_min.2 p (htΩ hp)) hy_eq
    calc ‖∑ z ∈ t, w z • z‖
        ≤ ∑ z ∈ t, ‖w z • z‖ := norm_sum_le t _
      _ = ∑ z ∈ t, w z * ‖z‖ := by
            refine Finset.sum_congr rfl fun z hz ↦ ?_
            rw [norm_smul, Real.norm_of_nonneg (hw z hz)]
      _ ≤ ∑ z ∈ t, w z * ‖v‖ := by
            refine Finset.sum_le_sum fun z hz ↦ ?_
            by_cases hwz : w z = 0
            · simp [hwz]
            · have hzM : z ∈ M := by
                refine ⟨htΩ hz, ?_⟩
                rw [hz_eq z hz hwz, hv_eq_x₀]
              have hsq : ‖z‖ ^ 2 ≤ ‖v‖ ^ 2 := hv_max hzM
              have hle_z : ‖z‖ ≤ ‖v‖ := by
                nlinarith [norm_nonneg z, norm_nonneg v]
              exact mul_le_mul_of_nonneg_left hle_z (hw z hz)
      _ = (∑ z ∈ t, w z) * ‖v‖ := (Finset.sum_mul _ _ _).symm
      _ = ‖v‖ := by rw [hsum, one_mul]
  refine ⟨v, hv_min, mem_extremePoints.mpr ⟨subset_convexHull ℝ Ω hvM.1, ?_⟩⟩
  intro u₁ hu₁ u₂ hu₂ hv_seg
  obtain ⟨a, b, ha, hb, hab, huv_eq⟩ := hv_seg
  have hu₁_ge : ⟪c, v⟫_ℝ ≤ ⟪c, u₁⟫_ℝ := hle_hull u₁ hu₁
  have hu₂_ge : ⟪c, v⟫_ℝ ≤ ⟪c, u₂⟫_ℝ := hle_hull u₂ hu₂
  have hcomb : a * ⟪c, u₁⟫_ℝ + b * ⟪c, u₂⟫_ℝ = ⟪c, v⟫_ℝ := by
    have h1 : ⟪c, a • u₁ + b • u₂⟫_ℝ = ⟪c, v⟫_ℝ := congrArg (⟪c, ·⟫_ℝ) huv_eq
    simpa [inner_add_right, real_inner_smul_right] using h1
  have hu₁_eq : ⟪c, u₁⟫_ℝ = ⟪c, v⟫_ℝ := by
    by_contra hne
    have hlt : ⟪c, v⟫_ℝ < ⟪c, u₁⟫_ℝ := lt_of_le_of_ne hu₁_ge (Ne.symm hne)
    have h1 : a * ⟪c, v⟫_ℝ < a * ⟪c, u₁⟫_ℝ := mul_lt_mul_of_pos_left hlt ha
    have h2 : b * ⟪c, v⟫_ℝ ≤ b * ⟪c, u₂⟫_ℝ := mul_le_mul_of_nonneg_left hu₂_ge hb.le
    have h3 : (a + b) * ⟪c, v⟫_ℝ = ⟪c, v⟫_ℝ := by rw [hab, one_mul]
    linarith
  have hu₂_eq : ⟪c, u₂⟫_ℝ = ⟪c, v⟫_ℝ := by
    by_contra hne
    have hlt : ⟪c, v⟫_ℝ < ⟪c, u₂⟫_ℝ := lt_of_le_of_ne hu₂_ge (Ne.symm hne)
    have h1 : a * ⟪c, v⟫_ℝ ≤ a * ⟪c, u₁⟫_ℝ := mul_le_mul_of_nonneg_left hu₁_ge ha.le
    have h2 : b * ⟪c, v⟫_ℝ < b * ⟪c, u₂⟫_ℝ := mul_lt_mul_of_pos_left hlt hb
    have h3 : (a + b) * ⟪c, v⟫_ℝ = ⟪c, v⟫_ℝ := by rw [hab, one_mul]
    linarith
  have hnu₁ : ‖u₁‖ ^ 2 ≤ ‖v‖ ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg u₁, norm_nonneg v]) (hnorm_hull u₁ hu₁ hu₁_eq)
  have hnu₂ : ‖u₂‖ ^ 2 ≤ ‖v‖ ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg u₂, norm_nonneg v]) (hnorm_hull u₂ hu₂ hu₂_eq)
  have hpar : ‖a • u₁ + b • u₂‖ ^ 2 + a * b * ‖u₁ - u₂‖ ^ 2 =
      (a + b) * (a * ‖u₁‖ ^ 2 + b * ‖u₂‖ ^ 2) := by
    rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul,
      Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hb.le,
      real_inner_smul_left, real_inner_smul_right]
    ring
  rw [huv_eq, hab, one_mul] at hpar
  have hdiff_nonpos : a * b * ‖u₁ - u₂‖ ^ 2 ≤ 0 := by
    have hab_le : a * ‖u₁‖ ^ 2 + b * ‖u₂‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      have h1 : a * ‖u₁‖ ^ 2 ≤ a * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_left hnu₁ ha.le
      have h2 : b * ‖u₂‖ ^ 2 ≤ b * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_left hnu₂ hb.le
      have h3 : (a + b) * ‖v‖ ^ 2 = ‖v‖ ^ 2 := by rw [hab, one_mul]
      linarith
    linarith
  have hdiff_zero : ‖u₁ - u₂‖ ^ 2 = 0 := by
    have hnonneg : 0 ≤ a * b * ‖u₁ - u₂‖ ^ 2 := by positivity
    have hprod_zero : a * b * ‖u₁ - u₂‖ ^ 2 = 0 := le_antisymm hdiff_nonpos hnonneg
    exact (mul_eq_zero.mp hprod_zero).resolve_left (mul_pos ha hb).ne'
  have hu₁₂ : u₁ = u₂ := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_zero))
  subst hu₁₂
  rw [← add_smul, hab, one_smul] at huv_eq
  exact ⟨huv_eq, huv_eq⟩

/-- Extreme-point surrogate optimizer on a nonempty compact feasible region `Ω`: always outputs
an extreme point of `convexHull ℝ Ω`. -/
noncomputable def extremeSurrogateOptimizer {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (Ω : Set E) (hΩ : IsCompact Ω) (hne : Ω.Nonempty) (c : E) : E :=
  Classical.choose (exists_extremePoint_linearSurrogateMinimizer_of_isCompact hΩ hne c)

/-- `extremeSurrogateOptimizer` is a valid surrogate optimizer for `Ω`. -/
theorem isSurrogateOptimizer_extremeSurrogateOptimizer {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (Ω : Set E) (hΩ : IsCompact Ω) (hne : Ω.Nonempty) :
    IsSurrogateOptimizer Ω (extremeSurrogateOptimizer Ω hΩ hne) :=
  fun c ↦ (Classical.choose_spec
    (exists_extremePoint_linearSurrogateMinimizer_of_isCompact hΩ hne c)).1

/-- Every output of `extremeSurrogateOptimizer` lies in the extreme points of `convexHull ℝ Ω`. -/
theorem extremeSurrogateOptimizer_mem_extremePoints {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (Ω : Set E) (hΩ : IsCompact Ω) (hne : Ω.Nonempty) (c : E) :
    extremeSurrogateOptimizer Ω hΩ hne c ∈ (convexHull ℝ Ω).extremePoints ℝ :=
  (Classical.choose_spec
    (exists_extremePoint_linearSurrogateMinimizer_of_isCompact hΩ hne c)).2

/-- Vertex property of binary combinatorial feasible sets: if every point `z ∈ Ω`
in `EuclideanSpace ℝ ι` has `{0, 1}`-valued coordinates, then every feasible point `x ∈ Ω` is an
extreme point of `convexHull ℝ Ω`. -/
theorem mem_extremePoints_convexHull_of_binary {ι : Type*}
    {Ω : Set (EuclideanSpace ℝ ι)}
    (hbin : ∀ z ∈ Ω, ∀ i : ι, z i = 0 ∨ z i = 1)
    {x : EuclideanSpace ℝ ι} (hx : x ∈ Ω) :
    x ∈ (convexHull ℝ Ω).extremePoints ℝ := by
  let box : Set (EuclideanSpace ℝ ι) := {z | ∀ i : ι, 0 ≤ z i ∧ z i ≤ 1}
  have hbox_conv : Convex ℝ box := by
    intro p hp q hq a b ha hb hab i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact ⟨by nlinarith [(hp i).1, (hq i).1], by nlinarith [(hp i).2, (hq i).2]⟩
  have hsub_box : convexHull ℝ Ω ⊆ box := by
    refine convexHull_min (fun z hz i ↦ ?_) hbox_conv
    rcases hbin z hz i with h0 | h1
    · simp [h0]
    · simp [h1]
  refine mem_extremePoints.mpr ⟨subset_convexHull ℝ Ω hx, ?_⟩
  intro u hu v hv hx_seg
  obtain ⟨a, b, ha, hb, hab, huv_eq⟩ := hx_seg
  have hu_box := hsub_box hu
  have hv_box := hsub_box hv
  have hcoord : ∀ i : ι, a * u i + b * v i = x i := fun i ↦ by
    simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using congrArg (fun z ↦ z i) huv_eq
  refine ⟨PiLp.ext fun i ↦ ?_, PiLp.ext fun i ↦ ?_⟩
  · have hc := hcoord i
    rcases hbin x hx i with hx0 | hx1
    · rw [hx0] at hc ⊢
      have hau : 0 ≤ a * u i := mul_nonneg ha.le (hu_box i).1
      have hbv : 0 ≤ b * v i := mul_nonneg hb.le (hv_box i).1
      have ha_zero : a * u i = 0 := by linarith
      exact (mul_eq_zero.mp ha_zero).resolve_left ha.ne'
    · rw [hx1] at hc ⊢
      have hau : a * u i ≤ a := by nlinarith [(hu_box i).2]
      have hbv : b * v i ≤ b := by nlinarith [(hv_box i).2]
      nlinarith
  · have hc := hcoord i
    rcases hbin x hx i with hx0 | hx1
    · rw [hx0] at hc ⊢
      have hau : 0 ≤ a * u i := mul_nonneg ha.le (hu_box i).1
      have hbv : 0 ≤ b * v i := mul_nonneg hb.le (hv_box i).1
      have hb_zero : b * v i = 0 := by linarith
      exact (mul_eq_zero.mp hb_zero).resolve_left hb.ne'
    · rw [hx1] at hc ⊢
      have hau : a * u i ≤ a := by nlinarith [(hu_box i).2]
      have hbv : b * v i ≤ b := by nlinarith [(hv_box i).2]
      nlinarith

end LinearSurrogates

section SurCoAlgorithms

/-- `SurCo-zero` loss function `L_zero(c) := f(g(c))` on a single instance. -/
def surcoZeroLoss {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin n)) : ℝ :=
  f (g c)

/-- Definitional equality for `surcoZeroLoss`. -/
@[simp]
lemma surcoZeroLoss_apply {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin n)) :
    surcoZeroLoss f g c = f (g c) := by
  unfold surcoZeroLoss
  rfl

/-- Chain-rule gradient for `SurCo-zero`: if `f` is differentiable at `g c` and `g` has Fréchet
derivative `g'` at `c`, then `L_zero` has gradient `(g')* (∇f(g c))` at `c`. -/
theorem hasGradientAt_surcoZeroLoss {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c : EuclideanSpace ℝ (Fin n)}
    {g' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ f (g c)) (hg : HasFDerivAt g g' c) :
    HasGradientAt (surcoZeroLoss f g) (g'.adjoint (gradient f (g c))) c := by
  have hfun : surcoZeroLoss f g = fun x ↦ f (g x) := funext fun x ↦ surcoZeroLoss_apply f g x
  rw [hfun, hasGradientAt_iff_hasFDerivAt]
  have hcomp : HasFDerivAt (fun x ↦ f (g x))
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (gradient f (g c))).comp g') c :=
    HasFDerivAt.comp c hf.hasGradientAt.hasFDerivAt hg
  have hadj : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
      (g'.adjoint (gradient f (g c))) =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (gradient f (g c))).comp g' := by
    ext v
    simp [ContinuousLinearMap.adjoint_inner_left]
  rw [hadj]
  exact hcomp

/-- Chain-rule gradient for `SurCo-zero` instantiated directly from `HasDifferentiableCost` at
any instance `y ∈ Y_set`. -/
theorem hasGradientAt_surcoZeroLoss_of_hasDifferentiableCost {Y : Type*} {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → Y → ℝ} {Y_set : Set Y}
    (hf : HasDifferentiableCost f Y_set) {y : Y} (hy : y ∈ Y_set)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c : EuclideanSpace ℝ (Fin n)}
    {g' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hg : HasFDerivAt g g' c) :
    HasGradientAt (surcoZeroLoss (fun x ↦ f x y) g)
      (g'.adjoint (gradient (fun x ↦ f x y) (g c))) c :=
  hasGradientAt_surcoZeroLoss ((hf y hy).differentiableAt) hg

/-- Single gradient-descent step of `SurCo-zero`:
`c(t + 1) = c(t) - α (∂g/∂c)* (∂f/∂x)`. -/
noncomputable def surcoZeroGradStep {n : ℕ} (α : ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  c - α • (fderiv ℝ g c).adjoint (gradient f (g c))

/-- Unfolding lemma for `surcoZeroGradStep`. -/
lemma surcoZeroGradStep_def {n : ℕ} (α : ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n)) :
    surcoZeroGradStep α g f c = c - α • (fderiv ℝ g c).adjoint (gradient f (g c)) := by
  unfold surcoZeroGradStep
  rfl

/-- Iterative trajectory of `SurCo-zero` starting from initial surrogate cost `c₀`. -/
noncomputable def surcoZeroTrajectory {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (α : ℝ) (c₀ : EuclideanSpace ℝ (Fin n)) : ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => c₀
  | t + 1 => surcoZeroGradStep α g f (surcoZeroTrajectory f g α c₀ t)

@[simp]
lemma surcoZeroTrajectory_zero {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (α : ℝ) (c₀ : EuclideanSpace ℝ (Fin n)) :
    surcoZeroTrajectory f g α c₀ 0 = c₀ := by
  unfold surcoZeroTrajectory
  rfl

/-- Step recurrence for `surcoZeroTrajectory`. -/
lemma surcoZeroTrajectory_succ {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (α : ℝ) (c₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    surcoZeroTrajectory f g α c₀ (t + 1) =
      surcoZeroGradStep α g f (surcoZeroTrajectory f g α c₀ t) := by
  conv_lhs => unfold surcoZeroTrajectory

/-- At every iteration `t`, the solution `g(c(t))` produced by `SurCo-zero` lies in `Ω`. -/
theorem surcoZeroTrajectory_mem {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg : IsSurrogateOptimizer Ω g) (α : ℝ) (c₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    g (surcoZeroTrajectory f g α c₀ t) ∈ Ω :=
  surrogateOptimizer_mem hg _

/-- `SurCo-prior-λ` regularized training loss over `N` training instances:
`L_prior(θ, {cᵢ}; λ) := ∑ i, (f(g_{Ω(yᵢ)}(cᵢ); yᵢ) + λ ‖cᵢ - ĉ(yᵢ; θ)‖)`. -/
noncomputable def surcoPriorRegLoss {Y Θ : Type*} {n N : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → Y → ℝ)
    (g : Set (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Ω : Y → Set (EuclideanSpace ℝ (Fin n))) (y : Fin N → Y)
    (cHat : Y → Θ → EuclideanSpace ℝ (Fin n)) (θ : Θ)
    (cVec : Fin N → EuclideanSpace ℝ (Fin n)) (lam : ℝ) : ℝ :=
  ∑ i : Fin N, (f (g (Ω (y i)) (cVec i)) (y i) + lam * ‖cVec i - cHat (y i) θ‖)

/-- Unfolding lemma for `surcoPriorRegLoss`. -/
lemma surcoPriorRegLoss_def {Y Θ : Type*} {n N : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → Y → ℝ)
    (g : Set (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Ω : Y → Set (EuclideanSpace ℝ (Fin n))) (y : Fin N → Y)
    (cHat : Y → Θ → EuclideanSpace ℝ (Fin n)) (θ : Θ)
    (cVec : Fin N → EuclideanSpace ℝ (Fin n)) (lam : ℝ) :
    surcoPriorRegLoss f g Ω y cHat θ cVec lam =
      ∑ i : Fin N, (f (g (Ω (y i)) (cVec i)) (y i) + lam * ‖cVec i - cHat (y i) θ‖) := by
  unfold surcoPriorRegLoss
  rfl

/-- Unregularized `SurCo-prior` training loss (`λ → +∞` regime where `cᵢ = ĉ(yᵢ; θ)`):
`L_prior(θ) := ∑ i, f(g_{Ω(yᵢ)}(ĉ(yᵢ; θ)); yᵢ)`. -/
def surcoPriorLoss {Y Θ : Type*} {n N : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → Y → ℝ)
    (g : Set (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Ω : Y → Set (EuclideanSpace ℝ (Fin n))) (y : Fin N → Y)
    (cHat : Y → Θ → EuclideanSpace ℝ (Fin n)) (θ : Θ) : ℝ :=
  ∑ i : Fin N, f (g (Ω (y i)) (cHat (y i) θ)) (y i)

/-- Unfolding lemma for `surcoPriorLoss`. -/
lemma surcoPriorLoss_def {Y Θ : Type*} {n N : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → Y → ℝ)
    (g : Set (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Ω : Y → Set (EuclideanSpace ℝ (Fin n))) (y : Fin N → Y)
    (cHat : Y → Θ → EuclideanSpace ℝ (Fin n)) (θ : Θ) :
    surcoPriorLoss f g Ω y cHat θ =
      ∑ i : Fin N, f (g (Ω (y i)) (cHat (y i) θ)) (y i) := by
  unfold surcoPriorLoss
  rfl

/-- `SurCo-prior` deployment predictor on an unseen test instance `y_test`:
`x̂*(y_test) = g_{Ω(y_test)}(ĉ(y_test; θ))`. -/
def surcoPriorDeploy {Y Θ : Type*} {n : ℕ}
    (g : Set (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Ω : Y → Set (EuclideanSpace ℝ (Fin n)))
    (cHat : Y → Θ → EuclideanSpace ℝ (Fin n)) (θ : Θ) (yTest : Y) :
    EuclideanSpace ℝ (Fin n) :=
  g (Ω yTest) (cHat yTest θ)

/-- Unfolding lemma for `surcoPriorDeploy`. -/
lemma surcoPriorDeploy_def {Y Θ : Type*} {n : ℕ}
    (g : Set (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Ω : Y → Set (EuclideanSpace ℝ (Fin n)))
    (cHat : Y → Θ → EuclideanSpace ℝ (Fin n)) (θ : Θ) (yTest : Y) :
    surcoPriorDeploy g Ω cHat θ yTest = g (Ω yTest) (cHat yTest θ) := by
  unfold surcoPriorDeploy
  rfl

/-- Every deployment prediction of `SurCo-prior` is guaranteed feasible in `Ω yTest`. -/
theorem surcoPriorDeploy_mem {Y Θ : Type*} {n : ℕ}
    (g : Set (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Ω : Y → Set (EuclideanSpace ℝ (Fin n)))
    (hg : ∀ y, IsSurrogateOptimizer (Ω y) (g (Ω y)))
    (cHat : Y → Θ → EuclideanSpace ℝ (Fin n)) (θ : Θ) (yTest : Y) :
    surcoPriorDeploy g Ω cHat θ yTest ∈ Ω yTest :=
  surrogateOptimizer_mem (hg yTest) (cHat yTest θ)

/-- At `λ = 0`, `SurCo-prior-λ` reduces to the sum of `N` independent `SurCo-zero` losses. -/
theorem surcoPriorRegLoss_zero {Y Θ : Type*} {n N : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → Y → ℝ)
    (g : Set (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Ω : Y → Set (EuclideanSpace ℝ (Fin n))) (y : Fin N → Y)
    (cHat : Y → Θ → EuclideanSpace ℝ (Fin n)) (θ : Θ)
    (cVec : Fin N → EuclideanSpace ℝ (Fin n)) :
    surcoPriorRegLoss f g Ω y cHat θ cVec 0 =
      ∑ i : Fin N, surcoZeroLoss (fun x ↦ f x (y i)) (g (Ω (y i))) (cVec i) := by
  simp [surcoPriorRegLoss, surcoZeroLoss]

/-- When `cᵢ = ĉ(yᵢ; θ)` for all `i`, the regularization penalty vanishes and
`surcoPriorRegLoss` equals `surcoPriorLoss` for every `λ`. -/
theorem surcoPriorRegLoss_diag {Y Θ : Type*} {n N : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → Y → ℝ)
    (g : Set (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Ω : Y → Set (EuclideanSpace ℝ (Fin n))) (y : Fin N → Y)
    (cHat : Y → Θ → EuclideanSpace ℝ (Fin n)) (θ : Θ) (lam : ℝ) :
    surcoPriorRegLoss f g Ω y cHat θ (fun i ↦ cHat (y i) θ) lam =
      surcoPriorLoss f g Ω y cHat θ := by
  simp [surcoPriorRegLoss, surcoPriorLoss]

/-- For `λ ≥ 0`, `surcoPriorRegLoss` upper-bounds the unregularized objective sum across the
training instances. -/
theorem sum_obj_le_surcoPriorRegLoss {Y Θ : Type*} {n N : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → Y → ℝ)
    (g : Set (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Ω : Y → Set (EuclideanSpace ℝ (Fin n))) (y : Fin N → Y)
    (cHat : Y → Θ → EuclideanSpace ℝ (Fin n)) (θ : Θ)
    (cVec : Fin N → EuclideanSpace ℝ (Fin n)) {lam : ℝ} (hlam : 0 ≤ lam) :
    (∑ i : Fin N, f (g (Ω (y i)) (cVec i)) (y i)) ≤
      surcoPriorRegLoss f g Ω y cHat θ cVec lam := by
  unfold surcoPriorRegLoss
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hpen : 0 ≤ lam * ‖cVec i - cHat (y i) θ‖ := mul_nonneg hlam (norm_nonneg _)
  linarith

/-- Penalty forcing as `λ → +∞`: if each instance cost is bounded below by `B`
and `surcoPriorRegLoss f g Ω y cHat θ cVec lam ≤ M` with `lam > 0`, then every surrogate cost
deviation satisfies `‖cVec i - cHat (y i) θ‖ ≤ (M - N * B) / lam`. -/
theorem norm_sub_cHat_le_of_surcoPriorRegLoss_le {Y Θ : Type*} {n N : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → Y → ℝ}
    {g : Set (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Y → Set (EuclideanSpace ℝ (Fin n))} {y : Fin N → Y}
    {cHat : Y → Θ → EuclideanSpace ℝ (Fin n)} {θ : Θ}
    {cVec : Fin N → EuclideanSpace ℝ (Fin n)} {B M lam : ℝ} (hlam : 0 < lam)
    (hB : ∀ j : Fin N, B ≤ f (g (Ω (y j)) (cVec j)) (y j))
    (hM : surcoPriorRegLoss f g Ω y cHat θ cVec lam ≤ M) (i : Fin N) :
    ‖cVec i - cHat (y i) θ‖ ≤ (M - (N : ℝ) * B) / lam := by
  have hsum_pen : lam * ‖cVec i - cHat (y i) θ‖ ≤
      ∑ j : Fin N, lam * ‖cVec j - cHat (y j) θ‖ :=
    Finset.single_le_sum (f := fun j ↦ lam * ‖cVec j - cHat (y j) θ‖)
      (fun j _ ↦ mul_nonneg hlam.le (norm_nonneg _)) (Finset.mem_univ i)
  have hsum_B : (N : ℝ) * B ≤ ∑ j : Fin N, f (g (Ω (y j)) (cVec j)) (y j) := by
    calc (N : ℝ) * B
        = ∑ _j : Fin N, B := by simp
      _ ≤ ∑ j : Fin N, f (g (Ω (y j)) (cVec j)) (y j) := Finset.sum_le_sum fun j _ ↦ hB j
  have hsplit : surcoPriorRegLoss f g Ω y cHat θ cVec lam =
      (∑ j : Fin N, f (g (Ω (y j)) (cVec j)) (y j)) +
      (∑ j : Fin N, lam * ‖cVec j - cHat (y j) θ‖) := by
    unfold surcoPriorRegLoss
    exact Finset.sum_add_distrib
  rw [le_div_iff₀ hlam]
  linarith

/-- Exact-penalty property of `SurCo-prior-λ`: when each composite surrogate loss
`c ↦ f(g_{Ω(yᵢ)}(c); yᵢ)` is `L`-Lipschitz and `L ≤ lam`, the unregularized loss `surcoPriorLoss`
at `cᵢ = ĉ(yᵢ; θ)` globally lower-bounds `surcoPriorRegLoss` across all `cVec`. -/
theorem surcoPriorLoss_le_surcoPriorRegLoss_of_lipschitz {Y Θ : Type*} {n N : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → Y → ℝ}
    {g : Set (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Y → Set (EuclideanSpace ℝ (Fin n))} {y : Fin N → Y}
    {cHat : Y → Θ → EuclideanSpace ℝ (Fin n)} {θ : Θ}
    {L : ℝ} (hLip : ∀ i : Fin N, ∀ u v : EuclideanSpace ℝ (Fin n),
      |f (g (Ω (y i)) u) (y i) - f (g (Ω (y i)) v) (y i)| ≤ L * ‖u - v‖)
    {lam : ℝ} (hlam : L ≤ lam) (cVec : Fin N → EuclideanSpace ℝ (Fin n)) :
    surcoPriorLoss f g Ω y cHat θ ≤ surcoPriorRegLoss f g Ω y cHat θ cVec lam := by
  unfold surcoPriorLoss surcoPriorRegLoss
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h1 := (abs_le.mp (hLip i (cHat (y i) θ) (cVec i))).2
  rw [norm_sub_rev] at h1
  have h2 : L * ‖cVec i - cHat (y i) θ‖ ≤ lam * ‖cVec i - cHat (y i) θ‖ :=
    mul_le_mul_of_nonneg_right hlam (norm_nonneg _)
  linarith

/-- `SurCo-hybrid` fine-tuning trajectory on test instance `yTest`: initializes
`c(0) = ĉ(yTest; θ)` from `SurCo-prior` and performs `SurCo-zero` gradient updates. -/
noncomputable def surcoHybridTrajectory {Y Θ : Type*} {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → Y → ℝ)
    (g : Set (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Ω : Y → Set (EuclideanSpace ℝ (Fin n)))
    (cHat : Y → Θ → EuclideanSpace ℝ (Fin n)) (θ : Θ) (α : ℝ) (yTest : Y) :
    ℕ → EuclideanSpace ℝ (Fin n) :=
  surcoZeroTrajectory (fun x ↦ f x yTest) (g (Ω yTest)) α (cHat yTest θ)

/-- Unfolding lemma for `surcoHybridTrajectory`. -/
lemma surcoHybridTrajectory_def {Y Θ : Type*} {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → Y → ℝ)
    (g : Set (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Ω : Y → Set (EuclideanSpace ℝ (Fin n)))
    (cHat : Y → Θ → EuclideanSpace ℝ (Fin n)) (θ : Θ) (α : ℝ) (yTest : Y) :
    surcoHybridTrajectory f g Ω cHat θ α yTest =
      surcoZeroTrajectory (fun x ↦ f x yTest) (g (Ω yTest)) α (cHat yTest θ) := by
  unfold surcoHybridTrajectory
  rfl

/-- At step `0`, `SurCo-hybrid` initializes at `ĉ(yTest; θ)`. -/
@[simp]
lemma surcoHybridTrajectory_zero {Y Θ : Type*} {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → Y → ℝ)
    (g : Set (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Ω : Y → Set (EuclideanSpace ℝ (Fin n)))
    (cHat : Y → Θ → EuclideanSpace ℝ (Fin n)) (θ : Θ) (α : ℝ) (yTest : Y) :
    surcoHybridTrajectory f g Ω cHat θ α yTest 0 = cHat yTest θ := by
  unfold surcoHybridTrajectory surcoZeroTrajectory
  rfl

/-- Step recurrence for `surcoHybridTrajectory`. -/
lemma surcoHybridTrajectory_succ {Y Θ : Type*} {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → Y → ℝ)
    (g : Set (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Ω : Y → Set (EuclideanSpace ℝ (Fin n)))
    (cHat : Y → Θ → EuclideanSpace ℝ (Fin n)) (θ : Θ) (α : ℝ) (yTest : Y) (t : ℕ) :
    surcoHybridTrajectory f g Ω cHat θ α yTest (t + 1) =
      surcoZeroGradStep α (g (Ω yTest)) (fun x ↦ f x yTest)
        (surcoHybridTrajectory f g Ω cHat θ α yTest t) := by
  unfold surcoHybridTrajectory
  exact surcoZeroTrajectory_succ (fun x ↦ f x yTest) (g (Ω yTest)) α (cHat yTest θ) t

/-- At step `0`, `SurCo-hybrid` recovers the exact `SurCo-prior` deployment solution. -/
lemma surcoHybridTrajectory_zero_apply {Y Θ : Type*} {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → Y → ℝ)
    (g : Set (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Ω : Y → Set (EuclideanSpace ℝ (Fin n)))
    (cHat : Y → Θ → EuclideanSpace ℝ (Fin n)) (θ : Θ) (α : ℝ) (yTest : Y) :
    g (Ω yTest) (surcoHybridTrajectory f g Ω cHat θ α yTest 0) =
      surcoPriorDeploy g Ω cHat θ yTest := by
  rw [surcoHybridTrajectory_zero]
  unfold surcoPriorDeploy
  rfl

/-- Every fine-tuning iterate of `SurCo-hybrid` produces a feasible solution in `Ω yTest`. -/
theorem surcoHybridTrajectory_mem {Y Θ : Type*} {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → Y → ℝ)
    (g : Set (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Ω : Y → Set (EuclideanSpace ℝ (Fin n)))
    (hg : ∀ y, IsSurrogateOptimizer (Ω y) (g (Ω y)))
    (cHat : Y → Θ → EuclideanSpace ℝ (Fin n)) (θ : Θ) (α : ℝ) (yTest : Y) (t : ℕ) :
    g (Ω yTest) (surcoHybridTrajectory f g Ω cHat θ α yTest t) ∈ Ω yTest :=
  surcoZeroTrajectory_mem (fun x ↦ f x yTest) (hg yTest) α (cHat yTest θ) t

end SurCoAlgorithms

end Papers.arxiv_2210_12547
