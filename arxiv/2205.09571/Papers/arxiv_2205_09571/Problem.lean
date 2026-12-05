module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoyang Liu, Xiantao Xiao, Liwei Zhang,
   "Augmented Lagrangian Methods for Time-varying Constrained Online Convex Optimization",
   arXiv:2205.09571, https://arxiv.org/abs/2205.09571. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.OnlineConvex.VirtualQueue
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Convex.SubgradientImage

import Mathlib.Analysis.Convex.Continuous

/-!
# Time-Varying Constrained Online Convex Optimization and MALM Formulation

This module formalizes the problem setup, performance metrics, standing assumptions, augmented
Lagrangian proximal step, and delayed/non-delayed Model-based Augmented Lagrangian Method (MALM)
trajectories from Liu, Xiao, and Zhang, *Augmented Lagrangian Methods for Time-varying Constrained
Online Convex Optimization* (`arXiv:2205.09571`):

1. **Euclidean positive-part operator (`posPartVec`)**: componentwise positive part on
   `EuclideanSpace ℝ (Fin p)`, nonnegativity, non-expansiveness (`norm_posPartVec_sub_le`),
   monotone inner product pairings (`inner_posPartVec_mono`), and norm/sum bounds
   (`apply_le_norm_euclidean`, `norm_le_sum_of_nonneg`, `sum_abs_le_sqrt_mul_norm`).
2. **Performance metrics and offline benchmarks**: fixed-decision optimality (`IsOfflineOpt`),
   static regret (`regret`), coordinatewise constraint violation (`violation`), cautious/budget
   regret (`cautiousRegret`, `IsBudgetOpt`), dynamic regret (`dynamicRegret`, `IsDynamicOpt`),
   dynamic constraint violation (`dynamicViolation`), and comparisons `regret_le_cautiousRegret`,
   `regret_le_dynamicRegret`, and `dynamicViolation_le_of_violation_le`.
3. **Standing assumptions and existence of an offline optimum**: bounded diameter
   (`HasBoundedDiam`), convex functions with bounded Hilbert subgradients (`HasBoundedSubgrad`),
   Slater feasibility (`HasSlaterPoint`), global conservative lower models (`IsGlobalLowerModel`),
   local conservative lower models (`IsLocalLowerModel`), and existence of an offline optimal
   decision (`exists_offlineOpt`) on closed bounded domains in finite dimensions.
4. **Augmented Lagrangian, proximal step, and delayed MALM trajectory**: convexity and strong
   convexity of `augLag` and `augLagProxObj` (`convexOn_augLag`,
   `strongConvexOn_augLagProxObj`), unique proximal minimizer (`existsUnique_isMinOn_augLagProxObj`,
   `augLagProxStep`), delayed trajectory predicate (`IsMalmDelayTraj`), canonical rollout
   (`malmState`, `malmPrimal`, `malmDual`), admissibility, trajectory verification, and uniqueness
   (`malmPrimal_mem`, `malmDual_nonneg`, `malmState_isMalmDelayTraj`,
   `IsMalmDelayTraj.eq_malmPrimal_and_malmDual`), and zero-delay reduction
   (`malmState_zero_delay_step`).

## Source correspondence

Corresponds to Section 2.1–2.2 (`eq:xstar`, `eq:regret`, `rem:1`, `assu:bounded`–`assu:model`,
`eq:MALM-1`, `eq:MALM-2`) and Section 3.1 (`eq:aug`, `eq:alg1`, `eq:alg2`, `alg:MALM`,
`rem:reduce`) of `arXiv:2205.09571`.

## Formalization Notes

Assumption 4 in `arXiv:2205.09571` states $F_{t,x}(y) \le f_t(y)$ and
$G^{(i)}_{t,x}(y) \le g^{(i)}_t(y)$ only for $y \in \mathcal{C}$ (`IsLocalLowerModel`). Because
boundary points of $\mathcal{C}$ require global domination over the ambient space to deduce
$\partial F_{t,x}(x) \subseteq \partial f_t(x)$, `IsGlobalLowerModel` enforces domination for
all $y$ in the ambient Hilbert space, matching the proof in Section 3.2.
-/

@[expose] public section

open Filter Set
open scoped BigOperators InnerProductSpace Topology

namespace Papers.arxiv_2205_09571

/-! ### Vector positive part and Euclidean norm inequalities -/

section PosPartVec

/-- Componentwise positive part `[v]_+` on `EuclideanSpace ℝ (Fin p)`. -/
noncomputable def posPartVec {p : ℕ} (v : EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 (fun i ↦ max (v i) 0)

/-- Definitional unfolding of `posPartVec`. -/
theorem posPartVec_def {p : ℕ} (v : EuclideanSpace ℝ (Fin p)) :
    posPartVec v = WithLp.toLp 2 (fun i ↦ max (v i) 0) :=
  rfl

/-- Coordinatewise evaluation of `posPartVec`. -/
@[simp, grind =]
theorem posPartVec_apply {p : ℕ} (v : EuclideanSpace ℝ (Fin p)) (i : Fin p) :
    posPartVec v i = max (v i) 0 :=
  rfl

/-- Every coordinate of `posPartVec v` is nonnegative. -/
theorem posPartVec_nonneg {p : ℕ} (v : EuclideanSpace ℝ (Fin p)) (i : Fin p) :
    0 ≤ posPartVec v i :=
  le_max_right _ _

/-- The positive part of the zero vector is zero. -/
@[simp, grind =]
theorem posPartVec_zero {p : ℕ} :
    posPartVec (0 : EuclideanSpace ℝ (Fin p)) = 0 := by
  ext i
  simp

/-- Each coordinate of `v` is bounded above by the corresponding coordinate of `posPartVec v`. -/
theorem le_posPartVec {p : ℕ} (v : EuclideanSpace ℝ (Fin p)) (i : Fin p) :
    v i ≤ posPartVec v i :=
  le_max_left _ _

/-- A vector with all coordinates nonnegative equals its positive part. -/
theorem posPartVec_eq_self {p : ℕ} {v : EuclideanSpace ℝ (Fin p)} (hv : ∀ i, 0 ≤ v i) :
    posPartVec v = v := by
  ext i
  simp [hv i]

private lemma abs_max_zero_sub_le (a b : ℝ) : |max a 0 - max b 0| ≤ |a - b| := by
  rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
  · rw [max_eq_right ha, max_eq_right hb, sub_self, abs_zero]
    exact abs_nonneg _
  · rw [max_eq_right ha, max_eq_left hb, zero_sub, abs_neg, abs_of_nonneg hb]
    rw [abs_of_nonpos (sub_nonpos.mpr (ha.trans hb))]
    linarith
  · rw [max_eq_left ha, max_eq_right hb, sub_zero, abs_of_nonneg ha]
    rw [abs_of_nonneg (sub_nonneg.mpr (hb.trans ha))]
    linarith
  · rw [max_eq_left ha, max_eq_left hb]

/-- Non-expansiveness of `posPartVec` in Euclidean norm: `‖[u]_+ - [v]_+‖ ≤ ‖u - v‖`. -/
theorem norm_posPartVec_sub_le {p : ℕ} (u v : EuclideanSpace ℝ (Fin p)) :
    ‖posPartVec u - posPartVec v‖ ≤ ‖u - v‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  simp only [EuclideanSpace.real_norm_sq_eq, PiLp.sub_apply, posPartVec_apply]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← sq_abs (max (u i) 0 - max (v i) 0), ← sq_abs (u i - v i)]
  exact (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr (abs_max_zero_sub_le (u i) (v i))

/-- The Euclidean norm of `posPartVec v` is at most `‖v‖`. -/
theorem norm_posPartVec_le {p : ℕ} (v : EuclideanSpace ℝ (Fin p)) :
    ‖posPartVec v‖ ≤ ‖v‖ := by
  simpa only [posPartVec_zero, sub_zero] using norm_posPartVec_sub_le v 0

/-- Monotonicity of inner product with a nonnegative vector `lam`. -/
theorem inner_posPartVec_mono {p : ℕ} {lam u v : EuclideanSpace ℝ (Fin p)}
    (hlam : ∀ i, 0 ≤ lam i) (huv : ∀ i, u i ≤ v i) :
    ⟪lam, u⟫_ℝ ≤ ⟪lam, v⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (huv i) (hlam i)

/-- Each coordinate of a Euclidean vector is bounded above by its Euclidean norm. -/
theorem apply_le_norm_euclidean {p : ℕ} (v : EuclideanSpace ℝ (Fin p)) (i : Fin p) :
    v i ≤ ‖v‖ := by
  have hsq : (v i) ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (v j)) (Finset.mem_univ i)
  have hle : |v i| ≤ ‖v‖ := (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp (by simpa using hsq)
  exact (le_abs_self (v i)).trans hle

/-- For a nonnegative vector `v : EuclideanSpace ℝ (Fin p)`, `‖v‖ ≤ ∑ i, v i`. -/
theorem norm_le_sum_of_nonneg {p : ℕ} {v : EuclideanSpace ℝ (Fin p)} (hv : ∀ i, 0 ≤ v i) :
    ‖v‖ ≤ ∑ i : Fin p, v i := by
  rw [← sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun i _ ↦ hv i)]
  rw [EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ hv i

/-- Cauchy–Schwarz `ℓ¹`/`ℓ²` bound: `∑ i : Fin p, |v i| ≤ √(p : ℝ) * ‖v‖`. -/
theorem sum_abs_le_sqrt_mul_norm {p : ℕ} (v : EuclideanSpace ℝ (Fin p)) :
    ∑ i : Fin p, |v i| ≤ √(p : ℝ) * ‖v‖ := by
  let ones : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  let absV : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 (fun i ↦ |v i|)
  have hcs : ⟪ones, absV⟫_ℝ ≤ ‖ones‖ * ‖absV‖ := real_inner_le_norm ones absV
  have hinner : ⟪ones, absV⟫_ℝ = ∑ i : Fin p, |v i| := by
    simp [PiLp.inner_apply, ones, absV]
  have hones : ‖ones‖ = √(p : ℝ) := by
    rw [EuclideanSpace.norm_eq]
    simp [ones]
  have habsV : ‖absV‖ = ‖v‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    simp [EuclideanSpace.real_norm_sq_eq, absV]
  simpa only [hinner, hones, habsV] using hcs

end PosPartVec

/-! ### Constrained online convex optimization metrics and offline benchmarks -/

section Metrics

/-- Optimal fixed feasible decision `xStar ∈ C` minimizing `∑ t < T, f t x` subject to
`g t x ≤ 0` coordinatewise for all `t < T`. -/
def IsOfflineOpt {E : Type*} (C : Set E) {p : ℕ} (f : ℕ → E → ℝ)
    (g : ℕ → E → EuclideanSpace ℝ (Fin p)) (T : ℕ) (xStar : E) : Prop :=
  xStar ∈ C ∧ (∀ t < T, ∀ i : Fin p, g t xStar i ≤ 0) ∧
    ∀ y ∈ C, (∀ t < T, ∀ i : Fin p, g t y i ≤ 0) →
      ∑ t ∈ Finset.range T, f t xStar ≤ ∑ t ∈ Finset.range T, f t y

/-- Unfolding characterization of `IsOfflineOpt`. -/
theorem isOfflineOpt_def {E : Type*} (C : Set E) {p : ℕ} (f : ℕ → E → ℝ)
    (g : ℕ → E → EuclideanSpace ℝ (Fin p)) (T : ℕ) (xStar : E) :
    IsOfflineOpt C f g T xStar ↔
      xStar ∈ C ∧ (∀ t < T, ∀ i : Fin p, g t xStar i ≤ 0) ∧
        ∀ y ∈ C, (∀ t < T, ∀ i : Fin p, g t y i ≤ 0) →
          ∑ t ∈ Finset.range T, f t xStar ≤ ∑ t ∈ Finset.range T, f t y :=
  Iff.rfl

/-- Static regret `∑ t < T, (f t (x t) - f t xStar)` relative to benchmark `xStar`. -/
def regret {E : Type*} (f : ℕ → E → ℝ) (x : ℕ → E) (xStar : E) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.range T, (f t (x t) - f t xStar)

/-- Definitional unfolding of `regret`. -/
theorem regret_def {E : Type*} (f : ℕ → E → ℝ) (x : ℕ → E) (xStar : E) (T : ℕ) :
    regret f x xStar T = ∑ t ∈ Finset.range T, (f t (x t) - f t xStar) :=
  rfl

/-- Cumulative constraint violation `∑ t < T, g t (x t) i` for coordinate `i : Fin p`. -/
def violation {E : Type*} {p : ℕ} (g : ℕ → E → EuclideanSpace ℝ (Fin p))
    (x : ℕ → E) (T : ℕ) (i : Fin p) : ℝ :=
  ∑ t ∈ Finset.range T, g t (x t) i

/-- Definitional unfolding of `violation`. -/
theorem violation_def {E : Type*} {p : ℕ} (g : ℕ → E → EuclideanSpace ℝ (Fin p))
    (x : ℕ → E) (T : ℕ) (i : Fin p) :
    violation g x T i = ∑ t ∈ Finset.range T, g t (x t) i :=
  rfl

/-- Long-term budget regret `∑ t < T, (f t (x t) - f t xSharp)` relative to a long-term
budget benchmark `xSharp`. -/
def cautiousRegret {E : Type*} (f : ℕ → E → ℝ) (x : ℕ → E) (xSharp : E) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.range T, (f t (x t) - f t xSharp)

/-- Definitional unfolding of `cautiousRegret`. -/
theorem cautiousRegret_def {E : Type*} (f : ℕ → E → ℝ) (x : ℕ → E) (xSharp : E) (T : ℕ) :
    cautiousRegret f x xSharp T = ∑ t ∈ Finset.range T, (f t (x t) - f t xSharp) :=
  rfl

/-- Optimal fixed long-term budget decision `xSharp ∈ C` minimizing `∑ t < T, f t x` subject to
`∑ t < T, g t x i ≤ 0` for each `i : Fin p`. -/
def IsBudgetOpt {E : Type*} (C : Set E) {p : ℕ} (f : ℕ → E → ℝ)
    (g : ℕ → E → EuclideanSpace ℝ (Fin p)) (T : ℕ) (xSharp : E) : Prop :=
  xSharp ∈ C ∧ (∀ i : Fin p, ∑ t ∈ Finset.range T, g t xSharp i ≤ 0) ∧
    ∀ y ∈ C, (∀ i : Fin p, ∑ t ∈ Finset.range T, g t y i ≤ 0) →
      ∑ t ∈ Finset.range T, f t xSharp ≤ ∑ t ∈ Finset.range T, f t y

/-- Unfolding characterization of `IsBudgetOpt`. -/
theorem isBudgetOpt_def {E : Type*} (C : Set E) {p : ℕ} (f : ℕ → E → ℝ)
    (g : ℕ → E → EuclideanSpace ℝ (Fin p)) (T : ℕ) (xSharp : E) :
    IsBudgetOpt C f g T xSharp ↔
      xSharp ∈ C ∧ (∀ i : Fin p, ∑ t ∈ Finset.range T, g t xSharp i ≤ 0) ∧
        ∀ y ∈ C, (∀ i : Fin p, ∑ t ∈ Finset.range T, g t y i ≤ 0) →
          ∑ t ∈ Finset.range T, f t xSharp ≤ ∑ t ∈ Finset.range T, f t y :=
  Iff.rfl

/-- Dynamic regret `∑ t < T, (f t (x t) - f t (xDyn t))` against a dynamic comparator sequence
`xDyn`. -/
def dynamicRegret {E : Type*} (f : ℕ → E → ℝ) (x xDyn : ℕ → E) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.range T, (f t (x t) - f t (xDyn t))

/-- Definitional unfolding of `dynamicRegret`. -/
theorem dynamicRegret_def {E : Type*} (f : ℕ → E → ℝ) (x xDyn : ℕ → E) (T : ℕ) :
    dynamicRegret f x xDyn T = ∑ t ∈ Finset.range T, (f t (x t) - f t (xDyn t)) :=
  rfl

/-- Sequence of per-round optimal feasible decisions `xDyn t ∈ C` for `t < T`. -/
def IsDynamicOpt {E : Type*} (C : Set E) {p : ℕ} (f : ℕ → E → ℝ)
    (g : ℕ → E → EuclideanSpace ℝ (Fin p)) (T : ℕ) (xDyn : ℕ → E) : Prop :=
  ∀ t < T, xDyn t ∈ C ∧ (∀ i : Fin p, g t (xDyn t) i ≤ 0) ∧
    ∀ y ∈ C, (∀ i : Fin p, g t y i ≤ 0) → f t (xDyn t) ≤ f t y

/-- Unfolding characterization of `IsDynamicOpt`. -/
theorem isDynamicOpt_def {E : Type*} (C : Set E) {p : ℕ} (f : ℕ → E → ℝ)
    (g : ℕ → E → EuclideanSpace ℝ (Fin p)) (T : ℕ) (xDyn : ℕ → E) :
    IsDynamicOpt C f g T xDyn ↔
      ∀ t < T, xDyn t ∈ C ∧ (∀ i : Fin p, g t (xDyn t) i ≤ 0) ∧
        ∀ y ∈ C, (∀ i : Fin p, g t y i ≤ 0) → f t (xDyn t) ≤ f t y :=
  Iff.rfl

/-- Dynamic constraint violation `‖[∑ t < T, g t (x t)]_+‖`. -/
noncomputable def dynamicViolation {E : Type*} {p : ℕ}
    (g : ℕ → E → EuclideanSpace ℝ (Fin p)) (x : ℕ → E) (T : ℕ) : ℝ :=
  ‖posPartVec (WithLp.toLp 2 (violation g x T))‖

/-- Definitional unfolding of `dynamicViolation`. -/
theorem dynamicViolation_def {E : Type*} {p : ℕ}
    (g : ℕ → E → EuclideanSpace ℝ (Fin p)) (x : ℕ → E) (T : ℕ) :
    dynamicViolation g x T = ‖posPartVec (WithLp.toLp 2 (violation g x T))‖ :=
  rfl

/-- Static regret is bounded above by cautious/budget regret. -/
theorem regret_le_cautiousRegret {E : Type*} {C : Set E} {p : ℕ} {f : ℕ → E → ℝ}
    {g : ℕ → E → EuclideanSpace ℝ (Fin p)} {x : ℕ → E} {xStar xSharp : E} {T : ℕ}
    (hStar : IsOfflineOpt C f g T xStar) (hSharp : IsBudgetOpt C f g T xSharp) :
    regret f x xStar T ≤ cautiousRegret f x xSharp T := by
  have hfeas : ∀ i : Fin p, ∑ t ∈ Finset.range T, g t xStar i ≤ 0 := fun i ↦
    Finset.sum_nonpos fun t ht ↦ hStar.2.1 t (Finset.mem_range.mp ht) i
  have hobj : ∑ t ∈ Finset.range T, f t xSharp ≤ ∑ t ∈ Finset.range T, f t xStar :=
    hSharp.2.2 xStar hStar.1 hfeas
  simp only [regret_def, cautiousRegret_def, Finset.sum_sub_distrib]
  linarith

/-- Static regret is bounded above by dynamic regret. -/
theorem regret_le_dynamicRegret {E : Type*} {C : Set E} {p : ℕ} {f : ℕ → E → ℝ}
    {g : ℕ → E → EuclideanSpace ℝ (Fin p)} {x xDyn : ℕ → E} {xStar : E} {T : ℕ}
    (hStar : IsOfflineOpt C f g T xStar) (hDyn : IsDynamicOpt C f g T xDyn) :
    regret f x xStar T ≤ dynamicRegret f x xDyn T := by
  rw [regret_def, dynamicRegret_def]
  refine Finset.sum_le_sum fun t ht ↦ ?_
  have htT : t < T := Finset.mem_range.mp ht
  have hft : f t (xDyn t) ≤ f t xStar :=
    (hDyn t htT).2.2 xStar hStar.1 fun i ↦ hStar.2.1 t htT i
  linarith

/-- Coordinatewise violation upper bounds `violation g x T i ≤ B` (`0 ≤ B`) imply the Euclidean
dynamic constraint violation bound `dynamicViolation g x T ≤ √(p : ℝ) * B`. -/
theorem dynamicViolation_le_of_violation_le {E : Type*} {p : ℕ}
    {g : ℕ → E → EuclideanSpace ℝ (Fin p)} {x : ℕ → E} {T : ℕ} {B : ℝ}
    (hB : 0 ≤ B) (hvio : ∀ i : Fin p, violation g x T i ≤ B) :
    dynamicViolation g x T ≤ √(p : ℝ) * B := by
  rw [dynamicViolation_def, ← sq_le_sq₀ (norm_nonneg _) (by positivity),
    EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
  have hcoord : ∀ i : Fin p, (posPartVec (WithLp.toLp 2 (violation g x T)) i) ^ 2 ≤ B ^ 2 := by
    intro i
    have h0 : 0 ≤ posPartVec (WithLp.toLp 2 (violation g x T)) i := posPartVec_nonneg _ i
    have hle : posPartVec (WithLp.toLp 2 (violation g x T)) i ≤ B :=
      max_le (hvio i) hB
    exact sq_le_sq' (by linarith) hle
  calc
    ∑ i : Fin p, (posPartVec (WithLp.toLp 2 (violation g x T)) i) ^ 2
        ≤ ∑ _i : Fin p, B ^ 2 := Finset.sum_le_sum fun i _ ↦ hcoord i
    _ = (p : ℝ) * B ^ 2 := by simp

end Metrics

/-! ### Standing assumptions and existence of an offline optimum -/

section Assumptions

/-- Bounded diameter `D > 0` for `C`: `∀ x ∈ C, ∀ y ∈ C, ‖x - y‖ ≤ D`. -/
def HasBoundedDiam {E : Type*} [NormedAddCommGroup E] (C : Set E) (D : ℝ) : Prop :=
  0 < D ∧ ∀ x ∈ C, ∀ y ∈ C, ‖x - y‖ ≤ D

/-- Unfolding characterization of `HasBoundedDiam`. -/
theorem hasBoundedDiam_def {E : Type*} [NormedAddCommGroup E] (C : Set E) (D : ℝ) :
    HasBoundedDiam C D ↔ 0 < D ∧ ∀ x ∈ C, ∀ y ∈ C, ‖x - y‖ ≤ D :=
  Iff.rfl

/-- A set with bounded diameter `D` is bounded in the bornology. -/
theorem HasBoundedDiam.isBounded {E : Type*} [NormedAddCommGroup E] {C : Set E} {D : ℝ}
    (hD : HasBoundedDiam C D) : Bornology.IsBounded C := by
  rcases C.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact Bornology.isBounded_empty
  · exact Metric.isBounded_closedBall.subset fun x hx ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact hD.2 x hx x₀ hx₀

/-- Standing convexity and subgradient norm bounds (`κf, κg > 0`) on `[0, T)`. -/
def HasBoundedSubgrad {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p : ℕ} (C : Set E) (f : ℕ → E → ℝ) (g : ℕ → E → EuclideanSpace ℝ (Fin p))
    (T : ℕ) (κf κg : ℝ) : Prop :=
  0 < κf ∧ 0 < κg ∧
    ∀ t < T, ConvexOn ℝ Set.univ (f t) ∧
      (∀ i, ConvexOn ℝ Set.univ (fun x ↦ g t x i)) ∧
      ∀ x ∈ C, (∀ u ∈ Optimization.hilbertSubdiff (f t) x, ‖u‖ ≤ κf) ∧
        ∀ i, ∀ v ∈ Optimization.hilbertSubdiff (fun z ↦ g t z i) x, ‖v‖ ≤ κg

/-- Unfolding characterization of `HasBoundedSubgrad`. -/
theorem hasBoundedSubgrad_def {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p : ℕ} (C : Set E) (f : ℕ → E → ℝ) (g : ℕ → E → EuclideanSpace ℝ (Fin p))
    (T : ℕ) (κf κg : ℝ) :
    HasBoundedSubgrad C f g T κf κg ↔
      0 < κf ∧ 0 < κg ∧
        ∀ t < T, ConvexOn ℝ Set.univ (f t) ∧
          (∀ i, ConvexOn ℝ Set.univ (fun x ↦ g t x i)) ∧
          ∀ x ∈ C, (∀ u ∈ Optimization.hilbertSubdiff (f t) x, ‖u‖ ≤ κf) ∧
            ∀ i, ∀ v ∈ Optimization.hilbertSubdiff (fun z ↦ g t z i) x, ‖v‖ ≤ κg :=
  Iff.rfl

/-- Strict feasibility (Slater's condition): there exist `ε₀ > 0` and `xHat ∈ C` such that
`g t xHat i ≤ -ε₀` for all `t < T` and `i : Fin p`. -/
def HasSlaterPoint {E : Type*} {p : ℕ} (C : Set E) (g : ℕ → E → EuclideanSpace ℝ (Fin p))
    (T : ℕ) (ε₀ : ℝ) (xHat : E) : Prop :=
  0 < ε₀ ∧ xHat ∈ C ∧ ∀ t < T, ∀ i : Fin p, g t xHat i ≤ -ε₀

/-- Unfolding characterization of `HasSlaterPoint`. -/
theorem hasSlaterPoint_def {E : Type*} {p : ℕ} (C : Set E)
    (g : ℕ → E → EuclideanSpace ℝ (Fin p)) (T : ℕ) (ε₀ : ℝ) (xHat : E) :
    HasSlaterPoint C g T ε₀ xHat ↔
      0 < ε₀ ∧ xHat ∈ C ∧ ∀ t < T, ∀ i : Fin p, g t xHat i ≤ -ε₀ :=
  Iff.rfl

/-- Global conservative lower model assumption: for all `t < T` and `x ∈ C`, `F t x` and
`G t x · i` are globally convex lower approximations agreeing at `x`, with `‖G t x y‖ ≤ νg`
for `y ∈ C`. -/
def IsGlobalLowerModel {E : Type*} [AddCommMonoid E] [Module ℝ E] {p : ℕ}
    (C : Set E) (f : ℕ → E → ℝ) (g : ℕ → E → EuclideanSpace ℝ (Fin p))
    (F : ℕ → E → E → ℝ) (G : ℕ → E → E → EuclideanSpace ℝ (Fin p))
    (T : ℕ) (νg : ℝ) : Prop :=
  0 < νg ∧ ∀ t < T, ∀ x ∈ C,
    ConvexOn ℝ Set.univ (F t x) ∧
    (∀ y : E, F t x y ≤ f t y) ∧
    F t x x = f t x ∧
    (∀ i : Fin p, ConvexOn ℝ Set.univ (fun y ↦ G t x y i) ∧
      (∀ y : E, G t x y i ≤ g t y i) ∧
      G t x x i = g t x i) ∧
    (∀ y ∈ C, ‖G t x y‖ ≤ νg)

/-- Unfolding characterization of `IsGlobalLowerModel`. -/
theorem isGlobalLowerModel_def {E : Type*} [AddCommMonoid E] [Module ℝ E] {p : ℕ}
    (C : Set E) (f : ℕ → E → ℝ) (g : ℕ → E → EuclideanSpace ℝ (Fin p))
    (F : ℕ → E → E → ℝ) (G : ℕ → E → E → EuclideanSpace ℝ (Fin p))
    (T : ℕ) (νg : ℝ) :
    IsGlobalLowerModel C f g F G T νg ↔
      0 < νg ∧ ∀ t < T, ∀ x ∈ C,
        ConvexOn ℝ Set.univ (F t x) ∧
        (∀ y : E, F t x y ≤ f t y) ∧
        F t x x = f t x ∧
        (∀ i : Fin p, ConvexOn ℝ Set.univ (fun y ↦ G t x y i) ∧
          (∀ y : E, G t x y i ≤ g t y i) ∧
          G t x x i = g t x i) ∧
        (∀ y ∈ C, ‖G t x y‖ ≤ νg) :=
  Iff.rfl

/-- Local conservative lower model condition (domination restricted to `y ∈ C`). -/
def IsLocalLowerModel {E : Type*} [AddCommMonoid E] [Module ℝ E] {p : ℕ}
    (C : Set E) (f : ℕ → E → ℝ) (g : ℕ → E → EuclideanSpace ℝ (Fin p))
    (F : ℕ → E → E → ℝ) (G : ℕ → E → E → EuclideanSpace ℝ (Fin p))
    (T : ℕ) (νg : ℝ) : Prop :=
  0 < νg ∧ ∀ t < T, ∀ x ∈ C,
    ConvexOn ℝ Set.univ (F t x) ∧
    (∀ y ∈ C, F t x y ≤ f t y) ∧
    F t x x = f t x ∧
    (∀ i : Fin p, ConvexOn ℝ Set.univ (fun y ↦ G t x y i) ∧
      (∀ y ∈ C, G t x y i ≤ g t y i) ∧
      G t x x i = g t x i) ∧
    (∀ y ∈ C, ‖G t x y‖ ≤ νg)

/-- Unfolding characterization of `IsLocalLowerModel`. -/
theorem isLocalLowerModel_def {E : Type*} [AddCommMonoid E] [Module ℝ E] {p : ℕ}
    (C : Set E) (f : ℕ → E → ℝ) (g : ℕ → E → EuclideanSpace ℝ (Fin p))
    (F : ℕ → E → E → ℝ) (G : ℕ → E → E → EuclideanSpace ℝ (Fin p))
    (T : ℕ) (νg : ℝ) :
    IsLocalLowerModel C f g F G T νg ↔
      0 < νg ∧ ∀ t < T, ∀ x ∈ C,
        ConvexOn ℝ Set.univ (F t x) ∧
        (∀ y ∈ C, F t x y ≤ f t y) ∧
        F t x x = f t x ∧
        (∀ i : Fin p, ConvexOn ℝ Set.univ (fun y ↦ G t x y i) ∧
          (∀ y ∈ C, G t x y i ≤ g t y i) ∧
          G t x x i = g t x i) ∧
        (∀ y ∈ C, ‖G t x y‖ ≤ νg) :=
  Iff.rfl

/-- Every global lower model is a local lower model. -/
theorem IsGlobalLowerModel.isLocalLowerModel {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {p : ℕ} {C : Set E} {f : ℕ → E → ℝ} {g : ℕ → E → EuclideanSpace ℝ (Fin p)}
    {F : ℕ → E → E → ℝ} {G : ℕ → E → E → EuclideanSpace ℝ (Fin p)} {T : ℕ} {νg : ℝ}
    (h : IsGlobalLowerModel C f g F G T νg) :
    IsLocalLowerModel C f g F G T νg := by
  refine ⟨h.1, fun t ht x hx ↦ ?_⟩
  have hm := h.2 t ht x hx
  refine ⟨hm.1, fun y _ ↦ hm.2.1 y, hm.2.2.1, fun i ↦ ?_, hm.2.2.2.2⟩
  have hmi := hm.2.2.2.1 i
  exact ⟨hmi.1, fun y _ ↦ hmi.2.1 y, hmi.2.2⟩

/-- Existence of an offline optimal feasible decision `xStar` on a closed bounded set `C`
in finite dimensions under Slater's condition and convex losses/constraints. -/
theorem exists_offlineOpt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {C : Set E} {p : ℕ} {f : ℕ → E → ℝ}
    {g : ℕ → E → EuclideanSpace ℝ (Fin p)} {T : ℕ} {D κf κg ε₀ : ℝ} {xHat : E}
    (hC_closed : IsClosed C) (hD : HasBoundedDiam C D)
    (hSub : HasBoundedSubgrad C f g T κf κg) (hSlater : HasSlaterPoint C g T ε₀ xHat) :
    ∃ xStar, IsOfflineOpt C f g T xStar := by
  let S : Set E := C ∩ {x | ∀ t < T, ∀ i : Fin p, g t x i ≤ 0}
  have hS_closed : IsClosed S := by
    have hEq : {x : E | ∀ t < T, ∀ i : Fin p, g t x i ≤ 0} =
        ⋂ t ∈ Finset.range T, ⋂ i : Fin p, (fun x ↦ g t x i) ⁻¹' Iic 0 := by
      ext x
      simp only [mem_ofPred_eq, mem_iInter, Finset.mem_range, mem_preimage, mem_Iic]
    rw [show S = C ∩ _ from rfl, hEq]
    refine hC_closed.inter (isClosed_biInter fun t ht ↦ isClosed_iInter fun i ↦ ?_)
    have hcont : Continuous (fun x ↦ g t x i) :=
      continuousOn_univ.mp
        ((hSub.2.2 t (Finset.mem_range.mp ht)).2.1 i |>.continuousOn isOpen_univ)
    exact isClosed_Iic.preimage hcont
  have hS_comp : IsCompact S :=
    Metric.isCompact_of_isClosed_isBounded hS_closed (hD.isBounded.subset inter_subset_left)
  have hS_ne : S.Nonempty := ⟨xHat, hSlater.2.1, fun t ht i ↦
    (hSlater.2.2 t ht i).trans (neg_nonpos.mpr hSlater.1.le)⟩
  have hObj_cont_le : ∀ n ≤ T, ContinuousOn (fun x ↦ ∑ t ∈ Finset.range n, f t x) S := by
    intro n hn
    induction n with
    | zero => simp [continuousOn_const]
    | succ k ih =>
      have hsum : (fun x ↦ ∑ t ∈ Finset.range (k + 1), f t x) =
          fun x ↦ (∑ t ∈ Finset.range k, f t x) + f k x := by
        ext x
        exact Finset.sum_range_succ (fun t ↦ f t x) k
      rw [hsum]
      have hfk : ContinuousOn (f k) S :=
        ((hSub.2.2 k (by omega)).1.continuousOn isOpen_univ).mono (subset_univ S)
      exact (ih (by omega)).add hfk
  have hObj_cont : ContinuousOn (fun x ↦ ∑ t ∈ Finset.range T, f t x) S :=
    hObj_cont_le T le_rfl
  obtain ⟨xStar, hxStar, hmin⟩ := hS_comp.exists_isMinOn hS_ne hObj_cont
  refine ⟨xStar, hxStar.1, hxStar.2, fun y hyC hyFeas ↦ ?_⟩
  exact hmin ⟨hyC, hyFeas⟩

end Assumptions

/-! ### Augmented Lagrangian, proximal step, and delayed MALM trajectory -/

section AugLagAndMalm

/-- Model-based augmented Lagrangian `F x + (1 / (2 * σ)) * (‖[lam + σ • G x]_+‖^2 - ‖lam‖^2)`. -/
noncomputable def augLag {E : Type*} {p : ℕ} (F : E → ℝ)
    (G : E → EuclideanSpace ℝ (Fin p)) (σ : ℝ) (x : E)
    (lam : EuclideanSpace ℝ (Fin p)) : ℝ :=
  F x + (1 / (2 * σ)) * (‖posPartVec (lam + σ • G x)‖ ^ 2 - ‖lam‖ ^ 2)

/-- Definitional unfolding of `augLag`. -/
theorem augLag_def {E : Type*} {p : ℕ} (F : E → ℝ)
    (G : E → EuclideanSpace ℝ (Fin p)) (σ : ℝ) :
    augLag F G σ = fun x lam ↦
      F x + (1 / (2 * σ)) * (‖posPartVec (lam + σ • G x)‖ ^ 2 - ‖lam‖ ^ 2) :=
  rfl

/-- Pointwise evaluation of `augLag`. -/
@[simp, grind =]
theorem augLag_apply {E : Type*} {p : ℕ} (F : E → ℝ)
    (G : E → EuclideanSpace ℝ (Fin p)) (σ : ℝ) (x : E)
    (lam : EuclideanSpace ℝ (Fin p)) :
    augLag F G σ x lam =
      F x + (1 / (2 * σ)) * (‖posPartVec (lam + σ • G x)‖ ^ 2 - ‖lam‖ ^ 2) :=
  rfl

/-- Proximal augmented Lagrangian subproblem objective
`x ↦ augLag F G σ x lam + (α / 2) * ‖x - xRef‖ ^ 2`. -/
noncomputable def augLagProxObj {E : Type*} [NormedAddCommGroup E] {p : ℕ}
    (F : E → ℝ) (G : E → EuclideanSpace ℝ (Fin p)) (σ α : ℝ)
    (xRef : E) (lam : EuclideanSpace ℝ (Fin p)) (x : E) : ℝ :=
  augLag F G σ x lam + (α / 2) * ‖x - xRef‖ ^ 2

/-- Definitional unfolding of `augLagProxObj`. -/
theorem augLagProxObj_def {E : Type*} [NormedAddCommGroup E] {p : ℕ}
    (F : E → ℝ) (G : E → EuclideanSpace ℝ (Fin p)) (σ α : ℝ)
    (xRef : E) (lam : EuclideanSpace ℝ (Fin p)) :
    augLagProxObj F G σ α xRef lam = fun x ↦
      augLag F G σ x lam + (α / 2) * ‖x - xRef‖ ^ 2 :=
  rfl

/-- Pointwise evaluation of `augLagProxObj`. -/
@[simp, grind =]
theorem augLagProxObj_apply {E : Type*} [NormedAddCommGroup E] {p : ℕ}
    (F : E → ℝ) (G : E → EuclideanSpace ℝ (Fin p)) (σ α : ℝ)
    (xRef : E) (lam : EuclideanSpace ℝ (Fin p)) (x : E) :
    augLagProxObj F G σ α xRef lam x =
      augLag F G σ x lam + (α / 2) * ‖x - xRef‖ ^ 2 :=
  rfl

/-- Convexity of `x ↦ augLag F G σ x lam` on `X` when `0 ≤ σ`, `F` is convex on `X`, and each
coordinate `x ↦ G x i` is convex on `X`. -/
theorem convexOn_augLag {E : Type*} [AddCommMonoid E] [Module ℝ E] {p : ℕ} {X : Set E}
    {F : E → ℝ} {G : E → EuclideanSpace ℝ (Fin p)} {σ : ℝ}
    (lam : EuclideanSpace ℝ (Fin p)) (hσ : 0 ≤ σ) (hF : ConvexOn ℝ X F)
    (hG : ∀ i, ConvexOn ℝ X (fun x ↦ G x i)) :
    ConvexOn ℝ X (fun x ↦ augLag F G σ x lam) := by
  have hX : Convex ℝ X := hF.1
  have hposSq : ConvexOn ℝ X (fun x ↦ ‖posPartVec (lam + σ • G x)‖ ^ 2) := by
    refine ⟨hX, fun x hx y hy a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul, EuclideanSpace.real_norm_sq_eq]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [posPartVec_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hi_conv : ConvexOn ℝ X (fun z ↦ max (lam i + σ * G z i) 0) :=
      Optimization.convexOn_posPart_comp ((convexOn_const (lam i) hX).add ((hG i).smul hσ))
    have hmax : max (lam i + σ * G (a • x + b • y) i) 0 ≤
        a * max (lam i + σ * G x i) 0 + b * max (lam i + σ * G y i) 0 := by
      simpa only [smul_eq_mul] using hi_conv.2 hx hy ha hb hab
    set u := max (lam i + σ * G x i) 0
    set v := max (lam i + σ * G y i) 0
    set w := max (lam i + σ * G (a • x + b • y) i) 0
    have hw0 : 0 ≤ w := le_max_right _ _
    have hsq1 : w ^ 2 ≤ (a * u + b * v) ^ 2 :=
      pow_le_pow_left₀ hw0 hmax 2
    have hsq2 : (a * u + b * v) ^ 2 ≤ a * u ^ 2 + b * v ^ 2 := by
      have ha_sub : 1 - a = b := by linarith
      have hdiff : a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2 = a * b * (u - v) ^ 2 := by
        rw [← ha_sub]
        ring
      have hnonneg : 0 ≤ a * b * (u - v) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
      linarith
    exact hsq1.trans hsq2
  have hpen : ConvexOn ℝ X
      (fun x ↦ (1 / (2 * σ)) * (‖posPartVec (lam + σ • G x)‖ ^ 2 - ‖lam‖ ^ 2)) :=
    (hposSq.sub (concaveOn_const (‖lam‖ ^ 2) hX)).smul (by positivity)
  exact hF.add hpen

/-- `α`-strong convexity of `augLagProxObj F G σ α xRef lam` on `X` when `0 ≤ σ` and `0 ≤ α`. -/
theorem strongConvexOn_augLagProxObj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p : ℕ} {X : Set E} {F : E → ℝ} {G : E → EuclideanSpace ℝ (Fin p)} {σ α : ℝ}
    (xRef : E) (lam : EuclideanSpace ℝ (Fin p)) (hσ : 0 ≤ σ) (hα : 0 ≤ α)
    (hF : ConvexOn ℝ X F) (hG : ∀ i, ConvexOn ℝ X (fun x ↦ G x i)) :
    StrongConvexOn X α (augLagProxObj F G σ α xRef lam) := by
  have haug := convexOn_augLag lam hσ hF hG
  have hquad := Optimization.strongConvexOn_norm_sub_sq hF.1 xRef
  refine ⟨hF.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h1 := haug.2 hx hy ha hb hab
  have h2 := hquad.2 hx hy ha hb hab
  simp only [augLagProxObj_apply, smul_eq_mul] at h1 h2 ⊢
  nlinarith

private lemma continuous_augLagProxObj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {p : ℕ} {F : E → ℝ} {G : E → EuclideanSpace ℝ (Fin p)}
    (σ α : ℝ) (xRef : E) (lam : EuclideanSpace ℝ (Fin p))
    (hF : ConvexOn ℝ Set.univ F) (hG : ∀ i, ConvexOn ℝ Set.univ (fun x ↦ G x i)) :
    Continuous (augLagProxObj F G σ α xRef lam) := by
  have hF_cont : Continuous F :=
    continuousOn_univ.mp (hF.continuousOn isOpen_univ)
  have hG_cont : Continuous G := by
    have hpi : Continuous (fun x i ↦ G x i) :=
      continuous_pi fun i ↦
        continuousOn_univ.mp ((hG i).continuousOn isOpen_univ)
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin p ↦ ℝ)).symm.continuous.comp hpi
  have hpos_cont : Continuous (fun x ↦ posPartVec (lam + σ • G x)) := by
    have hpi : Continuous (fun x i ↦ max (lam i + σ * G x i) 0) :=
      continuous_pi fun i ↦ by
        have hgi : Continuous (fun x ↦ G x i) :=
          continuousOn_univ.mp ((hG i).continuousOn isOpen_univ)
        exact (continuous_const.add (continuous_const.mul hgi)).max continuous_const
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin p ↦ ℝ)).symm.continuous.comp hpi
  simp only [augLagProxObj_def, augLag_def]
  exact (hF_cont.add (continuous_const.mul
    ((hpos_cont.norm.pow 2).sub continuous_const))).add
      (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2))

private lemma eq_of_isMinOn_of_strictConvexOn {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {X : Set E} {φ : E → ℝ} {x₁ x₂ : E}
    (hφ : StrictConvexOn ℝ X φ) (hx₁ : x₁ ∈ X) (hx₂ : x₂ ∈ X)
    (hmin₁ : IsMinOn φ X x₁) (hmin₂ : IsMinOn φ X x₂) :
    x₁ = x₂ := by
  by_contra hne
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hsum : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have hmid : (1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂ ∈ X :=
    hφ.1 hx₁ hx₂ hhalf.le hhalf.le hsum
  have hlt := hφ.2 hx₁ hx₂ hne hhalf hhalf hsum
  simp only [smul_eq_mul] at hlt
  have hle₁ : φ x₁ ≤ φ ((1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂) := hmin₁ hmid
  have hle₂ : φ x₁ ≤ φ x₂ := hmin₁ hx₂
  have hle₃ : φ x₂ ≤ φ x₁ := hmin₂ hx₁
  linarith

/-- Existence and uniqueness of the proximal augmented Lagrangian minimizer on a nonempty closed
bounded convex set `C` in a finite-dimensional real inner product space when `0 ≤ σ` and
`0 < α`. -/
theorem existsUnique_isMinOn_augLagProxObj {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {p : ℕ} {C : Set E}
    {F : E → ℝ} {G : E → EuclideanSpace ℝ (Fin p)} {σ α : ℝ}
    (xRef : E) (lam : EuclideanSpace ℝ (Fin p))
    (hC_closed : IsClosed C) (hC_bdd : Bornology.IsBounded C)
    (hC_ne : C.Nonempty) (hC_conv : Convex ℝ C)
    (hσ : 0 ≤ σ) (hα : 0 < α)
    (hF : ConvexOn ℝ Set.univ F) (hG : ∀ i, ConvexOn ℝ Set.univ (fun x ↦ G x i)) :
    ∃! w, w ∈ C ∧ IsMinOn (augLagProxObj F G σ α xRef lam) C w := by
  have hcomp : IsCompact C := Metric.isCompact_of_isClosed_isBounded hC_closed hC_bdd
  have hcont : ContinuousOn (augLagProxObj F G σ α xRef lam) C :=
    (continuous_augLagProxObj σ α xRef lam hF hG).continuousOn
  obtain ⟨w, hw, hmin⟩ := hcomp.exists_isMinOn hC_ne hcont
  refine ⟨w, ⟨hw, hmin⟩, fun x ⟨hx, hmin_x⟩ ↦ ?_⟩
  have hFC : ConvexOn ℝ C F := hF.subset (subset_univ C) hC_conv
  have hGC : ∀ i, ConvexOn ℝ C (fun z ↦ G z i) := fun i ↦ (hG i).subset (subset_univ C) hC_conv
  have hstrict : StrictConvexOn ℝ C (augLagProxObj F G σ α xRef lam) :=
    (strongConvexOn_augLagProxObj xRef lam hσ hα.le hFC hGC).strictConvexOn hα
  exact eq_of_isMinOn_of_strictConvexOn hstrict hx hw hmin_x hmin

/-- Canonical proximal augmented Lagrangian step operator returning a minimizer of
`augLagProxObj F G σ α xRef lam` on `C` when one exists, and defaulting to `xRef` otherwise. -/
noncomputable def augLagProxStep {E : Type*} [NormedAddCommGroup E] {p : ℕ}
    (C : Set E) (F : E → ℝ) (G : E → EuclideanSpace ℝ (Fin p))
    (σ α : ℝ) (xRef : E) (lam : EuclideanSpace ℝ (Fin p)) : E :=
  @dite E (∃ w ∈ C, IsMinOn (augLagProxObj F G σ α xRef lam) C w)
    (Classical.propDecidable _) Classical.choose (fun _ ↦ xRef)

/-- Definitional unfolding of `augLagProxStep`. -/
theorem augLagProxStep_def {E : Type*} [NormedAddCommGroup E] {p : ℕ}
    (C : Set E) (F : E → ℝ) (G : E → EuclideanSpace ℝ (Fin p))
    (σ α : ℝ) (xRef : E) (lam : EuclideanSpace ℝ (Fin p)) :
    augLagProxStep C F G σ α xRef lam =
      @dite E (∃ w ∈ C, IsMinOn (augLagProxObj F G σ α xRef lam) C w)
        (Classical.propDecidable _) Classical.choose (fun _ ↦ xRef) :=
  rfl

/-- Whenever a minimizer on `C` exists, `augLagProxStep` lies in `C`. -/
theorem augLagProxStep_mem_of_exists {E : Type*} [NormedAddCommGroup E] {p : ℕ}
    {C : Set E} {F : E → ℝ} {G : E → EuclideanSpace ℝ (Fin p)}
    {σ α : ℝ} {xRef : E} {lam : EuclideanSpace ℝ (Fin p)}
    (h : ∃ w ∈ C, IsMinOn (augLagProxObj F G σ α xRef lam) C w) :
    augLagProxStep C F G σ α xRef lam ∈ C := by
  rw [augLagProxStep_def, dite_eq_left h]
  exact (Classical.choose_spec h).1

/-- Whenever a minimizer on `C` exists, `augLagProxStep` minimizes `augLagProxObj` on `C`. -/
theorem isMinOn_augLagProxStep_of_exists {E : Type*} [NormedAddCommGroup E] {p : ℕ}
    {C : Set E} {F : E → ℝ} {G : E → EuclideanSpace ℝ (Fin p)}
    {σ α : ℝ} {xRef : E} {lam : EuclideanSpace ℝ (Fin p)}
    (h : ∃ w ∈ C, IsMinOn (augLagProxObj F G σ α xRef lam) C w) :
    IsMinOn (augLagProxObj F G σ α xRef lam) C (augLagProxStep C F G σ α xRef lam) := by
  rw [augLagProxStep_def, dite_eq_left h]
  exact (Classical.choose_spec h).2

/-- On a nonempty closed bounded set `C` in finite dimensions with globally convex model
functions, `augLagProxStep` belongs to `C`. -/
theorem augLagProxStep_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {p : ℕ} {C : Set E} {F : E → ℝ}
    {G : E → EuclideanSpace ℝ (Fin p)} (σ α : ℝ) (xRef : E) (lam : EuclideanSpace ℝ (Fin p))
    (hC_closed : IsClosed C) (hC_bdd : Bornology.IsBounded C) (hC_ne : C.Nonempty)
    (hF : ConvexOn ℝ Set.univ F) (hG : ∀ i, ConvexOn ℝ Set.univ (fun x ↦ G x i)) :
    augLagProxStep C F G σ α xRef lam ∈ C :=
  augLagProxStep_mem_of_exists <|
    (Metric.isCompact_of_isClosed_isBounded hC_closed hC_bdd).exists_isMinOn hC_ne
      (continuous_augLagProxObj σ α xRef lam hF hG).continuousOn

/-- On a nonempty closed bounded set `C` in finite dimensions with globally convex model
functions, `augLagProxStep` minimizes `augLagProxObj` over `C`. -/
theorem isMinOn_augLagProxStep {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {p : ℕ} {C : Set E} {F : E → ℝ}
    {G : E → EuclideanSpace ℝ (Fin p)} (σ α : ℝ) (xRef : E) (lam : EuclideanSpace ℝ (Fin p))
    (hC_closed : IsClosed C) (hC_bdd : Bornology.IsBounded C) (hC_ne : C.Nonempty)
    (hF : ConvexOn ℝ Set.univ F) (hG : ∀ i, ConvexOn ℝ Set.univ (fun x ↦ G x i)) :
    IsMinOn (augLagProxObj F G σ α xRef lam) C (augLagProxStep C F G σ α xRef lam) :=
  isMinOn_augLagProxStep_of_exists <|
    (Metric.isCompact_of_isClosed_isBounded hC_closed hC_bdd).exists_isMinOn hC_ne
      (continuous_augLagProxObj σ α xRef lam hF hG).continuousOn

/-- Uniqueness identification for `augLagProxStep`: when `0 ≤ σ` and `0 < α`,
any minimizer `w ∈ C` of `augLagProxObj F G σ α xRef lam` equals `augLagProxStep`. -/
theorem augLagProxStep_eq_of_isMinOn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p : ℕ} {C : Set E} {F : E → ℝ} {G : E → EuclideanSpace ℝ (Fin p)}
    {σ α : ℝ} {xRef w : E} {lam : EuclideanSpace ℝ (Fin p)}
    (hσ : 0 ≤ σ) (hα : 0 < α)
    (hF : ConvexOn ℝ C F) (hG : ∀ i, ConvexOn ℝ C (fun x ↦ G x i))
    (hw : w ∈ C) (hmin : IsMinOn (augLagProxObj F G σ α xRef lam) C w) :
    augLagProxStep C F G σ α xRef lam = w := by
  have hex : ∃ z ∈ C, IsMinOn (augLagProxObj F G σ α xRef lam) C z := ⟨w, hw, hmin⟩
  have hstrict : StrictConvexOn ℝ C (augLagProxObj F G σ α xRef lam) :=
    (strongConvexOn_augLagProxObj xRef lam hσ hα.le hF hG).strictConvexOn hα
  exact eq_of_isMinOn_of_strictConvexOn hstrict (augLagProxStep_mem_of_exists hex) hw
    (isMinOn_augLagProxStep_of_exists hex) hmin

/-- Trajectory predicate for delayed MALM: `x t = x₀` and `lam t = 0` for `t ≤ τ`, and primal-dual
updates hold for `τ ≤ t < τ + T`. -/
def IsMalmDelayTraj {E : Type*} [NormedAddCommGroup E] {p : ℕ}
    (C : Set E) (F : ℕ → E → E → ℝ) (G : ℕ → E → E → EuclideanSpace ℝ (Fin p))
    (σ α : ℝ) (τ T : ℕ) (x₀ : E) (x : ℕ → E)
    (lam : ℕ → EuclideanSpace ℝ (Fin p)) : Prop :=
  (∀ t ≤ τ, x t = x₀ ∧ lam t = 0) ∧
  ∀ t, τ ≤ t → t < τ + T →
    x (t + 1) ∈ C ∧
    IsMinOn (augLagProxObj (F (t - τ) (x (t - τ))) (G (t - τ) (x (t - τ)))
      σ α (x (t - τ)) (lam t)) C (x (t + 1)) ∧
    lam (t + 1) = posPartVec (lam t + σ • G (t - τ) (x (t - τ)) (x (t + 1)))

/-- Unfolding characterization of `IsMalmDelayTraj`. -/
theorem isMalmDelayTraj_def {E : Type*} [NormedAddCommGroup E] {p : ℕ}
    (C : Set E) (F : ℕ → E → E → ℝ) (G : ℕ → E → E → EuclideanSpace ℝ (Fin p))
    (σ α : ℝ) (τ T : ℕ) (x₀ : E) (x : ℕ → E)
    (lam : ℕ → EuclideanSpace ℝ (Fin p)) :
    IsMalmDelayTraj C F G σ α τ T x₀ x lam ↔
      (∀ t ≤ τ, x t = x₀ ∧ lam t = 0) ∧
      ∀ t, τ ≤ t → t < τ + T →
        x (t + 1) ∈ C ∧
        IsMinOn (augLagProxObj (F (t - τ) (x (t - τ))) (G (t - τ) (x (t - τ)))
          σ α (x (t - τ)) (lam t)) C (x (t + 1)) ∧
        lam (t + 1) = posPartVec (lam t + σ • G (t - τ) (x (t - τ)) (x (t + 1))) :=
  Iff.rfl

/-- Canonical delayed MALM state sequence `(x_t, lam_t)` defined by strong recursion on `t`. -/
noncomputable def malmState {E : Type*} [NormedAddCommGroup E] {p : ℕ}
    (C : Set E) (F : ℕ → E → E → ℝ) (G : ℕ → E → E → EuclideanSpace ℝ (Fin p))
    (σ α : ℝ) (τ : ℕ) (x₀ : E) : ℕ → E × EuclideanSpace ℝ (Fin p)
  | k =>
    if hk : k ≤ τ then (x₀, 0)
    else
      let t := k - 1
      have h_t_lt : t < k := Nat.sub_lt (by omega) Nat.one_pos
      have h_t'_lt : t - τ < k := Nat.lt_of_le_of_lt (Nat.sub_le t τ) h_t_lt
      let xPrev := (malmState C F G σ α τ x₀ (t - τ)).1
      let lamPrev := (malmState C F G σ α τ x₀ t).2
      let xNext := augLagProxStep C (F (t - τ) xPrev) (G (t - τ) xPrev) σ α xPrev lamPrev
      let lamNext := posPartVec (lamPrev + σ • G (t - τ) xPrev xNext)
      (xNext, lamNext)
termination_by k => k

/-- Canonical primal iterate sequence `x_t` of delayed MALM. -/
noncomputable def malmPrimal {E : Type*} [NormedAddCommGroup E] {p : ℕ}
    (C : Set E) (F : ℕ → E → E → ℝ) (G : ℕ → E → E → EuclideanSpace ℝ (Fin p))
    (σ α : ℝ) (τ : ℕ) (x₀ : E) (t : ℕ) : E :=
  (malmState C F G σ α τ x₀ t).1

/-- Definitional unfolding of `malmPrimal`. -/
theorem malmPrimal_def {E : Type*} [NormedAddCommGroup E] {p : ℕ}
    (C : Set E) (F : ℕ → E → E → ℝ) (G : ℕ → E → E → EuclideanSpace ℝ (Fin p))
    (σ α : ℝ) (τ : ℕ) (x₀ : E) (t : ℕ) :
    malmPrimal C F G σ α τ x₀ t = (malmState C F G σ α τ x₀ t).1 :=
  rfl

/-- Canonical dual iterate sequence `lam_t` of delayed MALM. -/
noncomputable def malmDual {E : Type*} [NormedAddCommGroup E] {p : ℕ}
    (C : Set E) (F : ℕ → E → E → ℝ) (G : ℕ → E → E → EuclideanSpace ℝ (Fin p))
    (σ α : ℝ) (τ : ℕ) (x₀ : E) (t : ℕ) : EuclideanSpace ℝ (Fin p) :=
  (malmState C F G σ α τ x₀ t).2

/-- Definitional unfolding of `malmDual`. -/
theorem malmDual_def {E : Type*} [NormedAddCommGroup E] {p : ℕ}
    (C : Set E) (F : ℕ → E → E → ℝ) (G : ℕ → E → E → EuclideanSpace ℝ (Fin p))
    (σ α : ℝ) (τ : ℕ) (x₀ : E) (t : ℕ) :
    malmDual C F G σ α τ x₀ t = (malmState C F G σ α τ x₀ t).2 :=
  rfl

private lemma malmState_init {E : Type*} [NormedAddCommGroup E] {p : ℕ}
    (C : Set E) (F : ℕ → E → E → ℝ) (G : ℕ → E → E → EuclideanSpace ℝ (Fin p))
    (σ α : ℝ) (τ : ℕ) (x₀ : E) {t : ℕ} (ht : t ≤ τ) :
    malmState C F G σ α τ x₀ t = (x₀, 0) := by
  rw [malmState]
  split_ifs
  rfl

private lemma malmState_succ {E : Type*} [NormedAddCommGroup E] {p : ℕ}
    (C : Set E) (F : ℕ → E → E → ℝ) (G : ℕ → E → E → EuclideanSpace ℝ (Fin p))
    (σ α : ℝ) (τ : ℕ) (x₀ : E) {t : ℕ} (ht : τ ≤ t) :
    malmState C F G σ α τ x₀ (t + 1) =
      let xPrev := malmPrimal C F G σ α τ x₀ (t - τ)
      let lamPrev := malmDual C F G σ α τ x₀ t
      let xNext := augLagProxStep C (F (t - τ) xPrev) (G (t - τ) xPrev) σ α xPrev lamPrev
      (xNext, posPartVec (lamPrev + σ • G (t - τ) xPrev xNext)) := by
  conv_lhs => rw [malmState]
  split_ifs with hle
  · omega
  · simp [malmPrimal_def, malmDual_def]

/-- Initial primal iterates equal `x₀` for all `t ≤ τ`. -/
theorem malmPrimal_init {E : Type*} [NormedAddCommGroup E] {p : ℕ}
    (C : Set E) (F : ℕ → E → E → ℝ) (G : ℕ → E → E → EuclideanSpace ℝ (Fin p))
    (σ α : ℝ) (τ : ℕ) (x₀ : E) {t : ℕ} (ht : t ≤ τ) :
    malmPrimal C F G σ α τ x₀ t = x₀ := by
  rw [malmPrimal_def, malmState_init C F G σ α τ x₀ ht]

/-- Initial dual multipliers vanish for all `t ≤ τ`. -/
theorem malmDual_init {E : Type*} [NormedAddCommGroup E] {p : ℕ}
    (C : Set E) (F : ℕ → E → E → ℝ) (G : ℕ → E → E → EuclideanSpace ℝ (Fin p))
    (σ α : ℝ) (τ : ℕ) (x₀ : E) {t : ℕ} (ht : t ≤ τ) :
    malmDual C F G σ α τ x₀ t = 0 := by
  rw [malmDual_def, malmState_init C F G σ α τ x₀ ht]

/-- One-step recurrence for `malmPrimal` when `τ ≤ t`. -/
theorem malmPrimal_succ {E : Type*} [NormedAddCommGroup E] {p : ℕ}
    (C : Set E) (F : ℕ → E → E → ℝ) (G : ℕ → E → E → EuclideanSpace ℝ (Fin p))
    (σ α : ℝ) (τ : ℕ) (x₀ : E) {t : ℕ} (ht : τ ≤ t) :
    malmPrimal C F G σ α τ x₀ (t + 1) =
      augLagProxStep C (F (t - τ) (malmPrimal C F G σ α τ x₀ (t - τ)))
        (G (t - τ) (malmPrimal C F G σ α τ x₀ (t - τ))) σ α
        (malmPrimal C F G σ α τ x₀ (t - τ)) (malmDual C F G σ α τ x₀ t) := by
  rw [malmPrimal_def, malmState_succ C F G σ α τ x₀ ht]

/-- One-step recurrence for `malmDual` when `τ ≤ t`. -/
theorem malmDual_succ {E : Type*} [NormedAddCommGroup E] {p : ℕ}
    (C : Set E) (F : ℕ → E → E → ℝ) (G : ℕ → E → E → EuclideanSpace ℝ (Fin p))
    (σ α : ℝ) (τ : ℕ) (x₀ : E) {t : ℕ} (ht : τ ≤ t) :
    malmDual C F G σ α τ x₀ (t + 1) =
      posPartVec (malmDual C F G σ α τ x₀ t +
        σ • G (t - τ) (malmPrimal C F G σ α τ x₀ (t - τ))
          (malmPrimal C F G σ α τ x₀ (t + 1))) := by
  rw [malmDual_def, malmState_succ C F G σ α τ x₀ ht, malmPrimal_succ C F G σ α τ x₀ ht]

/-- Every canonical primal iterate `malmPrimal ... t` stays in `C` whenever `x₀ ∈ C`. -/
theorem malmPrimal_mem {E : Type*} [NormedAddCommGroup E] {p : ℕ}
    {C : Set E} (F : ℕ → E → E → ℝ) (G : ℕ → E → E → EuclideanSpace ℝ (Fin p))
    (σ α : ℝ) (τ : ℕ) {x₀ : E} (hx₀ : x₀ ∈ C) (t : ℕ) :
    malmPrimal C F G σ α τ x₀ t ∈ C := by
  induction t using Nat.strongRecOn with
  | ind k ih =>
    rcases le_or_gt k τ with hk | hk
    · rw [malmPrimal_init C F G σ α τ x₀ hk]
      exact hx₀
    · obtain ⟨s, rfl⟩ : ∃ s, k = s + 1 := ⟨k - 1, by omega⟩
      have hsτ : τ ≤ s := by omega
      rw [malmPrimal_succ C F G σ α τ x₀ hsτ]
      have hxPrev : malmPrimal C F G σ α τ x₀ (s - τ) ∈ C := ih (s - τ) (by omega)
      classical
      by_cases hex : ∃ w ∈ C, IsMinOn (augLagProxObj
          (F (s - τ) (malmPrimal C F G σ α τ x₀ (s - τ)))
          (G (s - τ) (malmPrimal C F G σ α τ x₀ (s - τ)))
          σ α (malmPrimal C F G σ α τ x₀ (s - τ))
          (malmDual C F G σ α τ x₀ s)) C w
      · exact augLagProxStep_mem_of_exists hex
      · rw [augLagProxStep_def, dite_eq_right hex]
        exact hxPrev

/-- Every canonical dual iterate `malmDual ... t` is coordinatewise nonnegative. -/
theorem malmDual_nonneg {E : Type*} [NormedAddCommGroup E] {p : ℕ}
    (C : Set E) (F : ℕ → E → E → ℝ) (G : ℕ → E → E → EuclideanSpace ℝ (Fin p))
    (σ α : ℝ) (τ : ℕ) (x₀ : E) (t : ℕ) (i : Fin p) :
    0 ≤ malmDual C F G σ α τ x₀ t i := by
  rcases le_or_gt t τ with ht | ht
  · rw [malmDual_init C F G σ α τ x₀ ht, PiLp.zero_apply]
  · obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    rw [malmDual_succ C F G σ α τ x₀ (by omega)]
    exact posPartVec_nonneg _ i

/-- The canonical sequences `(malmPrimal, malmDual)` satisfy `IsMalmDelayTraj` on any nonempty
closed bounded set `C` in finite dimensions when `F, G` are globally convex on `[0, T)`. -/
theorem malmState_isMalmDelayTraj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {p : ℕ} {C : Set E}
    (F : ℕ → E → E → ℝ) (G : ℕ → E → E → EuclideanSpace ℝ (Fin p))
    (σ α : ℝ) (τ T : ℕ) {x₀ : E}
    (hC_closed : IsClosed C) (hC_bdd : Bornology.IsBounded C) (hx₀ : x₀ ∈ C)
    (hF : ∀ t < T, ∀ x ∈ C, ConvexOn ℝ Set.univ (F t x))
    (hG : ∀ t < T, ∀ x ∈ C, ∀ i, ConvexOn ℝ Set.univ (fun y ↦ G t x y i)) :
    IsMalmDelayTraj C F G σ α τ T x₀
      (malmPrimal C F G σ α τ x₀) (malmDual C F G σ α τ x₀) := by
  refine ⟨fun t ht ↦ ⟨malmPrimal_init C F G σ α τ x₀ ht,
    malmDual_init C F G σ α τ x₀ ht⟩, fun t htτ htT ↦ ?_⟩
  have hmem : malmPrimal C F G σ α τ x₀ (t + 1) ∈ C :=
    malmPrimal_mem F G σ α τ hx₀ (t + 1)
  have hxPrev : malmPrimal C F G σ α τ x₀ (t - τ) ∈ C :=
    malmPrimal_mem F G σ α τ hx₀ (t - τ)
  have ht' : t - τ < T := by omega
  have hmin : IsMinOn (augLagProxObj
      (F (t - τ) (malmPrimal C F G σ α τ x₀ (t - τ)))
      (G (t - τ) (malmPrimal C F G σ α τ x₀ (t - τ)))
      σ α (malmPrimal C F G σ α τ x₀ (t - τ)) (malmDual C F G σ α τ x₀ t))
      C (malmPrimal C F G σ α τ x₀ (t + 1)) := by
    rw [malmPrimal_succ C F G σ α τ x₀ htτ]
    exact isMinOn_augLagProxStep σ α _ _ hC_closed hC_bdd ⟨x₀, hx₀⟩
      (hF (t - τ) ht' _ hxPrev) (hG (t - τ) ht' _ hxPrev)
  exact ⟨hmem, hmin, malmDual_succ C F G σ α τ x₀ htτ⟩

/-- At zero delay (`τ = 0`), the canonical delayed MALM rollout reduces step-by-step to the
undelayed MALM updates. -/
theorem malmState_zero_delay_step {E : Type*} [NormedAddCommGroup E] {p : ℕ}
    (C : Set E) (F : ℕ → E → E → ℝ) (G : ℕ → E → E → EuclideanSpace ℝ (Fin p))
    (σ α : ℝ) (x₀ : E) (t : ℕ) :
    malmPrimal C F G σ α 0 x₀ (t + 1) =
      augLagProxStep C (F t (malmPrimal C F G σ α 0 x₀ t))
        (G t (malmPrimal C F G σ α 0 x₀ t)) σ α
        (malmPrimal C F G σ α 0 x₀ t) (malmDual C F G σ α 0 x₀ t) ∧
    malmDual C F G σ α 0 x₀ (t + 1) =
      posPartVec (malmDual C F G σ α 0 x₀ t +
        σ • G t (malmPrimal C F G σ α 0 x₀ t) (malmPrimal C F G σ α 0 x₀ (t + 1))) :=
  ⟨malmPrimal_succ C F G σ α 0 x₀ (Nat.zero_le t),
    malmDual_succ C F G σ α 0 x₀ (Nat.zero_le t)⟩

/-- Uniqueness of delayed MALM trajectories on `[0, τ + T]`: when `C` is convex, `0 ≤ σ`,
`0 < α`, and the lower models `F, G` are convex on `C` for `t < T`, any trajectory satisfying
`IsMalmDelayTraj` agrees with `(malmPrimal, malmDual)` at every step `k ≤ τ + T`. -/
theorem IsMalmDelayTraj.eq_malmPrimal_and_malmDual {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {p : ℕ} {C : Set E} {F : ℕ → E → E → ℝ}
    {G : ℕ → E → E → EuclideanSpace ℝ (Fin p)} {σ α : ℝ} {τ T : ℕ}
    {x₀ : E} {x : ℕ → E} {lam : ℕ → EuclideanSpace ℝ (Fin p)}
    (hσ : 0 ≤ σ) (hα : 0 < α) (hx₀ : x₀ ∈ C)
    (hF : ∀ t < T, ∀ z ∈ C, ConvexOn ℝ C (F t z))
    (hG : ∀ t < T, ∀ z ∈ C, ∀ i, ConvexOn ℝ C (fun y ↦ G t z y i))
    (htraj : IsMalmDelayTraj C F G σ α τ T x₀ x lam) :
    ∀ k ≤ τ + T,
      x k = malmPrimal C F G σ α τ x₀ k ∧ lam k = malmDual C F G σ α τ x₀ k := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    rcases le_or_gt k τ with hkτ | hkτ
    · rcases htraj.1 k hkτ with ⟨hxk, hlamk⟩
      exact ⟨hxk.trans (malmPrimal_init C F G σ α τ x₀ hkτ).symm,
        hlamk.trans (malmDual_init C F G σ α τ x₀ hkτ).symm⟩
    · obtain ⟨t, rfl⟩ : ∃ t, k = t + 1 := ⟨k - 1, by omega⟩
      have htτ : τ ≤ t := by omega
      have htT : t < τ + T := by omega
      have hPrevX : x (t - τ) = malmPrimal C F G σ α τ x₀ (t - τ) :=
        (ih (t - τ) (by omega) (by omega)).1
      have hPrevLam : lam t = malmDual C F G σ α τ x₀ t :=
        (ih t (by omega) (by omega)).2
      obtain ⟨hx_mem, hx_min, hlam_eq⟩ := htraj.2 t htτ htT
      have hPrevMem : malmPrimal C F G σ α τ x₀ (t - τ) ∈ C :=
        malmPrimal_mem F G σ α τ hx₀ (t - τ)
      have hx_min' : IsMinOn (augLagProxObj
          (F (t - τ) (malmPrimal C F G σ α τ x₀ (t - τ)))
          (G (t - τ) (malmPrimal C F G σ α τ x₀ (t - τ)))
          σ α (malmPrimal C F G σ α τ x₀ (t - τ))
          (malmDual C F G σ α τ x₀ t)) C (x (t + 1)) := by
        rwa [hPrevX, hPrevLam] at hx_min
      have hx_eq : x (t + 1) = malmPrimal C F G σ α τ x₀ (t + 1) := by
        rw [malmPrimal_succ C F G σ α τ x₀ htτ]
        exact (augLagProxStep_eq_of_isMinOn hσ hα (hF (t - τ) (by omega) _ hPrevMem)
          (hG (t - τ) (by omega) _ hPrevMem) hx_mem hx_min').symm
      have hlam_eq' : lam (t + 1) = malmDual C F G σ α τ x₀ (t + 1) := by
        rw [hlam_eq, hPrevX, hPrevLam, hx_eq, malmDual_succ C F G σ α τ x₀ htτ]
      exact ⟨hx_eq, hlam_eq'⟩

end AugLagAndMalm

end Papers.arxiv_2205_09571
