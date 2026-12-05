module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minling Feng, Kunpeng Wu, Shaofeng Lu, "A
   fast-solved model for energy-efficient train control based on convex optimization",
   arXiv:2201.10731 (v1), https://arxiv.org/abs/2201.10731. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.SocRationalPower
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.Topology.Order.LocalExtr
public import Papers.arxiv_2201_10731.Model

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.Extrema
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convex Relaxation, Second-Order Cone Structure, and Exactness Theory for EETC

This module formalizes the convex relaxation and second-order cone reformulation of the discrete
energy-efficient train control (EETC) optimization problem, its unconditional convexity and
local-to-global optimality guarantees, the exact partition of the relaxed feasible domain into the
tight physical locus and the strict-relaxation complement, relative exactness deviation metrics,
and concrete 238-segment Qingdao Metro Line 11 witnesses under standard Lean axioms.

Introducing auxiliary reciprocal-speed variables $\alpha_i \ge 1 / v_i$ and squared-speed variables
$\beta_i \ge v_i^2$ converts the nonaffine punctuality, Davis drag, and mechanical energy equations
and nonconvex power bounds into affine equalities, linear bounds, and hyperbolic (rotated
second-order cone) inequalities. The relaxed feasible set is convex for arbitrary parameters and
partitions disjointly into `orangeStarSet` ($\alpha_i = 1 / v_i$, $\beta_i = v_i^2$) and
`blueShadedSet`, whose points violate physical feasibility whenever $\Delta d > 0$, $N > 0$,
$M \ne 0$, and $C \ne 0$.

## Main declarations

- **Relaxed punctuality and power bounds**: `relaxedJourneyTime`, `relaxedJourneyTimeLinearMap`,
  `IsRelaxedPunctual`, `convex_relaxedPunctualSet`, `IsRelaxedPowerBounded`,
  `convex_relaxedPowerBoundedSet`, `IsPowerBounded.isRelaxedPowerBounded_of_le`.
- **Reciprocal-speed relaxation and SOC bridge**: `IsInvSpeedRelaxed`, `convexOn_inv_sub`,
  `convex_invSpeedRelaxedSet`, `pos_and_inv_le_iff_isHyperbolic`,
  `pos_and_inv_le_iff_mem_rotatedSecondOrderCone`, `pos_and_inv_le_iff_mem_secondOrderCone`.
- **Affine relaxed Davis drag and energy conservation**: `relaxedDavisDrag`,
  `relaxedDavisDragAffineMap`, `IsRelaxedDavisDrag`, `convex_relaxedDavisDragSet`,
  `relaxedEnergyResidualAffineMap`, `IsRelaxedEnergyBalanced`, `convex_relaxedEnergyBalancedSet`,
  `sum_work_eq_of_isRelaxedEnergyBalanced`.
- **Squared-speed relaxation, SOC bridge, and speed-limit recovery**: `IsSqSpeedRelaxed`,
  `IsSqSpeedLimitBounded`, `convexOn_sq_sub`, `convex_sqSpeedRelaxedSet`,
  `convex_sqSpeedLimitBoundedSet`, `sq_le_iff_isHyperbolic`,
  `sq_le_iff_mem_rotatedSecondOrderCone`, `sq_le_iff_mem_secondOrderCone`,
  `isSpeedLimited_of_sqSpeedRelaxed`.
- **Coupled relaxed problem, convexity, and local-to-global optimality**: `RelaxedDecision`,
  `TrainControlProgram.IsRelaxedFeasible`, `TrainControlProgram.relaxedFeasibleSet`,
  `TrainControlProgram.IsRelaxedOptimal`, `TrainControlProgram.convex_relaxedFeasibleSet`,
  `convexOn_relaxedObjective`, `TrainControlProgram.IsRelaxedOptimal.of_isLocalMinOn`,
  `elecEnergy_eq_minSegmentElecEnergy_of_isRelaxedOptimal`,
  `alpha_le_div_and_segSpeed_ge_div_of_isRelaxedFeasible`.
- **Domain enlargement, partition, and exactness**: `invSpeedLift`, `sqSpeedLift`,
  `liftOrigDecision`, `IsRelaxationTight`, `IsRelaxationStrict`,
  `TrainControlProgram.orangeStarSet`, `TrainControlProgram.blueShadedSet`,
  `TrainControlProgram.IsOrigFeasible.isRelaxedFeasible_lift`,
  `relaxedFeasibleSet_eq_orangeStar_union_blueShaded`, `disjoint_orangeStarSet_blueShadedSet`,
  `mem_orangeStarSet_iff_isOrigFeasible`, `not_isOrigFeasible_of_mem_blueShadedSet`,
  `isOrigFeasible_iff_mem_orangeStarSet_of_mem_relaxedFeasibleSet`,
  `relaxedOptimal_le_origFeasible`, `isOrigOptimal_of_isRelaxedOptimal_orangeStar`.
- **Relative exactness deviation metrics**: `relInvSpeedDev`, `relSqSpeedDev`,
  `relInvSpeedDev_nonneg_of_mem_relaxedFeasibleSet`,
  `relSqSpeedDev_nonneg_of_mem_relaxedFeasibleSet`, `relDev_eq_zero_iff_isRelaxationTight`,
  `mem_orangeStarSet_iff_relDev_eq_zero`, `targetTime_le_of_relInvSpeedDev_le`.
- **Qingdao Metro Line 11 ($N = 238$) relaxation benchmarks**:
  `convex_qingdaoMetroBenchmark_relaxedFeasibleSet`, `qingdaoMetroBenchmark_orangeStarSet_nonempty`,
  `qingdaoMetroBenchmark_blueShadedSet_nonempty`,
  `qingdaoMetroBenchmark_exists_relaxedFeasible_not_origFeasible`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2201.10731v1`):
-  (Section 2.2, lines 158–201): convexification conditions and auxiliary
  relaxations $(\alpha_i, \beta_i)$.
-  (eq. 11): `relaxedJourneyTime`, `relaxedJourneyTimeLinearMap`,
  `IsRelaxedPunctual`, `convex_relaxedPunctualSet`.
-  (eq. 12): `IsRelaxedPowerBounded`, `convex_relaxedPowerBoundedSet`,
  `IsPowerBounded.isRelaxedPowerBounded_of_le`.
-  (eq. 13): `IsInvSpeedRelaxed`, `convexOn_inv_sub`,
  `convex_invSpeedRelaxedSet`, `pos_and_inv_le_iff_isHyperbolic`,
  `pos_and_inv_le_iff_mem_rotatedSecondOrderCone`, `pos_and_inv_le_iff_mem_secondOrderCone`.
-  (eq. 14): `relaxedDavisDrag`, `relaxedDavisDragAffineMap`,
  `IsRelaxedDavisDrag`, `convex_relaxedDavisDragSet`.
-  (eq. 15): `relaxedEnergyResidualAffineMap`, `IsRelaxedEnergyBalanced`,
  `isRelaxedEnergyBalanced_iff_affineMap_eq_zero`, `convex_relaxedEnergyBalancedSet`,
  `work_eq_of_isRelaxedEnergyBalanced`, `sum_work_eq_of_isRelaxedEnergyBalanced`.
-  (eqs. 16–17, lines 191–196): `IsSqSpeedRelaxed`, `IsSqSpeedLimitBounded`,
  `convexOn_sq_sub`, `convex_sqSpeedRelaxedSet`, `convex_sqSpeedLimitBoundedSet`,
  `sq_le_iff_isHyperbolic`, `sq_le_iff_mem_rotatedSecondOrderCone`,
  `sq_le_iff_mem_secondOrderCone`, `isSpeedLimited_of_sqSpeedRelaxed`.
-  (Figure 1(b), Section 2.2 line 200): `TrainControlProgram.orangeStarSet`,
  `TrainControlProgram.blueShadedSet`, `TrainControlProgram.IsOrigFeasible.isRelaxedFeasible_lift`,
  `relaxedFeasibleSet_eq_orangeStar_union_blueShaded`, `disjoint_orangeStarSet_blueShadedSet`,
  `mem_orangeStarSet_iff_isOrigFeasible`, `not_isOrigFeasible_of_mem_blueShadedSet`,
  `isOrigFeasible_iff_mem_orangeStarSet_of_mem_relaxedFeasibleSet`,
  `relaxedOptimal_le_origFeasible`, `isOrigOptimal_of_isRelaxedOptimal_orangeStar`.
-  and  (Section 3.3, lines
  301–316, Figure 4): `relInvSpeedDev`, `relSqSpeedDev`,
  `relInvSpeedDev_nonneg_of_mem_relaxedFeasibleSet`,
  `relSqSpeedDev_nonneg_of_mem_relaxedFeasibleSet`, `relDev_eq_zero_iff_isRelaxationTight`,
  `mem_orangeStarSet_iff_relDev_eq_zero`, `targetTime_le_of_relInvSpeedDev_le`.
- Qingdao Metro Line 11 ($N = 238$) relaxation benchmarks:
  `convex_qingdaoMetroBenchmark_relaxedFeasibleSet`, `qingdaoMetroBenchmark_orangeStarSet_nonempty`,
  `qingdaoMetroBenchmark_blueShadedSet_nonempty`,
  `qingdaoMetroBenchmark_exists_relaxedFeasible_not_origFeasible`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2201_10731

open PaperLib

/-! ### Relaxed Punctuality and Power Constraints -/

section RelaxedPunctualityAndPower

/-- Auxiliary relaxed total journey time $\sum_{i=1}^N \Delta d \alpha_i$ linearizing elapsed
segment running time via auxiliary reciprocal-speed variables `α`. -/
def relaxedJourneyTime {N : ℕ} (Δd : ℝ) (α : Fin N → ℝ) : ℝ := ∑ i : Fin N, Δd * α i
lemma relaxedJourneyTime_def {N : ℕ} (Δd : ℝ) (α : Fin N → ℝ) :
    relaxedJourneyTime Δd α = ∑ i : Fin N, Δd * α i := rfl
@[simp, grind =] lemma relaxedJourneyTime_apply {N : ℕ} (Δd : ℝ) (α : Fin N → ℝ) :
    relaxedJourneyTime Δd α = ∑ i : Fin N, Δd * α i := rfl

/-- Relaxed total journey time bundled as an `ℝ`-linear functional on `Fin N → ℝ`. -/
def relaxedJourneyTimeLinearMap (N : ℕ) (Δd : ℝ) : (Fin N → ℝ) →ₗ[ℝ] ℝ where
  toFun := relaxedJourneyTime Δd
  map_add' α₁ α₂ := by
    simp only [relaxedJourneyTime_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c α := by
    simp only [relaxedJourneyTime_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp, grind =] lemma relaxedJourneyTimeLinearMap_apply {N : ℕ} (Δd : ℝ) (α : Fin N → ℝ) :
    relaxedJourneyTimeLinearMap N Δd α = ∑ i : Fin N, Δd * α i := rfl

/-- Relaxed affine punctuality constraint $\sum_{i=1}^N \Delta d \alpha_i = T$. -/
def IsRelaxedPunctual {N : ℕ} (Δd T : ℝ) (α : Fin N → ℝ) : Prop := relaxedJourneyTime Δd α = T
lemma isRelaxedPunctual_def {N : ℕ} (Δd T : ℝ) (α : Fin N → ℝ) :
    IsRelaxedPunctual Δd T α = (relaxedJourneyTime Δd α = T) := rfl
@[simp, grind =] lemma isRelaxedPunctual_iff {N : ℕ} (Δd T : ℝ) (α : Fin N → ℝ) :
    IsRelaxedPunctual Δd T α ↔ relaxedJourneyTime Δd α = T := Iff.rfl

/-- Convexity of the affine hyperplane of auxiliary reciprocal-speed profiles satisfying
`IsRelaxedPunctual Δd T`. -/
theorem convex_relaxedPunctualSet {N : ℕ} (Δd T : ℝ) :
    Convex ℝ {α : Fin N → ℝ | IsRelaxedPunctual Δd T α} := by
  intro α₁ hα₁ α₂ hα₂ a b _ _ hab
  rw [Set.mem_ofPred_eq, isRelaxedPunctual_iff] at hα₁ hα₂ ⊢
  have hmap := (relaxedJourneyTimeLinearMap N Δd).map_add (a • α₁) (b • α₂)
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hmap
  change relaxedJourneyTimeLinearMap N Δd (a • α₁ + b • α₂) = T
  rw [hmap]
  change a * relaxedJourneyTime Δd α₁ + b * relaxedJourneyTime Δd α₂ = T
  rw [hα₁, hα₂, ← add_mul, hab, one_mul]

/-- Relaxed linear motor power constraint $-P_{b,\max} \alpha_i \le F_i \le P_{t,\max} \alpha_i$
across all `N` segments. -/
def IsRelaxedPowerBounded {N : ℕ} (pBrakeMax pTracMax : ℝ) (α F : Fin N → ℝ) : Prop :=
  ∀ i : Fin N, -pBrakeMax * α i ≤ F i ∧ F i ≤ pTracMax * α i
lemma isRelaxedPowerBounded_def {N : ℕ} (pBrakeMax pTracMax : ℝ) (α F : Fin N → ℝ) :
    IsRelaxedPowerBounded pBrakeMax pTracMax α F =
      ∀ i : Fin N, -pBrakeMax * α i ≤ F i ∧ F i ≤ pTracMax * α i := rfl
@[simp, grind =] lemma isRelaxedPowerBounded_iff {N : ℕ} (pBrakeMax pTracMax : ℝ)
    (α F : Fin N → ℝ) :
    IsRelaxedPowerBounded pBrakeMax pTracMax α F ↔
      ∀ i : Fin N, -pBrakeMax * α i ≤ F i ∧ F i ≤ pTracMax * α i := Iff.rfl

/-- Joint convexity of the relaxed linear motor power constraint set in `(α, F)`. -/
theorem convex_relaxedPowerBoundedSet {N : ℕ} (pBrakeMax pTracMax : ℝ) :
    Convex ℝ
      {p : (Fin N → ℝ) × (Fin N → ℝ) | IsRelaxedPowerBounded pBrakeMax pTracMax p.1 p.2} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb _ i
  obtain ⟨hl₁, hu₁⟩ := (isRelaxedPowerBounded_iff _ _ _ _).mp hp₁ i
  obtain ⟨hl₂, hu₂⟩ := (isRelaxedPowerBounded_iff _ _ _ _).mp hp₂ i
  refine ⟨?_, ?_⟩
  · change -pBrakeMax * (a * p₁.1 i + b * p₂.1 i) ≤ a * p₁.2 i + b * p₂.2 i
    have hlin : -pBrakeMax * (a * p₁.1 i + b * p₂.1 i) =
        a * (-pBrakeMax * p₁.1 i) + b * (-pBrakeMax * p₂.1 i) := by ring
    rw [hlin]
    exact add_le_add (mul_le_mul_of_nonneg_left hl₁ ha) (mul_le_mul_of_nonneg_left hl₂ hb)
  · change a * p₁.2 i + b * p₂.2 i ≤ pTracMax * (a * p₁.1 i + b * p₂.1 i)
    have hlin : pTracMax * (a * p₁.1 i + b * p₂.1 i) =
        a * (pTracMax * p₁.1 i) + b * (pTracMax * p₂.1 i) := by ring
    rw [hlin]
    exact add_le_add (mul_le_mul_of_nonneg_left hu₁ ha) (mul_le_mul_of_nonneg_left hu₂ hb)

end RelaxedPunctualityAndPower

/-! ### Auxiliary Reciprocal-Speed Relaxation and Second-Order Cone Representation -/

section InvSpeedRelaxation

/-- Segmentwise auxiliary reciprocal-speed relaxation $1 / v_i \le \alpha_i$ evaluated at segment
end-point speeds `v i.succ`. -/
def IsInvSpeedRelaxed {N : ℕ} (v : Fin (N + 1) → ℝ) (α : Fin N → ℝ) : Prop :=
  ∀ i : Fin N, 1 / v i.succ ≤ α i
lemma isInvSpeedRelaxed_def {N : ℕ} (v : Fin (N + 1) → ℝ) (α : Fin N → ℝ) :
    IsInvSpeedRelaxed v α = ∀ i : Fin N, 1 / v i.succ ≤ α i := rfl
@[simp, grind =] lemma isInvSpeedRelaxed_iff {N : ℕ} (v : Fin (N + 1) → ℝ) (α : Fin N → ℝ) :
    IsInvSpeedRelaxed v α ↔ ∀ i : Fin N, 1 / v i.succ ≤ α i := Iff.rfl

/-- Monotonicity of the motor power relaxation: under `0 ≤ pBrakeMax` and `0 ≤ pTracMax`, any
effort profile satisfying `IsPowerBounded` at speed `v` also satisfies `IsRelaxedPowerBounded` for
every `α` dominating `1 / v`. -/
theorem IsPowerBounded.isRelaxedPowerBounded_of_le {N : ℕ} {pBrakeMax pTracMax : ℝ}
    {v : Fin (N + 1) → ℝ} {α F : Fin N → ℝ} (hPb : 0 ≤ pBrakeMax) (hPt : 0 ≤ pTracMax)
    (hp : IsPowerBounded pBrakeMax pTracMax v F) (hα : IsInvSpeedRelaxed v α) :
    IsRelaxedPowerBounded pBrakeMax pTracMax α F := by
  rw [isRelaxedPowerBounded_iff]
  intro i
  obtain ⟨hl, hu⟩ := (isPowerBounded_iff pBrakeMax pTracMax v F).mp hp i
  have hinv : 1 / v i.succ ≤ α i := (isInvSpeedRelaxed_iff v α).mp hα i
  have hmul_b : pBrakeMax * (1 / v i.succ) ≤ pBrakeMax * α i := mul_le_mul_of_nonneg_left hinv hPb
  have hmul_t : pTracMax * (1 / v i.succ) ≤ pTracMax * α i := mul_le_mul_of_nonneg_left hinv hPt
  have hdiv_b : -pBrakeMax / v i.succ = -(pBrakeMax * (1 / v i.succ)) := by
    rw [neg_div, div_eq_mul_one_div]
  have hdiv_t : pTracMax / v i.succ = pTracMax * (1 / v i.succ) := div_eq_mul_one_div _ _
  exact ⟨by linarith, by linarith⟩

/-- Under nonnegative segment length `0 ≤ Δd`, any `α` satisfying `IsInvSpeedRelaxed v α` yields a
relaxed journey time at least the physical journey time `journeyTime Δd v`. -/
theorem journeyTime_le_relaxedJourneyTime {N : ℕ} {Δd : ℝ} {v : Fin (N + 1) → ℝ} {α : Fin N → ℝ}
    (hΔd : 0 ≤ Δd) (hα : IsInvSpeedRelaxed v α) :
    journeyTime Δd v ≤ relaxedJourneyTime Δd α := by
  rw [journeyTime_def, relaxedJourneyTime_apply]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left ((isInvSpeedRelaxed_iff v α).mp hα i) hΔd

/-- Joint convexity of the reciprocal-speed constraint function `(s, a) ↦ 1 / s - a` on the open
right half-plane `{x : ℝ × ℝ | 0 < x.1}`. -/
theorem convexOn_inv_sub :
    ConvexOn ℝ {x : ℝ × ℝ | 0 < x.1} (fun x : ℝ × ℝ ↦ 1 / x.1 - x.2) := by
  have hdom : Convex ℝ {x : ℝ × ℝ | 0 < x.1} := by
    intro x hx y hy a b ha hb hab
    change 0 < a * x.1 + b * y.1
    rcases ha.eq_or_lt with rfl | ha'
    · have hb1 : b = 1 := by linarith
      subst hb1; simpa using hy
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' hx) (mul_nonneg hb (le_of_lt hy))
  refine ⟨hdom, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hm : 0 < a * x.1 + b * y.1 := hdom hx hy ha hb hab
  simp only [Set.mem_ofPred_eq] at hx hy
  change 1 / (a * x.1 + b * y.1) - (a * x.2 + b * y.2) ≤
    a * (1 / x.1 - x.2) + b * (1 / y.1 - y.2)
  have hdiff :
      (a * (1 / x.1) + b * (1 / y.1)) - 1 / (a * x.1 + b * y.1) =
        a * b * (x.1 - y.1) ^ 2 / (x.1 * y.1 * (a * x.1 + b * y.1)) := by
    have hx0 : x.1 ≠ 0 := hx.ne'
    have hy0 : y.1 ≠ 0 := hy.ne'
    have hm0 : a * x.1 + b * y.1 ≠ 0 := hm.ne'
    have hab1 : (1 : ℝ) = (a + b) ^ 2 := by rw [hab]; norm_num
    conv_lhs => rhs; rw [hab1]
    field_simp; ring
  have hnonneg : 0 ≤ a * b * (x.1 - y.1) ^ 2 / (x.1 * y.1 * (a * x.1 + b * y.1)) := by positivity
  linarith

/-- Convexity of `{(v, α) | IsPositiveSpeed v ∧ IsInvSpeedRelaxed v α}`. -/
theorem convex_invSpeedRelaxedSet {N : ℕ} :
    Convex ℝ
      {z : (Fin (N + 1) → ℝ) × (Fin N → ℝ) |
        IsPositiveSpeed z.1 ∧ IsInvSpeedRelaxed z.1 z.2} := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  refine ⟨convex_positiveSpeedSet hz₁.1 hz₂.1 ha hb hab, ?_⟩
  rw [isInvSpeedRelaxed_iff]
  intro i
  have hv₁ : 0 < z₁.1 i.succ := isPositiveSpeed_iff.mp hz₁.1 i.succ
  have hv₂ : 0 < z₂.1 i.succ := isPositiveSpeed_iff.mp hz₂.1 i.succ
  have hα₁ : 1 / z₁.1 i.succ ≤ z₁.2 i := (isInvSpeedRelaxed_iff _ _).mp hz₁.2 i
  have hα₂ : 1 / z₂.1 i.succ ≤ z₂.2 i := (isInvSpeedRelaxed_iff _ _).mp hz₂.2 i
  have hconv :=
    convexOn_inv_sub.2 (x := (z₁.1 i.succ, z₁.2 i)) hv₁ (y := (z₂.1 i.succ, z₂.2 i)) hv₂ ha hb hab
  change 1 / (a * z₁.1 i.succ + b * z₂.1 i.succ) - (a * z₁.2 i + b * z₂.2 i) ≤
    a * (1 / z₁.1 i.succ - z₁.2 i) + b * (1 / z₂.1 i.succ - z₂.2 i) at hconv
  have hrhs : a * (1 / z₁.1 i.succ - z₁.2 i) + b * (1 / z₂.1 i.succ - z₂.2 i) ≤ 0 :=
    add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (by linarith))
      (mul_nonpos_of_nonneg_of_nonpos hb (by linarith))
  change 1 / (a * z₁.1 i.succ + b * z₂.1 i.succ) ≤ a * z₁.2 i + b * z₂.2 i
  linarith

/-- Exact equivalence between the positive-speed reciprocal inequality `0 < s ∧ 1 / s ≤ a` and
the three-dimensional hyperbolic cone inequality `Optimization.IsHyperbolic a s 1`. -/
theorem pos_and_inv_le_iff_isHyperbolic {s a : ℝ} :
    0 < s ∧ 1 / s ≤ a ↔ Optimization.IsHyperbolic a s 1 := by
  rw [Optimization.isHyperbolic_def]
  constructor
  · rintro ⟨hs, hle⟩
    exact ⟨le_trans (by positivity) hle, hs.le, by linarith [(div_le_iff₀ hs).mp hle]⟩
  · rintro ⟨_, hs, hsq⟩
    have hs_pos : 0 < s := lt_of_le_of_ne hs (fun hs0 ↦ by subst hs0; norm_num at hsq)
    exact ⟨hs_pos, (div_le_iff₀ hs_pos).mpr (by linarith)⟩

/-- Rotated second-order cone representation of `0 < s ∧ 1 / s ≤ a` in
`ProperCone.rotatedSecondOrderCone ℝ`. -/
theorem pos_and_inv_le_iff_mem_rotatedSecondOrderCone {s a : ℝ} :
    0 < s ∧ 1 / s ≤ a ↔
      WithLp.toLp 2 (WithLp.toLp 2 (a, s), Real.sqrt 2) ∈
        ProperCone.rotatedSecondOrderCone ℝ := by
  simpa only [mul_one] using
    pos_and_inv_le_iff_isHyperbolic.trans
      (Optimization.isHyperbolic_iff_mem_rotatedSecondOrderCone a s 1)

/-- Canonical Lorentz second-order cone representation of `0 < s ∧ 1 / s ≤ a` in
`ProperCone.secondOrderCone (WithLp 2 (ℝ × ℝ))`. -/
theorem pos_and_inv_le_iff_mem_secondOrderCone {s a : ℝ} :
    0 < s ∧ 1 / s ≤ a ↔
      WithLp.toLp 2 ((a + s) / 2, WithLp.toLp 2 ((a - s) / 2, (1 : ℝ))) ∈
        ProperCone.secondOrderCone (WithLp 2 (ℝ × ℝ)) :=
  pos_and_inv_le_iff_isHyperbolic.trans (Optimization.isHyperbolic_iff_mem_secondOrderCone a s 1)

end InvSpeedRelaxation

/-! ### Affine Relaxed Davis Drag and Mechanical Energy Conservation -/

section RelaxedMechanics

/-- Relaxed affine Davis running resistance $A + B s + C b$ substituting auxiliary variable `b`
for squared speed $s^2$. -/
def relaxedDavisDrag (A B C s b : ℝ) : ℝ := A + B * s + C * b
lemma relaxedDavisDrag_def (A B C s b : ℝ) : relaxedDavisDrag A B C s b = A + B * s + C * b := rfl
@[simp, grind =] lemma relaxedDavisDrag_apply (A B C s b : ℝ) :
    relaxedDavisDrag A B C s b = A + B * s + C * b := rfl

/-- Evaluating `relaxedDavisDrag` along the tight lift `b = s ^ 2` recovers physical `davisDrag`. -/
theorem relaxedDavisDrag_sq (A B C s : ℝ) :
    relaxedDavisDrag A B C s (s ^ 2) = davisDrag A B C s := by
  rw [relaxedDavisDrag_apply, davisDrag_apply]

/-- Relaxed Davis drag bundled as an explicit `ℝ`-affine map `(ℝ × ℝ) →ᵃ[ℝ] ℝ` on `(s, b)`. -/
def relaxedDavisDragAffineMap (A B C : ℝ) : (ℝ × ℝ) →ᵃ[ℝ] ℝ where
  toFun p := relaxedDavisDrag A B C p.1 p.2
  linear := B • LinearMap.fst ℝ ℝ ℝ + C • LinearMap.snd ℝ ℝ ℝ
  map_vadd' p v := by
    change relaxedDavisDrag A B C (v.1 + p.1) (v.2 + p.2) =
      (B * v.1 + C * v.2) + relaxedDavisDrag A B C p.1 p.2
    simp only [relaxedDavisDrag_apply]; ring

@[simp, grind =] lemma relaxedDavisDragAffineMap_apply (A B C : ℝ) (p : ℝ × ℝ) :
    relaxedDavisDragAffineMap A B C p = A + B * p.1 + C * p.2 := rfl

/-- Segmentwise relaxed affine Davis drag constraint $f_i = A + B v_i + C \beta_i$ evaluated at
segment end-points `v i.succ` and `β i.succ`. -/
def IsRelaxedDavisDrag {N : ℕ} (A B C : ℝ) (v β : Fin (N + 1) → ℝ) (f : Fin N → ℝ) : Prop :=
  ∀ i : Fin N, f i = relaxedDavisDrag A B C (v i.succ) (β i.succ)
lemma isRelaxedDavisDrag_def {N : ℕ} (A B C : ℝ) (v β : Fin (N + 1) → ℝ) (f : Fin N → ℝ) :
    IsRelaxedDavisDrag A B C v β f =
      ∀ i : Fin N, f i = relaxedDavisDrag A B C (v i.succ) (β i.succ) := rfl
@[simp, grind =] lemma isRelaxedDavisDrag_iff {N : ℕ} (A B C : ℝ) (v β : Fin (N + 1) → ℝ)
    (f : Fin N → ℝ) :
    IsRelaxedDavisDrag A B C v β f ↔
      ∀ i : Fin N, f i = relaxedDavisDrag A B C (v i.succ) (β i.succ) := Iff.rfl

/-- Equivalence between `IsRelaxedDavisDrag` and evaluation of `relaxedDavisDragAffineMap`. -/
theorem isRelaxedDavisDrag_iff_affineMap {N : ℕ} (A B C : ℝ) (v β : Fin (N + 1) → ℝ)
    (f : Fin N → ℝ) :
    IsRelaxedDavisDrag A B C v β f ↔
      ∀ i : Fin N, f i = relaxedDavisDragAffineMap A B C (v i.succ, β i.succ) := Iff.rfl

/-- Convexity of the affine subspace of `(v, β, f)` tuples satisfying `IsRelaxedDavisDrag`. -/
theorem convex_relaxedDavisDragSet {N : ℕ} (A B C : ℝ) :
    Convex ℝ
      {z : (Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ) × (Fin N → ℝ) |
        IsRelaxedDavisDrag A B C z.1 z.2.1 z.2.2} := by
  intro z₁ hz₁ z₂ hz₂ a b _ _ hab
  rw [Set.mem_ofPred_eq, isRelaxedDavisDrag_iff] at hz₁ hz₂ ⊢
  intro i
  have h₁ := hz₁ i; have h₂ := hz₂ i
  rw [relaxedDavisDrag_apply] at h₁ h₂
  change a * z₁.2.2 i + b * z₂.2.2 i =
    A + B * (a * z₁.1 i.succ + b * z₂.1 i.succ) + C * (a * z₁.2.1 i.succ + b * z₂.2.1 i.succ)
  have hA : A = (a + b) * A := by rw [hab, one_mul]
  rw [h₁, h₂]; linear_combination -hA

/-- Segmentwise relaxed mechanical energy conservation equation substituting $\beta_i - \beta_{i-1}$
for $v_i^2 - v_{i-1}^2$. -/
def IsRelaxedEnergyBalanced {N : ℕ} (Δd M g : ℝ) (ΔH : Fin N → ℝ) (β : Fin (N + 1) → ℝ)
    (f F : Fin N → ℝ) : Prop :=
  ∀ i : Fin N,
    F i * Δd - (1 / 2 : ℝ) * M * (β i.succ - β i.castSucc) - f i * Δd - M * g * ΔH i = 0
lemma isRelaxedEnergyBalanced_def {N : ℕ} (Δd M g : ℝ) (ΔH : Fin N → ℝ) (β : Fin (N + 1) → ℝ)
    (f F : Fin N → ℝ) :
    IsRelaxedEnergyBalanced Δd M g ΔH β f F =
      ∀ i : Fin N,
        F i * Δd - (1 / 2 : ℝ) * M * (β i.succ - β i.castSucc) -
          f i * Δd - M * g * ΔH i = 0 := rfl
@[simp, grind =] lemma isRelaxedEnergyBalanced_iff {N : ℕ} (Δd M g : ℝ) (ΔH : Fin N → ℝ)
    (β : Fin (N + 1) → ℝ) (f F : Fin N → ℝ) :
    IsRelaxedEnergyBalanced Δd M g ΔH β f F ↔
      ∀ i : Fin N,
        F i * Δd - (1 / 2 : ℝ) * M * (β i.succ - β i.castSucc) -
          f i * Δd - M * g * ΔH i = 0 := Iff.rfl

/-- Segment relaxed energy residual bundled as an `ℝ`-affine map `(ℝ × ℝ × ℝ × ℝ) →ᵃ[ℝ] ℝ` in
`(βPrev, βCurr, fi, Fi)`. -/
noncomputable def relaxedEnergyResidualAffineMap (Δd M g ΔHi : ℝ) :
    (ℝ × ℝ × ℝ × ℝ) →ᵃ[ℝ] ℝ where
  toFun q := q.2.2.2 * Δd - (1 / 2 : ℝ) * M * (q.2.1 - q.1) - q.2.2.1 * Δd - M * g * ΔHi
  linear :=
    { toFun := fun q ↦ q.2.2.2 * Δd - (1 / 2 : ℝ) * M * (q.2.1 - q.1) - q.2.2.1 * Δd
      map_add' := fun q₁ q₂ ↦ by simp only [Prod.fst_add, Prod.snd_add]; ring
      map_smul' := fun c q ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring }
  map_vadd' q v := by
    change (v.2.2.2 + q.2.2.2) * Δd - (1 / 2 : ℝ) * M * ((v.2.1 + q.2.1) - (v.1 + q.1)) -
        (v.2.2.1 + q.2.2.1) * Δd - M * g * ΔHi =
      (v.2.2.2 * Δd - (1 / 2 : ℝ) * M * (v.2.1 - v.1) - v.2.2.1 * Δd) +
        (q.2.2.2 * Δd - (1 / 2 : ℝ) * M * (q.2.1 - q.1) - q.2.2.1 * Δd - M * g * ΔHi)
    ring

@[simp, grind =] lemma relaxedEnergyResidualAffineMap_apply (Δd M g ΔHi : ℝ)
    (q : ℝ × ℝ × ℝ × ℝ) :
    relaxedEnergyResidualAffineMap Δd M g ΔHi q =
      q.2.2.2 * Δd - (1 / 2 : ℝ) * M * (q.2.1 - q.1) - q.2.2.1 * Δd - M * g * ΔHi := rfl

/-- Characterization of `IsRelaxedEnergyBalanced` as vanishing of the segment affine residual map
`relaxedEnergyResidualAffineMap`. -/
theorem isRelaxedEnergyBalanced_iff_affineMap_eq_zero {N : ℕ} (Δd M g : ℝ) (ΔH : Fin N → ℝ)
    (β : Fin (N + 1) → ℝ) (f F : Fin N → ℝ) :
    IsRelaxedEnergyBalanced Δd M g ΔH β f F ↔
      ∀ i : Fin N,
        relaxedEnergyResidualAffineMap Δd M g (ΔH i) (β i.castSucc, β i.succ, f i, F i) = 0 :=
  Iff.rfl

/-- Convexity of the affine subspace of `(β, f, F)` tuples satisfying `IsRelaxedEnergyBalanced`. -/
theorem convex_relaxedEnergyBalancedSet {N : ℕ} (Δd M g : ℝ) (ΔH : Fin N → ℝ) :
    Convex ℝ
      {z : (Fin (N + 1) → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) |
        IsRelaxedEnergyBalanced Δd M g ΔH z.1 z.2.1 z.2.2} := by
  intro z₁ hz₁ z₂ hz₂ a b _ _ hab
  rw [Set.mem_ofPred_eq, isRelaxedEnergyBalanced_iff] at hz₁ hz₂ ⊢
  intro i
  have h₁ := hz₁ i; have h₂ := hz₂ i
  change (a * z₁.2.2 i + b * z₂.2.2 i) * Δd -
      (1 / 2 : ℝ) * M *
        ((a * z₁.1 i.succ + b * z₂.1 i.succ) - (a * z₁.1 i.castSucc + b * z₂.1 i.castSucc)) -
      (a * z₁.2.1 i + b * z₂.2.1 i) * Δd - M * g * ΔH i = 0
  have hpot : M * g * ΔH i = (a + b) * (M * g * ΔH i) := by rw [hab, one_mul]
  linear_combination a * h₁ + b * h₂ - hpot

/-- Segmentwise mechanical work identity under `IsRelaxedEnergyBalanced`. -/
theorem work_eq_of_isRelaxedEnergyBalanced {N : ℕ} {Δd M g : ℝ} {ΔH : Fin N → ℝ}
    {β : Fin (N + 1) → ℝ} {f F : Fin N → ℝ}
    (h : IsRelaxedEnergyBalanced Δd M g ΔH β f F) (i : Fin N) :
    F i * Δd = (1 / 2 : ℝ) * M * (β i.succ - β i.castSucc) + f i * Δd + M * g * ΔH i := by
  linarith [(isRelaxedEnergyBalanced_iff Δd M g ΔH β f F).mp h i]

private lemma sum_fin_succ_sub_castSucc_aux :
    ∀ {N : ℕ} (φ : Fin (N + 1) → ℝ),
      (∑ i : Fin N, (φ i.succ - φ i.castSucc)) = φ (Fin.last N) - φ 0
  | 0, _ => by simp
  | N + 1, φ => by
    rw [Fin.sum_univ_castSucc]
    have ih := sum_fin_succ_sub_castSucc_aux (fun j : Fin (N + 1) ↦ φ j.castSucc)
    have hcongr :
        (∑ i : Fin N, (φ i.castSucc.succ - φ i.castSucc.castSucc)) =
          ∑ i : Fin N, (φ i.succ.castSucc - φ i.castSucc.castSucc) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [Fin.succ_castSucc]
    rw [hcongr, ih, Fin.succ_last, Fin.castSucc_zero]; ring

/-- Global telescoping conservation law for `IsRelaxedEnergyBalanced` across all `N` segments. -/
theorem sum_work_eq_of_isRelaxedEnergyBalanced {N : ℕ} {Δd M g : ℝ} {ΔH : Fin N → ℝ}
    {β : Fin (N + 1) → ℝ} {f F : Fin N → ℝ}
    (h : IsRelaxedEnergyBalanced Δd M g ΔH β f F) :
    (∑ i : Fin N, F i * Δd) =
      (1 / 2 : ℝ) * M * (β (Fin.last N) - β 0) +
        (∑ i : Fin N, f i * Δd) + M * g * ∑ i : Fin N, ΔH i := by
  calc
    (∑ i : Fin N, F i * Δd)
      = ∑ i : Fin N,
          ((1 / 2 : ℝ) * M * (β i.succ - β i.castSucc) + f i * Δd + M * g * ΔH i) :=
        Finset.sum_congr rfl fun i _ ↦ work_eq_of_isRelaxedEnergyBalanced h i
    _ = (1 / 2 : ℝ) * M * (∑ i : Fin N, (β i.succ - β i.castSucc)) +
          (∑ i : Fin N, f i * Δd) + M * g * ∑ i : Fin N, ΔH i := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = (1 / 2 : ℝ) * M * (β (Fin.last N) - β 0) +
          (∑ i : Fin N, f i * Δd) + M * g * ∑ i : Fin N, ΔH i := by
        rw [sum_fin_succ_sub_castSucc_aux β]

end RelaxedMechanics

/-! ### Auxiliary Squared-Speed Relaxation, SOC Representation, and Speed-Limit Recovery -/

section SqSpeedRelaxation

/-- Pointwise auxiliary squared-speed relaxation $v_i^2 \le \beta_i$ at all $N + 1$ candidate
speed points. -/
def IsSqSpeedRelaxed {N : ℕ} (v β : Fin (N + 1) → ℝ) : Prop := ∀ i : Fin (N + 1), (v i) ^ 2 ≤ β i
lemma isSqSpeedRelaxed_def {N : ℕ} (v β : Fin (N + 1) → ℝ) :
    IsSqSpeedRelaxed v β = ∀ i : Fin (N + 1), (v i) ^ 2 ≤ β i := rfl
@[simp, grind =] lemma isSqSpeedRelaxed_iff {N : ℕ} (v β : Fin (N + 1) → ℝ) :
    IsSqSpeedRelaxed v β ↔ ∀ i : Fin (N + 1), (v i) ^ 2 ≤ β i := Iff.rfl

/-- Pointwise upper bound $\beta_i \le V_{i,\max}^2$ on the auxiliary squared-speed profile. -/
def IsSqSpeedLimitBounded {N : ℕ} (vMax β : Fin (N + 1) → ℝ) : Prop :=
  ∀ i : Fin (N + 1), β i ≤ (vMax i) ^ 2
lemma isSqSpeedLimitBounded_def {N : ℕ} (vMax β : Fin (N + 1) → ℝ) :
    IsSqSpeedLimitBounded vMax β = ∀ i : Fin (N + 1), β i ≤ (vMax i) ^ 2 := rfl
@[simp, grind =] lemma isSqSpeedLimitBounded_iff {N : ℕ} (vMax β : Fin (N + 1) → ℝ) :
    IsSqSpeedLimitBounded vMax β ↔ ∀ i : Fin (N + 1), β i ≤ (vMax i) ^ 2 := Iff.rfl

/-- Convexity of the quadratic epigraph constraint function `(s, b) ↦ s ^ 2 - b` on `ℝ × ℝ`. -/
theorem convexOn_sq_sub : ConvexOn ℝ Set.univ (fun x : ℝ × ℝ ↦ x.1 ^ 2 - x.2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  change (a * x.1 + b * y.1) ^ 2 - (a * x.2 + b * y.2) ≤
    a * (x.1 ^ 2 - x.2) + b * (y.1 ^ 2 - y.2)
  have hdiff :
      a * (x.1 ^ 2 - x.2) + b * (y.1 ^ 2 - y.2) -
          ((a * x.1 + b * y.1) ^ 2 - (a * x.2 + b * y.2)) =
        a * b * (x.1 - y.1) ^ 2 := by
    linear_combination (a * x.1 ^ 2 + b * y.1 ^ 2) * hab.symm
  have hnonneg : 0 ≤ a * b * (x.1 - y.1) ^ 2 := by positivity
  linarith

/-- Convexity of the squared-speed epigraph set `{(v, β) | IsSqSpeedRelaxed v β}`. -/
theorem convex_sqSpeedRelaxedSet {N : ℕ} :
    Convex ℝ {z : (Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ) | IsSqSpeedRelaxed z.1 z.2} := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  rw [Set.mem_ofPred_eq, isSqSpeedRelaxed_iff] at hz₁ hz₂ ⊢
  intro i
  have h₁ : (z₁.1 i) ^ 2 - z₁.2 i ≤ 0 := by linarith [hz₁ i]
  have h₂ : (z₂.1 i) ^ 2 - z₂.2 i ≤ 0 := by linarith [hz₂ i]
  have hconv :=
    convexOn_sq_sub.2 (x := (z₁.1 i, z₁.2 i)) trivial (y := (z₂.1 i, z₂.2 i)) trivial ha hb hab
  change (a * z₁.1 i + b * z₂.1 i) ^ 2 - (a * z₁.2 i + b * z₂.2 i) ≤
    a * ((z₁.1 i) ^ 2 - z₁.2 i) + b * ((z₂.1 i) ^ 2 - z₂.2 i) at hconv
  have hrhs : a * ((z₁.1 i) ^ 2 - z₁.2 i) + b * ((z₂.1 i) ^ 2 - z₂.2 i) ≤ 0 :=
    add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha h₁) (mul_nonpos_of_nonneg_of_nonpos hb h₂)
  change (a * z₁.1 i + b * z₂.1 i) ^ 2 ≤ a * z₁.2 i + b * z₂.2 i
  linarith

/-- Convexity of `{β | IsSqSpeedLimitBounded vMax β}`. -/
theorem convex_sqSpeedLimitBoundedSet {N : ℕ} (vMax : Fin (N + 1) → ℝ) :
    Convex ℝ {β : Fin (N + 1) → ℝ | IsSqSpeedLimitBounded vMax β} := by
  intro β₁ hβ₁ β₂ hβ₂ a b ha hb hab
  rw [Set.mem_ofPred_eq, isSqSpeedLimitBounded_iff] at hβ₁ hβ₂ ⊢
  intro i
  change a * β₁ i + b * β₂ i ≤ (vMax i) ^ 2
  calc
    a * β₁ i + b * β₂ i ≤ a * (vMax i) ^ 2 + b * (vMax i) ^ 2 :=
      add_le_add (mul_le_mul_of_nonneg_left (hβ₁ i) ha) (mul_le_mul_of_nonneg_left (hβ₂ i) hb)
    _ = (a + b) * (vMax i) ^ 2 := by ring
    _ = (vMax i) ^ 2 := by rw [hab, one_mul]

/-- Exact equivalence between `s ^ 2 ≤ b` and the hyperbolic cone inequality
`Optimization.IsHyperbolic 1 b s`. -/
theorem sq_le_iff_isHyperbolic {s b : ℝ} : s ^ 2 ≤ b ↔ Optimization.IsHyperbolic 1 b s := by
  rw [Optimization.isHyperbolic_def]
  exact ⟨fun h ↦ ⟨zero_le_one, le_trans (sq_nonneg s) h, by linarith⟩, fun ⟨_, _, h⟩ ↦ by linarith⟩

/-- Rotated second-order cone representation of `s ^ 2 ≤ b` in
`ProperCone.rotatedSecondOrderCone ℝ`. -/
theorem sq_le_iff_mem_rotatedSecondOrderCone {s b : ℝ} :
    s ^ 2 ≤ b ↔
      WithLp.toLp 2 (WithLp.toLp 2 ((1 : ℝ), b), Real.sqrt 2 * s) ∈
        ProperCone.rotatedSecondOrderCone ℝ :=
  sq_le_iff_isHyperbolic.trans (Optimization.isHyperbolic_iff_mem_rotatedSecondOrderCone 1 b s)

/-- Canonical Lorentz second-order cone representation of `s ^ 2 ≤ b` in
`ProperCone.secondOrderCone (WithLp 2 (ℝ × ℝ))`. -/
theorem sq_le_iff_mem_secondOrderCone {s b : ℝ} :
    s ^ 2 ≤ b ↔
      WithLp.toLp 2 ((1 + b) / 2, WithLp.toLp 2 ((1 - b) / 2, s)) ∈
        ProperCone.secondOrderCone (WithLp 2 (ℝ × ℝ)) :=
  sq_le_iff_isHyperbolic.trans (Optimization.isHyperbolic_iff_mem_secondOrderCone 1 b s)

/-- Speed-limit recovery from the squared-speed relaxation: when `0 ≤ vMax i` for every point `i`,
any positive speed profile `v` admitting `β` with `v_i^2 ≤ β_i ≤ V_{i,max}^2` satisfies the
physical speed limit `IsSpeedLimited vMax v`. -/
theorem isSpeedLimited_of_sqSpeedRelaxed {N : ℕ} {vMax v β : Fin (N + 1) → ℝ}
    (hvMax : ∀ i : Fin (N + 1), 0 ≤ vMax i) (hv : IsPositiveSpeed v)
    (hsq : IsSqSpeedRelaxed v β) (hlim : IsSqSpeedLimitBounded vMax β) :
    IsSpeedLimited vMax v := by
  rw [isSpeedLimited_iff]
  intro i
  have hvi : 0 < v i := isPositiveSpeed_iff.mp hv i
  have hchain : (v i) ^ 2 ≤ (vMax i) ^ 2 :=
    le_trans ((isSqSpeedRelaxed_iff v β).mp hsq i) ((isSqSpeedLimitBounded_iff vMax β).mp hlim i)
  refine ⟨hvi, ?_⟩
  by_contra! hlt
  nlinarith [hvMax i]

end SqSpeedRelaxation

/-! ### Coupled Relaxed Convex EETC Problem, Convexity, and Local-to-Global Optimality -/

section RelaxedProblem

/-- Decision tuple `(v, f, F, E, α, β)` of the relaxed convex EETC optimization problem over `N`
track segments. -/
abbrev RelaxedDecision (N : ℕ) : Type :=
  (Fin (N + 1) → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) × (Fin (N + 1) → ℝ)

/-- Feasibility predicate for the relaxed convex EETC model coupling positive speeds, squared-speed
epigraph and upper speed-limit bounds, relaxed punctuality, reciprocal-speed relaxation, affine
relaxed Davis drag, affine relaxed energy conservation, electrical conversion bounds, motor force
limits, and relaxed linear power bounds. -/
def TrainControlProgram.IsRelaxedFeasible {N : ℕ} (P : TrainControlProgram N)
    (v : Fin (N + 1) → ℝ) (f F E α : Fin N → ℝ) (β : Fin (N + 1) → ℝ) : Prop :=
  IsPositiveSpeed v ∧ IsSqSpeedRelaxed v β ∧ IsSqSpeedLimitBounded P.vMax β ∧
    IsRelaxedPunctual P.segLen P.targetTime α ∧ IsInvSpeedRelaxed v α ∧
    IsRelaxedDavisDrag P.davisA P.davisB P.davisC v β f ∧
    IsRelaxedEnergyBalanced P.segLen P.mass P.gravity P.altitudeDiff β f F ∧
    IsElectricalEnergyBounded P.segLen P.etaTrac P.etaBrake F E ∧
    IsEffortBounded P.fBrakeMax P.fTracMax F ∧
    IsRelaxedPowerBounded P.pBrakeMax P.pTracMax α F

lemma TrainControlProgram.isRelaxedFeasible_def {N : ℕ} (P : TrainControlProgram N)
    (v : Fin (N + 1) → ℝ) (f F E α : Fin N → ℝ) (β : Fin (N + 1) → ℝ) :
    P.IsRelaxedFeasible v f F E α β =
      (IsPositiveSpeed v ∧ IsSqSpeedRelaxed v β ∧ IsSqSpeedLimitBounded P.vMax β ∧
        IsRelaxedPunctual P.segLen P.targetTime α ∧ IsInvSpeedRelaxed v α ∧
        IsRelaxedDavisDrag P.davisA P.davisB P.davisC v β f ∧
        IsRelaxedEnergyBalanced P.segLen P.mass P.gravity P.altitudeDiff β f F ∧
        IsElectricalEnergyBounded P.segLen P.etaTrac P.etaBrake F E ∧
        IsEffortBounded P.fBrakeMax P.fTracMax F ∧
        IsRelaxedPowerBounded P.pBrakeMax P.pTracMax α F) := rfl

@[simp, grind =] lemma TrainControlProgram.isRelaxedFeasible_iff {N : ℕ}
    (P : TrainControlProgram N) (v : Fin (N + 1) → ℝ) (f F E α : Fin N → ℝ)
    (β : Fin (N + 1) → ℝ) :
    P.IsRelaxedFeasible v f F E α β ↔
      IsPositiveSpeed v ∧ IsSqSpeedRelaxed v β ∧ IsSqSpeedLimitBounded P.vMax β ∧
        IsRelaxedPunctual P.segLen P.targetTime α ∧ IsInvSpeedRelaxed v α ∧
        IsRelaxedDavisDrag P.davisA P.davisB P.davisC v β f ∧
        IsRelaxedEnergyBalanced P.segLen P.mass P.gravity P.altitudeDiff β f F ∧
        IsElectricalEnergyBounded P.segLen P.etaTrac P.etaBrake F E ∧
        IsEffortBounded P.fBrakeMax P.fTracMax F ∧
        IsRelaxedPowerBounded P.pBrakeMax P.pTracMax α F := Iff.rfl

section IsRelaxedFeasibleProjections
variable {N : ℕ} {P : TrainControlProgram N} {v : Fin (N + 1) → ℝ}
  {f F E α : Fin N → ℝ} {β : Fin (N + 1) → ℝ}

/-- Positive-speed projection from `TrainControlProgram.IsRelaxedFeasible`. -/
theorem TrainControlProgram.IsRelaxedFeasible.positiveSpeed
    (h : P.IsRelaxedFeasible v f F E α β) : IsPositiveSpeed v := h.1

/-- Squared-speed epigraph projection from `TrainControlProgram.IsRelaxedFeasible`. -/
theorem TrainControlProgram.IsRelaxedFeasible.sqSpeedRelaxed
    (h : P.IsRelaxedFeasible v f F E α β) : IsSqSpeedRelaxed v β := h.2.1

/-- Squared speed-limit projection from `TrainControlProgram.IsRelaxedFeasible`. -/
theorem TrainControlProgram.IsRelaxedFeasible.sqSpeedLimitBounded
    (h : P.IsRelaxedFeasible v f F E α β) : IsSqSpeedLimitBounded P.vMax β := h.2.2.1

/-- Relaxed punctuality projection from `TrainControlProgram.IsRelaxedFeasible`. -/
theorem TrainControlProgram.IsRelaxedFeasible.relaxedPunctual
    (h : P.IsRelaxedFeasible v f F E α β) : IsRelaxedPunctual P.segLen P.targetTime α := h.2.2.2.1

/-- Reciprocal-speed relaxation projection from `TrainControlProgram.IsRelaxedFeasible`. -/
theorem TrainControlProgram.IsRelaxedFeasible.invSpeedRelaxed
    (h : P.IsRelaxedFeasible v f F E α β) : IsInvSpeedRelaxed v α := h.2.2.2.2.1

/-- Relaxed Davis-drag projection from `TrainControlProgram.IsRelaxedFeasible`. -/
theorem TrainControlProgram.IsRelaxedFeasible.relaxedDavisDrag
    (h : P.IsRelaxedFeasible v f F E α β) :
    IsRelaxedDavisDrag P.davisA P.davisB P.davisC v β f := h.2.2.2.2.2.1

/-- Relaxed energy-balance projection from `TrainControlProgram.IsRelaxedFeasible`. -/
theorem TrainControlProgram.IsRelaxedFeasible.relaxedEnergyBalanced
    (h : P.IsRelaxedFeasible v f F E α β) :
    IsRelaxedEnergyBalanced P.segLen P.mass P.gravity P.altitudeDiff β f F := h.2.2.2.2.2.2.1

/-- Electrical conversion epigraph projection from `TrainControlProgram.IsRelaxedFeasible`. -/
theorem TrainControlProgram.IsRelaxedFeasible.electricalEnergyBounded
    (h : P.IsRelaxedFeasible v f F E α β) :
    IsElectricalEnergyBounded P.segLen P.etaTrac P.etaBrake F E := h.2.2.2.2.2.2.2.1

/-- Effort-limit projection from `TrainControlProgram.IsRelaxedFeasible`. -/
theorem TrainControlProgram.IsRelaxedFeasible.effortBounded
    (h : P.IsRelaxedFeasible v f F E α β) :
    IsEffortBounded P.fBrakeMax P.fTracMax F := h.2.2.2.2.2.2.2.2.1

/-- Relaxed power-limit projection from `TrainControlProgram.IsRelaxedFeasible`. -/
theorem TrainControlProgram.IsRelaxedFeasible.relaxedPowerBounded
    (h : P.IsRelaxedFeasible v f F E α β) :
    IsRelaxedPowerBounded P.pBrakeMax P.pTracMax α F := h.2.2.2.2.2.2.2.2.2

/-- Every relaxed feasible trajectory automatically satisfies the physical speed limits
`IsSpeedLimited P.vMax v` whenever `0 ≤ P.vMax i` for all `i`. -/
theorem TrainControlProgram.IsRelaxedFeasible.speedLimited
    (hvMax : ∀ i : Fin (N + 1), 0 ≤ P.vMax i) (h : P.IsRelaxedFeasible v f F E α β) :
    IsSpeedLimited P.vMax v :=
  isSpeedLimited_of_sqSpeedRelaxed hvMax h.positiveSpeed h.sqSpeedRelaxed h.sqSpeedLimitBounded

end IsRelaxedFeasibleProjections

/-- Feasible region of the relaxed convex EETC optimization problem. -/
def TrainControlProgram.relaxedFeasibleSet {N : ℕ} (P : TrainControlProgram N) :
    Set (RelaxedDecision N) :=
  {z | P.IsRelaxedFeasible z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2}
lemma TrainControlProgram.relaxedFeasibleSet_def {N : ℕ} (P : TrainControlProgram N) :
    P.relaxedFeasibleSet =
      {z | P.IsRelaxedFeasible z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2} := rfl
@[simp, grind =] lemma TrainControlProgram.mem_relaxedFeasibleSet_iff {N : ℕ}
    (P : TrainControlProgram N) (z : RelaxedDecision N) :
    z ∈ P.relaxedFeasibleSet ↔
      P.IsRelaxedFeasible z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2 := Iff.rfl

/-- Global optimality predicate for the relaxed convex EETC problem minimizing
`netElectricalEnergy` over `P.relaxedFeasibleSet`. -/
def TrainControlProgram.IsRelaxedOptimal {N : ℕ} (P : TrainControlProgram N)
    (z : RelaxedDecision N) : Prop :=
  z ∈ P.relaxedFeasibleSet ∧
    IsMinOn (fun w : RelaxedDecision N ↦ netElectricalEnergy w.2.2.2.1) P.relaxedFeasibleSet z
lemma TrainControlProgram.isRelaxedOptimal_def {N : ℕ} (P : TrainControlProgram N)
    (z : RelaxedDecision N) :
    P.IsRelaxedOptimal z =
      (z ∈ P.relaxedFeasibleSet ∧
        IsMinOn (fun w : RelaxedDecision N ↦ netElectricalEnergy w.2.2.2.1)
          P.relaxedFeasibleSet z) := rfl
@[simp, grind =] lemma TrainControlProgram.isRelaxedOptimal_iff {N : ℕ}
    (P : TrainControlProgram N) (z : RelaxedDecision N) :
    P.IsRelaxedOptimal z ↔
      z ∈ P.relaxedFeasibleSet ∧
        IsMinOn (fun w : RelaxedDecision N ↦ netElectricalEnergy w.2.2.2.1)
          P.relaxedFeasibleSet z := Iff.rfl

/-- Unconditional convexity of the coupled relaxed EETC feasible region `P.relaxedFeasibleSet` for
arbitrary `TrainControlProgram` parameters. -/
theorem TrainControlProgram.convex_relaxedFeasibleSet {N : ℕ} (P : TrainControlProgram N) :
    Convex ℝ P.relaxedFeasibleSet := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  rw [P.mem_relaxedFeasibleSet_iff] at hz₁ hz₂ ⊢
  have hpos_inv :=
    @convex_invSpeedRelaxedSet N (z₁.1, z₁.2.2.2.2.1) ⟨hz₁.positiveSpeed, hz₁.invSpeedRelaxed⟩
      (z₂.1, z₂.2.2.2.2.1) ⟨hz₂.positiveSpeed, hz₂.invSpeedRelaxed⟩ a b ha hb hab
  refine ⟨hpos_inv.1, ?_, ?_, ?_, hpos_inv.2, ?_, ?_, ?_, ?_, ?_⟩
  · exact @convex_sqSpeedRelaxedSet N (z₁.1, z₁.2.2.2.2.2) hz₁.sqSpeedRelaxed
      (z₂.1, z₂.2.2.2.2.2) hz₂.sqSpeedRelaxed a b ha hb hab
  · exact convex_sqSpeedLimitBoundedSet P.vMax hz₁.sqSpeedLimitBounded hz₂.sqSpeedLimitBounded
      ha hb hab
  · exact convex_relaxedPunctualSet P.segLen P.targetTime hz₁.relaxedPunctual hz₂.relaxedPunctual
      ha hb hab
  · exact @convex_relaxedDavisDragSet N P.davisA P.davisB P.davisC
      (z₁.1, z₁.2.2.2.2.2, z₁.2.1) hz₁.relaxedDavisDrag
      (z₂.1, z₂.2.2.2.2.2, z₂.2.1) hz₂.relaxedDavisDrag a b ha hb hab
  · exact @convex_relaxedEnergyBalancedSet N P.segLen P.mass P.gravity P.altitudeDiff
      (z₁.2.2.2.2.2, z₁.2.1, z₁.2.2.1) hz₁.relaxedEnergyBalanced
      (z₂.2.2.2.2.2, z₂.2.1, z₂.2.2.1) hz₂.relaxedEnergyBalanced a b ha hb hab
  · exact @convex_electricalEnergyBoundedSet N P.segLen P.etaTrac P.etaBrake
      (z₁.2.2.1, z₁.2.2.2.1) hz₁.electricalEnergyBounded
      (z₂.2.2.1, z₂.2.2.2.1) hz₂.electricalEnergyBounded a b ha hb hab
  · exact convex_effortBoundedSet P.fBrakeMax P.fTracMax hz₁.effortBounded hz₂.effortBounded
      ha hb hab
  · exact @convex_relaxedPowerBoundedSet N P.pBrakeMax P.pTracMax
      (z₁.2.2.2.2.1, z₁.2.2.1) hz₁.relaxedPowerBounded
      (z₂.2.2.2.2.1, z₂.2.2.1) hz₂.relaxedPowerBounded a b ha hb hab

/-- Convexity of the net electrical energy objective on `P.relaxedFeasibleSet`. -/
theorem convexOn_relaxedObjective {N : ℕ} (P : TrainControlProgram N) :
    ConvexOn ℝ P.relaxedFeasibleSet
      (fun w : RelaxedDecision N ↦ netElectricalEnergy w.2.2.2.1) := by
  refine ⟨P.convex_relaxedFeasibleSet, fun w₁ _ w₂ _ a b _ _ _ ↦ ?_⟩
  simp only [smul_eq_mul]
  change netElectricalEnergy (a • w₁.2.2.2.1 + b • w₂.2.2.2.1) ≤
    a * netElectricalEnergy w₁.2.2.2.1 + b * netElectricalEnergy w₂.2.2.2.1
  have hlin := (netElectricalEnergyLinearMap N).map_add (a • w₁.2.2.2.1) (b • w₂.2.2.2.1)
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hlin
  simp only [netElectricalEnergyLinearMap_apply] at hlin
  simp only [netElectricalEnergy_apply]; linarith

/-- Local-to-global optimality for the relaxed convex EETC problem: every local minimizer of net
electrical energy on `P.relaxedFeasibleSet` is a global optimum (`P.IsRelaxedOptimal`). -/
theorem TrainControlProgram.IsRelaxedOptimal.of_isLocalMinOn {N : ℕ}
    {P : TrainControlProgram N} {z : RelaxedDecision N} (hz : z ∈ P.relaxedFeasibleSet)
    (hloc : IsLocalMinOn (fun w : RelaxedDecision N ↦ netElectricalEnergy w.2.2.2.1)
      P.relaxedFeasibleSet z) :
    P.IsRelaxedOptimal z :=
  ⟨hz, IsMinOn.of_isLocalMinOn_of_convexOn hz hloc (convexOn_relaxedObjective P)⟩

/-- At every global optimum of the relaxed convex EETC problem, the electrical energy epigraph
bounds hold with segmentwise equality
`E i = minSegmentElecEnergy P.segLen P.etaTrac P.etaBrake (F i)`. -/
theorem elecEnergy_eq_minSegmentElecEnergy_of_isRelaxedOptimal {N : ℕ}
    {P : TrainControlProgram N} {z : RelaxedDecision N}
    (hopt : P.IsRelaxedOptimal z) (i : Fin N) :
    z.2.2.2.1 i = minSegmentElecEnergy P.segLen P.etaTrac P.etaBrake (z.2.2.1 i) := by
  obtain ⟨hz, hmin⟩ := (P.isRelaxedOptimal_iff z).mp hopt
  rw [P.mem_relaxedFeasibleSet_iff] at hz
  let EMin : Fin N → ℝ := fun j ↦ minSegmentElecEnergy P.segLen P.etaTrac P.etaBrake (z.2.2.1 j)
  let zMin : RelaxedDecision N := (z.1, z.2.1, z.2.2.1, EMin, z.2.2.2.2.1, z.2.2.2.2.2)
  have hle : ∀ j : Fin N, EMin j ≤ z.2.2.2.1 j :=
    (isElectricalEnergyBounded_iff_minSegmentElecEnergy_le P.segLen P.etaTrac P.etaBrake
      z.2.2.1 z.2.2.2.1).mp hz.electricalEnergyBounded
  have hzMin : zMin ∈ P.relaxedFeasibleSet := by
    rw [P.mem_relaxedFeasibleSet_iff]
    refine ⟨hz.positiveSpeed, hz.sqSpeedRelaxed, hz.sqSpeedLimitBounded, hz.relaxedPunctual,
      hz.invSpeedRelaxed, hz.relaxedDavisDrag, hz.relaxedEnergyBalanced, ?_, hz.effortBounded,
      hz.relaxedPowerBounded⟩
    rw [isElectricalEnergyBounded_iff_minSegmentElecEnergy_le]
    exact fun _ ↦ le_rfl
  have hsum_le : (∑ j : Fin N, z.2.2.2.1 j) ≤ ∑ j : Fin N, EMin j := by
    have hmin' : netElectricalEnergy z.2.2.2.1 ≤ netElectricalEnergy zMin.2.2.2.1 := hmin hzMin
    simpa only [netElectricalEnergy_apply] using hmin'
  have hsum_eq : (∑ j : Fin N, EMin j) = ∑ j : Fin N, z.2.2.2.1 j :=
    le_antisymm (Finset.sum_le_sum fun j _ ↦ hle j) hsum_le
  exact (((Finset.sum_eq_sum_iff_of_le (fun j _ ↦ hle j)).mp hsum_eq) i (Finset.mem_univ i)).symm

/-- Automatic uniform upper bound on auxiliary reciprocal speeds and uniform positive lower bound
on segment end-point speeds when `0 < P.segLen` and `0 < P.targetTime`. -/
theorem alpha_le_div_and_segSpeed_ge_div_of_isRelaxedFeasible {N : ℕ}
    {P : TrainControlProgram N} {v : Fin (N + 1) → ℝ} {f F E α : Fin N → ℝ}
    {β : Fin (N + 1) → ℝ} (hΔd : 0 < P.segLen) (hT : 0 < P.targetTime)
    (h : P.IsRelaxedFeasible v f F E α β) (i : Fin N) :
    α i ≤ P.targetTime / P.segLen ∧ P.segLen / P.targetTime ≤ v i.succ := by
  have hα_pos : ∀ j : Fin N, 0 < α j := fun j ↦
    lt_of_lt_of_le (one_div_pos.mpr (isPositiveSpeed_iff.mp h.positiveSpeed j.succ))
      ((isInvSpeedRelaxed_iff v α).mp h.invSpeedRelaxed j)
  have hpunc : (∑ j : Fin N, P.segLen * α j) = P.targetTime := by
    simpa only [isRelaxedPunctual_iff, relaxedJourneyTime_apply] using h.relaxedPunctual
  have hterm_le : P.segLen * α i ≤ P.targetTime := by
    rw [← hpunc]
    exact Finset.single_le_sum (fun j _ ↦ mul_nonneg hΔd.le (hα_pos j).le) (Finset.mem_univ i)
  have hα_le : α i ≤ P.targetTime / P.segLen := (le_div_iff₀ hΔd).mpr (by linarith)
  have hvi : 0 < v i.succ := isPositiveSpeed_iff.mp h.positiveSpeed i.succ
  have h1 : 1 / v i.succ * P.segLen ≤ P.targetTime :=
    (le_div_iff₀ hΔd).mp (le_trans ((isInvSpeedRelaxed_iff v α).mp h.invSpeedRelaxed i) hα_le)
  rw [one_div_mul_eq_div] at h1
  have hmul : P.segLen ≤ P.targetTime * v i.succ := (div_le_iff₀ hvi).mp h1
  exact ⟨hα_le, (div_le_iff₀ hT).mpr (by linarith)⟩

end RelaxedProblem

/-! ### Domain Enlargement, Orange-Star / Blue-Shaded Partition, and Exactness Theory -/

section PartitionAndExactness

/-- Canonical tight auxiliary reciprocal-speed lift `i ↦ 1 / v i.succ`. -/
noncomputable def invSpeedLift {N : ℕ} (v : Fin (N + 1) → ℝ) : Fin N → ℝ := fun i ↦ 1 / v i.succ
lemma invSpeedLift_def {N : ℕ} (v : Fin (N + 1) → ℝ) : invSpeedLift v = fun i ↦ 1 / v i.succ := rfl
@[simp, grind =] lemma invSpeedLift_apply {N : ℕ} (v : Fin (N + 1) → ℝ) (i : Fin N) :
    invSpeedLift v i = 1 / v i.succ := rfl

/-- Canonical tight auxiliary squared-speed lift `i ↦ (v i) ^ 2`. -/
def sqSpeedLift {N : ℕ} (v : Fin (N + 1) → ℝ) : Fin (N + 1) → ℝ := fun i ↦ (v i) ^ 2
lemma sqSpeedLift_def {N : ℕ} (v : Fin (N + 1) → ℝ) : sqSpeedLift v = fun i ↦ (v i) ^ 2 := rfl
@[simp, grind =] lemma sqSpeedLift_apply {N : ℕ} (v : Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    sqSpeedLift v i = (v i) ^ 2 := rfl

/-- Canonical embedding lifting an `OrigDecision N` tuple `(v, f, F, E)` to the tight
`RelaxedDecision N` tuple `(v, f, F, E, invSpeedLift v, sqSpeedLift v)`. -/
noncomputable def liftOrigDecision {N : ℕ} (z : OrigDecision N) : RelaxedDecision N :=
  (z.1, z.2.1, z.2.2.1, z.2.2.2, invSpeedLift z.1, sqSpeedLift z.1)
lemma liftOrigDecision_def {N : ℕ} (z : OrigDecision N) :
    liftOrigDecision z = (z.1, z.2.1, z.2.2.1, z.2.2.2, invSpeedLift z.1, sqSpeedLift z.1) := rfl

/-- Tight relaxation predicate expressing segmentwise equality $\alpha_i = 1 / v_i$ and pointwise
equality $\beta_i = v_i^2$ across all auxiliary variables. -/
def IsRelaxationTight {N : ℕ} (v : Fin (N + 1) → ℝ) (α : Fin N → ℝ)
    (β : Fin (N + 1) → ℝ) : Prop :=
  (∀ i : Fin N, α i = 1 / v i.succ) ∧ (∀ i : Fin (N + 1), β i = (v i) ^ 2)
lemma isRelaxationTight_def {N : ℕ} (v : Fin (N + 1) → ℝ) (α : Fin N → ℝ) (β : Fin (N + 1) → ℝ) :
    IsRelaxationTight v α β =
      ((∀ i : Fin N, α i = 1 / v i.succ) ∧ (∀ i : Fin (N + 1), β i = (v i) ^ 2)) := rfl
@[simp, grind =] lemma isRelaxationTight_iff {N : ℕ} (v : Fin (N + 1) → ℝ) (α : Fin N → ℝ)
    (β : Fin (N + 1) → ℝ) :
    IsRelaxationTight v α β ↔
      (∀ i : Fin N, α i = 1 / v i.succ) ∧ (∀ i : Fin (N + 1), β i = (v i) ^ 2) := Iff.rfl

/-- Function-equality characterization of `IsRelaxationTight` via `invSpeedLift` and
`sqSpeedLift`. -/
theorem isRelaxationTight_iff_eq_lifts {N : ℕ} (v : Fin (N + 1) → ℝ) (α : Fin N → ℝ)
    (β : Fin (N + 1) → ℝ) :
    IsRelaxationTight v α β ↔ α = invSpeedLift v ∧ β = sqSpeedLift v := by
  simp only [isRelaxationTight_iff, funext_iff, invSpeedLift_apply, sqSpeedLift_apply]

/-- Strict relaxation predicate expressing that at least one auxiliary reciprocal-speed or
squared-speed inequality holds strictly (`1 / v_i < α_i` or `v_i^2 < β_i`). -/
def IsRelaxationStrict {N : ℕ} (v : Fin (N + 1) → ℝ) (α : Fin N → ℝ)
    (β : Fin (N + 1) → ℝ) : Prop :=
  (∃ i : Fin N, 1 / v i.succ < α i) ∨ (∃ i : Fin (N + 1), (v i) ^ 2 < β i)
lemma isRelaxationStrict_def {N : ℕ} (v : Fin (N + 1) → ℝ) (α : Fin N → ℝ) (β : Fin (N + 1) → ℝ) :
    IsRelaxationStrict v α β =
      ((∃ i : Fin N, 1 / v i.succ < α i) ∨ (∃ i : Fin (N + 1), (v i) ^ 2 < β i)) := rfl
@[simp, grind =] lemma isRelaxationStrict_iff {N : ℕ} (v : Fin (N + 1) → ℝ) (α : Fin N → ℝ)
    (β : Fin (N + 1) → ℝ) :
    IsRelaxationStrict v α β ↔
      (∃ i : Fin N, 1 / v i.succ < α i) ∨ (∃ i : Fin (N + 1), (v i) ^ 2 < β i) := Iff.rfl

/-- Under `IsInvSpeedRelaxed v α` and `IsSqSpeedRelaxed v β`, `IsRelaxationStrict v α β` is the
exact logical negation of `IsRelaxationTight v α β`. -/
theorem isRelaxationStrict_iff_not_tight {N : ℕ} {v : Fin (N + 1) → ℝ} {α : Fin N → ℝ}
    {β : Fin (N + 1) → ℝ} (hα : IsInvSpeedRelaxed v α) (hβ : IsSqSpeedRelaxed v β) :
    IsRelaxationStrict v α β ↔ ¬ IsRelaxationTight v α β := by
  rw [isRelaxationStrict_iff, isRelaxationTight_iff]
  constructor
  · rintro (⟨i, hi⟩ | ⟨i, hi⟩) ⟨hα_eq, hβ_eq⟩
    · linarith [hα_eq i]
    · linarith [hβ_eq i]
  · intro hnot
    push Not at hnot
    by_cases h1 : ∀ i : Fin N, α i = 1 / v i.succ
    · obtain ⟨i, hi⟩ := hnot h1
      exact Or.inr ⟨i, lt_of_le_of_ne ((isSqSpeedRelaxed_iff v β).mp hβ i) (Ne.symm hi)⟩
    · push Not at h1
      obtain ⟨i, hi⟩ := h1
      exact Or.inl ⟨i, lt_of_le_of_ne ((isInvSpeedRelaxed_iff v α).mp hα i) (Ne.symm hi)⟩

/-- Tight subset (`orangeStarSet`) of `P.relaxedFeasibleSet` on which all auxiliary reciprocal-speed
and squared-speed inequalities hold with equality. -/
def TrainControlProgram.orangeStarSet {N : ℕ} (P : TrainControlProgram N) :
    Set (RelaxedDecision N) :=
  {z | z ∈ P.relaxedFeasibleSet ∧ IsRelaxationTight z.1 z.2.2.2.2.1 z.2.2.2.2.2}
lemma TrainControlProgram.orangeStarSet_def {N : ℕ} (P : TrainControlProgram N) :
    P.orangeStarSet =
      {z | z ∈ P.relaxedFeasibleSet ∧ IsRelaxationTight z.1 z.2.2.2.2.1 z.2.2.2.2.2} := rfl
@[simp, grind =] lemma TrainControlProgram.mem_orangeStarSet_iff {N : ℕ}
    (P : TrainControlProgram N) (z : RelaxedDecision N) :
    z ∈ P.orangeStarSet ↔
      z ∈ P.relaxedFeasibleSet ∧ IsRelaxationTight z.1 z.2.2.2.2.1 z.2.2.2.2.2 := Iff.rfl

/-- Strict-relaxation subset (`blueShadedSet`) of `P.relaxedFeasibleSet` generated where at least
one auxiliary relaxation inequality holds strictly. -/
def TrainControlProgram.blueShadedSet {N : ℕ} (P : TrainControlProgram N) :
    Set (RelaxedDecision N) :=
  {z | z ∈ P.relaxedFeasibleSet ∧ IsRelaxationStrict z.1 z.2.2.2.2.1 z.2.2.2.2.2}
lemma TrainControlProgram.blueShadedSet_def {N : ℕ} (P : TrainControlProgram N) :
    P.blueShadedSet =
      {z | z ∈ P.relaxedFeasibleSet ∧ IsRelaxationStrict z.1 z.2.2.2.2.1 z.2.2.2.2.2} := rfl
@[simp, grind =] lemma TrainControlProgram.mem_blueShadedSet_iff {N : ℕ}
    (P : TrainControlProgram N) (z : RelaxedDecision N) :
    z ∈ P.blueShadedSet ↔
      z ∈ P.relaxedFeasibleSet ∧ IsRelaxationStrict z.1 z.2.2.2.2.1 z.2.2.2.2.2 := Iff.rfl

/-- Feasible-domain enlargement: every original physical feasible solution `(v, f, F, E)` lifts via
`(invSpeedLift v, sqSpeedLift v)` to a relaxed feasible solution of `P`. -/
theorem TrainControlProgram.IsOrigFeasible.isRelaxedFeasible_lift {N : ℕ}
    {P : TrainControlProgram N} {v : Fin (N + 1) → ℝ} {f F E : Fin N → ℝ}
    (h : P.IsOrigFeasible v f F E) :
    P.IsRelaxedFeasible v f F E (invSpeedLift v) (sqSpeedLift v) := by
  rw [P.isRelaxedFeasible_iff]
  refine ⟨h.speedLimited.isPositiveSpeed, ?_, ?_, ?_, ?_, ?_, ?_, h.electricalEnergyBounded,
    h.effortBounded, ?_⟩
  · rw [isSqSpeedRelaxed_iff]; exact fun _ ↦ le_rfl
  · rw [isSqSpeedLimitBounded_iff]; intro i; simp only [sqSpeedLift_apply]
    exact pow_le_pow_left₀ (h.speedLimited.pos i).le (h.speedLimited.le_vMax i) 2
  · rw [isRelaxedPunctual_iff, relaxedJourneyTime_apply]
    have hcongr : (∑ i : Fin N, P.segLen * invSpeedLift v i) = journeyTime P.segLen v := by
      rw [journeyTime_def]
      exact Finset.sum_congr rfl fun i _ ↦ (div_eq_mul_one_div P.segLen (v i.succ)).symm
    rw [hcongr]; exact (isPunctual_iff P.segLen P.targetTime v).mp h.punctual
  · rw [isInvSpeedRelaxed_iff]; exact fun _ ↦ le_rfl
  · rw [isRelaxedDavisDrag_iff]; intro i; simp only [sqSpeedLift_apply, relaxedDavisDrag_sq]
    exact (isDavisDrag_iff P.davisA P.davisB P.davisC v f).mp h.davisDrag i
  · rw [isRelaxedEnergyBalanced_iff]; intro i; simp only [sqSpeedLift_apply]
    exact (isMechanicalEnergyBalanced_iff P.segLen P.mass P.gravity P.altitudeDiff v f F).mp
      h.mechanicalEnergyBalanced i
  · rw [isRelaxedPowerBounded_iff]; intro i
    obtain ⟨hl, hu⟩ := (isPowerBounded_iff P.pBrakeMax P.pTracMax v F).mp h.powerBounded i
    simp only [invSpeedLift_apply]
    have hdiv1 : -P.pBrakeMax * (1 / v i.succ) = -P.pBrakeMax / v i.succ :=
      (div_eq_mul_one_div _ _).symm
    have hdiv2 : P.pTracMax * (1 / v i.succ) = P.pTracMax / v i.succ :=
      (div_eq_mul_one_div _ _).symm
    exact ⟨by linarith, by linarith⟩

/-- Every original feasible decision `z ∈ P.origFeasibleSet` embeds via `liftOrigDecision` directly
into `P.orangeStarSet`. -/
theorem liftOrigDecision_mem_orangeStarSet {N : ℕ} {P : TrainControlProgram N}
    {z : OrigDecision N} (hz : z ∈ P.origFeasibleSet) :
    liftOrigDecision z ∈ P.orangeStarSet := by
  rw [P.mem_orangeStarSet_iff, P.mem_relaxedFeasibleSet_iff, liftOrigDecision_def]
  exact ⟨((P.mem_origFeasibleSet_iff z).mp hz).isRelaxedFeasible_lift, ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩⟩

/-- Exact union decomposition of `P.relaxedFeasibleSet` into `P.orangeStarSet` and
`P.blueShadedSet`. -/
theorem relaxedFeasibleSet_eq_orangeStar_union_blueShaded {N : ℕ} (P : TrainControlProgram N) :
    P.relaxedFeasibleSet = P.orangeStarSet ∪ P.blueShadedSet := by
  ext z
  simp only [Set.mem_union, P.mem_orangeStarSet_iff, P.mem_blueShadedSet_iff]
  refine ⟨fun hz ↦ ?_, fun h ↦ h.elim And.left And.left⟩
  have hz' := (P.mem_relaxedFeasibleSet_iff z).mp hz
  by_cases htight : IsRelaxationTight z.1 z.2.2.2.2.1 z.2.2.2.2.2
  · exact Or.inl ⟨hz, htight⟩
  · exact Or.inr ⟨hz,
      (isRelaxationStrict_iff_not_tight hz'.invSpeedRelaxed hz'.sqSpeedRelaxed).mpr htight⟩

/-- Disjointness of `P.orangeStarSet` and `P.blueShadedSet`. -/
theorem disjoint_orangeStarSet_blueShadedSet {N : ℕ} (P : TrainControlProgram N) :
    Disjoint P.orangeStarSet P.blueShadedSet := by
  rw [Set.disjoint_left]
  intro z horange hblue
  obtain ⟨hz, htight⟩ := (P.mem_orangeStarSet_iff z).mp horange
  obtain ⟨_, hstrict⟩ := (P.mem_blueShadedSet_iff z).mp hblue
  have hz' := (P.mem_relaxedFeasibleSet_iff z).mp hz
  exact (isRelaxationStrict_iff_not_tight hz'.invSpeedRelaxed hz'.sqSpeedRelaxed).mp hstrict htight

/-- Exact characterization of `P.orangeStarSet`: when `0 ≤ P.vMax i` for all `i`, a relaxed tuple
`z` belongs to `P.orangeStarSet` if and only if its physical projection `(v, f, F, E)` is feasible
for the original EETC problem and its auxiliary variables equal `(invSpeedLift v, sqSpeedLift v)`.
-/
theorem mem_orangeStarSet_iff_isOrigFeasible {N : ℕ} {P : TrainControlProgram N}
    (hvMax : ∀ i : Fin (N + 1), 0 ≤ P.vMax i) (z : RelaxedDecision N) :
    z ∈ P.orangeStarSet ↔
      P.IsOrigFeasible z.1 z.2.1 z.2.2.1 z.2.2.2.1 ∧
        z.2.2.2.2.1 = invSpeedLift z.1 ∧ z.2.2.2.2.2 = sqSpeedLift z.1 := by
  rw [P.mem_orangeStarSet_iff, P.mem_relaxedFeasibleSet_iff, isRelaxationTight_iff_eq_lifts]
  refine ⟨fun ⟨hz, hα, hβ⟩ ↦ ⟨?_, hα, hβ⟩, fun ⟨horig, hα, hβ⟩ ↦ ?_⟩
  · rw [P.isOrigFeasible_iff]
    refine ⟨hz.speedLimited hvMax, ?_, ?_, ?_, hz.electricalEnergyBounded, hz.effortBounded, ?_⟩
    · rw [isPunctual_iff, journeyTime_def]
      have hpunc := (isRelaxedPunctual_iff P.segLen P.targetTime z.2.2.2.2.1).mp hz.relaxedPunctual
      rw [relaxedJourneyTime_apply, hα] at hpunc
      have hcongr :
          (∑ i : Fin N, P.segLen / z.1 i.succ) = ∑ i : Fin N, P.segLen * invSpeedLift z.1 i :=
        Finset.sum_congr rfl fun i _ ↦ div_eq_mul_one_div P.segLen (z.1 i.succ)
      rw [hcongr, hpunc]
    · rw [isDavisDrag_iff]; intro i
      have hd := (isRelaxedDavisDrag_iff P.davisA P.davisB P.davisC z.1 z.2.2.2.2.2 z.2.1).mp
        hz.relaxedDavisDrag i
      rwa [hβ, sqSpeedLift_apply, relaxedDavisDrag_sq] at hd
    · rw [isMechanicalEnergyBalanced_iff]; intro i
      simpa only [hβ, sqSpeedLift_apply] using
        (isRelaxedEnergyBalanced_iff P.segLen P.mass P.gravity P.altitudeDiff
          z.2.2.2.2.2 z.2.1 z.2.2.1).mp hz.relaxedEnergyBalanced i
    · rw [isPowerBounded_iff]; intro i
      obtain ⟨hl, hu⟩ :=
        (isRelaxedPowerBounded_iff P.pBrakeMax P.pTracMax z.2.2.2.2.1 z.2.2.1).mp
          hz.relaxedPowerBounded i
      rw [hα, invSpeedLift_apply] at hl hu
      have hdiv1 : -P.pBrakeMax / z.1 i.succ = -P.pBrakeMax * (1 / z.1 i.succ) :=
        div_eq_mul_one_div _ _
      have hdiv2 : P.pTracMax / z.1 i.succ = P.pTracMax * (1 / z.1 i.succ) :=
        div_eq_mul_one_div _ _
      exact ⟨by linarith, by linarith⟩
  · rw [hα, hβ]; exact ⟨horig.isRelaxedFeasible_lift, rfl, rfl⟩

/-- Under nonnegative segment length `0 ≤ P.segLen`, every relaxed feasible trajectory has physical
elapsed time `journeyTime P.segLen z.1 ≤ P.targetTime`. -/
theorem journeyTime_le_targetTime_of_mem_relaxedFeasibleSet {N : ℕ} {P : TrainControlProgram N}
    {z : RelaxedDecision N} (hΔd : 0 ≤ P.segLen) (hz : z ∈ P.relaxedFeasibleSet) :
    journeyTime P.segLen z.1 ≤ P.targetTime := by
  have hz' := (P.mem_relaxedFeasibleSet_iff z).mp hz
  exact (journeyTime_le_relaxedJourneyTime hΔd hz'.invSpeedRelaxed).trans_eq
    ((isRelaxedPunctual_iff P.segLen P.targetTime z.2.2.2.2.1).mp hz'.relaxedPunctual)

/-- Strict early-arrival mechanism: if `0 < P.segLen`, `z ∈ P.relaxedFeasibleSet`, and at least one
reciprocal-speed inequality `1 / v_i < α_i` is strict, then
`journeyTime P.segLen z.1 < P.targetTime`. -/
theorem journeyTime_lt_targetTime_of_strict_invSpeed {N : ℕ} {P : TrainControlProgram N}
    {z : RelaxedDecision N} (hΔd : 0 < P.segLen) (hz : z ∈ P.relaxedFeasibleSet)
    (hstrict : ∃ i : Fin N, 1 / z.1 i.succ < z.2.2.2.2.1 i) :
    journeyTime P.segLen z.1 < P.targetTime := by
  obtain ⟨i₀, hi₀⟩ := hstrict
  have hz' := (P.mem_relaxedFeasibleSet_iff z).mp hz
  rw [journeyTime_def, ← (isRelaxedPunctual_iff _ _ _).mp hz'.relaxedPunctual,
    relaxedJourneyTime_apply]
  refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left
      ((isInvSpeedRelaxed_iff z.1 z.2.2.2.2.1).mp hz'.invSpeedRelaxed j) hΔd.le
  · rw [div_eq_mul_one_div]; exact mul_lt_mul_of_pos_left hi₀ hΔd

/-- Any relaxed feasible point with at least one strict reciprocal-speed inequality `1 / v_i < α_i`
violates original physical feasibility when `0 < P.segLen`. -/
theorem not_isOrigFeasible_of_strict_invSpeed {N : ℕ} {P : TrainControlProgram N}
    {z : RelaxedDecision N} (hΔd : 0 < P.segLen) (hz : z ∈ P.relaxedFeasibleSet)
    (hstrict : ∃ i : Fin N, 1 / z.1 i.succ < z.2.2.2.2.1 i) :
    ¬ P.IsOrigFeasible z.1 z.2.1 z.2.2.1 z.2.2.2.1 := fun horig ↦ by
  linarith [journeyTime_lt_targetTime_of_strict_invSpeed hΔd hz hstrict,
    (isPunctual_iff P.segLen P.targetTime z.1).mp horig.punctual]

/-- Physical invalidity of the strict-relaxation region: when `0 < N`, `0 < P.segLen`,
`P.mass ≠ 0`, and `P.davisC ≠ 0`, no element of `P.blueShadedSet` satisfies `P.IsOrigFeasible`. -/
theorem not_isOrigFeasible_of_mem_blueShadedSet {N : ℕ} {P : TrainControlProgram N}
    {z : RelaxedDecision N} (hN : 0 < N) (hΔd : 0 < P.segLen) (hM : P.mass ≠ 0)
    (hC : P.davisC ≠ 0) (hblue : z ∈ P.blueShadedSet) :
    ¬ P.IsOrigFeasible z.1 z.2.1 z.2.2.1 z.2.2.2.1 := by
  obtain ⟨hz, hstrict⟩ := (P.mem_blueShadedSet_iff z).mp hblue
  rcases (isRelaxationStrict_iff _ _ _).mp hstrict with hstrict_α | ⟨k, hk⟩
  · exact not_isOrigFeasible_of_strict_invSpeed hΔd hz hstrict_α
  · intro horig
    have hz' := (P.mem_relaxedFeasibleSet_iff z).mp hz
    have hβ_succ : ∀ i : Fin N, z.2.2.2.2.2 i.succ = (z.1 i.succ) ^ 2 := fun i ↦ by
      have hd₁ := (isDavisDrag_iff P.davisA P.davisB P.davisC z.1 z.2.1).mp horig.davisDrag i
      have hd₂ := (isRelaxedDavisDrag_iff P.davisA P.davisB P.davisC z.1 z.2.2.2.2.2 z.2.1).mp
        hz'.relaxedDavisDrag i
      rw [davisDrag_apply] at hd₁; rw [relaxedDavisDrag_apply] at hd₂
      have hmul : P.davisC * (z.2.2.2.2.2 i.succ - (z.1 i.succ) ^ 2) = 0 := by
        linear_combination hd₁ - hd₂
      exact (mul_eq_zero.mp hmul).elim (fun hC0 ↦ absurd hC0 hC) fun hsub ↦ by linarith
    have hβ_zero : z.2.2.2.2.2 0 = (z.1 0) ^ 2 := by
      let i₀ : Fin N := ⟨0, hN⟩
      have hi₀_cast : i₀.castSucc = 0 := rfl
      have he₁ := (isMechanicalEnergyBalanced_iff P.segLen P.mass P.gravity P.altitudeDiff
        z.1 z.2.1 z.2.2.1).mp horig.mechanicalEnergyBalanced i₀
      have he₂ := (isRelaxedEnergyBalanced_iff P.segLen P.mass P.gravity P.altitudeDiff
        z.2.2.2.2.2 z.2.1 z.2.2.1).mp hz'.relaxedEnergyBalanced i₀
      rw [hi₀_cast] at he₁; rw [hβ_succ i₀, hi₀_cast] at he₂
      have hmul : P.mass * (z.2.2.2.2.2 0 - (z.1 0) ^ 2) = 0 := by
        linear_combination 2 * he₂ - 2 * he₁
      exact (mul_eq_zero.mp hmul).elim (fun hM0 ↦ absurd hM0 hM) fun hsub ↦ by linarith
    linarith [(Fin.cases hβ_zero hβ_succ : ∀ j : Fin (N + 1), z.2.2.2.2.2 j = (z.1 j) ^ 2) k]

/-- Exact physical equivalence on `P.relaxedFeasibleSet`: under `0 < N`, `0 < P.segLen`,
`P.mass ≠ 0`, `P.davisC ≠ 0`, and `∀ i, 0 ≤ P.vMax i`, a relaxed feasible point `z` satisfies
`P.IsOrigFeasible` if and only if `z ∈ P.orangeStarSet`. -/
theorem isOrigFeasible_iff_mem_orangeStarSet_of_mem_relaxedFeasibleSet {N : ℕ}
    {P : TrainControlProgram N} {z : RelaxedDecision N} (hN : 0 < N) (hΔd : 0 < P.segLen)
    (hM : P.mass ≠ 0) (hC : P.davisC ≠ 0) (hvMax : ∀ i : Fin (N + 1), 0 ≤ P.vMax i)
    (hz : z ∈ P.relaxedFeasibleSet) :
    P.IsOrigFeasible z.1 z.2.1 z.2.2.1 z.2.2.2.1 ↔ z ∈ P.orangeStarSet := by
  refine ⟨fun horig ↦ ?_,
    fun horange ↦ ((mem_orangeStarSet_iff_isOrigFeasible hvMax z).mp horange).1⟩
  have hunion : z ∈ P.orangeStarSet ∪ P.blueShadedSet := by
    rwa [← relaxedFeasibleSet_eq_orangeStar_union_blueShaded P]
  exact hunion.elim id fun hblue ↦
    absurd horig (not_isOrigFeasible_of_mem_blueShadedSet hN hΔd hM hC hblue)

/-- Global relaxation lower-bound theorem: any global optimum `zStar` of the relaxed convex EETC
problem achieves net electrical energy at most that of every `z ∈ P.origFeasibleSet`. -/
theorem relaxedOptimal_le_origFeasible {N : ℕ} {P : TrainControlProgram N}
    {zStar : RelaxedDecision N} {z : OrigDecision N}
    (hopt : P.IsRelaxedOptimal zStar) (hz : z ∈ P.origFeasibleSet) :
    netElectricalEnergy zStar.2.2.2.1 ≤ netElectricalEnergy z.2.2.2 :=
  ((P.isRelaxedOptimal_iff zStar).mp hopt).2
    (((P.mem_orangeStarSet_iff (liftOrigDecision z)).mp (liftOrigDecision_mem_orangeStarSet hz)).1)

/-- Exactness optimality transfer: when `0 ≤ P.vMax i` for all `i`, if a global optimum `zStar` of
the relaxed convex EETC problem lies in `P.orangeStarSet`, then its physical decision projection
`(zStar.1, zStar.2.1, zStar.2.2.1, zStar.2.2.2.1)` is a global optimum (`P.IsOrigOptimal`). -/
theorem isOrigOptimal_of_isRelaxedOptimal_orangeStar {N : ℕ} {P : TrainControlProgram N}
    {zStar : RelaxedDecision N} (hvMax : ∀ i : Fin (N + 1), 0 ≤ P.vMax i)
    (hopt : P.IsRelaxedOptimal zStar) (horange : zStar ∈ P.orangeStarSet) :
    P.IsOrigOptimal (zStar.1, zStar.2.1, zStar.2.2.1, zStar.2.2.2.1) := by
  rw [P.isOrigOptimal_iff, P.mem_origFeasibleSet_iff]
  exact ⟨((mem_orangeStarSet_iff_isOrigFeasible hvMax zStar).mp horange).1,
    fun _ hw ↦ relaxedOptimal_le_origFeasible hopt hw⟩

end PartitionAndExactness

/-! ### Relative Exactness Deviation Metrics -/

section RelativeDeviationMetrics

/-- Segmentwise relative deviation $(\alpha_i - 1 / v_i) / (1 / v_i)$ between auxiliary variable
`α i` and physical reciprocal speed `1 / v i.succ`. -/
noncomputable def relInvSpeedDev {N : ℕ} (v : Fin (N + 1) → ℝ) (α : Fin N → ℝ) (i : Fin N) : ℝ :=
  (α i - 1 / v i.succ) / (1 / v i.succ)
lemma relInvSpeedDev_def {N : ℕ} (v : Fin (N + 1) → ℝ) (α : Fin N → ℝ) (i : Fin N) :
    relInvSpeedDev v α i = (α i - 1 / v i.succ) / (1 / v i.succ) := rfl
@[simp, grind =] lemma relInvSpeedDev_apply {N : ℕ} (v : Fin (N + 1) → ℝ) (α : Fin N → ℝ)
    (i : Fin N) : relInvSpeedDev v α i = (α i - 1 / v i.succ) / (1 / v i.succ) := rfl

/-- Algebraic simplification `relInvSpeedDev v α i = α i * v i.succ - 1` whenever `v i.succ ≠ 0`. -/
theorem relInvSpeedDev_eq_mul_sub_one {N : ℕ} {v : Fin (N + 1) → ℝ} (α : Fin N → ℝ) {i : Fin N}
    (hv : v i.succ ≠ 0) : relInvSpeedDev v α i = α i * v i.succ - 1 := by
  rw [relInvSpeedDev_apply]; field_simp

/-- Pointwise relative deviation $(\beta_i - v_i^2) / v_i^2$ between auxiliary variable `β i` and
physical squared speed `(v i) ^ 2`. -/
noncomputable def relSqSpeedDev {N : ℕ} (v β : Fin (N + 1) → ℝ) (i : Fin (N + 1)) : ℝ :=
  (β i - (v i) ^ 2) / (v i) ^ 2
lemma relSqSpeedDev_def {N : ℕ} (v β : Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    relSqSpeedDev v β i = (β i - (v i) ^ 2) / (v i) ^ 2 := rfl
@[simp, grind =] lemma relSqSpeedDev_apply {N : ℕ} (v β : Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    relSqSpeedDev v β i = (β i - (v i) ^ 2) / (v i) ^ 2 := rfl

/-- Nonnegativity of `relInvSpeedDev` at every segment of a relaxed feasible point. -/
theorem relInvSpeedDev_nonneg_of_mem_relaxedFeasibleSet {N : ℕ} {P : TrainControlProgram N}
    {z : RelaxedDecision N} (hz : z ∈ P.relaxedFeasibleSet) (i : Fin N) :
    0 ≤ relInvSpeedDev z.1 z.2.2.2.2.1 i := by
  have hz' := (P.mem_relaxedFeasibleSet_iff z).mp hz
  have hvi : 0 < z.1 i.succ := isPositiveSpeed_iff.mp hz'.positiveSpeed i.succ
  have hle : 1 / z.1 i.succ ≤ z.2.2.2.2.1 i :=
    (isInvSpeedRelaxed_iff z.1 z.2.2.2.2.1).mp hz'.invSpeedRelaxed i
  rw [relInvSpeedDev_apply]; exact div_nonneg (by linarith) (by positivity)

/-- Nonnegativity of `relSqSpeedDev` at every candidate point of a relaxed feasible point. -/
theorem relSqSpeedDev_nonneg_of_mem_relaxedFeasibleSet {N : ℕ} {P : TrainControlProgram N}
    {z : RelaxedDecision N} (hz : z ∈ P.relaxedFeasibleSet) (i : Fin (N + 1)) :
    0 ≤ relSqSpeedDev z.1 z.2.2.2.2.2 i := by
  have hz' := (P.mem_relaxedFeasibleSet_iff z).mp hz
  have hle : (z.1 i) ^ 2 ≤ z.2.2.2.2.2 i :=
    (isSqSpeedRelaxed_iff z.1 z.2.2.2.2.2).mp hz'.sqSpeedRelaxed i
  rw [relSqSpeedDev_apply]; exact div_nonneg (by linarith) (sq_nonneg _)

/-- For any positive speed profile `v`, all reciprocal-speed and squared-speed relative deviations
vanish if and only if `IsRelaxationTight v α β` holds. -/
theorem relDev_eq_zero_iff_isRelaxationTight {N : ℕ} {v : Fin (N + 1) → ℝ} {α : Fin N → ℝ}
    {β : Fin (N + 1) → ℝ} (hv : IsPositiveSpeed v) :
    ((∀ i : Fin N, relInvSpeedDev v α i = 0) ∧ (∀ i : Fin (N + 1), relSqSpeedDev v β i = 0)) ↔
      IsRelaxationTight v α β := by
  rw [isRelaxationTight_iff]
  refine ⟨fun ⟨hα, hβ⟩ ↦ ⟨fun i ↦ ?_, fun i ↦ ?_⟩, fun ⟨hα, hβ⟩ ↦
    ⟨fun i ↦ by rw [relInvSpeedDev_apply, hα i, sub_self, zero_div],
      fun i ↦ by rw [relSqSpeedDev_apply, hβ i, sub_self, zero_div]⟩⟩
  · have hne : (1 : ℝ) / v i.succ ≠ 0 := one_div_ne_zero (isPositiveSpeed_iff.mp hv i.succ).ne'
    have h0 := hα i; rw [relInvSpeedDev_apply, div_eq_zero_iff] at h0
    exact h0.elim (fun hsub ↦ by linarith) fun hbot ↦ absurd hbot hne
  · have hne : (v i) ^ 2 ≠ 0 := pow_ne_zero 2 (isPositiveSpeed_iff.mp hv i).ne'
    have h0 := hβ i; rw [relSqSpeedDev_apply, div_eq_zero_iff] at h0
    exact h0.elim (fun hsub ↦ by linarith) fun hbot ↦ absurd hbot hne

/-- A relaxed feasible solution `z ∈ P.relaxedFeasibleSet` lies in `P.orangeStarSet` if and only if
both relative exactness deviation profiles `relInvSpeedDev` and `relSqSpeedDev` vanish identically.
-/
theorem mem_orangeStarSet_iff_relDev_eq_zero {N : ℕ} {P : TrainControlProgram N}
    {z : RelaxedDecision N} (hz : z ∈ P.relaxedFeasibleSet) :
    z ∈ P.orangeStarSet ↔
      (∀ i : Fin N, relInvSpeedDev z.1 z.2.2.2.2.1 i = 0) ∧
        (∀ i : Fin (N + 1), relSqSpeedDev z.1 z.2.2.2.2.2 i = 0) := by
  have hz' := (P.mem_relaxedFeasibleSet_iff z).mp hz
  rw [P.mem_orangeStarSet_iff, ← relDev_eq_zero_iff_isRelaxationTight hz'.positiveSpeed]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hz, h⟩⟩

/-- Quantitative punctuality exactness bound: if `0 ≤ P.segLen`, `z ∈ P.relaxedFeasibleSet`, and
every segment reciprocal-speed relative deviation satisfies `relInvSpeedDev z.1 z.2.2.2.2.1 i ≤ ε`,
then `P.targetTime ≤ (1 + ε) * journeyTime P.segLen z.1`. -/
theorem targetTime_le_of_relInvSpeedDev_le {N : ℕ} {P : TrainControlProgram N}
    {z : RelaxedDecision N} {ε : ℝ} (hΔd : 0 ≤ P.segLen) (hz : z ∈ P.relaxedFeasibleSet)
    (hε : ∀ i : Fin N, relInvSpeedDev z.1 z.2.2.2.2.1 i ≤ ε) :
    P.targetTime ≤ (1 + ε) * journeyTime P.segLen z.1 := by
  have hz' := (P.mem_relaxedFeasibleSet_iff z).mp hz
  have hpunc : (∑ i : Fin N, P.segLen * z.2.2.2.2.1 i) = P.targetTime := by
    simpa only [isRelaxedPunctual_iff, relaxedJourneyTime_apply] using hz'.relaxedPunctual
  rw [← hpunc, journeyTime_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hinv_pos : 0 < 1 / z.1 i.succ := one_div_pos.mpr (isPositiveSpeed_iff.mp hz'.positiveSpeed _)
  have hdiv := hε i; rw [relInvSpeedDev_apply, div_le_iff₀ hinv_pos] at hdiv
  calc
    P.segLen * z.2.2.2.2.1 i ≤ P.segLen * ((1 + ε) * (1 / z.1 i.succ)) :=
      mul_le_mul_of_nonneg_left (by linarith) hΔd
    _ = (1 + ε) * (P.segLen / z.1 i.succ) := by rw [div_eq_mul_one_div]; ring

end RelativeDeviationMetrics

/-! ### Concrete Qingdao Metro Line 11 ($N = 238$) Relaxation Benchmarks -/

section QingdaoRelaxationBenchmarks

private lemma qingdaoMetroBenchmark_vMax_nonneg (k : Fin 239) :
    0 ≤ qingdaoMetroBenchmark.vMax k :=
  le_trans (qingdaoCruiseDecision_isOrigFeasible.speedLimited.pos k).le
    (qingdaoCruiseDecision_isOrigFeasible.speedLimited.le_vMax k)

/-- Convexity of the coupled relaxed EETC feasible region on the concrete 238-segment Qingdao Metro
Line 11 benchmark `qingdaoMetroBenchmark` (contrasting with the nonconvex physical feasible region
`not_convex_qingdaoMetroBenchmark_origFeasibleSet`). -/
theorem convex_qingdaoMetroBenchmark_relaxedFeasibleSet :
    Convex ℝ qingdaoMetroBenchmark.relaxedFeasibleSet :=
  qingdaoMetroBenchmark.convex_relaxedFeasibleSet

/-- Nonemptiness of the tight `orangeStarSet` on the 238-segment Qingdao Metro Line 11 benchmark. -/
theorem qingdaoMetroBenchmark_orangeStarSet_nonempty :
    qingdaoMetroBenchmark.orangeStarSet.Nonempty :=
  ⟨liftOrigDecision (qingdaoDecisionOf qingdaoCruiseSpeed),
    liftOrigDecision_mem_orangeStarSet qingdaoCruiseDecision_isOrigFeasible⟩

/-- Nonemptiness of the strict-relaxation `blueShadedSet` on the 238-segment Qingdao Metro Line 11
benchmark, witnessed by the midpoint of the lifted cruising and perturbed trajectories. -/
theorem qingdaoMetroBenchmark_blueShadedSet_nonempty :
    qingdaoMetroBenchmark.blueShadedSet.Nonempty := by
  let w₁ := liftOrigDecision (qingdaoDecisionOf qingdaoCruiseSpeed)
  let w₂ := liftOrigDecision (qingdaoDecisionOf qingdaoPerturbedSpeed)
  let wMid : RelaxedDecision 238 := (1 / 2 : ℝ) • w₁ + (1 / 2 : ℝ) • w₂
  have hw₁ : w₁ ∈ qingdaoMetroBenchmark.relaxedFeasibleSet :=
    ((qingdaoMetroBenchmark.mem_orangeStarSet_iff w₁).mp
      (liftOrigDecision_mem_orangeStarSet qingdaoCruiseDecision_isOrigFeasible)).1
  have hw₂ : w₂ ∈ qingdaoMetroBenchmark.relaxedFeasibleSet :=
    ((qingdaoMetroBenchmark.mem_orangeStarSet_iff w₂).mp
      (liftOrigDecision_mem_orangeStarSet qingdaoPerturbedDecision_isOrigFeasible)).1
  have hwMid : wMid ∈ qingdaoMetroBenchmark.relaxedFeasibleSet :=
    qingdaoMetroBenchmark.convex_relaxedFeasibleSet hw₁ hw₂
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hnot_orange : wMid ∉ qingdaoMetroBenchmark.orangeStarSet := fun horange ↦ by
    have horig :=
      ((mem_orangeStarSet_iff_isOrigFeasible qingdaoMetroBenchmark_vMax_nonneg wMid).mp horange).1
    have hΔd : 0 < qingdaoMetroBenchmark.segLen := by change 0 < (2707 / 238 : ℝ); norm_num
    have hne : ∃ i : Fin 238, qingdaoCruiseSpeed i.succ ≠ qingdaoPerturbedSpeed i.succ :=
      ⟨⟨0, by omega⟩, by change (2707 / 140 : ℝ) ≠ (96 / 5 : ℝ); norm_num⟩
    have hlt := journeyTime_midpoint_lt hΔd
      qingdaoCruiseDecision_isOrigFeasible.speedLimited.isPositiveSpeed
      qingdaoPerturbedDecision_isOrigFeasible.speedLimited.isPositiveSpeed hne
    have hp₁ := (isPunctual_iff _ _ _).mp qingdaoCruiseDecision_isOrigFeasible.punctual
    have hp₂ := (isPunctual_iff _ _ _).mp qingdaoPerturbedDecision_isOrigFeasible.punctual
    have hpm :
        journeyTime qingdaoMetroBenchmark.segLen
          ((1 / 2 : ℝ) • qingdaoCruiseSpeed + (1 / 2 : ℝ) • qingdaoPerturbedSpeed) =
          qingdaoMetroBenchmark.targetTime :=
      (isPunctual_iff _ _ _).mp horig.punctual
    linarith
  have hunion :
      wMid ∈ qingdaoMetroBenchmark.orangeStarSet ∪ qingdaoMetroBenchmark.blueShadedSet := by
    rwa [← relaxedFeasibleSet_eq_orangeStar_union_blueShaded qingdaoMetroBenchmark]
  exact hunion.elim (fun horange ↦ absurd horange hnot_orange) fun hblue ↦ ⟨wMid, hblue⟩

/-- Strict feasible-domain enlargement on the 238-segment Qingdao Metro Line 11 benchmark: there
exists a relaxed feasible decision in `qingdaoMetroBenchmark.relaxedFeasibleSet` whose physical
projection violates original physical feasibility `qingdaoMetroBenchmark.IsOrigFeasible`. -/
theorem qingdaoMetroBenchmark_exists_relaxedFeasible_not_origFeasible :
    ∃ z ∈ qingdaoMetroBenchmark.relaxedFeasibleSet,
      ¬ qingdaoMetroBenchmark.IsOrigFeasible z.1 z.2.1 z.2.2.1 z.2.2.2.1 := by
  obtain ⟨z, hz_blue⟩ := qingdaoMetroBenchmark_blueShadedSet_nonempty
  have hz_rel : z ∈ qingdaoMetroBenchmark.relaxedFeasibleSet :=
    ((qingdaoMetroBenchmark.mem_blueShadedSet_iff z).mp hz_blue).1
  have hΔd : 0 < qingdaoMetroBenchmark.segLen := by change 0 < (2707 / 238 : ℝ); norm_num
  have hM : qingdaoMetroBenchmark.mass ≠ 0 := by change (144 : ℝ) ≠ 0; norm_num
  have hC : qingdaoMetroBenchmark.davisC ≠ 0 := by change (0.00069692 * 3.6 ^ 2 : ℝ) ≠ 0; norm_num
  exact ⟨z, hz_rel,
    not_isOrigFeasible_of_mem_blueShadedSet (by omega : 0 < 238) hΔd hM hC hz_blue⟩

end QingdaoRelaxationBenchmarks

end Papers.arxiv_2201_10731
