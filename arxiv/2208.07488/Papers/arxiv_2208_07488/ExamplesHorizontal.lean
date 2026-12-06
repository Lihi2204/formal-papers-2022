/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niles Armstrong, Jory Denny, Jeremy
   LeCrone, "Kinodynamic Control Systems and Discontinuities in Clearance", arXiv:2208.07488v1,
   https://arxiv.org/abs/2208.07488, DOI: https://doi.org/10.1137/22m1516221. Original paper
   Copyright © 2023 Niles Armstrong, Jory Denny, Jeremy LeCrone, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_07488.Defs
public import Papers.arxiv_2208_07488.TrajectoryAPI
public import Papers.arxiv_2208_07488.CostCompactness
public import Papers.arxiv_2208_07488.WaveEnvelope
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Horizontal Motion Converse Counterexample for `arXiv:2208.07488`

Formalizes Example 5.14(c) (`eqn:HorzSystem`–`eqn:DubinsCornerAgain`, L1630–1655) of
*Kinodynamic Control Systems and Discontinuities in Clearance* (`arXiv:2208.07488` v1),
together with its Erratum 9 convexification (`horzConvF`).

## Main declarations

- **System and obstacle**: `horzControl`, `horzF`, `horzConvF`, `horzObst`, `horzFree`,
  `horzObst_isClosed`, `mem_frontier_horzObst_iff`, `horzF_subset_horzConvF`,
  `convexHull_horzF_eq`, `not_convex_horzF`, `horzF_not_standingHypotheses`,
  `horzConv_standingHypotheses`.
- **Trajectory bounds and clearance**: `horzConv_unconstrained_eq_coord`,
  `horz_unconstrained_eq_coord`, `horz_clearance_eq`, `horzConv_clearance_eq`.
- **Converse counterexample at `y₀ = 0`**: `horz_isEnvelopeGenerator`, `horz_not_envGenH1`,
  `horzConv_isEnvelopeGenerator`, `horzConv_not_envGenH1`.

## Source correspondence

- `DiscontinuousClearance_ArxivVersion_Aug15_2022.tex`:
  - `Ex 5.14(c)` (`L1630–1655`):
    `horzControl`, `horzF`, `horzObst`, `horzFree`, `horz_clearance_eq`,
    `horz_isEnvelopeGenerator`, `horz_not_envGenH1`.

## Formalization Notes

- **Erratum 9** (`Ex 5.14(c)`, `L1635–1637`): `horzF x = { (cos u, sin u) | u ∈ [0, π] }` is
  non-convex (`!₂[1, 0], !₂[-1, 0] ∈ horzF x` while `0 ∉ horzF x`), failing
  `StandingHypotheses.marchaud`. Passing to its convex hull `horzConvF x = {v | ‖v‖ ≤ 1 ∧ 0 ≤ v 1}`
  satisfies `StandingHypotheses horzConvF` while preserving the exact clearance, the envelope
  generator property at `0`, and the failure of `(H1)` at `0`.
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Set
open scoped ENNReal NNReal Topology InnerProductSpace Pointwise

namespace Papers.arxiv_2208_07488

private noncomputable abbrev E2 := EuclideanSpace ℝ (Fin 2)
private noncomputable abbrev p2 (i : Fin 2) : E2 →L[ℝ] ℝ := EuclideanSpace.proj i

private lemma unitCost_isStateOnly (E : Type*) [TopologicalSpace E] :
    IsStateOnlyRunningCost (fun _ : E × E ↦ (1 : ℝ)) :=
  isStateOnlyRunningCost_iff.mpr ⟨hasUnifPosRunningCost_iff.mpr
    ⟨continuous_const, 1, zero_lt_one, fun _ ↦ le_rfl⟩, fun _ _ _ ↦ rfl⟩

private lemma trajCost_unitCost {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ) (π : ℝ → E) : trajCost (fun _ : E × E ↦ (1 : ℝ)) T π = T := by
  rw [trajCost_def, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]

private lemma norm_eq_one_of_sq_sum {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) :
    ‖(!₂[a, b] : E2)‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simpa [Real.norm_eq_abs, sq_abs] using h

private lemma abs_coord_le (x y : E2) (i : Fin 2) : |x i - y i| ≤ ‖x - y‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) i

/-! ## 1. System, Convexification, and Corner Obstacle (`Ex 5.14(c)`, Erratum 9) -/

section HorizontalSystem

/-- Parameterized vector field for Horizontal Motion (`eqn:HorzSystem`, `Ex 5.14(c)`):
`(x, u) ↦ (cos u, sin u)`. -/
noncomputable def horzControl (_ : EuclideanSpace ℝ (Fin 2)) (u : ℝ) :
    EuclideanSpace ℝ (Fin 2) := !₂[Real.cos u, Real.sin u]
theorem horzControl_def (x : EuclideanSpace ℝ (Fin 2)) (u : ℝ) :
    horzControl x u = !₂[Real.cos u, Real.sin u] := (rfl)
@[simp] theorem horzControl_apply (x : EuclideanSpace ℝ (Fin 2)) (u : ℝ) :
    horzControl x u = !₂[Real.cos u, Real.sin u] := by rfl

/-- Velocity multifunction `F(x) = { (cos u, sin u) | u ∈ [0, π] }` (`eqn:HorzSystem`). -/
noncomputable def horzF : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)) :=
  paramVelocitySet horzControl (Set.Icc 0 Real.pi)
theorem horzF_def : horzF = paramVelocitySet horzControl (Set.Icc 0 Real.pi) := (rfl)

@[simp]
theorem mem_horzF_iff {x v : EuclideanSpace ℝ (Fin 2)} : v ∈ horzF x ↔ ‖v‖ = 1 ∧ 0 ≤ v 1 := by
  rw [horzF_def, mem_paramVelocitySet_iff]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨norm_eq_one_of_sq_sum (Real.cos_sq_add_sin_sq u),
      by simp [Real.sin_nonneg_of_mem_Icc hu]⟩
  · rintro ⟨hnorm, hv1⟩
    have hsq : v 0 ^ 2 + v 1 ^ 2 = 1 := by
      have h := congrArg (· ^ 2) hnorm
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
      simpa [Real.norm_eq_abs, sq_abs] using h
    have hv0_bd : -1 ≤ v 0 ∧ v 0 ≤ 1 :=
      ⟨by nlinarith [sq_nonneg (v 1)], by nlinarith [sq_nonneg (v 1)]⟩
    refine ⟨Real.arccos (v 0), ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩, ?_⟩
    ext i; fin_cases i
    · simp [Real.cos_arccos hv0_bd.1 hv0_bd.2]
    · simp [Real.sin_arccos, show 1 - v 0 ^ 2 = v 1 ^ 2 by linarith, Real.sqrt_sq hv1]

/-- Convexified upper unit half-disk velocity multifunction `{ v | ‖v‖ ≤ 1 ∧ 0 ≤ v 1 }`
(Erratum 9 convexification of `horzF`). -/
def horzConvF : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)) :=
  fun _ ↦ {v | ‖v‖ ≤ 1 ∧ 0 ≤ v 1}
theorem horzConvF_def : horzConvF = fun _ : EuclideanSpace ℝ (Fin 2) ↦
    {v : EuclideanSpace ℝ (Fin 2) | ‖v‖ ≤ 1 ∧ 0 ≤ v 1} := (rfl)
@[simp] theorem mem_horzConvF_iff {x v : EuclideanSpace ℝ (Fin 2)} :
    v ∈ horzConvF x ↔ ‖v‖ ≤ 1 ∧ 0 ≤ v 1 := Iff.rfl

/-- Sharp corner obstacle `(-∞, 0] × (-∞, 0]` (`eqn:DubinsCornerAgain`). -/
def horzObst : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 0 ≤ 0 ∧ p 1 ≤ 0}
theorem horzObst_def : horzObst = {p : EuclideanSpace ℝ (Fin 2) | p 0 ≤ 0 ∧ p 1 ≤ 0} := (rfl)
@[simp] theorem mem_horzObst_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ horzObst ↔ p 0 ≤ 0 ∧ p 1 ≤ 0 := Iff.rfl

/-- Free space complementary to `horzObst` (`eqn:DubinsCornerAgain`). -/
def horzFree : Set (EuclideanSpace ℝ (Fin 2)) := freeSpace horzObst
theorem horzFree_def : horzFree = freeSpace horzObst := (rfl)
@[simp] theorem mem_horzFree_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ horzFree ↔ 0 < p 0 ∨ 0 < p 1 := by
  rw [horzFree_def, mem_freeSpace_iff, mem_horzObst_iff, not_and_or, not_le, not_le]
@[simp] theorem freeSpace_horzObst : freeSpace horzObst = horzFree := (rfl)

/-- `horzObst` is closed in `EuclideanSpace ℝ (Fin 2)`. -/
theorem horzObst_isClosed : IsClosed horzObst :=
  (isClosed_Iic.preimage (p2 0).continuous).inter (isClosed_Iic.preimage (p2 1).continuous)

/-- Characterization of `frontier horzObst`. -/
theorem mem_frontier_horzObst_iff {y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ frontier horzObst ↔ y 0 ≤ 0 ∧ y 1 ≤ 0 ∧ (y 0 = 0 ∨ y 1 = 0) := by
  rw [frontier_eq_closure_inter_closure, horzObst_isClosed.closure_eq]
  refine ⟨fun ⟨hy_o, hy_c⟩ ↦ ⟨hy_o.1, hy_o.2, by_contra fun hnot ↦ ?_⟩,
    fun ⟨hy0, hy1, hz⟩ ↦ ⟨⟨hy0, hy1⟩, Metric.mem_closure_iff.mpr fun ε hε ↦ ?_⟩⟩
  · rw [not_or] at hnot
    let r := min (-y 0) (-y 1)
    have hr : 0 < r := lt_min (by linarith [lt_of_le_of_ne hy_o.1 hnot.1])
      (by linarith [lt_of_le_of_ne hy_o.2 hnot.2])
    obtain ⟨z, hzc, hzb⟩ := Metric.mem_closure_iff.mp hy_c r hr
    have hzn : ‖z - y‖ < r := by simpa [dist_eq_norm, norm_sub_rev] using hzb
    have h0 := abs_lt.mp ((abs_coord_le z y 0).trans_lt (hzn.trans_le (min_le_left _ _)))
    have h1 := abs_lt.mp ((abs_coord_le z y 1).trans_lt (hzn.trans_le (min_le_right _ _)))
    exact hzc ⟨by linarith, by linarith⟩
  · refine ⟨!₂[y 0 + ε / 2, y 1 + ε / 2], ?_, ?_⟩
    · simp only [mem_compl_iff, mem_horzObst_iff, not_and_or, not_le]
      rcases hz with h0 | h1 <;> [left; right] <;> simp [*, half_pos hε]
    · rw [dist_eq_norm, norm_sub_rev, show !₂[y 0 + ε / 2, y 1 + ε / 2] - y =
        !₂[ε / 2, ε / 2] from by ext i; fin_cases i <;> simp]
      refine lt_of_pow_lt_pow_left₀ 2 hε.le ?_
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [div_pow, sq_abs]
      nlinarith [sq_pos_of_pos hε]

/-- `horzF x ⊆ horzConvF x` for all states `x`. -/
theorem horzF_subset_horzConvF (x : EuclideanSpace ℝ (Fin 2)) : horzF x ⊆ horzConvF x :=
  fun _ hv ↦ mem_horzConvF_iff.mpr ⟨(mem_horzF_iff.mp hv).1.le, (mem_horzF_iff.mp hv).2⟩

/-- Explicit horizontal right velocity `(1, 0) ∈ horzF x`. -/
theorem right_mem_horzF (x : EuclideanSpace ℝ (Fin 2)) :
    (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) ∈ horzF x :=
  mem_horzF_iff.mpr ⟨norm_eq_one_of_sq_sum (by norm_num), by simp⟩

/-- Explicit horizontal left velocity `(-1, 0) ∈ horzF x`. -/
theorem left_mem_horzF (x : EuclideanSpace ℝ (Fin 2)) :
    (!₂[-1, 0] : EuclideanSpace ℝ (Fin 2)) ∈ horzF x :=
  mem_horzF_iff.mpr ⟨norm_eq_one_of_sq_sum (by norm_num), by simp⟩

/-- Explicit upward velocity `(0, 1) ∈ horzF x`. -/
theorem up_mem_horzF (x : EuclideanSpace ℝ (Fin 2)) :
    (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) ∈ horzF x :=
  mem_horzF_iff.mpr ⟨norm_eq_one_of_sq_sum (by norm_num), by simp⟩

/-- The zero velocity `0` does not belong to `horzF x`. -/
theorem zero_notMem_horzF (x : EuclideanSpace ℝ (Fin 2)) :
    (0 : EuclideanSpace ℝ (Fin 2)) ∉ horzF x := by simp [mem_horzF_iff]

/-- `horzF x` is non-convex (Erratum 9): `(1, 0), (-1, 0) ∈ horzF x` while `0 ∉ horzF x`. -/
theorem not_convex_horzF (x : EuclideanSpace ℝ (Fin 2)) : ¬ Convex ℝ (horzF x) := fun hconv ↦ by
  have hmid := hconv (right_mem_horzF x) (left_mem_horzF x)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  exact zero_notMem_horzF x ((show (1 / 2 : ℝ) • (!₂[1, 0] : E2) +
    (1 / 2 : ℝ) • (!₂[-1, 0] : E2) = 0 from by ext i; fin_cases i <;> simp) ▸ hmid)

/-- `horzF` violates `StandingHypotheses` because `horzF 0` is non-convex (Erratum 9). -/
theorem horzF_not_standingHypotheses : ¬ StandingHypotheses horzF :=
  fun hF ↦ not_convex_horzF 0 (hF.marchaud.convex 0)

/-- `horzConvF x` is convex for every `x`. -/
theorem convex_horzConvF (x : EuclideanSpace ℝ (Fin 2)) : Convex ℝ (horzConvF x) := by
  have hhalf : Convex ℝ {v : E2 | 0 ≤ v 1} := fun v₁ hv₁ v₂ hv₂ a b ha hb _ ↦
    add_nonneg (mul_nonneg ha hv₁) (mul_nonneg hb hv₂)
  simpa only [horzConvF_def, show {v : E2 | ‖v‖ ≤ 1 ∧ 0 ≤ v 1} =
    Metric.closedBall (0 : E2) 1 ∩ {v : E2 | 0 ≤ v 1} from by
      ext v; simp [Metric.mem_closedBall, dist_zero_right]] using
    (convex_closedBall (0 : E2) 1).inter hhalf

/-- `convexHull ℝ (horzF x) = horzConvF x` for all `x` (Erratum 9 convexification). -/
theorem convexHull_horzF_eq (x : EuclideanSpace ℝ (Fin 2)) :
    convexHull ℝ (horzF x) = horzConvF x := by
  refine le_antisymm (convexHull_min (horzF_subset_horzConvF x) (convex_horzConvF x)) fun v hv ↦ ?_
  rw [mem_horzConvF_iff] at hv
  have hsq : v 0 ^ 2 + v 1 ^ 2 ≤ 1 := by
    have h := pow_le_pow_left₀ (norm_nonneg v) hv.1 2
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  let r : ℝ := Real.sqrt (1 - v 1 ^ 2)
  have hr_sq : r ^ 2 = 1 - v 1 ^ 2 := Real.sq_sqrt (by nlinarith [sq_nonneg (v 0)])
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  rcases hr_nn.eq_or_lt with hr0 | hr_pos
  · have h1_sq : v 1 ^ 2 = 1 := by linarith [hr0 ▸ hr_sq]
    have hv0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0)]
    have hv1 : v 1 = 1 := by nlinarith [hv.2]
    exact (show v = !₂[0, 1] from by ext i; fin_cases i <;> simp [hv0, hv1]) ▸
      subset_convexHull ℝ (horzF x) (up_mem_horzF x)
  · let w₁ : E2 := !₂[r, v 1]; let w₂ : E2 := !₂[-r, v 1]
    have hw₁ : w₁ ∈ horzF x :=
      mem_horzF_iff.mpr ⟨norm_eq_one_of_sq_sum (by linarith [hr_sq]), by simp [w₁, hv.2]⟩
    have hw₂ : w₂ ∈ horzF x := mem_horzF_iff.mpr
      ⟨norm_eq_one_of_sq_sum (by rw [neg_sq]; linarith [hr_sq]), by simp [w₂, hv.2]⟩
    have hv0_bd := abs_le.mp (show |v 0| ≤ r by
      rw [← abs_of_nonneg hr_nn]; exact sq_le_sq.mp (by linarith [hr_sq]))
    let a : ℝ := (r + v 0) / (2 * r); let b : ℝ := (r - v 0) / (2 * r)
    have hcomb : a • w₁ + b • w₂ = v := by
      ext i; fin_cases i <;>
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, w₁, w₂]
          dsimp [a, b]; field_simp [hr_pos.ne']; ring
    exact hcomb ▸ (convex_convexHull ℝ (horzF x)) (subset_convexHull ℝ _ hw₁)
      (subset_convexHull ℝ _ hw₂) (div_nonneg (by linarith) (by positivity))
      (div_nonneg (by linarith) (by positivity))
      (by dsimp [a, b]; field_simp [hr_pos.ne']; ring)

/-- Standing hypotheses **(SH1)**–**(SH3)** hold for the convexified system `horzConvF`
(Erratum 9). -/
theorem horzConv_standingHypotheses : StandingHypotheses horzConvF := by
  refine ⟨⟨fun _ ↦ ⟨0, by simp⟩, convex_horzConvF, ?_,
    fun _ ↦ ⟨Set.univ, Filter.univ_mem, 1, fun _ _ _ hv ↦ (mem_horzConvF_iff.mp hv).1⟩⟩,
    ⟨1, 1, zero_lt_one, zero_lt_one,
      fun x v hv ↦ by linarith [(mem_horzConvF_iff.mp hv).1, norm_nonneg x]⟩,
    fun _ _ ↦ ⟨1, zero_lt_one, fun _ _ _ _ v hv ↦ Set.mem_add.mpr ⟨v, by simpa using hv,
      0, ⟨0, Metric.mem_closedBall_self zero_le_one, smul_zero _⟩, add_zero v⟩⟩⟩
  rw [ODE.hasClosedGraphSetValued_iff, show {p : E2 × E2 | p.2 ∈ horzConvF p.1} =
    ((fun p : E2 × E2 ↦ p.2) ⁻¹' Metric.closedBall (0 : E2) 1) ∩
    ((fun p : E2 × E2 ↦ p.2 1) ⁻¹' Set.Ici 0) from by
      ext ⟨_, _⟩; simp [Metric.mem_closedBall, dist_zero_right]]
  exact (isClosed_closedBall.preimage continuous_snd).inter
    (isClosed_Ici.preimage ((p2 1).continuous.comp continuous_snd))

end HorizontalSystem

/-! ## 2. Trajectory Bounds and Closed-Form Clearance -/

section HorizontalClearance

/-- Coordinate bounds for unconstrained `horzConvF` trajectories: `x 1 ≤ π t 1` (nondecreasing
second coordinate) and `|π t 0 - x 0| ≤ t`. -/
theorem horzConv_unconstrained_eq_coord {x y : EuclideanSpace ℝ (Fin 2)} {T : ℝ}
    {π : ℝ → EuclideanSpace ℝ (Fin 2)} (hπ : IsUnconstrainedTraj horzConvF x y T π) :
    ∀ t ∈ Set.Icc 0 T, x 1 ≤ π t 1 ∧ |π t 0 - x 0| ≤ t := by
  obtain ⟨v, hv, hrep, hae⟩ := hπ.sol; intro t ht
  have hsub : Set.Icc 0 t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right ht.2
  have hv_t := hv.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le hπ.nonneg]; exact hsub)
  have hp_i (i : Fin 2) : π t i - x i = ∫ s in (0 : ℝ)..t, v s i :=
    (congrArg (p2 i) (by rw [hrep t ht, hπ.start_eq, add_sub_cancel_left] :
      π t - x = ∫ s in (0 : ℝ)..t, v s)).trans ((p2 i).intervalIntegral_comp_comm hv_t).symm
  have hae_t := (ae_restrict_of_ae_restrict_of_subset hsub hae).mono fun _ ↦ mem_horzConvF_iff.mp
  have hv0 : IntervalIntegrable (fun s ↦ v s 0) volume 0 t :=
    ⟨(p2 0).integrable_comp hv_t.1, (p2 0).integrable_comp hv_t.2⟩
  have hv1 : IntervalIntegrable (fun s ↦ v s 1) volume 0 t :=
    ⟨(p2 1).integrable_comp hv_t.1, (p2 1).integrable_comp hv_t.2⟩
  have hbd0 : ∀ᵐ s ∂(volume.restrict (Set.Icc 0 t)), -1 ≤ v s 0 ∧ v s 0 ≤ 1 :=
    hae_t.mono fun s hs ↦ abs_le.mp
      ((show |v s 0| ≤ ‖v s‖ by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (v s) 0).trans
        hs.1)
  refine ⟨?_, hp_i 0 ▸ abs_le.mpr ⟨?_, ?_⟩⟩
  · have hge := intervalIntegral.integral_mono_ae_restrict ht.1 intervalIntegrable_const hv1
      (hae_t.mono fun _ hs ↦ hs.2)
    rw [intervalIntegral.integral_const, smul_zero] at hge; linarith [hp_i 1]
  · simpa using intervalIntegral.integral_mono_ae_restrict ht.1 intervalIntegrable_const hv0
      (hbd0.mono fun _ hs ↦ hs.1)
  · simpa using intervalIntegral.integral_mono_ae_restrict ht.1 hv0 intervalIntegrable_const
      (hbd0.mono fun _ hs ↦ hs.2)

private lemma isUnconstrainedTraj_horzConv_of_horz {x y : E2} {T : ℝ} {π : ℝ → E2}
    (hπ : IsUnconstrainedTraj horzF x y T π) : IsUnconstrainedTraj horzConvF x y T π := by
  obtain ⟨v, hv, hrep, hae⟩ := hπ.sol
  exact IsUnconstrainedTraj.mk hπ.nonneg hπ.start_eq hπ.end_eq
    ⟨v, hv, hrep, hae.mono fun _ hs ↦ horzF_subset_horzConvF _ hs⟩

/-- Coordinate bounds for unconstrained `horzF` trajectories: `x 1 ≤ π t 1` and
`|π t 0 - x 0| ≤ t`. -/
theorem horz_unconstrained_eq_coord {x y : EuclideanSpace ℝ (Fin 2)} {T : ℝ}
    {π : ℝ → EuclideanSpace ℝ (Fin 2)} (hπ : IsUnconstrainedTraj horzF x y T π) :
    ∀ t ∈ Set.Icc 0 T, x 1 ≤ π t 1 ∧ |π t 0 - x 0| ≤ t :=
  horzConv_unconstrained_eq_coord (isUnconstrainedTraj_horzConv_of_horz hπ)

private lemma clearance_horzConv_le_horz (x : E2) :
    clearance horzConvF horzObst (fun _ ↦ (1 : ℝ)) x ≤
      clearance horzF horzObst (fun _ ↦ (1 : ℝ)) x := by
  rw [clearance_def, clearance_def]; refine iInf_mono fun y ↦ ?_; rw [costDist_def, costDist_def]
  exact sInf_le_sInf fun r ⟨T, π, hπ, hr⟩ ↦
    ⟨T, π, IsAdmissibleTraj.mk (isUnconstrainedTraj_horzConv_of_horz hπ.unconstrained)
      hπ.mem_closure, hr⟩

private lemma horzConv_clearance_ge {x : E2} (hx : x ∈ horzFree) :
    (if x 1 ≤ 0 then ENNReal.ofReal (x 0) else ⊤) ≤
      clearance horzConvF horzObst (fun _ ↦ (1 : ℝ)) x := by
  rw [clearance_def]; refine le_iInf fun ⟨y, hy⟩ ↦ ?_; rw [costDist_def]; refine le_sInf ?_
  rintro _ ⟨T, π, hπ, rfl⟩
  have hc := horzConv_unconstrained_eq_coord hπ.unconstrained T ⟨hπ.unconstrained.nonneg, le_rfl⟩
  rw [hπ.unconstrained.end_eq] at hc; rw [mem_horzObst_iff] at hy
  split_ifs with hx1
  · have hx0 : 0 < x 0 := (mem_horzFree_iff.mp hx).resolve_right (not_lt.mpr hx1)
    rw [trajCost_unitCost]; exact ENNReal.ofReal_le_ofReal (by linarith [(abs_le.mp hc.2).1])
  · exact absurd (hc.1.trans hy.2) (not_le.mpr (not_le.mp hx1))

private lemma horz_clearance_le_of_nonpos {x : E2} (hx : x ∈ horzFree) (hx1 : x 1 ≤ 0) :
    clearance horzF horzObst (fun _ ↦ (1 : ℝ)) x ≤ ENNReal.ofReal (x 0) := by
  have hx0 : 0 < x 0 := (mem_horzFree_iff.mp hx).resolve_right (not_lt.mpr hx1)
  let π : ℝ → E2 := fun t ↦ x + t • !₂[-1, 0]
  have hu : IsUnconstrainedTraj horzF x (!₂[0, x 1]) (x 0) π :=
    IsUnconstrainedTraj.mk hx0.le (by simp [π]) (by ext i; fin_cases i <;> simp [π])
      ⟨fun _ ↦ !₂[-1, 0], intervalIntegrable_const, fun t _ ↦ by simp [π],
        Eventually.of_forall fun _ ↦ left_mem_horzF _⟩
  have hfree : ∀ t ∈ Set.Ico 0 (x 0), π t ∈ freeSpace horzObst := fun t ht ↦ by
    rw [freeSpace_horzObst, mem_horzFree_iff]; exact Or.inl (by simp [π]; linarith [ht.2])
  have hadm : IsAdmissibleTraj horzF horzObst x (!₂[0, x 1]) (x 0) π :=
    IsAdmissibleTraj.mk hu fun t ht ↦ (eq_or_lt_of_le ht.2).elim (fun heq ↦ heq ▸
      mem_closure_of_tendsto (((continuous_const.add (continuous_id.smul continuous_const)).tendsto
        (x 0)).mono_left nhdsWithin_le_nhds) (Filter.eventually_of_mem (Ioo_mem_nhdsLT hx0)
        fun s hs ↦ hfree s ⟨hs.1.le, hs.2⟩)) fun hlt ↦ subset_closure (hfree t ⟨ht.1, hlt⟩)
  rw [clearance_def]
  exact (iInf_le _ ⟨!₂[0, x 1], by simp [hx1]⟩).trans
    (by simpa [trajCost_unitCost] using costDist_le_of_isAdmissibleTraj (ψ := fun _ ↦ 1) hadm)

/-- Exact closed-form clearance for the convexified horizontal motion system (`Ex 5.14(c)`,
Erratum 9): `clr(x) = x₁` if `x₂ ≤ 0` and `clr(x) = ⊤` if `x₂ > 0`. -/
theorem horzConv_clearance_eq {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ horzFree) :
    clearance horzConvF horzObst (fun _ ↦ (1 : ℝ)) x =
      if x 1 ≤ 0 then ENNReal.ofReal (x 0) else ⊤ := by
  refine le_antisymm ?_ (horzConv_clearance_ge hx)
  split_ifs with hx1
  · exact (clearance_horzConv_le_horz x).trans (horz_clearance_le_of_nonpos hx hx1)
  · exact le_top

/-- Exact closed-form clearance for `horzF` (`Ex 5.14(c)`, L1646–1651):
`clr(x) = x₁` if `x₂ ≤ 0` and `clr(x) = ⊤` if `x₂ > 0`. -/
theorem horz_clearance_eq {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ horzFree) :
    clearance horzF horzObst (fun _ ↦ (1 : ℝ)) x =
      if x 1 ≤ 0 then ENNReal.ofReal (x 0) else ⊤ := by
  refine le_antisymm ?_ ((horzConv_clearance_ge hx).trans (clearance_horzConv_le_horz x))
  split_ifs with hx1
  · exact horz_clearance_le_of_nonpos hx hx1
  · exact le_top

end HorizontalClearance

/-! ## 3. Converse Counterexample at `y₀ = 0` (`Ex 5.14(c)`, L1652–1654) -/

section ConverseCounterexample

private lemma zero_mem_frontier_horzObst : (0 : E2) ∈ frontier horzObst :=
  mem_frontier_horzObst_iff.mpr ⟨le_rfl, le_rfl, Or.inl rfl⟩

private lemma tendsto_one_div_succ :
    Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

private lemma tendsto_vec2_vert (a : ℝ) :
    Tendsto (fun t : ℝ ↦ (!₂[a, t] : E2)) (𝓝[>] (0 : ℝ)) (𝓝 (!₂[a, 0])) := by
  have hc : Continuous (fun t : ℝ ↦ (!₂[a, t] : E2)) := by
    rw [show (fun t : ℝ ↦ (!₂[a, t] : E2)) = fun t ↦ !₂[a, 0] + t • !₂[0, 1] from by
      ext t i; fin_cases i <;> simp]
    exact continuous_const.add (continuous_id.smul continuous_const)
  simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds

private lemma horz_clearance_axis {F : E2 → Set E2}
    (hclr : ∀ {x : E2}, x ∈ horzFree →
      clearance F horzObst (fun _ ↦ (1 : ℝ)) x = if x 1 ≤ 0 then ENNReal.ofReal (x 0) else ⊤)
    {a : ℝ} (ha : 0 < a) :
    (!₂[a, 0] : E2) ∈ horzFree ∧
      clearance F horzObst (fun _ ↦ (1 : ℝ)) (!₂[a, 0]) = ENNReal.ofReal a := by
  have hfree : (!₂[a, 0] : E2) ∈ horzFree := mem_horzFree_iff.mpr (Or.inl (by simp [ha]))
  exact ⟨hfree, by rw [hclr hfree, ite_eq_left (by simp)]; simp⟩

private lemma horz_notMem_frontier_waveSet_of_lt {F : E2 → Set E2}
    (hclr : ∀ {x : E2}, x ∈ horzFree →
      clearance F horzObst (fun _ ↦ (1 : ℝ)) x = if x 1 ≤ 0 then ENNReal.ofReal (x 0) else ⊤)
    {a ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_lt : ρ < a) :
    (!₂[a, 0] : E2) ∉ frontier (waveSet F horzObst (fun _ ↦ (1 : ℝ)) ρ) := fun hfr ↦ by
  refine (fun hcl ↦ ?_) (frontier_subset_closure hfr)
  obtain ⟨z, hz_w, hz_b⟩ := Metric.mem_closure_iff.mp hcl (a - ρ) (sub_pos.mpr hρ_lt)
  rw [dist_comm, dist_eq_norm] at hz_b
  have h0 := abs_lt.mp ((abs_coord_le z (!₂[a, 0]) 0).trans_lt hz_b)
  have hz_lt := (mem_waveSet_iff.mp hz_w).2
  rw [hclr (freeSpace_horzObst ▸ (mem_waveSet_iff.mp hz_w).1)] at hz_lt
  split_ifs at hz_lt
  · exact absurd ((ENNReal.ofReal_lt_ofReal_iff hρ_pos).mp hz_lt) (by simp at h0; linarith)
  · exact not_lt_of_ge le_top (hz_lt.trans ENNReal.ofReal_lt_top)

private lemma horz_mem_frontier_waveSet_of_gt {F : E2 → Set E2}
    (hclr : ∀ {x : E2}, x ∈ horzFree →
      clearance F horzObst (fun _ ↦ (1 : ℝ)) x = if x 1 ≤ 0 then ENNReal.ofReal (x 0) else ⊤)
    {a ρ : ℝ} (ha : 0 < a) (hρ : a < ρ) :
    (!₂[a, 0] : E2) ∈ frontier (waveSet F horzObst (fun _ ↦ (1 : ℝ)) ρ) := by
  obtain ⟨ha_free, hclr_a⟩ := horz_clearance_axis hclr ha
  have hwave : (!₂[a, 0] : E2) ∈ waveSet F horzObst (fun _ ↦ (1 : ℝ)) ρ :=
    mem_waveSet_iff.mpr ⟨freeSpace_horzObst.symm ▸ ha_free,
      hclr_a ▸ (ENNReal.ofReal_lt_ofReal_iff (ha.trans hρ)).mpr hρ⟩
  have hcl_compl : (!₂[a, 0] : E2) ∈ closure (waveSet F horzObst (fun _ ↦ (1 : ℝ)) ρ)ᶜ :=
    mem_closure_of_tendsto (tendsto_vec2_vert a)
      (Filter.eventually_of_mem (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)
        fun t ht hmem ↦ by
          have ht_free : (!₂[a, t] : E2) ∈ horzFree :=
            mem_horzFree_iff.mpr (Or.inr (by simpa using ht))
          have hlt := (mem_waveSet_iff.mp hmem).2
          rw [hclr ht_free, ite_eq_right (by simpa using not_le.mpr ht)] at hlt
          exact not_lt_of_ge le_top (hlt.trans ENNReal.ofReal_lt_top))
  rw [frontier_eq_closure_inter_closure]; exact ⟨subset_closure hwave, hcl_compl⟩

private lemma horz_rhoMin_eq {F : E2 → Set E2}
    (hclr : ∀ {x : E2}, x ∈ horzFree →
      clearance F horzObst (fun _ ↦ (1 : ℝ)) x = if x 1 ≤ 0 then ENNReal.ofReal (x 0) else ⊤)
    {a : ℝ} (ha : 0 < a) :
    rhoMin F horzObst (fun _ ↦ (1 : ℝ)) (!₂[a, 0]) = ENNReal.ofReal a := by
  rw [rhoMin_def, ite_eq_right ((horz_clearance_axis hclr ha).2 ▸ ENNReal.ofReal_ne_top)]
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) (le_sInf ?_)
  · have hεr : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
    calc sInf {r : ℝ≥0∞ | ∃ ρ : ℝ, 0 < ρ ∧ r = ENNReal.ofReal ρ ∧
          (!₂[a, 0] : E2) ∈ frontier (waveSet F horzObst (fun _ ↦ (1 : ℝ)) ρ)}
        ≤ ENNReal.ofReal (a + (ε : ℝ)) := sInf_le ⟨a + (ε : ℝ), by linarith, rfl,
          horz_mem_frontier_waveSet_of_gt hclr ha (lt_add_of_pos_right a hεr)⟩
      _ = ENNReal.ofReal a + ε := by rw [ENNReal.ofReal_add ha.le hεr.le, ENNReal.ofReal_coe_nnreal]
  · rintro _ ⟨ρ, hρ, rfl, hfr⟩
    exact ENNReal.ofReal_le_ofReal (not_lt.mp (horz_notMem_frontier_waveSet_of_lt hclr hρ · hfr))

private lemma horz_rhoMax_eq_top {F : E2 → Set E2}
    (hclr : ∀ {x : E2}, x ∈ horzFree →
      clearance F horzObst (fun _ ↦ (1 : ℝ)) x = if x 1 ≤ 0 then ENNReal.ofReal (x 0) else ⊤)
    {a : ℝ} (ha : 0 < a) :
    rhoMax F horzObst (fun _ ↦ (1 : ℝ)) (!₂[a, 0]) = ⊤ := by
  rw [rhoMax_def, ite_eq_right ((horz_clearance_axis hclr ha).2 ▸ ENNReal.ofReal_ne_top)]
  by_contra hne
  let S : Set ℝ≥0∞ := {r | ∃ ρ : ℝ, 0 < ρ ∧ r = ENNReal.ofReal ρ ∧
    (!₂[a, 0] : E2) ∈ frontier (waveSet F horzObst (fun _ ↦ (1 : ℝ)) ρ)}
  let ρ : ℝ := max (a + 1) ((sSup S).toReal + 1)
  have hρ_gt : a < ρ := (lt_add_one a).trans_le (le_max_left _ _)
  have hle : ENNReal.ofReal ρ ≤ sSup S :=
    le_sSup ⟨ρ, ha.trans hρ_gt, rfl, horz_mem_frontier_waveSet_of_gt hclr ha hρ_gt⟩
  have hlt : sSup S < ENNReal.ofReal ρ := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hne]
    exact (ENNReal.ofReal_lt_ofReal_iff (ha.trans hρ_gt)).mpr
      ((lt_add_one _).trans_le (le_max_right _ _))
  exact (hlt.trans_le hle).false

private lemma tendsto_axis_seq :
    Tendsto (fun n : ℕ ↦ (!₂[1 / ((n : ℝ) + 1), 0] : E2)) atTop (𝓝 0) := by
  have hc : Continuous (fun t : ℝ ↦ (!₂[t, 0] : E2)) := by
    rw [show (fun t : ℝ ↦ (!₂[t, 0] : E2)) = fun t ↦ t • !₂[1, 0] from by
      ext t i; fin_cases i <;> simp]
    exact continuous_id.smul continuous_const
  rw [show (0 : E2) = !₂[0, 0] from by ext i; fin_cases i <;> simp]
  exact (hc.tendsto 0).comp tendsto_one_div_succ

private lemma tendsto_ofReal_seq :
    Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
  simpa only [Function.comp_def, ENNReal.ofReal_zero] using
    (ENNReal.continuous_ofReal.tendsto 0).comp tendsto_one_div_succ

/-- `y₀ = (0, 0)` is an envelope generator for `horzF` (`Ex 5.14(c)`, L1652–1654), checked
directly along `x_n = (1 / (n + 1), 0)` where `rhoMin(x_n) = 1 / (n + 1) < ⊤ = rhoMax(x_n)`. -/
theorem horz_isEnvelopeGenerator :
    IsEnvelopeGenerator horzF horzObst (fun _ ↦ (1 : ℝ)) 0 := by
  refine isEnvelopeGenerator_iff.mpr ⟨zero_mem_frontier_horzObst,
    fun n ↦ !₂[1 / ((n : ℝ) + 1), 0], fun n ↦ ?_, tendsto_axis_seq, ?_⟩
  · have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    refine mem_waveEnvelope_iff.mpr ⟨freeSpace_horzObst.symm ▸
      mem_horzFree_iff.mpr (Or.inl (by simpa using hn)), ?_⟩
    rw [horz_rhoMin_eq horz_clearance_eq hn, horz_rhoMax_eq_top horz_clearance_eq hn]
    exact ENNReal.ofReal_lt_top
  · exact tendsto_ofReal_seq.congr' (Eventually.of_forall fun n ↦
      (horz_rhoMin_eq horz_clearance_eq (by positivity)).symm)

/-- `(H1)` fails at `y₀ = 0` for `horzF` (`Ex 5.14(c)`, L1653) because `(1, 0), (-1, 0) ∈ horzF 0`
prevent `0 < minimalHamiltonian horzF 0 ξ` for any `ξ`. -/
theorem horz_not_envGenH1 : ¬ EnvGenH1 horzF horzObst (fun _ ↦ (1 : ℝ)) 0 := by
  intro hH1; obtain ⟨ξ, _, hH1At⟩ := envGenH1_iff.mp hH1
  have hpos : 0 < minimalHamiltonian horzF 0 ξ := (envGenH1At_iff.mp hH1At).2.2.1
  rw [minimalHamiltonian_def] at hpos
  have hbdd : BddBelow ((fun v : E2 ↦ ⟪v, ξ⟫_ℝ) '' horzF 0) := ⟨-‖ξ‖, by
    rintro _ ⟨v, hv, rfl⟩
    have hcs : |⟪v, ξ⟫_ℝ| ≤ 1 * ‖ξ‖ :=
      (abs_real_inner_le_norm v ξ).trans_eq (by rw [(mem_horzF_iff.mp hv).1])
    linarith [(abs_le.mp hcs).1]⟩
  have hle1 := csInf_le hbdd ⟨(!₂[1, 0] : E2), right_mem_horzF 0, rfl⟩
  have hle2 := csInf_le hbdd ⟨(!₂[-1, 0] : E2), left_mem_horzF 0, rfl⟩
  have hi1 : ⟪(!₂[1, 0] : E2), ξ⟫_ℝ = ξ 0 := by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp
  have hi2 : ⟪(!₂[-1, 0] : E2), ξ⟫_ℝ = -ξ 0 := by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp
  linarith

/-- `y₀ = (0, 0)` is an envelope generator for the convexified system `horzConvF` (`Ex 5.14(c)`,
Erratum 9), deduced via `horzConv_standingHypotheses`,
`not_continuousAt_clearance_iff_mem_waveEnvelope`, and `rhoMin_eq_clearance`. -/
theorem horzConv_isEnvelopeGenerator :
    IsEnvelopeGenerator horzConvF horzObst (fun _ ↦ (1 : ℝ)) 0 := by
  have hψ := (unitCost_isStateOnly E2).hasConvexVelRunningCost
  have ha_env : ∀ {a : ℝ}, 0 < a →
      (!₂[a, 0] : E2) ∈ waveEnvelope horzConvF horzObst (fun _ ↦ (1 : ℝ)) ∧
        rhoMin horzConvF horzObst (fun _ ↦ (1 : ℝ)) (!₂[a, 0]) = ENNReal.ofReal a := by
    intro a ha
    obtain ⟨ha_free, hclr_a⟩ := horz_clearance_axis horzConv_clearance_eq ha
    have ha_f : (!₂[a, 0] : E2) ∈ freeSpace horzObst := freeSpace_horzObst.symm ▸ ha_free
    have hnot : ¬ ContinuousAt (clearance horzConvF horzObst (fun _ ↦ (1 : ℝ))) (!₂[a, 0]) := by
      intro hcont
      have hc_seq : Tendsto (fun k : ℕ ↦ (!₂[a, 1 / ((k : ℝ) + 1)] : E2)) atTop (𝓝 (!₂[a, 0])) :=
        (tendsto_vec2_vert a).comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          tendsto_one_div_succ (Eventually.of_forall fun _ ↦ Set.mem_Ioi.mpr (by positivity)))
      have htop : Tendsto
          (fun k : ℕ ↦ clearance horzConvF horzObst (fun _ ↦ (1 : ℝ)) (!₂[a, 1 / ((k : ℝ) + 1)]))
          atTop (𝓝 (ENNReal.ofReal a)) := by
        simpa only [Function.comp_def, hclr_a] using hcont.tendsto.comp hc_seq
      have hconst : (fun k : ℕ ↦
          clearance horzConvF horzObst (fun _ ↦ (1 : ℝ)) (!₂[a, 1 / ((k : ℝ) + 1)])) =
          fun _ ↦ (⊤ : ℝ≥0∞) := funext fun k ↦ by
        have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        rw [horzConv_clearance_eq (mem_horzFree_iff.mpr (Or.inr (by simpa using hk))),
          ite_eq_right (by simpa using not_le.mpr hk)]
      rw [hconst] at htop
      exact ENNReal.ofReal_ne_top (tendsto_nhds_unique tendsto_const_nhds htop).symm
    refine ⟨(not_continuousAt_clearance_iff_mem_waveEnvelope horzConv_standingHypotheses
      horzObst_isClosed hψ ha_f).mp hnot, ?_⟩
    rw [rhoMin_eq_clearance horzConv_standingHypotheses horzObst_isClosed hψ ha_f, hclr_a]
  refine isEnvelopeGenerator_iff.mpr ⟨zero_mem_frontier_horzObst,
    fun n ↦ !₂[1 / ((n : ℝ) + 1), 0], fun n ↦ (ha_env (by positivity)).1, tendsto_axis_seq, ?_⟩
  exact tendsto_ofReal_seq.congr' (Eventually.of_forall fun n ↦ (ha_env (by positivity)).2.symm)

/-- `(H1)` fails at `y₀ = 0` for `horzConvF` (`Ex 5.14(c)`, Erratum 9) since `0 ∈ horzConvF 0`
implies `minimalHamiltonian horzConvF 0 ξ ≤ 0` for every `ξ`. -/
theorem horzConv_not_envGenH1 : ¬ EnvGenH1 horzConvF horzObst (fun _ ↦ (1 : ℝ)) 0 := by
  intro hH1; obtain ⟨ξ, _, hH1At⟩ := envGenH1_iff.mp hH1
  have hpos : 0 < minimalHamiltonian horzConvF 0 ξ := (envGenH1At_iff.mp hH1At).2.2.1
  have hle := minimalHamiltonian_le_inner horzConv_standingHypotheses.marchaud ξ
    (show (0 : E2) ∈ horzConvF 0 by simp)
  rw [inner_zero_left] at hle; linarith

end ConverseCounterexample

end Papers.arxiv_2208_07488
