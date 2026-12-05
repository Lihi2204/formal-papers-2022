module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tingwei Meng, Zhen Zhang, Jérôme Darbon,
   George Em Karniadakis, "SympOCnet: Solving Optimal Control Problems with Applications to
   High-Dimensional Multiagent Path Planning Problems", arXiv:2201.05475,
   https://arxiv.org/abs/2201.05475, DOI: https://doi.org/10.1137/22m1472206. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_05475.MultiAgentDynamics

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Multi-Agent Obstacle Clearances, Safe-Zone Monotonicity, and Benchmark Configurations

This module formalizes the concatenated multi-drone obstacle map, the combined obstacle and
inter-drone state constraint map, concrete obstacle clearances (line-segment capsules, spheres,
square-room walls, and rectangular boxes with the sharp `C¹` squared-Euclidean repair), safe-zone
closed-ball separation, and affine-initialization benchmarks from Section 5 of Meng, Zhang,
Darbon, and Karniadakis (`arXiv:2201.05475`), proved under standard Lean axioms.

## Main declarations

* **Concatenated obstacle and combined multi-drone constraints**:
  `Papers.arxiv_2201_05475.multiDroneObstacleMap`,
  `Papers.arxiv_2201_05475.forall_multiDroneObstacleMap_nonneg_iff`,
  `Papers.arxiv_2201_05475.contDiff_multiDroneObstacleMap`,
  `Papers.arxiv_2201_05475.multiDroneConstraint`,
  `Papers.arxiv_2201_05475.contDiff_multiDroneConstraint`,
  `Papers.arxiv_2201_05475.forall_multiDroneConstraint_nonneg_iff`.
* **Capsule, spherical, room-wall, and rectangular-box clearances**:
  `Papers.arxiv_2201_05475.capsuleObstacle`, `Papers.arxiv_2201_05475.convex_capsuleObstacle`,
  `Papers.arxiv_2201_05475.segmentProj`, `Papers.arxiv_2201_05475.segmentProj_mem_segment`,
  `Papers.arxiv_2201_05475.segmentDistSq`,
  `Papers.arxiv_2201_05475.segmentDistSq_eq_norm_sub_segmentProj_sq`,
  `Papers.arxiv_2201_05475.contDiff_one_segmentDistSq`,
  `Papers.arxiv_2201_05475.capsuleClearance`,
  `Papers.arxiv_2201_05475.contDiff_one_capsuleClearance`,
  `Papers.arxiv_2201_05475.capsuleClearance_lt_zero_iff`,
  `Papers.arxiv_2201_05475.sphereClearance`,
  `Papers.arxiv_2201_05475.contDiff_sphereClearance`,
  `Papers.arxiv_2201_05475.sphereClearance_lt_zero_iff`,
  `Papers.arxiv_2201_05475.roomCenterConstraint`,
  `Papers.arxiv_2201_05475.contDiff_roomCenterConstraint`,
  `Papers.arxiv_2201_05475.forall_roomCenterConstraint_nonneg_iff`,
  `Papers.arxiv_2201_05475.roomBallClearance`,
  `Papers.arxiv_2201_05475.contDiff_roomBallClearance`,
  `Papers.arxiv_2201_05475.forall_roomBallClearance_nonneg_iff`,
  `Papers.arxiv_2201_05475.erratum_roomCenterConstraint_wall_protrusion`,
  `Papers.arxiv_2201_05475.boxObstacle`, `Papers.arxiv_2201_05475.convex_boxObstacle`,
  `Papers.arxiv_2201_05475.boxClearance`, `Papers.arxiv_2201_05475.boxClearance_nonpos_iff`,
  `Papers.arxiv_2201_05475.boxClearance_lt_zero_of_ball_inter_nonempty`,
  `Papers.arxiv_2201_05475.disjoint_ball_boxObstacle_of_boxClearance_nonneg`,
  `Papers.arxiv_2201_05475.erratum_boxClearance_neg_disjoint_paper_obs1`,
  `Papers.arxiv_2201_05475.boxClamp`, `Papers.arxiv_2201_05475.boxClamp_mem_boxObstacle`,
  `Papers.arxiv_2201_05475.boxEuclideanClearance`,
  `Papers.arxiv_2201_05475.contDiff_one_boxEuclideanClearance`,
  `Papers.arxiv_2201_05475.boxEuclideanClearance_lt_zero_iff`.
* **Safe-zone monotonicity and linear-initialization benchmarks**:
  `Papers.arxiv_2201_05475.disjoint_closedBall_of_interDroneClearance_nonneg`,
  `Papers.arxiv_2201_05475.pairwise_disjoint_closedBall_of_interDroneClearance_nonneg`,
  `Papers.arxiv_2201_05475.disjoint_closedBall_of_sphereClearance_nonneg`,
  `Papers.arxiv_2201_05475.disjoint_closedBall_of_capsuleClearance_nonneg`,
  `Papers.arxiv_2201_05475.disjoint_closedBall_of_boxClearance_nonneg`,
  `Papers.arxiv_2201_05475.test1InitPos`, `Papers.arxiv_2201_05475.test1TermPos`,
  `Papers.arxiv_2201_05475.erratum_printedLinearInit_boundary_violation`,
  `Papers.arxiv_2201_05475.test1_affineInterp_cost_and_collision`,
  `Papers.arxiv_2201_05475.test2Case6InitPos`,
  `Papers.arxiv_2201_05475.test2Case6_affineInterp_cost_and_collision`.

## Source correspondence and errata

Corresponds to Section 5 (`numerical_simpler.tex` lines 24–34, 55, 96–101, 158–163;
`numerical_uncertain.tex` lines 142–175; `numerical_multidrones.tex` lines 2–5, 19–20, 41–47;
`numerical_3d.tex` lines 20–38) of `arXiv:2201.05475`, including witnesses and repairs for
(1) the printed linear-initialization offset omission (`numerical_simpler.tex` line 160),
(2) wall-center protrusion (`numerical_multidrones.tex` line 5), and (3) rectangular-box corner
non-equivalence (`numerical_simpler.tex` line 32; `numerical_3d.tex` lines 26–29).
-/

public section

namespace Papers.arxiv_2201_05475

open Filter MeasureTheory Set Topology
open scoped ContDiff RealInnerProductSpace

/-! ### 1. Concatenated obstacle map and combined multi-drone constraint -/

/-- Concatenated multi-drone obstacle clearance vector `h₁ : ℝ^{M d} → ℝ^{M n_o}` evaluating each
obstacle function `obs j` at each agent position `x i` via `finProdFinEquiv`. -/
noncomputable def multiDroneObstacleMap {M d n_o : ℕ}
    (obs : Fin n_o → EuclideanSpace ℝ (Fin d) → ℝ) (x : MultiAgentSpace M d) :
    EuclideanSpace ℝ (Fin (M * n_o)) :=
  WithLp.toLp 2 fun k ↦ obs (finProdFinEquiv.symm k).2 (x (finProdFinEquiv.symm k).1)

lemma multiDroneObstacleMap_def {M d n_o : ℕ} (obs : Fin n_o → EuclideanSpace ℝ (Fin d) → ℝ) :
    multiDroneObstacleMap (M := M) obs = fun x ↦ WithLp.toLp 2 fun k ↦
      obs (finProdFinEquiv.symm k).2 (x (finProdFinEquiv.symm k).1) := by rfl
@[simp, grind =] lemma multiDroneObstacleMap_apply {M d n_o : ℕ}
    (obs : Fin n_o → EuclideanSpace ℝ (Fin d) → ℝ) (x : MultiAgentSpace M d) (k : Fin (M * n_o)) :
    multiDroneObstacleMap obs x k =
      obs (finProdFinEquiv.symm k).2 (x (finProdFinEquiv.symm k).1) := by rfl

/-- Coordinate evaluation of `multiDroneObstacleMap obs x` at `finProdFinEquiv (i, j)`. -/
theorem multiDroneObstacleMap_finProdFinEquiv {M d n_o : ℕ}
    (obs : Fin n_o → EuclideanSpace ℝ (Fin d) → ℝ) (x : MultiAgentSpace M d)
    (i : Fin M) (j : Fin n_o) :
    multiDroneObstacleMap obs x (finProdFinEquiv (i, j)) = obs j (x i) := by simp

/-- Nonnegativity of all entries of `multiDroneObstacleMap obs x` is equivalent to
`0 ≤ obs j (x i)` for every agent `i` and obstacle `j`. -/
theorem forall_multiDroneObstacleMap_nonneg_iff {M d n_o : ℕ}
    (obs : Fin n_o → EuclideanSpace ℝ (Fin d) → ℝ) (x : MultiAgentSpace M d) :
    (∀ k : Fin (M * n_o), 0 ≤ multiDroneObstacleMap obs x k) ↔
      ∀ (i : Fin M) (j : Fin n_o), 0 ≤ obs j (x i) :=
  ⟨fun h i j ↦ by simpa using h (finProdFinEquiv (i, j)),
    fun h k ↦ h (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2⟩

/-- `multiDroneObstacleMap` preserves `ContDiff ℝ k` regularity from the obstacle functions. -/
theorem contDiff_multiDroneObstacleMap {M d n_o : ℕ} {k : WithTop ℕ∞}
    {obs : Fin n_o → EuclideanSpace ℝ (Fin d) → ℝ}
    (hobs : ∀ j : Fin n_o, ContDiff ℝ k (obs j)) :
    ContDiff ℝ k (multiDroneObstacleMap (M := M) obs) :=
  contDiff_euclidean.mpr fun idx ↦
    (hobs (finProdFinEquiv.symm idx).2).comp
      (contDiff_piLp_apply (p := 2) (i := (finProdFinEquiv.symm idx).1))

/-- Combined multi-drone constraint map `h = (h₁, h₂)` into `ℝ^{M n_o + M (M - 1) / 2}`
concatenating `multiDroneObstacleMap obs x` and `interDroneClearance C_d x` via
`finSumFinEquiv`. -/
noncomputable def multiDroneConstraint {M d n_o : ℕ}
    (obs : Fin n_o → EuclideanSpace ℝ (Fin d) → ℝ) (C_d : ℝ) (x : MultiAgentSpace M d) :
    EuclideanSpace ℝ (Fin (M * n_o + M * (M - 1) / 2)) :=
  WithLp.toLp 2 fun k ↦
    Sum.elim (fun k₁ ↦ multiDroneObstacleMap obs x k₁)
      (fun k₂ ↦ interDroneClearance C_d x k₂) (finSumFinEquiv.symm k)

lemma multiDroneConstraint_def {M d n_o : ℕ}
    (obs : Fin n_o → EuclideanSpace ℝ (Fin d) → ℝ) (C_d : ℝ) :
    multiDroneConstraint (M := M) obs C_d = fun x ↦ WithLp.toLp 2 fun k ↦
      Sum.elim (fun k₁ ↦ multiDroneObstacleMap obs x k₁)
        (fun k₂ ↦ interDroneClearance C_d x k₂) (finSumFinEquiv.symm k) := by rfl
lemma multiDroneConstraint_apply {M d n_o : ℕ}
    (obs : Fin n_o → EuclideanSpace ℝ (Fin d) → ℝ) (C_d : ℝ) (x : MultiAgentSpace M d)
    (k : Fin (M * n_o + M * (M - 1) / 2)) :
    multiDroneConstraint obs C_d x k =
      Sum.elim (fun k₁ ↦ multiDroneObstacleMap obs x k₁)
        (fun k₂ ↦ interDroneClearance C_d x k₂) (finSumFinEquiv.symm k) := by rfl
@[simp, grind =] lemma multiDroneConstraint_castAdd {M d n_o : ℕ}
    (obs : Fin n_o → EuclideanSpace ℝ (Fin d) → ℝ) (C_d : ℝ) (x : MultiAgentSpace M d)
    (k₁ : Fin (M * n_o)) :
    multiDroneConstraint obs C_d x (Fin.castAdd (M * (M - 1) / 2) k₁) =
      multiDroneObstacleMap obs x k₁ := by simp [multiDroneConstraint_apply]
@[simp, grind =] lemma multiDroneConstraint_natAdd {M d n_o : ℕ}
    (obs : Fin n_o → EuclideanSpace ℝ (Fin d) → ℝ) (C_d : ℝ) (x : MultiAgentSpace M d)
    (k₂ : Fin (M * (M - 1) / 2)) :
    multiDroneConstraint obs C_d x (Fin.natAdd (M * n_o) k₂) =
      interDroneClearance C_d x k₂ := by simp [multiDroneConstraint_apply]

/-- `multiDroneConstraint` preserves `ContDiff ℝ k` regularity whenever every `obs j` is
`ContDiff ℝ k`. -/
theorem contDiff_multiDroneConstraint {M d n_o : ℕ} {k : WithTop ℕ∞}
    {obs : Fin n_o → EuclideanSpace ℝ (Fin d) → ℝ} (C_d : ℝ)
    (hobs : ∀ j : Fin n_o, ContDiff ℝ k (obs j)) :
    ContDiff ℝ k (multiDroneConstraint (M := M) obs C_d) := by
  refine contDiff_euclidean.mpr fun idx ↦ ?_
  rcases hidx : finSumFinEquiv.symm idx with k₁ | k₂
  · have heq : (fun x ↦ (multiDroneConstraint obs C_d x).ofLp idx) =
        fun x ↦ (multiDroneObstacleMap obs x).ofLp k₁ := funext fun x ↦ by
      rw [multiDroneConstraint_apply, hidx]; rfl
    exact heq ▸ (contDiff_euclidean.mp (contDiff_multiDroneObstacleMap hobs)) k₁
  · have heq : (fun x ↦ (multiDroneConstraint obs C_d x).ofLp idx) =
        fun x ↦ (interDroneClearance C_d x).ofLp k₂ := funext fun x ↦ by
      rw [multiDroneConstraint_apply, hidx]; rfl
    exact heq ▸ ((contDiff_euclidean.mp (contDiff_interDroneClearance C_d)) k₂).of_le le_top

/-- For `0 < C_d`, all entries of `multiDroneConstraint obs C_d x` are nonnegative if and only if
every `obs j (x i)` is nonnegative and the open balls `Metric.ball (x i) C_d` are pairwise
disjoint. -/
theorem forall_multiDroneConstraint_nonneg_iff {M d n_o : ℕ}
    (obs : Fin n_o → EuclideanSpace ℝ (Fin d) → ℝ) {C_d : ℝ} (hCd : 0 < C_d)
    (x : MultiAgentSpace M d) :
    (∀ k, 0 ≤ multiDroneConstraint obs C_d x k) ↔
      (∀ (i : Fin M) (j : Fin n_o), 0 ≤ obs j (x i)) ∧
        Pairwise fun i j : Fin M ↦ Disjoint (Metric.ball (x i) C_d) (Metric.ball (x j) C_d) := by
  rw [← forall_multiDroneObstacleMap_nonneg_iff, ← forall_interDroneClearance_nonneg_iff hCd x]
  refine ⟨fun h ↦ ⟨fun k₁ ↦ ?_, fun k₂ ↦ ?_⟩, fun ⟨h₁, h₂⟩ k ↦ ?_⟩
  · rw [← multiDroneConstraint_castAdd obs C_d x k₁]; exact h _
  · rw [← multiDroneConstraint_natAdd obs C_d x k₂]; exact h _
  · rcases hk : finSumFinEquiv.symm k with k₁ | k₂ <;> simp_all [multiDroneConstraint_apply]

/-! ### 2. Capsule, spherical, room-wall, and rectangular-box clearances -/

/-- Open `C_o`-neighborhood `{z | ∃ y ∈ segment ℝ a b, ‖z - y‖ < C_o}` of `segment ℝ a b`. -/
def capsuleObstacle {d : ℕ} (a b : EuclideanSpace ℝ (Fin d)) (C_o : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {z | ∃ y ∈ segment ℝ a b, ‖z - y‖ < C_o}

lemma capsuleObstacle_def {d : ℕ} (a b : EuclideanSpace ℝ (Fin d)) (C_o : ℝ) :
    capsuleObstacle a b C_o = {z | ∃ y ∈ segment ℝ a b, ‖z - y‖ < C_o} := by rfl
@[simp, grind =] lemma mem_capsuleObstacle_iff {d : ℕ} {a b z : EuclideanSpace ℝ (Fin d)}
    {C_o : ℝ} : z ∈ capsuleObstacle a b C_o ↔ ∃ y ∈ segment ℝ a b, ‖z - y‖ < C_o := Iff.rfl

/-- Convexity of the capsule obstacle `capsuleObstacle a b C_o`. -/
theorem convex_capsuleObstacle {d : ℕ} (a b : EuclideanSpace ℝ (Fin d)) (C_o : ℝ) :
    Convex ℝ (capsuleObstacle a b C_o) := by
  rintro z₁ ⟨y₁, hy₁, hz₁⟩ z₂ ⟨y₂, hy₂, hz₂⟩ u v hu hv huv
  refine ⟨u • y₁ + v • y₂, convex_segment a b hy₁ hy₂ hu hv huv, ?_⟩
  rw [show (u • z₁ + v • z₂) - (u • y₁ + v • y₂) = u • (z₁ - y₁) + v • (z₂ - y₂) by
    simp only [smul_sub]; abel]
  calc ‖u • (z₁ - y₁) + v • (z₂ - y₂)‖
      ≤ ‖u • (z₁ - y₁)‖ + ‖v • (z₂ - y₂)‖ := norm_add_le _ _
    _ = u * ‖z₁ - y₁‖ + v * ‖z₂ - y₂‖ := by rw [norm_smul_of_nonneg hu, norm_smul_of_nonneg hv]
    _ < C_o := by
      rcases hu.eq_or_lt with rfl | hu_pos
      · simpa [show v = 1 by linarith] using hz₂
      · exact (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hz₁ hu_pos)
          (mul_le_mul_of_nonneg_left hz₂.le hv)).trans_eq (by rw [← add_mul, huv, one_mul])

/-- Orthogonal projection of `x` onto `segment ℝ a b`, clamping `⟪x - a, b - a⟫ / ‖b - a‖ ^ 2` to
`[0, 1]`. -/
noncomputable def segmentProj {d : ℕ} (a b x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  a + (max 0 (min 1 (⟪x - a, b - a⟫ / ‖b - a‖ ^ 2))) • (b - a)

lemma segmentProj_def {d : ℕ} (a b : EuclideanSpace ℝ (Fin d)) :
    segmentProj a b = fun x ↦ a + (max 0 (min 1 (⟪x - a, b - a⟫ / ‖b - a‖ ^ 2))) • (b - a) := by
  rfl
@[simp, grind =] lemma segmentProj_apply {d : ℕ} (a b x : EuclideanSpace ℝ (Fin d)) :
    segmentProj a b x = a + (max 0 (min 1 (⟪x - a, b - a⟫ / ‖b - a‖ ^ 2))) • (b - a) := by rfl

/-- `segmentProj a b x` always belongs to `segment ℝ a b`. -/
theorem segmentProj_mem_segment {d : ℕ} (a b x : EuclideanSpace ℝ (Fin d)) :
    segmentProj a b x ∈ segment ℝ a b := by
  rw [segment_eq_image' ℝ a b]
  exact ⟨max 0 (min 1 (⟪x - a, b - a⟫ / ‖b - a‖ ^ 2)),
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, rfl⟩

/-- Squared Euclidean distance `sInf ((fun y ↦ ‖x - y‖ ^ 2) '' segment ℝ a b)` from `x` to
`segment ℝ a b`. -/
noncomputable def segmentDistSq {d : ℕ} (a b x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sInf ((fun y : EuclideanSpace ℝ (Fin d) ↦ ‖x - y‖ ^ 2) '' segment ℝ a b)

lemma segmentDistSq_def {d : ℕ} (a b : EuclideanSpace ℝ (Fin d)) :
    segmentDistSq a b =
      fun x ↦ sInf ((fun y : EuclideanSpace ℝ (Fin d) ↦ ‖x - y‖ ^ 2) '' segment ℝ a b) := by rfl
@[simp, grind =] lemma segmentDistSq_apply {d : ℕ} (a b x : EuclideanSpace ℝ (Fin d)) :
    segmentDistSq a b x =
      sInf ((fun y : EuclideanSpace ℝ (Fin d) ↦ ‖x - y‖ ^ 2) '' segment ℝ a b) := by rfl

private lemma pythag_segment_param {d : ℕ} {a b : EuclideanSpace ℝ (Fin d)} (hab : a ≠ b)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    ‖x - (a + t • (b - a))‖ ^ 2 =
      ‖(x - a) - (⟪x - a, b - a⟫ / ‖b - a‖ ^ 2) • (b - a)‖ ^ 2 +
        (⟪x - a, b - a⟫ / ‖b - a‖ ^ 2 - t) ^ 2 * ‖b - a‖ ^ 2 := by
  set u := b - a; set τ : ℝ := ⟪x - a, u⟫ / ‖u‖ ^ 2; set w := (x - a) - τ • u
  have hu : ‖u‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hab.symm))).ne'
  have horth : ⟪w, u⟫ = 0 := by
    simp [w, τ, inner_sub_left, inner_smul_left, div_mul_cancel₀ _ hu]
  rw [show x - (a + t • u) = w + (τ - t) • u by simp only [w, sub_smul]; abel, norm_add_sq_real,
    inner_smul_right, horth, mul_zero, mul_zero, add_zero, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs]

private lemma sq_sub_box_clamp_le {a b τ t : ℝ} (ht : t ∈ Icc a b) :
    (τ - max a (min b τ)) ^ 2 ≤ (τ - t) ^ 2 := by
  rcases ht with ⟨hta, htb⟩; rcases lt_or_ge τ a with hτa | hτa
  · rw [min_eq_right (hτa.le.trans (hta.trans htb)), max_eq_left hτa.le]; nlinarith
  · rcases le_or_gt τ b with hτb | hτb
    · rw [min_eq_right hτb, max_eq_right hτa, sub_self]; simp [sq_nonneg]
    · rw [min_eq_left hτb.le, max_eq_right (hta.trans htb)]; nlinarith

/-- Closed-form attainment of `segmentDistSq` at `segmentProj a b x`. -/
theorem segmentDistSq_eq_norm_sub_segmentProj_sq {d : ℕ} (a b x : EuclideanSpace ℝ (Fin d)) :
    segmentDistSq a b x = ‖x - segmentProj a b x‖ ^ 2 := by
  rw [segmentDistSq_apply]
  refine IsLeast.csInf_eq ⟨⟨segmentProj a b x, segmentProj_mem_segment a b x, rfl⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩; dsimp only; rcases eq_or_ne a b with rfl | hab
  · rw [segment_same, mem_singleton_iff] at hy; rw [hy, segmentProj_apply]; simp
  · rw [segment_eq_image' ℝ a b] at hy; rcases hy with ⟨t, ht, rfl⟩
    rw [segmentProj_apply, pythag_segment_param hab x _, pythag_segment_param hab x t]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (sq_sub_box_clamp_le ht) (sq_nonneg _)) _

private lemma contDiff_one_posPart_sq : ContDiff ℝ 1 (fun s : ℝ ↦ (max 0 s) ^ 2) := by
  have hderiv : ∀ s : ℝ, HasDerivAt (fun t : ℝ ↦ (max 0 t) ^ 2) (2 * max 0 s) s := fun s ↦ by
    rcases lt_trichotomy s 0 with hs | rfl | hs
    · rw [max_eq_left hs.le, mul_zero]; refine (hasDerivAt_const s 0).congr_of_eventuallyEq ?_
      filter_upwards [gt_mem_nhds hs] with t ht; simp [max_eq_left ht.le]
    · rw [max_self, mul_zero, hasDerivAt_iff_isLittleO]
      have hsq0 : (fun t : ℝ ↦ t ^ 2 - 0 ^ 2 - (t - 0) * 0) =o[𝓝 0] fun t ↦ t - 0 := by
        simpa using (hasDerivAt_pow 2 (0 : ℝ)).isLittleO
      refine Asymptotics.IsLittleO.of_bound fun c hc ↦ ?_
      filter_upwards [hsq0.bound hc] with t ht
      rcases le_or_gt t 0 with ht0 | ht0
      · simp [max_eq_left ht0, mul_nonneg hc.le (abs_nonneg _)]
      · simpa [max_eq_right ht0.le] using ht
    · rw [max_eq_right hs.le]
      refine (by simpa using hasDerivAt_pow 2 s : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * s) s
        ).congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds hs] with t ht; simp [max_eq_right ht.le]
  rw [contDiff_one_iff_deriv]; refine ⟨fun s ↦ (hderiv s).differentiableAt, ?_⟩
  rw [show deriv (fun t : ℝ ↦ (max 0 t) ^ 2) = fun s : ℝ ↦ 2 * max 0 s from
    funext fun s ↦ (hderiv s).deriv]
  exact continuous_const.mul (continuous_const.max continuous_id)

private lemma contDiff_one_intervalClampResidSq (a b : ℝ) :
    ContDiff ℝ 1 (fun s : ℝ ↦ (s - max a (min b s)) ^ 2) := by
  rcases le_or_gt a b with hab | hba
  · have heq : (fun s : ℝ ↦ (s - max a (min b s)) ^ 2) =
        fun s : ℝ ↦ (max 0 (a - s)) ^ 2 + (max 0 (s - b)) ^ 2 := funext fun s ↦ by
      rcases lt_or_ge s a with hsa | hsa
      · rw [min_eq_right (hsa.le.trans hab), max_eq_left hsa.le, max_eq_right (by linarith),
          max_eq_left (by linarith)]; ring
      · rcases le_or_gt s b with hsb | hsb
        · rw [min_eq_right hsb, max_eq_right hsa, max_eq_left (by linarith),
            max_eq_left (by linarith)]; ring
        · rw [min_eq_left hsb.le, max_eq_right hab, max_eq_left (by linarith),
            max_eq_right (by linarith)]; ring
    exact heq ▸ (contDiff_one_posPart_sq.comp (contDiff_const.sub contDiff_id)).add
      (contDiff_one_posPart_sq.comp (contDiff_id.sub contDiff_const))
  · exact (funext fun s ↦ by rw [max_eq_left ((min_le_left b s).trans hba.le)] :
      (fun s : ℝ ↦ (s - max a (min b s)) ^ 2) = fun s ↦ (s - a) ^ 2) ▸
      (contDiff_id.sub contDiff_const).pow 2

/-- Global `C¹` smoothness of the squared segment distance `segmentDistSq a b` on `ℝ^d`. -/
theorem contDiff_one_segmentDistSq {d : ℕ} (a b : EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ 1 (segmentDistSq a b) := by
  rcases eq_or_ne a b with rfl | hab
  · exact (funext fun x ↦ by rw [segmentDistSq_eq_norm_sub_segmentProj_sq]; simp :
      segmentDistSq a a = fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x - a‖ ^ 2) ▸
      (contDiff_id.sub contDiff_const).norm_sq ℝ
  · have heq : segmentDistSq a b = fun x : EuclideanSpace ℝ (Fin d) ↦
        ‖(x - a) - (⟪x - a, b - a⟫ / ‖b - a‖ ^ 2) • (b - a)‖ ^ 2 +
          ((fun s : ℝ ↦ (s - max 0 (min 1 s)) ^ 2) (⟪x - a, b - a⟫ / ‖b - a‖ ^ 2)) *
            ‖b - a‖ ^ 2 := funext fun x ↦ by
      rw [segmentDistSq_eq_norm_sub_segmentProj_sq, segmentProj_apply]
      exact pythag_segment_param hab x _
    have hτ : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪x - a, b - a⟫ / ‖b - a‖ ^ 2) :=
      (((contDiff_id.sub contDiff_const).inner ℝ contDiff_const)).div_const _
    exact heq ▸ (((contDiff_id.sub contDiff_const).sub (hτ.smul contDiff_const)).norm_sq ℝ).add
      (((contDiff_one_intervalClampResidSq 0 1).comp hτ).mul contDiff_const)

/-- Capsule obstacle squared-distance clearance `segmentDistSq a b x - (C_o + C_d) ^ 2`. -/
noncomputable def capsuleClearance {d : ℕ} (a b : EuclideanSpace ℝ (Fin d)) (C_o C_d : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  segmentDistSq a b x - (C_o + C_d) ^ 2

lemma capsuleClearance_def {d : ℕ} (a b : EuclideanSpace ℝ (Fin d)) (C_o C_d : ℝ) :
    capsuleClearance a b C_o C_d = fun x ↦ segmentDistSq a b x - (C_o + C_d) ^ 2 := by rfl
@[simp, grind =] lemma capsuleClearance_apply {d : ℕ} (a b : EuclideanSpace ℝ (Fin d))
    (C_o C_d : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    capsuleClearance a b C_o C_d x = segmentDistSq a b x - (C_o + C_d) ^ 2 := by rfl

/-- `C¹` smoothness of `capsuleClearance a b C_o C_d`. -/
theorem contDiff_one_capsuleClearance {d : ℕ} (a b : EuclideanSpace ℝ (Fin d)) (C_o C_d : ℝ) :
    ContDiff ℝ 1 (capsuleClearance a b C_o C_d) := by
  rw [capsuleClearance_def]; exact (contDiff_one_segmentDistSq a b).sub contDiff_const

/-- For `0 < C_o` and `0 < C_d`, `capsuleClearance a b C_o C_d x < 0` if and only if the open
drone ball `Metric.ball x C_d` intersects `capsuleObstacle a b C_o`. -/
theorem capsuleClearance_lt_zero_iff {d : ℕ} (a b : EuclideanSpace ℝ (Fin d))
    {C_o C_d : ℝ} (hCo : 0 < C_o) (hCd : 0 < C_d) (x : EuclideanSpace ℝ (Fin d)) :
    capsuleClearance a b C_o C_d x < 0 ↔
      (Metric.ball x C_d ∩ capsuleObstacle a b C_o).Nonempty := by
  rw [capsuleClearance_apply, segmentDistSq_eq_norm_sub_segmentProj_sq, sub_lt_zero,
    sq_lt_sq₀ (norm_nonneg _) (by positivity)]
  refine ⟨fun hlt ↦ ?_, fun ⟨z, hzx, y, hy, hzy⟩ ↦ ?_⟩
  · obtain ⟨z, hzx, hzy⟩ := (ball_inter_ball_nonempty_iff hCd hCo).mpr (by linarith)
    exact ⟨z, hzx, segmentProj a b x, segmentProj_mem_segment a b x,
      by simpa [Metric.mem_ball, dist_eq_norm] using hzy⟩
  · rw [Metric.mem_ball, dist_eq_norm] at hzx
    have hxy : ‖x - y‖ < C_o + C_d :=
      calc ‖x - y‖ = ‖(x - z) + (z - y)‖ := by abel_nf
        _ ≤ ‖z - x‖ + ‖z - y‖ := by simpa [norm_sub_rev x z] using norm_add_le (x - z) (z - y)
        _ < C_o + C_d := by linarith
    have hmin : ‖x - segmentProj a b x‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
      rw [← segmentDistSq_eq_norm_sub_segmentProj_sq, segmentDistSq_apply]
      exact csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact sq_nonneg _⟩ ⟨y, hy, rfl⟩
    exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hmin).trans_lt hxy

/-- Spherical obstacle squared-distance clearance `‖z₀ - x‖ ^ 2 - (C_o + C_d) ^ 2`. -/
noncomputable def sphereClearance {d : ℕ} (z₀ : EuclideanSpace ℝ (Fin d)) (C_o C_d : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖z₀ - x‖ ^ 2 - (C_o + C_d) ^ 2

lemma sphereClearance_def {d : ℕ} (z₀ : EuclideanSpace ℝ (Fin d)) (C_o C_d : ℝ) :
    sphereClearance z₀ C_o C_d = fun x ↦ ‖z₀ - x‖ ^ 2 - (C_o + C_d) ^ 2 := by rfl
@[simp, grind =] lemma sphereClearance_apply {d : ℕ} (z₀ : EuclideanSpace ℝ (Fin d)) (C_o C_d : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    sphereClearance z₀ C_o C_d x = ‖z₀ - x‖ ^ 2 - (C_o + C_d) ^ 2 := by rfl

/-- `C^∞` smoothness of `sphereClearance z₀ C_o C_d`. -/
theorem contDiff_sphereClearance {d : ℕ} (z₀ : EuclideanSpace ℝ (Fin d)) (C_o C_d : ℝ) :
    ContDiff ℝ ⊤ (sphereClearance z₀ C_o C_d) := by
  rw [sphereClearance_def]; exact ((contDiff_const.sub contDiff_id).norm_sq ℝ).sub contDiff_const

/-- For `0 < C_o` and `0 < C_d`, `sphereClearance z₀ C_o C_d x < 0` if and only if the open drone
ball `Metric.ball x C_d` intersects `Metric.ball z₀ C_o`. -/
theorem sphereClearance_lt_zero_iff {d : ℕ} (z₀ : EuclideanSpace ℝ (Fin d))
    {C_o C_d : ℝ} (hCo : 0 < C_o) (hCd : 0 < C_d) (x : EuclideanSpace ℝ (Fin d)) :
    sphereClearance z₀ C_o C_d x < 0 ↔ (Metric.ball x C_d ∩ Metric.ball z₀ C_o).Nonempty := by
  rw [sphereClearance_apply, norm_sub_rev z₀ x, sub_lt_zero,
    sq_lt_sq₀ (norm_nonneg _) (by positivity), add_comm C_o C_d,
    ball_inter_ball_nonempty_iff hCd hCo]

/-- Four-wall center constraint `(x₀ + C_r, C_r - x₀, x₁ + C_r, C_r - x₁)` on `[-C_r, C_r]^2`. -/
noncomputable def roomCenterConstraint (C_r : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![x 0 + C_r, C_r - x 0, x 1 + C_r, C_r - x 1]

lemma roomCenterConstraint_def (C_r : ℝ) :
    roomCenterConstraint C_r =
      fun x ↦ WithLp.toLp 2 ![x 0 + C_r, C_r - x 0, x 1 + C_r, C_r - x 1] := by rfl
@[simp, grind =] lemma roomCenterConstraint_apply (C_r : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (k : Fin 4) :
    roomCenterConstraint C_r x k =
      (![x 0 + C_r, C_r - x 0, x 1 + C_r, C_r - x 1] : Fin 4 → ℝ) k := by rfl

/-- `C^∞` smoothness of `roomCenterConstraint C_r`. -/
theorem contDiff_roomCenterConstraint (C_r : ℝ) : ContDiff ℝ ⊤ (roomCenterConstraint C_r) := by
  refine contDiff_euclidean.mpr fun k ↦ ?_
  fin_cases k
  · exact (contDiff_piLp_apply (p := 2) (i := 0)).add contDiff_const
  · exact contDiff_const.sub (contDiff_piLp_apply (p := 2) (i := 0))
  · exact (contDiff_piLp_apply (p := 2) (i := 1)).add contDiff_const
  · exact contDiff_const.sub (contDiff_piLp_apply (p := 2) (i := 1))

/-- Nonnegativity of all four entries of `roomCenterConstraint C_r x` characterizes containment of
the center `x` in `[-C_r, C_r] × [-C_r, C_r]`. -/
theorem forall_roomCenterConstraint_nonneg_iff (C_r : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (∀ k : Fin 4, 0 ≤ roomCenterConstraint C_r x k) ↔
      x 0 ∈ Icc (-C_r) C_r ∧ x 1 ∈ Icc (-C_r) C_r := by
  refine ⟨fun h ↦ ⟨⟨by simpa [neg_le_iff_add_nonneg] using h 0, by simpa [sub_nonneg] using h 1⟩,
    ⟨by simpa [neg_le_iff_add_nonneg] using h 2, by simpa [sub_nonneg] using h 3⟩⟩,
    fun ⟨⟨hx0a, hx0b⟩, ⟨hx1a, hx1b⟩⟩ k ↦ by fin_cases k <;> simp <;> linarith⟩

/-- Radius-adjusted wall clearance `roomCenterConstraint (C_r - C_d) x` enforcing that a
radius-`C_d` drone ball stays inside `(-C_r, C_r)^2`. -/
noncomputable def roomBallClearance (C_r C_d : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 4) :=
  roomCenterConstraint (C_r - C_d) x

lemma roomBallClearance_def (C_r C_d : ℝ) :
    roomBallClearance C_r C_d = roomCenterConstraint (C_r - C_d) := by rfl
@[simp, grind =] lemma roomBallClearance_apply (C_r C_d : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (k : Fin 4) : roomBallClearance C_r C_d x k = roomCenterConstraint (C_r - C_d) x k := by rfl

/-- `C^∞` smoothness of `roomBallClearance C_r C_d`. -/
theorem contDiff_roomBallClearance (C_r C_d : ℝ) : ContDiff ℝ ⊤ (roomBallClearance C_r C_d) := by
  rw [roomBallClearance_def]; exact contDiff_roomCenterConstraint (C_r - C_d)

private lemma coord_mem_Icc_sub_of_ball_subset_Ioo {C_r C_d a : ℝ} (hCd : 0 < C_d)
    (h : ∀ t : ℝ, |t| < C_d → a + t ∈ Ioo (-C_r) C_r) :
    a ∈ Icc (-(C_r - C_d)) (C_r - C_d) := by
  have h0 : a ∈ Ioo (-C_r) C_r := by simpa using h 0 (by simpa using hCd)
  refine ⟨by_contra fun hlt ↦ ?_, by_contra fun hgt ↦ ?_⟩
  · have hm := (h (-((C_d + (a + C_r)) / 2)) (abs_lt.mpr ⟨by linarith [h0.1],
      by linarith [h0.1]⟩)).1
    linarith
  · have hm := (h ((C_d + (C_r - a)) / 2) (abs_lt.mpr ⟨by linarith [h0.2],
      by linarith [h0.2]⟩)).2
    linarith

/-- For `0 < C_d`, all entries of `roomBallClearance C_r C_d x` are nonnegative if and only if
every `y ∈ Metric.ball x C_d` lies strictly inside `(-C_r, C_r)^2`. -/
theorem forall_roomBallClearance_nonneg_iff {C_r C_d : ℝ} (hCd : 0 < C_d)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (∀ k : Fin 4, 0 ≤ roomBallClearance C_r C_d x k) ↔
      ∀ y ∈ Metric.ball x C_d, y 0 ∈ Ioo (-C_r) C_r ∧ y 1 ∈ Ioo (-C_r) C_r := by
  simp_rw [roomBallClearance_apply]; rw [forall_roomCenterConstraint_nonneg_iff]
  refine ⟨fun ⟨hx0, hx1⟩ y hy ↦ ?_, fun h ↦ ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm] at hy
    have hy0 := abs_lt.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (y - x) 0).trans_lt hy)
    have hy1 := abs_lt.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (y - x) 1).trans_lt hy)
    simp only [WithLp.ofLp_sub, Pi.sub_apply] at hy0 hy1
    rw [mem_Icc] at hx0 hx1; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · have hax : ∀ u : EuclideanSpace ℝ (Fin 2), ‖u‖ ^ 2 < C_d ^ 2 →
        (x + u) 0 ∈ Ioo (-C_r) C_r ∧ (x + u) 1 ∈ Ioo (-C_r) C_r := fun u hu ↦
      h (x + u) (by
        simpa [Metric.mem_ball, dist_eq_norm] using (sq_lt_sq₀ (norm_nonneg _) hCd.le).mp hu)
    refine ⟨coord_mem_Icc_sub_of_ball_subset_Ioo hCd fun t ht ↦ ?_,
      coord_mem_Icc_sub_of_ball_subset_Ioo hCd fun t ht ↦ ?_⟩
    · simpa using (hax (WithLp.toLp 2 ![t, 0]) (by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
        simpa [Real.norm_eq_abs, sq_abs] using (sq_lt_sq₀ (abs_nonneg t) hCd.le).mpr ht)).1
    · simpa using (hax (WithLp.toLp 2 ![0, t]) (by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
        simpa [Real.norm_eq_abs, sq_abs] using (sq_lt_sq₀ (abs_nonneg t) hCd.le).mpr ht)).2

/-- **Wall-protrusion witness for `roomCenterConstraint` (`C_r = 5`, `C_d = 3 / 10`).** At
`x = (49 / 10, 0)`, every component of `roomCenterConstraint 5 x` is strictly positive, yet
`Metric.ball x (3 / 10)` touches `{y | y 0 = 5}` and protrudes outside (`5 < y 0`). -/
theorem erratum_roomCenterConstraint_wall_protrusion :
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![49 / 10, 0]
    (∀ k : Fin 4, 0 < roomCenterConstraint 5 x k) ∧
      (∃ y ∈ Metric.ball x (3 / 10), y 0 = 5) ∧ (∃ y ∈ Metric.ball x (3 / 10), 5 < y 0) := by
  intro x
  refine ⟨fun k ↦ by fin_cases k <;> simp [x] <;> norm_num,
    ⟨WithLp.toLp 2 ![5, 0], ?_, rfl⟩, ⟨WithLp.toLp 2 ![51 / 10, 0], ?_, by norm_num⟩⟩ <;>
  · rw [Metric.mem_ball, dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) (by norm_num),
      PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp [x, Real.norm_eq_abs, sq_abs]; norm_num

/-- Closed axis-aligned rectangular box `∏_{i=1}^3 [bLow i, bHigh i]` in `ℝ^3`. -/
def boxObstacle (bLow bHigh : Fin 3 → ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {z | ∀ i : Fin 3, z i ∈ Icc (bLow i) (bHigh i)}

lemma boxObstacle_def (bLow bHigh : Fin 3 → ℝ) :
    boxObstacle bLow bHigh = {z | ∀ i : Fin 3, z i ∈ Icc (bLow i) (bHigh i)} := by rfl
@[simp, grind =] lemma mem_boxObstacle_iff {bLow bHigh : Fin 3 → ℝ}
    {z : EuclideanSpace ℝ (Fin 3)} :
    z ∈ boxObstacle bLow bHigh ↔ ∀ i : Fin 3, z i ∈ Icc (bLow i) (bHigh i) := Iff.rfl

/-- Convexity of the rectangular box obstacle `boxObstacle bLow bHigh`. -/
theorem convex_boxObstacle (bLow bHigh : Fin 3 → ℝ) : Convex ℝ (boxObstacle bLow bHigh) :=
  fun _ hz₁ _ hz₂ _ _ ha hb hab i ↦ convex_Icc (bLow i) (bHigh i) (hz₁ i) (hz₂ i) ha hb hab

/-- Coordinatewise `ℓ^∞` box clearance
`max_{i ∈ Fin 3} max (bLow i - C_d - x i) (x i - bHigh i - C_d)`. -/
noncomputable def boxClearance (bLow bHigh : Fin 3 → ℝ) (C_d : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i : Fin 3 ↦
    max (bLow i - C_d - x i) (x i - bHigh i - C_d)

lemma boxClearance_def (bLow bHigh : Fin 3 → ℝ) (C_d : ℝ) :
    boxClearance bLow bHigh C_d = fun x ↦ Finset.univ.sup' Finset.univ_nonempty fun i : Fin 3 ↦
      max (bLow i - C_d - x i) (x i - bHigh i - C_d) := by rfl
@[simp, grind =] lemma boxClearance_apply (bLow bHigh : Fin 3 → ℝ) (C_d : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    boxClearance bLow bHigh C_d x = Finset.univ.sup' Finset.univ_nonempty fun i : Fin 3 ↦
      max (bLow i - C_d - x i) (x i - bHigh i - C_d) := by rfl

/-- `boxClearance bLow bHigh C_d x ≤ 0` iff every coordinate `x i` lies in
`[bLow i - C_d, bHigh i + C_d]`. -/
theorem boxClearance_nonpos_iff (bLow bHigh : Fin 3 → ℝ) (C_d : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    boxClearance bLow bHigh C_d x ≤ 0 ↔
      ∀ i : Fin 3, x i ∈ Icc (bLow i - C_d) (bHigh i + C_d) := by
  rw [boxClearance_apply, Finset.sup'_le_iff]
  refine forall_congr' fun i ↦ ?_
  simp only [Finset.mem_univ, forall_true_left, max_le_iff, mem_Icc]
  constructor <;> intro h <;> constructor <;> linarith

/-- If `Metric.ball x C_d` intersects `boxObstacle bLow bHigh`, then `boxClearance < 0`. -/
theorem boxClearance_lt_zero_of_ball_inter_nonempty (bLow bHigh : Fin 3 → ℝ) {C_d : ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (h : (Metric.ball x C_d ∩ boxObstacle bLow bHigh).Nonempty) :
    boxClearance bLow bHigh C_d x < 0 := by
  rcases h with ⟨z, hzx, hzbox⟩; rw [Metric.mem_ball, dist_eq_norm] at hzx
  rw [boxClearance_apply, Finset.sup'_lt_iff]; intro i _
  have hcoord := abs_lt.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (z - x) i).trans_lt hzx)
  simp only [WithLp.ofLp_sub, Pi.sub_apply] at hcoord
  have hz_i := hzbox i; rw [mem_Icc] at hz_i; exact max_lt (by linarith) (by linarith)

/-- Nonnegativity `0 ≤ boxClearance bLow bHigh C_d x` ensures `Metric.ball x C_d` is disjoint from
`boxObstacle bLow bHigh`. -/
theorem disjoint_ball_boxObstacle_of_boxClearance_nonneg (bLow bHigh : Fin 3 → ℝ) {C_d : ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (h : 0 ≤ boxClearance bLow bHigh C_d x) :
    Disjoint (Metric.ball x C_d) (boxObstacle bLow bHigh) := by
  rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]
  exact fun hne ↦ not_lt_of_ge h (boxClearance_lt_zero_of_ball_inter_nonempty bLow bHigh hne)

/-- **Corner non-equivalence witness (`C_d = 1 / 5`).** At `x = (39/20, 9/20, 1)`,
`boxClearance bLow bHigh (1/5) x = -1/20 < 0` even though `Metric.ball x (1/5)` is disjoint from
`boxObstacle bLow bHigh`. -/
theorem erratum_boxClearance_neg_disjoint_paper_obs1 :
    let bLow : Fin 3 → ℝ := ![-9 / 5, -3 / 10, 1 / 5]
    let bHigh : Fin 3 → ℝ := ![9 / 5, 3 / 10, 34 / 5]
    let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![39 / 20, 9 / 20, 1]
    boxClearance bLow bHigh (1 / 5) x = -1 / 20 ∧
      Disjoint (Metric.ball x (1 / 5)) (boxObstacle bLow bHigh) := by
  intro bLow bHigh x; refine ⟨?_, ?_⟩
  · rw [boxClearance_apply]
    refine le_antisymm
      (Finset.sup'_le _ _ fun i _ ↦ by fin_cases i <;> simp [bLow, bHigh, x] <;> norm_num) ?_
    refine le_trans ?_ (Finset.le_sup'
      (fun i : Fin 3 ↦ max (bLow i - 1 / 5 - x i) (x i - bHigh i - 1 / 5))
      (Finset.mem_univ (0 : Fin 3)))
    simp [bLow, bHigh, x]; norm_num
  · rw [disjoint_iff_inter_eq_empty, eq_empty_iff_forall_notMem]; rintro z ⟨hz_ball, hz_box⟩
    rw [Metric.mem_ball, dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) (by norm_num),
      PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three] at hz_ball
    simp only [WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs, sq_abs] at hz_ball
    have hz0 : z.ofLp 0 ≤ 9 / 5 := (hz_box 0).2
    have hz1 : z.ofLp 1 ≤ 3 / 10 := (hz_box 1).2
    have hx0 : x.ofLp 0 = 39 / 20 := rfl
    have hx1 : x.ofLp 1 = 9 / 20 := rfl
    rw [hx0, hx1] at hz_ball
    nlinarith [sq_nonneg (z.ofLp 2 - x.ofLp 2)]

/-- Coordinatewise Euclidean projection clamping each coordinate `x i` to `[bLow i, bHigh i]`. -/
noncomputable def boxClamp (bLow bHigh : Fin 3 → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i ↦ max (bLow i) (min (bHigh i) (x i))

lemma boxClamp_def (bLow bHigh : Fin 3 → ℝ) :
    boxClamp bLow bHigh = fun x ↦ WithLp.toLp 2 fun i ↦ max (bLow i) (min (bHigh i) (x i)) := by
  rfl
@[simp, grind =] lemma boxClamp_apply (bLow bHigh : Fin 3 → ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (i : Fin 3) : boxClamp bLow bHigh x i = max (bLow i) (min (bHigh i) (x i)) := by rfl

/-- When `bLow ≤ bHigh`, `boxClamp bLow bHigh x` belongs to `boxObstacle bLow bHigh`. -/
theorem boxClamp_mem_boxObstacle {bLow bHigh : Fin 3 → ℝ} (hBox : bLow ≤ bHigh)
    (x : EuclideanSpace ℝ (Fin 3)) :
    boxClamp bLow bHigh x ∈ boxObstacle bLow bHigh :=
  fun i ↦ ⟨le_max_left _ _, max_le (hBox i) (min_le_left _ _)⟩

/-- Squared-Euclidean box clearance `‖x - boxClamp bLow bHigh x‖ ^ 2 - C_d ^ 2`. -/
noncomputable def boxEuclideanClearance (bLow bHigh : Fin 3 → ℝ) (C_d : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ‖x - boxClamp bLow bHigh x‖ ^ 2 - C_d ^ 2

lemma boxEuclideanClearance_def (bLow bHigh : Fin 3 → ℝ) (C_d : ℝ) :
    boxEuclideanClearance bLow bHigh C_d =
      fun x ↦ ‖x - boxClamp bLow bHigh x‖ ^ 2 - C_d ^ 2 := by rfl
@[simp, grind =] lemma boxEuclideanClearance_apply (bLow bHigh : Fin 3 → ℝ) (C_d : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    boxEuclideanClearance bLow bHigh C_d x = ‖x - boxClamp bLow bHigh x‖ ^ 2 - C_d ^ 2 := by rfl

/-- Global `C¹` smoothness of `boxEuclideanClearance bLow bHigh C_d` on `ℝ^3`. -/
theorem contDiff_one_boxEuclideanClearance (bLow bHigh : Fin 3 → ℝ) (C_d : ℝ) :
    ContDiff ℝ 1 (boxEuclideanClearance bLow bHigh C_d) := by
  have heq : boxEuclideanClearance bLow bHigh C_d = fun x : EuclideanSpace ℝ (Fin 3) ↦
      (∑ i : Fin 3, (x i - max (bLow i) (min (bHigh i) (x i))) ^ 2) - C_d ^ 2 := funext fun x ↦ by
    rw [boxEuclideanClearance_apply, PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs, sq_abs]
  exact heq ▸ (ContDiff.sum fun i _ ↦ (contDiff_one_intervalClampResidSq (bLow i) (bHigh i)).comp
    (contDiff_piLp_apply (p := 2) (i := i))).sub contDiff_const

/-- For `bLow ≤ bHigh` and `0 < C_d`, `boxEuclideanClearance bLow bHigh C_d x < 0` if and only if
the open drone ball `Metric.ball x C_d` intersects `boxObstacle bLow bHigh`. -/
theorem boxEuclideanClearance_lt_zero_iff {bLow bHigh : Fin 3 → ℝ} (hBox : bLow ≤ bHigh)
    {C_d : ℝ} (hCd : 0 < C_d) (x : EuclideanSpace ℝ (Fin 3)) :
    boxEuclideanClearance bLow bHigh C_d x < 0 ↔
      (Metric.ball x C_d ∩ boxObstacle bLow bHigh).Nonempty := by
  rw [boxEuclideanClearance_apply, sub_lt_zero, sq_lt_sq₀ (norm_nonneg _) hCd.le]
  refine ⟨fun hlt ↦ ⟨boxClamp bLow bHigh x, ?_, boxClamp_mem_boxObstacle hBox x⟩, ?_⟩
  · rwa [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
  · rintro ⟨z, hzx, hzbox⟩; rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hzx
    have hmin : ‖x - boxClamp bLow bHigh x‖ ^ 2 ≤ ‖x - z‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      exact Finset.sum_le_sum fun i _ ↦ by
        simpa [Real.norm_eq_abs, sq_abs] using sq_sub_box_clamp_le (hzbox i)
    exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hmin).trans_lt hzx

/-! ### 3. Safe-zone monotonicity and linear-initialization benchmarks -/

/-- Enforcing `0 ≤ interDroneClearance C_d_safe x` with `C_d < C_d_safe` separates
`Metric.closedBall (x i) C_d` and `Metric.closedBall (x j) C_d`. -/
theorem disjoint_closedBall_of_interDroneClearance_nonneg {M d : ℕ} {C_d C_d_safe : ℝ}
    (hsafe : C_d < C_d_safe) {x : MultiAgentSpace M d} {i j : Fin M} (hij : i < j)
    (h : 0 ≤ interDroneClearance C_d_safe x (dronePairEquiv M ⟨(i, j), hij⟩)) :
    Disjoint (Metric.closedBall (x i) C_d) (Metric.closedBall (x j) C_d) := by
  rcases lt_or_ge C_d 0 with hneg | hCd
  · simp [Metric.closedBall_eq_empty.mpr hneg]
  · have hdisj : Disjoint (Metric.ball (x i) C_d_safe) (Metric.ball (x j) C_d_safe) := by
      rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty,
        ← interDroneClearance_lt_zero_iff (hCd.trans_lt hsafe) x hij]
      exact not_lt_of_ge h
    exact hdisj.mono (Metric.closedBall_subset_ball hsafe) (Metric.closedBall_subset_ball hsafe)

/-- All-pairs closed-ball separation under `0 ≤ interDroneClearance C_d_safe x k`
(`C_d < C_d_safe`). -/
theorem pairwise_disjoint_closedBall_of_interDroneClearance_nonneg {M d : ℕ} {C_d C_d_safe : ℝ}
    (hsafe : C_d < C_d_safe) {x : MultiAgentSpace M d}
    (h : ∀ k, 0 ≤ interDroneClearance C_d_safe x k) :
    Pairwise fun i j : Fin M ↦
      Disjoint (Metric.closedBall (x i) C_d) (Metric.closedBall (x j) C_d) := fun i j hij ↦ by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact disjoint_closedBall_of_interDroneClearance_nonneg hsafe hlt (h _)
  · exact (disjoint_closedBall_of_interDroneClearance_nonneg hsafe hgt (h _)).symm

/-- Enforcing `0 ≤ sphereClearance z₀ C_o C_d_safe x` with `C_d < C_d_safe` separates
`Metric.closedBall x C_d` from `Metric.closedBall z₀ C_o`. -/
theorem disjoint_closedBall_of_sphereClearance_nonneg {d : ℕ} {z₀ x : EuclideanSpace ℝ (Fin d)}
    {C_o C_d C_d_safe : ℝ} (hsafe : C_d < C_d_safe)
    (h : 0 ≤ sphereClearance z₀ C_o C_d_safe x) :
    Disjoint (Metric.closedBall x C_d) (Metric.closedBall z₀ C_o) := by
  rw [sphereClearance_apply, sub_nonneg] at h
  rw [disjoint_iff_inter_eq_empty, eq_empty_iff_forall_notMem]
  rintro z ⟨hzx, hzz₀⟩; rw [Metric.mem_closedBall, dist_eq_norm] at hzx hzz₀
  have hsum_pos : 0 < C_o + C_d_safe := add_pos_of_nonneg_of_pos
    ((norm_nonneg _).trans hzz₀) (((norm_nonneg _).trans hzx).trans_lt hsafe)
  have hdist_le : ‖z₀ - x‖ ≤ C_o + C_d :=
    calc ‖z₀ - x‖ = ‖(z₀ - z) + (z - x)‖ := by abel_nf
      _ ≤ ‖z - z₀‖ + ‖z - x‖ := by simpa [norm_sub_rev z₀ z] using norm_add_le (z₀ - z) (z - x)
      _ ≤ C_o + C_d := add_le_add hzz₀ hzx
  exact not_lt_of_ge h ((sq_lt_sq₀ (norm_nonneg _) hsum_pos.le).mpr (by linarith))

/-- Enforcing `0 ≤ capsuleClearance a b C_o C_d_safe x` with `C_d < C_d_safe` separates
`Metric.closedBall x C_d` from `capsuleObstacle a b C_o`. -/
theorem disjoint_closedBall_of_capsuleClearance_nonneg {d : ℕ}
    {a b x : EuclideanSpace ℝ (Fin d)} {C_o C_d C_d_safe : ℝ} (hsafe : C_d < C_d_safe)
    (h : 0 ≤ capsuleClearance a b C_o C_d_safe x) :
    Disjoint (Metric.closedBall x C_d) (capsuleObstacle a b C_o) := by
  rcases lt_or_ge C_d 0 with hneg | hCd
  · simp [Metric.closedBall_eq_empty.mpr hneg]
  · rcases le_or_gt C_o 0 with hCo | hCo
    · simp [show capsuleObstacle a b C_o = ∅ from eq_empty_iff_forall_notMem.mpr
        fun z ⟨_, _, hz⟩ ↦ not_lt_of_ge (hCo.trans (norm_nonneg _)) hz]
    · refine (Disjoint.mono_left (Metric.closedBall_subset_ball hsafe)) ?_
      rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty,
        ← capsuleClearance_lt_zero_iff a b hCo (hCd.trans_lt hsafe) x]
      exact not_lt_of_ge h

/-- Enforcing `0 ≤ boxClearance bLow bHigh C_d_safe x` with `C_d < C_d_safe` separates
`Metric.closedBall x C_d` from `boxObstacle bLow bHigh`. -/
theorem disjoint_closedBall_of_boxClearance_nonneg (bLow bHigh : Fin 3 → ℝ) {C_d C_d_safe : ℝ}
    (hsafe : C_d < C_d_safe) {x : EuclideanSpace ℝ (Fin 3)}
    (h : 0 ≤ boxClearance bLow bHigh C_d_safe x) :
    Disjoint (Metric.closedBall x C_d) (boxObstacle bLow bHigh) :=
  (disjoint_ball_boxObstacle_of_boxClearance_nonneg bLow bHigh h).mono_left
    (Metric.closedBall_subset_ball hsafe)

/-- Corner-placed initial four-drone configuration `((-2, -2), (2, -2), (2, 2), (-2, 2))`. -/
noncomputable def test1InitPos : MultiAgentSpace 4 2 :=
  WithLp.toLp 2 ![WithLp.toLp 2 ![-2, -2], WithLp.toLp 2 ![2, -2],
    WithLp.toLp 2 ![2, 2], WithLp.toLp 2 ![-2, 2]]

lemma test1InitPos_def :
    test1InitPos = WithLp.toLp 2 ![WithLp.toLp 2 ![-2, -2], WithLp.toLp 2 ![2, -2],
      WithLp.toLp 2 ![2, 2], WithLp.toLp 2 ![-2, 2]] := by rfl
@[simp, grind =] lemma test1InitPos_apply (i : Fin 4) :
    test1InitPos i = (![WithLp.toLp 2 ![-2, -2], WithLp.toLp 2 ![2, -2],
      WithLp.toLp 2 ![2, 2], WithLp.toLp 2 ![-2, 2]] : Fin 4 → EuclideanSpace ℝ (Fin 2)) i := by
  rfl

/-- Antipodal terminal four-drone configuration `-test1InitPos`. -/
noncomputable def test1TermPos : MultiAgentSpace 4 2 := -test1InitPos

lemma test1TermPos_def : test1TermPos = -test1InitPos := by rfl
@[simp, grind =] lemma test1TermPos_apply (i : Fin 4) : test1TermPos i = -test1InitPos i := by rfl

/-- **Printed linear-initialization boundary discrepancy (`T = 1`).** The trajectory
`t ↦ (t / 1) • (test1TermPos - test1InitPos)` misses both `test1InitPos` and `test1TermPos`. -/
theorem erratum_printedLinearInit_boundary_violation :
    let x_printed : ℝ → MultiAgentSpace 4 2 :=
      fun t ↦ (t / (1 : ℝ)) • (test1TermPos - test1InitPos)
    x_printed 0 ≠ test1InitPos ∧ x_printed 1 ≠ test1TermPos := by
  intro x_printed; refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_⟩
  · have h := congr_arg (fun z : MultiAgentSpace 4 2 ↦ z 0 0) h0; simp [x_printed] at h
  · have h := congr_arg (fun z : MultiAgentSpace 4 2 ↦ z 0 0) h1; simp [x_printed] at h

/-- **Corner-swapping affine-initialization benchmark (`T = 1`, `C_d = 1 / 2`).** The affine
interpolation `affineInterp test1InitPos test1TermPos 1` meets both endpoints, has kinetic energy
`64`, and attains inter-drone clearance `-1` on every drone pair at `t = 1 / 2`. -/
theorem test1_affineInterp_cost_and_collision :
    let γ := affineInterp test1InitPos test1TermPos 1
    γ 0 = test1InitPos ∧ γ 1 = test1TermPos ∧
      (∫ t in (0 : ℝ)..1, (1 / 2 : ℝ) * ‖deriv γ t‖ ^ 2) = 64 ∧
      ∀ k : Fin (4 * (4 - 1) / 2), interDroneClearance (1 / 2) (γ (1 / 2)) k = -1 := by
  intro γ; refine ⟨affineInterp_zero _ _ _, affineInterp_self _ _ one_ne_zero, ?_, ?_⟩
  · rw [kineticEnergy_affineInterp zero_lt_one test1InitPos test1TermPos]
    have hnorm : ‖test1TermPos - test1InitPos‖ ^ 2 = 128 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_four]
      simp only [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, WithLp.ofLp_sub, Pi.sub_apply,
        test1TermPos_apply, test1InitPos_apply, WithLp.ofLp_neg, Pi.neg_apply,
        Real.norm_eq_abs, sq_abs]
      norm_num
    rw [hnorm]; norm_num
  · have hmid : γ (1 / 2) = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> (simp [γ, affineInterp_apply]; norm_num)
    intro k; rw [interDroneClearance_apply, hmid]; simp

/-- Collinear initial four-drone configuration `((0, -4), (0, -2), (0, 2), (0, 4))`. -/
noncomputable def test2Case6InitPos : MultiAgentSpace 4 2 :=
  WithLp.toLp 2 ![WithLp.toLp 2 ![0, -4], WithLp.toLp 2 ![0, -2],
    WithLp.toLp 2 ![0, 2], WithLp.toLp 2 ![0, 4]]

lemma test2Case6InitPos_def :
    test2Case6InitPos = WithLp.toLp 2 ![WithLp.toLp 2 ![0, -4], WithLp.toLp 2 ![0, -2],
      WithLp.toLp 2 ![0, 2], WithLp.toLp 2 ![0, 4]] := by rfl
@[simp, grind =] lemma test2Case6InitPos_apply (i : Fin 4) :
    test2Case6InitPos i = (![WithLp.toLp 2 ![0, -4], WithLp.toLp 2 ![0, -2],
      WithLp.toLp 2 ![0, 2], WithLp.toLp 2 ![0, 4]] : Fin 4 → EuclideanSpace ℝ (Fin 2)) i := by
  rfl

/-- **Collinear affine-initialization benchmark (`T = 1`, `C_d = 1 / 2`).** The affine
interpolation `affineInterp test2Case6InitPos test1TermPos 1` meets both endpoints, has kinetic
energy `60`, and incurs head-on clearance `-1` between drones `(1, 2)` at `t = 1 / 2`. -/
theorem test2Case6_affineInterp_cost_and_collision :
    let γ := affineInterp test2Case6InitPos test1TermPos 1
    γ 0 = test2Case6InitPos ∧ γ 1 = test1TermPos ∧
      (∫ t in (0 : ℝ)..1, (1 / 2 : ℝ) * ‖deriv γ t‖ ^ 2) = 60 ∧
      interDroneClearance (1 / 2) (γ (1 / 2)) (dronePairEquiv 4 ⟨(1, 2), by decide⟩) = -1 := by
  intro γ; refine ⟨affineInterp_zero _ _ _, affineInterp_self _ _ one_ne_zero, ?_, ?_⟩
  · rw [kineticEnergy_affineInterp zero_lt_one test2Case6InitPos test1TermPos]
    have hnorm : ‖test1TermPos - test2Case6InitPos‖ ^ 2 = 120 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_four]
      simp only [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, WithLp.ofLp_sub, Pi.sub_apply,
        test1TermPos_apply, test1InitPos_apply, test2Case6InitPos_apply, WithLp.ofLp_neg,
        Pi.neg_apply, Real.norm_eq_abs, sq_abs]
      norm_num
    rw [hnorm]; norm_num
  · rw [interDroneClearance_dronePairEquiv]
    have h12 : γ (1 / 2) 1 = γ (1 / 2) 2 := by
      ext j; fin_cases j
      · simp [γ, affineInterp_apply]
      · simp [γ, affineInterp_apply]; norm_num
    rw [h12, sub_self, norm_zero]; norm_num

end Papers.arxiv_2201_05475
