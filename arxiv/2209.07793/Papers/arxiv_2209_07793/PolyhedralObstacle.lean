module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atharva Navsalkar, Ashish R. Hota,
   "Data-Driven Risk-sensitive Model Predictive Control for Safe Navigation in Multi-Robot
   Systems", arXiv:2209.07793 (v1), https://arxiv.org/abs/2209.07793v1. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.LinearProgramming.RobustDuality
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import PaperLib.Optimization.ChanceConstrained.WassersteinDualNorm
import PaperLib.Optimization.IntegerProgramming.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

/-!
# Polyhedral Obstacle Geometry, Euclidean Distance Duality, and Collision Loss

Formalizes Section II-A (`sections/system_description.tex`) of Navsalkar and Hota
(`arXiv:2209.07793v1`), covering polyhedral obstacle sets in `EuclideanSpace ℝ (Fin 3)`,
shifted dynamic obstacle sets under prediction error, minimum-displacement Euclidean distance,
the collision-avoidance loss function, weak and strong conic duality for Euclidean distance to a
polyhedron, and Proposition 1 (`prop:obca_dual`).

## Main declarations

- `Papers.arxiv_2209_07793.polyhedralObstacle`: polyhedral obstacle
  `{p | A *ᵥ WithLp.ofLp p ≤ b}`.
- `Papers.arxiv_2209_07793.shiftedObstacle`: translated dynamic obstacle
  `(fun p ↦ p + zⱼ + w) '' polyhedralObstacle A b`.
- `Papers.arxiv_2209_07793.collisionLoss`: collision-avoidance margin loss
  `dMin - Metric.infDist zᵢ (shiftedObstacle A b zⱼ w)`.
- `Papers.arxiv_2209_07793.IsObstacleDualFeasible`,
  `Papers.arxiv_2209_07793.obstacleDualObj`: dual multipliers `0 ≤ lam` with
  `‖WithLp.toLp 2 (Aᵀ *ᵥ lam)‖ ≤ 1` and dual objective `(A *ᵥ WithLp.ofLp zᵢ - b) ⬝ᵥ lam`.
- `Papers.arxiv_2209_07793.exists_obstacleDualFeasible_eq_infDist`,
  `Papers.arxiv_2209_07793.infDist_polyhedralObstacle_eq_sSup_dual`,
  `Papers.arxiv_2209_07793.infDist_polyhedralObstacle_ge_iff`,
  `Papers.arxiv_2209_07793.prop_obca_dual`: strong duality and Proposition 1 (`prop:obca_dual`).

## Source correspondence

Corresponds to `sections/system_description.tex` of `arXiv:2209.07793v1`:
- Eq. (3) (`sections/system_description.tex:22-25`): `polyhedralObstacle`,
  `mem_polyhedralObstacle_iff`.
- Eq. (4) (`sections/system_description.tex:32-35`): `shiftedObstacle`, `mem_shiftedObstacle_iff`,
  `shiftedObstacle_eq_polyhedralObstacle`.
- Eq. (5) (`sections/system_description.tex:45-48`): `collisionLoss`, `collisionLoss_nonpos_iff`,
  `lipschitzWith_collisionLoss`.
- Eq. (6) (`sections/system_description.tex:54-60`):
  `infDist_polyhedralObstacle_eq_sInf_displacement`.
- Proposition 1 / Eq. (7) (`sections/system_description.tex:63-70`): `IsObstacleDualFeasible`,
  `obstacleDualObj`, `exists_obstacleDualFeasible_eq_infDist`,
  `infDist_polyhedralObstacle_ge_iff`, `prop_obca_dual`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_07793

open Filter MeasureTheory Set
open scoped ENNReal Matrix NNReal Topology

/-! ### 1. Polyhedral obstacles and shifted dynamic obstacles -/

section PolyhedralObstacle

variable {m : ℕ}

/-- Convex polyhedral obstacle `{p ∈ EuclideanSpace ℝ (Fin 3) | A *ᵥ WithLp.ofLp p ≤ b}`
defined by `m` half-space inequalities. -/
@[expose] def polyhedralObstacle (A : Matrix (Fin m) (Fin 3) ℝ) (b : Fin m → ℝ) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | A *ᵥ WithLp.ofLp p ≤ b}

/-- Definitional unfolding of `polyhedralObstacle`. -/
theorem polyhedralObstacle_def (A : Matrix (Fin m) (Fin 3) ℝ) (b : Fin m → ℝ) :
    polyhedralObstacle A b = {p | A *ᵥ WithLp.ofLp p ≤ b} :=
  rfl

/-- Membership characterization for `polyhedralObstacle`. -/
@[simp, grind =]
theorem mem_polyhedralObstacle_iff {A : Matrix (Fin m) (Fin 3) ℝ} {b : Fin m → ℝ}
    {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ polyhedralObstacle A b ↔ A *ᵥ WithLp.ofLp p ≤ b :=
  Iff.rfl

/-- `polyhedralObstacle A b` is the `WithLp.toLp 2` image of `Matrix.matrixPolyhedron A b`. -/
theorem polyhedralObstacle_eq_image_matrixPolyhedron (A : Matrix (Fin m) (Fin 3) ℝ)
    (b : Fin m → ℝ) :
    polyhedralObstacle A b = WithLp.toLp 2 '' Matrix.matrixPolyhedron A b := by
  ext p
  simp only [mem_polyhedralObstacle_iff, Set.mem_image, Matrix.mem_matrixPolyhedron_iff]
  exact ⟨fun hp ↦ ⟨WithLp.ofLp p, hp, rfl⟩, by rintro ⟨x, hx, rfl⟩; exact hx⟩

/-- Nonemptiness of `polyhedralObstacle A b` is equivalent to nonemptiness of
`Matrix.matrixPolyhedron A b`. -/
theorem polyhedralObstacle_nonempty_iff {A : Matrix (Fin m) (Fin 3) ℝ} {b : Fin m → ℝ} :
    (polyhedralObstacle A b).Nonempty ↔ (Matrix.matrixPolyhedron A b).Nonempty := by
  rw [polyhedralObstacle_eq_image_matrixPolyhedron, Set.image_nonempty]

/-- Every polyhedral obstacle `polyhedralObstacle A b` is convex. -/
theorem convex_polyhedralObstacle (A : Matrix (Fin m) (Fin 3) ℝ) (b : Fin m → ℝ) :
    Convex ℝ (polyhedralObstacle A b) := by
  intro p₁ hp₁ p₂ hp₂ a b' ha hb' hab
  rw [mem_polyhedralObstacle_iff] at hp₁ hp₂ ⊢
  intro i
  have hlin : (A *ᵥ WithLp.ofLp (a • p₁ + b' • p₂)) i =
      a * (A *ᵥ WithLp.ofLp p₁) i + b' * (A *ᵥ WithLp.ofLp p₂) i := by
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.mulVec, dotProduct, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hlin]
  calc a * (A *ᵥ WithLp.ofLp p₁) i + b' * (A *ᵥ WithLp.ofLp p₂) i
      ≤ a * b i + b' * b i :=
        add_le_add (mul_le_mul_of_nonneg_left (hp₁ i) ha) (mul_le_mul_of_nonneg_left (hp₂ i) hb')
    _ = (a + b') * b i := by ring
    _ = b i := by rw [hab, one_mul]

/-- Every polyhedral obstacle `polyhedralObstacle A b` is closed. -/
theorem isClosed_polyhedralObstacle (A : Matrix (Fin m) (Fin 3) ℝ) (b : Fin m → ℝ) :
    IsClosed (polyhedralObstacle A b) := by
  have heq : polyhedralObstacle A b =
      ⋂ i : Fin m, {p : EuclideanSpace ℝ (Fin 3) | (A *ᵥ WithLp.ofLp p) i ≤ b i} := by
    ext p
    simp [Pi.le_def]
  rw [heq]
  refine isClosed_iInter fun i ↦ isClosed_le ?_ continuous_const
  have hcont_ofLp : Continuous (WithLp.ofLp : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℝ) :=
    (EuclideanSpace.equiv (Fin 3) ℝ).continuous
  simp only [Matrix.mulVec, dotProduct]
  fun_prop

/-- Uncertain obstacle occupancy set `polyhedralObstacle A b + zⱼ + w` predicted for an obstacle
agent at nominal position `zⱼ` perturbed by prediction error `w`. -/
@[expose] def shiftedObstacle (A : Matrix (Fin m) (Fin 3) ℝ) (b : Fin m → ℝ)
    (zⱼ w : EuclideanSpace ℝ (Fin 3)) : Set (EuclideanSpace ℝ (Fin 3)) :=
  (fun p ↦ p + zⱼ + w) '' polyhedralObstacle A b

/-- Definitional unfolding of `shiftedObstacle`. -/
theorem shiftedObstacle_def (A : Matrix (Fin m) (Fin 3) ℝ) (b : Fin m → ℝ)
    (zⱼ w : EuclideanSpace ℝ (Fin 3)) :
    shiftedObstacle A b zⱼ w = (fun p ↦ p + zⱼ + w) '' polyhedralObstacle A b :=
  rfl

/-- Membership characterization for `shiftedObstacle`: `r ∈ shiftedObstacle A b zⱼ w` iff
`A *ᵥ (WithLp.ofLp r - WithLp.ofLp zⱼ - WithLp.ofLp w) ≤ b`. -/
@[simp, grind =]
theorem mem_shiftedObstacle_iff {A : Matrix (Fin m) (Fin 3) ℝ} {b : Fin m → ℝ}
    {zⱼ w r : EuclideanSpace ℝ (Fin 3)} :
    r ∈ shiftedObstacle A b zⱼ w ↔
      A *ᵥ (WithLp.ofLp r - WithLp.ofLp zⱼ - WithLp.ofLp w) ≤ b := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hsub : WithLp.ofLp (p + zⱼ + w) - WithLp.ofLp zⱼ - WithLp.ofLp w = WithLp.ofLp p := by
      ext j
      simp only [WithLp.ofLp_add, Pi.add_apply, Pi.sub_apply]
      ring
    rw [hsub]
    exact hp
  · intro hr
    refine ⟨r - zⱼ - w, ?_, by abel⟩
    rw [mem_polyhedralObstacle_iff]
    simpa [WithLp.ofLp_sub] using hr

/-- `shiftedObstacle A b zⱼ w` equals
`polyhedralObstacle A (b + A *ᵥ (WithLp.ofLp zⱼ + WithLp.ofLp w))`. -/
theorem shiftedObstacle_eq_polyhedralObstacle (A : Matrix (Fin m) (Fin 3) ℝ) (b : Fin m → ℝ)
    (zⱼ w : EuclideanSpace ℝ (Fin 3)) :
    shiftedObstacle A b zⱼ w =
      polyhedralObstacle A (b + A *ᵥ (WithLp.ofLp zⱼ + WithLp.ofLp w)) := by
  ext r
  rw [mem_shiftedObstacle_iff, mem_polyhedralObstacle_iff]
  have hlin : A *ᵥ (WithLp.ofLp r - WithLp.ofLp zⱼ - WithLp.ofLp w) =
      A *ᵥ WithLp.ofLp r - A *ᵥ (WithLp.ofLp zⱼ + WithLp.ofLp w) := by
    rw [sub_sub, Matrix.mulVec_sub]
  rw [hlin]
  constructor
  · intro h i
    have hi := h i
    simp only [Pi.sub_apply, Pi.add_apply] at hi ⊢
    linarith
  · intro h i
    have hi := h i
    simp only [Pi.sub_apply, Pi.add_apply] at hi ⊢
    linarith

/-- Nonemptiness of `shiftedObstacle A b zⱼ w` is equivalent to nonemptiness of
`polyhedralObstacle A b`. -/
theorem shiftedObstacle_nonempty_iff {A : Matrix (Fin m) (Fin 3) ℝ} {b : Fin m → ℝ}
    {zⱼ w : EuclideanSpace ℝ (Fin 3)} :
    (shiftedObstacle A b zⱼ w).Nonempty ↔ (polyhedralObstacle A b).Nonempty := by
  rw [shiftedObstacle_def, Set.image_nonempty]

end PolyhedralObstacle

/-! ### 2. Minimum-displacement Euclidean distance and collision-avoidance loss -/

section DistanceAndLoss

variable {m : ℕ}

/-- Minimum-displacement formulation of Euclidean distance to a nonempty polyhedral obstacle:
`Metric.infDist zᵢ (polyhedralObstacle A b) = sInf {‖d‖ | A *ᵥ WithLp.ofLp (zᵢ + d) ≤ b}`. -/
theorem infDist_polyhedralObstacle_eq_sInf_displacement (A : Matrix (Fin m) (Fin 3) ℝ)
    (b : Fin m → ℝ) (zᵢ : EuclideanSpace ℝ (Fin 3))
    (hne : (polyhedralObstacle A b).Nonempty) :
    Metric.infDist zᵢ (polyhedralObstacle A b) =
      sInf {r : ℝ | ∃ d : EuclideanSpace ℝ (Fin 3), A *ᵥ WithLp.ofLp (zᵢ + d) ≤ b ∧ ‖d‖ = r} := by
  let S : Set ℝ :=
    {r : ℝ | ∃ d : EuclideanSpace ℝ (Fin 3), A *ᵥ WithLp.ofLp (zᵢ + d) ≤ b ∧ ‖d‖ = r}
  have hS_ne : S.Nonempty := by
    obtain ⟨p, hp⟩ := hne
    exact ⟨‖p - zᵢ‖, p - zᵢ, by simpa using hp, rfl⟩
  have hS_bdd : BddBelow S := ⟨0, by rintro _ ⟨d, _, rfl⟩; exact norm_nonneg d⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf hS_ne ?_
    rintro _ ⟨d, hd, rfl⟩
    have hmem : zᵢ + d ∈ polyhedralObstacle A b := hd
    exact (Metric.infDist_le_dist_of_mem hmem).trans_eq (by simp [dist_eq_norm])
  · obtain ⟨pStar, hpStar_mem, hpStar_dist⟩ :=
      (isClosed_polyhedralObstacle A b).exists_infDist_eq_dist hne zᵢ
    rw [hpStar_dist, dist_eq_norm, ← norm_neg, neg_sub]
    exact csInf_le hS_bdd ⟨pStar - zᵢ, by simpa using hpStar_mem, rfl⟩

/-- Distance to `shiftedObstacle A b zⱼ w` equals distance from `zᵢ - zⱼ - w` to
`polyhedralObstacle A b`. -/
theorem infDist_shiftedObstacle_eq (A : Matrix (Fin m) (Fin 3) ℝ) (b : Fin m → ℝ)
    (zᵢ zⱼ w : EuclideanSpace ℝ (Fin 3)) :
    Metric.infDist zᵢ (shiftedObstacle A b zⱼ w) =
      Metric.infDist (zᵢ - zⱼ - w) (polyhedralObstacle A b) := by
  have hisom : Isometry (fun p : EuclideanSpace ℝ (Fin 3) ↦ p + zⱼ + w) :=
    Isometry.of_dist_eq fun x y ↦ by
      simp only [dist_eq_norm]
      congr 1
      abel
  have hpt : (zᵢ - zⱼ - w) + zⱼ + w = zᵢ := by abel
  rw [shiftedObstacle_def]
  conv_lhs => rw [← hpt]
  rw [Metric.infDist_image hisom]

/-- `w ↦ Metric.infDist zᵢ (shiftedObstacle A b zⱼ w)` is `1`-Lipschitz. -/
theorem lipschitzWith_infDist_shiftedObstacle (A : Matrix (Fin m) (Fin 3) ℝ) (b : Fin m → ℝ)
    (zᵢ zⱼ : EuclideanSpace ℝ (Fin 3)) :
    LipschitzWith 1
      (fun w : EuclideanSpace ℝ (Fin 3) ↦ Metric.infDist zᵢ (shiftedObstacle A b zⱼ w)) := by
  refine LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_
  simp only [NNReal.coe_one, one_mul, infDist_shiftedObstacle_eq]
  have hlip := (Metric.lipschitz_infDist_pt (polyhedralObstacle A b)).dist_le_mul
    (zᵢ - zⱼ - w₁) (zᵢ - zⱼ - w₂)
  simp only [NNReal.coe_one, one_mul] at hlip
  have hdist_eq : dist (zᵢ - zⱼ - w₁) (zᵢ - zⱼ - w₂) = dist w₁ w₂ := by
    rw [dist_eq_norm, dist_eq_norm, ← norm_neg]
    congr 1
    abel
  rwa [hdist_eq] at hlip

/-- Collision-avoidance constraint loss function
`F(zᵢ, zⱼ, w) = dMin - Metric.infDist zᵢ (shiftedObstacle A b zⱼ w)`.
Nonpositivity `collisionLoss dMin A b zᵢ zⱼ w ≤ 0` encodes minimum separation `dMin`. -/
@[expose] noncomputable def collisionLoss (dMin : ℝ) (A : Matrix (Fin m) (Fin 3) ℝ) (b : Fin m → ℝ)
    (zᵢ zⱼ w : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  dMin - Metric.infDist zᵢ (shiftedObstacle A b zⱼ w)

/-- Definitional unfolding of `collisionLoss`. -/
theorem collisionLoss_def (dMin : ℝ) (A : Matrix (Fin m) (Fin 3) ℝ) (b : Fin m → ℝ)
    (zᵢ zⱼ w : EuclideanSpace ℝ (Fin 3)) :
    collisionLoss dMin A b zᵢ zⱼ w = dMin - Metric.infDist zᵢ (shiftedObstacle A b zⱼ w) :=
  rfl

/-- Pointwise evaluation of `collisionLoss`. -/
theorem collisionLoss_apply (dMin : ℝ) (A : Matrix (Fin m) (Fin 3) ℝ) (b : Fin m → ℝ)
    (zᵢ zⱼ w : EuclideanSpace ℝ (Fin 3)) :
    collisionLoss dMin A b zᵢ zⱼ w = dMin - Metric.infDist zᵢ (shiftedObstacle A b zⱼ w) :=
  rfl

/-- `collisionLoss dMin A b zᵢ zⱼ w ≤ 0` iff
`dMin ≤ Metric.infDist zᵢ (shiftedObstacle A b zⱼ w)`. -/
theorem collisionLoss_nonpos_iff {dMin : ℝ} {A : Matrix (Fin m) (Fin 3) ℝ} {b : Fin m → ℝ}
    {zᵢ zⱼ w : EuclideanSpace ℝ (Fin 3)} :
    collisionLoss dMin A b zᵢ zⱼ w ≤ 0 ↔
      dMin ≤ Metric.infDist zᵢ (shiftedObstacle A b zⱼ w) := by
  rw [collisionLoss_apply, sub_nonpos]

/-- `w ↦ collisionLoss dMin A b zᵢ zⱼ w` is `1`-Lipschitz. -/
theorem lipschitzWith_collisionLoss (dMin : ℝ) (A : Matrix (Fin m) (Fin 3) ℝ) (b : Fin m → ℝ)
    (zᵢ zⱼ : EuclideanSpace ℝ (Fin 3)) :
    LipschitzWith 1 (collisionLoss dMin A b zᵢ zⱼ) := by
  refine LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_
  simp only [NNReal.coe_one, one_mul, collisionLoss_apply, Real.dist_eq]
  have hsub : (dMin - Metric.infDist zᵢ (shiftedObstacle A b zⱼ w₁)) -
      (dMin - Metric.infDist zᵢ (shiftedObstacle A b zⱼ w₂)) =
      Metric.infDist zᵢ (shiftedObstacle A b zⱼ w₂) -
        Metric.infDist zᵢ (shiftedObstacle A b zⱼ w₁) := by
    ring
  rw [hsub]
  have hlip := (lipschitzWith_infDist_shiftedObstacle A b zᵢ zⱼ).dist_le_mul w₂ w₁
  simp only [NNReal.coe_one, one_mul] at hlip
  exact hlip.trans_eq (dist_comm w₂ w₁)

end DistanceAndLoss

/-! ### 3. Conic duality for Euclidean polyhedral distance and Proposition 1 -/

section ObstacleDuality

variable {m : ℕ}

/-- Dual feasibility for obstacle half-space matrix `A : Matrix (Fin m) (Fin 3) ℝ`:
nonnegative multipliers `0 ≤ lam` with Euclidean dual norm `‖WithLp.toLp 2 (Aᵀ *ᵥ lam)‖ ≤ 1`. -/
def IsObstacleDualFeasible (A : Matrix (Fin m) (Fin 3) ℝ) (lam : Fin m → ℝ) : Prop :=
  0 ≤ lam ∧ ‖WithLp.toLp 2 (Aᵀ *ᵥ lam)‖ ≤ 1

/-- Definitional unfolding of `IsObstacleDualFeasible`. -/
theorem isObstacleDualFeasible_def (A : Matrix (Fin m) (Fin 3) ℝ) (lam : Fin m → ℝ) :
    IsObstacleDualFeasible A lam ↔ 0 ≤ lam ∧ ‖WithLp.toLp 2 (Aᵀ *ᵥ lam)‖ ≤ 1 :=
  Iff.rfl

/-- Characterization of `IsObstacleDualFeasible`. -/
theorem isObstacleDualFeasible_iff {A : Matrix (Fin m) (Fin 3) ℝ} {lam : Fin m → ℝ} :
    IsObstacleDualFeasible A lam ↔ 0 ≤ lam ∧ ‖WithLp.toLp 2 (Aᵀ *ᵥ lam)‖ ≤ 1 :=
  Iff.rfl

/-- Zero multipliers are always dual feasible. -/
theorem isObstacleDualFeasible_zero (A : Matrix (Fin m) (Fin 3) ℝ) :
    IsObstacleDualFeasible A 0 := by
  rw [isObstacleDualFeasible_iff]
  exact ⟨fun _ ↦ le_rfl, by simp⟩

/-- Dual objective `(A *ᵥ WithLp.ofLp zᵢ - b) ⬝ᵥ lam` for distance to `{p | A *ᵥ WithLp.ofLp p ≤
b}`. -/
@[expose] def obstacleDualObj (A : Matrix (Fin m) (Fin 3) ℝ) (b : Fin m → ℝ)
    (zᵢ : EuclideanSpace ℝ (Fin 3)) (lam : Fin m → ℝ) : ℝ :=
  (A *ᵥ WithLp.ofLp zᵢ - b) ⬝ᵥ lam

/-- Definitional unfolding of `obstacleDualObj`. -/
theorem obstacleDualObj_def (A : Matrix (Fin m) (Fin 3) ℝ) (b : Fin m → ℝ)
    (zᵢ : EuclideanSpace ℝ (Fin 3)) (lam : Fin m → ℝ) :
    obstacleDualObj A b zᵢ lam = (A *ᵥ WithLp.ofLp zᵢ - b) ⬝ᵥ lam :=
  rfl

/-- Pointwise evaluation of `obstacleDualObj`. -/
theorem obstacleDualObj_apply (A : Matrix (Fin m) (Fin 3) ℝ) (b : Fin m → ℝ)
    (zᵢ : EuclideanSpace ℝ (Fin 3)) (lam : Fin m → ℝ) :
    obstacleDualObj A b zᵢ lam = (A *ᵥ WithLp.ofLp zᵢ - b) ⬝ᵥ lam :=
  rfl

/-- Weak duality pointwise bound: for any dual feasible `lam` and any point
`r ∈ polyhedralObstacle A b`, `obstacleDualObj A b zᵢ lam ≤ dist zᵢ r`. -/
theorem obstacleDualObj_le_dist {A : Matrix (Fin m) (Fin 3) ℝ} {b : Fin m → ℝ}
    {zᵢ r : EuclideanSpace ℝ (Fin 3)} {lam : Fin m → ℝ}
    (hlam : IsObstacleDualFeasible A lam) (hr : r ∈ polyhedralObstacle A b) :
    obstacleDualObj A b zᵢ lam ≤ dist zᵢ r := by
  rw [mem_polyhedralObstacle_iff] at hr
  have h1 :
      (A *ᵥ WithLp.ofLp zᵢ - b) ⬝ᵥ lam ≤
        (A *ᵥ WithLp.ofLp zᵢ - A *ᵥ WithLp.ofLp r) ⬝ᵥ lam := by
    refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (hlam.1 j)
    simp only [Pi.sub_apply]
    linarith [hr j]
  have h2 : (A *ᵥ WithLp.ofLp zᵢ - A *ᵥ WithLp.ofLp r) ⬝ᵥ lam =
      (WithLp.ofLp (zᵢ - r)) ⬝ᵥ (Aᵀ *ᵥ lam) := by
    rw [← Matrix.mulVec_sub, dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      dotProduct_comm, WithLp.ofLp_sub]
  have hcs := ChanceConstrained.abs_dotProduct_le_piLp_norm_mul (2 : ℝ≥0∞) (2 : ℝ≥0∞)
    (WithLp.ofLp (zᵢ - r)) (Aᵀ *ᵥ lam)
  have hnorm_diff : ‖WithLp.toLp (2 : ℝ≥0∞) (WithLp.ofLp (zᵢ - r))‖ = dist zᵢ r := by
    simp [dist_eq_norm]
  rw [hnorm_diff] at hcs
  calc obstacleDualObj A b zᵢ lam
      ≤ (WithLp.ofLp (zᵢ - r)) ⬝ᵥ (Aᵀ *ᵥ lam) := h1.trans_eq h2
    _ ≤ |(WithLp.ofLp (zᵢ - r)) ⬝ᵥ (Aᵀ *ᵥ lam)| := le_abs_self _
    _ ≤ dist zᵢ r * ‖WithLp.toLp 2 (Aᵀ *ᵥ lam)‖ := hcs
    _ ≤ dist zᵢ r * 1 := mul_le_mul_of_nonneg_left hlam.2 dist_nonneg
    _ = dist zᵢ r := mul_one _

/-- Weak duality for polyhedral Euclidean distance: when `polyhedralObstacle A b` is nonempty,
`obstacleDualObj A b zᵢ lam ≤ Metric.infDist zᵢ (polyhedralObstacle A b)` for every dual feasible
`lam`. -/
theorem obstacleDualObj_le_infDist {A : Matrix (Fin m) (Fin 3) ℝ} {b : Fin m → ℝ}
    {zᵢ : EuclideanSpace ℝ (Fin 3)} {lam : Fin m → ℝ}
    (hne : (polyhedralObstacle A b).Nonempty) (hlam : IsObstacleDualFeasible A lam) :
    obstacleDualObj A b zᵢ lam ≤ Metric.infDist zᵢ (polyhedralObstacle A b) := by
  obtain ⟨rStar, hrStar_mem, hrStar_dist⟩ :=
    (isClosed_polyhedralObstacle A b).exists_infDist_eq_dist hne zᵢ
  rw [hrStar_dist]
  exact obstacleDualObj_le_dist hlam hrStar_mem

/-- **Strong duality attainment for Euclidean polyhedral distance**:
whenever `polyhedralObstacle A b` is nonempty, there exists `lam : Fin m → ℝ` satisfying
`IsObstacleDualFeasible A lam` and
`obstacleDualObj A b zᵢ lam = Metric.infDist zᵢ (polyhedralObstacle A b)`. -/
theorem exists_obstacleDualFeasible_eq_infDist (A : Matrix (Fin m) (Fin 3) ℝ) (b : Fin m → ℝ)
    (zᵢ : EuclideanSpace ℝ (Fin 3)) (hne : (polyhedralObstacle A b).Nonempty) :
    ∃ lam : Fin m → ℝ,
      IsObstacleDualFeasible A lam ∧
        obstacleDualObj A b zᵢ lam = Metric.infDist zᵢ (polyhedralObstacle A b) := by
  set δ : ℝ := Metric.infDist zᵢ (polyhedralObstacle A b)
  have hδ_nonneg : 0 ≤ δ := Metric.infDist_nonneg
  rcases eq_or_lt_of_le hδ_nonneg with hδ0 | hδ_pos
  · exact ⟨0, isObstacleDualFeasible_zero A, by simp [obstacleDualObj_apply, hδ0]⟩
  · obtain ⟨rStar, hrStar_mem, hrStar_dist⟩ :=
      (isClosed_polyhedralObstacle A b).exists_infDist_eq_dist hne zᵢ
    have hnorm_rStar : ‖zᵢ - rStar‖ = δ := by
      rw [← dist_eq_norm, ← hrStar_dist]
    have hinf_eq :
        ‖zᵢ - rStar‖ =
          ⨅ w : polyhedralObstacle A b, ‖zᵢ - (w : EuclideanSpace ℝ (Fin 3))‖ := by
      rw [hnorm_rStar]
      change Metric.infDist zᵢ (polyhedralObstacle A b) = _
      rw [Metric.infDist_eq_iInf]
      simp [dist_eq_norm]
    have hinner : ∀ w ∈ polyhedralObstacle A b, inner ℝ (zᵢ - rStar) (w - rStar) ≤ 0 :=
      (norm_eq_iInf_iff_real_inner_le_zero (convex_polyhedralObstacle A b) hrStar_mem).mp hinf_eq
    let c : Fin 3 → ℝ := WithLp.ofLp (zᵢ - rStar)
    let bound : ℝ := c ⬝ᵥ WithLp.ofLp zᵢ - δ ^ 2
    have hfarkas_hyp : ∀ x : Fin 3 → ℝ, A *ᵥ x ≤ b → c ⬝ᵥ x ≤ bound := by
      intro x hx
      have hx_mem : WithLp.toLp 2 x ∈ polyhedralObstacle A b := hx
      have h_in := hinner (WithLp.toLp 2 x) hx_mem
      have hinner_dot : inner ℝ (zᵢ - rStar) (WithLp.toLp 2 x - rStar) =
          c ⬝ᵥ (x - WithLp.ofLp rStar) := by
        rw [PiLp.inner_apply]
        unfold dotProduct
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [c, WithLp.ofLp_sub, Pi.sub_apply, RCLike.inner_apply, conj_trivial]
        ring
      have hself_dot : c ⬝ᵥ WithLp.ofLp (zᵢ - rStar) = δ ^ 2 := by
        have hinner_self : inner ℝ (zᵢ - rStar) (zᵢ - rStar) = δ ^ 2 := by
          rw [real_inner_self_eq_norm_sq, hnorm_rStar]
        rw [PiLp.inner_apply] at hinner_self
        unfold dotProduct
        convert hinner_self using 1
      rw [hinner_dot, dotProduct_sub] at h_in
      have hsub_z : c ⬝ᵥ WithLp.ofLp zᵢ - c ⬝ᵥ WithLp.ofLp rStar = δ ^ 2 := by
        rw [← dotProduct_sub, ← WithLp.ofLp_sub]
        exact hself_dot
      dsimp only [bound]
      linarith
    obtain ⟨u, hu_nonneg, hAu, hub⟩ :=
      (Matrix.farkas_affine (polyhedralObstacle_nonempty_iff.mp hne) c bound).mp hfarkas_hyp
    let lam : Fin m → ℝ := δ⁻¹ • u
    have hlam_nonneg : 0 ≤ lam := fun j ↦ mul_nonneg (inv_nonneg.mpr hδ_pos.le) (hu_nonneg j)
    have hAlam : Aᵀ *ᵥ lam = δ⁻¹ • c := by
      rw [Matrix.mulVec_smul, hAu]
    have hlam_norm : ‖WithLp.toLp 2 (Aᵀ *ᵥ lam)‖ ≤ 1 := by
      have heq_vec : WithLp.toLp (2 : ℝ≥0∞) (Aᵀ *ᵥ lam) = δ⁻¹ • (zᵢ - rStar) := by
        ext j
        simp [hAlam, c]
      rw [heq_vec, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ_pos.le), hnorm_rStar,
        inv_mul_cancel₀ hδ_pos.ne']
    have hlam_feas : IsObstacleDualFeasible A lam := ⟨hlam_nonneg, hlam_norm⟩
    have hobj_ge : δ ≤ obstacleDualObj A b zᵢ lam := by
      rw [obstacleDualObj_apply, sub_dotProduct, dotProduct_comm (A *ᵥ WithLp.ofLp zᵢ) lam,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm (Aᵀ *ᵥ lam), hAlam,
        dotProduct_smul, dotProduct_comm b lam, smul_eq_mul]
      have hdiff_ge : δ ^ 2 ≤ c ⬝ᵥ WithLp.ofLp zᵢ - lam ⬝ᵥ b * δ := by
        have hlam_b : lam ⬝ᵥ b * δ = u ⬝ᵥ b := by
          simp only [lam, smul_dotProduct, smul_eq_mul]
          calc δ⁻¹ * (u ⬝ᵥ b) * δ = (δ⁻¹ * δ) * (u ⬝ᵥ b) := by ring
            _ = u ⬝ᵥ b := by rw [inv_mul_cancel₀ hδ_pos.ne', one_mul]
        rw [hlam_b]
        dsimp only [bound] at hub
        linarith
      calc δ = δ⁻¹ * δ ^ 2 := by field_simp [hδ_pos.ne']
        _ ≤ δ⁻¹ * (c ⬝ᵥ WithLp.ofLp zᵢ - lam ⬝ᵥ b * δ) :=
            mul_le_mul_of_nonneg_left hdiff_ge (inv_nonneg.mpr hδ_pos.le)
        _ = δ⁻¹ * (WithLp.ofLp zᵢ ⬝ᵥ c) - lam ⬝ᵥ b := by
            rw [mul_sub, dotProduct_comm c]
            congr 1
            calc δ⁻¹ * (lam ⬝ᵥ b * δ) = (δ⁻¹ * δ) * (lam ⬝ᵥ b) := by ring
              _ = lam ⬝ᵥ b := by rw [inv_mul_cancel₀ hδ_pos.ne', one_mul]
    exact ⟨lam, hlam_feas, le_antisymm (obstacleDualObj_le_infDist hne hlam_feas) hobj_ge⟩

/-- Exact supremum dual identity for Euclidean polyhedral distance:
whenever `polyhedralObstacle A b` is nonempty,
`Metric.infDist zᵢ (polyhedralObstacle A b) =
  sSup (obstacleDualObj A b zᵢ '' {lam | IsObstacleDualFeasible A lam})`. -/
theorem infDist_polyhedralObstacle_eq_sSup_dual (A : Matrix (Fin m) (Fin 3) ℝ) (b : Fin m → ℝ)
    (zᵢ : EuclideanSpace ℝ (Fin 3)) (hne : (polyhedralObstacle A b).Nonempty) :
    Metric.infDist zᵢ (polyhedralObstacle A b) =
      sSup (obstacleDualObj A b zᵢ '' {lam | IsObstacleDualFeasible A lam}) := by
  obtain ⟨lamStar, hlamStar_feas, hlamStar_eq⟩ :=
    exists_obstacleDualFeasible_eq_infDist A b zᵢ hne
  refine le_antisymm ?_ ?_
  · rw [← hlamStar_eq]
    refine le_csSup ?_ ⟨lamStar, hlamStar_feas, rfl⟩
    exact ⟨Metric.infDist zᵢ (polyhedralObstacle A b), by
      rintro _ ⟨lam, hlam, rfl⟩; exact obstacleDualObj_le_infDist hne hlam⟩
  · refine csSup_le ⟨obstacleDualObj A b zᵢ 0, 0, isObstacleDualFeasible_zero A, rfl⟩ ?_
    rintro _ ⟨lam, hlam, rfl⟩
    exact obstacleDualObj_le_infDist hne hlam

/-- Quantitative dual separation certificate for Euclidean distance to a nonempty polyhedron:
`d ≤ Metric.infDist zᵢ (polyhedralObstacle A b)` iff there exists `lam` satisfying
`IsObstacleDualFeasible A lam` and `d ≤ obstacleDualObj A b zᵢ lam`. -/
theorem infDist_polyhedralObstacle_ge_iff (A : Matrix (Fin m) (Fin 3) ℝ) (b : Fin m → ℝ)
    (zᵢ : EuclideanSpace ℝ (Fin 3)) (hne : (polyhedralObstacle A b).Nonempty) (d : ℝ) :
    d ≤ Metric.infDist zᵢ (polyhedralObstacle A b) ↔
      ∃ lam : Fin m → ℝ, IsObstacleDualFeasible A lam ∧ d ≤ obstacleDualObj A b zᵢ lam := by
  constructor
  · intro hdist
    obtain ⟨lamStar, hlamStar_feas, hlamStar_eq⟩ :=
      exists_obstacleDualFeasible_eq_infDist A b zᵢ hne
    exact ⟨lamStar, hlamStar_feas, hdist.trans_eq hlamStar_eq.symm⟩
  · rintro ⟨lam, hlam_feas, hlam_ge⟩
    exact hlam_ge.trans (obstacleDualObj_le_infDist hne hlam_feas)

/-- **Proposition 1**:
For any polyhedral obstacle `polyhedralObstacle A b` and agent position `zᵢ`,
`0 ≤ Metric.infDist zᵢ (polyhedralObstacle A b)` holds if and only if there exists `lam ≥ 0`
with `(A *ᵥ WithLp.ofLp zᵢ - b) ⬝ᵥ lam ≥ 0` and `‖WithLp.toLp 2 (Aᵀ *ᵥ lam)‖ ≤ 1`. -/
theorem prop_obca_dual (A : Matrix (Fin m) (Fin 3) ℝ) (b : Fin m → ℝ)
    (zᵢ : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ Metric.infDist zᵢ (polyhedralObstacle A b) ↔
      ∃ lam : Fin m → ℝ, IsObstacleDualFeasible A lam ∧ 0 ≤ obstacleDualObj A b zᵢ lam := by
  refine ⟨fun _ ↦ ⟨0, isObstacleDualFeasible_zero A, by simp [obstacleDualObj_apply]⟩,
    fun _ ↦ Metric.infDist_nonneg⟩

end ObstacleDuality

end Papers.arxiv_2209_07793
