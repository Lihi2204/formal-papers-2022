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

public import Papers.arxiv_2201_05475.ConstrainedControl
public import Papers.arxiv_2201_05475.LatentAugmentation
public import Papers.arxiv_2201_05475.ObstacleClearance

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# End-to-End Multi-Agent Path-Planning Synthesis, Latent Penalized Control, and Concrete Setup

This module unifies the unconstrained SympOCnet control theory (`UnconstrainedControl`), the
quadratic-extended logarithmic penalty and augmented Lagrangian loss framework
(`ConstrainedControl`), the multi-case offline-online latent phase-space augmentation
(`LatentAugmentation`), and the multi-drone speed-limited Hamiltonian and obstacle/collision
geometry (`MultiAgentDynamics`, `ObstacleClearance`) from Section 5 (`numerical_simpler.tex`,
`numerical_uncertain.tex`, `numerical_multidrones.tex`, `numerical_3d.tex`) of Meng, Zhang, Darbon,
and Karniadakis, *SympOCnet: Solving Optimal Control Problems with Applications to High-Dimensional
Multiagent Path Planning Problems* (`arXiv:2201.05475`), proved under standard Lean axioms.

## Main declarations

* **Multi-agent speed-limited control Hamiltonian**:
  `Papers.arxiv_2201_05475.controlHamiltonian_multiDroneRunningCost_eq`,
  `Papers.arxiv_2201_05475.multiDroneRunningCost_continuousOn_vel`.
* **Euclidean coordinate bridge via `multiAgentEquiv`**:
  `Papers.arxiv_2201_05475.multiDroneEuclidVel`,
  `Papers.arxiv_2201_05475.multiDroneEuclidHamiltonian`,
  `Papers.arxiv_2201_05475.controlHamiltonian_multiDroneEuclid_eq`,
  `Papers.arxiv_2201_05475.gradient_multiDroneEuclidHamiltonian`.
* **Penalized and latent-augmented multi-drone Hamiltonians**:
  `Papers.arxiv_2201_05475.multiDronePenalizedHamiltonian`,
  `Papers.arxiv_2201_05475.controlHamiltonian_multiDronePenalized_eq`,
  `Papers.arxiv_2201_05475.contDiff_one_multiDronePenalizedHamiltonian`,
  `Papers.arxiv_2201_05475.gradient_multiDronePenalizedHamiltonian_snd`,
  `Papers.arxiv_2201_05475.hasGradientAt_multiDronePenalizedHamiltonian_fst`,
  `Papers.arxiv_2201_05475.multiDroneLatentAugHamiltonian`,
  `Papers.arxiv_2201_05475.contDiff_one_multiDroneLatentAugHamiltonian`,
  `Papers.arxiv_2201_05475.isHamiltonianODECurveOn_multiDroneLatentZeroLift_iff`.
* **Multi-case offline-online augmented Lagrangian loss**:
  `Papers.arxiv_2201_05475.sympMultiCaseAugLagLoss`,
  `Papers.arxiv_2201_05475.sympMultiCaseAugLagLoss_nonneg`,
  `Papers.arxiv_2201_05475.sympMultiCaseAugLagLoss_zero_multipliers`.
* **Joint intended-domain non-vacuity witness**:
  `Papers.arxiv_2201_05475.exists_joint_feasible_multiDrone_capsule_setup`.

## Source correspondence

Corresponds to Section 5 of `arXiv:2201.05475`:
* Unconstrained and penalized multi-drone Hamiltonians on `ℝ^{M d}`: `numerical_simpler.tex`
  lines 2–43; `sec_constrained.tex` lines 52–57.
* Offline-online multi-case augmented Lagrangian loss and latent phase-space augmentation:
  `numerical_uncertain.tex` lines 91–107.
* Simultaneous multi-drone obstacle avoidance, inter-drone separation, safe-zone collision
  certificates, and speed-limited $C^1$ Hamiltonian feasibility: `numerical_simpler.tex`
  lines 55–102; `numerical_multidrones.tex` lines 1–48; `numerical_3d.tex` lines 20–38.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_05475

open Dynamics Filter MeasureTheory Optimization Set Topology
open scoped ContDiff RealInnerProductSpace

/-! ### 1. Multi-Agent Speed-Limited Control Hamiltonian and Euclidean Coordinate Bridge -/

section MultiDroneControlHamiltonian

/-- Continuity of `v ↦ multiDroneRunningCost v` on `multiDroneAdmissibleVel M d C_v`. -/
theorem multiDroneRunningCost_continuousOn_vel (M d : ℕ) (C_v : ℝ) :
    ContinuousOn (multiDroneRunningCost (M := M) (d := d)) (multiDroneAdmissibleVel M d C_v) := by
  rw [multiDroneRunningCost_def]
  exact (continuous_const.mul (continuous_norm.pow 2)).continuousOn

/-- Exact identification of the unconstrained Pontryagin `controlHamiltonian` on
`multiDroneAdmissibleVel M d C_v` with running cost `multiDroneRunningCost` (`0 ≤ C_v`). -/
theorem controlHamiltonian_multiDroneRunningCost_eq {M d : ℕ} {C_v : ℝ} (hC : 0 ≤ C_v)
    (x p : MultiAgentSpace M d) :
    controlHamiltonian (multiDroneAdmissibleVel M d C_v)
        (fun _ v ↦ multiDroneRunningCost v) (x, p) =
      multiDroneHamiltonian C_v p := by
  simpa only [controlHamiltonian_apply, multiDroneRunningCost_apply] using
    sSup_multiDroneAdmissibleVel_eq hC p

/-- Euclidean coordinate image of `multiDroneAdmissibleVel M d C_v` under `multiAgentEquiv M d`. -/
noncomputable def multiDroneEuclidVel (M d : ℕ) (C_v : ℝ) :
    Set (EuclideanSpace ℝ (Fin (M * d))) :=
  multiAgentEquiv M d '' multiDroneAdmissibleVel M d C_v

lemma multiDroneEuclidVel_def (M d : ℕ) (C_v : ℝ) :
    multiDroneEuclidVel M d C_v = multiAgentEquiv M d '' multiDroneAdmissibleVel M d C_v := by rfl

@[simp, grind =] lemma mem_multiDroneEuclidVel_iff {M d : ℕ} {C_v : ℝ}
    {w : EuclideanSpace ℝ (Fin (M * d))} :
    w ∈ multiDroneEuclidVel M d C_v ↔
      (multiAgentEquiv M d).symm w ∈ multiDroneAdmissibleVel M d C_v := by
  simp only [multiDroneEuclidVel_def, mem_image]
  refine ⟨?_, fun hw ↦ ⟨(multiAgentEquiv M d).symm w, hw, (multiAgentEquiv M d).apply_symm_apply w⟩⟩
  rintro ⟨v, hv, rfl⟩
  simpa only [LinearIsometryEquiv.symm_apply_apply] using hv

/-- Euclidean-coordinate multi-drone Hamiltonian transported by `multiAgentEquiv M d`. -/
noncomputable def multiDroneEuclidHamiltonian (M d : ℕ) (C_v : ℝ)
    (q : EuclideanSpace ℝ (Fin (M * d))) : ℝ :=
  multiDroneHamiltonian C_v ((multiAgentEquiv M d).symm q)

lemma multiDroneEuclidHamiltonian_def (M d : ℕ) (C_v : ℝ) :
    multiDroneEuclidHamiltonian M d C_v =
      fun q ↦ multiDroneHamiltonian C_v ((multiAgentEquiv M d).symm q) := by rfl

@[simp, grind =] lemma multiDroneEuclidHamiltonian_apply (M d : ℕ) (C_v : ℝ)
    (q : EuclideanSpace ℝ (Fin (M * d))) :
    multiDroneEuclidHamiltonian M d C_v q =
      multiDroneHamiltonian C_v ((multiAgentEquiv M d).symm q) := by rfl

/-- Exact equality between the Euclidean coordinate `controlHamiltonian` on `multiDroneEuclidVel`
and `multiDroneEuclidHamiltonian` for `0 ≤ C_v`. -/
theorem controlHamiltonian_multiDroneEuclid_eq {M d : ℕ} {C_v : ℝ} (hC : 0 ≤ C_v)
    (x q : EuclideanSpace ℝ (Fin (M * d))) :
    controlHamiltonian (multiDroneEuclidVel M d C_v)
        (fun _ w ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) (x, q) =
      multiDroneEuclidHamiltonian M d C_v q := by
  have himg :
      (fun w : EuclideanSpace ℝ (Fin (M * d)) ↦ ⟪w, q⟫ - (1 / 2 : ℝ) * ‖w‖ ^ 2) ''
          multiDroneEuclidVel M d C_v =
        (fun v : MultiAgentSpace M d ↦
            ⟪v, (multiAgentEquiv M d).symm q⟫ - (1 / 2 : ℝ) * ‖v‖ ^ 2) ''
          multiDroneAdmissibleVel M d C_v := by
    ext r; constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨(multiAgentEquiv M d).symm w, mem_multiDroneEuclidVel_iff.mp hw, ?_⟩
      dsimp only
      rw [(multiAgentEquiv M d).symm.inner_map_map, (multiAgentEquiv M d).symm.norm_map]
    · rintro ⟨v, hv, rfl⟩
      refine ⟨multiAgentEquiv M d v, ⟨v, hv, rfl⟩, ?_⟩
      dsimp only
      have hinner : ⟪multiAgentEquiv M d v, q⟫ = ⟪v, (multiAgentEquiv M d).symm q⟫ := by
        simpa only [LinearIsometryEquiv.apply_symm_apply] using
          (multiAgentEquiv M d).inner_map_map v ((multiAgentEquiv M d).symm q)
      rw [hinner, multiAgentEquiv_norm]
  rw [controlHamiltonian_apply, himg, sSup_multiDroneAdmissibleVel_eq hC,
    multiDroneEuclidHamiltonian_apply]

/-- Global `C¹` smoothness of `multiDroneEuclidHamiltonian M d C_v` for `0 < C_v`. -/
theorem contDiff_one_multiDroneEuclidHamiltonian (M d : ℕ) {C_v : ℝ} (hC : 0 < C_v) :
    ContDiff ℝ 1 (multiDroneEuclidHamiltonian M d C_v) :=
  (contDiff_one_multiDroneHamiltonian hC).comp
    (multiAgentEquiv M d).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff

/-- Explicit Euclidean gradient of `multiDroneEuclidHamiltonian M d C_v` (`0 < C_v`). -/
theorem hasGradientAt_multiDroneEuclidHamiltonian {M d : ℕ} {C_v : ℝ} (hC : 0 < C_v)
    (q : EuclideanSpace ℝ (Fin (M * d))) :
    HasGradientAt (multiDroneEuclidHamiltonian M d C_v)
      (multiAgentEquiv M d
        (WithLp.toLp 2 fun i : Fin M ↦ droneClampedVel C_v ((multiAgentEquiv M d).symm q i)))
      q := by
  let L := (multiAgentEquiv M d).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hgrad := (hasGradientAt_multiDroneHamiltonian hC ((multiAgentEquiv M d).symm q)).hasFDerivAt
  have hcomp := hgrad.comp q (L.hasFDerivAt (x := q))
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply]
  change ⟪WithLp.toLp 2 fun i : Fin M ↦
        droneClampedVel C_v ((multiAgentEquiv M d).symm q i),
      (multiAgentEquiv M d).symm v⟫ =
    ⟪multiAgentEquiv M d
        (WithLp.toLp 2 fun i : Fin M ↦ droneClampedVel C_v ((multiAgentEquiv M d).symm q i)),
      v⟫
  simpa only [LinearIsometryEquiv.apply_symm_apply] using
    ((multiAgentEquiv M d).inner_map_map
      (WithLp.toLp 2 fun i : Fin M ↦ droneClampedVel C_v ((multiAgentEquiv M d).symm q i))
      ((multiAgentEquiv M d).symm v)).symm

/-- Explicit `gradient` formula for `multiDroneEuclidHamiltonian M d C_v` (`0 < C_v`). -/
theorem gradient_multiDroneEuclidHamiltonian {M d : ℕ} {C_v : ℝ} (hC : 0 < C_v)
    (q : EuclideanSpace ℝ (Fin (M * d))) :
    gradient (multiDroneEuclidHamiltonian M d C_v) q =
      multiAgentEquiv M d
        (WithLp.toLp 2 fun i : Fin M ↦ droneClampedVel C_v ((multiAgentEquiv M d).symm q i)) :=
  (hasGradientAt_multiDroneEuclidHamiltonian hC q).gradient

end MultiDroneControlHamiltonian

/-! ### 2. Penalized and Latent-Augmented Multi-Drone Hamiltonians -/

section MultiDronePenalizedHamiltonian

/-- Soft-penalized multi-drone Hamiltonian on `MultiAgentSpace M d × MultiAgentSpace M d` with
speed limit `C_v`, obstacle family `obs`, inter-drone safety radius `C_d`, and penalty `(ε, a)`. -/
noncomputable def multiDronePenalizedHamiltonian {M d n_o : ℕ} (C_v : ℝ)
    (obs : Fin n_o → EuclideanSpace ℝ (Fin d) → ℝ) (C_d ε a : ℝ)
    (z : MultiAgentSpace M d × MultiAgentSpace M d) : ℝ :=
  penalizedHamiltonian (fun w : MultiAgentSpace M d × MultiAgentSpace M d ↦
      multiDroneHamiltonian C_v w.2)
    (multiDroneConstraint (M := M) obs C_d) ε a z

lemma multiDronePenalizedHamiltonian_def {M d n_o : ℕ} (C_v : ℝ)
    (obs : Fin n_o → EuclideanSpace ℝ (Fin d) → ℝ) (C_d ε a : ℝ) :
    multiDronePenalizedHamiltonian (M := M) C_v obs C_d ε a =
      penalizedHamiltonian (fun w : MultiAgentSpace M d × MultiAgentSpace M d ↦
          multiDroneHamiltonian C_v w.2)
        (multiDroneConstraint (M := M) obs C_d) ε a := by rfl

@[simp, grind =] lemma multiDronePenalizedHamiltonian_apply {M d n_o : ℕ} (C_v : ℝ)
    (obs : Fin n_o → EuclideanSpace ℝ (Fin d) → ℝ) (C_d ε a : ℝ)
    (z : MultiAgentSpace M d × MultiAgentSpace M d) :
    multiDronePenalizedHamiltonian C_v obs C_d ε a z =
      multiDroneHamiltonian C_v z.2 -
        ε * logPenaltyHD a (multiDroneConstraint obs C_d z.1) := by
  rw [multiDronePenalizedHamiltonian, penalizedHamiltonian_apply]

/-- Exact identification of `multiDronePenalizedHamiltonian` as the Pontryagin control Hamiltonian
of the log-penalized multi-drone running cost (`0 ≤ C_v`). -/
theorem controlHamiltonian_multiDronePenalized_eq {M d n_o : ℕ} {C_v : ℝ} (hC : 0 ≤ C_v)
    (obs : Fin n_o → EuclideanSpace ℝ (Fin d) → ℝ) (C_d ε a : ℝ)
    (z : MultiAgentSpace M d × MultiAgentSpace M d) :
    controlHamiltonian (multiDroneAdmissibleVel M d C_v)
        (penalizedRunningCost (fun _ v ↦ multiDroneRunningCost v)
          (multiDroneConstraint (M := M) obs C_d) ε a) z =
      multiDronePenalizedHamiltonian C_v obs C_d ε a z := by
  have hcomp := controlHamiltonian_penalizedRunningCost_eq_of_isCompact
    (ℓ := fun _ v ↦ multiDroneRunningCost v)
    (isCompact_multiDroneAdmissibleVel M d C_v) (nonempty_multiDroneAdmissibleVel hC)
    (multiDroneConstraint (M := M) obs C_d) ε a (z := z)
    (multiDroneRunningCost_continuousOn_vel M d C_v)
  have hbase : controlHamiltonian (multiDroneAdmissibleVel M d C_v)
      (fun _ v ↦ multiDroneRunningCost v) z = multiDroneHamiltonian C_v z.2 := by
    simpa only [Prod.mk.eta] using controlHamiltonian_multiDroneRunningCost_eq hC z.1 z.2
  rw [hcomp, penalizedHamiltonian_apply, hbase, multiDronePenalizedHamiltonian_apply]

/-- Global `C¹` smoothness of `multiDronePenalizedHamiltonian` when `0 < C_v`, `0 < a`, and
every obstacle function `obs j` is `C¹`. -/
theorem contDiff_one_multiDronePenalizedHamiltonian {M d n_o : ℕ} {C_v : ℝ} (hC : 0 < C_v)
    {obs : Fin n_o → EuclideanSpace ℝ (Fin d) → ℝ}
    (hobs : ∀ j : Fin n_o, ContDiff ℝ 1 (obs j)) (C_d ε : ℝ) {a : ℝ} (ha : 0 < a) :
    ContDiff ℝ 1 (multiDronePenalizedHamiltonian (M := M) C_v obs C_d ε a) := by
  have hH : ContDiff ℝ 1
      (fun z : MultiAgentSpace M d × MultiAgentSpace M d ↦ multiDroneHamiltonian C_v z.2) :=
    (contDiff_one_multiDroneHamiltonian hC).comp contDiff_snd
  have hpen_vec : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin (M * n_o + M * (M - 1) / 2)) ↦
      ε * logPenaltyHD a y) := by
    have heq : (fun y : EuclideanSpace ℝ (Fin (M * n_o + M * (M - 1) / 2)) ↦
        ε * logPenaltyHD a y) =
        fun y ↦ vecQuadLogBarrier ε a y.ofLp := funext (mul_logPenaltyHD ε a)
    rw [heq]
    exact contDiff_one_vecQuadLogBarrier_euclidean ha ε
  have hpen : ContDiff ℝ 1 (fun z : MultiAgentSpace M d × MultiAgentSpace M d ↦
      ε * logPenaltyHD a (multiDroneConstraint obs C_d z.1)) :=
    hpen_vec.comp ((contDiff_multiDroneConstraint C_d hobs).comp contDiff_fst)
  rw [show multiDronePenalizedHamiltonian (M := M) C_v obs C_d ε a =
      fun z ↦ multiDroneHamiltonian C_v z.2 -
        ε * logPenaltyHD a (multiDroneConstraint obs C_d z.1) from
    funext (multiDronePenalizedHamiltonian_apply C_v obs C_d ε a)]
  exact hH.sub hpen

/-- Exact momentum partial gradient of `multiDronePenalizedHamiltonian` (`0 < C_v`). -/
theorem gradient_multiDronePenalizedHamiltonian_snd {M d n_o : ℕ} {C_v : ℝ} (hC : 0 < C_v)
    (obs : Fin n_o → EuclideanSpace ℝ (Fin d) → ℝ) (C_d ε a : ℝ) (x p : MultiAgentSpace M d) :
    gradient (fun q ↦ multiDronePenalizedHamiltonian C_v obs C_d ε a (x, q)) p =
      WithLp.toLp 2 fun i : Fin M ↦ droneClampedVel C_v (p i) := by
  rw [show (fun q ↦ multiDronePenalizedHamiltonian C_v obs C_d ε a (x, q)) =
      fun q ↦ penalizedHamiltonian (fun w : MultiAgentSpace M d × MultiAgentSpace M d ↦
        multiDroneHamiltonian C_v w.2) (multiDroneConstraint obs C_d) ε a (x, q) by rfl,
    gradient_penalizedHamiltonian_snd, gradient_multiDroneHamiltonian hC]

/-- Exact state partial gradient of `multiDronePenalizedHamiltonian` (`0 < a`) whenever each
`obs j` is differentiable at every agent position `x i`. -/
theorem hasGradientAt_multiDronePenalizedHamiltonian_fst {M d n_o : ℕ} (C_v : ℝ)
    {obs : Fin n_o → EuclideanSpace ℝ (Fin d) → ℝ} (C_d ε : ℝ) {a : ℝ} (ha : 0 < a)
    {x p : MultiAgentSpace M d}
    (hobs : ∀ i : Fin M, ∀ j : Fin n_o, DifferentiableAt ℝ (obs j) (x i)) :
    HasGradientAt (fun y ↦ multiDronePenalizedHamiltonian C_v obs C_d ε a (y, p))
      (-∑ k : Fin (M * n_o + M * (M - 1) / 2),
          quadLogBarrierDeriv ε a (multiDroneConstraint obs C_d x k) •
            gradient (fun y ↦ multiDroneConstraint obs C_d y k) x) x := by
  have hh_diff : DifferentiableAt ℝ (multiDroneConstraint (M := M) obs C_d) x := by
    have hcoord : ∀ k : Fin (M * n_o + M * (M - 1) / 2),
        DifferentiableAt ℝ (fun y : MultiAgentSpace M d ↦ multiDroneConstraint obs C_d y k) x := by
      intro k
      rcases hk : finSumFinEquiv.symm k with k₁ | k₂
      · have heq : (fun y : MultiAgentSpace M d ↦ multiDroneConstraint obs C_d y k) =
            fun y ↦ obs (finProdFinEquiv.symm k₁).2 (y (finProdFinEquiv.symm k₁).1) :=
          funext fun y ↦ by
            simp only [multiDroneConstraint_apply, hk, Sum.elim_inl, multiDroneObstacleMap_apply]
        rw [heq]
        exact (hobs _ _).comp x
          (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin M ↦ EuclideanSpace ℝ (Fin d)) _).differentiableAt
      · have heq : (fun y : MultiAgentSpace M d ↦ multiDroneConstraint obs C_d y k) =
            fun y ↦ interDroneClearance C_d y k₂ :=
          funext fun y ↦ by simp only [multiDroneConstraint_apply, hk, Sum.elim_inr]
        rw [heq]
        exact ((contDiff_euclidean.mp (contDiff_interDroneClearance C_d)) k₂).differentiable
          (by simp) x
    exact (PiLp.continuousLinearEquiv 2 ℝ _).symm.differentiableAt.comp x
      (differentiableAt_pi.mpr hcoord)
  have hconst : DifferentiableAt ℝ
      (fun _ : MultiAgentSpace M d ↦ multiDroneHamiltonian C_v p) x :=
    differentiableAt_const _
  have hpen := hasGradientAt_penalizedHamiltonian_fst (H := fun w ↦ multiDroneHamiltonian C_v w.2)
    (h := multiDroneConstraint (M := M) obs C_d) (ε := ε) ha hconst hh_diff
  rwa [(hasGradientAt_const x (multiDroneHamiltonian C_v p)).gradient, zero_sub] at hpen

/-- Latent-augmented multi-drone penalized Hamiltonian combining `multiDronePenalizedHamiltonian`
with latent quadratic momentum `(1 / 2) * ‖p₂‖ ^ 2` on `WithLp 2 (MultiAgentSpace M d × E₂)`. -/
noncomputable def multiDroneLatentAugHamiltonian {M d n_o : ℕ} {E₂ : Type*} [Norm E₂]
    (C_v : ℝ) (obs : Fin n_o → EuclideanSpace ℝ (Fin d) → ℝ) (C_d ε a : ℝ)
    (z : WithLp 2 (MultiAgentSpace M d × E₂) × WithLp 2 (MultiAgentSpace M d × E₂)) : ℝ :=
  latentAugHamiltonian (multiDronePenalizedHamiltonian C_v obs C_d ε a) z

lemma multiDroneLatentAugHamiltonian_def {M d n_o : ℕ} {E₂ : Type*} [Norm E₂]
    (C_v : ℝ) (obs : Fin n_o → EuclideanSpace ℝ (Fin d) → ℝ) (C_d ε a : ℝ) :
    multiDroneLatentAugHamiltonian (M := M) (E₂ := E₂) C_v obs C_d ε a =
      latentAugHamiltonian (multiDronePenalizedHamiltonian C_v obs C_d ε a) := by rfl

@[simp, grind =] lemma multiDroneLatentAugHamiltonian_apply {M d n_o : ℕ} {E₂ : Type*} [Norm E₂]
    (C_v : ℝ) (obs : Fin n_o → EuclideanSpace ℝ (Fin d) → ℝ) (C_d ε a : ℝ)
    (z : WithLp 2 (MultiAgentSpace M d × E₂) × WithLp 2 (MultiAgentSpace M d × E₂)) :
    multiDroneLatentAugHamiltonian C_v obs C_d ε a z =
      latentAugHamiltonian (multiDronePenalizedHamiltonian C_v obs C_d ε a) z := by rfl

/-- Global `C¹` smoothness of `multiDroneLatentAugHamiltonian` for `0 < C_v`, `0 < a`, and
`C¹` obstacle functions `obs j`. -/
theorem contDiff_one_multiDroneLatentAugHamiltonian {M d n_o : ℕ} {E₂ : Type*}
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] {C_v : ℝ} (hC : 0 < C_v)
    {obs : Fin n_o → EuclideanSpace ℝ (Fin d) → ℝ}
    (hobs : ∀ j : Fin n_o, ContDiff ℝ 1 (obs j)) (C_d ε : ℝ) {a : ℝ} (ha : 0 < a) :
    ContDiff ℝ 1 (multiDroneLatentAugHamiltonian (M := M) (E₂ := E₂) C_v obs C_d ε a) :=
  contDiff_latentAugHamiltonian (contDiff_one_multiDronePenalizedHamiltonian hC hobs C_d ε ha)

/-- Exact zero-momentum trajectory lifting equivalence for the latent-augmented multi-drone
penalized Hamiltonian (`FiniteDimensional ℝ E₂`). -/
theorem isHamiltonianODECurveOn_multiDroneLatentZeroLift_iff {M d n_o : ℕ} {E₂ : Type*}
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂] (C_v : ℝ)
    (obs : Fin n_o → EuclideanSpace ℝ (Fin d) → ℝ) (C_d ε a : ℝ) (x₂ : E₂)
    (z₁ : ℝ → MultiAgentSpace M d × MultiAgentSpace M d) (I : Set ℝ) :
    IsHamiltonianODECurveOn (multiDroneLatentAugHamiltonian C_v obs C_d ε a)
        (fun s ↦ latentZeroLift x₂ (z₁ s)) I ↔
      IsHamiltonianODECurveOn (multiDronePenalizedHamiltonian C_v obs C_d ε a) z₁ I :=
  isHamiltonianODECurveOn_latentZeroLift_iff _ x₂ z₁ I

end MultiDronePenalizedHamiltonian

/-! ### 3. Multi-Case Augmented Lagrangian Training Loss -/

section MultiCaseAugLag

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {m : ℕ}

/-- Multi-case augmented Lagrangian training loss summing `sympAugLagLoss` across `K` initial/target
cases with shared symplectic map `φ` and per-case multipliers `(μ k, lam₁ k, lam₂ k)`. -/
noncomputable def sympMultiCaseAugLagLoss (H : E × E → ℝ) (h : E → EuclideanSpace ℝ (Fin m))
    (lam ρ₁ ρ₂ : ℝ) (φ : E × E → E × E) {K : ℕ} (y₀ q₀ u : Fin K → E) (T : ℝ)
    (x₀ xT : Fin K → E) {N : ℕ} (pts : Fin N → ℝ)
    (μ : Fin K → Fin N → EuclideanSpace ℝ (Fin m)) (lam₁ lam₂ : Fin K → E) : ℝ :=
  ∑ k : Fin K, sympAugLagLoss H h lam ρ₁ ρ₂ φ (y₀ k) (q₀ k) (u k) T (x₀ k) (xT k) pts
    (μ k) (lam₁ k) (lam₂ k)

lemma sympMultiCaseAugLagLoss_def (H : E × E → ℝ) (h : E → EuclideanSpace ℝ (Fin m))
    (lam ρ₁ ρ₂ : ℝ) (φ : E × E → E × E) {K : ℕ} (y₀ q₀ u : Fin K → E) (T : ℝ)
    (x₀ xT : Fin K → E) {N : ℕ} (pts : Fin N → ℝ)
    (μ : Fin K → Fin N → EuclideanSpace ℝ (Fin m)) (lam₁ lam₂ : Fin K → E) :
    sympMultiCaseAugLagLoss H h lam ρ₁ ρ₂ φ y₀ q₀ u T x₀ xT pts μ lam₁ lam₂ =
      ∑ k : Fin K, sympAugLagLoss H h lam ρ₁ ρ₂ φ (y₀ k) (q₀ k) (u k) T (x₀ k) (xT k) pts
        (μ k) (lam₁ k) (lam₂ k) := by rfl

@[simp, grind =] lemma sympMultiCaseAugLagLoss_apply (H : E × E → ℝ)
    (h : E → EuclideanSpace ℝ (Fin m)) (lam ρ₁ ρ₂ : ℝ) (φ : E × E → E × E)
    {K : ℕ} (y₀ q₀ u : Fin K → E) (T : ℝ) (x₀ xT : Fin K → E) {N : ℕ} (pts : Fin N → ℝ)
    (μ : Fin K → Fin N → EuclideanSpace ℝ (Fin m)) (lam₁ lam₂ : Fin K → E) :
    sympMultiCaseAugLagLoss H h lam ρ₁ ρ₂ φ y₀ q₀ u T x₀ xT pts μ lam₁ lam₂ =
      ∑ k : Fin K, sympAugLagLoss H h lam ρ₁ ρ₂ φ (y₀ k) (q₀ k) (u k) T (x₀ k) (xT k) pts
        (μ k) (lam₁ k) (lam₂ k) := by rfl

/-- Nonnegativity of `sympMultiCaseAugLagLoss` for `0 ≤ lam`, `0 < ρ₁`, and `0 < ρ₂`. -/
theorem sympMultiCaseAugLagLoss_nonneg {lam ρ₁ ρ₂ : ℝ} (hlam : 0 ≤ lam) (hρ₁ : 0 < ρ₁)
    (hρ₂ : 0 < ρ₂) (H : E × E → ℝ) (h : E → EuclideanSpace ℝ (Fin m)) (φ : E × E → E × E)
    {K : ℕ} (y₀ q₀ u : Fin K → E) (T : ℝ) (x₀ xT : Fin K → E) {N : ℕ} (pts : Fin N → ℝ)
    (μ : Fin K → Fin N → EuclideanSpace ℝ (Fin m)) (lam₁ lam₂ : Fin K → E) :
    0 ≤ sympMultiCaseAugLagLoss H h lam ρ₁ ρ₂ φ y₀ q₀ u T x₀ xT pts μ lam₁ lam₂ :=
  Finset.sum_nonneg fun _ _ ↦ sympAugLagLoss_nonneg hlam hρ₁ hρ₂ H h φ _ _ _ T _ _ pts _ _ _

/-- At zero Lagrange multipliers, `sympMultiCaseAugLagLoss` reduces to `sympMultiCaseLoss` plus
scaled quadratic endpoint and state-violation penalties across all `K` cases. -/
theorem sympMultiCaseAugLagLoss_zero_multipliers {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂)
    (H : E × E → ℝ) (h : E → EuclideanSpace ℝ (Fin m)) (lam : ℝ) (φ : E × E → E × E)
    {K : ℕ} (y₀ q₀ u : Fin K → E) (T : ℝ) (x₀ xT : Fin K → E) {N : ℕ} (pts : Fin N → ℝ) :
    sympMultiCaseAugLagLoss H h lam ρ₁ ρ₂ φ y₀ q₀ u T x₀ xT pts 0 0 0 =
      sympMultiCaseLoss H lam φ y₀ q₀ u T x₀ xT pts +
        (ρ₂ / 2) * ∑ k : Fin K, sympBdLoss φ (y₀ k) (q₀ k) (u k) T (x₀ k) (xT k) +
        (ρ₁ / 2) * ∑ k : Fin K, ∑ j : Fin N,
          ‖vecNegPart (h ((φ (y₀ k + pts j • u k, q₀ k)).1))‖ ^ 2 := by
  have hsum : ∀ k : Fin K,
      sympAugLagLoss H h lam ρ₁ ρ₂ φ (y₀ k) (q₀ k) (u k) T (x₀ k) (xT k) pts 0 0 0 =
        sympLoss H lam φ (y₀ k) (q₀ k) (u k) T (x₀ k) (xT k) pts +
          (ρ₂ / 2) * sympBdLoss φ (y₀ k) (q₀ k) (u k) T (x₀ k) (xT k) +
          (ρ₁ / 2) * ∑ j : Fin N,
            ‖vecNegPart (h ((φ (y₀ k + pts j • u k, q₀ k)).1))‖ ^ 2 := fun k ↦ by
    have hz := sympAugLagLoss_zero_multipliers hρ₁ hρ₂ H h lam φ (y₀ k) (q₀ k) (u k) T
      (x₀ k) (xT k) pts
    rw [hz, sympLoss_apply]
    ring
  simp only [sympMultiCaseAugLagLoss_apply, Pi.zero_apply, hsum, Finset.sum_add_distrib,
    sympMultiCaseLoss_apply, ← Finset.mul_sum]

end MultiCaseAugLag

/-! ### 4. Joint Intended-Domain Non-Vacuity Witness (4 Drones, 2 Capsule Obstacles in ℝ²) -/

section NonVacuityWitness

/-- **Joint intended-domain non-vacuity witness**: in `ℝ^2` with `M = 4` drones (`C_d = 1 / 2`,
speed bound `C_v = 25`), two horizontal capsule obstacles along `y = 0` (`x ∈ [-5 / 2, -3 / 2]`
and `x ∈ [3 / 2, 5 / 2]`, radius `C_o = 1 / 2`), and penalty `(ε = 1 / 2500, a = 1 / 250)`,
the four-corner configuration `test1InitPos` satisfies:
1. `ContDiff ℝ 1 (multiDronePenalizedHamiltonian 25 obs (1 / 2) (1 / 2500) (1 / 250))`,
2. strict obstacle and inter-drone feasibility
   (`∀ k, 0 < multiDroneConstraint obs (1 / 2) test1InitPos k`),
3. pairwise disjoint closed physical drone balls (`Metric.closedBall (test1InitPos i) (1 / 2)`)
   which are also disjoint from both `capsuleObstacle` regions, and
4. a genuine constrained trajectory from `test1InitPos` to `test1InitPos` under
   `IsConstrainedTrajectory` (stationary) together with the exact value of the penalized
   Hamiltonian at `(test1InitPos, 0)`. -/
theorem exists_joint_feasible_multiDrone_capsule_setup :
    let a₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-5 / 2, 0]
    let b₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-3 / 2, 0]
    let a₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 2, 0]
    let b₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![5 / 2, 0]
    let obs : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ :=
      ![capsuleClearance a₁ b₁ (1 / 2) (1 / 2), capsuleClearance a₂ b₂ (1 / 2) (1 / 2)]
    let h := multiDroneConstraint (M := 4) obs (1 / 2)
    let H := multiDronePenalizedHamiltonian (M := 4) 25 obs (1 / 2) (1 / 2500) (1 / 250)
    ContDiff ℝ 1 H ∧
      (∀ k, 0 < h test1InitPos k) ∧
      Pairwise (fun i j : Fin 4 ↦
        Disjoint (Metric.closedBall (test1InitPos i) (1 / 2))
          (Metric.closedBall (test1InitPos j) (1 / 2))) ∧
      (∀ i : Fin 4, Disjoint (Metric.closedBall (test1InitPos i) (1 / 2))
        (capsuleObstacle a₁ b₁ (1 / 2))) ∧
      (∀ i : Fin 4, Disjoint (Metric.closedBall (test1InitPos i) (1 / 2))
        (capsuleObstacle a₂ b₂ (1 / 2))) ∧
      IsConstrainedTrajectory (multiDroneAdmissibleVel 4 2 25) h 1 test1InitPos test1InitPos
        (fun _ ↦ test1InitPos) ∧
      H (test1InitPos, 0) =
        -(1 / 2500 : ℝ) * logPenaltyHD (1 / 250) (h test1InitPos) := by
  intro a₁ b₁ a₂ b₂ obs h H
  have hobs_c1 : ∀ j : Fin 2, ContDiff ℝ 1 (obs j) := fun j ↦ by
    fin_cases j <;> exact contDiff_one_capsuleClearance _ _ _ _
  have hc1 : ContDiff ℝ 1 H :=
    contDiff_one_multiDronePenalizedHamiltonian (by norm_num) hobs_c1 (1 / 2) (1 / 2500)
      (by norm_num)
  have hseg1 : ∀ i : Fin 4, ∀ y ∈ segment ℝ a₁ b₁, (4 : ℝ) ≤ ‖test1InitPos i - y‖ ^ 2 := by
    intro i y hy
    rw [segment_eq_image' ℝ a₁ b₁] at hy
    rcases hy with ⟨t, -, rfl⟩
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    have hy1 : (a₁ + t • (b₁ - a₁)) 1 = 0 := by simp [a₁, b₁]
    simp only [WithLp.ofLp_sub, Pi.sub_apply, hy1, Real.norm_eq_abs, sq_abs]
    fin_cases i <;> simp [test1InitPos_apply] <;> nlinarith
  have hseg2 : ∀ i : Fin 4, ∀ y ∈ segment ℝ a₂ b₂, (4 : ℝ) ≤ ‖test1InitPos i - y‖ ^ 2 := by
    intro i y hy
    rw [segment_eq_image' ℝ a₂ b₂] at hy
    rcases hy with ⟨t, -, rfl⟩
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    have hy1 : (a₂ + t • (b₂ - a₂)) 1 = 0 := by simp [a₂, b₂]
    simp only [WithLp.ofLp_sub, Pi.sub_apply, hy1, Real.norm_eq_abs, sq_abs]
    fin_cases i <;> simp [test1InitPos_apply] <;> nlinarith
  have hobs_pos : ∀ (i : Fin 4) (j : Fin 2), 0 < obs j (test1InitPos i) := by
    intro i j
    fin_cases j
    · change 0 < capsuleClearance a₁ b₁ (1 / 2) (1 / 2) (test1InitPos i)
      rw [capsuleClearance_apply, sub_pos, segmentDistSq_apply]
      have hmin : (4 : ℝ) ≤ sInf ((fun y ↦ ‖test1InitPos i - y‖ ^ 2) '' segment ℝ a₁ b₁) :=
        le_csInf (Set.Nonempty.image _ ⟨a₁, left_mem_segment ℝ a₁ b₁⟩)
          (by rintro _ ⟨y, hy, rfl⟩; exact hseg1 i y hy)
      linarith
    · change 0 < capsuleClearance a₂ b₂ (1 / 2) (1 / 2) (test1InitPos i)
      rw [capsuleClearance_apply, sub_pos, segmentDistSq_apply]
      have hmin : (4 : ℝ) ≤ sInf ((fun y ↦ ‖test1InitPos i - y‖ ^ 2) '' segment ℝ a₂ b₂) :=
        le_csInf (Set.Nonempty.image _ ⟨a₂, left_mem_segment ℝ a₂ b₂⟩)
          (by rintro _ ⟨y, hy, rfl⟩; exact hseg2 i y hy)
      linarith
  have hpair_sq : ∀ {i j : Fin 4}, i < j → (16 : ℝ) ≤ ‖test1InitPos i - test1InitPos j‖ ^ 2 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd hij (by decide)
      | (rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
         simp only [test1InitPos_apply, WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs, sq_abs]
         norm_num)
  have hpair_pos : ∀ k : Fin (4 * (4 - 1) / 2), 0 < interDroneClearance (1 / 2) test1InitPos k := by
    intro k
    rcases hp : (dronePairEquiv 4).symm k with ⟨⟨i, j⟩, hij⟩
    rw [interDroneClearance_apply, hp]
    dsimp only
    linarith [hpair_sq hij]
  have hh_pos : ∀ k, 0 < h test1InitPos k := by
    intro k
    rcases hk : finSumFinEquiv.symm k with k₁ | k₂
    · rw [show k = finSumFinEquiv (Sum.inl k₁) from (Equiv.symm_apply_eq _).mp hk]
      change 0 < multiDroneConstraint obs (1 / 2) test1InitPos (Fin.castAdd _ k₁)
      rw [multiDroneConstraint_castAdd, multiDroneObstacleMap_apply]
      exact hobs_pos _ _
    · rw [show k = finSumFinEquiv (Sum.inr k₂) from (Equiv.symm_apply_eq _).mp hk]
      change 0 < multiDroneConstraint obs (1 / 2) test1InitPos (Fin.natAdd _ k₂)
      rw [multiDroneConstraint_natAdd]
      exact hpair_pos k₂
  have hdisj_drones : Pairwise (fun i j : Fin 4 ↦
      Disjoint (Metric.closedBall (test1InitPos i) (1 / 2))
        (Metric.closedBall (test1InitPos j) (1 / 2))) :=
    pairwise_disjoint_closedBall_of_interDroneClearance_nonneg (by norm_num : (1 / 2 : ℝ) < 1)
      fun k ↦ by
        rcases hp : (dronePairEquiv 4).symm k with ⟨⟨i, j⟩, hij⟩
        rw [interDroneClearance_apply, hp]; dsimp only
        linarith [hpair_sq hij]
  have hdisj_c1 : ∀ i : Fin 4, Disjoint (Metric.closedBall (test1InitPos i) (1 / 2))
      (capsuleObstacle a₁ b₁ (1 / 2)) := fun i ↦ by
    rw [disjoint_iff_inter_eq_empty, eq_empty_iff_forall_notMem]
    rintro z ⟨hz_ball, hz_cap⟩
    rw [mem_capsuleObstacle_iff] at hz_cap
    rcases hz_cap with ⟨y, hy_seg, hzy⟩
    rw [Metric.mem_closedBall, dist_eq_norm] at hz_ball
    have hlb := hseg1 i y hy_seg
    have hdist_xy : ‖test1InitPos i - y‖ < 1 := by
      calc ‖test1InitPos i - y‖ = ‖(test1InitPos i - z) + (z - y)‖ := by abel_nf
        _ ≤ ‖test1InitPos i - z‖ + ‖z - y‖ := norm_add_le _ _
        _ = ‖z - test1InitPos i‖ + ‖z - y‖ := by rw [norm_sub_rev]
        _ < 1 / 2 + 1 / 2 := add_lt_add_of_le_of_lt hz_ball hzy
        _ = 1 := by norm_num
    nlinarith [norm_nonneg (test1InitPos i - y)]
  have hdisj_c2 : ∀ i : Fin 4, Disjoint (Metric.closedBall (test1InitPos i) (1 / 2))
      (capsuleObstacle a₂ b₂ (1 / 2)) := fun i ↦ by
    rw [disjoint_iff_inter_eq_empty, eq_empty_iff_forall_notMem]
    rintro z ⟨hz_ball, hz_cap⟩
    rw [mem_capsuleObstacle_iff] at hz_cap
    rcases hz_cap with ⟨y, hy_seg, hzy⟩
    rw [Metric.mem_closedBall, dist_eq_norm] at hz_ball
    have hlb := hseg2 i y hy_seg
    have hdist_xy : ‖test1InitPos i - y‖ < 1 := by
      calc ‖test1InitPos i - y‖ = ‖(test1InitPos i - z) + (z - y)‖ := by abel_nf
        _ ≤ ‖test1InitPos i - z‖ + ‖z - y‖ := norm_add_le _ _
        _ = ‖z - test1InitPos i‖ + ‖z - y‖ := by rw [norm_sub_rev]
        _ < 1 / 2 + 1 / 2 := add_lt_add_of_le_of_lt hz_ball hzy
        _ = 1 := by norm_num
    nlinarith [norm_nonneg (test1InitPos i - y)]
  have htraj : IsConstrainedTrajectory (multiDroneAdmissibleVel 4 2 25) h 1
      test1InitPos test1InitPos (fun _ ↦ test1InitPos) := by
    rw [isConstrainedTrajectory_iff]
    refine ⟨rfl, rfl, continuousOn_const, ?_, fun _ _ k ↦ (hh_pos k).le, fun _ _ ↦ ?_⟩
    · rw [show deriv (fun _ : ℝ ↦ test1InitPos) = fun _ ↦ 0 from funext fun _ ↦ deriv_const _ _]
      exact intervalIntegrable_const
    · refine ⟨differentiableAt_const _, ?_⟩
      rw [deriv_const, mem_multiDroneAdmissibleVel_iff]
      intro i
      simp [Metric.mem_closedBall]
  have hval : H (test1InitPos, 0) = -(1 / 2500 : ℝ) * logPenaltyHD (1 / 250) (h test1InitPos) := by
    simp only [H, h, multiDronePenalizedHamiltonian_apply, multiDroneHamiltonian_apply,
      PiLp.zero_apply,
      droneBallHamiltonian_of_le (show ‖(0 : EuclideanSpace ℝ (Fin 2))‖ ≤ 25 by simp),
      norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      Finset.sum_const_zero, zero_sub, neg_mul]
  exact ⟨hc1, hh_pos, hdisj_drones, hdisj_c1, hdisj_c2, htraj, hval⟩

end NonVacuityWitness

end Papers.arxiv_2201_05475
