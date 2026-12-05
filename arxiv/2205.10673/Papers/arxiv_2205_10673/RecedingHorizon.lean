module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A M Ishtiaque Mahbub, Viet-Anh Le, Andreas
   A. Malikopoulos, "A Safety-Prioritized Receding Horizon Control Framework for Platoon
   Formation in a Mixed Traffic Environment", arXiv:2205.10673 (v1),
   https://arxiv.org/abs/2205.10673. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2205_10673.PlatoonFeasibility
public import Papers.arxiv_2205_10673.Prediction

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Receding-Horizon Quadratic Program, Strict Convexity, and Unique Optimal Control

This module formalizes, under standard Lean axioms, the finite-horizon receding-horizon control
(RHC) optimization problem of `arXiv:2205.10673v1` for ego CAV platoon formation under CTH-RV
follower predictions and worst-case preceding-vehicle safety constraints.

## Main declarations

* **Receding-horizon tracking and control-effort objectives**:
  `rhcTrackingResidual`, `rhcTrackingResidual_eq_excessSpacing`, `rhcTrackingResidualAffine_eq`,
  `rhcTrackingCost`, `rhcTrackingCost_eq_sum_fin`, `rhcControlCost`, `rhcControlCost_eq_sum_Icc`,
  `rhcControlCost_eq_dotProduct`, `rhcCost`, `rhcCost_nonneg`, `rhcCost_eq_zero_iff`, and
  information-set observability (`rhcTrackingCost_congr_of_informationSet_eq`,
  `rhcCost_congr_of_informationSet_eq`).
* **Exact convex quadratic-program structure and terminal sensitivity**:
  `rhcTrackingJacobian`, `rhcZeroInputResidual`, `rhcHessian`, `rhcLinearTerm`, `rhcGradient`,
  `rhcTrackingResidual_vec_eq`, `rhcCost_eq_quadForm`, `rhcCost_expansion`, `isSymm_rhcHessian`,
  `isHermitian_rhcHessian`, `dotProduct_rhcHessian_mulVec_ge`, `posSemidef_rhcHessian`,
  `posDef_rhcHessian`, `continuous_rhcCost`, `convexOn_rhcCost`, `strictConvexOn_rhcCost`,
  `rhcPred_congr_of_prefix`, `rhcTrackingJacobian_apply_last`, and `rhcLinearTerm_last`.
* **Polyhedral feasible sets, variational inequality, and unique RHC feedback policy**:
  `rhcFeasibleSet`, `rhcFullFeasibleSet`, convexity/closedness/compactness of both feasible sets,
  `isMinOn_rhcCost_iff_variational_inequality`, `rhcCost_add_quad_le_of_isMinOn`,
  `existsUnique_rhcOptimal_on_compact_convex`, `existsUnique_rhcOptimalControlSeq`,
  `existsUnique_rhcFullOptimalControlSeq`, `rhcOptimalControlSeq`, `rhcOptimalFirstInput`,
  `rhcOptimalControlSeq_spec`, `rhcOptimalControlSeq_eq_of_isMinOn`,
  `rhcOptimalFirstInput_mem_Icc`, and information-set congruence.

## Source correspondence

* `main.tex`, and receding-horizon execution `main.tex:510-511`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_10673

open scoped Matrix

/-! ### 1. Receding-Horizon Tracking and Control-Effort Objectives -/

private lemma sum_Icc_one_eq_sum_fin {M : Type*} [AddCommMonoid M] (H : ℕ) (f : ℕ → M) :
    ∑ n ∈ Finset.Icc 1 H, f n = ∑ m : Fin H, f (m.1 + 1) := by
  refine (Finset.sum_bij (fun (m : Fin H) _ ↦ m.1 + 1)
    (fun m _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (fun _ _ _ _ h ↦ Fin.ext (by omega))
    (fun n hn ↦ ?_) (fun _ _ ↦ rfl)).symm
  obtain ⟨_, _⟩ := Finset.mem_Icc.mp hn
  exact ⟨⟨n - 1, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩

section Objectives
variable {H : ℕ} (N : ℕ) (ωe ωu τ lc s₀ vMin uMin : ℝ) (ρ pInit vInit : ℕ → ℝ)
  (γHat : ℕ → Fin 3 → ℝ)

/-- Horizon-step gap-tracking residual `e_{1,N}(k + n) - e_r(k + n)` at prediction step `n`. -/
noncomputable def rhcTrackingResidual (U₁ : Fin H → ℝ) (n : ℕ) : ℝ :=
  rhcLeaderFollowerGap N τ lc vMin uMin pInit vInit γHat U₁ n -
    rhcReferenceGap N τ lc s₀ vMin uMin ρ pInit vInit γHat U₁ n

theorem rhcTrackingResidual_def (U₁ : Fin H → ℝ) (n : ℕ) :
    rhcTrackingResidual N τ lc s₀ vMin uMin ρ pInit vInit γHat U₁ n =
      rhcLeaderFollowerGap N τ lc vMin uMin pInit vInit γHat U₁ n -
        rhcReferenceGap N τ lc s₀ vMin uMin ρ pInit vInit γHat U₁ n := by rfl

@[simp, grind =] theorem rhcTrackingResidual_apply (U₁ : Fin H → ℝ) (n : ℕ) :
    rhcTrackingResidual N τ lc s₀ vMin uMin ρ pInit vInit γHat U₁ n =
      rhcLeaderFollowerGap N τ lc vMin uMin pInit vInit γHat U₁ n -
        rhcReferenceGap N τ lc s₀ vMin uMin ρ pInit vInit γHat U₁ n := by rfl

/-- Equivalence between `rhcTrackingResidual` and `excessSpacing` along `rhcPredPos` and
`rhcPredVel`. -/
theorem rhcTrackingResidual_eq_excessSpacing (U₁ : Fin H → ℝ) (n : ℕ) :
    rhcTrackingResidual N τ lc s₀ vMin uMin ρ pInit vInit γHat U₁ n =
      excessSpacing N lc s₀ ρ (rhcPredPos τ lc vMin uMin pInit vInit γHat U₁)
        (rhcPredVel τ lc vMin uMin pInit vInit γHat U₁) n := by
  rw [rhcTrackingResidual_def, rhcLeaderFollowerGap_def, rhcReferenceGap_def, excessSpacing_def,
    Finset.sum_sub_distrib]

/-- Agreement of bundled `rhcTrackingResidualAffine` with `rhcTrackingResidual`. -/
theorem rhcTrackingResidualAffine_eq (n : ℕ) (U₁ : Fin H → ℝ) :
    rhcTrackingResidualAffine N τ lc s₀ vMin uMin ρ pInit vInit γHat n U₁ =
      rhcTrackingResidual N τ lc s₀ vMin uMin ρ pInit vInit γHat U₁ n := by
  rw [rhcTrackingResidualAffine_apply, rhcTrackingResidual_def]

/-- Quadratic gap-tracking objective
`J_1 = \frac{1}{2} \omega_e \sum_{n=1}^H (e_{1,N}(k + n) - e_r(k + n))^2`. -/
noncomputable def rhcTrackingCost (U₁ : Fin H → ℝ) : ℝ :=
  (1 / 2) * ωe * ∑ n ∈ Finset.Icc 1 H,
    (rhcTrackingResidual N τ lc s₀ vMin uMin ρ pInit vInit γHat U₁ n) ^ 2

theorem rhcTrackingCost_def (U₁ : Fin H → ℝ) :
    rhcTrackingCost N ωe τ lc s₀ vMin uMin ρ pInit vInit γHat U₁ =
      (1 / 2) * ωe * ∑ n ∈ Finset.Icc 1 H,
        (rhcTrackingResidual N τ lc s₀ vMin uMin ρ pInit vInit γHat U₁ n) ^ 2 := by rfl

/-- Indexing reformulation of `rhcTrackingCost` over `m : Fin H` via `n = m + 1`. -/
theorem rhcTrackingCost_eq_sum_fin (U₁ : Fin H → ℝ) :
    rhcTrackingCost N ωe τ lc s₀ vMin uMin ρ pInit vInit γHat U₁ =
      (1 / 2) * ωe * ∑ m : Fin H,
        (rhcTrackingResidual N τ lc s₀ vMin uMin ρ pInit vInit γHat U₁ (m.1 + 1)) ^ 2 := by
  rw [rhcTrackingCost_def, sum_Icc_one_eq_sum_fin]

/-- Quadratic ego control-effort objective
`J_2 = \frac{1}{2} \omega_u \sum_{m=0}^{H-1} U_1(m)^2`. -/
noncomputable def rhcControlCost (U₁ : Fin H → ℝ) : ℝ := (1 / 2) * ωu * ∑ m : Fin H, (U₁ m) ^ 2

theorem rhcControlCost_def (U₁ : Fin H → ℝ) :
    rhcControlCost ωu U₁ = (1 / 2) * ωu * ∑ m : Fin H, (U₁ m) ^ 2 := by rfl

/-- Indexing reformulation of `rhcControlCost` over `n \in \{1, \dots, H\}` via `zohControlAt`. -/
theorem rhcControlCost_eq_sum_Icc (U₁ : Fin H → ℝ) :
    rhcControlCost ωu U₁ =
      (1 / 2) * ωu * ∑ n ∈ Finset.Icc 1 H, (zohControlAt U₁ (n - 1)) ^ 2 := by
  rw [rhcControlCost_def, sum_Icc_one_eq_sum_fin]; congr 1
  exact Finset.sum_congr rfl fun m _ ↦ by rw [Nat.add_sub_cancel, zohControlAt_coe]

/-- Inner-product representation `J_2 = \frac{1}{2} \omega_u (U_1 \cdot U_1)` of
`rhcControlCost`. -/
theorem rhcControlCost_eq_dotProduct (U₁ : Fin H → ℝ) :
    rhcControlCost ωu U₁ = (1 / 2) * ωu * (U₁ ⬝ᵥ U₁) := by
  rw [rhcControlCost_def, dotProduct]; congr 1; exact Finset.sum_congr rfl fun m _ ↦ sq (U₁ m)

@[simp] theorem rhcControlCost_zero : rhcControlCost ωu (0 : Fin H → ℝ) = 0 := by
  simp [rhcControlCost_def]

/-- Combined receding-horizon objective `J_1 + J_2`. -/
noncomputable def rhcCost (U₁ : Fin H → ℝ) : ℝ :=
  rhcTrackingCost N ωe τ lc s₀ vMin uMin ρ pInit vInit γHat U₁ + rhcControlCost ωu U₁

theorem rhcCost_def (U₁ : Fin H → ℝ) :
    rhcCost N ωe ωu τ lc s₀ vMin uMin ρ pInit vInit γHat U₁ =
      rhcTrackingCost N ωe τ lc s₀ vMin uMin ρ pInit vInit γHat U₁ +
        rhcControlCost ωu U₁ := by rfl

@[simp, grind =] theorem rhcCost_apply (U₁ : Fin H → ℝ) :
    rhcCost N ωe ωu τ lc s₀ vMin uMin ρ pInit vInit γHat U₁ =
      rhcTrackingCost N ωe τ lc s₀ vMin uMin ρ pInit vInit γHat U₁ +
        rhcControlCost ωu U₁ := by rfl
end Objectives

private lemma rhcTrackingResidual_congr_of_informationSet_eq {T : Type*} {H N : ℕ}
    {p₁ v₁ p₂ v₂ : ℕ → T → ℝ} {t : T} (τ lc s₀ vMin uMin : ℝ) (ρ : ℕ → ℝ)
    (γHat : ℕ → Fin 3 → ℝ) (U₁ : Fin H → ℝ)
    (hI : informationSet N p₁ v₁ t = informationSet N p₂ v₂ t) (n : ℕ) :
    rhcTrackingResidual N τ lc s₀ vMin uMin ρ (fun j ↦ p₁ j t) (fun j ↦ v₁ j t) γHat U₁ n =
      rhcTrackingResidual N τ lc s₀ vMin uMin ρ (fun j ↦ p₂ j t) (fun j ↦ v₂ j t) γHat U₁ n := by
  rw [rhcTrackingResidual_eq_excessSpacing, rhcTrackingResidual_eq_excessSpacing,
    excessSpacing_def, excessSpacing_def]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hiN := (mem_hdvSet.mp hi).2
  have hc := rhcPred_congr_of_informationSet_eq τ lc vMin uMin γHat U₁ hI n
    (mem_vehicleSet.mpr hiN)
  have hp := rhcPred_congr_of_informationSet_eq τ lc vMin uMin γHat U₁ hI n
    (mem_vehicleSet.mpr (by omega : i - 1 ≤ N))
  simp only [headway_apply, vehicleSafeGap_apply, hc.1, hc.2.1, hp.1]

/-- Nonnegativity of `rhcTrackingCost` for nonnegative tracking weights `0 \le \omega_e`. -/
theorem rhcTrackingCost_nonneg {H : ℕ} (N : ℕ) {ωe : ℝ} (hωe : 0 ≤ ωe)
    (τ lc s₀ vMin uMin : ℝ) (ρ pInit vInit : ℕ → ℝ) (γHat : ℕ → Fin 3 → ℝ) (U₁ : Fin H → ℝ) :
    0 ≤ rhcTrackingCost N ωe τ lc s₀ vMin uMin ρ pInit vInit γHat U₁ := by
  rw [rhcTrackingCost_def]
  exact mul_nonneg (mul_nonneg (by norm_num) hωe) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Zero-delay observability of `rhcTrackingCost` from `informationSet N p v t`. -/
theorem rhcTrackingCost_congr_of_informationSet_eq {T : Type*} {H N : ℕ}
    {p₁ v₁ p₂ v₂ : ℕ → T → ℝ} {t : T} (ωe τ lc s₀ vMin uMin : ℝ) (ρ : ℕ → ℝ)
    (γHat : ℕ → Fin 3 → ℝ) (U₁ : Fin H → ℝ)
    (hI : informationSet N p₁ v₁ t = informationSet N p₂ v₂ t) :
    rhcTrackingCost N ωe τ lc s₀ vMin uMin ρ (fun j ↦ p₁ j t) (fun j ↦ v₁ j t) γHat U₁ =
      rhcTrackingCost N ωe τ lc s₀ vMin uMin ρ (fun j ↦ p₂ j t) (fun j ↦ v₂ j t) γHat U₁ := by
  rw [rhcTrackingCost_def, rhcTrackingCost_def]; congr 1
  exact Finset.sum_congr rfl fun n _ ↦ by
    rw [rhcTrackingResidual_congr_of_informationSet_eq τ lc s₀ vMin uMin ρ γHat U₁ hI n]

/-- Nonnegativity of `rhcControlCost` for nonnegative control weights `0 \le \omega_u`. -/
theorem rhcControlCost_nonneg {H : ℕ} {ωu : ℝ} (hωu : 0 ≤ ωu) (U₁ : Fin H → ℝ) :
    0 ≤ rhcControlCost ωu U₁ := by
  rw [rhcControlCost_def]
  exact mul_nonneg (mul_nonneg (by norm_num) hωu) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- For `0 < \omega_u`, `rhcControlCost` vanishes iff the horizon control vector `U₁` is zero. -/
theorem rhcControlCost_eq_zero_iff {H : ℕ} {ωu : ℝ} (hωu : 0 < ωu) (U₁ : Fin H → ℝ) :
    rhcControlCost ωu U₁ = 0 ↔ U₁ = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rhcControlCost_zero ωu⟩
  rw [rhcControlCost_def, mul_eq_zero] at h
  have hsum := h.resolve_left (mul_pos (by norm_num) hωu).ne'
  ext m
  exact sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (U₁ j)).mp hsum m (Finset.mem_univ m))

/-- Nonnegativity of `rhcCost` when `0 \le \omega_e` and `0 \le \omega_u`. -/
theorem rhcCost_nonneg {H : ℕ} (N : ℕ) {ωe ωu : ℝ} (hωe : 0 ≤ ωe) (hωu : 0 ≤ ωu)
    (τ lc s₀ vMin uMin : ℝ) (ρ pInit vInit : ℕ → ℝ) (γHat : ℕ → Fin 3 → ℝ) (U₁ : Fin H → ℝ) :
    0 ≤ rhcCost N ωe ωu τ lc s₀ vMin uMin ρ pInit vInit γHat U₁ :=
  add_nonneg (rhcTrackingCost_nonneg N hωe τ lc s₀ vMin uMin ρ pInit vInit γHat U₁)
    (rhcControlCost_nonneg hωu U₁)

/-- For `0 < \omega_e` and `0 < \omega_u`, `rhcCost` vanishes iff `U₁ = 0` and all zero-input
tracking residuals across `1, \dots, H` vanish. -/
theorem rhcCost_eq_zero_iff {H N : ℕ} {ωe ωu : ℝ} (hωe : 0 < ωe) (hωu : 0 < ωu)
    (τ lc s₀ vMin uMin : ℝ) (ρ pInit vInit : ℕ → ℝ) (γHat : ℕ → Fin 3 → ℝ) (U₁ : Fin H → ℝ) :
    rhcCost N ωe ωu τ lc s₀ vMin uMin ρ pInit vInit γHat U₁ = 0 ↔
      U₁ = 0 ∧ ∀ n ∈ Finset.Icc 1 H,
        rhcTrackingResidual (H := H) N τ lc s₀ vMin uMin ρ pInit vInit γHat 0 n = 0 := by
  rw [rhcCost_def]
  have h1 := rhcTrackingCost_nonneg N hωe.le τ lc s₀ vMin uMin ρ pInit vInit γHat U₁
  have h2 := rhcControlCost_nonneg hωu.le U₁
  constructor
  · intro h0
    have hU0 := (rhcControlCost_eq_zero_iff hωu U₁).mp (by linarith)
    have ht0 : rhcTrackingCost (H := H) N ωe τ lc s₀ vMin uMin ρ pInit vInit γHat 0 = 0 := by
      subst hU0; linarith
    rw [rhcTrackingCost_def, mul_eq_zero] at ht0
    have hsum := ht0.resolve_left (mul_pos (by norm_num) hωe).ne'
    exact ⟨hU0, fun n hn ↦ sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum n hn)⟩
  · rintro ⟨rfl, hres⟩
    rw [rhcControlCost_zero, add_zero, rhcTrackingCost_def,
      Finset.sum_eq_zero fun n hn ↦ by rw [hres n hn, sq, zero_mul], mul_zero]

/-- Zero-delay observability of `rhcCost` from `informationSet N p v t`. -/
theorem rhcCost_congr_of_informationSet_eq {T : Type*} {H N : ℕ} {p₁ v₁ p₂ v₂ : ℕ → T → ℝ}
    {t : T} (ωe ωu τ lc s₀ vMin uMin : ℝ) (ρ : ℕ → ℝ) (γHat : ℕ → Fin 3 → ℝ) (U₁ : Fin H → ℝ)
    (hI : informationSet N p₁ v₁ t = informationSet N p₂ v₂ t) :
    rhcCost N ωe ωu τ lc s₀ vMin uMin ρ (fun j ↦ p₁ j t) (fun j ↦ v₁ j t) γHat U₁ =
      rhcCost N ωe ωu τ lc s₀ vMin uMin ρ (fun j ↦ p₂ j t) (fun j ↦ v₂ j t) γHat U₁ := by
  rw [rhcCost_def, rhcCost_def,
    rhcTrackingCost_congr_of_informationSet_eq ωe τ lc s₀ vMin uMin ρ γHat U₁ hI]

/-! ### 2. Exact Convex QP Representation, `PosDef` Hessian, and Terminal Sensitivity -/

private lemma affineMap_eval_eq_zero_add_linear {H : ℕ} (f : (Fin H → ℝ) →ᵃ[ℝ] ℝ)
    (U₁ : Fin H → ℝ) : f U₁ = f 0 + f.linear U₁ := by
  simpa only [vadd_eq_add, add_zero, add_comm] using f.map_vadd (0 : Fin H → ℝ) U₁

private lemma dotProduct_transpose_mul_self_mulVec {H : ℕ} (G : Matrix (Fin H) (Fin H) ℝ)
    (x : Fin H → ℝ) : x ⬝ᵥ ((Gᵀ * G) *ᵥ x) = (G *ᵥ x) ⬝ᵥ (G *ᵥ x) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

private lemma dotProduct_self_pos_of_ne_zero {H : ℕ} {d : Fin H → ℝ} (hd : d ≠ 0) :
    0 < d ⬝ᵥ d := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hd
  exact (mul_self_pos.mpr hi).trans_le
    (Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (d j)) (Finset.mem_univ i))

section QuadraticProgram
variable {H : ℕ} (N : ℕ) (ωe ωu τ lc s₀ vMin uMin : ℝ) (ρ pInit vInit : ℕ → ℝ)
  (γHat : ℕ → Fin 3 → ℝ)

/-- Sensitivity matrix `G \in \mathbb{R}^{H \times H}` of horizon gap-tracking residuals with
respect to the ego control sequence `U₁`. -/
noncomputable def rhcTrackingJacobian : Matrix (Fin H) (Fin H) ℝ :=
  Matrix.of fun m j ↦
    (rhcTrackingResidualAffine (H := H) N τ lc s₀ vMin uMin ρ pInit vInit γHat (m.1 + 1)).linear
      (Pi.single j 1)

theorem rhcTrackingJacobian_def :
    rhcTrackingJacobian (H := H) N τ lc s₀ vMin uMin ρ pInit vInit γHat =
      Matrix.of fun m j ↦
        (rhcTrackingResidualAffine (H := H) N τ lc s₀ vMin uMin ρ pInit vInit γHat
          (m.1 + 1)).linear (Pi.single j 1) := by rfl

@[simp, grind =] theorem rhcTrackingJacobian_apply (m j : Fin H) :
    rhcTrackingJacobian (H := H) N τ lc s₀ vMin uMin ρ pInit vInit γHat m j =
      (rhcTrackingResidualAffine (H := H) N τ lc s₀ vMin uMin ρ pInit vInit γHat
        (m.1 + 1)).linear (Pi.single j 1) := by rfl

/-- Zero-input horizon tracking residual vector `r_0 \in \mathbb{R}^H` evaluated at `U₁ = 0`. -/
noncomputable def rhcZeroInputResidual : Fin H → ℝ :=
  fun m ↦ rhcTrackingResidual (H := H) N τ lc s₀ vMin uMin ρ pInit vInit γHat 0 (m.1 + 1)

theorem rhcZeroInputResidual_def :
    rhcZeroInputResidual (H := H) N τ lc s₀ vMin uMin ρ pInit vInit γHat =
      fun m ↦ rhcTrackingResidual (H := H) N τ lc s₀ vMin uMin ρ pInit vInit γHat 0 (m.1 + 1) := by
  rfl

@[simp, grind =] theorem rhcZeroInputResidual_apply (m : Fin H) :
    rhcZeroInputResidual (H := H) N τ lc s₀ vMin uMin ρ pInit vInit γHat m =
      rhcTrackingResidual (H := H) N τ lc s₀ vMin uMin ρ pInit vInit γHat 0 (m.1 + 1) := by rfl

/-- Quadratic-program Hessian matrix `Q = \omega_u I + \omega_e G^T G \in \mathbb{R}^{H \times H}`
of the receding-horizon cost `rhcCost`. -/
noncomputable def rhcHessian : Matrix (Fin H) (Fin H) ℝ :=
  ωu • (1 : Matrix (Fin H) (Fin H) ℝ) +
    ωe • ((rhcTrackingJacobian (H := H) N τ lc s₀ vMin uMin ρ pInit vInit γHat)ᵀ *
      rhcTrackingJacobian (H := H) N τ lc s₀ vMin uMin ρ pInit vInit γHat)

theorem rhcHessian_def :
    rhcHessian (H := H) N ωe ωu τ lc s₀ vMin uMin ρ pInit vInit γHat =
      ωu • (1 : Matrix (Fin H) (Fin H) ℝ) +
        ωe • ((rhcTrackingJacobian (H := H) N τ lc s₀ vMin uMin ρ pInit vInit γHat)ᵀ *
          rhcTrackingJacobian (H := H) N τ lc s₀ vMin uMin ρ pInit vInit γHat) := by rfl

/-- Linear cost vector `q = \omega_e G^T r_0 \in \mathbb{R}^H` of the receding-horizon QP. -/
noncomputable def rhcLinearTerm : Fin H → ℝ :=
  ωe • ((rhcTrackingJacobian (H := H) N τ lc s₀ vMin uMin ρ pInit vInit γHat)ᵀ *ᵥ
    rhcZeroInputResidual (H := H) N τ lc s₀ vMin uMin ρ pInit vInit γHat)

theorem rhcLinearTerm_def :
    rhcLinearTerm (H := H) N ωe τ lc s₀ vMin uMin ρ pInit vInit γHat =
      ωe • ((rhcTrackingJacobian (H := H) N τ lc s₀ vMin uMin ρ pInit vInit γHat)ᵀ *ᵥ
        rhcZeroInputResidual (H := H) N τ lc s₀ vMin uMin ρ pInit vInit γHat) := by rfl

/-- Gradient `Q U_1 + q \in \mathbb{R}^H` of `rhcCost` at `U₁`. -/
noncomputable def rhcGradient (U₁ : Fin H → ℝ) : Fin H → ℝ :=
  rhcHessian N ωe ωu τ lc s₀ vMin uMin ρ pInit vInit γHat *ᵥ U₁ +
    rhcLinearTerm N ωe τ lc s₀ vMin uMin ρ pInit vInit γHat

theorem rhcGradient_def (U₁ : Fin H → ℝ) :
    rhcGradient N ωe ωu τ lc s₀ vMin uMin ρ pInit vInit γHat U₁ =
      rhcHessian N ωe ωu τ lc s₀ vMin uMin ρ pInit vInit γHat *ᵥ U₁ +
        rhcLinearTerm N ωe τ lc s₀ vMin uMin ρ pInit vInit γHat := by rfl

@[simp, grind =] theorem rhcGradient_apply (U₁ : Fin H → ℝ) :
    rhcGradient N ωe ωu τ lc s₀ vMin uMin ρ pInit vInit γHat U₁ =
      rhcHessian N ωe ωu τ lc s₀ vMin uMin ρ pInit vInit γHat *ᵥ U₁ +
        rhcLinearTerm N ωe τ lc s₀ vMin uMin ρ pInit vInit γHat := by rfl

/-- Exact affine decomposition `r(U_1) = r_0 + G U_1` of the stacked horizon tracking residual. -/
theorem rhcTrackingResidual_vec_eq (U₁ : Fin H → ℝ) :
    (fun m : Fin H ↦ rhcTrackingResidual N τ lc s₀ vMin uMin ρ pInit vInit γHat U₁ (m.1 + 1)) =
      rhcZeroInputResidual N τ lc s₀ vMin uMin ρ pInit vInit γHat +
        rhcTrackingJacobian N τ lc s₀ vMin uMin ρ pInit vInit γHat *ᵥ U₁ := by
  ext m
  let f := rhcTrackingResidualAffine (H := H) N τ lc s₀ vMin uMin ρ pInit vInit γHat (m.1 + 1)
  have hU : U₁ = ∑ j : Fin H, U₁ j • Pi.single j (1 : ℝ) := by ext k; simp [Pi.single_apply]
  have hlin : f.linear U₁ =
      (rhcTrackingJacobian N τ lc s₀ vMin uMin ρ pInit vInit γHat *ᵥ U₁) m := by
    conv_lhs => rw [hU]
    rw [map_sum, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [map_smul, smul_eq_mul, rhcTrackingJacobian_apply, mul_comm]
  rw [Pi.add_apply, rhcZeroInputResidual_apply, ← rhcTrackingResidualAffine_eq,
    ← rhcTrackingResidualAffine_eq, affineMap_eval_eq_zero_add_linear f U₁, hlin]

private lemma dotProduct_rhcHessian_mulVec_eq (x : Fin H → ℝ) :
    x ⬝ᵥ (rhcHessian N ωe ωu τ lc s₀ vMin uMin ρ pInit vInit γHat *ᵥ x) =
      ωu * (x ⬝ᵥ x) + ωe * ((rhcTrackingJacobian N τ lc s₀ vMin uMin ρ pInit vInit γHat *ᵥ x) ⬝ᵥ
        (rhcTrackingJacobian N τ lc s₀ vMin uMin ρ pInit vInit γHat *ᵥ x)) := by
  rw [rhcHessian_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul,
    smul_eq_mul, dotProduct_transpose_mul_self_mulVec]

/-- Exact quadratic-program normal form `J(U_1) = \frac{1}{2} U_1^T Q U_1 + q^T U_1 + J(0)`. -/
theorem rhcCost_eq_quadForm (U₁ : Fin H → ℝ) :
    rhcCost N ωe ωu τ lc s₀ vMin uMin ρ pInit vInit γHat U₁ =
      (1 / 2) * (U₁ ⬝ᵥ (rhcHessian N ωe ωu τ lc s₀ vMin uMin ρ pInit vInit γHat *ᵥ U₁)) +
        rhcLinearTerm N ωe τ lc s₀ vMin uMin ρ pInit vInit γHat ⬝ᵥ U₁ +
        rhcCost (H := H) N ωe ωu τ lc s₀ vMin uMin ρ pInit vInit γHat 0 := by
  let r₀ := rhcZeroInputResidual (H := H) N τ lc s₀ vMin uMin ρ pInit vInit γHat
  let G := rhcTrackingJacobian (H := H) N τ lc s₀ vMin uMin ρ pInit vInit γHat
  have hsum_sq (v : Fin H → ℝ) : ∑ m : Fin H, (v m) ^ 2 = v ⬝ᵥ v :=
    Finset.sum_congr rfl fun m _ ↦ sq (v m)
  have htU : rhcTrackingCost N ωe τ lc s₀ vMin uMin ρ pInit vInit γHat U₁ =
      (1 / 2) * ωe * ((r₀ + G *ᵥ U₁) ⬝ᵥ (r₀ + G *ᵥ U₁)) := by
    rw [rhcTrackingCost_eq_sum_fin]
    have hvec := rhcTrackingResidual_vec_eq N τ lc s₀ vMin uMin ρ pInit vInit γHat U₁
    conv_lhs => rhs; arg 2; ext m; rw [congr_fun hvec m]
    rw [hsum_sq]
  have ht0 : rhcTrackingCost (H := H) N ωe τ lc s₀ vMin uMin ρ pInit vInit γHat 0 =
      (1 / 2) * ωe * (r₀ ⬝ᵥ r₀) := by
    rw [rhcTrackingCost_eq_sum_fin]; congr 1; exact hsum_sq r₀
  have hlin : rhcLinearTerm N ωe τ lc s₀ vMin uMin ρ pInit vInit γHat ⬝ᵥ U₁ =
      ωe * (r₀ ⬝ᵥ (G *ᵥ U₁)) := by
    rw [rhcLinearTerm_def, smul_dotProduct, smul_eq_mul, dotProduct_comm _ U₁,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  rw [rhcCost_def, rhcCost_def, rhcControlCost_zero, add_zero, htU, ht0,
    rhcControlCost_eq_dotProduct, dotProduct_rhcHessian_mulVec_eq, hlin,
    add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm (G *ᵥ U₁) r₀]
  ring

/-- Symmetry (`Matrix.IsSymm`) of the receding-horizon Hessian `rhcHessian`. -/
theorem isSymm_rhcHessian :
    (rhcHessian (H := H) N ωe ωu τ lc s₀ vMin uMin ρ pInit vInit γHat).IsSymm := by
  rw [Matrix.IsSymm, rhcHessian_def, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_one, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Hermitian symmetry (`Matrix.IsHermitian`) of `rhcHessian` over `\mathbb{R}`. -/
theorem isHermitian_rhcHessian :
    (rhcHessian (H := H) N ωe ωu τ lc s₀ vMin uMin ρ pInit vInit γHat).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact isSymm_rhcHessian N ωe ωu τ lc s₀ vMin uMin ρ pInit vInit γHat

/-- Exact second-order Taylor expansion of `rhcCost` around any control sequence `U₀`. -/
theorem rhcCost_expansion (U₀ U : Fin H → ℝ) :
    rhcCost N ωe ωu τ lc s₀ vMin uMin ρ pInit vInit γHat U =
      rhcCost N ωe ωu τ lc s₀ vMin uMin ρ pInit vInit γHat U₀ +
        rhcGradient N ωe ωu τ lc s₀ vMin uMin ρ pInit vInit γHat U₀ ⬝ᵥ (U - U₀) +
        (1 / 2) * ((U - U₀) ⬝ᵥ
          (rhcHessian N ωe ωu τ lc s₀ vMin uMin ρ pInit vInit γHat *ᵥ (U - U₀))) := by
  have hQ := rhcCost_eq_quadForm N ωe ωu τ lc s₀ vMin uMin ρ pInit vInit γHat (U₀ + (U - U₀))
  have hQ0 := rhcCost_eq_quadForm N ωe ωu τ lc s₀ vMin uMin ρ pInit vInit γHat U₀
  have hU : U = U₀ + (U - U₀) := (add_sub_cancel U₀ U).symm
  conv_lhs => rw [hU]
  rw [hQ, hQ0, rhcGradient_def]
  set Q := rhcHessian (H := H) N ωe ωu τ lc s₀ vMin uMin ρ pInit vInit γHat
  set d := U - U₀
  have hQt : Qᵀ = Q := isSymm_rhcHessian N ωe ωu τ lc s₀ vMin uMin ρ pInit vInit γHat
  have hsymm : U₀ ⬝ᵥ (Q *ᵥ d) = (Q *ᵥ U₀) ⬝ᵥ d := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hQt]
  rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
    dotProduct_comm d (Q *ᵥ U₀), hsymm, dotProduct_add, add_dotProduct]
  ring

private lemma continuous_sum_finset {ι X : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Continuity of `rhcCost` on `\mathbb{R}^H`. -/
theorem continuous_rhcCost :
    Continuous (rhcCost (H := H) N ωe ωu τ lc s₀ vMin uMin ρ pInit vInit γHat) := by
  have hres (n : ℕ) : Continuous
      (fun U₁ : Fin H → ℝ ↦ rhcTrackingResidual N τ lc s₀ vMin uMin ρ pInit vInit γHat U₁ n) := by
    have hfn : (fun U₁ : Fin H → ℝ ↦
        rhcTrackingResidual N τ lc s₀ vMin uMin ρ pInit vInit γHat U₁ n) =
      rhcTrackingResidualAffine N τ lc s₀ vMin uMin ρ pInit vInit γHat n :=
      funext fun U₁ ↦
        (rhcTrackingResidualAffine_eq N τ lc s₀ vMin uMin ρ pInit vInit γHat n U₁).symm
    rw [hfn]; exact continuous_of_affineMap_pi _
  have ht : Continuous
      (rhcTrackingCost (H := H) N ωe τ lc s₀ vMin uMin ρ pInit vInit γHat) := by
    rw [funext (rhcTrackingCost_def N ωe τ lc s₀ vMin uMin ρ pInit vInit γHat)]
    exact continuous_const.mul (continuous_sum_finset _ fun n _ ↦ (hres n).pow 2)
  have hc : Continuous (rhcControlCost (H := H) ωu) := by
    rw [funext (rhcControlCost_def ωu)]
    exact continuous_const.mul (continuous_sum_finset _ fun m _ ↦ (continuous_apply m).pow 2)
  rw [funext (rhcCost_def N ωe ωu τ lc s₀ vMin uMin ρ pInit vInit γHat)]
  exact ht.add hc

private lemma rhcCost_convex_comb_sub (x y : Fin H → ℝ) {a b : ℝ} (hab : a + b = 1) :
    a * rhcCost N ωe ωu τ lc s₀ vMin uMin ρ pInit vInit γHat x +
        b * rhcCost N ωe ωu τ lc s₀ vMin uMin ρ pInit vInit γHat y -
        rhcCost N ωe ωu τ lc s₀ vMin uMin ρ pInit vInit γHat (a • x + b • y) =
      (1 / 2) * a * b * ((x - y) ⬝ᵥ
        (rhcHessian N ωe ωu τ lc s₀ vMin uMin ρ pInit vInit γHat *ᵥ (x - y))) := by
  set z := a • x + b • y
  set d := x - y
  have hxz : x - z = b • d := by
    ext i; simp only [z, d, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (x i) * hab.symm
  have hyz : y - z = (-a) • d := by
    ext i; simp only [z, d, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (y i) * hab.symm
  have hx := rhcCost_expansion N ωe ωu τ lc s₀ vMin uMin ρ pInit vInit γHat z x
  have hy := rhcCost_expansion N ωe ωu τ lc s₀ vMin uMin ρ pInit vInit γHat z y
  rw [hxz, dotProduct_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul] at hx
  rw [hyz, dotProduct_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul] at hy
  rw [hx, hy]
  linear_combination (rhcCost N ωe ωu τ lc s₀ vMin uMin ρ pInit vInit γHat z +
    (1 / 2) * a * b * (d ⬝ᵥ
      (rhcHessian N ωe ωu τ lc s₀ vMin uMin ρ pInit vInit γHat *ᵥ d))) * hab
end QuadraticProgram

/-- Coercivity lower bound `\omega_u (d \cdot d) \le d^T Q d` when `0 \le \omega_e`. -/
theorem dotProduct_rhcHessian_mulVec_ge {H : ℕ} (N : ℕ) {ωe : ℝ} (hωe : 0 ≤ ωe)
    (ωu τ lc s₀ vMin uMin : ℝ) (ρ pInit vInit : ℕ → ℝ) (γHat : ℕ → Fin 3 → ℝ) (d : Fin H → ℝ) :
    ωu * (d ⬝ᵥ d) ≤ d ⬝ᵥ (rhcHessian N ωe ωu τ lc s₀ vMin uMin ρ pInit vInit γHat *ᵥ d) := by
  rw [dotProduct_rhcHessian_mulVec_eq]
  have hsq : 0 ≤ (rhcTrackingJacobian N τ lc s₀ vMin uMin ρ pInit vInit γHat *ᵥ d) ⬝ᵥ
      (rhcTrackingJacobian N τ lc s₀ vMin uMin ρ pInit vInit γHat *ᵥ d) :=
    Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  linarith [mul_nonneg hωe hsq]

/-- Positive semidefiniteness of `rhcHessian` when `0 \le \omega_e` and `0 \le \omega_u`. -/
theorem posSemidef_rhcHessian {H : ℕ} (N : ℕ) {ωe ωu : ℝ} (hωe : 0 ≤ ωe) (hωu : 0 ≤ ωu)
    (τ lc s₀ vMin uMin : ℝ) (ρ pInit vInit : ℕ → ℝ) (γHat : ℕ → Fin 3 → ℝ) :
    (rhcHessian (H := H) N ωe ωu τ lc s₀ vMin uMin ρ pInit vInit γHat).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_rhcHessian N ωe ωu τ lc s₀ vMin uMin ρ pInit vInit γHat, fun x ↦ ?_⟩
  simp only [star_trivial]
  have hx : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)
  linarith [dotProduct_rhcHessian_mulVec_ge N hωe ωu τ lc s₀ vMin uMin ρ pInit vInit γHat x,
    mul_nonneg hωu hx]

/-- Strict positive definiteness of `rhcHessian` when `0 \le \omega_e` and `0 < \omega_u`. -/
theorem posDef_rhcHessian {H : ℕ} (N : ℕ) {ωe ωu : ℝ} (hωe : 0 ≤ ωe) (hωu : 0 < ωu)
    (τ lc s₀ vMin uMin : ℝ) (ρ pInit vInit : ℕ → ℝ) (γHat : ℕ → Fin 3 → ℝ) :
    (rhcHessian (H := H) N ωe ωu τ lc s₀ vMin uMin ρ pInit vInit γHat).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_rhcHessian N ωe ωu τ lc s₀ vMin uMin ρ pInit vInit γHat, fun x hx ↦ ?_⟩
  simp only [star_trivial]
  linarith [dotProduct_rhcHessian_mulVec_ge N hωe ωu τ lc s₀ vMin uMin ρ pInit vInit γHat x,
    mul_pos hωu (dotProduct_self_pos_of_ne_zero hx)]

/-- Global convexity of `rhcCost` on `\mathbb{R}^H` when `0 \le \omega_e` and `0 \le \omega_u`. -/
theorem convexOn_rhcCost {H : ℕ} (N : ℕ) {ωe ωu : ℝ} (hωe : 0 ≤ ωe) (hωu : 0 ≤ ωu)
    (τ lc s₀ vMin uMin : ℝ) (ρ pInit vInit : ℕ → ℝ) (γHat : ℕ → Fin 3 → ℝ) :
    ConvexOn ℝ Set.univ (rhcCost (H := H) N ωe ωu τ lc s₀ vMin uMin ρ pInit vInit γHat) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hid := rhcCost_convex_comb_sub N ωe ωu τ lc s₀ vMin uMin ρ pInit vInit γHat x y hab
  have hq : 0 ≤ (x - y) ⬝ᵥ
      (rhcHessian N ωe ωu τ lc s₀ vMin uMin ρ pInit vInit γHat *ᵥ (x - y)) := by
    have hd : 0 ≤ (x - y) ⬝ᵥ (x - y) := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    linarith [dotProduct_rhcHessian_mulVec_ge N hωe ωu τ lc s₀ vMin uMin ρ pInit vInit γHat
      (x - y), mul_nonneg hωu hd]
  linarith [mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) ha) hb) hq]

/-- Global strict convexity of `rhcCost` on `\mathbb{R}^H` when `0 \le \omega_e` and
`0 < \omega_u`. -/
theorem strictConvexOn_rhcCost {H : ℕ} (N : ℕ) {ωe ωu : ℝ} (hωe : 0 ≤ ωe) (hωu : 0 < ωu)
    (τ lc s₀ vMin uMin : ℝ) (ρ pInit vInit : ℕ → ℝ) (γHat : ℕ → Fin 3 → ℝ) :
    StrictConvexOn ℝ Set.univ
      (rhcCost (H := H) N ωe ωu τ lc s₀ vMin uMin ρ pInit vInit γHat) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hid := rhcCost_convex_comb_sub N ωe ωu τ lc s₀ vMin uMin ρ pInit vInit γHat x y hab
  have hq : 0 < (x - y) ⬝ᵥ
      (rhcHessian N ωe ωu τ lc s₀ vMin uMin ρ pInit vInit γHat *ᵥ (x - y)) := by
    linarith [dotProduct_rhcHessian_mulVec_ge N hωe ωu τ lc s₀ vMin uMin ρ pInit vInit γHat
      (x - y), mul_pos hωu (dotProduct_self_pos_of_ne_zero (sub_ne_zero.mpr hxy))]
  linarith [mul_pos (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 1 / 2) ha) hb) hq]

/-- Causal prefix invariance of `rhcPredPos` and `rhcPredVel`: predicted states at step `n`
depend only on control inputs at indices `m < n`. -/
theorem rhcPred_congr_of_prefix {H : ℕ} (τ lc vMin uMin : ℝ) (pInit vInit : ℕ → ℝ)
    (γHat : ℕ → Fin 3 → ℝ) {U₁ U₂ : Fin H → ℝ} {n : ℕ}
    (hU : ∀ m : Fin H, m.1 < n → U₁ m = U₂ m) (i : ℕ) :
    rhcPredPos τ lc vMin uMin pInit vInit γHat U₁ i n =
        rhcPredPos τ lc vMin uMin pInit vInit γHat U₂ i n ∧
      rhcPredVel τ lc vMin uMin pInit vInit γHat U₁ i n =
        rhcPredVel τ lc vMin uMin pInit vInit γHat U₂ i n := by
  induction n generalizing i with
  | zero => simp
  | succ k ih =>
    have ihk := ih fun m hm ↦ hU m (Nat.lt_succ_of_lt hm)
    have hctrl : zohControlAt U₁ k = zohControlAt U₂ k := by
      by_cases hk : k < H
      · rw [zohControlAt_of_lt U₁ hk, zohControlAt_of_lt U₂ hk]
        exact hU ⟨k, hk⟩ (Nat.lt_succ_self k)
      · rw [zohControlAt_of_ge U₁ (Nat.not_lt.mp hk), zohControlAt_of_ge U₂ (Nat.not_lt.mp hk)]
    match i with
    | 0 => simp
    | 1 =>
      obtain ⟨hp1, hv1⟩ := ihk 1
      rw [rhcPredPos_cav, rhcPredPos_cav, rhcPredVel_cav, rhcPredVel_cav, zohRolloutPos_succ,
        zohRolloutPos_succ, zohRolloutVel_succ, zohRolloutVel_succ,
        ← rhcPredPos_cav τ lc vMin uMin pInit vInit γHat U₁ k,
        ← rhcPredPos_cav τ lc vMin uMin pInit vInit γHat U₂ k,
        ← rhcPredVel_cav τ lc vMin uMin pInit vInit γHat U₁ k,
        ← rhcPredVel_cav τ lc vMin uMin pInit vInit γHat U₂ k, hp1, hv1, hctrl]
      exact ⟨rfl, rfl⟩
    | m + 2 =>
      obtain ⟨hp_c, hv_c⟩ := ihk (m + 2)
      obtain ⟨hp_p, hv_p⟩ := ihk (m + 1)
      have hv_s : rhcPredVel τ lc vMin uMin pInit vInit γHat U₁ (m + 2) (k + 1) =
          rhcPredVel τ lc vMin uMin pInit vInit γHat U₂ (m + 2) (k + 1) := by
        simp only [rhcPredVel_hdv_succ, hp_c, hv_c, hp_p, hv_p]
      exact ⟨by rw [rhcPredPos_hdv_succ, rhcPredPos_hdv_succ, hp_c, hv_c, hv_s], hv_s⟩

/-- Terminal-input insensitivity of predicted HDV states (`i \ge 2`) at horizon step `n = H`:
replacing `U₁ ⟨H - 1, _⟩` by `0` leaves `rhcPredPos` and `rhcPredVel` unchanged at step `H`. -/
theorem rhcPred_hdv_terminal_update_zero {H : ℕ} (hH : 0 < H) (τ lc vMin uMin : ℝ)
    (pInit vInit : ℕ → ℝ) (γHat : ℕ → Fin 3 → ℝ) (U₁ : Fin H → ℝ) {i : ℕ} (hi : 2 ≤ i) :
    rhcPredPos τ lc vMin uMin pInit vInit γHat U₁ i H =
        rhcPredPos τ lc vMin uMin pInit vInit γHat
          (Function.update U₁ ⟨H - 1, Nat.sub_lt hH Nat.one_pos⟩ 0) i H ∧
      rhcPredVel τ lc vMin uMin pInit vInit γHat U₁ i H =
        rhcPredVel τ lc vMin uMin pInit vInit γHat
          (Function.update U₁ ⟨H - 1, Nat.sub_lt hH Nat.one_pos⟩ 0) i H := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hH.ne'
  let mLast : Fin (k + 1) := ⟨(k + 1) - 1, Nat.sub_lt hH Nat.one_pos⟩
  have hpre : ∀ j : ℕ,
      rhcPredPos τ lc vMin uMin pInit vInit γHat U₁ j k =
        rhcPredPos τ lc vMin uMin pInit vInit γHat (Function.update U₁ mLast 0) j k ∧
      rhcPredVel τ lc vMin uMin pInit vInit γHat U₁ j k =
        rhcPredVel τ lc vMin uMin pInit vInit γHat (Function.update U₁ mLast 0) j k :=
    rhcPred_congr_of_prefix τ lc vMin uMin pInit vInit γHat fun m hm ↦
      (Function.update_of_ne (fun h ↦ hm.ne (congr_arg Fin.val h)) 0 U₁).symm
  have hv_eq : rhcPredVel τ lc vMin uMin pInit vInit γHat U₁ i (k + 1) =
      rhcPredVel τ lc vMin uMin pInit vInit γHat (Function.update U₁ mLast 0) i (k + 1) := by
    rw [rhcPredVel_succ_of_two_le τ lc vMin uMin pInit vInit γHat U₁ hi k,
      rhcPredVel_succ_of_two_le τ lc vMin uMin pInit vInit γHat _ hi k,
      (hpre i).1, (hpre i).2, (hpre (i - 1)).1, (hpre (i - 1)).2]
  exact ⟨by rw [rhcPredPos_succ_of_two_le τ lc vMin uMin pInit vInit γHat U₁ hi k,
    rhcPredPos_succ_of_two_le τ lc vMin uMin pInit vInit γHat _ hi k,
    (hpre i).1, (hpre i).2, hv_eq], hv_eq⟩

/-- Exact terminal-input sensitivity `\frac{\tau^2}{2} U_1(H - 1)` of ego CAV position
`rhcPredPos ... 1 H` at horizon step `H`. -/
theorem rhcPredPos_cav_terminal_update_zero {H : ℕ} (hH : 0 < H) (τ lc vMin uMin : ℝ)
    (pInit vInit : ℕ → ℝ) (γHat : ℕ → Fin 3 → ℝ) (U₁ : Fin H → ℝ) :
    rhcPredPos τ lc vMin uMin pInit vInit γHat U₁ 1 H =
      rhcPredPos τ lc vMin uMin pInit vInit γHat
        (Function.update U₁ ⟨H - 1, Nat.sub_lt hH Nat.one_pos⟩ 0) 1 H +
        (τ ^ 2 / 2) * U₁ ⟨H - 1, Nat.sub_lt hH Nat.one_pos⟩ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hH.ne'
  let mLast : Fin (k + 1) := ⟨(k + 1) - 1, Nat.sub_lt hH Nat.one_pos⟩
  obtain ⟨hp1, hv1⟩ := rhcPred_congr_of_prefix τ lc vMin uMin pInit vInit γHat
    (U₂ := Function.update U₁ mLast 0) (n := k)
    (fun m hm ↦ (Function.update_of_ne (fun h ↦ hm.ne (congr_arg Fin.val h)) 0 U₁).symm) 1
  rw [rhcPredPos_cav, rhcPredPos_cav, zohRolloutPos_succ, zohRolloutPos_succ,
    ← rhcPredPos_cav τ lc vMin uMin pInit vInit γHat U₁ k,
    ← rhcPredPos_cav τ lc vMin uMin pInit vInit γHat _ k,
    ← rhcPredVel_cav τ lc vMin uMin pInit vInit γHat U₁ k,
    ← rhcPredVel_cav τ lc vMin uMin pInit vInit γHat _ k,
    hp1, hv1, zohControlAt_of_lt U₁ (Nat.lt_succ_self k),
    zohControlAt_of_lt _ (Nat.lt_succ_self k)]
  change zohNextPos τ _ _ (U₁ mLast) =
    zohNextPos τ _ _ (Function.update U₁ mLast 0 mLast) + (τ ^ 2 / 2) * U₁ mLast
  rw [Function.update_self, zohNextPos_apply, zohNextPos_apply]
  dsimp only [mLast]; ring

private lemma rhcTrackingResidual_terminal_update_zero {H N : ℕ} (hH : 0 < H) (hN : 2 ≤ N)
    (τ lc s₀ vMin uMin : ℝ) (ρ pInit vInit : ℕ → ℝ) (γHat : ℕ → Fin 3 → ℝ) (U₁ : Fin H → ℝ) :
    rhcTrackingResidual N τ lc s₀ vMin uMin ρ pInit vInit γHat U₁ H =
      rhcTrackingResidual N τ lc s₀ vMin uMin ρ pInit vInit γHat
        (Function.update U₁ ⟨H - 1, Nat.sub_lt hH Nat.one_pos⟩ 0) H +
        (τ ^ 2 / 2) * U₁ ⟨H - 1, Nat.sub_lt hH Nat.one_pos⟩ := by
  have hN1 : 1 ≤ N := by omega
  have hgap : rhcLeaderFollowerGap N τ lc vMin uMin pInit vInit γHat U₁ H =
      rhcLeaderFollowerGap N τ lc vMin uMin pInit vInit γHat
        (Function.update U₁ ⟨H - 1, Nat.sub_lt hH Nat.one_pos⟩ 0) H +
        (τ ^ 2 / 2) * U₁ ⟨H - 1, Nat.sub_lt hH Nat.one_pos⟩ := by
    rw [rhcLeaderFollowerGap_eq_sub _ _ _ _ _ _ _ _ _ hN1,
      rhcLeaderFollowerGap_eq_sub _ _ _ _ _ _ _ _ _ hN1,
      rhcPredPos_cav_terminal_update_zero hH τ lc vMin uMin pInit vInit γHat U₁,
      (rhcPred_hdv_terminal_update_zero hH τ lc vMin uMin pInit vInit γHat U₁ hN).1]
    ring
  have href : rhcReferenceGap N τ lc s₀ vMin uMin ρ pInit vInit γHat U₁ H =
      rhcReferenceGap N τ lc s₀ vMin uMin ρ pInit vInit γHat
        (Function.update U₁ ⟨H - 1, Nat.sub_lt hH Nat.one_pos⟩ 0) H := by
    rw [rhcReferenceGap_def, rhcReferenceGap_def]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [vehicleSafeGap_apply, vehicleSafeGap_apply,
      (rhcPred_hdv_terminal_update_zero hH τ lc vMin uMin pInit vInit γHat U₁
        (mem_hdvSet.mp hi).1).2]
  rw [rhcTrackingResidual_def, rhcTrackingResidual_def, hgap, href]; ring

/-- Closed-form last column of `rhcTrackingJacobian` when `0 < H` and `2 \le N`: only the
terminal residual row `m = H - 1` depends on `U₁(H - 1)`, with exact sensitivity `\tau^2 / 2`. -/
theorem rhcTrackingJacobian_apply_last {H N : ℕ} (hH : 0 < H) (hN : 2 ≤ N)
    (τ lc s₀ vMin uMin : ℝ) (ρ pInit vInit : ℕ → ℝ) (γHat : ℕ → Fin 3 → ℝ) (m : Fin H) :
    rhcTrackingJacobian N τ lc s₀ vMin uMin ρ pInit vInit γHat m
        ⟨H - 1, Nat.sub_lt hH Nat.one_pos⟩ =
      if m = ⟨H - 1, Nat.sub_lt hH Nat.one_pos⟩ then τ ^ 2 / 2 else 0 := by
  let mLast : Fin H := ⟨H - 1, Nat.sub_lt hH Nat.one_pos⟩
  let eLast : Fin H → ℝ := Pi.single mLast 1
  let f := rhcTrackingResidualAffine (H := H) N τ lc s₀ vMin uMin ρ pInit vInit γHat (m.1 + 1)
  have hlin : f.linear eLast =
      rhcTrackingResidual N τ lc s₀ vMin uMin ρ pInit vInit γHat eLast (m.1 + 1) -
      rhcTrackingResidual (H := H) N τ lc s₀ vMin uMin ρ pInit vInit γHat 0 (m.1 + 1) := by
    have := affineMap_eval_eq_zero_add_linear f eLast
    rw [rhcTrackingResidualAffine_eq, rhcTrackingResidualAffine_eq] at this
    linarith
  rw [rhcTrackingJacobian_apply]; change f.linear eLast = _; rw [hlin]
  split_ifs with hm
  · have hm1 : m.1 + 1 = H := by rw [hm]; exact Nat.sub_add_cancel hH
    have hupd : Function.update eLast mLast 0 = 0 := by
      ext j; dsimp only [eLast]; by_cases hj : j = mLast <;> simp [hj]
    rw [hm1, rhcTrackingResidual_terminal_update_zero hH hN τ lc s₀ vMin uMin ρ pInit vInit γHat
      eLast]
    change rhcTrackingResidual N τ lc s₀ vMin uMin ρ pInit vInit γHat
        (Function.update eLast mLast 0) H + (τ ^ 2 / 2) * eLast mLast - _ = _
    rw [hupd]; dsimp only [eLast]; rw [Pi.single_eq_same]; ring
  · have hm_lt : m.1 + 1 ≤ H - 1 := by
      have hne : m.1 ≠ H - 1 := fun h ↦ hm (Fin.ext h)
      have := m.2; omega
    have hpre := rhcPred_congr_of_prefix τ lc vMin uMin pInit vInit γHat
      (U₁ := eLast) (U₂ := 0) (n := m.1 + 1) fun k hk ↦
        Pi.single_eq_of_ne (fun h ↦ (by omega : k.1 ≠ H - 1) (congr_arg Fin.val h)) 1
    rw [rhcTrackingResidual_eq_excessSpacing, rhcTrackingResidual_eq_excessSpacing,
      excessSpacing_def, excessSpacing_def]
    have hsum_eq : ∑ i ∈ hdvSet N,
        (headway lc (rhcPredPos τ lc vMin uMin pInit vInit γHat eLast) i (m.1 + 1) -
          vehicleSafeGap ρ s₀
            (rhcPredVel τ lc vMin uMin pInit vInit γHat eLast) i (m.1 + 1)) =
      ∑ i ∈ hdvSet N,
        (headway lc (rhcPredPos τ lc vMin uMin pInit vInit γHat (0 : Fin H → ℝ)) i (m.1 + 1) -
          vehicleSafeGap ρ s₀
            (rhcPredVel τ lc vMin uMin pInit vInit γHat (0 : Fin H → ℝ)) i (m.1 + 1)) :=
      Finset.sum_congr rfl fun i _ ↦ by
        simp only [headway_apply, vehicleSafeGap_apply, (hpre (i - 1)).1, (hpre i).1, (hpre i).2]
    rw [hsum_eq, sub_self]

/-- Closed-form terminal component of `rhcLinearTerm` when `0 < H` and `2 \le N`. -/
theorem rhcLinearTerm_last {H N : ℕ} (hH : 0 < H) (hN : 2 ≤ N)
    (ωe τ lc s₀ vMin uMin : ℝ) (ρ pInit vInit : ℕ → ℝ) (γHat : ℕ → Fin 3 → ℝ) :
    rhcLinearTerm N ωe τ lc s₀ vMin uMin ρ pInit vInit γHat
        ⟨H - 1, Nat.sub_lt hH Nat.one_pos⟩ =
      ωe * (τ ^ 2 / 2) *
        rhcTrackingResidual (H := H) N τ lc s₀ vMin uMin ρ pInit vInit γHat 0 H := by
  let mLast : Fin H := ⟨H - 1, Nat.sub_lt hH Nat.one_pos⟩
  rw [rhcLinearTerm_def, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
  have hsum : ∑ m : Fin H,
      (rhcTrackingJacobian N τ lc s₀ vMin uMin ρ pInit vInit γHat)ᵀ mLast m *
        rhcZeroInputResidual N τ lc s₀ vMin uMin ρ pInit vInit γHat m =
      ∑ m : Fin H, (if m = mLast then
        (τ ^ 2 / 2) * rhcZeroInputResidual N τ lc s₀ vMin uMin ρ pInit vInit γHat m
      else 0) := Finset.sum_congr rfl fun m _ ↦ by
    rw [Matrix.transpose_apply,
      rhcTrackingJacobian_apply_last hH hN τ lc s₀ vMin uMin ρ pInit vInit γHat m]
    split_ifs <;> ring
  rw [hsum, Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_univ mLast)).elim,
    rhcZeroInputResidual_apply, show mLast.1 + 1 = H from Nat.sub_add_cancel hH]
  ring

/-! ### 3. Polyhedral Feasible Sets, Variational Inequality, and Unique Optimal RHC Policy -/

private lemma affineMap_convex_comb {H : ℕ} (f : (Fin H → ℝ) →ᵃ[ℝ] ℝ) (x y : Fin H → ℝ)
    {a b : ℝ} (hab : a + b = 1) : f (a • x + b • y) = a * f x + b * f y := by
  rw [affineMap_eval_eq_zero_add_linear, affineMap_eval_eq_zero_add_linear f x,
    affineMap_eval_eq_zero_add_linear f y, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  linear_combination (f 0) * hab.symm

section FeasiblePolyhedra
variable {H : ℕ} (N : ℕ) (τ lc s₀ vMin vMax uMin uMax : ℝ) (ρ : ℕ → ℝ) (S : Finset ℕ)
  (pInit vInit : ℕ → ℝ) (γHat : ℕ → Fin 3 → ℝ)

/-- Polyhedral receding-horizon feasible control set enforcing ego control box bounds, platoon
speed box bounds across `1, \dots, H`, and rear-end safety on `S` across `1, \dots, H`. -/
def rhcFeasibleSet : Set (Fin H → ℝ) :=
  {U₁ | (∀ m : Fin H, U₁ m ∈ Set.Icc uMin uMax) ∧
    (∀ n ∈ Finset.Icc 1 H, ∀ i ∈ platoonSet N,
      rhcPredVel τ lc vMin uMin pInit vInit γHat U₁ i n ∈ Set.Icc vMin vMax) ∧
    (∀ n ∈ Finset.Icc 1 H,
      IsRearEndSafeAt lc s₀ ρ (rhcPredPos τ lc vMin uMin pInit vInit γHat U₁)
        (rhcPredVel τ lc vMin uMin pInit vInit γHat U₁) S n)}

theorem rhcFeasibleSet_def :
    rhcFeasibleSet (H := H) N τ lc s₀ vMin vMax uMin uMax ρ S pInit vInit γHat =
      {U₁ | (∀ m : Fin H, U₁ m ∈ Set.Icc uMin uMax) ∧
        (∀ n ∈ Finset.Icc 1 H, ∀ i ∈ platoonSet N,
          rhcPredVel τ lc vMin uMin pInit vInit γHat U₁ i n ∈ Set.Icc vMin vMax) ∧
        (∀ n ∈ Finset.Icc 1 H,
          IsRearEndSafeAt lc s₀ ρ (rhcPredPos τ lc vMin uMin pInit vInit γHat U₁)
            (rhcPredVel τ lc vMin uMin pInit vInit γHat U₁) S n)} := by rfl

/-- Full polyhedral receding-horizon feasible set additionally bounding predicted discrete
accelerations `rhcPredAccel` within `[uMin, uMax]` across `platoonSet N`. -/
def rhcFullFeasibleSet : Set (Fin H → ℝ) :=
  {U₁ ∈ rhcFeasibleSet N τ lc s₀ vMin vMax uMin uMax ρ S pInit vInit γHat |
    ∀ m < H, ∀ i ∈ platoonSet N,
      rhcPredAccel τ lc vMin uMin pInit vInit γHat U₁ i m ∈ Set.Icc uMin uMax}

theorem rhcFullFeasibleSet_def :
    rhcFullFeasibleSet (H := H) N τ lc s₀ vMin vMax uMin uMax ρ S pInit vInit γHat =
      {U₁ ∈ rhcFeasibleSet N τ lc s₀ vMin vMax uMin uMax ρ S pInit vInit γHat |
        ∀ m < H, ∀ i ∈ platoonSet N,
          rhcPredAccel τ lc vMin uMin pInit vInit γHat U₁ i m ∈ Set.Icc uMin uMax} := by rfl

/-- Inclusion `rhcFullFeasibleSet \subseteq rhcFeasibleSet`. -/
theorem rhcFullFeasibleSet_subset_rhcFeasibleSet :
    rhcFullFeasibleSet (H := H) N τ lc s₀ vMin vMax uMin uMax ρ S pInit vInit γHat ⊆
      rhcFeasibleSet (H := H) N τ lc s₀ vMin vMax uMin uMax ρ S pInit vInit γHat :=
  fun _ h ↦ h.1

/-- Convexity of the receding-horizon feasible set `rhcFeasibleSet`. -/
theorem convex_rhcFeasibleSet :
    Convex ℝ (rhcFeasibleSet (H := H) N τ lc s₀ vMin vMax uMin uMax ρ S pInit vInit γHat) := by
  intro x ⟨hux, hvx, hsx⟩ y ⟨huy, hvy, hsy⟩ a b ha hb hab
  refine ⟨fun m ↦ convex_Icc uMin uMax (hux m) (huy m) ha hb hab,
    fun n hn i hi ↦ ?_, fun n hn i hi ↦ ?_⟩
  · rw [← rhcPredVelAffine_apply, affineMap_convex_comb _ x y hab,
      rhcPredVelAffine_apply, rhcPredVelAffine_apply]
    exact convex_Icc vMin vMax (hvx n hn i hi) (hvy n hn i hi) ha hb hab
  · have h1 := hsx n hn i hi; have h2 := hsy n hn i hi
    rw [← rhcPredSafeGapAffine_apply, ← rhcPredHeadwayAffine_apply,
      affineMap_convex_comb _ x y hab, affineMap_convex_comb _ x y hab,
      rhcPredSafeGapAffine_apply, rhcPredSafeGapAffine_apply,
      rhcPredHeadwayAffine_apply, rhcPredHeadwayAffine_apply]
    nlinarith

/-- Closedness of the receding-horizon feasible set `rhcFeasibleSet`. -/
theorem isClosed_rhcFeasibleSet :
    IsClosed (rhcFeasibleSet (H := H) N τ lc s₀ vMin vMax uMin uMax ρ S pInit vInit γHat) := by
  have hbox : IsClosed {U₁ : Fin H → ℝ | ∀ m : Fin H, U₁ m ∈ Set.Icc uMin uMax} := by
    have : {U₁ : Fin H → ℝ | ∀ m : Fin H, U₁ m ∈ Set.Icc uMin uMax} =
        ⋂ m : Fin H, (fun U₁ : Fin H → ℝ ↦ U₁ m) ⁻¹' Set.Icc uMin uMax := by ext; simp
    rw [this]; exact isClosed_iInter fun m ↦ isClosed_Icc.preimage (continuous_apply m)
  have hvel : IsClosed {U₁ : Fin H → ℝ | ∀ n ∈ Finset.Icc 1 H, ∀ i ∈ platoonSet N,
      rhcPredVel τ lc vMin uMin pInit vInit γHat U₁ i n ∈ Set.Icc vMin vMax} := by
    have : {U₁ : Fin H → ℝ | ∀ n ∈ Finset.Icc 1 H, ∀ i ∈ platoonSet N,
        rhcPredVel τ lc vMin uMin pInit vInit γHat U₁ i n ∈ Set.Icc vMin vMax} =
      ⋂ n ∈ Finset.Icc 1 H, ⋂ i ∈ platoonSet N,
        (rhcPredVelAffine τ lc vMin uMin pInit vInit γHat i n) ⁻¹' Set.Icc vMin vMax := by
      ext; simp
    rw [this]
    exact isClosed_biInter fun n _ ↦ isClosed_biInter fun i _ ↦
      isClosed_Icc.preimage (continuous_of_affineMap_pi _)
  have hsafe : IsClosed {U₁ : Fin H → ℝ | ∀ n ∈ Finset.Icc 1 H,
      IsRearEndSafeAt lc s₀ ρ (rhcPredPos τ lc vMin uMin pInit vInit γHat U₁)
        (rhcPredVel τ lc vMin uMin pInit vInit γHat U₁) S n} := by
    have : {U₁ : Fin H → ℝ | ∀ n ∈ Finset.Icc 1 H,
        IsRearEndSafeAt lc s₀ ρ (rhcPredPos τ lc vMin uMin pInit vInit γHat U₁)
          (rhcPredVel τ lc vMin uMin pInit vInit γHat U₁) S n} =
      ⋂ n ∈ Finset.Icc 1 H, ⋂ i ∈ S,
        {U₁ | rhcPredSafeGapAffine τ lc s₀ vMin uMin ρ pInit vInit γHat i n U₁ ≤
          rhcPredHeadwayAffine τ lc vMin uMin pInit vInit γHat i n U₁} := by
      ext; simp
    rw [this]
    exact isClosed_biInter fun n _ ↦ isClosed_biInter fun i _ ↦
      isClosed_le (continuous_of_affineMap_pi _) (continuous_of_affineMap_pi _)
  rw [rhcFeasibleSet_def]
  exact hbox.inter (hvel.inter hsafe)

/-- Compactness of the receding-horizon feasible set `rhcFeasibleSet`. -/
theorem isCompact_rhcFeasibleSet :
    IsCompact (rhcFeasibleSet (H := H) N τ lc s₀ vMin vMax uMin uMax ρ S pInit vInit γHat) :=
  (isCompact_univ_pi fun _ : Fin H ↦ isCompact_Icc (a := uMin) (b := uMax)).of_isClosed_subset
    (isClosed_rhcFeasibleSet N τ lc s₀ vMin vMax uMin uMax ρ S pInit vInit γHat)
    fun _ h m _ ↦ h.1 m

/-- Convexity of the full receding-horizon feasible set `rhcFullFeasibleSet`. -/
theorem convex_rhcFullFeasibleSet :
    Convex ℝ (rhcFullFeasibleSet (H := H) N τ lc s₀ vMin vMax uMin uMax ρ S pInit vInit γHat) := by
  intro x ⟨hxF, hax⟩ y ⟨hyF, hay⟩ a b ha hb hab
  refine ⟨convex_rhcFeasibleSet N τ lc s₀ vMin vMax uMin uMax ρ S pInit vInit γHat
    hxF hyF ha hb hab, fun m hm i hi ↦ ?_⟩
  rw [← rhcPredAccelAffine_apply, affineMap_convex_comb _ x y hab,
    rhcPredAccelAffine_apply, rhcPredAccelAffine_apply]
  exact convex_Icc uMin uMax (hax m hm i hi) (hay m hm i hi) ha hb hab

/-- Closedness of the full receding-horizon feasible set `rhcFullFeasibleSet`. -/
theorem isClosed_rhcFullFeasibleSet :
    IsClosed (rhcFullFeasibleSet (H := H) N τ lc s₀ vMin vMax uMin uMax ρ S pInit vInit γHat) := by
  have hacc : IsClosed {U₁ : Fin H → ℝ | ∀ m < H, ∀ i ∈ platoonSet N,
      rhcPredAccel τ lc vMin uMin pInit vInit γHat U₁ i m ∈ Set.Icc uMin uMax} := by
    have : {U₁ : Fin H → ℝ | ∀ m < H, ∀ i ∈ platoonSet N,
        rhcPredAccel τ lc vMin uMin pInit vInit γHat U₁ i m ∈ Set.Icc uMin uMax} =
      ⋂ m ∈ Finset.range H, ⋂ i ∈ platoonSet N,
        (rhcPredAccelAffine τ lc vMin uMin pInit vInit γHat i m) ⁻¹' Set.Icc uMin uMax := by
      ext; simp
    rw [this]
    exact isClosed_biInter fun m _ ↦ isClosed_biInter fun i _ ↦
      isClosed_Icc.preimage (continuous_of_affineMap_pi _)
  rw [rhcFullFeasibleSet_def]
  exact (isClosed_rhcFeasibleSet N τ lc s₀ vMin vMax uMin uMax ρ S pInit vInit γHat).inter hacc

/-- Compactness of the full receding-horizon feasible set `rhcFullFeasibleSet`. -/
theorem isCompact_rhcFullFeasibleSet :
    IsCompact
      (rhcFullFeasibleSet (H := H) N τ lc s₀ vMin vMax uMin uMax ρ S pInit vInit γHat) :=
  (isCompact_rhcFeasibleSet N τ lc s₀ vMin vMax uMin uMax ρ S pInit vInit γHat).of_isClosed_subset
    (isClosed_rhcFullFeasibleSet N τ lc s₀ vMin vMax uMin uMax ρ S pInit vInit γHat)
    (rhcFullFeasibleSet_subset_rhcFeasibleSet N τ lc s₀ vMin vMax uMin uMax ρ S pInit vInit γHat)
end FeasiblePolyhedra

@[simp, grind =] theorem mem_rhcFeasibleSet_iff {H N : ℕ} {τ lc s₀ vMin vMax uMin uMax : ℝ}
    {ρ : ℕ → ℝ} {S : Finset ℕ} {pInit vInit : ℕ → ℝ} {γHat : ℕ → Fin 3 → ℝ} {U₁ : Fin H → ℝ} :
    U₁ ∈ rhcFeasibleSet N τ lc s₀ vMin vMax uMin uMax ρ S pInit vInit γHat ↔
      (∀ m : Fin H, U₁ m ∈ Set.Icc uMin uMax) ∧
        (∀ n ∈ Finset.Icc 1 H, ∀ i ∈ platoonSet N,
          rhcPredVel τ lc vMin uMin pInit vInit γHat U₁ i n ∈ Set.Icc vMin vMax) ∧
        (∀ n ∈ Finset.Icc 1 H,
          IsRearEndSafeAt lc s₀ ρ (rhcPredPos τ lc vMin uMin pInit vInit γHat U₁)
            (rhcPredVel τ lc vMin uMin pInit vInit γHat U₁) S n) := Iff.rfl

@[simp, grind =] theorem mem_rhcFullFeasibleSet_iff {H N : ℕ} {τ lc s₀ vMin vMax uMin uMax : ℝ}
    {ρ : ℕ → ℝ} {S : Finset ℕ} {pInit vInit : ℕ → ℝ} {γHat : ℕ → Fin 3 → ℝ} {U₁ : Fin H → ℝ} :
    U₁ ∈ rhcFullFeasibleSet N τ lc s₀ vMin vMax uMin uMax ρ S pInit vInit γHat ↔
      U₁ ∈ rhcFeasibleSet N τ lc s₀ vMin vMax uMin uMax ρ S pInit vInit γHat ∧
        ∀ m < H, ∀ i ∈ platoonSet N,
          rhcPredAccel τ lc vMin uMin pInit vInit γHat U₁ i m ∈ Set.Icc uMin uMax := Iff.rfl

/-- Antitonicity of `rhcFeasibleSet` in the rear-end safety vehicle index set `S`. -/
theorem rhcFeasibleSet_anti_safety {H : ℕ} (N : ℕ) (τ lc s₀ vMin vMax uMin uMax : ℝ)
    (ρ : ℕ → ℝ) {S₁ S₂ : Finset ℕ} (hS : S₁ ⊆ S₂) (pInit vInit : ℕ → ℝ) (γHat : ℕ → Fin 3 → ℝ) :
    rhcFeasibleSet (H := H) N τ lc s₀ vMin vMax uMin uMax ρ S₂ pInit vInit γHat ⊆
      rhcFeasibleSet (H := H) N τ lc s₀ vMin vMax uMin uMax ρ S₁ pInit vInit γHat :=
  fun _ ⟨hu, hv, hsafe⟩ ↦ ⟨hu, hv, fun n hn ↦ (hsafe n hn).mono hS⟩

/-- Zero-delay observability of `rhcFeasibleSet` from `informationSet N p v t` when `1 \le N`
and `S \subseteq vehicleSet N`. -/
theorem rhcFeasibleSet_congr_of_informationSet_eq {T : Type*} {H N : ℕ} (hN : 1 ≤ N)
    {p₁ v₁ p₂ v₂ : ℕ → T → ℝ} {t : T} (τ lc s₀ vMin vMax uMin uMax : ℝ) (ρ : ℕ → ℝ)
    {S : Finset ℕ} (hS : S ⊆ vehicleSet N) (γHat : ℕ → Fin 3 → ℝ)
    (hI : informationSet N p₁ v₁ t = informationSet N p₂ v₂ t) :
    rhcFeasibleSet (H := H) N τ lc s₀ vMin vMax uMin uMax ρ S
        (fun j ↦ p₁ j t) (fun j ↦ v₁ j t) γHat =
      rhcFeasibleSet (H := H) N τ lc s₀ vMin vMax uMin uMax ρ S
        (fun j ↦ p₂ j t) (fun j ↦ v₂ j t) γHat := by
  ext U₁; simp only [mem_rhcFeasibleSet_iff]
  refine and_congr Iff.rfl (and_congr (forall₂_congr fun n _ ↦ forall₂_congr fun i hi ↦ ?_)
    (forall₂_congr fun n _ ↦ ?_))
  · rw [(rhcPred_congr_of_informationSet_eq τ lc vMin uMin γHat U₁ hI n
      (platoonSet_subset_vehicleSet hN hi)).2.1]
  · simp only [isRearEndSafeAt_iff]; refine forall₂_congr fun i hi ↦ ?_
    have hiV := hS hi
    have hip : i - 1 ∈ vehicleSet N := mem_vehicleSet.mpr (by have := mem_vehicleSet.mp hiV; omega)
    have hc := rhcPred_congr_of_informationSet_eq τ lc vMin uMin γHat U₁ hI n hiV
    have hp := rhcPred_congr_of_informationSet_eq τ lc vMin uMin γHat U₁ hI n hip
    simp only [vehicleSafeGap_apply, headway_apply, hc.1, hc.2.1, hp.1]

/-- Zero-delay observability of `rhcFullFeasibleSet` from `informationSet N p v t` when `1 \le N`
and `S \subseteq vehicleSet N`. -/
theorem rhcFullFeasibleSet_congr_of_informationSet_eq {T : Type*} {H N : ℕ} (hN : 1 ≤ N)
    {p₁ v₁ p₂ v₂ : ℕ → T → ℝ} {t : T} (τ lc s₀ vMin vMax uMin uMax : ℝ) (ρ : ℕ → ℝ)
    {S : Finset ℕ} (hS : S ⊆ vehicleSet N) (γHat : ℕ → Fin 3 → ℝ)
    (hI : informationSet N p₁ v₁ t = informationSet N p₂ v₂ t) :
    rhcFullFeasibleSet (H := H) N τ lc s₀ vMin vMax uMin uMax ρ S
        (fun j ↦ p₁ j t) (fun j ↦ v₁ j t) γHat =
      rhcFullFeasibleSet (H := H) N τ lc s₀ vMin vMax uMin uMax ρ S
        (fun j ↦ p₂ j t) (fun j ↦ v₂ j t) γHat := by
  ext U₁; simp only [mem_rhcFullFeasibleSet_iff,
    rhcFeasibleSet_congr_of_informationSet_eq hN τ lc s₀ vMin vMax uMin uMax ρ hS γHat hI]
  refine and_congr Iff.rfl (forall₂_congr fun m _ ↦ forall₂_congr fun i hi ↦ ?_)
  rw [(rhcPred_congr_of_informationSet_eq τ lc vMin uMin γHat U₁ hI m
    (platoonSet_subset_vehicleSet hN hi)).2.2]

/-- First-order variational inequality characterization of `IsMinOn (rhcCost ...) K U₀` on any
convex set `K \subseteq \mathbb{R}^H` (`0 \le \omega_e`, `0 \le \omega_u`, `U₀ \in K`). -/
theorem isMinOn_rhcCost_iff_variational_inequality {H N : ℕ} {ωe ωu : ℝ}
    (hωe : 0 ≤ ωe) (hωu : 0 ≤ ωu) (τ lc s₀ vMin uMin : ℝ) (ρ pInit vInit : ℕ → ℝ)
    (γHat : ℕ → Fin 3 → ℝ) {K : Set (Fin H → ℝ)} (hK : Convex ℝ K) {U₀ : Fin H → ℝ}
    (hU₀ : U₀ ∈ K) :
    IsMinOn (rhcCost N ωe ωu τ lc s₀ vMin uMin ρ pInit vInit γHat) K U₀ ↔
      ∀ U ∈ K, 0 ≤ rhcGradient N ωe ωu τ lc s₀ vMin uMin ρ pInit vInit γHat U₀ ⬝ᵥ (U - U₀) := by
  let J := rhcCost (H := H) N ωe ωu τ lc s₀ vMin uMin ρ pInit vInit γHat
  let g := rhcGradient N ωe ωu τ lc s₀ vMin uMin ρ pInit vInit γHat U₀
  let Q := rhcHessian (H := H) N ωe ωu τ lc s₀ vMin uMin ρ pInit vInit γHat
  constructor
  · intro hmin U hU
    let d := U - U₀
    by_contra hlt; push Not at hlt
    let M : ℝ := |d ⬝ᵥ (Q *ᵥ d)| + 1
    have hM : 0 < M := by positivity
    let t : ℝ := min (1 / 2) (-(g ⬝ᵥ d) / M)
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos (by linarith) hM)
    have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
    have ht_le_div : t ≤ -(g ⬝ᵥ d) / M := min_le_right _ _
    let Ut := (1 - t) • U₀ + t • U
    have hUt_mem : Ut ∈ K := hK hU₀ hU (by linarith) ht_pos.le (by ring)
    have hUt_sub : Ut - U₀ = t • d := by
      ext i; simp only [Ut, d, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hmin_t : J U₀ ≤ J Ut := hmin hUt_mem
    have hexp := rhcCost_expansion N ωe ωu τ lc s₀ vMin uMin ρ pInit vInit γHat U₀ Ut
    rw [hUt_sub, dotProduct_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul] at hexp
    have hquad_le : (1 / 2) * (t * (t * (d ⬝ᵥ (Q *ᵥ d)))) ≤ (1 / 2) * t * (-(g ⬝ᵥ d)) := by
      have htM : t * M ≤ -(g ⬝ᵥ d) := (le_div_iff₀ hM).mp ht_le_div
      have hdM : d ⬝ᵥ (Q *ᵥ d) ≤ M := by dsimp only [M]; linarith [le_abs_self (d ⬝ᵥ (Q *ᵥ d))]
      have htdM : t * (d ⬝ᵥ (Q *ᵥ d)) ≤ -(g ⬝ᵥ d) :=
        (mul_le_mul_of_nonneg_left hdM ht_pos.le).trans htM
      nlinarith
    change J U₀ ≤ J Ut at hmin_t
    change J Ut = J U₀ + t * (g ⬝ᵥ d) + (1 / 2) * (t * (t * (d ⬝ᵥ (Q *ᵥ d)))) at hexp
    nlinarith
  · intro hvi U hU
    have hexp := rhcCost_expansion N ωe ωu τ lc s₀ vMin uMin ρ pInit vInit γHat U₀ U
    have hd : 0 ≤ (U - U₀) ⬝ᵥ (U - U₀) := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    have hq : 0 ≤ (U - U₀) ⬝ᵥ (Q *ᵥ (U - U₀)) := by
      linarith [dotProduct_rhcHessian_mulVec_ge N hωe ωu τ lc s₀ vMin uMin ρ pInit vInit γHat
        (U - U₀), mul_nonneg hωu hd]
    have hg := hvi U hU
    change J U₀ ≤ J U; linarith

/-- Quadratic growth inequality `J(U_0) + \frac{1}{2}(U - U_0)^T Q (U - U_0) \le J(U)` at any
constrained minimizer `U₀ \in K` on a convex set `K`. -/
theorem rhcCost_add_quad_le_of_isMinOn {H N : ℕ} {ωe ωu τ lc s₀ vMin uMin : ℝ}
    {ρ pInit vInit : ℕ → ℝ} {γHat : ℕ → Fin 3 → ℝ} {K : Set (Fin H → ℝ)}
    (hωe : 0 ≤ ωe) (hωu : 0 ≤ ωu) (hK : Convex ℝ K) {U₀ : Fin H → ℝ} (hU₀ : U₀ ∈ K)
    (hmin : IsMinOn (rhcCost N ωe ωu τ lc s₀ vMin uMin ρ pInit vInit γHat) K U₀) :
    ∀ U ∈ K, rhcCost N ωe ωu τ lc s₀ vMin uMin ρ pInit vInit γHat U₀ +
      (1 / 2) * ((U - U₀) ⬝ᵥ
        (rhcHessian N ωe ωu τ lc s₀ vMin uMin ρ pInit vInit γHat *ᵥ (U - U₀))) ≤
      rhcCost N ωe ωu τ lc s₀ vMin uMin ρ pInit vInit γHat U := by
  intro U hU
  have hvi := (isMinOn_rhcCost_iff_variational_inequality hωe hωu τ lc s₀ vMin uMin
    ρ pInit vInit γHat hK hU₀).mp hmin U hU
  linarith [rhcCost_expansion N ωe ωu τ lc s₀ vMin uMin ρ pInit vInit γHat U₀ U]

/-- Existence and uniqueness of the constrained global minimizer of `rhcCost` on any nonempty
compact convex set `K \subseteq \mathbb{R}^H` when `0 \le \omega_e` and `0 < \omega_u`. -/
theorem existsUnique_rhcOptimal_on_compact_convex {H N : ℕ} {ωe ωu : ℝ}
    (hωe : 0 ≤ ωe) (hωu : 0 < ωu) (τ lc s₀ vMin uMin : ℝ) (ρ pInit vInit : ℕ → ℝ)
    (γHat : ℕ → Fin 3 → ℝ) {K : Set (Fin H → ℝ)} (hKne : K.Nonempty) (hKc : IsCompact K)
    (hKconv : Convex ℝ K) :
    ∃! UStar : Fin H → ℝ, UStar ∈ K ∧
      IsMinOn (rhcCost N ωe ωu τ lc s₀ vMin uMin ρ pInit vInit γHat) K UStar := by
  obtain ⟨UStar, hUStarK, hmin⟩ := hKc.exists_isMinOn hKne
    (continuous_rhcCost N ωe ωu τ lc s₀ vMin uMin ρ pInit vInit γHat).continuousOn
  refine ⟨UStar, ⟨hUStarK, hmin⟩, fun U ⟨hUK, hminU⟩ ↦ ?_⟩
  by_contra hne
  have hgrow := rhcCost_add_quad_le_of_isMinOn hωe hωu.le hKconv hUStarK hmin U hUK
  have hle : rhcCost N ωe ωu τ lc s₀ vMin uMin ρ pInit vInit γHat U ≤
      rhcCost N ωe ωu τ lc s₀ vMin uMin ρ pInit vInit γHat UStar := hminU hUStarK
  have hpos : 0 < (U - UStar) ⬝ᵥ
      (rhcHessian N ωe ωu τ lc s₀ vMin uMin ρ pInit vInit γHat *ᵥ (U - UStar)) := by
    linarith [dotProduct_rhcHessian_mulVec_ge N hωe ωu τ lc s₀ vMin uMin ρ pInit vInit γHat
      (U - UStar), mul_pos hωu (dotProduct_self_pos_of_ne_zero (sub_ne_zero.mpr hne))]
  linarith

/-- Existence and uniqueness of the optimal receding-horizon control sequence on `rhcFeasibleSet`
whenever `0 \le \omega_e`, `0 < \omega_u`, and `rhcFeasibleSet` is nonempty. -/
theorem existsUnique_rhcOptimalControlSeq {H N : ℕ} {ωe ωu τ lc s₀ vMin vMax uMin uMax : ℝ}
    {ρ : ℕ → ℝ} {S : Finset ℕ} {pInit vInit : ℕ → ℝ} {γHat : ℕ → Fin 3 → ℝ}
    (hωe : 0 ≤ ωe) (hωu : 0 < ωu)
    (hne : (rhcFeasibleSet (H := H) N τ lc s₀ vMin vMax uMin uMax ρ S pInit vInit γHat).Nonempty) :
    ∃! UStar : Fin H → ℝ,
      UStar ∈ rhcFeasibleSet N τ lc s₀ vMin vMax uMin uMax ρ S pInit vInit γHat ∧
        IsMinOn (rhcCost N ωe ωu τ lc s₀ vMin uMin ρ pInit vInit γHat)
          (rhcFeasibleSet N τ lc s₀ vMin vMax uMin uMax ρ S pInit vInit γHat) UStar :=
  existsUnique_rhcOptimal_on_compact_convex hωe hωu τ lc s₀ vMin uMin ρ pInit vInit γHat hne
    (isCompact_rhcFeasibleSet N τ lc s₀ vMin vMax uMin uMax ρ S pInit vInit γHat)
    (convex_rhcFeasibleSet N τ lc s₀ vMin vMax uMin uMax ρ S pInit vInit γHat)

/-- Existence and uniqueness of the optimal receding-horizon control sequence on
`rhcFullFeasibleSet` whenever `0 \le \omega_e`, `0 < \omega_u`, and `rhcFullFeasibleSet` is
nonempty. -/
theorem existsUnique_rhcFullOptimalControlSeq {H N : ℕ} {ωe ωu τ lc s₀ vMin vMax uMin uMax : ℝ}
    {ρ : ℕ → ℝ} {S : Finset ℕ} {pInit vInit : ℕ → ℝ} {γHat : ℕ → Fin 3 → ℝ}
    (hωe : 0 ≤ ωe) (hωu : 0 < ωu)
    (hne :
      (rhcFullFeasibleSet (H := H) N τ lc s₀ vMin vMax uMin uMax ρ S pInit vInit γHat).Nonempty) :
    ∃! UStar : Fin H → ℝ,
      UStar ∈ rhcFullFeasibleSet N τ lc s₀ vMin vMax uMin uMax ρ S pInit vInit γHat ∧
        IsMinOn (rhcCost N ωe ωu τ lc s₀ vMin uMin ρ pInit vInit γHat)
          (rhcFullFeasibleSet N τ lc s₀ vMin vMax uMin uMax ρ S pInit vInit γHat) UStar :=
  existsUnique_rhcOptimal_on_compact_convex hωe hωu τ lc s₀ vMin uMin ρ pInit vInit γHat hne
    (isCompact_rhcFullFeasibleSet N τ lc s₀ vMin vMax uMin uMax ρ S pInit vInit γHat)
    (convex_rhcFullFeasibleSet N τ lc s₀ vMin vMax uMin uMax ρ S pInit vInit γHat)

/-- Canonical receding-horizon optimal control sequence `U_1^*(k) \in \mathbb{R}^H` solving the
constrained QP on `rhcFeasibleSet` (defaulting to `0` if infeasible or degenerate). -/
noncomputable def rhcOptimalControlSeq {H : ℕ} (N : ℕ) (ωe ωu τ lc s₀ vMin vMax uMin uMax : ℝ)
    (ρ : ℕ → ℝ) (S : Finset ℕ) (pInit vInit : ℕ → ℝ) (γHat : ℕ → Fin 3 → ℝ) : Fin H → ℝ :=
  by classical exact
    if h : (rhcFeasibleSet (H := H) N τ lc s₀ vMin vMax uMin uMax ρ S pInit vInit γHat).Nonempty ∧
        0 ≤ ωe ∧ 0 < ωu then
      (existsUnique_rhcOptimalControlSeq h.2.1 h.2.2 h.1).exists.choose
    else 0

theorem rhcOptimalControlSeq_def {H : ℕ} (N : ℕ) (ωe ωu τ lc s₀ vMin vMax uMin uMax : ℝ)
    (ρ : ℕ → ℝ) (S : Finset ℕ) (pInit vInit : ℕ → ℝ) (γHat : ℕ → Fin 3 → ℝ) :
    rhcOptimalControlSeq (H := H) N ωe ωu τ lc s₀ vMin vMax uMin uMax ρ S pInit vInit γHat =
      by classical exact
        if h : (rhcFeasibleSet (H := H) N τ lc s₀ vMin vMax uMin uMax ρ S
            pInit vInit γHat).Nonempty ∧ 0 ≤ ωe ∧ 0 < ωu then
          (existsUnique_rhcOptimalControlSeq h.2.1 h.2.2 h.1).exists.choose
        else 0 := by rfl

/-- Applied receding-horizon first-step ego control input `u_1^*(k) = U_1^*(k)_0`. -/
noncomputable def rhcOptimalFirstInput (H N : ℕ) (ωe ωu τ lc s₀ vMin vMax uMin uMax : ℝ)
    (ρ : ℕ → ℝ) (S : Finset ℕ) (pInit vInit : ℕ → ℝ) (γHat : ℕ → Fin 3 → ℝ) : ℝ :=
  zohControlAt (rhcOptimalControlSeq (H := H) N ωe ωu τ lc s₀ vMin vMax uMin uMax ρ S
    pInit vInit γHat) 0

theorem rhcOptimalFirstInput_def (H N : ℕ) (ωe ωu τ lc s₀ vMin vMax uMin uMax : ℝ)
    (ρ : ℕ → ℝ) (S : Finset ℕ) (pInit vInit : ℕ → ℝ) (γHat : ℕ → Fin 3 → ℝ) :
    rhcOptimalFirstInput H N ωe ωu τ lc s₀ vMin vMax uMin uMax ρ S pInit vInit γHat =
      zohControlAt (rhcOptimalControlSeq (H := H) N ωe ωu τ lc s₀ vMin vMax uMin uMax ρ S
        pInit vInit γHat) 0 := by rfl

/-- Feasibility, global constrained optimality, and variational inequality satisfied by
`rhcOptimalControlSeq` whenever `0 \le \omega_e`, `0 < \omega_u`, and `rhcFeasibleSet` is
nonempty. -/
theorem rhcOptimalControlSeq_spec {H N : ℕ} {ωe ωu τ lc s₀ vMin vMax uMin uMax : ℝ}
    {ρ : ℕ → ℝ} {S : Finset ℕ} {pInit vInit : ℕ → ℝ} {γHat : ℕ → Fin 3 → ℝ}
    (hωe : 0 ≤ ωe) (hωu : 0 < ωu)
    (hne : (rhcFeasibleSet (H := H) N τ lc s₀ vMin vMax uMin uMax ρ S pInit vInit γHat).Nonempty) :
    let K := rhcFeasibleSet (H := H) N τ lc s₀ vMin vMax uMin uMax ρ S pInit vInit γHat
    let UStar := rhcOptimalControlSeq (H := H) N ωe ωu τ lc s₀ vMin vMax uMin uMax ρ S
      pInit vInit γHat
    UStar ∈ K ∧
      IsMinOn (rhcCost N ωe ωu τ lc s₀ vMin uMin ρ pInit vInit γHat) K UStar ∧
      ∀ U ∈ K, 0 ≤ rhcGradient N ωe ωu τ lc s₀ vMin uMin ρ pInit vInit γHat UStar ⬝ᵥ
        (U - UStar) := by
  have hcond : (rhcFeasibleSet (H := H) N τ lc s₀ vMin vMax uMin uMax ρ S
      pInit vInit γHat).Nonempty ∧ 0 ≤ ωe ∧ 0 < ωu := ⟨hne, hωe, hωu⟩
  have heq : rhcOptimalControlSeq (H := H) N ωe ωu τ lc s₀ vMin vMax uMin uMax ρ S
      pInit vInit γHat = (existsUnique_rhcOptimalControlSeq hωe hωu hne).exists.choose := by
    rw [rhcOptimalControlSeq_def]; split_ifs; rfl
  obtain ⟨hmem, hmin⟩ := (existsUnique_rhcOptimalControlSeq hωe hωu hne).exists.choose_spec
  rw [← heq] at hmem hmin
  exact ⟨hmem, hmin, (isMinOn_rhcCost_iff_variational_inequality hωe hωu.le τ lc s₀ vMin uMin
    ρ pInit vInit γHat
    (convex_rhcFeasibleSet N τ lc s₀ vMin vMax uMin uMax ρ S pInit vInit γHat) hmem).mp hmin⟩

/-- Uniqueness characterization: any constrained minimizer `U \in rhcFeasibleSet` of `rhcCost`
coincides with `rhcOptimalControlSeq` (`0 \le \omega_e`, `0 < \omega_u`). -/
theorem rhcOptimalControlSeq_eq_of_isMinOn {H N : ℕ} {ωe ωu τ lc s₀ vMin vMax uMin uMax : ℝ}
    {ρ : ℕ → ℝ} {S : Finset ℕ} {pInit vInit : ℕ → ℝ} {γHat : ℕ → Fin 3 → ℝ}
    (hωe : 0 ≤ ωe) (hωu : 0 < ωu) {U : Fin H → ℝ}
    (hU : U ∈ rhcFeasibleSet N τ lc s₀ vMin vMax uMin uMax ρ S pInit vInit γHat)
    (hmin : IsMinOn (rhcCost N ωe ωu τ lc s₀ vMin uMin ρ pInit vInit γHat)
      (rhcFeasibleSet N τ lc s₀ vMin vMax uMin uMax ρ S pInit vInit γHat) U) :
    rhcOptimalControlSeq N ωe ωu τ lc s₀ vMin vMax uMin uMax ρ S pInit vInit γHat = U := by
  have hspec := rhcOptimalControlSeq_spec hωe hωu ⟨U, hU⟩
  exact (existsUnique_rhcOptimalControlSeq hωe hωu ⟨U, hU⟩).unique ⟨hspec.1, hspec.2.1⟩ ⟨hU, hmin⟩

/-- Zero-delay observability of `rhcOptimalControlSeq` from `informationSet N p v t` when `1 \le N`
and `S \subseteq vehicleSet N`. -/
theorem rhcOptimalControlSeq_congr_of_informationSet_eq {T : Type*} {H N : ℕ} (hN : 1 ≤ N)
    {p₁ v₁ p₂ v₂ : ℕ → T → ℝ} {t : T} (ωe ωu τ lc s₀ vMin vMax uMin uMax : ℝ) (ρ : ℕ → ℝ)
    {S : Finset ℕ} (hS : S ⊆ vehicleSet N) (γHat : ℕ → Fin 3 → ℝ)
    (hI : informationSet N p₁ v₁ t = informationSet N p₂ v₂ t) :
    rhcOptimalControlSeq (H := H) N ωe ωu τ lc s₀ vMin vMax uMin uMax ρ S
        (fun j ↦ p₁ j t) (fun j ↦ v₁ j t) γHat =
      rhcOptimalControlSeq (H := H) N ωe ωu τ lc s₀ vMin vMax uMin uMax ρ S
        (fun j ↦ p₂ j t) (fun j ↦ v₂ j t) γHat := by
  have hK := rhcFeasibleSet_congr_of_informationSet_eq (H := H) hN τ lc s₀ vMin vMax uMin uMax
    ρ hS γHat hI
  have hJ : rhcCost (H := H) N ωe ωu τ lc s₀ vMin uMin ρ (fun j ↦ p₁ j t) (fun j ↦ v₁ j t) γHat =
      rhcCost (H := H) N ωe ωu τ lc s₀ vMin uMin ρ (fun j ↦ p₂ j t) (fun j ↦ v₂ j t) γHat :=
    funext fun U₁ ↦ rhcCost_congr_of_informationSet_eq ωe ωu τ lc s₀ vMin uMin ρ γHat U₁ hI
  by_cases hcond : (rhcFeasibleSet (H := H) N τ lc s₀ vMin vMax uMin uMax ρ S
      (fun j ↦ p₁ j t) (fun j ↦ v₁ j t) γHat).Nonempty ∧ 0 ≤ ωe ∧ 0 < ωu
  · obtain ⟨hne₁, hωe, hωu⟩ := hcond
    obtain ⟨hmem₂, hmin₂, _⟩ := rhcOptimalControlSeq_spec hωe hωu (hK ▸ hne₁)
    exact rhcOptimalControlSeq_eq_of_isMinOn hωe hωu (hK.symm ▸ hmem₂) (hJ ▸ hK ▸ hmin₂)
  · have hcond₂ : ¬ ((rhcFeasibleSet (H := H) N τ lc s₀ vMin vMax uMin uMax ρ S
        (fun j ↦ p₂ j t) (fun j ↦ v₂ j t) γHat).Nonempty ∧ 0 ≤ ωe ∧ 0 < ωu) := hK ▸ hcond
    rw [rhcOptimalControlSeq_def, rhcOptimalControlSeq_def]; split_ifs; rfl

/-- Admissibility `u_{\min} \le u_1^*(k) \le u_{\max}` of the applied first-step control input
`rhcOptimalFirstInput` when `0 < H`, `0 \le \omega_e`, `0 < \omega_u`, and `rhcFeasibleSet` is
nonempty. -/
theorem rhcOptimalFirstInput_mem_Icc {H N : ℕ} (hH : 0 < H)
    {ωe ωu τ lc s₀ vMin vMax uMin uMax : ℝ} {ρ : ℕ → ℝ} {S : Finset ℕ}
    {pInit vInit : ℕ → ℝ} {γHat : ℕ → Fin 3 → ℝ} (hωe : 0 ≤ ωe) (hωu : 0 < ωu)
    (hne : (rhcFeasibleSet (H := H) N τ lc s₀ vMin vMax uMin uMax ρ S pInit vInit γHat).Nonempty) :
    rhcOptimalFirstInput H N ωe ωu τ lc s₀ vMin vMax uMin uMax ρ S pInit vInit γHat ∈
      Set.Icc uMin uMax := by
  rw [rhcOptimalFirstInput_def, zohControlAt_of_lt _ hH]
  exact (rhcOptimalControlSeq_spec hωe hωu hne).1.1 ⟨0, hH⟩

/-- Zero-delay observability of `rhcOptimalFirstInput` from `informationSet N p v t` when `1 \le N`
and `S \subseteq vehicleSet N`. -/
theorem rhcOptimalFirstInput_congr_of_informationSet_eq {T : Type*} {N : ℕ} (H : ℕ) (hN : 1 ≤ N)
    {p₁ v₁ p₂ v₂ : ℕ → T → ℝ} {t : T} (ωe ωu τ lc s₀ vMin vMax uMin uMax : ℝ) (ρ : ℕ → ℝ)
    {S : Finset ℕ} (hS : S ⊆ vehicleSet N) (γHat : ℕ → Fin 3 → ℝ)
    (hI : informationSet N p₁ v₁ t = informationSet N p₂ v₂ t) :
    rhcOptimalFirstInput H N ωe ωu τ lc s₀ vMin vMax uMin uMax ρ S
        (fun j ↦ p₁ j t) (fun j ↦ v₁ j t) γHat =
      rhcOptimalFirstInput H N ωe ωu τ lc s₀ vMin vMax uMin uMax ρ S
        (fun j ↦ p₂ j t) (fun j ↦ v₂ j t) γHat := by
  rw [rhcOptimalFirstInput_def, rhcOptimalFirstInput_def,
    rhcOptimalControlSeq_congr_of_informationSet_eq hN ωe ωu τ lc s₀ vMin vMax uMin uMax
      ρ hS γHat hI]

end Papers.arxiv_2205_10673
