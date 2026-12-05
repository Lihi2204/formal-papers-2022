/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toru Kan, Rolando Magnanini, Michiaki
   Onodera, "The interior Backus problem: Local resolution in Hölder spaces", arXiv:2212.00413,
   https://arxiv.org/abs/2212.00413, DOI: https://doi.org/10.1016/j.jde.2023.10.050. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_00413.LinearizedApriori
public import Papers.arxiv_2212_00413.MeridianCutoff
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Nonlinear Gradient-Squared Operators $\mathcal{T}$ and $\tilde{\mathcal{T}}_\psi$

This module defines the closed-ball squared-gradient functional `gradSqClosedBall`, the
even-symmetry nonlinear operator `backusNonlinOp` ($\mathcal{T}[\varphi] = |\nabla v|^2$), and the
meridian-cutoff nonlinear operator `backusCutNonlinOp`
($\tilde{\mathcal{T}}_\psi[\varphi] = \mathcal{J}[|\nabla v|^2]$), establishes shared
$C^\alpha$/calculus product helpers and symmetry preservation for `gradSqClosedBall`, and proves
**Proposition 4.1** for $\mathcal{T}$. The corresponding estimates and axial symmetry for
$\tilde{\mathcal{T}}_\psi$ (**Proposition 4.3**) are proved in `NonlinearCutOperator.lean`.

## Main declarations

* `Papers.arxiv_2212_00413.gradSqClosedBall`: closed-ball squared Euclidean gradient
  $\sum_{k=1}^N (\partial_{x_k} v)^2$ on $\overline{B}$, equal to
  $\|\mathrm{fderivWithin}\ \mathbb{R}\ v\ \overline{B}\ x\|^2$ for $v \in C^1(\overline{B})$.
* `Papers.arxiv_2212_00413.backusNonlinOp`: $\mathcal{T}[\varphi] = |\nabla v|^2$ where $v$
  solves the oblique-derivative equator problem with data $(\varphi, 0)$.
* `Papers.arxiv_2212_00413.backusCutNonlinOp`: $\tilde{\mathcal{T}}_\psi[\varphi] =
  \mathcal{J}[|\nabla v|^2]$ where $v$ solves the oblique-derivative equator problem with data
  $(\varphi, \mathrm{liftEquatorialFn}\,\psi)$.
* `Papers.arxiv_2212_00413.isEvenLast_gradSqClosedBall_of_isOddLast`,
  `Papers.arxiv_2212_00413.isAxiallySymmetric_gradSqClosedBall_of_isAxiallySymmetric`:
  even-reflection and axial symmetry preservation under `gradSqClosedBall`.
* `Papers.arxiv_2212_00413.exists_backusNonlinOp_estimates`: **Proposition 4.1**.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2212.00413`) Section 4.1:
 (Proposition 4.1).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_00413

open Filter Metric Set Topology
open scoped ContDiff NNReal

variable {N : ℕ}

local notation "Euc" => fun n ↦ EuclideanSpace ℝ (Fin n)

/-! ### Closed-Ball Squared Gradient and Nonlinear Operators -/

/-- Squared Euclidean gradient of $v$ on the closed unit ball $\overline{B}$, computed via
closed-ball first-order partial derivatives $\sum_{k=1}^N (\partial_{x_k} v)^2$. -/
def gradSqClosedBall (v : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∑ k : Fin N, (multiDerivWithin (Pi.single k 1) v (Metric.closedBall 0 1) x) ^ 2

theorem gradSqClosedBall_def (v : EuclideanSpace ℝ (Fin N) → ℝ) :
    gradSqClosedBall v = fun x ↦
      ∑ k : Fin N, (multiDerivWithin (Pi.single k 1) v (Metric.closedBall 0 1) x) ^ 2 := by rfl

@[simp]
theorem gradSqClosedBall_apply (v : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    gradSqClosedBall v x =
      ∑ k : Fin N, (multiDerivWithin (Pi.single k 1) v (Metric.closedBall 0 1) x) ^ 2 := by rfl

theorem gradSqClosedBall_congr {u v : EuclideanSpace ℝ (Fin N) → ℝ}
    (h : Set.EqOn u v (Metric.closedBall 0 1)) :
    Set.EqOn (gradSqClosedBall u) (gradSqClosedBall v) (Metric.closedBall 0 1) := by
  intro x hx
  simp only [gradSqClosedBall_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [multiDerivWithin_congr (Pi.single k 1) h hx]

theorem gradSqClosedBall_eq_norm_fderivWithin_sq {v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hv : ContDiffOn ℝ 1 v (Metric.closedBall 0 1))
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Metric.closedBall 0 1) :
    gradSqClosedBall v x = ‖fderivWithin ℝ v (Metric.closedBall 0 1) x‖ ^ 2 := by
  rw [gradSqClosedBall_apply, norm_sq_clm_eq_sum_single]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [multiDerivWithin_closedBall_single k one_pos hv hx]

theorem gradSqClosedBall_eq_norm_fderiv_sq {v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hv : ContDiffOn ℝ 1 v (Metric.closedBall 0 1))
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Metric.ball 0 1) :
    gradSqClosedBall v x = ‖fderiv ℝ v x‖ ^ 2 := by
  rw [gradSqClosedBall_eq_norm_fderivWithin_sq hv (ball_subset_closedBall hx)]
  have h1 : fderivWithin ℝ v (Metric.closedBall 0 1) x = fderiv ℝ v x := by
    rw [fderivWithin_congr_set
      (Filter.eventuallyEqSet_univ.mpr (Metric.closedBall_mem_nhds_of_mem hx)),
      fderivWithin_univ]
  rw [h1]

/-- The even-symmetry nonlinear operator $\mathcal{T}[\varphi] = |\nabla v|^2$, where $v$ is the
canonical solution of the linearized oblique-derivative equator problem with data $(\varphi, 0)$. -/
def backusNonlinOp (hN : 3 ≤ N) (φ : EuclideanSpace ℝ (Fin N) → ℝ) :
    EuclideanSpace ℝ (Fin N) → ℝ :=
  gradSqClosedBall (obliqueEquatorSol hN φ (fun _ ↦ 0))

theorem backusNonlinOp_def (hN : 3 ≤ N) (φ : EuclideanSpace ℝ (Fin N) → ℝ) :
    backusNonlinOp hN φ = gradSqClosedBall (obliqueEquatorSol hN φ (fun _ ↦ 0)) := by rfl

/-- The meridian-cutoff nonlinear operator $\tilde{\mathcal{T}}_\psi[\varphi] =
\mathcal{J}[|\nabla v|^2]$, where $v$ is the canonical solution of the linearized oblique-derivative
equator problem with data $(\varphi, \mathrm{liftEquatorialFn}\,\psi)$. -/
def backusCutNonlinOp (hN : 3 ≤ N) (ψ : EuclideanSpace ℝ (Fin (N - 1)) → ℝ)
    (φ : EuclideanSpace ℝ (Fin N) → ℝ) : EuclideanSpace ℝ (Fin N) → ℝ :=
  meridianCutOp (by omega) (gradSqClosedBall (obliqueEquatorSol hN φ (liftEquatorialFn ψ)))

theorem backusCutNonlinOp_def (hN : 3 ≤ N) (ψ : EuclideanSpace ℝ (Fin (N - 1)) → ℝ)
    (φ : EuclideanSpace ℝ (Fin N) → ℝ) :
    backusCutNonlinOp hN ψ φ =
      meridianCutOp (by omega)
        (gradSqClosedBall (obliqueEquatorSol hN φ (liftEquatorialFn ψ))) := by rfl

theorem backusNonlinOp_congr (hN : 3 ≤ N) {φ₁ φ₂ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hφ₁ : ContinuousOn φ₁ (Metric.sphere 0 1))
    (h : Set.EqOn φ₁ φ₂ (Metric.closedBall 0 1)) :
    Set.EqOn (backusNonlinOp hN φ₁) (backusNonlinOp hN φ₂) (Metric.closedBall 0 1) :=
  gradSqClosedBall_congr
    (obliqueEquatorSol_congr_closedBall hN hφ₁ continuousOn_const h fun _ _ ↦ rfl)

theorem backusCutNonlinOp_congr (hN : 3 ≤ N) {ψ : EuclideanSpace ℝ (Fin (N - 1)) → ℝ}
    (hψ : ContinuousOn ψ (Metric.sphere 0 1))
    {φ₁ φ₂ : EuclideanSpace ℝ (Fin N) → ℝ} (hφ₁ : ContinuousOn φ₁ (Metric.sphere 0 1))
    (h : Set.EqOn φ₁ φ₂ (Metric.closedBall 0 1)) :
    Set.EqOn (backusCutNonlinOp hN ψ φ₁) (backusCutNonlinOp hN ψ φ₂) (Metric.closedBall 0 1) := by
  have hψ_eq : ContinuousOn (liftEquatorialFn ψ) (unitEquator (by omega)) := by
    have hcomp : ContinuousOn (ψ ∘ (equatorialProjCLM (N := N))) (unitEquator (by omega)) :=
      hψ.comp (equatorialProjCLM (N := N)).continuous.continuousOn fun x hx ↦ by
        obtain ⟨hx_s, hx_0⟩ := (mem_unitEquator_iff (by omega)).mp hx
        rw [equatorialProjCLM_apply, mem_sphere_zero_iff_norm]
        have hsq := norm_sq_eq_equatorialProj_add_lastCoord (by omega) x
        rw [mem_sphere_zero_iff_norm.mp hx_s, hx_0] at hsq
        nlinarith [norm_nonneg (equatorialProj x)]
    exact hcomp.congr fun x _ ↦ by
      rw [liftEquatorialFn_apply, Function.comp_apply, equatorialProjCLM_apply]
  have hsol := obliqueEquatorSol_congr_closedBall hN hφ₁ hψ_eq h fun _ _ ↦ rfl
  have hg := gradSqClosedBall_congr hsol
  intro x hx
  rw [backusCutNonlinOp_def, backusCutNonlinOp_def, meridianCutOp_apply, meridianCutOp_apply,
    hg hx]
  have hcl_mem : equatorialCircleLift (by omega) x ∈ Metric.closedBall 0 1 :=
    sphere_subset_closedBall (equatorialCircleLift_mem_sphere (by omega)
      ((abs_lastCoord_le_norm (by omega) x).trans (mem_closedBall_zero_iff.mp hx)))
  rw [hg hcl_mem]

/-! ### Elementary Calculus and $C^\alpha$ Product Helpers -/

/-- The pointwise product of two $C^\alpha(\overline{B})$ functions belongs to
$C^\alpha(\overline{B})$, with submultiplicative Hölder norm. -/
theorem memCkHolderClosedBall_zero_mul_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {u v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : MemCkHolderClosedBall 1 0 α u) (hv : MemCkHolderClosedBall 1 0 α v) :
    MemCkHolderClosedBall 1 0 α (fun x ↦ u x * v x) ∧
      holderNormOn α (Metric.closedBall 0 1) (fun x ↦ u x * v x) ≤
        holderNormOn α (Metric.closedBall 0 1) u * holderNormOn α (Metric.closedBall 0 1) v := by
  let α' : ℝ≥0 := ⟨α, hα0.le⟩
  obtain ⟨Ku, hKu⟩ := (memCkHolderClosedBall_zero_iff hα0 hα1).mp hu
  obtain ⟨Kv, hKv⟩ := (memCkHolderClosedBall_zero_iff hα0 hα1).mp hv
  have hcpt := isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) 1
  have hu_b := bddAbove_abs_image_of_continuousOn hcpt (hKu.continuousOn hα0)
  have hv_b := bddAbove_abs_image_of_continuousOn hcpt (hKv.continuousOn hα0)
  let M : ℝ := supNormOn (Metric.closedBall 0 1) u * Kv + supNormOn (Metric.closedBall 0 1) v * Ku
  have hM : 0 ≤ M := add_nonneg
    (mul_nonneg (supNormOn_nonneg _ _) Kv.coe_nonneg)
    (mul_nonneg (supNormOn_nonneg _ _) Ku.coe_nonneg)
  have hmul : HolderOnWith M.toNNReal α' (fun x ↦ u x * v x) (Metric.closedBall 0 1) :=
    holderOnWith_of_forall_abs_sub_le (α := α') hM fun x hx y hy ↦ by
      have hsplit : u x * v x - u y * v y = u x * (v x - v y) + (u x - u y) * v y := by ring
      rw [hsplit]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, add_mul, mul_assoc, mul_assoc]
      refine add_le_add ?_ ?_
      · exact mul_le_mul (abs_le_supNormOn hu_b hx)
          (by simpa [Real.dist_eq, α'] using hKv.dist_le hx hy)
          (abs_nonneg _) (supNormOn_nonneg _ _)
      · rw [mul_comm (supNormOn _ v)]
        exact mul_le_mul (by simpa [Real.dist_eq, α'] using hKu.dist_le hx hy)
          (abs_le_supNormOn hv_b hy) (abs_nonneg _)
          (mul_nonneg Ku.coe_nonneg (Real.rpow_nonneg dist_nonneg α))
  exact ⟨(memCkHolderClosedBall_zero_iff hα0 hα1).mpr ⟨M.toNNReal, hmul⟩,
    holderNormOn_mul_le (α := α') hα0 hu_b hv_b ⟨Ku, hKu⟩ ⟨Kv, hKv⟩⟩

/-- Every first-order closed-ball partial derivative of $u \in C^{1+\alpha}(\overline{B})$ belongs
to $C^\alpha(\overline{B})$ with norm bounded by $|u|_{1+\alpha,\overline{B}}$. -/
theorem memCkHolderClosedBall_zero_of_one_deriv {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : MemCkHolderClosedBall 1 1 α u) (k : Fin N) :
    MemCkHolderClosedBall 1 0 α (multiDerivWithin (Pi.single k 1) u (Metric.closedBall 0 1)) ∧
      holderNormOn α (Metric.closedBall 0 1)
        (multiDerivWithin (Pi.single k 1) u (Metric.closedBall 0 1)) ≤ ckHolderNorm 1 1 α u := by
  obtain ⟨_, _, _, hH⟩ := (memCkHolderClosedBall_def 1 1 α u).mp hu
  have hmem : MemCkHolderClosedBall 1 0 α
      (multiDerivWithin (Pi.single k 1) u (Metric.closedBall 0 1)) :=
    (memCkHolderClosedBall_zero_iff hα0 hα1).mpr
      (hH hα0 (Pi.single k 1) (mem_multiIndicesEq.mpr (multiOrder_single k 1)))
  refine ⟨hmem, ?_⟩
  rw [ckHolderNorm_one_order_of_pos 1 hα0]
  have hle_sum : holderNormOn α (Metric.closedBall 0 1)
        (multiDerivWithin (Pi.single k 1) u (Metric.closedBall 0 1)) ≤
      ∑ i : Fin N, holderNormOn α (Metric.closedBall 0 1)
        (multiDerivWithin (Pi.single i 1) u (Metric.closedBall 0 1)) :=
    Finset.single_le_sum
      (f := fun i : Fin N ↦
        holderNormOn α (Metric.closedBall 0 1)
          (multiDerivWithin (Pi.single i 1) u (Metric.closedBall 0 1)))
      (fun _ _ ↦ holderNormOn_nonneg _ _ _) (Finset.mem_univ k)
  linarith [supNormOn_nonneg (Metric.closedBall (0 : Euc N) 1) u]

/-- The last coordinate function $x \mapsto x_N$ lies in $C^\alpha(\overline{B})$ with Hölder norm
at most $1 + 2^{1-\alpha}$. -/
theorem memCkHolderClosedBall_zero_lastCoord (hN : 1 ≤ N) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    MemCkHolderClosedBall 1 0 α (lastCoord hN) ∧
      holderNormOn α (Metric.closedBall 0 1) (lastCoord hN) ≤ 1 + (2 : ℝ) ^ (1 - α) := by
  let α' : ℝ≥0 := ⟨α, hα0.le⟩
  have hH : HolderOnWith ((2 : ℝ) ^ (1 - α)).toNNReal α'
      (lastCoord hN) (Metric.closedBall 0 1) :=
    holderOnWith_of_forall_abs_sub_le (α := α') (by positivity) fun x hx y hy ↦ by
      have hlc : |lastCoord hN x - lastCoord hN y| ≤ dist x y := by
        rw [← lastCoordCLM_apply, ← lastCoordCLM_apply, ← map_sub, lastCoordCLM_apply,
          dist_eq_norm]
        exact abs_lastCoord_le_norm hN (x - y)
      change |lastCoord hN x - lastCoord hN y| ≤ (2 : ℝ) ^ (1 - α) * dist x y ^ α
      rcases eq_or_ne (dist x y) 0 with hd0 | hd_ne
      · rw [hd0, Real.zero_rpow hα0.ne', mul_zero]
        exact hlc.trans_eq hd0
      · have hd_pos : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm hd_ne)
        have hd2 : dist x y ≤ 2 :=
          (dist_triangle x 0 y).trans ((add_le_add (mem_closedBall.mp hx)
            (mem_closedBall'.mp hy)).trans_eq (by norm_num))
        calc |lastCoord hN x - lastCoord hN y|
            ≤ dist x y := hlc
          _ = dist x y ^ ((1 - α) + α) := by rw [sub_add_cancel, Real.rpow_one]
          _ = dist x y ^ (1 - α) * dist x y ^ α := Real.rpow_add hd_pos (1 - α) α
          _ ≤ (2 : ℝ) ^ (1 - α) * dist x y ^ α :=
              mul_le_mul_of_nonneg_right (Real.rpow_le_rpow dist_nonneg hd2 (by linarith))
                (Real.rpow_nonneg dist_nonneg α)
  refine ⟨(memCkHolderClosedBall_zero_iff hα0 hα1).mpr ⟨_, hH⟩, ?_⟩
  rw [holderNormOn_def]
  have hsup : supNormOn (Metric.closedBall 0 1) (lastCoord hN) ≤ 1 :=
    supNormOn_le_of_forall zero_le_one fun x hx ↦
      (abs_lastCoord_le_norm hN x).trans (mem_closedBall_zero_iff.mp hx)
  have hsem : holderSeminormOn α (Metric.closedBall 0 1) (lastCoord hN) ≤ (2 : ℝ) ^ (1 - α) :=
    (holderSeminormOn_le_of_holderOnWith hH).trans_eq (Real.coe_toNNReal _ (by positivity))
  linarith

private theorem contDiffOn_one_closedBall_of_fderiv_eqOn_local
    {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {P : Fin N → EuclideanSpace ℝ (Fin N) → ℝ}
    (hu_cd : ContDiffOn ℝ 1 u (Metric.ball 0 1))
    (hu_c : ContinuousOn u (Metric.closedBall 0 1))
    (hP_c : ∀ i : Fin N, ContinuousOn (P i) (Metric.closedBall 0 1))
    (hP_eq : ∀ i : Fin N, ∀ y ∈ Metric.ball 0 1,
      fderiv ℝ u y (EuclideanSpace.single i 1) = P i y) :
    ContDiffOn ℝ 1 u (Metric.closedBall 0 1) ∧
      ∀ i : Fin N, ∀ x ∈ Metric.closedBall 0 1,
        multiDerivWithin (Pi.single i 1) u (Metric.closedBall 0 1) x = P i x := by
  let E := EuclideanSpace ℝ (Fin N)
  have hcd : ContDiffOn ℝ 1 u (Metric.closedBall 0 1) := by
    refine contDiffOn_closedBall_of_continuous_iteratedFDeriv one_pos hu_cd hu_c fun m hm ↦ ?_
    interval_cases m
    · refine ⟨fun x ↦ (continuousMultilinearCurryFin0 ℝ E ℝ).symm (u x),
        (continuousMultilinearCurryFin0 ℝ E ℝ).symm.continuous.comp_continuousOn hu_c,
        fun y _ ↦ by ext v; simp⟩
    · let L : E → (E →L[ℝ] ℝ) := fun x ↦ ∑ i : Fin N, P i x • PiLp.proj 2 (fun _ : Fin N ↦ ℝ) i
      have hL_c : ContinuousOn L (Metric.closedBall 0 1) :=
        continuousOn_finsetSum Finset.univ fun i _ ↦ (hP_c i).smul continuousOn_const
      refine ⟨fun x ↦ (continuousMultilinearCurryFin1 ℝ E ℝ).symm (L x),
        (continuousMultilinearCurryFin1 ℝ E ℝ).symm.continuous.comp_continuousOn hL_c,
        fun y hy ↦ ?_⟩
      ext v
      have hv0 : v 0 = ∑ i : Fin N, v 0 i • EuclideanSpace.single i (1 : ℝ) :=
        PiLp.ext fun j ↦ by
          change v 0 j = (∑ i : Fin N, v 0 i • EuclideanSpace.single i (1 : ℝ)) j
          simp [Pi.single_apply]
      simp only [continuousMultilinearCurryFin1_symm_apply, iteratedFDeriv_one_apply, L]
      conv_rhs => rw [hv0, map_sum]
      simp only [sum_apply, smul_apply, map_smul, smul_eq_mul, hP_eq _ y hy]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  refine ⟨hcd, fun i x hx ↦ ?_⟩
  exact eqOn_closedBall_of_ball one_pos
    (continuousOn_multiDerivWithin (Pi.single i 1) (by rw [multiOrder_single]) one_pos hcd)
    (hP_c i) (fun y hy ↦ by
      dsimp only
      rw [multiDerivWithin_closedBall_eq_multiDeriv _ _ hy, multiDeriv_single, hP_eq i y hy]) hx

private theorem memCkHolderClosedBall_one_of_partial_eq {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {P : Fin N → EuclideanSpace ℝ (Fin N) → ℝ}
    (hu_cd : ContDiffOn ℝ 1 u (Metric.ball 0 1))
    (hu_c : ContinuousOn u (Metric.closedBall 0 1))
    (hP_mem : ∀ i : Fin N, MemCkHolderClosedBall 1 0 α (P i))
    (hP_eq : ∀ i : Fin N, ∀ y ∈ Metric.ball 0 1,
      fderiv ℝ u y (EuclideanSpace.single i 1) = P i y) :
    MemCkHolderClosedBall 1 1 α u ∧
      ckHolderNorm 1 1 α u =
        supNormOn (Metric.closedBall 0 1) u +
          ∑ i : Fin N, holderNormOn α (Metric.closedBall 0 1) (P i) := by
  have hP_c : ∀ i : Fin N, ContinuousOn (P i) (Metric.closedBall 0 1) := fun i ↦
    ((memCkHolderClosedBall_def 1 0 α (P i)).mp (hP_mem i)).2.2.1.continuousOn
  obtain ⟨hcd, hder⟩ := contDiffOn_one_closedBall_of_fderiv_eqOn_local hu_cd hu_c hP_c hP_eq
  have hmem : MemCkHolderClosedBall 1 1 α u := by
    refine (memCkHolderClosedBall_def 1 1 α u).mpr ⟨hα0.le, hα1, hcd, fun hα γ hγ ↦ ?_⟩
    rw [multiIndicesEq_one_eq_image, Finset.mem_image] at hγ
    obtain ⟨i, _, rfl⟩ := hγ
    obtain ⟨K, hK⟩ := (memCkHolderClosedBall_zero_iff hα0 hα1).mp (hP_mem i)
    refine ⟨K, fun x hx y hy ↦ ?_⟩
    rw [hder i x hx, hder i y hy]
    exact hK x hx y hy
  refine ⟨hmem, ?_⟩
  rw [ckHolderNorm_one_order_of_pos 1 hα0]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ holderNormOn_congr fun x hx ↦ hder i x hx

/-- On the open unit ball, the last-coordinate first-order multi-index derivative of a $C^2(B)$
function coincides with `partialLastClosedBall`. -/
theorem multiDeriv_single_eq_partialLastClosedBall (hN : 1 ≤ N)
    {v : EuclideanSpace ℝ (Fin N) → ℝ} (hv_cd : ContDiffOn ℝ 2 v (Metric.ball 0 1))
    {y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ Metric.ball 0 1) :
    multiDeriv (Pi.single (lastIdx hN) 1) v y = partialLastClosedBall hN v y := by
  have hdiff : DifferentiableAt ℝ v y :=
    ((hv_cd.of_le one_le_two).differentiableOn one_ne_zero y hy).differentiableAt
      (isOpen_ball.mem_nhds hy)
  rw [partialLastClosedBall_of_mem_ball hN v hy, deriv_add_smul_eLast_eq_fderiv hN hdiff,
    eLast_def, ← multiDeriv_single]

/-- On the open unit ball, the $j$-th partial derivative of the closed-ball $k$-th partial
derivative of a $C^2(B)$ function equals the second-order multi-index derivative
`multiDeriv (Pi.single k 1 + Pi.single j 1) v`. -/
theorem fderiv_multiDerivWithin_single_eq_add_single {v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hv_cd : ContDiffOn ℝ 2 v (Metric.ball 0 1)) (k j : Fin N)
    {y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ Metric.ball 0 1) :
    fderiv ℝ (multiDerivWithin (Pi.single k 1) v (Metric.closedBall 0 1)) y
        (EuclideanSpace.single j 1) =
      multiDeriv (Pi.single k 1 + Pi.single j 1) v y := by
  have hev : multiDerivWithin (Pi.single k 1) v (Metric.closedBall 0 1) =ᶠ[𝓝 y]
      multiDeriv (Pi.single k 1) v := by
    filter_upwards [isOpen_ball.mem_nhds hy] with z hz
    exact multiDerivWithin_closedBall_eq_multiDeriv _ v hz
  rw [hev.fderiv_eq, ← multiDeriv_add_single (Pi.single k 1) j
    (by rw [multiOrder_single]; exact hv_cd.contDiffAt (isOpen_ball.mem_nhds hy))]

/-- If $v \in C^2(B)$, then every closed-ball first-order partial derivative of $v$ is $C^1(B)$. -/
theorem contDiffOn_one_ball_multiDerivWithin_single {v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hv_cd : ContDiffOn ℝ 2 v (Metric.ball 0 1)) (k : Fin N) :
    ContDiffOn ℝ 1 (multiDerivWithin (Pi.single k 1) v (Metric.closedBall 0 1))
      (Metric.ball 0 1) := by
  have hcd_m : ContDiffOn ℝ 1 (multiDeriv (Pi.single k 1) v) (Metric.ball 0 1) := by
    let ev := ContinuousMultilinearMap.apply ℝ
      (fun _ : Fin (multiOrder (Pi.single k 1)) ↦ Euc N) ℝ (multiIndexTuple (Pi.single k 1))
    have hiter : ContDiffOn ℝ 1 (iteratedFDeriv ℝ (multiOrder (Pi.single k 1)) v)
        (Metric.ball 0 1) := by
      rw [multiOrder_single]
      intro z hz
      exact ((hv_cd.contDiffAt (isOpen_ball.mem_nhds hz)).iteratedFDeriv_right
        (by norm_num : (1 : ℕ∞ω) + (1 : ℕ) ≤ 2)).contDiffWithinAt
    exact (ev.contDiff.contDiffOn.comp hiter (Set.mapsTo_univ _ _)).congr fun z _ ↦ by
      rw [Function.comp_apply, multiDeriv_def]
      rfl
  exact hcd_m.congr fun z hz ↦ multiDerivWithin_closedBall_eq_multiDeriv _ v hz

/-- On the open unit ball, the mixed second-order partial $\partial_{x_k} \partial_{x_N} v$
of a $C^2(B)$ function equals the closed-ball $k$-th partial derivative of
`partialLastClosedBall hN v`. -/
theorem multiDeriv_add_single_last_eq_deriv_partialLast (hN : 1 ≤ N)
    {v : EuclideanSpace ℝ (Fin N) → ℝ} (hv_cd : ContDiffOn ℝ 2 v (Metric.ball 0 1)) (k : Fin N)
    {y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ Metric.ball 0 1) :
    multiDeriv (Pi.single k 1 + Pi.single (lastIdx hN) 1) v y =
      multiDerivWithin (Pi.single k 1) (partialLastClosedBall hN v) (Metric.closedBall 0 1) y := by
  have hev : multiDeriv (Pi.single (lastIdx hN) 1) v =ᶠ[𝓝 y] partialLastClosedBall hN v := by
    filter_upwards [isOpen_ball.mem_nhds hy] with z hz
    exact multiDeriv_single_eq_partialLastClosedBall hN hv_cd hz
  rw [add_comm, multiDeriv_add_single (Pi.single (lastIdx hN) 1) k
      (by rw [multiOrder_single]; exact hv_cd.contDiffAt (isOpen_ball.mem_nhds hy)),
    hev.fderiv_eq, ← multiDeriv_single, ← multiDerivWithin_closedBall_eq_multiDeriv _ _ hy]

private theorem eqDeriv_eq_lastCoord_mul_divLastCoord_deriv (hN : 2 ≤ N)
    {v : EuclideanSpace ℝ (Fin N) → ℝ}
    (_hv_cd : ContDiffOn ℝ 1 v (Metric.closedBall 0 1))
    (hω_cd : ContDiffOn ℝ 1 (divLastCoord (by omega) v) (Metric.closedBall 0 1))
    (hv_eq : ∀ x ∈ Metric.closedBall 0 1, lastCoord (by omega) x = 0 → v x = 0)
    (i : Fin (N - 1)) {y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ Metric.ball 0 1) :
    multiDerivWithin (Pi.single ⟨i.1, by omega⟩ 1) v (Metric.closedBall 0 1) y =
      lastCoord (by omega) y *
        multiDerivWithin (Pi.single ⟨i.1, by omega⟩ 1) (divLastCoord (by omega) v)
          (Metric.closedBall 0 1) y := by
  have hN1 : 1 ≤ N := by omega
  let idx : Fin N := ⟨i.1, by omega⟩
  have hne : idx ≠ lastIdx hN1 := by
    intro h; have := congrArg Fin.val h; rw [lastIdx_val] at this; dsimp [idx] at this; omega
  have hev : v =ᶠ[𝓝 y] fun z ↦ lastCoord hN1 z * divLastCoord hN1 v z := by
    filter_upwards [isOpen_ball.mem_nhds hy] with z hz
    exact eq_lastCoord_mul_divLastCoord hN1 hv_eq (ball_subset_closedBall hz)
  have hdiff_lc : DifferentiableAt ℝ (lastCoord hN1) y := by
    have : lastCoord hN1 = ⇑(lastCoordCLM hN1) := funext fun z ↦ (lastCoordCLM_apply hN1 z).symm
    rw [this]; exact (lastCoordCLM hN1).differentiableAt
  have hdiff_ω : DifferentiableAt ℝ (divLastCoord hN1 v) y :=
    ((hω_cd.mono ball_subset_closedBall).differentiableOn one_ne_zero y hy).differentiableAt
      (isOpen_ball.mem_nhds hy)
  have hlc_der : fderiv ℝ (lastCoord hN1) y (EuclideanSpace.single ⟨i.1, by omega⟩ 1) = 0 := by
    have : lastCoord hN1 = ⇑(lastCoordCLM hN1) := funext fun z ↦ (lastCoordCLM_apply hN1 z).symm
    rw [this, (lastCoordCLM hN1).fderiv, lastCoordCLM_apply, lastCoord_single_ne hN1 hne]
  rw [multiDerivWithin_closedBall_eq_multiDeriv _ _ hy, multiDeriv_single, hev.fderiv_eq,
    fderiv_fun_mul hdiff_lc hdiff_ω]
  simp only [add_apply, smul_apply, smul_eq_mul, hlc_der, mul_zero, add_zero]
  rw [multiDerivWithin_closedBall_eq_multiDeriv _ _ hy, multiDeriv_single]

/-! ### Bilinear $C^{1+\alpha}(\overline{B})$ Product Lemma for Odd Solutions (Prop. 4.1 Core) -/

/-- Bilinear core of Proposition 4.1: for two functions $w_1, w_2 \in C^{1+\alpha}(\overline{B})
\cap C^2(B)$ vanishing on $\{x_N = 0\}$ with $\partial_{x_N} w_m \in C^{1+\alpha}(\overline{B})$
and $x_N D^2_{x'} w_m \in C^\alpha(\overline{B})$, the inner product $\nabla w_1 \cdot \nabla w_2$
lies in $C^{1+\alpha}(\overline{B})$ with an explicit bilinear bound. -/
private theorem memCkHolderClosedBall_one_gradInner_of_vanish_equator (hN : 2 ≤ N) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {w₁ w₂ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hw₁_mem : MemCkHolderClosedBall 1 1 α w₁) (hw₂_mem : MemCkHolderClosedBall 1 1 α w₂)
    (hw₁_cd2 : ContDiffOn ℝ 2 w₁ (Metric.ball 0 1))
    (hw₂_cd2 : ContDiffOn ℝ 2 w₂ (Metric.ball 0 1))
    (hw₁_p : MemCkHolderClosedBall 1 1 α (partialLastClosedBall (by omega) w₁))
    (hw₂_p : MemCkHolderClosedBall 1 1 α (partialLastClosedBall (by omega) w₂))
    (hw₁_h : ∀ i j : Fin (N - 1),
      MemCkHolderClosedBall 1 0 α (weightedEqHessExt (by omega) w₁ i j))
    (hw₂_h : ∀ i j : Fin (N - 1),
      MemCkHolderClosedBall 1 0 α (weightedEqHessExt (by omega) w₂ i j))
    (hw₁_0 : ∀ x ∈ Metric.closedBall 0 1, lastCoord (by omega) x = 0 → w₁ x = 0)
    (hw₂_0 : ∀ x ∈ Metric.closedBall 0 1, lastCoord (by omega) x = 0 → w₂ x = 0) :
    let gradInner : Euc N → ℝ := fun x ↦
      ∑ k : Fin N, multiDerivWithin (Pi.single k 1) w₁ (Metric.closedBall 0 1) x *
        multiDerivWithin (Pi.single k 1) w₂ (Metric.closedBall 0 1) x
    let E₁ : ℝ := ckHolderNorm 1 1 α w₁ +
      ckHolderNorm 1 1 α (partialLastClosedBall (by omega) w₁) +
      weightedEqHessHolderNorm (by omega) α w₁
    let E₂ : ℝ := ckHolderNorm 1 1 α w₂ +
      ckHolderNorm 1 1 α (partialLastClosedBall (by omega) w₂) +
      weightedEqHessHolderNorm (by omega) α w₂
    MemCkHolderClosedBall 1 1 α gradInner ∧
      ckHolderNorm 1 1 α gradInner ≤
        (3 + 2 * 2 ^ (1 - α) * (N : ℝ) + 4 * (N : ℝ)) * E₁ * E₂ := by
  have hN1 : 1 ≤ N := by omega
  set S : Set (Euc N) := Metric.closedBall 0 1
  let E₁ : ℝ := ckHolderNorm 1 1 α w₁ +
    ckHolderNorm 1 1 α (partialLastClosedBall hN1 w₁) + weightedEqHessHolderNorm hN1 α w₁
  let E₂ : ℝ := ckHolderNorm 1 1 α w₂ +
    ckHolderNorm 1 1 α (partialLastClosedBall hN1 w₂) + weightedEqHessHolderNorm hN1 α w₂
  have hh₁_nn : 0 ≤ weightedEqHessHolderNorm hN1 α w₁ := by
    rw [weightedEqHessHolderNorm_def]
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ holderNormOn_nonneg _ _ _
  have hh₂_nn : 0 ≤ weightedEqHessHolderNorm hN1 α w₂ := by
    rw [weightedEqHessHolderNorm_def]
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ holderNormOn_nonneg _ _ _
  have hE₁_nn : 0 ≤ E₁ :=
    add_nonneg (add_nonneg (ckHolderNorm_nonneg _ _ _ _) (ckHolderNorm_nonneg _ _ _ _)) hh₁_nn
  have hE₂_nn : 0 ≤ E₂ :=
    add_nonneg (add_nonneg (ckHolderNorm_nonneg _ _ _ _) (ckHolderNorm_nonneg _ _ _ _)) hh₂_nn
  have hw₁_cd1 : ContDiffOn ℝ 1 w₁ S := ((memCkHolderClosedBall_def 1 1 α w₁).mp hw₁_mem).2.2.1
  have hw₂_cd1 : ContDiffOn ℝ 1 w₂ S := ((memCkHolderClosedBall_def 1 1 α w₂).mp hw₂_mem).2.2.1
  let ω₁ : Euc N → ℝ := divLastCoord hN1 w₁
  let ω₂ : Euc N → ℝ := divLastCoord hN1 w₂
  have hω₁_mem : MemCkHolderClosedBall 1 1 α ω₁ :=
    memCkHolderClosedBall_divLastCoord_of_partialLastClosedBall hN1 hw₁_cd1 hw₁_p hw₁_0
  have hω₂_mem : MemCkHolderClosedBall 1 1 α ω₂ :=
    memCkHolderClosedBall_divLastCoord_of_partialLastClosedBall hN1 hw₂_cd1 hw₂_p hw₂_0
  have hω₁_norm : ckHolderNorm 1 1 α ω₁ ≤ ckHolderNorm 1 1 α (partialLastClosedBall hN1 w₁) :=
    ckHolderNorm_divLastCoord_le_partialLastClosedBall hN1 hw₁_cd1 hw₁_p hw₁_0
  have hω₂_norm : ckHolderNorm 1 1 α ω₂ ≤ ckHolderNorm 1 1 α (partialLastClosedBall hN1 w₂) :=
    ckHolderNorm_divLastCoord_le_partialLastClosedBall hN1 hw₂_cd1 hw₂_p hw₂_0
  have hω₁_cd1 : ContDiffOn ℝ 1 ω₁ S := ((memCkHolderClosedBall_def 1 1 α ω₁).mp hω₁_mem).2.2.1
  have hω₂_cd1 : ContDiffOn ℝ 1 ω₂ S := ((memCkHolderClosedBall_def 1 1 α ω₂).mp hω₂_mem).2.2.1
  -- Step 1: Bound each equatorial product $(\partial_{x_i} w_1)(\partial_{x_i} w_2)$, $i < N-1$
  have heq_term : ∀ i : Fin (N - 1),
      let idx : Fin N := ⟨i.1, by omega⟩
      let f : Euc N → ℝ := fun x ↦
        multiDerivWithin (Pi.single idx 1) w₁ S x * multiDerivWithin (Pi.single idx 1) w₂ S x
      MemCkHolderClosedBall 1 1 α f ∧
        ckHolderNorm 1 1 α f ≤
          ckHolderNorm 1 1 α w₁ * ckHolderNorm 1 1 α w₂ +
            ∑ j : Fin (N - 1),
              (holderNormOn α S (weightedEqHessExt hN1 w₁ i j) *
                  ckHolderNorm 1 1 α (partialLastClosedBall hN1 w₂) +
                ckHolderNorm 1 1 α (partialLastClosedBall hN1 w₁) *
                  holderNormOn α S (weightedEqHessExt hN1 w₂ i j)) +
            (ckHolderNorm 1 1 α (partialLastClosedBall hN1 w₁) * ckHolderNorm 1 1 α w₂ +
              ckHolderNorm 1 1 α w₁ * ckHolderNorm 1 1 α (partialLastClosedBall hN1 w₂)) := by
    intro i
    let idx : Fin N := ⟨i.1, by omega⟩
    let d1 : Euc N → ℝ := multiDerivWithin (Pi.single idx 1) w₁ S
    let d2 : Euc N → ℝ := multiDerivWithin (Pi.single idx 1) w₂ S
    let f : Euc N → ℝ := fun x ↦ d1 x * d2 x
    let P : Fin N → Euc N → ℝ := fun k x ↦
      if hk : k.1 < N - 1 then
        weightedEqHessExt hN1 w₁ i ⟨k.1, hk⟩ x *
            multiDerivWithin (Pi.single idx 1) ω₂ S x +
          multiDerivWithin (Pi.single idx 1) ω₁ S x *
            weightedEqHessExt hN1 w₂ i ⟨k.1, hk⟩ x
      else
        multiDerivWithin (Pi.single idx 1) (partialLastClosedBall hN1 w₁) S x * d2 x +
          d1 x * multiDerivWithin (Pi.single idx 1) (partialLastClosedBall hN1 w₂) S x
    obtain ⟨hd1_m, hd1_le⟩ := memCkHolderClosedBall_zero_of_one_deriv hα0 hα1 hw₁_mem idx
    obtain ⟨hd2_m, hd2_le⟩ := memCkHolderClosedBall_zero_of_one_deriv hα0 hα1 hw₂_mem idx
    obtain ⟨hω1d_m, hω1d_le⟩ := memCkHolderClosedBall_zero_of_one_deriv hα0 hα1 hω₁_mem idx
    obtain ⟨hω2d_m, hω2d_le⟩ := memCkHolderClosedBall_zero_of_one_deriv hα0 hα1 hω₂_mem idx
    obtain ⟨hp1d_m, hp1d_le⟩ := memCkHolderClosedBall_zero_of_one_deriv hα0 hα1 hw₁_p idx
    obtain ⟨hp2d_m, hp2d_le⟩ := memCkHolderClosedBall_zero_of_one_deriv hα0 hα1 hw₂_p idx
    have hP_info : ∀ k : Fin N, MemCkHolderClosedBall 1 0 α (P k) ∧
        (∀ hk : k.1 < N - 1, holderNormOn α S (P k) ≤
          holderNormOn α S (weightedEqHessExt hN1 w₁ i ⟨k.1, hk⟩) *
              ckHolderNorm 1 1 α (partialLastClosedBall hN1 w₂) +
            ckHolderNorm 1 1 α (partialLastClosedBall hN1 w₁) *
              holderNormOn α S (weightedEqHessExt hN1 w₂ i ⟨k.1, hk⟩)) ∧
        (¬ k.1 < N - 1 → holderNormOn α S (P k) ≤
          ckHolderNorm 1 1 α (partialLastClosedBall hN1 w₁) * ckHolderNorm 1 1 α w₂ +
            ckHolderNorm 1 1 α w₁ * ckHolderNorm 1 1 α (partialLastClosedBall hN1 w₂)) := by
      intro k
      by_cases hk : k.1 < N - 1
      · have hPk : P k = fun x ↦
            weightedEqHessExt hN1 w₁ i ⟨k.1, hk⟩ x * multiDerivWithin (Pi.single idx 1) ω₂ S x +
              multiDerivWithin (Pi.single idx 1) ω₁ S x *
                weightedEqHessExt hN1 w₂ i ⟨k.1, hk⟩ x := by
          funext x; simp only [P, hk, ↓reduceDIte]
        rw [hPk]
        obtain ⟨hm1, hb1⟩ := memCkHolderClosedBall_zero_mul_le hα0 hα1 (hw₁_h i ⟨k.1, hk⟩) hω2d_m
        obtain ⟨hm2, hb2⟩ := memCkHolderClosedBall_zero_mul_le hα0 hα1 hω1d_m (hw₂_h i ⟨k.1, hk⟩)
        obtain ⟨hm, hb⟩ := memCkHolderClosedBall_zero_add hα0 hα1 hm1 hm2
        refine ⟨hm, fun _ ↦ hb.trans (add_le_add ?_ ?_), fun hnot ↦ absurd hk hnot⟩
        · exact hb1.trans (mul_le_mul_of_nonneg_left (hω2d_le.trans hω₂_norm)
            (holderNormOn_nonneg _ _ _))
        · exact hb2.trans (mul_le_mul_of_nonneg_right (hω1d_le.trans hω₁_norm)
            (holderNormOn_nonneg _ _ _))
      · have hPk : P k = fun x ↦
            multiDerivWithin (Pi.single idx 1) (partialLastClosedBall hN1 w₁) S x * d2 x +
              d1 x * multiDerivWithin (Pi.single idx 1) (partialLastClosedBall hN1 w₂) S x := by
          funext x; simp only [P, hk, ↓reduceDIte]
        rw [hPk]
        obtain ⟨hm1, hb1⟩ := memCkHolderClosedBall_zero_mul_le hα0 hα1 hp1d_m hd2_m
        obtain ⟨hm2, hb2⟩ := memCkHolderClosedBall_zero_mul_le hα0 hα1 hd1_m hp2d_m
        obtain ⟨hm, hb⟩ := memCkHolderClosedBall_zero_add hα0 hα1 hm1 hm2
        refine ⟨hm, fun hlt ↦ absurd hlt hk, fun _ ↦ hb.trans (add_le_add ?_ ?_)⟩
        · exact hb1.trans (mul_le_mul hp1d_le hd2_le (holderNormOn_nonneg _ _ _)
            (ckHolderNorm_nonneg _ _ _ _))
        · exact hb2.trans (mul_le_mul hd1_le hp2d_le (holderNormOn_nonneg _ _ _)
            (ckHolderNorm_nonneg _ _ _ _))
    have hf_cd : ContDiffOn ℝ 1 f (Metric.ball 0 1) :=
      (contDiffOn_one_ball_multiDerivWithin_single hw₁_cd2 idx).mul
        (contDiffOn_one_ball_multiDerivWithin_single hw₂_cd2 idx)
    have hf_c : ContinuousOn f S :=
      (continuousOn_multiDerivWithin (Pi.single idx 1) (by rw [multiOrder_single]) one_pos
        hw₁_cd1).mul
      (continuousOn_multiDerivWithin (Pi.single idx 1) (by rw [multiOrder_single]) one_pos hw₂_cd1)
    have hP_eq : ∀ k : Fin N, ∀ y ∈ Metric.ball 0 1,
        fderiv ℝ f y (EuclideanSpace.single k 1) = P k y := by
      intro k y hy
      have hdiff1 : DifferentiableAt ℝ d1 y :=
        ((contDiffOn_one_ball_multiDerivWithin_single hw₁_cd2 idx).differentiableOn
          one_ne_zero y hy).differentiableAt (isOpen_ball.mem_nhds hy)
      have hdiff2 : DifferentiableAt ℝ d2 y :=
        ((contDiffOn_one_ball_multiDerivWithin_single hw₂_cd2 idx).differentiableOn
          one_ne_zero y hy).differentiableAt (isOpen_ball.mem_nhds hy)
      rw [show f = fun z ↦ d1 z * d2 z from rfl, fderiv_fun_mul hdiff1 hdiff2]
      simp only [add_apply, smul_apply, smul_eq_mul]
      dsimp only [d1, d2, S]
      rw [fderiv_multiDerivWithin_single_eq_add_single hw₁_cd2 idx k hy,
        fderiv_multiDerivWithin_single_eq_add_single hw₂_cd2 idx k hy]
      by_cases hk : k.1 < N - 1
      · simp only [P, hk, ↓reduceDIte]
        rw [weightedEqHessExt_def, weightedEqHessExt_def, closedBallExt_of_mem_ball _ hy,
          closedBallExt_of_mem_ball _ hy,
          eqDeriv_eq_lastCoord_mul_divLastCoord_deriv hN hw₁_cd1 hω₁_cd1 hw₁_0 i hy,
          eqDeriv_eq_lastCoord_mul_divLastCoord_deriv hN hw₂_cd1 hω₂_cd1 hw₂_0 i hy]
        have hk_eq : (⟨k.1, by omega⟩ : Fin N) = k := Fin.ext rfl
        rw [hk_eq]
        ring
      · have hk_last : k = lastIdx hN1 := Fin.ext (by rw [lastIdx_val]; omega)
        simp only [P, hk, ↓reduceDIte]
        rw [hk_last, multiDeriv_add_single_last_eq_deriv_partialLast hN1 hw₁_cd2 idx hy,
          multiDeriv_add_single_last_eq_deriv_partialLast hN1 hw₂_cd2 idx hy]
        ring
    obtain ⟨hf_mem, hf_norm⟩ :=
      memCkHolderClosedBall_one_of_partial_eq hα0 hα1 hf_cd hf_c (fun k ↦ (hP_info k).1) hP_eq
    refine ⟨hf_mem, ?_⟩
    rw [hf_norm]
    have hsup_f : supNormOn S f ≤ ckHolderNorm 1 1 α w₁ * ckHolderNorm 1 1 α w₂ := by
      have hd1_b := bddAbove_abs_image_of_continuousOn (isCompact_closedBall (0 : Euc N) 1)
        (continuousOn_multiDerivWithin (Pi.single idx 1) (by rw [multiOrder_single]) one_pos
          hw₁_cd1)
      have hd2_b := bddAbove_abs_image_of_continuousOn (isCompact_closedBall (0 : Euc N) 1)
        (continuousOn_multiDerivWithin (Pi.single idx 1) (by rw [multiOrder_single]) one_pos
          hw₂_cd1)
      have hs1 : supNormOn S d1 ≤ ckHolderNorm 1 1 α w₁ :=
        (le_add_of_nonneg_right (holderSeminormOn_nonneg α S d1)).trans
          ((holderNormOn_def α S d1).symm ▸ hd1_le)
      have hs2 : supNormOn S d2 ≤ ckHolderNorm 1 1 α w₂ :=
        (le_add_of_nonneg_right (holderSeminormOn_nonneg α S d2)).trans
          ((holderNormOn_def α S d2).symm ▸ hd2_le)
      exact (supNormOn_mul_le hd1_b hd2_b).trans
        (mul_le_mul hs1 hs2 (supNormOn_nonneg S d2) (ckHolderNorm_nonneg 1 1 α w₁))
    have hsplit : ∑ k : Fin N, holderNormOn α S (P k) =
        (∑ j : Fin (N - 1), holderNormOn α S (P ⟨j.1, by omega⟩)) +
          holderNormOn α S (P (lastIdx hN1)) := by
      have hcast : N = (N - 1) + 1 := by omega
      let e : Fin ((N - 1) + 1) ≃ Fin N := finCongr hcast.symm
      rw [← Equiv.sum_comp e, Fin.sum_univ_castSucc]
      have he_last : e (Fin.last (N - 1)) = lastIdx hN1 := by ext; simp [e, lastIdx_val]
      rw [he_last]
      congr 1
    rw [hsplit]
    have hsum_eq : ∑ j : Fin (N - 1), holderNormOn α S (P ⟨j.1, by omega⟩) ≤
        ∑ j : Fin (N - 1),
          (holderNormOn α S (weightedEqHessExt hN1 w₁ i j) *
              ckHolderNorm 1 1 α (partialLastClosedBall hN1 w₂) +
            ckHolderNorm 1 1 α (partialLastClosedBall hN1 w₁) *
              holderNormOn α S (weightedEqHessExt hN1 w₂ i j)) :=
      Finset.sum_le_sum fun j _ ↦ (hP_info ⟨j.1, by omega⟩).2.1 j.2
    have hlast_le : holderNormOn α S (P (lastIdx hN1)) ≤
        ckHolderNorm 1 1 α (partialLastClosedBall hN1 w₁) * ckHolderNorm 1 1 α w₂ +
          ckHolderNorm 1 1 α w₁ * ckHolderNorm 1 1 α (partialLastClosedBall hN1 w₂) :=
      (hP_info (lastIdx hN1)).2.2 (by rw [lastIdx_val]; omega)
    linarith
  -- Step 2: Bound the last-coordinate product $(\partial_{x_N} w_1)(\partial_{x_N} w_2)$
  have hlast_eq1 : Set.EqOn (multiDerivWithin (Pi.single (lastIdx hN1) 1) w₁ S)
      (partialLastClosedBall hN1 w₁) S := fun x hx ↦
    eqOn_closedBall_of_ball one_pos
      (continuousOn_multiDerivWithin (Pi.single (lastIdx hN1) 1) (by rw [multiOrder_single])
        one_pos hw₁_cd1)
      ((memCkHolderClosedBall_def 1 1 α _).mp hw₁_p).2.2.1.continuousOn
      (fun y hy ↦ by
        dsimp only
        rw [multiDerivWithin_closedBall_eq_multiDeriv _ _ hy,
          multiDeriv_single_eq_partialLastClosedBall hN1 hw₁_cd2 hy]) hx
  have hlast_eq2 : Set.EqOn (multiDerivWithin (Pi.single (lastIdx hN1) 1) w₂ S)
      (partialLastClosedBall hN1 w₂) S := fun x hx ↦
    eqOn_closedBall_of_ball one_pos
      (continuousOn_multiDerivWithin (Pi.single (lastIdx hN1) 1) (by rw [multiOrder_single])
        one_pos hw₂_cd1)
      ((memCkHolderClosedBall_def 1 1 α _).mp hw₂_p).2.2.1.continuousOn
      (fun y hy ↦ by
        dsimp only
        rw [multiDerivWithin_closedBall_eq_multiDeriv _ _ hy,
          multiDeriv_single_eq_partialLastClosedBall hN1 hw₂_cd2 hy]) hx
  have hlast_prod_eq : Set.EqOn
      (fun x ↦ multiDerivWithin (Pi.single (lastIdx hN1) 1) w₁ S x *
        multiDerivWithin (Pi.single (lastIdx hN1) 1) w₂ S x)
      (fun x ↦ partialLastClosedBall hN1 w₁ x * partialLastClosedBall hN1 w₂ x) S :=
    fun x hx ↦ by dsimp only; rw [hlast_eq1 hx, hlast_eq2 hx]
  have hlast_mem : MemCkHolderClosedBall 1 1 α
      (fun x ↦ multiDerivWithin (Pi.single (lastIdx hN1) 1) w₁ S x *
        multiDerivWithin (Pi.single (lastIdx hN1) 1) w₂ S x) :=
    (memCkHolderClosedBall_congr hlast_prod_eq.symm).mp (memCkHolderClosedBall_one_mul hw₁_p hw₂_p)
  have hlast_norm : ckHolderNorm 1 1 α
      (fun x ↦ multiDerivWithin (Pi.single (lastIdx hN1) 1) w₁ S x *
        multiDerivWithin (Pi.single (lastIdx hN1) 1) w₂ S x) ≤
      (3 + 2 * 2 ^ (1 - α) * (N : ℝ)) *
        ckHolderNorm 1 1 α (partialLastClosedBall hN1 w₁) *
        ckHolderNorm 1 1 α (partialLastClosedBall hN1 w₂) := by
    rw [ckHolderNorm_congr hlast_prod_eq]
    exact ckHolderNorm_one_mul_le hα0 hα1 hw₁_p hw₂_p
  -- Step 3: Sum over $k : \mathrm{Fin}\,N$
  have hsum_eq_mem : ∀ A : Finset (Fin (N - 1)),
      MemCkHolderClosedBall 1 1 α (fun x ↦ ∑ i ∈ A,
        multiDerivWithin (Pi.single ⟨i.1, by omega⟩ 1) w₁ S x *
          multiDerivWithin (Pi.single ⟨i.1, by omega⟩ 1) w₂ S x) ∧
      ckHolderNorm 1 1 α (fun x ↦ ∑ i ∈ A,
        multiDerivWithin (Pi.single ⟨i.1, by omega⟩ 1) w₁ S x *
          multiDerivWithin (Pi.single ⟨i.1, by omega⟩ 1) w₂ S x) ≤
      ∑ i ∈ A, ckHolderNorm 1 1 α (fun x ↦
        multiDerivWithin (Pi.single ⟨i.1, by omega⟩ 1) w₁ S x *
          multiDerivWithin (Pi.single ⟨i.1, by omega⟩ 1) w₂ S x) := by
    intro A
    classical
    induction A using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact ⟨memCkHolderClosedBall_zero_fn hα0.le hα1, by rw [ckHolderNorm_zero_fn]⟩
    | insert i A hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact ⟨memCkHolderClosedBall_add (heq_term i).1 ih.1,
        (ckHolderNorm_add_le (heq_term i).1 ih.1).trans (add_le_add le_rfl ih.2)⟩
  obtain ⟨hsum_m, hsum_le⟩ := hsum_eq_mem Finset.univ
  have hsplit_fun : Set.EqOn
      (fun x ↦ ∑ k : Fin N, multiDerivWithin (Pi.single k 1) w₁ S x *
        multiDerivWithin (Pi.single k 1) w₂ S x)
      (fun x ↦ (∑ i : Fin (N - 1),
          multiDerivWithin (Pi.single ⟨i.1, by omega⟩ 1) w₁ S x *
            multiDerivWithin (Pi.single ⟨i.1, by omega⟩ 1) w₂ S x) +
        multiDerivWithin (Pi.single (lastIdx hN1) 1) w₁ S x *
          multiDerivWithin (Pi.single (lastIdx hN1) 1) w₂ S x) S := fun x _ ↦ by
    have hcast : N = (N - 1) + 1 := by omega
    let e : Fin ((N - 1) + 1) ≃ Fin N := finCongr hcast.symm
    dsimp only
    rw [← Equiv.sum_comp e, Fin.sum_univ_castSucc]
    have he_last : e (Fin.last (N - 1)) = lastIdx hN1 := by ext; simp [e, lastIdx_val]
    rw [he_last]
    congr 1
  refine ⟨(memCkHolderClosedBall_congr hsplit_fun.symm).mp
    (memCkHolderClosedBall_add hsum_m hlast_mem), ?_⟩
  rw [ckHolderNorm_congr hsplit_fun]
  have htot := (ckHolderNorm_add_le hsum_m hlast_mem).trans (add_le_add hsum_le hlast_norm)
  -- Bound the equatorial sum by $4 N E_1 E_2$
  have hw₁_le : ckHolderNorm 1 1 α w₁ ≤ E₁ := by
    dsimp only [E₁]
    linarith [ckHolderNorm_nonneg 1 1 α (partialLastClosedBall hN1 w₁), hh₁_nn]
  have hw₂_le : ckHolderNorm 1 1 α w₂ ≤ E₂ := by
    dsimp only [E₂]
    linarith [ckHolderNorm_nonneg 1 1 α (partialLastClosedBall hN1 w₂), hh₂_nn]
  have hp₁_le : ckHolderNorm 1 1 α (partialLastClosedBall hN1 w₁) ≤ E₁ := by
    dsimp only [E₁]
    linarith [ckHolderNorm_nonneg 1 1 α w₁, hh₁_nn]
  have hp₂_le : ckHolderNorm 1 1 α (partialLastClosedBall hN1 w₂) ≤ E₂ := by
    dsimp only [E₂]
    linarith [ckHolderNorm_nonneg 1 1 α w₂, hh₂_nn]
  have hh₁_le : weightedEqHessHolderNorm hN1 α w₁ ≤ E₁ := by
    dsimp only [E₁]
    linarith [ckHolderNorm_nonneg 1 1 α w₁,
      ckHolderNorm_nonneg 1 1 α (partialLastClosedBall hN1 w₁)]
  have hh₂_le : weightedEqHessHolderNorm hN1 α w₂ ≤ E₂ := by
    dsimp only [E₂]
    linarith [ckHolderNorm_nonneg 1 1 α w₂,
      ckHolderNorm_nonneg 1 1 α (partialLastClosedBall hN1 w₂)]
  have hsum_eq_bd : ∑ i : Fin (N - 1), ckHolderNorm 1 1 α (fun x ↦
        multiDerivWithin (Pi.single ⟨i.1, by omega⟩ 1) w₁ S x *
          multiDerivWithin (Pi.single ⟨i.1, by omega⟩ 1) w₂ S x) ≤
      (4 * (N : ℝ)) * E₁ * E₂ := by
    have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ (heq_term i).2
    have h2 : ∑ i : Fin (N - 1),
        (ckHolderNorm 1 1 α w₁ * ckHolderNorm 1 1 α w₂ +
          ∑ j : Fin (N - 1),
            (holderNormOn α S (weightedEqHessExt hN1 w₁ i j) *
                ckHolderNorm 1 1 α (partialLastClosedBall hN1 w₂) +
              ckHolderNorm 1 1 α (partialLastClosedBall hN1 w₁) *
                holderNormOn α S (weightedEqHessExt hN1 w₂ i j)) +
          (ckHolderNorm 1 1 α (partialLastClosedBall hN1 w₁) * ckHolderNorm 1 1 α w₂ +
            ckHolderNorm 1 1 α w₁ * ckHolderNorm 1 1 α (partialLastClosedBall hN1 w₂))) =
        ((N - 1 : ℕ) : ℝ) * (ckHolderNorm 1 1 α w₁ * ckHolderNorm 1 1 α w₂ +
            ckHolderNorm 1 1 α (partialLastClosedBall hN1 w₁) * ckHolderNorm 1 1 α w₂ +
            ckHolderNorm 1 1 α w₁ * ckHolderNorm 1 1 α (partialLastClosedBall hN1 w₂)) +
          weightedEqHessHolderNorm hN1 α w₁ *
            ckHolderNorm 1 1 α (partialLastClosedBall hN1 w₂) +
          ckHolderNorm 1 1 α (partialLastClosedBall hN1 w₁) *
            weightedEqHessHolderNorm hN1 α w₂ := by
      simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum, weightedEqHessHolderNorm_def]
      ring
    have h1_le_N : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
    have ht1 : ckHolderNorm 1 1 α w₁ * ckHolderNorm 1 1 α w₂ ≤ E₁ * E₂ :=
      mul_le_mul hw₁_le hw₂_le (ckHolderNorm_nonneg _ _ _ _) hE₁_nn
    have ht2 : ckHolderNorm 1 1 α (partialLastClosedBall hN1 w₁) * ckHolderNorm 1 1 α w₂ ≤
        E₁ * E₂ :=
      mul_le_mul hp₁_le hw₂_le (ckHolderNorm_nonneg _ _ _ _) hE₁_nn
    have ht3 : ckHolderNorm 1 1 α w₁ * ckHolderNorm 1 1 α (partialLastClosedBall hN1 w₂) ≤
        E₁ * E₂ :=
      mul_le_mul hw₁_le hp₂_le (ckHolderNorm_nonneg _ _ _ _) hE₁_nn
    have ht4 : weightedEqHessHolderNorm hN1 α w₁ *
        ckHolderNorm 1 1 α (partialLastClosedBall hN1 w₂) ≤ E₁ * E₂ :=
      mul_le_mul hh₁_le hp₂_le (ckHolderNorm_nonneg _ _ _ _) hE₁_nn
    have ht5 : ckHolderNorm 1 1 α (partialLastClosedBall hN1 w₁) *
        weightedEqHessHolderNorm hN1 α w₂ ≤ E₁ * E₂ :=
      mul_le_mul hp₁_le hh₂_le hh₂_nn hE₁_nn
    have hprod_nn : 0 ≤ E₁ * E₂ := mul_nonneg hE₁_nn hE₂_nn
    have hsum3_le : ckHolderNorm 1 1 α w₁ * ckHolderNorm 1 1 α w₂ +
        ckHolderNorm 1 1 α (partialLastClosedBall hN1 w₁) * ckHolderNorm 1 1 α w₂ +
        ckHolderNorm 1 1 α w₁ * ckHolderNorm 1 1 α (partialLastClosedBall hN1 w₂) ≤
        3 * (E₁ * E₂) := by linarith
    have hmulN : ((N - 1 : ℕ) : ℝ) * (ckHolderNorm 1 1 α w₁ * ckHolderNorm 1 1 α w₂ +
          ckHolderNorm 1 1 α (partialLastClosedBall hN1 w₁) * ckHolderNorm 1 1 α w₂ +
          ckHolderNorm 1 1 α w₁ * ckHolderNorm 1 1 α (partialLastClosedBall hN1 w₂)) ≤
        ((N - 1 : ℕ) : ℝ) * (3 * (E₁ * E₂)) :=
      mul_le_mul_of_nonneg_left hsum3_le (Nat.cast_nonneg _)
    have hN1_eq : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      rw [Nat.cast_sub (show 1 ≤ N by omega), Nat.cast_one]
    rw [hN1_eq] at hmulN
    nlinarith [h1, h2, hmulN, ht4, ht5, hprod_nn, h1_le_N]
  have hlast_bd : (3 + 2 * 2 ^ (1 - α) * (N : ℝ)) *
      ckHolderNorm 1 1 α (partialLastClosedBall hN1 w₁) *
      ckHolderNorm 1 1 α (partialLastClosedBall hN1 w₂) ≤
      (3 + 2 * 2 ^ (1 - α) * (N : ℝ)) * E₁ * E₂ := by
    have hC_nn : 0 ≤ 3 + 2 * 2 ^ (1 - α) * (N : ℝ) := by positivity
    have hp_prod : ckHolderNorm 1 1 α (partialLastClosedBall hN1 w₁) *
        ckHolderNorm 1 1 α (partialLastClosedBall hN1 w₂) ≤ E₁ * E₂ :=
      mul_le_mul hp₁_le hp₂_le (ckHolderNorm_nonneg _ _ _ _) hE₁_nn
    calc (3 + 2 * 2 ^ (1 - α) * (N : ℝ)) *
            ckHolderNorm 1 1 α (partialLastClosedBall hN1 w₁) *
            ckHolderNorm 1 1 α (partialLastClosedBall hN1 w₂)
        = (3 + 2 * 2 ^ (1 - α) * (N : ℝ)) *
            (ckHolderNorm 1 1 α (partialLastClosedBall hN1 w₁) *
              ckHolderNorm 1 1 α (partialLastClosedBall hN1 w₂)) := by ring
      _ ≤ (3 + 2 * 2 ^ (1 - α) * (N : ℝ)) * (E₁ * E₂) :=
          mul_le_mul_of_nonneg_left hp_prod hC_nn
      _ = (3 + 2 * 2 ^ (1 - α) * (N : ℝ)) * E₁ * E₂ := by ring
  linarith

/-! ### Symmetry of `gradSqClosedBall` Under Reflection and Equatorial Rotations -/

/-- If $v \in C^1(\overline{B})$ is odd in $x_N$, then $|\nabla v|^2$ is even in $x_N$. -/
theorem isEvenLast_gradSqClosedBall_of_isOddLast (hN : 1 ≤ N)
    {v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hv_cd : ContDiffOn ℝ 1 v (Metric.closedBall 0 1)) (hv_odd : IsOddLast hN v) :
    IsEvenLast hN (gradSqClosedBall v) := by
  let R := reflectLastLIE hN
  have hmaps : Set.MapsTo R (Metric.closedBall 0 1) (Metric.closedBall 0 1) :=
    fun y hy ↦ by simpa [mem_closedBall_zero_iff, R.norm_map] using hy
  have hodd_eq : Set.EqOn (fun y ↦ -(v (R y))) v (Metric.closedBall 0 1) := fun y hy ↦ by
    dsimp only; rw [reflectLastLIE_apply, (isOddLast_def hN v).mp hv_odd y hy, neg_neg]
  rw [isEvenLast_def]
  intro x hx
  have hRx : R x ∈ Metric.closedBall 0 1 := hmaps hx
  rw [← reflectLastLIE_apply, gradSqClosedBall_eq_norm_fderivWithin_sq hv_cd hRx,
    gradSqClosedBall_eq_norm_fderivWithin_sq hv_cd hx]
  have hdv : HasFDerivWithinAt v (fderivWithin ℝ v (Metric.closedBall 0 1) (R x))
      (Metric.closedBall 0 1) (R x) :=
    (hv_cd.differentiableOn one_ne_zero (R x) hRx).hasFDerivWithinAt
  have hcomp : HasFDerivWithinAt (fun y ↦ -(v (R y)))
      (-((fderivWithin ℝ v (Metric.closedBall 0 1) (R x)).comp (R : Euc N →L[ℝ] Euc N)))
      (Metric.closedBall 0 1) x :=
    (hdv.comp x (R : Euc N →L[ℝ] Euc N).hasFDerivAt.hasFDerivWithinAt hmaps).neg
  have hfd_eq : fderivWithin ℝ v (Metric.closedBall 0 1) x =
      -((fderivWithin ℝ v (Metric.closedBall 0 1) (R x)).comp (R : Euc N →L[ℝ] Euc N)) := by
    rw [← fderivWithin_congr hodd_eq (hodd_eq hx)]
    exact hcomp.fderivWithin (uniqueDiffOn_closedBall one_pos x hx)
  rw [hfd_eq, norm_neg, ContinuousLinearMap.opNorm_comp_linearIsometryEquiv]

/-- If $v \in C^1(\overline{B})$ is invariant under all equatorial orthogonal transformations
$v \circ \mathrm{liftEquatorialLIE}\,R = v$ on $\overline{B}$ (in particular, axially symmetric),
then $|\nabla v|^2$ is axially symmetric on $\overline{B}$. -/
theorem isAxiallySymmetric_gradSqClosedBall_of_isAxiallySymmetric (hN : 2 ≤ N)
    {v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hv_cd : ContDiffOn ℝ 1 v (Metric.closedBall 0 1))
    (hv_ax : IsAxiallySymmetric hN v) :
    IsAxiallySymmetric hN (gradSqClosedBall v) := by
  have hN1 : 1 ≤ N := by omega
  rw [isAxiallySymmetric_def]
  intro x hx
  obtain ⟨R, hR⟩ := exists_equatorialLIE_eq_norm_eFirstEq hN (equatorialProj x)
  let L := liftEquatorialLIE hN1 R
  have hmaps : Set.MapsTo L (Metric.closedBall 0 1) (Metric.closedBall 0 1) :=
    fun y hy ↦ by simpa [mem_closedBall_zero_iff, L.norm_map] using hy
  have hLx : L x = axialProj hN x := by
    rw [← equatorialJoin_equatorialProj_lastCoord hN1 (L x),
      equatorialProj_liftEquatorialLIE, lastCoord_liftEquatorialLIE, hR, ← axialProj_def]
  have hinv : Set.EqOn (fun y ↦ v (L y)) v (Metric.closedBall 0 1) := fun y hy ↦ by
    dsimp only
    rw [(isAxiallySymmetric_def hN v).mp hv_ax (L y) (hmaps hy),
      axialProj_liftEquatorialLIE, ← (isAxiallySymmetric_def hN v).mp hv_ax y hy]
  rw [gradSqClosedBall_eq_norm_fderivWithin_sq hv_cd hx,
    gradSqClosedBall_eq_norm_fderivWithin_sq hv_cd
      ((axialProj_mem_closedBall_iff hN).mpr hx), ← hLx]
  have hdv : HasFDerivWithinAt v (fderivWithin ℝ v (Metric.closedBall 0 1) (L x))
      (Metric.closedBall 0 1) (L x) :=
    (hv_cd.differentiableOn one_ne_zero (L x) (hmaps hx)).hasFDerivWithinAt
  have hcomp : HasFDerivWithinAt (fun y ↦ v (L y))
      ((fderivWithin ℝ v (Metric.closedBall 0 1) (L x)).comp (L : Euc N →L[ℝ] Euc N))
      (Metric.closedBall 0 1) x :=
    hdv.comp x (L : Euc N →L[ℝ] Euc N).hasFDerivAt.hasFDerivWithinAt hmaps
  have hfd_eq : fderivWithin ℝ v (Metric.closedBall 0 1) x =
      (fderivWithin ℝ v (Metric.closedBall 0 1) (L x)).comp (L : Euc N →L[ℝ] Euc N) := by
    rw [← fderivWithin_congr hinv (hinv hx)]
    exact hcomp.fderivWithin (uniqueDiffOn_closedBall one_pos x hx)
  rw [hfd_eq, ContinuousLinearMap.opNorm_comp_linearIsometryEquiv]

/-! ### Proposition 4.1: Mapping and Local Lipschitz Estimates for $\mathcal{T}$ -/

/-- **Proposition 4.1**:
for $N \ge 3$ and $\alpha \in (0, 1)$, the nonlinear operator $\mathcal{T}[\varphi] = |\nabla v|^2$
maps $C^{1+\alpha}_{\mathrm{even}}(\overline{B})$ into itself, and there exist positive constants
$C_1, C_2$ depending only on $N$ and $\alpha$ such that
$|\mathcal{T}[\varphi]|_{1+\alpha,\overline{B}} \le C_1 |\varphi|_{1+\alpha,\overline{B}}^2$ and
$|\mathcal{T}[\varphi_1] - \mathcal{T}[\varphi_2]|_{1+\alpha,\overline{B}} \le
C_2 (|\varphi_1|_{1+\alpha,\overline{B}} + |\varphi_2|_{1+\alpha,\overline{B}})
|\varphi_1 - \varphi_2|_{1+\alpha,\overline{B}}$. -/
theorem exists_backusNonlinOp_estimates (hN : 3 ≤ N) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C₁ > 0, ∃ C₂ > 0,
      (∀ {φ : EuclideanSpace ℝ (Fin N) → ℝ},
        MemCkHolderClosedBall 1 1 α φ → IsEvenLast (by omega) φ →
          MemCkHolderClosedBall 1 1 α (backusNonlinOp hN φ) ∧
          IsEvenLast (by omega) (backusNonlinOp hN φ) ∧
          ckHolderNorm 1 1 α (backusNonlinOp hN φ) ≤
            C₁ * (ckHolderNorm 1 1 α φ) ^ 2) ∧
      (∀ {φ₁ φ₂ : EuclideanSpace ℝ (Fin N) → ℝ},
        MemCkHolderClosedBall 1 1 α φ₁ → IsEvenLast (by omega) φ₁ →
        MemCkHolderClosedBall 1 1 α φ₂ → IsEvenLast (by omega) φ₂ →
          ckHolderNorm 1 1 α (fun x ↦ backusNonlinOp hN φ₁ x - backusNonlinOp hN φ₂ x) ≤
            C₂ * (ckHolderNorm 1 1 α φ₁ + ckHolderNorm 1 1 α φ₂) *
              ckHolderNorm 1 1 α (fun x ↦ φ₁ x - φ₂ x)) := by
  have hN1 : 1 ≤ N := by omega
  have hN2 : 2 ≤ N := by omega
  obtain ⟨C_lin, hC_lin_pos, hlin⟩ := exists_obliqueEquatorSol_apriori_estimate (N := N) hN hα0 hα1
  set K_bil : ℝ := 3 + 2 * 2 ^ (1 - α) * (N : ℝ) + 4 * (N : ℝ)
  have hK_bil_pos : 0 < K_bil := by positivity
  set C₁ : ℝ := K_bil * C_lin ^ 2
  have hC₁_pos : 0 < C₁ := by positivity
  have hψ0_mem : MemRealHolderClosedBall (N := N - 1) 1 (3 / 2 + α) (fun _ ↦ (0 : ℝ)) := by
    rw [show (3 / 2 : ℝ) + α = ((1 : ℕ) : ℝ) + (1 / 2 + α) by ring]
    by_cases hhalf : α < 1 / 2
    · rw [memRealHolderClosedBall_nat_add 1 (by linarith) (by linarith)]
      exact memCkHolderClosedBall_zero_fn (by linarith) (by linarith)
    · rw [show ((1 : ℕ) : ℝ) + (1 / 2 + α) = ((2 : ℕ) : ℝ) + (α - 1 / 2) by ring,
        memRealHolderClosedBall_nat_add 2 (by linarith) (by linarith)]
      exact memCkHolderClosedBall_zero_fn (by linarith) (by linarith)
  have hψ0_norm : realHolderNorm (N := N - 1) 1 (3 / 2 + α) (fun _ ↦ (0 : ℝ)) = 0 := by
    rw [show (3 / 2 : ℝ) + α = ((1 : ℕ) : ℝ) + (1 / 2 + α) by ring]
    by_cases hhalf : α < 1 / 2
    · rw [realHolderNorm_nat_add 1 1 (by linarith) (by linarith), ckHolderNorm_zero_fn]
    · rw [show ((1 : ℕ) : ℝ) + (1 / 2 + α) = ((2 : ℕ) : ℝ) + (α - 1 / 2) by ring,
        realHolderNorm_nat_add 1 2 (by linarith) (by linarith), ckHolderNorm_zero_fn]
  have hlift0 : liftEquatorialFn (N := N) (fun _ ↦ (0 : ℝ)) = fun _ ↦ (0 : ℝ) :=
    funext fun _ ↦ liftEquatorialFn_apply _ _
  -- Helper extracting odd-solution properties for any $\varphi \in C^{1+\alpha}_{\mathrm{even}}$
  have hsol_info : ∀ {φ : Euc N → ℝ}, MemCkHolderClosedBall 1 1 α φ → IsEvenLast hN1 φ →
      let v := obliqueEquatorSol hN φ (fun _ ↦ 0)
      MemCkHolderClosedBall 1 1 α v ∧
      ContDiffOn ℝ 2 v (Metric.ball 0 1) ∧
      MemCkHolderClosedBall 1 1 α (partialLastClosedBall hN1 v) ∧
      (∀ i j : Fin (N - 1), MemCkHolderClosedBall 1 0 α (weightedEqHessExt hN1 v i j)) ∧
      IsOddLast hN1 v ∧
      ckHolderNorm 1 1 α v + ckHolderNorm 1 1 α (partialLastClosedBall hN1 v) +
        weightedEqHessHolderNorm hN1 α v ≤ C_lin * ckHolderNorm 1 1 α φ := by
    intro φ hφ hφ_ev
    obtain ⟨hv_m, hvp_m, hvh_m, hv_bd⟩ := hlin hφ hψ0_mem
    rw [hlift0] at hv_m hvp_m hvh_m hv_bd
    rw [hψ0_norm, add_zero] at hv_bd
    have hφ_c : ContinuousOn φ (Metric.sphere 0 1) :=
      ((memCkHolderClosedBall_def 1 1 α φ).mp hφ).2.2.1.continuousOn.mono sphere_subset_closedBall
    have hv_sol : IsObliqueEquatorSolution hN1 φ (fun _ ↦ 0) (obliqueEquatorSol hN φ (fun _ ↦ 0)) :=
      isObliqueEquatorSolution_obliqueEquatorSol hN hφ_c continuousOn_const
    have hv_cd2 : ContDiffOn ℝ 2 (obliqueEquatorSol hN φ (fun _ ↦ 0)) (Metric.ball 0 1) :=
      ((isObliqueEquatorSolution_def hN1 _ _ _).mp hv_sol).2.1
    have hv_odd : IsOddLast hN1 (obliqueEquatorSol hN φ (fun _ ↦ 0)) :=
      isOddLast_of_isObliqueEquatorSolution_of_isEvenLast hN2 hv_sol hφ_ev
    exact ⟨hv_m, hv_cd2, hvp_m, hvh_m, hv_odd, hv_bd⟩
  refine ⟨C₁, hC₁_pos, C₁, hC₁_pos, ?_, ?_⟩
  · -- Part (i) and (4.1): self-mapping and quadratic norm bound
    intro φ hφ hφ_ev
    set v := obliqueEquatorSol hN φ (fun _ ↦ 0)
    obtain ⟨hv_m, hv_cd2, hvp_m, hvh_m, hv_odd, hv_bd⟩ := hsol_info hφ hφ_ev
    have hv_0 : ∀ x ∈ Metric.closedBall 0 1, lastCoord hN1 x = 0 → v x = 0 :=
      fun x hx hx0 ↦ isOddLast_eq_zero_of_lastCoord_eq_zero hN1 hv_odd hx hx0
    obtain ⟨hgi_m, hgi_bd⟩ := memCkHolderClosedBall_one_gradInner_of_vanish_equator hN2 hα0 hα1
      hv_m hv_m hv_cd2 hv_cd2 hvp_m hvp_m hvh_m hvh_m hv_0 hv_0
    have hsq_eq : Set.EqOn (backusNonlinOp hN φ)
        (fun x ↦ ∑ k : Fin N, multiDerivWithin (Pi.single k 1) v (Metric.closedBall 0 1) x *
          multiDerivWithin (Pi.single k 1) v (Metric.closedBall 0 1) x) (Metric.closedBall 0 1) :=
      fun x _ ↦ by
        simp only [backusNonlinOp_def, gradSqClosedBall_apply, sq, v]
    have hEv_nn : 0 ≤ ckHolderNorm 1 1 α v + ckHolderNorm 1 1 α (partialLastClosedBall hN1 v) +
        weightedEqHessHolderNorm hN1 α v := add_nonneg
      (add_nonneg (ckHolderNorm_nonneg _ _ _ _) (ckHolderNorm_nonneg _ _ _ _))
      (by rw [weightedEqHessHolderNorm_def]; exact Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ holderNormOn_nonneg _ _ _)
    have hv_cd1 : ContDiffOn ℝ 1 v (Metric.closedBall 0 1) :=
      ((memCkHolderClosedBall_def 1 1 α v).mp hv_m).2.2.1
    refine ⟨(memCkHolderClosedBall_congr hsq_eq.symm).mp hgi_m,
      isEvenLast_gradSqClosedBall_of_isOddLast hN1 hv_cd1 hv_odd, ?_⟩
    rw [ckHolderNorm_congr hsq_eq]
    calc ckHolderNorm 1 1 α _
        ≤ K_bil * (ckHolderNorm 1 1 α v + ckHolderNorm 1 1 α (partialLastClosedBall hN1 v) +
            weightedEqHessHolderNorm hN1 α v) *
          (ckHolderNorm 1 1 α v + ckHolderNorm 1 1 α (partialLastClosedBall hN1 v) +
            weightedEqHessHolderNorm hN1 α v) := hgi_bd
      _ ≤ K_bil * (C_lin * ckHolderNorm 1 1 α φ) * (C_lin * ckHolderNorm 1 1 α φ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hv_bd hK_bil_pos.le) hv_bd hEv_nn
            (mul_nonneg hK_bil_pos.le (mul_nonneg hC_lin_pos.le (ckHolderNorm_nonneg _ _ _ _)))
      _ = C₁ * (ckHolderNorm 1 1 α φ) ^ 2 := by dsimp only [C₁]; ring
  · -- Part (ii) and (4.2): local Lipschitz estimate via $w_1 = v_1 + v_2$, $w_2 = v_1 - v_2$
    intro φ₁ φ₂ hφ₁ hφ₁_ev hφ₂ hφ₂_ev
    set v₁ := obliqueEquatorSol hN φ₁ (fun _ ↦ 0)
    set v₂ := obliqueEquatorSol hN φ₂ (fun _ ↦ 0)
    set w₁ := obliqueEquatorSol hN (fun x ↦ φ₁ x + φ₂ x) (fun _ ↦ 0)
    set w₂ := obliqueEquatorSol hN (fun x ↦ φ₁ x - φ₂ x) (fun _ ↦ 0)
    have hφ₁_c : ContinuousOn φ₁ (Metric.sphere 0 1) :=
      ((memCkHolderClosedBall_def 1 1 α φ₁).mp hφ₁).2.2.1.continuousOn.mono sphere_subset_closedBall
    have hφ₂_c : ContinuousOn φ₂ (Metric.sphere 0 1) :=
      ((memCkHolderClosedBall_def 1 1 α φ₂).mp hφ₂).2.2.1.continuousOn.mono sphere_subset_closedBall
    have hw₁_eq : Set.EqOn (fun x ↦ v₁ x + v₂ x) w₁ (Metric.closedBall 0 1) := by
      have h := obliqueEquatorSol_add_eqOn hN (ψ₁ := fun _ ↦ 0) (ψ₂ := fun _ ↦ 0)
        hφ₁_c hφ₂_c continuousOn_const continuousOn_const
      simpa only [add_zero] using h
    have hw₂_eq : Set.EqOn (fun x ↦ v₁ x - v₂ x) w₂ (Metric.closedBall 0 1) := by
      have h := obliqueEquatorSol_sub_eqOn hN (ψ₁ := fun _ ↦ 0) (ψ₂ := fun _ ↦ 0)
        hφ₁_c hφ₂_c continuousOn_const continuousOn_const
      simpa only [sub_zero] using h
    obtain ⟨hv₁_m, _, _, _, _, _⟩ := hsol_info hφ₁ hφ₁_ev
    obtain ⟨hv₂_m, _, _, _, _, _⟩ := hsol_info hφ₂ hφ₂_ev
    have hv₁_cd1 : ContDiffOn ℝ 1 v₁ (Metric.closedBall 0 1) :=
      ((memCkHolderClosedBall_def 1 1 α v₁).mp hv₁_m).2.2.1
    have hv₂_cd1 : ContDiffOn ℝ 1 v₂ (Metric.closedBall 0 1) :=
      ((memCkHolderClosedBall_def 1 1 α v₂).mp hv₂_m).2.2.1
    have hdiff_eq : Set.EqOn (fun x ↦ backusNonlinOp hN φ₁ x - backusNonlinOp hN φ₂ x)
        (fun x ↦ ∑ k : Fin N, multiDerivWithin (Pi.single k 1) w₁ (Metric.closedBall 0 1) x *
          multiDerivWithin (Pi.single k 1) w₂ (Metric.closedBall 0 1) x)
        (Metric.closedBall 0 1) := by
      intro x hx
      dsimp only
      rw [backusNonlinOp_def, backusNonlinOp_def, gradSqClosedBall_apply, gradSqClosedBall_apply,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hS := uniqueDiffOn_closedBall (x₀ := (0 : Euc N)) one_pos
      have ha : multiDerivWithin (Pi.single k 1) w₁ (Metric.closedBall 0 1) x =
          multiDerivWithin (Pi.single k 1) v₁ (Metric.closedBall 0 1) x +
            multiDerivWithin (Pi.single k 1) v₂ (Metric.closedBall 0 1) x := by
        rw [← multiDerivWithin_congr (Pi.single k 1) hw₁_eq hx]
        exact multiDerivWithin_add (Pi.single k 1) hS
          (by rw [multiOrder_single]; exact hv₁_cd1) (by rw [multiOrder_single]; exact hv₂_cd1) hx
      have hs : multiDerivWithin (Pi.single k 1) w₂ (Metric.closedBall 0 1) x =
          multiDerivWithin (Pi.single k 1) v₁ (Metric.closedBall 0 1) x -
            multiDerivWithin (Pi.single k 1) v₂ (Metric.closedBall 0 1) x := by
        rw [← multiDerivWithin_congr (Pi.single k 1) hw₂_eq hx]
        exact multiDerivWithin_sub (Pi.single k 1) hS
          (by rw [multiOrder_single]; exact hv₁_cd1) (by rw [multiOrder_single]; exact hv₂_cd1) hx
      rw [ha, hs]; ring
    have hadd_m : MemCkHolderClosedBall 1 1 α (fun x ↦ φ₁ x + φ₂ x) :=
      memCkHolderClosedBall_add hφ₁ hφ₂
    have hsub_m : MemCkHolderClosedBall 1 1 α (fun x ↦ φ₁ x - φ₂ x) :=
      memCkHolderClosedBall_sub hφ₁ hφ₂
    obtain ⟨hw₁_m, hw₁_cd2, hw₁_p, hw₁_h, hw₁_odd, hw₁_bd⟩ :=
      hsol_info hadd_m (isEvenLast_add hN1 hφ₁_ev hφ₂_ev)
    obtain ⟨hw₂_m, hw₂_cd2, hw₂_p, hw₂_h, hw₂_odd, hw₂_bd⟩ :=
      hsol_info hsub_m (isEvenLast_sub hN1 hφ₁_ev hφ₂_ev)
    obtain ⟨_, hgi_bd⟩ := memCkHolderClosedBall_one_gradInner_of_vanish_equator hN2 hα0 hα1
      hw₁_m hw₂_m hw₁_cd2 hw₂_cd2 hw₁_p hw₂_p hw₁_h hw₂_h
      (fun x hx hx0 ↦ isOddLast_eq_zero_of_lastCoord_eq_zero hN1 hw₁_odd hx hx0)
      (fun x hx hx0 ↦ isOddLast_eq_zero_of_lastCoord_eq_zero hN1 hw₂_odd hx hx0)
    have hEw₂_nn : 0 ≤ ckHolderNorm 1 1 α w₂ + ckHolderNorm 1 1 α (partialLastClosedBall hN1 w₂) +
        weightedEqHessHolderNorm hN1 α w₂ := add_nonneg
      (add_nonneg (ckHolderNorm_nonneg _ _ _ _) (ckHolderNorm_nonneg _ _ _ _))
      (by rw [weightedEqHessHolderNorm_def]; exact Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ holderNormOn_nonneg _ _ _)
    have hw₁_bd' : ckHolderNorm 1 1 α w₁ + ckHolderNorm 1 1 α (partialLastClosedBall hN1 w₁) +
        weightedEqHessHolderNorm hN1 α w₁ ≤
        C_lin * (ckHolderNorm 1 1 α φ₁ + ckHolderNorm 1 1 α φ₂) :=
      hw₁_bd.trans (mul_le_mul_of_nonneg_left (ckHolderNorm_add_le hφ₁ hφ₂) hC_lin_pos.le)
    rw [ckHolderNorm_congr hdiff_eq]
    calc ckHolderNorm 1 1 α _
        ≤ K_bil * (ckHolderNorm 1 1 α w₁ + ckHolderNorm 1 1 α (partialLastClosedBall hN1 w₁) +
            weightedEqHessHolderNorm hN1 α w₁) *
          (ckHolderNorm 1 1 α w₂ + ckHolderNorm 1 1 α (partialLastClosedBall hN1 w₂) +
            weightedEqHessHolderNorm hN1 α w₂) := hgi_bd
      _ ≤ K_bil * (C_lin * (ckHolderNorm 1 1 α φ₁ + ckHolderNorm 1 1 α φ₂)) *
            (C_lin * ckHolderNorm 1 1 α (fun x ↦ φ₁ x - φ₂ x)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hw₁_bd' hK_bil_pos.le) hw₂_bd hEw₂_nn
            (mul_nonneg hK_bil_pos.le (mul_nonneg hC_lin_pos.le
              (add_nonneg (ckHolderNorm_nonneg _ _ _ _) (ckHolderNorm_nonneg _ _ _ _))))
      _ = C₁ * (ckHolderNorm 1 1 α φ₁ + ckHolderNorm 1 1 α φ₂) *
            ckHolderNorm 1 1 α (fun x ↦ φ₁ x - φ₂ x) := by dsimp only [C₁]; ring

end Papers.arxiv_2212_00413
