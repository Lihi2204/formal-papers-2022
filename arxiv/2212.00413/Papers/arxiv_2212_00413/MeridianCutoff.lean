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

public import Papers.arxiv_2212_00413.MeridianSlice
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Meridian-Cutoff Operator $\mathcal{J}$: Symmetry and $C^{1+\alpha}(\overline{B})$ Bounds

This module constructs the smooth even cutoff function `cutoffEta` ($\eta \in C^\infty(\mathbb{R})$)
and the meridian-cutoff operator `meridianCutOp` ($\mathcal{J}[\phi]$), proves sphere agreement
(`meridianCutOp_eq_self_on_sphere`) and axial/reflection symmetry preservation
(`isAxiallySymmetric_meridianCutOp`, `isEvenLast_meridianCutOp`), and establishes the closed-ball
$C^{1+\alpha}(\overline{B})$ regularity and linear norm bound for $\mathcal{J}[\phi]$
(`exists_ckHolderNorm_meridianCutOp_le`).

## Main declarations

* `Papers.arxiv_2212_00413.cutoffEta`, `Papers.arxiv_2212_00413.meridianCutOp`.
* `Papers.arxiv_2212_00413.meridianCutOp_eq_self_on_sphere`,
  `Papers.arxiv_2212_00413.isAxiallySymmetric_meridianCutOp`,
  `Papers.arxiv_2212_00413.isEvenLast_meridianCutOp`.
* `Papers.arxiv_2212_00413.exists_ckHolderNorm_meridianCutOp_le`,
  `Papers.arxiv_2212_00413.meridianCutOp_heightPotential`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2212.00413`) Section 4.1
 (re-exported via `MeridianSlice`) and Section 4.2
, , .

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_00413

open Filter Metric Set Topology
open scoped ContDiff Interval NNReal

variable {N : ℕ}

/-! ### Smooth Cutoff $\eta$ and Meridian-Cutoff Operator $\mathcal{J}$ -/

@[reducible]
private def cutoffEtaBump : ContDiffBump (0 : ℝ) :=
  ⟨1 / 3, 2 / 3, by norm_num, by norm_num⟩

/-- Smooth even cutoff function $\eta \in C^\infty(\mathbb{R})$ taking values in $[0, 1]$, equal to
$1$ for $|t| \le 1/3$ and $0$ for $|t| \ge 2/3$. -/
def cutoffEta (t : ℝ) : ℝ := cutoffEtaBump t

theorem contDiff_cutoffEta : ContDiff ℝ (⊤ : ℕ∞) cutoffEta :=
  cutoffEtaBump.contDiff

theorem cutoffEta_eq_one_of_abs_le {t : ℝ} (ht : |t| ≤ 1 / 3) : cutoffEta t = 1 :=
  cutoffEtaBump.one_of_mem_closedBall (by simpa [cutoffEtaBump, Real.dist_eq] using ht)

theorem cutoffEta_eq_zero_of_le_abs {t : ℝ} (ht : 2 / 3 ≤ |t|) : cutoffEta t = 0 :=
  cutoffEtaBump.zero_of_le_dist (by simpa [cutoffEtaBump, Real.dist_eq] using ht)

theorem cutoffEta_nonneg (t : ℝ) : 0 ≤ cutoffEta t :=
  cutoffEtaBump.nonneg

theorem cutoffEta_le_one (t : ℝ) : cutoffEta t ≤ 1 :=
  cutoffEtaBump.le_one

theorem cutoffEta_mem_Icc (t : ℝ) : 0 ≤ cutoffEta t ∧ cutoffEta t ≤ 1 :=
  ⟨cutoffEta_nonneg t, cutoffEta_le_one t⟩

@[simp]
theorem cutoffEta_neg (t : ℝ) : cutoffEta (-t) = cutoffEta t :=
  cutoffEtaBump.neg t

/-- The meridian-cutoff operator
$\mathcal{J}[\phi](x) = \eta(x_N)\,\phi(\sqrt{1 - x_N^2}\,e_1', x_N) + (1 - \eta(x_N))\,\phi(x)$
for $N \ge 2$. -/
def meridianCutOp (hN : 2 ≤ N) (ϕ : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  cutoffEta (lastCoord (N := N) (by omega) x) * ϕ (equatorialCircleLift hN x) +
    (1 - cutoffEta (lastCoord (N := N) (by omega) x)) * ϕ x

theorem meridianCutOp_def (hN : 2 ≤ N) (ϕ : EuclideanSpace ℝ (Fin N) → ℝ) :
    meridianCutOp hN ϕ = fun x ↦
      cutoffEta (lastCoord (N := N) (by omega) x) * ϕ (equatorialCircleLift hN x) +
        (1 - cutoffEta (lastCoord (N := N) (by omega) x)) * ϕ x := by rfl

@[simp]
theorem meridianCutOp_apply (hN : 2 ≤ N) (ϕ : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    meridianCutOp hN ϕ x =
      cutoffEta (lastCoord (N := N) (by omega) x) * ϕ (equatorialCircleLift hN x) +
        (1 - cutoffEta (lastCoord (N := N) (by omega) x)) * ϕ x := by rfl

theorem meridianCutOp_add (hN : 2 ≤ N) (ϕ₁ ϕ₂ : EuclideanSpace ℝ (Fin N) → ℝ) :
    meridianCutOp hN (ϕ₁ + ϕ₂) = meridianCutOp hN ϕ₁ + meridianCutOp hN ϕ₂ := by
  funext x; simp only [meridianCutOp_apply, Pi.add_apply]; ring

theorem meridianCutOp_sub (hN : 2 ≤ N) (ϕ₁ ϕ₂ : EuclideanSpace ℝ (Fin N) → ℝ) :
    meridianCutOp hN (ϕ₁ - ϕ₂) = meridianCutOp hN ϕ₁ - meridianCutOp hN ϕ₂ := by
  funext x; simp only [meridianCutOp_apply, Pi.sub_apply]; ring

theorem meridianCutOp_smul (hN : 2 ≤ N) (c : ℝ) (ϕ : EuclideanSpace ℝ (Fin N) → ℝ) :
    meridianCutOp hN (c • ϕ) = c • meridianCutOp hN ϕ := by
  funext x; simp only [meridianCutOp_apply, Pi.smul_apply, smul_eq_mul]; ring

@[simp]
theorem meridianCutOp_zero (hN : 2 ≤ N) :
    meridianCutOp hN (0 : EuclideanSpace ℝ (Fin N) → ℝ) = 0 := by
  funext x; simp

theorem meridianCutOp_neg (hN : 2 ≤ N) (ϕ : EuclideanSpace ℝ (Fin N) → ℝ) :
    meridianCutOp hN (-ϕ) = -meridianCutOp hN ϕ := by
  funext x; simp only [meridianCutOp_apply, Pi.neg_apply]; ring

/-! ### Boundary Agreement on $\mathcal{S}$ and Symmetry Preservation -/

/-- If $\phi$ is axially symmetric around the $x_N$-axis on $\overline{B}$, then
$\mathcal{J}[\phi] = \phi$ on the unit sphere $\mathcal{S} = \partial B$. -/
theorem meridianCutOp_eq_self_on_sphere (hN : 2 ≤ N) {ϕ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hϕ : IsAxiallySymmetric hN ϕ) {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ Metric.sphere 0 1) :
    meridianCutOp hN ϕ x = ϕ x := by
  rw [meridianCutOp_apply, equatorialCircleLift_eq_axialProj_of_mem_sphere hN hx,
    ← (isAxiallySymmetric_def hN ϕ).mp hϕ x (sphere_subset_closedBall hx)]
  ring

/-- If $\phi$ is axially symmetric around the $x_N$-axis on $\overline{B}$, then so is
$\mathcal{J}[\phi]$. -/
theorem isAxiallySymmetric_meridianCutOp (hN : 2 ≤ N) {ϕ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hϕ : IsAxiallySymmetric hN ϕ) :
    IsAxiallySymmetric hN (meridianCutOp hN ϕ) := by
  rw [isAxiallySymmetric_def]
  intro x hx
  have hlift : equatorialCircleLift hN (axialProj hN x) = equatorialCircleLift hN x := by
    rw [equatorialCircleLift_def, equatorialCircleLift_def, lastCoord_axialProj]
  rw [meridianCutOp_apply, meridianCutOp_apply, lastCoord_axialProj, hlift,
    (isAxiallySymmetric_def hN ϕ).mp hϕ x hx]

/-- If $\phi$ is even in $x_N$ on $\overline{B}$, then so is $\mathcal{J}[\phi]$. -/
theorem isEvenLast_meridianCutOp (hN : 2 ≤ N) {ϕ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hϕ : IsEvenLast (N := N) (by omega) ϕ) :
    IsEvenLast (N := N) (by omega) (meridianCutOp hN ϕ) := by
  have hN1 : 1 ≤ N := by omega
  rw [isEvenLast_def]
  intro x hx
  have hlift : equatorialCircleLift hN (reflectLast hN1 x) =
      reflectLast hN1 (equatorialCircleLift hN x) := by
    rw [equatorialCircleLift_def, equatorialCircleLift_def, lastCoord_reflectLast, neg_sq,
      reflectLast_def, equatorialProj_equatorialJoin, lastCoord_equatorialJoin]
  have hmem : equatorialCircleLift hN x ∈ Metric.closedBall 0 1 :=
    sphere_subset_closedBall (equatorialCircleLift_mem_sphere hN
      ((abs_lastCoord_le_norm hN1 x).trans (by simpa [mem_closedBall_zero_iff] using hx)))
  rw [meridianCutOp_apply, meridianCutOp_apply, lastCoord_reflectLast, cutoffEta_neg, hlift,
    (isEvenLast_def hN1 ϕ).mp hϕ _ hmem, (isEvenLast_def hN1 ϕ).mp hϕ x hx]

/-! ### Closed-Ball $C^{1+\alpha}(\overline{B})$ Regularity and Estimate for $\mathcal{J}[\phi]$ -/

private theorem memCkHolderClosedBall_zero_sub {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {u v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : MemCkHolderClosedBall 1 0 α u) (hv : MemCkHolderClosedBall 1 0 α v) :
    MemCkHolderClosedBall 1 0 α (fun x ↦ u x - v x) ∧
      holderNormOn α (Metric.closedBall 0 1) (fun x ↦ u x - v x) ≤
        holderNormOn α (Metric.closedBall 0 1) u +
          holderNormOn α (Metric.closedBall 0 1) v := by
  obtain ⟨Kv, hKv⟩ := (memCkHolderClosedBall_zero_iff hα0 hα1).mp hv
  have hv_neg : MemCkHolderClosedBall 1 0 α (fun x ↦ -v x) :=
    (memCkHolderClosedBall_zero_iff hα0 hα1).mpr ⟨(Kv : ℝ).toNNReal,
      holderOnWith_of_forall_abs_sub_le Kv.coe_nonneg fun x hx y hy ↦ by
        rw [show -v x - -v y = -(v x - v y) by ring, abs_neg]
        simpa [Real.dist_eq] using hKv.dist_le hx hy⟩
  have hnorm_neg : holderNormOn α (Metric.closedBall 0 1) (fun x ↦ -v x) =
      holderNormOn α (Metric.closedBall 0 1) v := by
    rw [holderNormOn_def, holderNormOn_def, supNormOn_neg, holderSeminormOn_neg]
  obtain ⟨hm, hb⟩ := memCkHolderClosedBall_zero_add hα0 hα1 hu hv_neg
  simpa only [sub_eq_add_neg, hnorm_neg] using And.intro hm hb

private theorem memCkHolderClosedBall_zero_mul {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {u v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : MemCkHolderClosedBall 1 0 α u) (hv : MemCkHolderClosedBall 1 0 α v) :
    MemCkHolderClosedBall 1 0 α (fun x ↦ u x * v x) ∧
      holderNormOn α (Metric.closedBall 0 1) (fun x ↦ u x * v x) ≤
        holderNormOn α (Metric.closedBall 0 1) u *
          holderNormOn α (Metric.closedBall 0 1) v := by
  obtain ⟨Ku, hKu⟩ := (memCkHolderClosedBall_zero_iff hα0 hα1).mp hu
  obtain ⟨Kv, hKv⟩ := (memCkHolderClosedBall_zero_iff hα0 hα1).mp hv
  have hcpt := isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) 1
  have hu_b := bddAbove_abs_image_of_continuousOn hcpt (hKu.continuousOn hα0)
  have hv_b := bddAbove_abs_image_of_continuousOn hcpt (hKv.continuousOn hα0)
  let M : ℝ := supNormOn (Metric.closedBall 0 1) u * Kv + Ku * supNormOn (Metric.closedBall 0 1) v
  have hM0 : 0 ≤ M := add_nonneg
    (mul_nonneg (supNormOn_nonneg _ _) Kv.coe_nonneg)
    (mul_nonneg Ku.coe_nonneg (supNormOn_nonneg _ _))
  have hmul : HolderOnWith M.toNNReal ⟨α, hα0.le⟩ (fun x ↦ u x * v x) (Metric.closedBall 0 1) :=
    holderOnWith_of_forall_abs_sub_le hM0 fun x hx y hy ↦ by
      rw [show u x * v x - u y * v y = u x * (v x - v y) + (u x - u y) * v y by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, add_mul, mul_assoc, mul_assoc]
      refine add_le_add ?_ ?_
      · exact mul_le_mul (abs_le_supNormOn hu_b hx)
          (by simpa [Real.dist_eq] using hKv.dist_le hx hy) (abs_nonneg _) (supNormOn_nonneg _ _)
      · rw [mul_comm (supNormOn _ v), ← mul_assoc]
        exact mul_le_mul (by simpa [Real.dist_eq] using hKu.dist_le hx hy)
          (abs_le_supNormOn hv_b hy) (abs_nonneg _)
          (mul_nonneg Ku.coe_nonneg (Real.rpow_nonneg dist_nonneg α))
  have hle : holderNormOn α (Metric.closedBall 0 1) (fun x ↦ u x * v x) ≤
      holderNormOn α (Metric.closedBall 0 1) u * holderNormOn α (Metric.closedBall 0 1) v :=
    holderNormOn_mul_le (α := ⟨α, hα0.le⟩) hα0 hu_b hv_b ⟨Ku, hKu⟩ ⟨Kv, hKv⟩
  exact ⟨(memCkHolderClosedBall_zero_iff hα0 hα1).mpr ⟨M.toNNReal, hmul⟩, hle⟩

private theorem dist_le_two_rpow_mul_dist_rpow {E : Type*} [NormedAddCommGroup E]
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {x y : E} (hx : x ∈ Metric.closedBall 0 1) (hy : y ∈ Metric.closedBall 0 1) :
    dist x y ≤ (2 : ℝ) ^ (1 - α) * dist x y ^ α := by
  rcases eq_or_ne (dist x y) 0 with hd0 | hd_ne
  · rw [hd0, Real.zero_rpow hα0.ne', mul_zero]
  · have hd_pos : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm hd_ne)
    have hd2 : dist x y ≤ 2 :=
      (dist_triangle x 0 y).trans ((add_le_add (mem_closedBall.mp hx)
        (mem_closedBall'.mp hy)).trans_eq (by norm_num))
    calc dist x y = dist x y ^ ((1 - α) + α) := by rw [sub_add_cancel, Real.rpow_one]
      _ = dist x y ^ (1 - α) * dist x y ^ α := Real.rpow_add hd_pos (1 - α) α
      _ ≤ (2 : ℝ) ^ (1 - α) * dist x y ^ α :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow dist_nonneg hd2 (by linarith))
            (Real.rpow_nonneg dist_nonneg α)

private theorem memCkHolderClosedBall_zero_comp_lastCoord (hN : 1 ≤ N) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) :
    MemCkHolderClosedBall 1 0 α (fun x : EuclideanSpace ℝ (Fin N) ↦ ψ (lastCoord hN x)) := by
  obtain ⟨M, hM0, hlip⟩ := exists_lipschitz_Icc_of_contDiff hψ
  refine (memCkHolderClosedBall_zero_iff hα0 hα1).mpr
    ⟨(M * (2 : ℝ) ^ (1 - α)).toNNReal,
      holderOnWith_of_forall_abs_sub_le (by positivity) fun x hx y hy ↦ ?_⟩
  have hxI : lastCoord hN x ∈ Set.Icc (-1 : ℝ) 1 :=
    abs_le.mp ((abs_lastCoord_le_norm hN x).trans (by simpa [mem_closedBall_zero_iff] using hx))
  have hyI : lastCoord hN y ∈ Set.Icc (-1 : ℝ) 1 :=
    abs_le.mp ((abs_lastCoord_le_norm hN y).trans (by simpa [mem_closedBall_zero_iff] using hy))
  have hlc : |lastCoord hN x - lastCoord hN y| ≤ dist x y := by
    rw [← lastCoordCLM_apply, ← lastCoordCLM_apply, ← map_sub, lastCoordCLM_apply, dist_eq_norm]
    exact abs_lastCoord_le_norm hN (x - y)
  calc |ψ (lastCoord hN x) - ψ (lastCoord hN y)|
      ≤ M * |lastCoord hN x - lastCoord hN y| := hlip _ hxI _ hyI
    _ ≤ M * dist x y := mul_le_mul_of_nonneg_left hlc hM0
    _ ≤ M * ((2 : ℝ) ^ (1 - α) * dist x y ^ α) :=
        mul_le_mul_of_nonneg_left (dist_le_two_rpow_mul_dist_rpow hα0 hα1 hx hy) hM0
    _ = (M * (2 : ℝ) ^ (1 - α)) * dist x y ^ α := by ring

private theorem lastCoord_eq_coe_clm (hN : 1 ≤ N) :
    lastCoord hN = ⇑(lastCoordCLM hN) :=
  funext fun x ↦ (lastCoordCLM_apply hN x).symm

private theorem contDiffOn_one_closedBall_of_fderiv_eqOn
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

private def meridianTerm1 (hN : 2 ≤ N) (ϕ : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  cutoffEta (lastCoord (N := N) (by omega) x) * ϕ (equatorialCircleLift hN x)

private def meridianTerm2 (hN : 1 ≤ N) (ϕ : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (1 - cutoffEta (lastCoord hN x)) * ϕ x

private theorem contDiff_meridianTerm1_and_fderiv (hN : 2 ≤ N) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {ϕ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hϕ0 : MemCkHolderClosedBall 1 0 α ϕ)
    (hϕ_cd : ContDiffOn ℝ 1 ϕ (Metric.ball 0 1))
    (hϕ_last : MemCkHolderClosedBall 1 0 α (partialLastIntExt (N := N) (by omega) ϕ))
    (hϕ_eq : ∀ j : Fin (N - 1), MemCkHolderClosedBall 1 0 α
      (weightedEqGradExt (N := N) (by omega) ϕ j)) :
    let g₁ : ℝ → ℝ := fun t ↦
      partialLastIntExt (N := N) (by omega) ϕ (clampedCurve hN t) -
        (1 / Real.sqrt (1 - (cutoffChi t * t) ^ 2)) *
          weightedMeridianGradExt hN ϕ (clampedCurve hN t)
    let df₁ : ℝ → ℝ := fun t ↦
      deriv cutoffEta t * ϕ (clampedCurve hN t) + cutoffEta t * g₁ t
    ContDiffOn ℝ 1 (meridianTerm1 hN ϕ) (Metric.closedBall 0 1) ∧
      ∀ i : Fin N, ∀ x ∈ Metric.closedBall 0 1,
        multiDerivWithin (Pi.single i 1) (meridianTerm1 hN ϕ) (Metric.closedBall 0 1) x =
          if i = lastIdx (N := N) (by omega) then df₁ (lastCoord (N := N) (by omega) x) else 0 := by
  have hN1 : 1 ≤ N := by omega
  intro g₁ df₁
  obtain ⟨hF₂_mem, _⟩ := memCkHolderClosedBall_weightedMeridianGradExt hN hα0 hα1 hϕ_eq
  obtain ⟨K₀, hK₀⟩ := (memCkHolderClosedBall_zero_iff hα0 hα1).mp hϕ0
  obtain ⟨K₁, hK₁⟩ := (memCkHolderClosedBall_zero_iff hα0 hα1).mp hϕ_last
  obtain ⟨K₂, hK₂⟩ := (memCkHolderClosedBall_zero_iff hα0 hα1).mp hF₂_mem
  let f₁ : ℝ → ℝ := fun t ↦ cutoffEta t * ϕ (clampedCurve hN t)
  have hf₁_eq_term1 : meridianTerm1 hN ϕ = f₁ ∘ lastCoordCLM hN1 := by
    funext x
    dsimp only [meridianTerm1, f₁, Function.comp_apply]
    rw [lastCoordCLM_apply, equatorialCircleLift_eq_meridianCurve]
    by_cases ht : |lastCoord hN1 x| ≤ 3 / 4
    · rw [clampedCurve_eq_meridianCurve_of_abs_le hN ht]
    · have ht' : 3 / 4 < |lastCoord hN1 x| := not_le.mp ht
      have hz : cutoffEta (lastCoord hN1 x) = 0 := cutoffEta_eq_zero_of_le_abs (by linarith)
      simp [hz]
  have hg₁_cont : Continuous g₁ :=
    ((hK₁.continuousOn hα0).comp_continuous (continuous_clampedCurve hN)
      (clampedCurve_mem_closedBall hN)).sub
      ((continuous_const.div contDiff_clampedSqrt.continuous fun s ↦
        Real.sqrt_ne_zero'.mpr (by linarith [one_sub_cutoffChi_mul_sq_ge s])).mul
        ((hK₂.continuousOn hα0).comp_continuous (continuous_clampedCurve hN)
          (clampedCurve_mem_closedBall hN)))
  have hdf₁_cont : Continuous df₁ :=
    (((contDiff_cutoffEta.of_le (by simp)).continuous_deriv le_rfl).mul
      ((hK₀.continuousOn hα0).comp_continuous (continuous_clampedCurve hN)
        (clampedCurve_mem_closedBall hN))).add
      (contDiff_cutoffEta.continuous.mul hg₁_cont)
  have hf₁_deriv : ∀ t : ℝ, HasDerivAt f₁ (df₁ t) t := fun t ↦ by
    by_cases ht : |t| < 3 / 4
    · have ht_Ioo : t ∈ Set.Ioo (-3 / 4 : ℝ) (3 / 4) :=
        ⟨by linarith [(abs_lt.mp ht).1], (abs_lt.mp ht).2⟩
      have hloc : (fun s ↦ ϕ (clampedCurve hN s)) =ᶠ[𝓝 t]
          fun s ↦ ϕ (clampedCurve hN 0) + ∫ u in (0 : ℝ)..s, g₁ u := by
        filter_upwards [Ioo_mem_nhds ht_Ioo.1 ht_Ioo.2] with s hs
        have hrep := clampedCurve_integral_representation hN hα0 hα1 hϕ0 hϕ_cd hϕ_last hϕ_eq
          ⟨hs.1.le, hs.2.le⟩
        linarith
      have hint_d : HasDerivAt (fun s ↦ ϕ (clampedCurve hN 0) + ∫ u in (0 : ℝ)..s, g₁ u)
          (g₁ t) t :=
        (intervalIntegral.integral_hasDerivAt_right (hg₁_cont.intervalIntegrable 0 t)
          hg₁_cont.stronglyMeasurable.stronglyMeasurableAtFilter hg₁_cont.continuousAt).const_add
          (ϕ (clampedCurve hN 0))
      have hη_d : HasDerivAt cutoffEta (deriv cutoffEta t) t :=
        ((contDiff_cutoffEta.of_le (by simp)).differentiable one_ne_zero t).hasDerivAt
      exact hη_d.mul (hint_d.congr_of_eventuallyEq hloc)
    · have ht' : 3 / 4 ≤ |t| := not_lt.mp ht
      have hopen : IsOpen {s : ℝ | 2 / 3 < |s|} := isOpen_lt continuous_const continuous_abs
      have ht_mem : t ∈ {s : ℝ | 2 / 3 < |s|} := by change 2 / 3 < |t|; linarith
      have hη_zero : cutoffEta =ᶠ[𝓝 t] 0 := by
        filter_upwards [hopen.mem_nhds ht_mem] with s hs
        exact cutoffEta_eq_zero_of_le_abs (le_of_lt hs)
      have hf₁_zero : f₁ =ᶠ[𝓝 t] 0 := by
        filter_upwards [hη_zero] with s hs; simp [f₁, hs]
      have hdη0 : deriv cutoffEta t = 0 := by rw [hη_zero.deriv_eq]; simp
      have hη0 : cutoffEta t = 0 := cutoffEta_eq_zero_of_le_abs (by linarith)
      have hdf0 : df₁ t = 0 := by simp [df₁, hdη0, hη0]
      rw [hdf0]
      exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hf₁_zero
  have hf₁_cd : ContDiff ℝ 1 f₁ := contDiff_one_iff_deriv.mpr
    ⟨fun t ↦ (hf₁_deriv t).differentiableAt, by
      rwa [show deriv f₁ = df₁ from funext fun t ↦ (hf₁_deriv t).deriv]⟩
  have hterm1_cd : ContDiff ℝ 1 (meridianTerm1 hN ϕ) := by
    rw [hf₁_eq_term1]; exact hf₁_cd.comp (lastCoordCLM hN1).contDiff
  refine ⟨hterm1_cd.contDiffOn, fun i x hx ↦ ?_⟩
  have hfd : HasFDerivAt (meridianTerm1 hN ϕ)
      (df₁ (lastCoord hN1 x) • lastCoordCLM hN1) x := by
    rw [hf₁_eq_term1]
    have hcomp := ((hf₁_deriv (lastCoordCLM hN1 x)).hasFDerivAt).comp x
      (lastCoordCLM hN1).hasFDerivAt
    refine hcomp.congr_fderiv ?_
    ext v; simp [mul_comm]
  have hsingle0 : (Pi.single i 1 : Fin N → ℕ) = 0 + Pi.single i 1 := (zero_add _).symm
  have hm0 : (multiOrder (0 : Fin N → ℕ) : ℕ∞ω) + 1 = 1 := by simp [multiOrder_def]
  rw [hsingle0, multiDerivWithin_closedBall_add_single 0 i one_pos
    (by rw [hm0]; exact hterm1_cd.contDiffOn) hx,
    show multiDerivWithin 0 (meridianTerm1 hN ϕ) (Metric.closedBall 0 1) = meridianTerm1 hN ϕ from
      funext (multiDerivWithin_zero _ _),
    hfd.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_closedBall one_pos x hx),
    smul_apply, lastCoordCLM_apply, smul_eq_mul]
  by_cases hi : i = lastIdx hN1
  · subst hi; simp
  · simp [hi, lastCoord_single_ne hN1 hi]

private def zetaCutoff (t : ℝ) : ℝ :=
  if t = 0 then 0 else (1 - cutoffEta t) / t

private theorem zetaCutoff_mul (t : ℝ) : zetaCutoff t * t = 1 - cutoffEta t := by
  dsimp only [zetaCutoff]
  split_ifs with h0
  · subst h0; rw [zero_mul, cutoffEta_eq_one_of_abs_le (by norm_num), sub_self]
  · exact div_mul_cancel₀ (1 - cutoffEta t) h0

private theorem contDiff_zetaCutoff : ContDiff ℝ (⊤ : ℕ∞) zetaCutoff := by
  refine contDiff_iff_contDiffAt.mpr fun t ↦ ?_
  by_cases ht : t = 0
  · subst ht
    have hzero : zetaCutoff =ᶠ[𝓝 0] 0 := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 3)] with s hs
      have habs : |s| ≤ 1 / 3 := le_of_lt (by simpa [Real.dist_eq] using hs)
      simp [zetaCutoff, cutoffEta_eq_one_of_abs_le habs]
    exact contDiffAt_const.congr_of_eventuallyEq hzero
  · have heq : zetaCutoff =ᶠ[𝓝 t] fun s ↦ (1 - cutoffEta s) * s⁻¹ := by
      filter_upwards [isOpen_ne.mem_nhds ht] with s hs
      simp [zetaCutoff, hs, div_eq_mul_inv]
    exact (((contDiff_const (c := (1 : ℝ)).sub contDiff_cutoffEta).contDiffAt).mul
      (contDiffAt_inv ℝ ht)).congr_of_eventuallyEq heq

private theorem contDiffOn_meridianTerm2_and_fderiv (hN : 1 ≤ N) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {ϕ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hϕ0 : MemCkHolderClosedBall 1 0 α ϕ)
    (hϕ_cd : ContDiffOn ℝ 1 ϕ (Metric.ball 0 1))
    (hϕ_last : MemCkHolderClosedBall 1 0 α (partialLastIntExt hN ϕ))
    (hϕ_eq : ∀ j : Fin (N - 1), MemCkHolderClosedBall 1 0 α (weightedEqGradExt hN ϕ j)) :
    let P₂ : Fin N → EuclideanSpace ℝ (Fin N) → ℝ := fun i ↦
      if h : i.1 < N - 1 then
        fun x ↦ zetaCutoff (lastCoord hN x) * weightedEqGradExt hN ϕ ⟨i.1, h⟩ x
      else
        fun x ↦ -deriv cutoffEta (lastCoord hN x) * ϕ x +
          (1 - cutoffEta (lastCoord hN x)) * partialLastIntExt hN ϕ x
    ContDiffOn ℝ 1 (meridianTerm2 hN ϕ) (Metric.closedBall 0 1) ∧
      ∀ i : Fin N, ∀ x ∈ Metric.closedBall 0 1,
        multiDerivWithin (Pi.single i 1) (meridianTerm2 hN ϕ) (Metric.closedBall 0 1) x =
          P₂ i x := by
  intro P₂
  obtain ⟨K₀, hK₀⟩ := (memCkHolderClosedBall_zero_iff hα0 hα1).mp hϕ0
  obtain ⟨K₁, hK₁⟩ := (memCkHolderClosedBall_zero_iff hα0 hα1).mp hϕ_last
  have h1mη_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin N) ↦
      1 - cutoffEta (lastCoord hN x)) := by
    simp_rw [lastCoord_eq_coe_clm hN]
    exact (contDiff_const (c := (1 : ℝ)).sub contDiff_cutoffEta).comp (lastCoordCLM hN).contDiff
  have hcd_ball : ContDiffOn ℝ 1 (meridianTerm2 hN ϕ) (Metric.ball 0 1) :=
    ((h1mη_cd.of_le (by simp)).contDiffOn).mul hϕ_cd
  have hcont_cl : ContinuousOn (meridianTerm2 hN ϕ) (Metric.closedBall 0 1) :=
    h1mη_cd.continuous.continuousOn.mul (hK₀.continuousOn hα0)
  have hP₂_c : ∀ i : Fin N, ContinuousOn (P₂ i) (Metric.closedBall 0 1) := fun i ↦ by
    dsimp only [P₂]
    split_ifs with hlt
    · obtain ⟨Kj, hKj⟩ := (memCkHolderClosedBall_zero_iff hα0 hα1).mp (hϕ_eq ⟨i.1, hlt⟩)
      have hzc : Continuous (fun x : EuclideanSpace ℝ (Fin N) ↦ zetaCutoff (lastCoord hN x)) := by
        simp_rw [lastCoord_eq_coe_clm hN]
        exact contDiff_zetaCutoff.continuous.comp (lastCoordCLM hN).continuous
      exact hzc.continuousOn.mul (hKj.continuousOn hα0)
    · have hd_c : Continuous (fun x : EuclideanSpace ℝ (Fin N) ↦
          -deriv cutoffEta (lastCoord hN x)) := by
        simp_rw [lastCoord_eq_coe_clm hN]
        exact (((contDiff_cutoffEta.of_le (by simp)).continuous_deriv le_rfl).comp
          (lastCoordCLM hN).continuous).neg
      exact (hd_c.continuousOn.mul (hK₀.continuousOn hα0)).add
        (h1mη_cd.continuous.continuousOn.mul (hK₁.continuousOn hα0))
  refine contDiffOn_one_closedBall_of_fderiv_eqOn hcd_ball hcont_cl hP₂_c fun i y hy ↦ ?_
  have hη_d : HasDerivAt (fun t ↦ 1 - cutoffEta t) (-deriv cutoffEta (lastCoordCLM hN y))
      (lastCoordCLM hN y) :=
    (((contDiff_cutoffEta.of_le (by simp)).differentiable one_ne_zero
      (lastCoordCLM hN y)).hasDerivAt).const_sub (1 : ℝ)
  have h1mη_fd : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin N) ↦ 1 - cutoffEta (lastCoord hN x))
      ((-deriv cutoffEta (lastCoord hN y)) • lastCoordCLM hN) y := by
    simp_rw [lastCoord_eq_coe_clm hN]
    refine ((hη_d.hasFDerivAt).comp y (lastCoordCLM hN).hasFDerivAt).congr_fderiv ?_
    ext v; simp [mul_comm]
  have hϕ_diff : DifferentiableAt ℝ ϕ y :=
    (hϕ_cd.differentiableOn one_ne_zero _ hy).differentiableAt (isOpen_ball.mem_nhds hy)
  have hprod : HasFDerivAt (meridianTerm2 hN ϕ)
      ((1 - cutoffEta (lastCoord hN y)) • fderiv ℝ ϕ y +
        ϕ y • ((-deriv cutoffEta (lastCoord hN y)) • lastCoordCLM hN)) y :=
    h1mη_fd.mul hϕ_diff.hasFDerivAt
  have hfd_eq : fderiv ℝ (meridianTerm2 hN ϕ) y (EuclideanSpace.single i 1) =
      (-deriv cutoffEta (lastCoord hN y) * lastCoord hN (EuclideanSpace.single i 1)) * ϕ y +
        (1 - cutoffEta (lastCoord hN y)) * fderiv ℝ ϕ y (EuclideanSpace.single i 1) := by
    have h1 := congrArg (fun L : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ ↦
      L (EuclideanSpace.single i 1)) hprod.fderiv
    simp only [add_apply, smul_apply, lastCoordCLM_apply, smul_eq_mul] at h1
    linarith
  rw [hfd_eq]
  dsimp only [P₂]
  split_ifs with hlt
  · have hne_last : i ≠ lastIdx hN := by
      intro h; have := congrArg Fin.val h; rw [lastIdx_val] at this; omega
    change _ + _ = zetaCutoff (lastCoord hN y) * weightedEqGradExt hN ϕ ⟨i.1, hlt⟩ y
    rw [lastCoord_single_ne hN hne_last, mul_zero, zero_mul, zero_add,
      ← zetaCutoff_mul (lastCoord hN y), mul_assoc,
      weightedEqGradExt_def, closedBallExt_of_mem_ball _ hy]
  · have hi_last : i = lastIdx hN := Fin.ext (by rw [lastIdx_val]; have := i.2; omega)
    change _ + _ = -deriv cutoffEta (lastCoord hN y) * ϕ y +
      (1 - cutoffEta (lastCoord hN y)) * partialLastIntExt hN ϕ y
    rw [hi_last, lastCoord_single_lastIdx, mul_one, ← eLast_def hN,
      partialLastIntExt_def, closedBallExt_of_mem_ball _ hy]

private theorem sum_fin_split_last (hN : 1 ≤ N) (A : Fin N → ℝ) :
    (∑ i : Fin N, A i) =
      (∑ j : Fin (N - 1), A ⟨j.1, by omega⟩) + A (lastIdx hN) := by
  let emb : Fin (N - 1) ↪ Fin N :=
    ⟨fun j ↦ ⟨j.1, by omega⟩, fun j₁ j₂ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
  have hdisj : Disjoint (Finset.univ.map emb) {lastIdx hN} := by
    rw [Finset.disjoint_singleton_right, Finset.mem_map]
    rintro ⟨j, _, hj⟩
    have hval : j.1 = (lastIdx hN).1 := congrArg Fin.val hj
    rw [lastIdx_val] at hval; omega
  have hunion : Finset.univ.map emb ∪ {lastIdx hN} = (Finset.univ : Finset (Fin N)) := by
    ext i
    simp only [Finset.mem_union, Finset.mem_map, Finset.mem_univ, true_and,
      Finset.mem_singleton, iff_true]
    by_cases hlt : i.1 < N - 1
    · exact Or.inl ⟨⟨i.1, hlt⟩, rfl⟩
    · exact Or.inr (Fin.ext (by rw [lastIdx_val]; have := i.2; omega))
  rw [← hunion, Finset.sum_union hdisj, Finset.sum_map, Finset.sum_singleton]; rfl

/-- If $\phi \in C^\alpha(\overline{B}) \cap C^1(B)$ satisfies $\partial_{x_N} \phi \in
C^\alpha(\overline{B})$ and $x_N \nabla_{x'} \phi \in C^\alpha(\overline{B})$, then
$\mathcal{J}[\phi] \in C^{1+\alpha}(\overline{B})$ with norm bounded linearly by
$|\phi|_{\alpha,\overline{B}} + |\partial_{x_N} \phi|_{\alpha,\overline{B}} +
|x_N \nabla_{x'} \phi|_{\alpha,\overline{B}}$. -/
theorem exists_ckHolderNorm_meridianCutOp_le (hN : 2 ≤ N) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ ϕ : EuclideanSpace ℝ (Fin N) → ℝ,
      MemCkHolderClosedBall 1 0 α ϕ →
      ContDiffOn ℝ 1 ϕ (Metric.ball 0 1) →
      MemCkHolderClosedBall 1 0 α (partialLastIntExt (N := N) (by omega) ϕ) →
      (∀ j : Fin (N - 1), MemCkHolderClosedBall 1 0 α
        (weightedEqGradExt (N := N) (by omega) ϕ j)) →
      MemCkHolderClosedBall 1 1 α (meridianCutOp hN ϕ) ∧
        ckHolderNorm 1 1 α (meridianCutOp hN ϕ) ≤
          C * (holderNormOn α (Metric.closedBall 0 1) ϕ +
            holderNormOn α (Metric.closedBall 0 1) (partialLastIntExt (N := N) (by omega) ϕ) +
            weightedEqGradHolderNorm (N := N) (by omega) α ϕ) := by
  have hN1 : 1 ≤ N := by omega
  let S : Set (EuclideanSpace ℝ (Fin N)) := Metric.closedBall 0 1
  obtain ⟨Kpull, hKpull1, hpull⟩ := exists_clampedCurve_pullback_holder_le hN hα0 hα1
  let wEta : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ cutoffEta (lastCoord hN1 x)
  let wOneSubEta : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ 1 - cutoffEta (lastCoord hN1 x)
  let wDerivEta : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ deriv cutoffEta (lastCoord hN1 x)
  let wNegDerivEta : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ -deriv cutoffEta (lastCoord hN1 x)
  let wInvSqrtEta : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦
    cutoffEta (lastCoord hN1 x) /
      Real.sqrt (1 - (cutoffChi (lastCoord hN1 x) * lastCoord hN1 x) ^ 2)
  let wZeta : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ zetaCutoff (lastCoord hN1 x)
  have hwEta := memCkHolderClosedBall_zero_comp_lastCoord hN1 hα0 hα1
    (contDiff_cutoffEta.of_le (by simp))
  have hwOneSubEta := memCkHolderClosedBall_zero_comp_lastCoord hN1 hα0 hα1
    ((contDiff_const (c := (1 : ℝ)).sub contDiff_cutoffEta).of_le (by simp))
  have hderiv_cd : ContDiff ℝ 1 (deriv cutoffEta) :=
    ((contDiff_infty_iff_deriv.mp contDiff_cutoffEta).2).of_le (by simp)
  have hwDerivEta := memCkHolderClosedBall_zero_comp_lastCoord hN1 hα0 hα1 hderiv_cd
  have hwNegDerivEta := memCkHolderClosedBall_zero_comp_lastCoord hN1 hα0 hα1 hderiv_cd.neg
  have hinvSqrt_cd : ContDiff ℝ 1 (fun t : ℝ ↦
      cutoffEta t / Real.sqrt (1 - (cutoffChi t * t) ^ 2)) :=
    (contDiff_cutoffEta.div contDiff_clampedSqrt fun t ↦
      Real.sqrt_ne_zero'.mpr (by linarith [one_sub_cutoffChi_mul_sq_ge t])).of_le (by simp)
  have hwInvSqrtEta := memCkHolderClosedBall_zero_comp_lastCoord hN1 hα0 hα1 hinvSqrt_cd
  have hwZeta := memCkHolderClosedBall_zero_comp_lastCoord hN1 hα0 hα1
    (contDiff_zetaCutoff.of_le (by simp))
  let c₁ : ℝ := 1 + holderNormOn α S wDerivEta * Kpull + holderNormOn α S wNegDerivEta
  let c₂ : ℝ := holderNormOn α S wEta * Kpull + holderNormOn α S wOneSubEta
  let c₃ : ℝ := holderNormOn α S wInvSqrtEta * Kpull + holderNormOn α S wZeta
  let C₀ : ℝ := max c₁ (max c₂ c₃)
  have hC₀_pos : 0 < C₀ := by
    refine lt_of_lt_of_le zero_lt_one ((?_: 1 ≤ c₁).trans (le_max_left c₁ _))
    dsimp only [c₁]
    have := mul_nonneg (holderNormOn_nonneg α S wDerivEta) (by linarith : 0 ≤ Kpull)
    linarith [holderNormOn_nonneg α S wNegDerivEta]
  refine ⟨C₀, hC₀_pos, fun ϕ hϕ0 hϕ_cd hϕ_last hϕ_eq ↦ ?_⟩
  obtain ⟨hF₂_mem, hF₂_le⟩ := memCkHolderClosedBall_weightedMeridianGradExt hN hα0 hα1 hϕ_eq
  obtain ⟨hcd1, hP1⟩ := contDiff_meridianTerm1_and_fderiv hN hα0 hα1 hϕ0 hϕ_cd hϕ_last hϕ_eq
  obtain ⟨hcd2, hP2⟩ := contDiffOn_meridianTerm2_and_fderiv hN1 hα0 hα1 hϕ0 hϕ_cd hϕ_last hϕ_eq
  have hop_eq : meridianCutOp hN ϕ = meridianTerm1 hN ϕ + meridianTerm2 hN1 ϕ := rfl
  have hcd_op : ContDiffOn ℝ 1 (meridianCutOp hN ϕ) S := by rw [hop_eq]; exact hcd1.add hcd2
  obtain ⟨K₀, hK₀⟩ := (memCkHolderClosedBall_zero_iff hα0 hα1).mp hϕ0
  have hϕ_b := bddAbove_abs_image_of_continuousOn
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) 1) (hK₀.continuousOn hα0)
  have hsup_op : supNormOn S (meridianCutOp hN ϕ) ≤ holderNormOn α S ϕ := by
    refine (supNormOn_le_of_forall (supNormOn_nonneg S ϕ) fun x hx ↦ ?_).trans
      (by rw [holderNormOn_def]; exact le_add_of_nonneg_right (holderSeminormOn_nonneg α S ϕ))
    rw [meridianCutOp_apply]
    have hη0 := cutoffEta_nonneg (lastCoord hN1 x)
    have hη1 := cutoffEta_le_one (lastCoord hN1 x)
    have hmem_lift : equatorialCircleLift hN x ∈ S :=
      sphere_subset_closedBall (equatorialCircleLift_mem_sphere hN
        ((abs_lastCoord_le_norm hN1 x).trans (by simpa [S, mem_closedBall_zero_iff] using hx)))
    have hb1 := abs_le_supNormOn hϕ_b hmem_lift
    have hb2 := abs_le_supNormOn hϕ_b hx
    calc |cutoffEta (lastCoord hN1 x) * ϕ (equatorialCircleLift hN x) +
            (1 - cutoffEta (lastCoord hN1 x)) * ϕ x|
        ≤ cutoffEta (lastCoord hN1 x) * |ϕ (equatorialCircleLift hN x)| +
            (1 - cutoffEta (lastCoord hN1 x)) * |ϕ x| := by
          refine (abs_add_le _ _).trans_eq ?_
          rw [abs_mul, abs_mul, abs_of_nonneg hη0,
            abs_of_nonneg (a := 1 - cutoffEta (lastCoord hN1 x)) (by linarith)]
      _ ≤ cutoffEta (lastCoord hN1 x) * supNormOn S ϕ +
            (1 - cutoffEta (lastCoord hN1 x)) * supNormOn S ϕ :=
          add_le_add (mul_le_mul_of_nonneg_left hb1 hη0)
            (mul_le_mul_of_nonneg_left hb2 (by linarith))
      _ = supNormOn S ϕ := by ring
  obtain ⟨hpϕ_m, hpϕ_b⟩ := hpull ϕ hϕ0
  obtain ⟨hpL_m, hpL_b⟩ := hpull (partialLastIntExt hN1 ϕ) hϕ_last
  obtain ⟨hpE_m, hpE_b⟩ := hpull (weightedMeridianGradExt hN ϕ) hF₂_mem
  obtain ⟨hm_d1a, hb_d1a⟩ := memCkHolderClosedBall_zero_mul hα0 hα1 hwDerivEta hpϕ_m
  obtain ⟨hm_d1b, hb_d1b⟩ := memCkHolderClosedBall_zero_mul hα0 hα1 hwEta hpL_m
  obtain ⟨hm_d1c, hb_d1c⟩ := memCkHolderClosedBall_zero_mul hα0 hα1 hwInvSqrtEta hpE_m
  obtain ⟨hm_d1bc, hb_d1bc⟩ := memCkHolderClosedBall_zero_sub hα0 hα1 hm_d1b hm_d1c
  obtain ⟨hm_df1, hb_df1⟩ := memCkHolderClosedBall_zero_add hα0 hα1 hm_d1a hm_d1bc
  obtain ⟨hm_d2a, hb_d2a⟩ := memCkHolderClosedBall_zero_mul hα0 hα1 hwNegDerivEta hϕ0
  obtain ⟨hm_d2b, hb_d2b⟩ := memCkHolderClosedBall_zero_mul hα0 hα1 hwOneSubEta hϕ_last
  obtain ⟨hm_P2last, hb_P2last⟩ := memCkHolderClosedBall_zero_add hα0 hα1 hm_d2a hm_d2b
  obtain ⟨hm_last_tot, hb_last_tot⟩ := memCkHolderClosedBall_zero_add hα0 hα1 hm_df1 hm_P2last
  have hderiv_op : ∀ i : Fin N, ∀ x ∈ S,
      multiDerivWithin (Pi.single i 1) (meridianCutOp hN ϕ) S x =
        multiDerivWithin (Pi.single i 1) (meridianTerm1 hN ϕ) S x +
          multiDerivWithin (Pi.single i 1) (meridianTerm2 hN1 ϕ) S x := fun i x hx ↦ by
    rw [hop_eq]
    exact multiDerivWithin_add (Pi.single i 1) (uniqueDiffOn_closedBall one_pos)
      (by simpa using hcd1) (by simpa using hcd2) hx
  have hpart_mem : ∀ i : Fin N,
      MemCkHolderClosedBall 1 0 α (multiDerivWithin (Pi.single i 1) (meridianCutOp hN ϕ) S) := by
    intro i
    by_cases hlt : i.1 < N - 1
    · have hne : i ≠ lastIdx hN1 := by
        intro h; have := congrArg Fin.val h; rw [lastIdx_val] at this; omega
      obtain ⟨hm_eqi, _⟩ := memCkHolderClosedBall_zero_mul hα0 hα1 hwZeta (hϕ_eq ⟨i.1, hlt⟩)
      refine (memCkHolderClosedBall_congr fun x hx ↦ ?_).mp hm_eqi
      rw [hderiv_op i x hx, hP1 i x hx, hP2 i x hx]
      simp [hne, hlt]
    · have hi_last : i = lastIdx hN1 := Fin.ext (by rw [lastIdx_val]; have := i.2; omega)
      subst hi_last
      refine (memCkHolderClosedBall_congr fun x hx ↦ ?_).mp hm_last_tot
      rw [hderiv_op _ x hx, hP1 _ x hx, hP2 _ x hx]
      dsimp only [wDerivEta, wEta, wInvSqrtEta, wNegDerivEta, wOneSubEta]
      simp only [↓reduceIte, hlt, ↓reduceDIte]
      ring
  have hmem_op : MemCkHolderClosedBall 1 1 α (meridianCutOp hN ϕ) := by
    rw [memCkHolderClosedBall_def]
    refine ⟨hα0.le, hα1, hcd_op, fun _ γ hγ ↦ ?_⟩
    rw [multiIndicesEq_one_eq_image, Finset.mem_image] at hγ
    obtain ⟨i, _, rfl⟩ := hγ
    exact (memCkHolderClosedBall_zero_iff hα0 hα1).mp (hpart_mem i)
  refine ⟨hmem_op, ?_⟩
  rw [ckHolderNorm_one_order_of_pos 1 hα0, sum_fin_split_last hN1]
  have hsum_eq : (∑ j : Fin (N - 1),
      holderNormOn α S
        (multiDerivWithin (Pi.single ⟨j.1, by omega⟩ 1) (meridianCutOp hN ϕ) S)) ≤
      holderNormOn α S wZeta * weightedEqGradHolderNorm hN1 α ϕ := by
    rw [weightedEqGradHolderNorm_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    let i : Fin N := ⟨j.1, by omega⟩
    have hlt : i.1 < N - 1 := j.2
    have hij : (⟨i.1, hlt⟩ : Fin (N - 1)) = j := Fin.ext rfl
    have hne : i ≠ lastIdx hN1 := by
      intro h; have := congrArg Fin.val h; dsimp [i] at this; rw [lastIdx_val] at this; omega
    obtain ⟨_, hb_eqj⟩ := memCkHolderClosedBall_zero_mul hα0 hα1 hwZeta (hϕ_eq j)
    have hcg : holderNormOn α S (multiDerivWithin (Pi.single i 1) (meridianCutOp hN ϕ) S) =
        holderNormOn α S (fun x ↦ wZeta x * weightedEqGradExt hN1 ϕ j x) :=
      holderNormOn_congr fun x hx ↦ by
        rw [hderiv_op i x hx, hP1 i x hx, hP2 i x hx]
        dsimp only [wZeta]
        simp [hne, hlt, hij]
    rwa [hcg]
  have hlast_cg : holderNormOn α S
      (multiDerivWithin (Pi.single (lastIdx hN1) 1) (meridianCutOp hN ϕ) S) =
      holderNormOn α S (fun x ↦
        (wDerivEta x * ϕ (clampedCurve hN (lastCoord hN1 x)) +
          (wEta x * partialLastIntExt hN1 ϕ (clampedCurve hN (lastCoord hN1 x)) -
            wInvSqrtEta x * weightedMeridianGradExt hN ϕ (clampedCurve hN (lastCoord hN1 x)))) +
        (wNegDerivEta x * ϕ x + wOneSubEta x * partialLastIntExt hN1 ϕ x)) :=
    holderNormOn_congr fun x hx ↦ by
      have hnlt : ¬ (lastIdx hN1 : Fin N).1 < N - 1 := by rw [lastIdx_val]; omega
      rw [hderiv_op _ x hx, hP1 _ x hx, hP2 _ x hx]
      dsimp only [wDerivEta, wEta, wInvSqrtEta, wNegDerivEta, wOneSubEta]
      simp only [↓reduceIte, hnlt, ↓reduceDIte]
      ring
  have hb_d1a' : holderNormOn α S
      (fun x ↦ wDerivEta x * ϕ (clampedCurve hN (lastCoord hN1 x))) ≤
      (holderNormOn α S wDerivEta * Kpull) * holderNormOn α S ϕ :=
    hb_d1a.trans ((mul_le_mul_of_nonneg_left hpϕ_b (holderNormOn_nonneg _ _ _)).trans_eq (by ring))
  have hb_d1b' : holderNormOn α S
      (fun x ↦ wEta x * partialLastIntExt hN1 ϕ (clampedCurve hN (lastCoord hN1 x))) ≤
      (holderNormOn α S wEta * Kpull) * holderNormOn α S (partialLastIntExt hN1 ϕ) :=
    hb_d1b.trans ((mul_le_mul_of_nonneg_left hpL_b (holderNormOn_nonneg _ _ _)).trans_eq (by ring))
  have hb_d1c' : holderNormOn α S
      (fun x ↦ wInvSqrtEta x * weightedMeridianGradExt hN ϕ
        (clampedCurve hN (lastCoord hN1 x))) ≤
      (holderNormOn α S wInvSqrtEta * Kpull) * weightedEqGradHolderNorm hN1 α ϕ := by
    have hK_nn : 0 ≤ Kpull := by linarith
    calc _ ≤ holderNormOn α S wInvSqrtEta *
          (Kpull * holderNormOn α S (weightedMeridianGradExt hN ϕ)) :=
          hb_d1c.trans (mul_le_mul_of_nonneg_left hpE_b (holderNormOn_nonneg _ _ _))
      _ ≤ holderNormOn α S wInvSqrtEta * (Kpull * weightedEqGradHolderNorm hN1 α ϕ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hF₂_le hK_nn)
            (holderNormOn_nonneg _ _ _)
      _ = _ := by ring
  have hlast_bound : holderNormOn α S
      (multiDerivWithin (Pi.single (lastIdx hN1) 1) (meridianCutOp hN ϕ) S) ≤
      (holderNormOn α S wDerivEta * Kpull + holderNormOn α S wNegDerivEta) *
          holderNormOn α S ϕ +
        (holderNormOn α S wEta * Kpull + holderNormOn α S wOneSubEta) *
          holderNormOn α S (partialLastIntExt hN1 ϕ) +
        (holderNormOn α S wInvSqrtEta * Kpull) * weightedEqGradHolderNorm hN1 α ϕ := by
    rw [hlast_cg]
    linarith [hb_last_tot, hb_df1, hb_d1bc, hb_P2last, hb_d1a', hb_d1b', hb_d1c', hb_d2a, hb_d2b]
  have hN_G_nn : 0 ≤ weightedEqGradHolderNorm hN1 α ϕ := by
    rw [weightedEqGradHolderNorm_def]
    exact Finset.sum_nonneg fun _ _ ↦ holderNormOn_nonneg α S _
  calc supNormOn S (meridianCutOp hN ϕ) +
          ((∑ j : Fin (N - 1),
              holderNormOn α S
                (multiDerivWithin (Pi.single ⟨j.1, by omega⟩ 1) (meridianCutOp hN ϕ) S)) +
            holderNormOn α S
              (multiDerivWithin (Pi.single (lastIdx hN1) 1) (meridianCutOp hN ϕ) S))
      ≤ c₁ * holderNormOn α S ϕ + c₂ * holderNormOn α S (partialLastIntExt hN1 ϕ) +
          c₃ * weightedEqGradHolderNorm hN1 α ϕ := by
        dsimp only [c₁, c₂, c₃]; linarith [hsup_op, hsum_eq, hlast_bound]
    _ ≤ C₀ * holderNormOn α S ϕ + C₀ * holderNormOn α S (partialLastIntExt hN1 ϕ) +
          C₀ * weightedEqGradHolderNorm hN1 α ϕ :=
        add_le_add (add_le_add
          (mul_le_mul_of_nonneg_right (le_max_left c₁ _) (holderNormOn_nonneg α S ϕ))
          (mul_le_mul_of_nonneg_right ((le_max_left c₂ c₃).trans (le_max_right c₁ _))
            (holderNormOn_nonneg α S _)))
          (mul_le_mul_of_nonneg_right ((le_max_right c₂ c₃).trans (le_max_right c₁ _)) hN_G_nn)
    _ = C₀ * (holderNormOn α S ϕ + holderNormOn α S (partialLastIntExt hN1 ϕ) +
          weightedEqGradHolderNorm hN1 α ϕ) := by ring

/-- Baseline witness: $\mathcal{J}$ fixes the laminar height potential $f(x) = x_N$ identically on
all of $\mathbb{R}^N$. -/
theorem meridianCutOp_heightPotential (hN : 2 ≤ N) (x : EuclideanSpace ℝ (Fin N)) :
    meridianCutOp hN (heightPotential (N := N) (by omega)) x =
      heightPotential (N := N) (by omega) x := by
  rw [meridianCutOp_apply, heightPotential_apply, heightPotential_apply, equatorialCircleLift_def,
    lastCoord_equatorialJoin]
  ring

end Papers.arxiv_2212_00413
