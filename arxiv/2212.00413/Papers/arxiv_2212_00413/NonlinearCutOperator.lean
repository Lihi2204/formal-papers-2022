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

public import Papers.arxiv_2212_00413.NonlinearOperators
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Meridian-Cutoff Nonlinear Operator $\tilde{\mathcal{T}}_\psi$ (Proposition 4.3)

This module establishes the $C^{1+\alpha}(\overline{B})$ mapping, quadratic-boundedness, local
Lipschitz, and axial-symmetry properties of the meridian-cutoff nonlinear operator
`backusCutNonlinOp` ($\tilde{\mathcal{T}}_\psi[\varphi] = \mathcal{J}[|\nabla v|^2]$).

## Main declarations

* `Papers.arxiv_2212_00413.exists_backusCutNonlinOp_estimates`: **Proposition 4.3 (i)**.
* `Papers.arxiv_2212_00413.backusCutNonlinOp_axiallySymmetric`: **Proposition 4.3 (ii)**.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2212.00413`) Section 4.2:
 (Proposition 4.3).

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

/-! ### Bilinear Weighted-Gradient Lemma for $\mathcal{J}$ (Prop. 4.3 Core) -/

/-- Bilinear core of Proposition 4.3: for any two functions $w_1, w_2 \in C^{1+\alpha}(\overline{B})
\cap C^2(B)$ with $\partial_{x_N} w_m \in C^{1+\alpha}(\overline{B})$ and
$x_N D^2_{x'} w_m \in C^\alpha(\overline{B})$, the product $\phi = \nabla w_1 \cdot \nabla w_2$
satisfies all hypotheses of Lemma 4.5 (`exists_ckHolderNorm_meridianCutOp_le`), with explicit
bilinear bounds on $|\phi|_{\alpha,\overline{B}}$, $|\partial_{x_N} \phi|_{\alpha,\overline{B}}$,
and $|x_N \nabla_{x'} \phi|_{\alpha,\overline{B}}$. -/
private theorem gradInner_meridianCutOp_hypotheses (hN : 2 ≤ N) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {w₁ w₂ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hw₁_mem : MemCkHolderClosedBall 1 1 α w₁) (hw₂_mem : MemCkHolderClosedBall 1 1 α w₂)
    (hw₁_cd2 : ContDiffOn ℝ 2 w₁ (Metric.ball 0 1))
    (hw₂_cd2 : ContDiffOn ℝ 2 w₂ (Metric.ball 0 1))
    (hw₁_p : MemCkHolderClosedBall 1 1 α (partialLastClosedBall (by omega) w₁))
    (hw₂_p : MemCkHolderClosedBall 1 1 α (partialLastClosedBall (by omega) w₂))
    (hw₁_h : ∀ i j : Fin (N - 1),
      MemCkHolderClosedBall 1 0 α (weightedEqHessExt (by omega) w₁ i j))
    (hw₂_h : ∀ i j : Fin (N - 1),
      MemCkHolderClosedBall 1 0 α (weightedEqHessExt (by omega) w₂ i j)) :
    let ϕ : Euc N → ℝ := fun x ↦
      ∑ k : Fin N, multiDerivWithin (Pi.single k 1) w₁ (Metric.closedBall 0 1) x *
        multiDerivWithin (Pi.single k 1) w₂ (Metric.closedBall 0 1) x
    let E₁ : ℝ := ckHolderNorm 1 1 α w₁ +
      ckHolderNorm 1 1 α (partialLastClosedBall (by omega) w₁) +
      weightedEqHessHolderNorm (by omega) α w₁
    let E₂ : ℝ := ckHolderNorm 1 1 α w₂ +
      ckHolderNorm 1 1 α (partialLastClosedBall (by omega) w₂) +
      weightedEqHessHolderNorm (by omega) α w₂
    MemCkHolderClosedBall 1 0 α ϕ ∧
      ContDiffOn ℝ 1 ϕ (Metric.ball 0 1) ∧
      MemCkHolderClosedBall 1 0 α (partialLastIntExt (by omega) ϕ) ∧
      (∀ j : Fin (N - 1), MemCkHolderClosedBall 1 0 α (weightedEqGradExt (by omega) ϕ j)) ∧
      holderNormOn α (Metric.closedBall 0 1) ϕ +
        holderNormOn α (Metric.closedBall 0 1) (partialLastIntExt (by omega) ϕ) +
        weightedEqGradHolderNorm (by omega) α ϕ ≤
          (5 * (N : ℝ) + 2 * (N : ℝ) * (1 + (2 : ℝ) ^ (1 - α))) * E₁ * E₂ := by
  have hN1 : 1 ≤ N := by omega
  set S : Set (Euc N) := Metric.closedBall 0 1
  let ϕ : Euc N → ℝ := fun x ↦
    ∑ k : Fin N, multiDerivWithin (Pi.single k 1) w₁ S x *
      multiDerivWithin (Pi.single k 1) w₂ S x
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
  -- Helper: finite sums of $C^\alpha$ functions
  have hsum_zero : ∀ {ι : Type} (A : Finset ι) (F : ι → Euc N → ℝ),
      (∀ a ∈ A, MemCkHolderClosedBall 1 0 α (F a)) →
      MemCkHolderClosedBall 1 0 α (fun x ↦ ∑ a ∈ A, F a x) ∧
        holderNormOn α S (fun x ↦ ∑ a ∈ A, F a x) ≤ ∑ a ∈ A, holderNormOn α S (F a) := by
    intro ι A F hF
    classical
    induction A using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact ⟨memCkHolderClosedBall_zero_fn hα0.le hα1, by
        rw [holderNormOn_def, supNormOn_zero, holderSeminormOn_const, add_zero]⟩
    | insert a A ha ih =>
      simp_rw [Finset.sum_insert ha]
      have hFa := hF a (Finset.mem_insert_self a A)
      obtain ⟨hmA, hbA⟩ := ih fun b hb ↦ hF b (Finset.mem_insert_of_mem hb)
      obtain ⟨hm, hb⟩ := memCkHolderClosedBall_zero_add hα0 hα1 hFa hmA
      exact ⟨hm, hb.trans (add_le_add le_rfl hbA)⟩
  -- Part 1: $\phi \in C^\alpha(\overline{B}) \cap C^1(B)$ and $|\phi|_{\alpha} \le N E_1 E_2$
  have hϕ_term : ∀ k : Fin N,
      MemCkHolderClosedBall 1 0 α (fun x ↦
        multiDerivWithin (Pi.single k 1) w₁ S x * multiDerivWithin (Pi.single k 1) w₂ S x) ∧
      holderNormOn α S (fun x ↦
        multiDerivWithin (Pi.single k 1) w₁ S x * multiDerivWithin (Pi.single k 1) w₂ S x) ≤
        E₁ * E₂ := fun k ↦ by
    obtain ⟨h1m, h1b⟩ := memCkHolderClosedBall_zero_of_one_deriv hα0 hα1 hw₁_mem k
    obtain ⟨h2m, h2b⟩ := memCkHolderClosedBall_zero_of_one_deriv hα0 hα1 hw₂_mem k
    obtain ⟨hm, hb⟩ := memCkHolderClosedBall_zero_mul_le hα0 hα1 h1m h2m
    exact ⟨hm, hb.trans (mul_le_mul (h1b.trans hw₁_le) (h2b.trans hw₂_le)
      (holderNormOn_nonneg _ _ _) hE₁_nn)⟩
  obtain ⟨hϕ_mem, hϕ_sum_bd⟩ := hsum_zero (ι := Fin N) Finset.univ
    (fun k x ↦ multiDerivWithin (Pi.single k 1) w₁ S x * multiDerivWithin (Pi.single k 1) w₂ S x)
    (fun k _ ↦ (hϕ_term k).1)
  have hϕ_bd : holderNormOn α S ϕ ≤ (N : ℝ) * (E₁ * E₂) :=
    hϕ_sum_bd.trans ((Finset.sum_le_sum fun k _ ↦ (hϕ_term k).2).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))
  have hϕ_cd : ContDiffOn ℝ 1 ϕ (Metric.ball 0 1) :=
    ContDiffOn.sum fun k _ ↦
      (contDiffOn_one_ball_multiDerivWithin_single hw₁_cd2 k).mul
        (contDiffOn_one_ball_multiDerivWithin_single hw₂_cd2 k)
  -- Derivative formula for $\partial_{x_r} \phi$ on $B$
  have hϕ_fderiv : ∀ r : Fin N, ∀ y ∈ Metric.ball 0 1,
      fderiv ℝ ϕ y (EuclideanSpace.single r 1) =
        ∑ k : Fin N,
          (multiDeriv (Pi.single k 1 + Pi.single r 1) w₁ y *
              multiDerivWithin (Pi.single k 1) w₂ S y +
            multiDerivWithin (Pi.single k 1) w₁ S y *
              multiDeriv (Pi.single k 1 + Pi.single r 1) w₂ y) := by
    intro r y hy
    have hdiff_k : ∀ k : Fin N, DifferentiableAt ℝ
        (fun z ↦ multiDerivWithin (Pi.single k 1) w₁ S z *
          multiDerivWithin (Pi.single k 1) w₂ S z) y := fun k ↦
      (((contDiffOn_one_ball_multiDerivWithin_single hw₁_cd2 k).mul
          (contDiffOn_one_ball_multiDerivWithin_single hw₂_cd2 k)).differentiableOn
        one_ne_zero y hy).differentiableAt (isOpen_ball.mem_nhds hy)
    have hsum_fd : fderiv ℝ ϕ y = ∑ k ∈ Finset.univ, fderiv ℝ (fun z ↦
        multiDerivWithin (Pi.single k 1) w₁ S z *
          multiDerivWithin (Pi.single k 1) w₂ S z) y := by
      have hfun : ϕ = ∑ k ∈ Finset.univ, fun z ↦
          multiDerivWithin (Pi.single k 1) w₁ S z *
            multiDerivWithin (Pi.single k 1) w₂ S z := by
        funext z; simp [ϕ]
      rw [hfun, fderiv_sum fun k _ ↦ hdiff_k k]
    rw [hsum_fd, sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hd1 : DifferentiableAt ℝ (multiDerivWithin (Pi.single k 1) w₁ S) y :=
      ((contDiffOn_one_ball_multiDerivWithin_single hw₁_cd2 k).differentiableOn
        one_ne_zero y hy).differentiableAt (isOpen_ball.mem_nhds hy)
    have hd2 : DifferentiableAt ℝ (multiDerivWithin (Pi.single k 1) w₂ S) y :=
      ((contDiffOn_one_ball_multiDerivWithin_single hw₂_cd2 k).differentiableOn
        one_ne_zero y hy).differentiableAt (isOpen_ball.mem_nhds hy)
    rw [fderiv_fun_mul hd1 hd2]
    simp only [add_apply, smul_apply, smul_eq_mul]
    dsimp only [S]
    rw [fderiv_multiDerivWithin_single_eq_add_single hw₁_cd2 k r hy,
      fderiv_multiDerivWithin_single_eq_add_single hw₂_cd2 k r hy]
    ring
  -- Part 2: $\partial_{x_N} \phi \in C^\alpha(\overline{B})$ and norm $\le 2 N E_1 E_2$
  let G_last : Euc N → ℝ := fun x ↦ ∑ k : Fin N,
    (multiDerivWithin (Pi.single k 1) (partialLastClosedBall hN1 w₁) S x *
        multiDerivWithin (Pi.single k 1) w₂ S x +
      multiDerivWithin (Pi.single k 1) w₁ S x *
        multiDerivWithin (Pi.single k 1) (partialLastClosedBall hN1 w₂) S x)
  have hGl_term : ∀ k : Fin N,
      MemCkHolderClosedBall 1 0 α (fun x ↦
        multiDerivWithin (Pi.single k 1) (partialLastClosedBall hN1 w₁) S x *
            multiDerivWithin (Pi.single k 1) w₂ S x +
          multiDerivWithin (Pi.single k 1) w₁ S x *
            multiDerivWithin (Pi.single k 1) (partialLastClosedBall hN1 w₂) S x) ∧
      holderNormOn α S (fun x ↦
        multiDerivWithin (Pi.single k 1) (partialLastClosedBall hN1 w₁) S x *
            multiDerivWithin (Pi.single k 1) w₂ S x +
          multiDerivWithin (Pi.single k 1) w₁ S x *
            multiDerivWithin (Pi.single k 1) (partialLastClosedBall hN1 w₂) S x) ≤
        2 * (E₁ * E₂) := fun k ↦ by
    obtain ⟨hp1m, hp1b⟩ := memCkHolderClosedBall_zero_of_one_deriv hα0 hα1 hw₁_p k
    obtain ⟨hp2m, hp2b⟩ := memCkHolderClosedBall_zero_of_one_deriv hα0 hα1 hw₂_p k
    obtain ⟨hd1m, hd1b⟩ := memCkHolderClosedBall_zero_of_one_deriv hα0 hα1 hw₁_mem k
    obtain ⟨hd2m, hd2b⟩ := memCkHolderClosedBall_zero_of_one_deriv hα0 hα1 hw₂_mem k
    obtain ⟨hm1, hb1⟩ := memCkHolderClosedBall_zero_mul_le hα0 hα1 hp1m hd2m
    obtain ⟨hm2, hb2⟩ := memCkHolderClosedBall_zero_mul_le hα0 hα1 hd1m hp2m
    obtain ⟨hm, hb⟩ := memCkHolderClosedBall_zero_add hα0 hα1 hm1 hm2
    have h1 : holderNormOn α S (fun x ↦
        multiDerivWithin (Pi.single k 1) (partialLastClosedBall hN1 w₁) S x *
          multiDerivWithin (Pi.single k 1) w₂ S x) ≤ E₁ * E₂ :=
      hb1.trans (mul_le_mul (hp1b.trans hp₁_le) (hd2b.trans hw₂_le)
        (holderNormOn_nonneg _ _ _) hE₁_nn)
    have h2 : holderNormOn α S (fun x ↦
        multiDerivWithin (Pi.single k 1) w₁ S x *
          multiDerivWithin (Pi.single k 1) (partialLastClosedBall hN1 w₂) S x) ≤ E₁ * E₂ :=
      hb2.trans (mul_le_mul (hd1b.trans hw₁_le) (hp2b.trans hp₂_le)
        (holderNormOn_nonneg _ _ _) hE₁_nn)
    exact ⟨hm, by linarith⟩
  obtain ⟨hGl_mem, hGl_sum_bd⟩ := hsum_zero Finset.univ
    (fun k x ↦
      multiDerivWithin (Pi.single k 1) (partialLastClosedBall hN1 w₁) S x *
          multiDerivWithin (Pi.single k 1) w₂ S x +
        multiDerivWithin (Pi.single k 1) w₁ S x *
          multiDerivWithin (Pi.single k 1) (partialLastClosedBall hN1 w₂) S x)
    fun k _ ↦ (hGl_term k).1
  have hGl_eq : Set.EqOn (partialLastIntExt hN1 ϕ) G_last S := by
    rw [partialLastIntExt_def]
    refine eqOn_closedBallExt_of_continuousOn
      ((memCkHolderClosedBall_def 1 0 α G_last).mp hGl_mem).2.2.1.continuousOn fun y hy ↦ ?_
    rw [eLast_def, hϕ_fderiv (lastIdx hN1) y hy]
    refine (Finset.sum_congr rfl fun k _ ↦ ?_).symm
    rw [multiDeriv_add_single_last_eq_deriv_partialLast hN1 hw₁_cd2 k hy,
      multiDeriv_add_single_last_eq_deriv_partialLast hN1 hw₂_cd2 k hy]
  have hlast_mem : MemCkHolderClosedBall 1 0 α (partialLastIntExt hN1 ϕ) :=
    (memCkHolderClosedBall_congr hGl_eq.symm).mp hGl_mem
  have hlast_bd : holderNormOn α S (partialLastIntExt hN1 ϕ) ≤ (2 * (N : ℝ)) * (E₁ * E₂) := by
    rw [holderNormOn_congr hGl_eq]
    exact hGl_sum_bd.trans ((Finset.sum_le_sum fun k _ ↦ (hGl_term k).2).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring))
  -- Part 3: $x_N \partial_{x_j} \phi \in C^\alpha(\overline{B})$ for each $j : \mathrm{Fin}\,(N-1)$
  obtain ⟨hlc_m, hlc_bd⟩ := memCkHolderClosedBall_zero_lastCoord hN1 hα0 hα1
  have heq_j : ∀ j : Fin (N - 1),
      MemCkHolderClosedBall 1 0 α (weightedEqGradExt hN1 ϕ j) ∧
        holderNormOn α S (weightedEqGradExt hN1 ϕ j) ≤
          (∑ i : Fin (N - 1), holderNormOn α S (weightedEqHessExt hN1 w₁ i j)) * E₂ +
            E₁ * (∑ i : Fin (N - 1), holderNormOn α S (weightedEqHessExt hN1 w₂ i j)) +
            2 * (1 + (2 : ℝ) ^ (1 - α)) * (E₁ * E₂) := by
    intro j
    let jIdx : Fin N := ⟨j.1, by omega⟩
    let G_eq : Euc N → ℝ := fun x ↦
      (∑ i : Fin (N - 1),
        (weightedEqHessExt hN1 w₁ i j x *
            multiDerivWithin (Pi.single ⟨i.1, by omega⟩ 1) w₂ S x +
          multiDerivWithin (Pi.single ⟨i.1, by omega⟩ 1) w₁ S x *
            weightedEqHessExt hN1 w₂ i j x)) +
      lastCoord hN1 x *
        (multiDerivWithin (Pi.single jIdx 1) (partialLastClosedBall hN1 w₁) S x *
            multiDerivWithin (Pi.single (lastIdx hN1) 1) w₂ S x +
          multiDerivWithin (Pi.single (lastIdx hN1) 1) w₁ S x *
            multiDerivWithin (Pi.single jIdx 1) (partialLastClosedBall hN1 w₂) S x)
    have hGe_i : ∀ i : Fin (N - 1),
        MemCkHolderClosedBall 1 0 α (fun x ↦
          weightedEqHessExt hN1 w₁ i j x *
              multiDerivWithin (Pi.single ⟨i.1, by omega⟩ 1) w₂ S x +
            multiDerivWithin (Pi.single ⟨i.1, by omega⟩ 1) w₁ S x *
              weightedEqHessExt hN1 w₂ i j x) ∧
        holderNormOn α S (fun x ↦
          weightedEqHessExt hN1 w₁ i j x *
              multiDerivWithin (Pi.single ⟨i.1, by omega⟩ 1) w₂ S x +
            multiDerivWithin (Pi.single ⟨i.1, by omega⟩ 1) w₁ S x *
              weightedEqHessExt hN1 w₂ i j x) ≤
          holderNormOn α S (weightedEqHessExt hN1 w₁ i j) * E₂ +
            E₁ * holderNormOn α S (weightedEqHessExt hN1 w₂ i j) := fun i ↦ by
      obtain ⟨hd1m, hd1b⟩ :=
        memCkHolderClosedBall_zero_of_one_deriv hα0 hα1 hw₁_mem ⟨i.1, by omega⟩
      obtain ⟨hd2m, hd2b⟩ :=
        memCkHolderClosedBall_zero_of_one_deriv hα0 hα1 hw₂_mem ⟨i.1, by omega⟩
      obtain ⟨hm1, hb1⟩ := memCkHolderClosedBall_zero_mul_le hα0 hα1 (hw₁_h i j) hd2m
      obtain ⟨hm2, hb2⟩ := memCkHolderClosedBall_zero_mul_le hα0 hα1 hd1m (hw₂_h i j)
      obtain ⟨hm, hb⟩ := memCkHolderClosedBall_zero_add hα0 hα1 hm1 hm2
      refine ⟨hm, hb.trans (add_le_add ?_ ?_)⟩
      · exact hb1.trans (mul_le_mul_of_nonneg_left (hd2b.trans hw₂_le) (holderNormOn_nonneg _ _ _))
      · exact hb2.trans (mul_le_mul_of_nonneg_right (hd1b.trans hw₁_le) (holderNormOn_nonneg _ _ _))
    obtain ⟨hsum_i_m, hsum_i_bd⟩ := hsum_zero Finset.univ
      (fun (i : Fin (N - 1)) x ↦
        weightedEqHessExt hN1 w₁ i j x *
            multiDerivWithin (Pi.single ⟨i.1, by omega⟩ 1) w₂ S x +
          multiDerivWithin (Pi.single ⟨i.1, by omega⟩ 1) w₁ S x *
            weightedEqHessExt hN1 w₂ i j x)
      fun i _ ↦ (hGe_i i).1
    obtain ⟨hp1jm, hp1jb⟩ := memCkHolderClosedBall_zero_of_one_deriv hα0 hα1 hw₁_p jIdx
    obtain ⟨hp2jm, hp2jb⟩ := memCkHolderClosedBall_zero_of_one_deriv hα0 hα1 hw₂_p jIdx
    obtain ⟨hd1lm, hd1lb⟩ := memCkHolderClosedBall_zero_of_one_deriv hα0 hα1 hw₁_mem (lastIdx hN1)
    obtain ⟨hd2lm, hd2lb⟩ := memCkHolderClosedBall_zero_of_one_deriv hα0 hα1 hw₂_mem (lastIdx hN1)
    obtain ⟨hlm1, hlb1⟩ := memCkHolderClosedBall_zero_mul_le hα0 hα1 hp1jm hd2lm
    obtain ⟨hlm2, hlb2⟩ := memCkHolderClosedBall_zero_mul_le hα0 hα1 hd1lm hp2jm
    obtain ⟨hlm_add, hlb_add⟩ := memCkHolderClosedBall_zero_add hα0 hα1 hlm1 hlm2
    obtain ⟨hlm_w, hlb_w⟩ := memCkHolderClosedBall_zero_mul_le hα0 hα1 hlc_m hlm_add
    obtain ⟨hGe_m, hGe_bd⟩ := memCkHolderClosedBall_zero_add hα0 hα1 hsum_i_m hlm_w
    have hGe_eq : Set.EqOn (weightedEqGradExt hN1 ϕ j) G_eq S := by
      rw [weightedEqGradExt_def]
      refine eqOn_closedBallExt_of_continuousOn
        ((memCkHolderClosedBall_def 1 0 α G_eq).mp hGe_m).2.2.1.continuousOn fun y hy ↦ ?_
      rw [hϕ_fderiv jIdx y hy]
      have hcast : N = (N - 1) + 1 := by omega
      let e : Fin ((N - 1) + 1) ≃ Fin N := finCongr hcast.symm
      rw [← Equiv.sum_comp e, Fin.sum_univ_castSucc, mul_add, Finset.mul_sum]
      dsimp only [G_eq]
      symm
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        have he_i : e i.castSucc = ⟨i.1, by omega⟩ := Fin.ext rfl
        rw [he_i, weightedEqHessExt_def, weightedEqHessExt_def,
          closedBallExt_of_mem_ball _ hy, closedBallExt_of_mem_ball _ hy]
        ring
      · have he_last : e (Fin.last (N - 1)) = lastIdx hN1 := by ext; simp [e, lastIdx_val]
        rw [he_last, add_comm (Pi.single (lastIdx hN1) 1) (Pi.single jIdx 1),
          multiDeriv_add_single_last_eq_deriv_partialLast hN1 hw₁_cd2 jIdx hy,
          multiDeriv_add_single_last_eq_deriv_partialLast hN1 hw₂_cd2 jIdx hy]
    refine ⟨(memCkHolderClosedBall_congr hGe_eq.symm).mp hGe_m, ?_⟩
    rw [holderNormOn_congr hGe_eq]
    have h1 : holderNormOn α S (fun x ↦ ∑ i : Fin (N - 1),
        (weightedEqHessExt hN1 w₁ i j x *
            multiDerivWithin (Pi.single ⟨i.1, by omega⟩ 1) w₂ S x +
          multiDerivWithin (Pi.single ⟨i.1, by omega⟩ 1) w₁ S x *
            weightedEqHessExt hN1 w₂ i j x)) ≤
        (∑ i : Fin (N - 1), holderNormOn α S (weightedEqHessExt hN1 w₁ i j)) * E₂ +
          E₁ * (∑ i : Fin (N - 1), holderNormOn α S (weightedEqHessExt hN1 w₂ i j)) := by
      refine hsum_i_bd.trans ((Finset.sum_le_sum fun i _ ↦ (hGe_i i).2).trans_eq ?_)
      simp_rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
    have h2a : holderNormOn α S (fun x ↦
        multiDerivWithin (Pi.single jIdx 1) (partialLastClosedBall hN1 w₁) S x *
            multiDerivWithin (Pi.single (lastIdx hN1) 1) w₂ S x +
          multiDerivWithin (Pi.single (lastIdx hN1) 1) w₁ S x *
            multiDerivWithin (Pi.single jIdx 1) (partialLastClosedBall hN1 w₂) S x) ≤
        2 * (E₁ * E₂) := by
      have ha := hlb1.trans (mul_le_mul (hp1jb.trans hp₁_le) (hd2lb.trans hw₂_le)
        (holderNormOn_nonneg _ _ _) hE₁_nn)
      have hb := hlb2.trans (mul_le_mul (hd1lb.trans hw₁_le) (hp2jb.trans hp₂_le)
        (holderNormOn_nonneg _ _ _) hE₁_nn)
      linarith
    have h2 : holderNormOn α S (fun x ↦ lastCoord hN1 x *
        (multiDerivWithin (Pi.single jIdx 1) (partialLastClosedBall hN1 w₁) S x *
            multiDerivWithin (Pi.single (lastIdx hN1) 1) w₂ S x +
          multiDerivWithin (Pi.single (lastIdx hN1) 1) w₁ S x *
            multiDerivWithin (Pi.single jIdx 1) (partialLastClosedBall hN1 w₂) S x)) ≤
        2 * (1 + (2 : ℝ) ^ (1 - α)) * (E₁ * E₂) :=
      hlb_w.trans ((mul_le_mul hlc_bd h2a (holderNormOn_nonneg _ _ _) (by positivity)).trans_eq
        (by ring))
    linarith
  -- Combine all three bounds
  refine ⟨hϕ_mem, hϕ_cd, hlast_mem, fun j ↦ (heq_j j).1, ?_⟩
  have hwg_bd : weightedEqGradHolderNorm hN1 α ϕ ≤
      2 * (E₁ * E₂) + 2 * (N : ℝ) * (1 + (2 : ℝ) ^ (1 - α)) * (E₁ * E₂) := by
    rw [weightedEqGradHolderNorm_def]
    have h1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ (heq_j j).2
    have h2 : ∑ j : Fin (N - 1),
        ((∑ i : Fin (N - 1), holderNormOn α S (weightedEqHessExt hN1 w₁ i j)) * E₂ +
          E₁ * (∑ i : Fin (N - 1), holderNormOn α S (weightedEqHessExt hN1 w₂ i j)) +
          2 * (1 + (2 : ℝ) ^ (1 - α)) * (E₁ * E₂)) =
        weightedEqHessHolderNorm hN1 α w₁ * E₂ + E₁ * weightedEqHessHolderNorm hN1 α w₂ +
          ((N - 1 : ℕ) : ℝ) * (2 * (1 + (2 : ℝ) ^ (1 - α)) * (E₁ * E₂)) := by
      simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum, weightedEqHessHolderNorm_def]
      rw [Finset.sum_comm (f := fun i j ↦ holderNormOn α S (weightedEqHessExt hN1 w₁ i j)),
        Finset.sum_comm (f := fun i j ↦ holderNormOn α S (weightedEqHessExt hN1 w₂ i j))]
    have hN_le : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N 1
    have h3 : weightedEqHessHolderNorm hN1 α w₁ * E₂ ≤ E₁ * E₂ :=
      mul_le_mul_of_nonneg_right hh₁_le hE₂_nn
    have h4 : E₁ * weightedEqHessHolderNorm hN1 α w₂ ≤ E₁ * E₂ :=
      mul_le_mul_of_nonneg_left hh₂_le hE₁_nn
    have h5 : ((N - 1 : ℕ) : ℝ) * (2 * (1 + (2 : ℝ) ^ (1 - α)) * (E₁ * E₂)) ≤
        (N : ℝ) * (2 * (1 + (2 : ℝ) ^ (1 - α)) * (E₁ * E₂)) :=
      mul_le_mul_of_nonneg_right hN_le (mul_nonneg (by positivity) (mul_nonneg hE₁_nn hE₂_nn))
    linarith
  have h1_le_N : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hprod_nn : 0 ≤ E₁ * E₂ := mul_nonneg hE₁_nn hE₂_nn
  nlinarith [hϕ_bd, hlast_bd, hwg_bd, h1_le_N, hprod_nn]

/-! ### Proposition 4.3: Mapping, Lipschitz, and Axial Symmetry for $\tilde{\mathcal{T}}_\psi$ -/

/-- **Proposition 4.3 (i)**: for $N \ge 3$ and $\alpha \in (0, 1)$, there exist positive constants
$C_3, C_4$ depending only on $N$ and $\alpha$ such that for every
$\psi \in C^{3/2+\alpha}(\overline{D})$ and all $\varphi, \varphi_1, \varphi_2 \in
C^{1+\alpha}(\overline{B})$, $\tilde{\mathcal{T}}_\psi[\varphi] \in C^{1+\alpha}(\overline{B})$
and
$|\tilde{\mathcal{T}}_\psi[\varphi]|_{1+\alpha,\overline{B}} \le
C_3 (|\varphi|_{1+\alpha,\overline{B}}^2 + |\psi|_{3/2+\alpha,\overline{D}}^2)$,
$|\tilde{\mathcal{T}}_\psi[\varphi_1] - \tilde{\mathcal{T}}_\psi[\varphi_2]|_{1+\alpha,\overline{B}}
\le C_4 (|\varphi_1|_{1+\alpha,\overline{B}} + |\varphi_2|_{1+\alpha,\overline{B}} +
|\psi|_{3/2+\alpha,\overline{D}}) |\varphi_1 - \varphi_2|_{1+\alpha,\overline{B}}$. -/
theorem exists_backusCutNonlinOp_estimates (hN : 3 ≤ N) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C₃ > 0, ∃ C₄ > 0,
      ∀ {ψ : EuclideanSpace ℝ (Fin (N - 1)) → ℝ},
        MemRealHolderClosedBall 1 (3 / 2 + α) ψ →
        (∀ {φ : EuclideanSpace ℝ (Fin N) → ℝ}, MemCkHolderClosedBall 1 1 α φ →
          MemCkHolderClosedBall 1 1 α (backusCutNonlinOp hN ψ φ) ∧
          ckHolderNorm 1 1 α (backusCutNonlinOp hN ψ φ) ≤
            C₃ * ((ckHolderNorm 1 1 α φ) ^ 2 + (realHolderNorm 1 (3 / 2 + α) ψ) ^ 2)) ∧
        (∀ {φ₁ φ₂ : EuclideanSpace ℝ (Fin N) → ℝ},
          MemCkHolderClosedBall 1 1 α φ₁ → MemCkHolderClosedBall 1 1 α φ₂ →
            ckHolderNorm 1 1 α
                (fun x ↦ backusCutNonlinOp hN ψ φ₁ x - backusCutNonlinOp hN ψ φ₂ x) ≤
              C₄ * (ckHolderNorm 1 1 α φ₁ + ckHolderNorm 1 1 α φ₂ +
                  realHolderNorm 1 (3 / 2 + α) ψ) *
                ckHolderNorm 1 1 α (fun x ↦ φ₁ x - φ₂ x)) := by
  have hN1 : 1 ≤ N := by omega
  have hN2 : 2 ≤ N := by omega
  obtain ⟨C_lin, hC_lin_pos, hlin⟩ := exists_obliqueEquatorSol_apriori_estimate (N := N) hN hα0 hα1
  obtain ⟨C_J, hC_J_pos, hJ⟩ := exists_ckHolderNorm_meridianCutOp_le (N := N) hN2 hα0 hα1
  set K_bil : ℝ := 5 * (N : ℝ) + 2 * (N : ℝ) * (1 + (2 : ℝ) ^ (1 - α))
  have hK_bil_pos : 0 < K_bil := by positivity
  set C₃ : ℝ := 2 * C_J * K_bil * C_lin ^ 2
  set C₄ : ℝ := 2 * C_J * K_bil * C_lin ^ 2
  have hC₃_pos : 0 < C₃ := by positivity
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
  have hsol_info : ∀ {φ : Euc N → ℝ} {ψ' : Euc (N - 1) → ℝ},
      MemCkHolderClosedBall 1 1 α φ → MemRealHolderClosedBall 1 (3 / 2 + α) ψ' →
      let v := obliqueEquatorSol hN φ (liftEquatorialFn ψ')
      MemCkHolderClosedBall 1 1 α v ∧
      ContDiffOn ℝ 2 v (Metric.ball 0 1) ∧
      MemCkHolderClosedBall 1 1 α (partialLastClosedBall hN1 v) ∧
      (∀ i j : Fin (N - 1), MemCkHolderClosedBall 1 0 α (weightedEqHessExt hN1 v i j)) ∧
      ckHolderNorm 1 1 α v + ckHolderNorm 1 1 α (partialLastClosedBall hN1 v) +
        weightedEqHessHolderNorm hN1 α v ≤
          C_lin * (ckHolderNorm 1 1 α φ + realHolderNorm 1 (3 / 2 + α) ψ') := by
    intro φ ψ' hφ hψ'
    obtain ⟨hv_m, hvp_m, hvh_m, hv_bd⟩ := hlin hφ hψ'
    have hφ_c : ContinuousOn φ (Metric.sphere 0 1) :=
      ((memCkHolderClosedBall_def 1 1 α φ).mp hφ).2.2.1.continuousOn.mono sphere_subset_closedBall
    have hψ'_cD : ContinuousOn ψ' (Metric.closedBall 0 1) :=
      ((memCkHolderClosedBall_def 1 _ _ ψ').mp
        ((memRealHolderClosedBall_def 1 _ ψ').mp hψ').2).2.2.1.continuousOn
    have hψ'_eq : ContinuousOn (liftEquatorialFn ψ') (unitEquator hN1) := by
      have hcomp : ContinuousOn (ψ' ∘ (equatorialProjCLM (N := N))) (unitEquator hN1) :=
        (hψ'_cD.mono sphere_subset_closedBall).comp
          (equatorialProjCLM (N := N)).continuous.continuousOn fun x hx ↦ by
            obtain ⟨hx_s, hx_0⟩ := (mem_unitEquator_iff hN1).mp hx
            rw [equatorialProjCLM_apply, mem_sphere_zero_iff_norm]
            have hsq := norm_sq_eq_equatorialProj_add_lastCoord hN1 x
            rw [mem_sphere_zero_iff_norm.mp hx_s, hx_0] at hsq
            nlinarith [norm_nonneg (equatorialProj x)]
      exact hcomp.congr fun x _ ↦ by
        rw [liftEquatorialFn_apply, Function.comp_apply, equatorialProjCLM_apply]
    have hv_sol := isObliqueEquatorSolution_obliqueEquatorSol hN hφ_c hψ'_eq
    exact ⟨hv_m, ((isObliqueEquatorSolution_def hN1 _ _ _).mp hv_sol).2.1, hvp_m, hvh_m, hv_bd⟩
  -- Congruence of `meridianCutOp` on $\overline{B}$
  have hJ_congr : ∀ {f₁ f₂ : Euc N → ℝ}, Set.EqOn f₁ f₂ (Metric.closedBall 0 1) →
      Set.EqOn (meridianCutOp hN2 f₁) (meridianCutOp hN2 f₂) (Metric.closedBall 0 1) := by
    intro f₁ f₂ hf x hx
    rw [meridianCutOp_apply, meridianCutOp_apply, hf hx]
    have hcl : equatorialCircleLift hN2 x ∈ Metric.closedBall 0 1 :=
      sphere_subset_closedBall (equatorialCircleLift_mem_sphere hN2
        ((abs_lastCoord_le_norm hN1 x).trans (mem_closedBall_zero_iff.mp hx)))
    rw [hf hcl]
  refine ⟨C₃, hC₃_pos, C₄, hC₃_pos, fun {ψ} hψ ↦ ⟨?_, ?_⟩⟩
  · -- Part (i) and (4.3)
    intro φ hφ
    set v := obliqueEquatorSol hN φ (liftEquatorialFn ψ)
    obtain ⟨hv_m, hv_cd2, hvp_m, hvh_m, hv_bd⟩ := hsol_info hφ hψ
    obtain ⟨hϕ_m, hϕ_cd, hϕ_l, hϕ_eq, hϕ_bd⟩ := gradInner_meridianCutOp_hypotheses hN2 hα0 hα1
      hv_m hv_m hv_cd2 hv_cd2 hvp_m hvp_m hvh_m hvh_m
    obtain ⟨hJ_m, hJ_bd⟩ := hJ _ hϕ_m hϕ_cd hϕ_l hϕ_eq
    have hsq_eq : Set.EqOn (gradSqClosedBall v)
        (fun x ↦ ∑ k : Fin N, multiDerivWithin (Pi.single k 1) v (Metric.closedBall 0 1) x *
          multiDerivWithin (Pi.single k 1) v (Metric.closedBall 0 1) x) (Metric.closedBall 0 1) :=
      fun x _ ↦ by simp only [gradSqClosedBall_apply, sq]
    have hJeq := hJ_congr hsq_eq
    rw [backusCutNonlinOp_def]
    refine ⟨(memCkHolderClosedBall_congr hJeq.symm).mp hJ_m, ?_⟩
    rw [ckHolderNorm_congr hJeq]
    have hEv_nn : 0 ≤ ckHolderNorm 1 1 α v + ckHolderNorm 1 1 α (partialLastClosedBall hN1 v) +
        weightedEqHessHolderNorm hN1 α v := add_nonneg
      (add_nonneg (ckHolderNorm_nonneg _ _ _ _) (ckHolderNorm_nonneg _ _ _ _))
      (by rw [weightedEqHessHolderNorm_def]; exact Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ holderNormOn_nonneg _ _ _)
    have hsq_two : (ckHolderNorm 1 1 α φ + realHolderNorm 1 (3 / 2 + α) ψ) ^ 2 ≤
        2 * ((ckHolderNorm 1 1 α φ) ^ 2 + (realHolderNorm 1 (3 / 2 + α) ψ) ^ 2) := by
      nlinarith [sq_nonneg (ckHolderNorm 1 1 α φ - realHolderNorm 1 (3 / 2 + α) ψ)]
    calc ckHolderNorm 1 1 α (meridianCutOp hN2 _)
        ≤ C_J * (K_bil * (ckHolderNorm 1 1 α v + ckHolderNorm 1 1 α (partialLastClosedBall hN1 v) +
            weightedEqHessHolderNorm hN1 α v) *
          (ckHolderNorm 1 1 α v + ckHolderNorm 1 1 α (partialLastClosedBall hN1 v) +
            weightedEqHessHolderNorm hN1 α v)) :=
          hJ_bd.trans (mul_le_mul_of_nonneg_left hϕ_bd hC_J_pos.le)
      _ ≤ C_J * (K_bil * (C_lin * (ckHolderNorm 1 1 α φ + realHolderNorm 1 (3 / 2 + α) ψ)) *
            (C_lin * (ckHolderNorm 1 1 α φ + realHolderNorm 1 (3 / 2 + α) ψ))) := by
          refine mul_le_mul_of_nonneg_left ?_ hC_J_pos.le
          exact mul_le_mul (mul_le_mul_of_nonneg_left hv_bd hK_bil_pos.le) hv_bd hEv_nn
            (mul_nonneg hK_bil_pos.le (mul_nonneg hC_lin_pos.le
              (add_nonneg (ckHolderNorm_nonneg _ _ _ _) (realHolderNorm_nonneg _ _ _))))
      _ = (C_J * K_bil * C_lin ^ 2) *
            (ckHolderNorm 1 1 α φ + realHolderNorm 1 (3 / 2 + α) ψ) ^ 2 := by ring
      _ ≤ (C_J * K_bil * C_lin ^ 2) *
            (2 * ((ckHolderNorm 1 1 α φ) ^ 2 + (realHolderNorm 1 (3 / 2 + α) ψ) ^ 2)) :=
          mul_le_mul_of_nonneg_left hsq_two (by positivity)
      _ = C₃ * ((ckHolderNorm 1 1 α φ) ^ 2 + (realHolderNorm 1 (3 / 2 + α) ψ) ^ 2) := by
          dsimp only [C₃]; ring
  · -- Part (i) and (4.4): local Lipschitz estimate via $w_1 = v_1 + v_2$, $w_2 = v_1 - v_2$
    intro φ₁ φ₂ hφ₁ hφ₂
    set v₁ := obliqueEquatorSol hN φ₁ (liftEquatorialFn ψ)
    set v₂ := obliqueEquatorSol hN φ₂ (liftEquatorialFn ψ)
    let ψ₂ : Euc (N - 1) → ℝ := fun x' ↦ 2 * ψ x'
    have hψ₂_mem : MemRealHolderClosedBall 1 (3 / 2 + α) ψ₂ := by
      obtain ⟨hs0, hck⟩ := (memRealHolderClosedBall_def 1 (3 / 2 + α) ψ).mp hψ
      exact (memRealHolderClosedBall_def 1 (3 / 2 + α) ψ₂).mpr
        ⟨hs0, memCkHolderClosedBall_smul 2 hck⟩
    have hψ₂_norm : realHolderNorm 1 (3 / 2 + α) ψ₂ = 2 * realHolderNorm 1 (3 / 2 + α) ψ := by
      obtain ⟨_, hck⟩ := (memRealHolderClosedBall_def 1 (3 / 2 + α) ψ).mp hψ
      rw [realHolderNorm_def, realHolderNorm_def, ckHolderNorm_smul 2 hck,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    set w₁ := obliqueEquatorSol hN (fun x ↦ φ₁ x + φ₂ x) (liftEquatorialFn ψ₂)
    set w₂ := obliqueEquatorSol hN (fun x ↦ φ₁ x - φ₂ x) (liftEquatorialFn (fun _ ↦ 0))
    have hφ₁_c : ContinuousOn φ₁ (Metric.sphere 0 1) :=
      ((memCkHolderClosedBall_def 1 1 α φ₁).mp hφ₁).2.2.1.continuousOn.mono sphere_subset_closedBall
    have hφ₂_c : ContinuousOn φ₂ (Metric.sphere 0 1) :=
      ((memCkHolderClosedBall_def 1 1 α φ₂).mp hφ₂).2.2.1.continuousOn.mono sphere_subset_closedBall
    have hψ_cD : ContinuousOn ψ (Metric.closedBall 0 1) :=
      ((memCkHolderClosedBall_def 1 _ _ ψ).mp
        ((memRealHolderClosedBall_def 1 _ ψ).mp hψ).2).2.2.1.continuousOn
    have hψ_eq : ContinuousOn (liftEquatorialFn ψ) (unitEquator hN1) := by
      have hcomp : ContinuousOn (ψ ∘ (equatorialProjCLM (N := N))) (unitEquator hN1) :=
        (hψ_cD.mono sphere_subset_closedBall).comp
          (equatorialProjCLM (N := N)).continuous.continuousOn fun x hx ↦ by
            obtain ⟨hx_s, hx_0⟩ := (mem_unitEquator_iff hN1).mp hx
            rw [equatorialProjCLM_apply, mem_sphere_zero_iff_norm]
            have hsq := norm_sq_eq_equatorialProj_add_lastCoord hN1 x
            rw [mem_sphere_zero_iff_norm.mp hx_s, hx_0] at hsq
            nlinarith [norm_nonneg (equatorialProj x)]
      exact hcomp.congr fun x _ ↦ by
        rw [liftEquatorialFn_apply, Function.comp_apply, equatorialProjCLM_apply]
    have hlift_add : (fun x ↦ liftEquatorialFn (N := N) ψ x + liftEquatorialFn (N := N) ψ x) =
        liftEquatorialFn ψ₂ := funext fun x ↦ by
      simp only [liftEquatorialFn_apply, ψ₂]; ring
    have hlift_sub : (fun x ↦ liftEquatorialFn (N := N) ψ x - liftEquatorialFn (N := N) ψ x) =
        liftEquatorialFn (fun _ ↦ 0) := funext fun x ↦ by
      simp only [liftEquatorialFn_apply, sub_self]
    have hw₁_eq : Set.EqOn (fun x ↦ v₁ x + v₂ x) w₁ (Metric.closedBall 0 1) := by
      have h := obliqueEquatorSol_add_eqOn hN hφ₁_c hφ₂_c hψ_eq hψ_eq
      rwa [hlift_add] at h
    have hw₂_eq : Set.EqOn (fun x ↦ v₁ x - v₂ x) w₂ (Metric.closedBall 0 1) := by
      have h := obliqueEquatorSol_sub_eqOn hN hφ₁_c hφ₂_c hψ_eq hψ_eq
      rwa [hlift_sub] at h
    obtain ⟨hv₁_m, _, _, _, _⟩ := hsol_info hφ₁ hψ
    obtain ⟨hv₂_m, _, _, _, _⟩ := hsol_info hφ₂ hψ
    have hv₁_cd1 : ContDiffOn ℝ 1 v₁ (Metric.closedBall 0 1) :=
      ((memCkHolderClosedBall_def 1 1 α v₁).mp hv₁_m).2.2.1
    have hv₂_cd1 : ContDiffOn ℝ 1 v₂ (Metric.closedBall 0 1) :=
      ((memCkHolderClosedBall_def 1 1 α v₂).mp hv₂_m).2.2.1
    have hdiff_grad : Set.EqOn (fun x ↦ gradSqClosedBall v₁ x - gradSqClosedBall v₂ x)
        (fun x ↦ ∑ k : Fin N, multiDerivWithin (Pi.single k 1) w₁ (Metric.closedBall 0 1) x *
          multiDerivWithin (Pi.single k 1) w₂ (Metric.closedBall 0 1) x)
        (Metric.closedBall 0 1) := by
      intro x hx
      dsimp only
      rw [gradSqClosedBall_apply, gradSqClosedBall_apply, ← Finset.sum_sub_distrib]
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
    have hJ_sub_eq : Set.EqOn
        (fun x ↦ backusCutNonlinOp hN ψ φ₁ x - backusCutNonlinOp hN ψ φ₂ x)
        (meridianCutOp hN2 (fun x ↦ ∑ k : Fin N,
          multiDerivWithin (Pi.single k 1) w₁ (Metric.closedBall 0 1) x *
            multiDerivWithin (Pi.single k 1) w₂ (Metric.closedBall 0 1) x))
        (Metric.closedBall 0 1) := fun x hx ↦ by
      dsimp only
      have hsub_op : backusCutNonlinOp hN ψ φ₁ x - backusCutNonlinOp hN ψ φ₂ x =
          meridianCutOp hN2 (fun y ↦ gradSqClosedBall v₁ y - gradSqClosedBall v₂ y) x := by
        rw [backusCutNonlinOp_def, backusCutNonlinOp_def]
        exact (congrFun (meridianCutOp_sub hN2 (gradSqClosedBall v₁) (gradSqClosedBall v₂)) x).symm
      rw [hsub_op]
      exact hJ_congr hdiff_grad hx
    obtain ⟨hw₁_m, hw₁_cd2, hw₁_p, hw₁_h, hw₁_bd⟩ :=
      hsol_info (memCkHolderClosedBall_add hφ₁ hφ₂) hψ₂_mem
    obtain ⟨hw₂_m, hw₂_cd2, hw₂_p, hw₂_h, hw₂_bd⟩ :=
      hsol_info (memCkHolderClosedBall_sub hφ₁ hφ₂) hψ0_mem
    rw [hψ0_norm, add_zero] at hw₂_bd
    obtain ⟨hϕ_m, hϕ_cd, hϕ_l, hϕ_eq, hϕ_bd⟩ := gradInner_meridianCutOp_hypotheses hN2 hα0 hα1
      hw₁_m hw₂_m hw₁_cd2 hw₂_cd2 hw₁_p hw₂_p hw₁_h hw₂_h
    obtain ⟨_, hJ_bd⟩ := hJ _ hϕ_m hϕ_cd hϕ_l hϕ_eq
    have hEw₂_nn : 0 ≤ ckHolderNorm 1 1 α w₂ + ckHolderNorm 1 1 α (partialLastClosedBall hN1 w₂) +
        weightedEqHessHolderNorm hN1 α w₂ := add_nonneg
      (add_nonneg (ckHolderNorm_nonneg _ _ _ _) (ckHolderNorm_nonneg _ _ _ _))
      (by rw [weightedEqHessHolderNorm_def]; exact Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ holderNormOn_nonneg _ _ _)
    have hw₁_bd' : ckHolderNorm 1 1 α w₁ + ckHolderNorm 1 1 α (partialLastClosedBall hN1 w₁) +
        weightedEqHessHolderNorm hN1 α w₁ ≤
        2 * C_lin * (ckHolderNorm 1 1 α φ₁ + ckHolderNorm 1 1 α φ₂ +
          realHolderNorm 1 (3 / 2 + α) ψ) := by
      rw [hψ₂_norm] at hw₁_bd
      have hadd := ckHolderNorm_add_le hφ₁ hφ₂
      have hφ₁_nn := ckHolderNorm_nonneg 1 1 α φ₁
      have hφ₂_nn := ckHolderNorm_nonneg 1 1 α φ₂
      have hψ_nn := realHolderNorm_nonneg 1 (3 / 2 + α) ψ
      nlinarith [hw₁_bd, hadd, hC_lin_pos, hφ₁_nn, hφ₂_nn, hψ_nn]
    rw [ckHolderNorm_congr hJ_sub_eq]
    calc ckHolderNorm 1 1 α (meridianCutOp hN2 _)
        ≤ C_J * (K_bil * (ckHolderNorm 1 1 α w₁ +
            ckHolderNorm 1 1 α (partialLastClosedBall hN1 w₁) +
            weightedEqHessHolderNorm hN1 α w₁) *
          (ckHolderNorm 1 1 α w₂ + ckHolderNorm 1 1 α (partialLastClosedBall hN1 w₂) +
            weightedEqHessHolderNorm hN1 α w₂)) :=
          hJ_bd.trans (mul_le_mul_of_nonneg_left hϕ_bd hC_J_pos.le)
      _ ≤ C_J * (K_bil * (2 * C_lin * (ckHolderNorm 1 1 α φ₁ + ckHolderNorm 1 1 α φ₂ +
              realHolderNorm 1 (3 / 2 + α) ψ)) *
            (C_lin * ckHolderNorm 1 1 α (fun x ↦ φ₁ x - φ₂ x))) := by
          refine mul_le_mul_of_nonneg_left ?_ hC_J_pos.le
          exact mul_le_mul (mul_le_mul_of_nonneg_left hw₁_bd' hK_bil_pos.le) hw₂_bd hEw₂_nn
            (mul_nonneg hK_bil_pos.le (mul_nonneg (by positivity)
              (add_nonneg (add_nonneg (ckHolderNorm_nonneg _ _ _ _) (ckHolderNorm_nonneg _ _ _ _))
                (realHolderNorm_nonneg _ _ _))))
      _ = C₄ * (ckHolderNorm 1 1 α φ₁ + ckHolderNorm 1 1 α φ₂ +
            realHolderNorm 1 (3 / 2 + α) ψ) *
            ckHolderNorm 1 1 α (fun x ↦ φ₁ x - φ₂ x) := by dsimp only [C₄]; ring

/-- **Proposition 4.3 (ii)**: if $\varphi \in C^{1+\alpha}_{\mathrm{ax}}
(\overline{B})$ and $\psi \equiv c$ is constant, then $\tilde{\mathcal{T}}_c[\varphi] \in
C^{1+\alpha}_{\mathrm{ax}}(\overline{B})$ and $\tilde{\mathcal{T}}_c[\varphi] = |\nabla v|^2$ on
$\mathcal{S}$, where $v$ is the solution of the linearized oblique-derivative equator problem with
data $(\varphi, c)$. -/
theorem backusCutNonlinOp_axiallySymmetric (hN : 3 ≤ N) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (c : ℝ) {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hφ : MemCkHolderClosedBall 1 1 α φ) (hφ_ax : IsAxiallySymmetric (by omega) φ) :
    let v := obliqueEquatorSol hN φ (liftEquatorialFn (fun _ ↦ c))
    MemCkHolderClosedBall 1 1 α (backusCutNonlinOp hN (fun _ ↦ c) φ) ∧
      IsAxiallySymmetric (by omega) (backusCutNonlinOp hN (fun _ ↦ c) φ) ∧
      Set.EqOn (backusCutNonlinOp hN (fun _ ↦ c) φ) (gradSqClosedBall v) (Metric.sphere 0 1) := by
  have hN1 : 1 ≤ N := by omega
  have hN2 : 2 ≤ N := by omega
  have hψc_mem : MemRealHolderClosedBall (N := N - 1) 1 (3 / 2 + α) (fun _ ↦ c) := by
    rw [show (3 / 2 : ℝ) + α = ((1 : ℕ) : ℝ) + (1 / 2 + α) by ring]
    by_cases hhalf : α < 1 / 2
    · rw [memRealHolderClosedBall_nat_add 1 (by linarith) (by linarith)]
      exact memCkHolderClosedBall_const (by linarith) (by linarith) c
    · rw [show ((1 : ℕ) : ℝ) + (1 / 2 + α) = ((2 : ℕ) : ℝ) + (α - 1 / 2) by ring,
        memRealHolderClosedBall_nat_add 2 (by linarith) (by linarith)]
      exact memCkHolderClosedBall_const (by linarith) (by linarith) c
  obtain ⟨_, _, _, _, hEst⟩ := exists_backusCutNonlinOp_estimates (N := N) hN hα0 hα1
  have hmem := ((hEst hψc_mem).1 hφ).1
  obtain ⟨_, _, hlin⟩ := exists_obliqueEquatorSol_apriori_estimate (N := N) hN hα0 hα1
  obtain ⟨hv_m, _, _, _⟩ := hlin hφ hψc_mem
  have hv_cd1 : ContDiffOn ℝ 1 (obliqueEquatorSol hN φ (liftEquatorialFn (fun _ ↦ c)))
      (Metric.closedBall 0 1) := ((memCkHolderClosedBall_def 1 1 α _).mp hv_m).2.2.1
  have hφ_c : ContinuousOn φ (Metric.sphere 0 1) :=
    ((memCkHolderClosedBall_def 1 1 α φ).mp hφ).2.2.1.continuousOn.mono sphere_subset_closedBall
  have hlift_c : liftEquatorialFn (N := N) (fun _ ↦ c) = fun _ ↦ c :=
    funext fun _ ↦ liftEquatorialFn_apply _ _
  have hv_sol : IsObliqueEquatorSolution hN1 φ (fun _ ↦ c)
      (obliqueEquatorSol hN φ (liftEquatorialFn (fun _ ↦ c))) := by
    rw [hlift_c]
    exact isObliqueEquatorSolution_obliqueEquatorSol hN hφ_c continuousOn_const
  have hv_ax : IsAxiallySymmetric hN2 (obliqueEquatorSol hN φ (liftEquatorialFn (fun _ ↦ c))) :=
    isAxiallySymmetric_of_isObliqueEquatorSolution_const hN2 c hv_sol hφ_ax
  have hg_ax : IsAxiallySymmetric hN2
      (gradSqClosedBall (obliqueEquatorSol hN φ (liftEquatorialFn (fun _ ↦ c)))) :=
    isAxiallySymmetric_gradSqClosedBall_of_isAxiallySymmetric hN2 hv_cd1 hv_ax
  refine ⟨hmem, ?_, ?_⟩
  · rw [backusCutNonlinOp_def]
    exact isAxiallySymmetric_meridianCutOp hN2 hg_ax
  · intro x hx
    rw [backusCutNonlinOp_def]
    exact meridianCutOp_eq_self_on_sphere hN2 hg_ax hx

end Papers.arxiv_2212_00413
