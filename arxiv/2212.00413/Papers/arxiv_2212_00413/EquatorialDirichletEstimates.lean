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

public import Papers.arxiv_2212_00413.EquatorialSchauder
public import Papers.arxiv_2212_00413.PoissonDirichletGrowth
public import Papers.arxiv_2212_00413.WeightedHolderBounds
public import Papers.arxiv_2212_00413.HolderBanachSpace

/-!
# Weighted Equatorial Dirichlet Estimates for the Linearized Oblique Problem

This module proves the $C^{1+\alpha}(\overline{B})$ and weighted equatorial Hessian
$C^\alpha(\overline{B})$ estimates for the lifted equatorial harmonic component $Z_1$ solving the
$(N-1)$-dimensional Dirichlet problem $\Delta_{x'} Z_1 = 0$ in $D$, $Z_1 = \psi$ on $\partial D$
with $\psi \in C^{3/2+\alpha}(\overline{D})$ ($N \ge 3$, $\alpha \in (0, 1)$).

## Main declarations

* `Papers.arxiv_2212_00413.exists_equatorialDirichlet_Z1_le`: for $N \ge 3$ and
  $\alpha \in (0, 1)$, if $\psi \in C^{3/2+\alpha}(\overline{D})$ and $Z_1$ solves
  `IsBallDirichletSolution ψ Z₁`, then $Z_1 \in C^{1+\alpha}(\overline{D})$,
  $\mathrm{liftEquatorialFn}\,Z_1 \in C^{1+\alpha}(\overline{B})$,
  $x_N \partial^2_{x_i x_j}(\mathrm{liftEquatorialFn}\,Z_1) \in C^\alpha(\overline{B})$, and
  $|\mathrm{liftEquatorialFn}\,Z_1|_{1+\alpha,\overline{B}} +
  |x_N D^2_{x'}(\mathrm{liftEquatorialFn}\,Z_1)|_{\alpha,\overline{B}} \le C\,
  |\psi|_{3/2+\alpha,\overline{D}}$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2212.00413`) Section 3,
equation  (lines 1141–1142, 1307–1335) in the proof of Theorem 3.1.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_00413

open Filter Metric Set Topology
open scoped ContDiff NNReal

variable {N : ℕ}
private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### Vertical Derivative and Interior Multi-Derivatives of `liftEquatorialFn` -/

private theorem equatorialProj_single_lt (i : Fin (N - 1)) :
    equatorialProj (EuclideanSpace.single (⟨i.1, by omega⟩ : Fin N) (1 : ℝ)) =
      EuclideanSpace.single i (1 : ℝ) := by
  refine PiLp.ext fun j ↦ ?_
  rw [equatorialProj_apply]
  change (Pi.single (⟨i.1, by omega⟩ : Fin N) (1 : ℝ) : Fin N → ℝ) ⟨j.1, by omega⟩ =
    (Pi.single i (1 : ℝ) : Fin (N - 1) → ℝ) j
  by_cases hji : j = i
  · subst hji; simp
  · have hne : (⟨j.1, by omega⟩ : Fin N) ≠ ⟨i.1, by omega⟩ := fun h ↦
      hji (Fin.ext (Fin.mk.inj h))
    simp [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hji]

private theorem equatorialProj_mem_ball {x : Euc N} (hx : x ∈ Metric.ball 0 1) :
    equatorialProj x ∈ Metric.ball (0 : Euc (N - 1)) 1 :=
  mem_ball_zero_iff.mpr ((norm_equatorialProj_le x).trans_lt (mem_ball_zero_iff.mp hx))

private theorem equatorialProj_mem_closedBall {x : Euc N} (hx : x ∈ Metric.closedBall 0 1) :
    equatorialProj x ∈ Metric.closedBall (0 : Euc (N - 1)) 1 :=
  mem_closedBall_zero_iff.mpr ((norm_equatorialProj_le x).trans (mem_closedBall_zero_iff.mp hx))

private def extendEqIdx (δ : Fin (N - 1) → ℕ) : Fin N → ℕ :=
  fun i ↦ if h : i.1 < N - 1 then δ ⟨i.1, h⟩ else 0

private theorem extendEqIdx_zero : extendEqIdx (N := N) 0 = 0 := by
  ext i; dsimp [extendEqIdx]; split_ifs <;> rfl

private theorem extendEqIdx_add_single (δ : Fin (N - 1) → ℕ) (j : Fin (N - 1)) :
    extendEqIdx (N := N) (δ + Pi.single j 1) =
      extendEqIdx (N := N) δ + Pi.single (⟨j.1, by omega⟩ : Fin N) 1 := by
  ext i
  rw [Pi.add_apply]
  dsimp [extendEqIdx]
  by_cases hi : i.1 < N - 1
  · simp only [hi, ↓reduceDIte]
    by_cases hij : i.1 = j.1
    · have h1 : (⟨i.1, hi⟩ : Fin (N - 1)) = j := Fin.ext hij
      have h2 : i = ⟨j.1, by omega⟩ := Fin.ext hij
      rw [h1, h2, Pi.single_eq_same, Pi.single_eq_same]
    · have h1 : (⟨i.1, hi⟩ : Fin (N - 1)) ≠ j := fun h ↦ hij (congrArg Fin.val h)
      have h2 : i ≠ ⟨j.1, by omega⟩ := fun h ↦ hij (congrArg Fin.val h)
      simp [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2]
  · have hi' : i ≠ ⟨j.1, by omega⟩ := fun h ↦ hi (by rw [h]; exact j.2)
    simp [hi, Pi.single_eq_of_ne hi']

private theorem multiOrder_extendEqIdx (δ : Fin (N - 1) → ℕ) :
    multiOrder (extendEqIdx (N := N) δ) = multiOrder δ := by
  rw [multiOrder_def, multiOrder_def,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin N ↦ i.1 < N - 1)]
  have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ ¬ i.1 < N - 1),
      extendEqIdx (N := N) δ i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      have hni := (Finset.mem_filter.mp hi).2
      simp [extendEqIdx, hni]
  rw [hzero, add_zero]
  refine Finset.sum_bij (fun i hi ↦ (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin (N - 1)))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun j _ ↦ ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, Fin.ext rfl⟩)
    (fun i hi ↦ by simp [extendEqIdx, (Finset.mem_filter.mp hi).2])

private theorem multiDeriv_liftEquatorialFn_ball {k : ℕ} {Z : Euc (N - 1) → ℝ}
    (hZ : ContDiffOn ℝ k Z (Metric.ball 0 1)) {δ : Fin (N - 1) → ℕ}
    (hδ : multiOrder δ ≤ k) {x : Euc N} (hx : x ∈ Metric.ball 0 1) :
    multiDeriv (extendEqIdx (N := N) δ) (liftEquatorialFn (N := N) Z) x =
      multiDeriv δ Z (equatorialProj x) := by
  have hLift_cd : ContDiffOn ℝ k (liftEquatorialFn (N := N) Z) (Metric.ball 0 1) :=
    (hZ.comp (equatorialProjCLM (N := N)).contDiff.contDiffOn fun _ hz ↦
      by simpa only [equatorialProjCLM_apply] using equatorialProj_mem_ball hz).congr
      fun z _ ↦ by rw [Function.comp_apply, equatorialProjCLM_apply, liftEquatorialFn_apply]
  have hind : ∀ m ≤ k, ∀ γ : Fin (N - 1) → ℕ, multiOrder γ = m →
      ∀ y ∈ Metric.ball (0 : Euc N) 1,
        multiDeriv (extendEqIdx (N := N) γ) (liftEquatorialFn (N := N) Z) y =
          multiDeriv γ Z (equatorialProj y) := by
    intro m
    induction m with
    | zero =>
      intro _ γ hγ y _
      have h0 : γ = 0 := Finset.mem_singleton.mp
        (multiIndicesEq_zero (N - 1) ▸ mem_multiIndicesEq.mpr hγ)
      subst h0
      simp [extendEqIdx_zero]
    | succ m ih =>
      intro hm γ hγ y hy
      have hex : ∃ j : Fin (N - 1), 0 < γ j := by
        by_contra! h
        have hz : multiOrder γ = 0 := by
          rw [multiOrder_def]
          exact Finset.sum_eq_zero fun j _ ↦ Nat.eq_zero_of_le_zero (h j)
        omega
      obtain ⟨j, hj_pos⟩ := hex
      let γ₀ : Fin (N - 1) → ℕ := Function.update γ j (γ j - 1)
      have hsplit : γ = γ₀ + Pi.single j (1 : ℕ) := by
        ext r; by_cases hr : r = j <;> simp [γ₀, hr]; omega
      have hord₀ : multiOrder γ₀ = m := by
        have := congrArg multiOrder hsplit
        rw [multiOrder_add, multiOrder_single, hγ] at this; omega
      have hLift_at : ContDiffAt ℝ (multiOrder (extendEqIdx (N := N) γ₀) + 1)
          (liftEquatorialFn (N := N) Z) y := by
        rw [multiOrder_extendEqIdx, hord₀]
        exact (hLift_cd.of_le (by exact_mod_cast hm)).contDiffAt (isOpen_ball.mem_nhds hy)
      have hZ_at : ContDiffAt ℝ (multiOrder γ₀ + 1) Z (equatorialProj y) := by
        rw [hord₀]
        exact (hZ.of_le (by exact_mod_cast hm)).contDiffAt
          (isOpen_ball.mem_nhds (equatorialProj_mem_ball hy))
      have hev : multiDeriv (extendEqIdx (N := N) γ₀) (liftEquatorialFn (N := N) Z) =ᶠ[𝓝 y]
          fun z ↦ multiDeriv γ₀ Z (equatorialProjCLM (N := N) z) :=
        Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hy) fun z hz ↦ by
          simpa [equatorialProjCLM_apply] using ih (by omega) γ₀ hord₀ z hz
      have hG_diff : DifferentiableAt ℝ (multiDeriv γ₀ Z) (equatorialProj y) := by
        have hiter := hZ_at.iteratedFDeriv_right (i := multiOrder γ₀) (m := 1)
          (by exact_mod_cast (by omega : 1 + multiOrder γ₀ ≤ multiOrder γ₀ + 1))
        have hcd1 : ContDiffAt ℝ 1 (multiDeriv γ₀ Z) (equatorialProj y) :=
          ((ContinuousMultilinearMap.apply ℝ _ ℝ
            (multiIndexTuple γ₀)).contDiff.contDiffAt.comp _ hiter).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun z ↦ multiDeriv_def γ₀ Z z)
        exact hcd1.differentiableAt one_ne_zero
      have hG_at : HasFDerivAt (multiDeriv γ₀ Z)
          (fderiv ℝ (multiDeriv γ₀ Z) (equatorialProjCLM (N := N) y))
          (equatorialProjCLM (N := N) y) := by
        simpa only [equatorialProjCLM_apply] using hG_diff.hasFDerivAt
      have hG_comp : HasFDerivAt (fun z ↦ multiDeriv γ₀ Z (equatorialProjCLM (N := N) z))
          ((fderiv ℝ (multiDeriv γ₀ Z) (equatorialProjCLM (N := N) y)).comp
            (equatorialProjCLM (N := N))) y :=
        hG_at.comp y (equatorialProjCLM (N := N)).hasFDerivAt
      rw [hsplit, extendEqIdx_add_single,
        multiDeriv_add_single (extendEqIdx (N := N) γ₀) ⟨j.1, by omega⟩ hLift_at,
        hev.fderiv_eq, hG_comp.fderiv,
        ContinuousLinearMap.comp_apply, equatorialProjCLM_apply, equatorialProjCLM_apply,
        equatorialProj_single_lt j, ← multiDeriv_add_single γ₀ j hZ_at]
  exact hind (multiOrder δ) hδ δ rfl x hx

private theorem extendEqIdx_pair (i j : Fin (N - 1)) :
    extendEqIdx (N := N) (Pi.single i 1 + Pi.single j 1) =
      Pi.single (⟨i.1, by omega⟩ : Fin N) 1 + Pi.single (⟨j.1, by omega⟩ : Fin N) 1 := by
  have h0 : extendEqIdx (N := N) (Pi.single i 1) =
      Pi.single (⟨i.1, by omega⟩ : Fin N) 1 := by
    simpa [extendEqIdx_zero] using extendEqIdx_add_single (N := N) 0 i
  rw [extendEqIdx_add_single, h0]

/-! ### Elementary Real-Power Bounds on $B$ and $D$ -/

private theorem rpow_le_rpow_of_nonpos' {u w p : ℝ} (hu : 0 < u) (huw : u ≤ w) (hp : p ≤ 0) :
    w ^ p ≤ u ^ p := by
  have hw : 0 < w := hu.trans_le huw
  have hinv := inv_anti₀ (Real.rpow_pos_of_pos hu (-p))
    (Real.rpow_le_rpow hu.le huw (neg_nonneg.mpr hp))
  rwa [← Real.rpow_neg hw.le, neg_neg, ← Real.rpow_neg hu.le, neg_neg] at hinv

private theorem abs_lastCoord_le_sqrt_one_sub_eqProj (hN : 1 ≤ N) {x : Euc N}
    (hx : x ∈ Metric.ball 0 1) :
    |lastCoord hN x| ≤ (1 - ‖equatorialProj x‖ ^ 2) ^ (1 / 2 : ℝ) := by
  have hx_sq : ‖x‖ ^ 2 < 1 := (sq_lt_one_iff₀ (norm_nonneg x)).mpr (mem_ball_zero_iff.mp hx)
  have hsplit := norm_sq_eq_equatorialProj_add_lastCoord hN x
  have h1m : 0 < 1 - ‖equatorialProj x‖ ^ 2 := by nlinarith [sq_nonneg (lastCoord hN x)]
  have hsq : |lastCoord hN x| ^ 2 ≤ 1 - ‖equatorialProj x‖ ^ 2 := by
    rw [sq_abs]; linarith
  rw [← Real.sqrt_eq_rpow]
  exact Real.le_sqrt_of_sq_le hsq

private theorem abs_lastCoord_mul_rpow_neg_half_le_one (hN : 1 ≤ N) {x : Euc N}
    (hx : x ∈ Metric.ball 0 1) :
    |lastCoord hN x| * (1 - ‖equatorialProj x‖ ^ 2) ^ (-(1 / 2 : ℝ)) ≤ 1 := by
  have h1m : 0 < 1 - ‖equatorialProj x‖ ^ 2 := by
    have hx_sq : ‖x‖ ^ 2 < 1 := (sq_lt_one_iff₀ (norm_nonneg x)).mpr (mem_ball_zero_iff.mp hx)
    have hsplit := norm_sq_eq_equatorialProj_add_lastCoord hN x
    nlinarith [sq_nonneg (lastCoord hN x)]
  calc |lastCoord hN x| * (1 - ‖equatorialProj x‖ ^ 2) ^ (-(1 / 2 : ℝ))
      ≤ (1 - ‖equatorialProj x‖ ^ 2) ^ (1 / 2 : ℝ) *
          (1 - ‖equatorialProj x‖ ^ 2) ^ (-(1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right (abs_lastCoord_le_sqrt_one_sub_eqProj hN hx)
          (Real.rpow_pos_of_pos h1m _).le
    _ = (1 - ‖equatorialProj x‖ ^ 2) ^ ((1 / 2 : ℝ) + (-(1 / 2 : ℝ))) :=
        (Real.rpow_add h1m _ _).symm
    _ = 1 := by norm_num

private theorem abs_lastCoord_mul_rpow_neg_three_halves_add_le (hN : 1 ≤ N) {α : ℝ}
    (hα1 : α < 1) {x : Euc N} (hx : x ∈ Metric.ball 0 1) :
    |lastCoord hN x| * (1 - ‖equatorialProj x‖ ^ 2) ^ (-(3 / 2 : ℝ) + α) ≤
      (1 - ‖x‖ ^ 2) ^ (-1 + α) := by
  have hx_sq : ‖x‖ ^ 2 < 1 := (sq_lt_one_iff₀ (norm_nonneg x)).mpr (mem_ball_zero_iff.mp hx)
  have h1mx : 0 < 1 - ‖x‖ ^ 2 := sub_pos.mpr hx_sq
  have hle : 1 - ‖x‖ ^ 2 ≤ 1 - ‖equatorialProj x‖ ^ 2 := by
    have hsplit := norm_sq_eq_equatorialProj_add_lastCoord hN x
    nlinarith [sq_nonneg (lastCoord hN x)]
  have h1m : 0 < 1 - ‖equatorialProj x‖ ^ 2 := h1mx.trans_le hle
  calc |lastCoord hN x| * (1 - ‖equatorialProj x‖ ^ 2) ^ (-(3 / 2 : ℝ) + α)
      ≤ (1 - ‖equatorialProj x‖ ^ 2) ^ (1 / 2 : ℝ) *
          (1 - ‖equatorialProj x‖ ^ 2) ^ (-(3 / 2 : ℝ) + α) :=
        mul_le_mul_of_nonneg_right (abs_lastCoord_le_sqrt_one_sub_eqProj hN hx)
          (Real.rpow_pos_of_pos h1m _).le
    _ = (1 - ‖equatorialProj x‖ ^ 2) ^ (-1 + α) := by
        rw [← Real.rpow_add h1m]; ring_nf
    _ ≤ (1 - ‖x‖ ^ 2) ^ (-1 + α) := rpow_le_rpow_of_nonpos' h1mx hle (by linarith)

/-! ### Main $Z_1$ Weighted Equatorial Hessian and $C^{1+\alpha}(\overline{B})$ Estimate -/

private theorem exists_weightedEqHessExt_lift_Z1_le (hN : 3 ≤ N) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (i j : Fin (N - 1)) :
    ∃ C > 0, ∀ {ψ Z₁ : Euc (N - 1) → ℝ},
      MemRealHolderClosedBall 1 (3 / 2 + α) ψ → IsBallDirichletSolution ψ Z₁ →
        MemCkHolderClosedBall 1 0 α
          (weightedEqHessExt (by omega) (liftEquatorialFn (N := N) Z₁) i j) ∧
        holderNormOn α (Metric.closedBall 0 1)
          (weightedEqHessExt (by omega) (liftEquatorialFn (N := N) Z₁) i j) ≤
            C * realHolderNorm 1 (3 / 2 + α) ψ := by
  have hN1 : 1 ≤ N := by omega
  have hNm1 : 2 ≤ N - 1 := by omega
  let δ : Fin (N - 1) → ℕ := Pi.single i 1 + Pi.single j 1
  have hδ_ord : multiOrder δ = 2 := by simp [δ, multiOrder_add, multiOrder_single]
  -- Embedding $C^{3/2+\alpha}(\overline{D}) \hookrightarrow C^{3/2}, C^{1+\alpha}$
  obtain ⟨C_e32, hC_e32, he32⟩ := exists_realHolderNorm_le_of_le (N := N - 1)
    (s₁ := 3 / 2) (s₂ := 3 / 2 + α) (by norm_num) (by linarith)
  obtain ⟨C_e1a, hC_e1a, he1a⟩ := exists_realHolderNorm_le_of_le (N := N - 1)
    (s₁ := 1 + α) (s₂ := 3 / 2 + α) (by linarith) (by linarith)
  -- Growth bounds for $D^2_{x'} Z_1$ from $C^{3/2}$ and $C^{1+\alpha}$
  obtain ⟨C_d2_32, hC_d2_32, hd2_32⟩ := exists_multiDeriv_ballDirichlet_le (N := N - 1) hNm1
    1 (α := 1 / 2) (by norm_num) δ (by rw [hδ_ord]; norm_num)
  obtain ⟨C_d2_1a, hC_d2_1a, hd2_1a⟩ := exists_multiDeriv_ballDirichlet_le (N := N - 1) hNm1
    1 hα0.le δ (by rw [hδ_ord]; push_cast; linarith)
  -- Growth bounds for $D^3_{x'} Z_1$ from $C^{3/2+\alpha}$
  set k₀ : ℕ := ⌊(3 / 2 : ℝ) + α⌋₊
  set β₀ : ℝ := (3 / 2 : ℝ) + α - k₀
  have hβ₀_nn : 0 ≤ β₀ := sub_nonneg.mpr (Nat.floor_le (by linarith))
  have hkβ_eq : (k₀ : ℝ) + β₀ = 3 / 2 + α := by dsimp only [β₀]; ring
  have hd3_ex : ∀ r : Fin (N - 1), ∃ C > 0, ∀ {ψ Z₁ : Euc (N - 1) → ℝ},
      MemCkHolderClosedBall 1 k₀ β₀ ψ → IsBallDirichletSolution ψ Z₁ →
        ∀ x' ∈ Metric.ball 0 1,
          |multiDeriv (δ + Pi.single r 1) Z₁ x'| ≤
            C * ckHolderNorm 1 k₀ β₀ ψ *
              (1 - ‖x'‖ ^ 2) ^ (-(3 : ℝ) + (3 / 2 + α)) := fun r ↦ by
    have hord3 : multiOrder (δ + Pi.single r 1) = 3 := by
      rw [multiOrder_add, hδ_ord, multiOrder_single]
    obtain ⟨Cr, hCr_pos, hCr⟩ := exists_multiDeriv_ballDirichlet_le (N := N - 1) hNm1 k₀ hβ₀_nn
      (δ + Pi.single r 1) (by rw [hord3, hkβ_eq]; push_cast; linarith)
    refine ⟨Cr, hCr_pos, fun hψ hZ₁ x' hx' ↦ ?_⟩
    have h := hCr hψ hZ₁ x' hx'
    have hexp : -(multiOrder (δ + Pi.single r 1) : ℝ) + (k₀ : ℝ) + β₀ = -(3 : ℝ) + (3 / 2 + α) := by
      rw [hord3]; push_cast; linarith [hkβ_eq]
    rwa [hexp] at h
  let C_d3 : Fin (N - 1) → ℝ := fun r ↦ (hd3_ex r).choose
  have hC_d3_pos : ∀ r, 0 < C_d3 r := fun r ↦ (hd3_ex r).choose_spec.1
  set B₀_c : ℝ := C_d2_32 * C_e32
  set M_c : ℝ := (∑ r : Fin (N - 1), C_d3 r) + C_d2_1a * C_e1a
  have hB₀_c_pos : 0 < B₀_c := by positivity
  have hM_c_pos : 0 < M_c := by
    have hs : 0 ≤ ∑ r : Fin (N - 1), C_d3 r := Finset.sum_nonneg fun r _ ↦ (hC_d3_pos r).le
    have h2 : 0 < C_d2_1a * C_e1a := mul_pos hC_d2_1a hC_e1a
    linarith
  set C_tot : ℝ := B₀_c + (2 / α + 4) * M_c
  refine ⟨C_tot, by positivity, fun {ψ Z₁} hψ hZ₁ ↦ ?_⟩
  obtain ⟨_, hψ_kβ⟩ := (memRealHolderClosedBall_def 1 (3 / 2 + α) ψ).mp hψ
  obtain ⟨hψ_32r, hnorm_32r⟩ := he32 ψ hψ
  obtain ⟨hψ_1ar, hnorm_1ar⟩ := he1a ψ hψ
  have hψ_32 : MemCkHolderClosedBall 1 1 (1 / 2) ψ :=
    (memRealHolderClosedBall_nat_add (R := 1) 1 (α := 1 / 2) (by norm_num) (by norm_num)).mp
      (by rwa [Nat.cast_one, show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num])
  have hnorm_32 : ckHolderNorm 1 1 (1 / 2) ψ ≤ C_e32 * realHolderNorm 1 (3 / 2 + α) ψ := by
    rw [← realHolderNorm_nat_add 1 1 (α := 1 / 2) (by norm_num) (by norm_num),
      Nat.cast_one, show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num]
    exact hnorm_32r
  have hψ_1a : MemCkHolderClosedBall 1 1 α ψ :=
    (memRealHolderClosedBall_nat_add (R := 1) 1 hα0.le hα1).mp (by rwa [Nat.cast_one])
  have hnorm_1a : ckHolderNorm 1 1 α ψ ≤ C_e1a * realHolderNorm 1 (3 / 2 + α) ψ := by
    rw [← realHolderNorm_nat_add 1 1 hα0.le hα1, Nat.cast_one]
    exact hnorm_1ar
  have hZ₁_sm : ContDiffOn ℝ (⊤ : ℕ∞) Z₁ (Metric.ball 0 1) :=
    contDiffOn_ball_of_isBallDirichletSolution (by omega) hZ₁
  let g : Euc N → ℝ := fun x ↦
    lastCoord hN1 x *
      multiDeriv (Pi.single ⟨i.1, by omega⟩ 1 + Pi.single ⟨j.1, by omega⟩ 1)
        (liftEquatorialFn (N := N) Z₁) x
  let g' : Euc N → ℝ := fun x ↦ lastCoord hN1 x * multiDeriv δ Z₁ (equatorialProj x)
  have hg_eq : Set.EqOn g g' (Metric.ball 0 1) := fun x hx ↦ by
    dsimp only [g, g']
    rw [← extendEqIdx_pair i j,
      multiDeriv_liftEquatorialFn_ball (k := 2) (hZ₁_sm.of_le (by simp)) hδ_ord.le hx]
  have hmd_cd : ContDiffOn ℝ (⊤ : ℕ∞) (multiDeriv δ Z₁) (Metric.ball 0 1) := by
    have hiter : ContDiffOn ℝ (⊤ : ℕ∞) (iteratedFDeriv ℝ (multiOrder δ) Z₁) (Metric.ball 0 1) :=
      fun z hz ↦ ((hZ₁_sm.contDiffAt (isOpen_ball.mem_nhds hz)).iteratedFDeriv_right
        (i := multiOrder δ) (m := (⊤ : ℕ∞)) (by simp)).contDiffWithinAt
    exact ((ContinuousMultilinearMap.apply ℝ _ ℝ
      (multiIndexTuple δ)).contDiff.comp_contDiffOn hiter).congr
      fun z _ ↦ multiDeriv_def δ Z₁ z
  have hg'_cd : ContDiffOn ℝ 1 g' (Metric.ball 0 1) := by
    have h1 : ContDiffOn ℝ 1 (fun z : Euc N ↦ lastCoordCLM hN1 z) (Metric.ball 0 1) :=
      (lastCoordCLM hN1).contDiff.contDiffOn.of_le le_top
    have h2 : ContDiffOn ℝ 1 (fun z : Euc N ↦ multiDeriv δ Z₁ (equatorialProjCLM (N := N) z))
        (Metric.ball 0 1) :=
      (hmd_cd.of_le (by simp)).comp
        ((equatorialProjCLM (N := N)).contDiff.contDiffOn.of_le le_top)
        fun _ hx ↦ by simpa only [equatorialProjCLM_apply] using equatorialProj_mem_ball hx
    exact (h1.mul h2).congr fun z _ ↦ by
      change lastCoord hN1 z * multiDeriv δ Z₁ (equatorialProj z) =
        lastCoordCLM hN1 z * multiDeriv δ Z₁ (equatorialProjCLM (N := N) z)
      rw [lastCoordCLM_apply, equatorialProjCLM_apply]
  have hg_cd : ContDiffOn ℝ 1 g (Metric.ball 0 1) := hg'_cd.congr hg_eq
  have hψ_nn : 0 ≤ realHolderNorm 1 (3 / 2 + α) ψ := realHolderNorm_nonneg 1 _ ψ
  -- Pointwise bound $|g(x)| \le B_0$ on $B$
  have hg_bd : ∀ x ∈ Metric.ball 0 1, |g x| ≤ B₀_c * realHolderNorm 1 (3 / 2 + α) ψ := fun x hx ↦ by
    rw [hg_eq hx]
    dsimp only [g']
    have hx' := equatorialProj_mem_ball hx
    have h2 := hd2_32 hψ_32 hZ₁ (equatorialProj x) hx'
    have hexp : -(multiOrder δ : ℝ) + (1 : ℕ) + (1 / 2 : ℝ) = -(1 / 2 : ℝ) := by
      rw [hδ_ord]; norm_num
    rw [hexp] at h2
    have h1m_pos : 0 < 1 - ‖equatorialProj x‖ ^ 2 := sub_pos.mpr
      ((sq_lt_one_iff₀ (norm_nonneg _)).mpr (mem_ball_zero_iff.mp hx'))
    rw [abs_mul]
    calc |lastCoord hN1 x| * |multiDeriv δ Z₁ (equatorialProj x)|
        ≤ |lastCoord hN1 x| *
            (C_d2_32 * ckHolderNorm 1 1 (1 / 2) ψ *
              (1 - ‖equatorialProj x‖ ^ 2) ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      _ = C_d2_32 * ckHolderNorm 1 1 (1 / 2) ψ *
            (|lastCoord hN1 x| * (1 - ‖equatorialProj x‖ ^ 2) ^ (-(1 / 2 : ℝ))) := by ring
      _ ≤ C_d2_32 * ckHolderNorm 1 1 (1 / 2) ψ * 1 :=
          mul_le_mul_of_nonneg_left (abs_lastCoord_mul_rpow_neg_half_le_one hN1 hx)
            (mul_nonneg hC_d2_32.le (ckHolderNorm_nonneg _ _ _ _))
      _ ≤ C_d2_32 * (C_e32 * realHolderNorm 1 (3 / 2 + α) ψ) := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_left hnorm_32 hC_d2_32.le
      _ = B₀_c * realHolderNorm 1 (3 / 2 + α) ψ := by dsimp only [B₀_c]; ring
  -- Gradient bound $\|\nabla g(x)\| \le M (1 - \|x\|^2)^{-1+\alpha}$ on $B$
  have hg_grad : ∀ x ∈ Metric.ball 0 1,
      ‖fderiv ℝ g x‖ ≤ M_c * realHolderNorm 1 (3 / 2 + α) ψ * (1 - ‖x‖ ^ 2) ^ (-1 + α) := by
    intro x hx
    have hx' := equatorialProj_mem_ball hx
    have hx_sq : ‖x‖ ^ 2 < 1 := (sq_lt_one_iff₀ (norm_nonneg x)).mpr (mem_ball_zero_iff.mp hx)
    have h1mx : 0 < 1 - ‖x‖ ^ 2 := sub_pos.mpr hx_sq
    have hle : 1 - ‖x‖ ^ 2 ≤ 1 - ‖equatorialProj x‖ ^ 2 := by
      have hsplit := norm_sq_eq_equatorialProj_add_lastCoord hN1 x
      nlinarith [sq_nonneg (lastCoord hN1 x)]
    have hev_g : g =ᶠ[𝓝 x] g' := Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hx) hg_eq
    have hmd_diff : DifferentiableAt ℝ (multiDeriv δ Z₁) (equatorialProj x) :=
      ((hmd_cd.of_le (by simp)).differentiableOn one_ne_zero _ hx').differentiableAt
        (isOpen_ball.mem_nhds hx')
    have hfd_g' : HasFDerivAt g'
        (lastCoord hN1 x • ((fderiv ℝ (multiDeriv δ Z₁) (equatorialProj x)).comp
            (equatorialProjCLM (N := N))) +
          multiDeriv δ Z₁ (equatorialProj x) • lastCoordCLM hN1) x := by
      have h1 : HasFDerivAt (fun z ↦ lastCoordCLM hN1 z) (lastCoordCLM hN1) x :=
        (lastCoordCLM hN1).hasFDerivAt
      have hmd_at : HasFDerivAt (multiDeriv δ Z₁)
          (fderiv ℝ (multiDeriv δ Z₁) (equatorialProjCLM (N := N) x))
          (equatorialProjCLM (N := N) x) := by
        simpa only [equatorialProjCLM_apply] using hmd_diff.hasFDerivAt
      have h2 : HasFDerivAt (fun z ↦ multiDeriv δ Z₁ (equatorialProjCLM (N := N) z))
          ((fderiv ℝ (multiDeriv δ Z₁) (equatorialProjCLM (N := N) x)).comp
            (equatorialProjCLM (N := N))) x :=
        hmd_at.comp x (equatorialProjCLM (N := N)).hasFDerivAt
      have hmul := (h1.mul h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ by
        change g' z = lastCoordCLM hN1 z * multiDeriv δ Z₁ (equatorialProjCLM (N := N) z)
        simp only [g', lastCoordCLM_apply, equatorialProjCLM_apply])
      simpa only [lastCoordCLM_apply, equatorialProjCLM_apply] using hmul
    have hfd_eq : fderiv ℝ g x =
        lastCoord hN1 x • ((fderiv ℝ (multiDeriv δ Z₁) (equatorialProj x)).comp
            (equatorialProjCLM (N := N))) +
          multiDeriv δ Z₁ (equatorialProj x) • lastCoordCLM hN1 :=
      hev_g.fderiv_eq.trans hfd_g'.fderiv
    refine (norm_clm_le_sum_abs_single (fderiv ℝ g x)).trans ?_
    have hsplit_sum :
        (∑ k : Fin N, |fderiv ℝ g x (EuclideanSpace.single k 1)|) =
          (∑ r : Fin (N - 1), |fderiv ℝ g x (EuclideanSpace.single ⟨r.1, by omega⟩ 1)|) +
            |fderiv ℝ g x (eLast hN1)| := by
      rw [eLast_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ (lastIdx hN1)), add_comm]
      congr 1
      symm
      refine Finset.sum_bij (fun r _ ↦ (⟨r.1, by omega⟩ : Fin N)) ?_ ?_ ?_ ?_
      · intro r _
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
        intro h
        have hv : r.1 = (lastIdx hN1).1 := congrArg Fin.val h
        rw [lastIdx_val] at hv
        omega
      · intro _ _ _ _ h; exact Fin.ext (Fin.mk.inj h)
      · intro k hk
        have hne := (Finset.mem_erase.mp hk).1
        have hlt : k.1 < N - 1 := by
          have : k.1 ≠ N - 1 := fun h ↦ hne (Fin.ext (by rw [lastIdx_val]; exact h))
          omega
        exact ⟨⟨k.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro _ _; rfl
    rw [hsplit_sum]
    have hZ₁_at3 : ContDiffAt ℝ (multiOrder δ + 1) Z₁ (equatorialProj x) :=
      (hZ₁_sm.of_le (by simp)).contDiffAt (isOpen_ball.mem_nhds hx')
    have hterm_eq : ∀ r : Fin (N - 1),
        |fderiv ℝ g x (EuclideanSpace.single ⟨r.1, by omega⟩ 1)| ≤
          C_d3 r * realHolderNorm 1 (3 / 2 + α) ψ * (1 - ‖x‖ ^ 2) ^ (-1 + α) := fun r ↦ by
      let rN : Fin N := ⟨r.1, by omega⟩
      have hne : rN ≠ lastIdx hN1 := fun h ↦ by
        have := congrArg Fin.val h; rw [lastIdx_val] at this; dsimp [rN] at this; omega
      change |fderiv ℝ g x (EuclideanSpace.single rN 1)| ≤ _
      rw [hfd_eq, add_apply, smul_apply, smul_apply, ContinuousLinearMap.comp_apply,
        equatorialProjCLM_apply, equatorialProj_single_lt r, lastCoordCLM_apply,
        lastCoord_single_ne hN1 hne, smul_eq_mul, smul_eq_mul, mul_zero, add_zero,
        ← multiDeriv_add_single δ r hZ₁_at3, abs_mul]
      have h3_raw := (hd3_ex r).choose_spec.2 hψ_kβ hZ₁ (equatorialProj x) hx'
      have h3 : |multiDeriv (δ + Pi.single r 1) Z₁ (equatorialProj x)| ≤
          C_d3 r * realHolderNorm 1 (3 / 2 + α) ψ *
            (1 - ‖equatorialProj x‖ ^ 2) ^ (-(3 / 2 : ℝ) + α) := by
        have hnorm_eq : ckHolderNorm 1 k₀ β₀ ψ = realHolderNorm 1 (3 / 2 + α) ψ :=
          (realHolderNorm_def 1 (3 / 2 + α) ψ).symm
        have hexp_eq : -(3 : ℝ) + (3 / 2 + α) = -(3 / 2 : ℝ) + α := by ring
        calc |multiDeriv (δ + Pi.single r 1) Z₁ (equatorialProj x)|
            ≤ C_d3 r * ckHolderNorm 1 k₀ β₀ ψ *
                (1 - ‖equatorialProj x‖ ^ 2) ^ (-(3 : ℝ) + (3 / 2 + α)) := h3_raw
          _ = C_d3 r * realHolderNorm 1 (3 / 2 + α) ψ *
                (1 - ‖equatorialProj x‖ ^ 2) ^ (-(3 / 2 : ℝ) + α) := by rw [hnorm_eq, hexp_eq]
      calc |lastCoord hN1 x| * |multiDeriv (δ + Pi.single r 1) Z₁ (equatorialProj x)|
          ≤ |lastCoord hN1 x| * (C_d3 r * realHolderNorm 1 (3 / 2 + α) ψ *
              (1 - ‖equatorialProj x‖ ^ 2) ^ (-(3 / 2 : ℝ) + α)) :=
            mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
        _ = C_d3 r * realHolderNorm 1 (3 / 2 + α) ψ *
              (|lastCoord hN1 x| * (1 - ‖equatorialProj x‖ ^ 2) ^ (-(3 / 2 : ℝ) + α)) := by ring
        _ ≤ C_d3 r * realHolderNorm 1 (3 / 2 + α) ψ * (1 - ‖x‖ ^ 2) ^ (-1 + α) :=
            mul_le_mul_of_nonneg_left (abs_lastCoord_mul_rpow_neg_three_halves_add_le hN1 hα1 hx)
              (mul_nonneg (hC_d3_pos r).le hψ_nn)
    have hterm_last : |fderiv ℝ g x (eLast hN1)| ≤
        C_d2_1a * C_e1a * realHolderNorm 1 (3 / 2 + α) ψ * (1 - ‖x‖ ^ 2) ^ (-1 + α) := by
      rw [hfd_eq, add_apply, smul_apply, smul_apply, ContinuousLinearMap.comp_apply,
        equatorialProjCLM_apply, equatorialProj_eLast, map_zero, smul_zero, zero_add,
        lastCoordCLM_apply, lastCoord_eLast, smul_eq_mul, mul_one]
      have h2 := hd2_1a hψ_1a hZ₁ (equatorialProj x) hx'
      have hexp : -(multiOrder δ : ℝ) + (1 : ℕ) + α = -1 + α := by
        rw [hδ_ord]; push_cast; ring
      rw [hexp] at h2
      calc |multiDeriv δ Z₁ (equatorialProj x)|
          ≤ C_d2_1a * ckHolderNorm 1 1 α ψ * (1 - ‖equatorialProj x‖ ^ 2) ^ (-1 + α) := h2
        _ ≤ C_d2_1a * (C_e1a * realHolderNorm 1 (3 / 2 + α) ψ) * (1 - ‖x‖ ^ 2) ^ (-1 + α) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hnorm_1a hC_d2_1a.le)
              (rpow_le_rpow_of_nonpos' h1mx hle (by linarith))
              (Real.rpow_pos_of_pos (h1mx.trans_le hle) _).le
              (mul_nonneg hC_d2_1a.le (mul_nonneg hC_e1a.le hψ_nn))
        _ = C_d2_1a * C_e1a * realHolderNorm 1 (3 / 2 + α) ψ * (1 - ‖x‖ ^ 2) ^ (-1 + α) := by ring
    have hsum_bd :
        (∑ r : Fin (N - 1), |fderiv ℝ g x (EuclideanSpace.single ⟨r.1, by omega⟩ 1)|) ≤
          (∑ r : Fin (N - 1), C_d3 r) * realHolderNorm 1 (3 / 2 + α) ψ *
            (1 - ‖x‖ ^ 2) ^ (-1 + α) := by
      rw [Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_le_sum fun r _ ↦ hterm_eq r
    calc (∑ r : Fin (N - 1), |fderiv ℝ g x (EuclideanSpace.single ⟨r.1, by omega⟩ 1)|) +
            |fderiv ℝ g x (eLast hN1)|
        ≤ (∑ r : Fin (N - 1), C_d3 r) * realHolderNorm 1 (3 / 2 + α) ψ *
              (1 - ‖x‖ ^ 2) ^ (-1 + α) +
            C_d2_1a * C_e1a * realHolderNorm 1 (3 / 2 + α) ψ * (1 - ‖x‖ ^ 2) ^ (-1 + α) :=
          add_le_add hsum_bd hterm_last
      _ = M_c * realHolderNorm 1 (3 / 2 + α) ψ * (1 - ‖x‖ ^ 2) ^ (-1 + α) := by
          dsimp only [M_c]; ring
  obtain ⟨hmem, hbd⟩ := memCkHolderClosedBall_closedBallExt_of_fderiv_growth hα0 hα1
    (mul_nonneg hM_c_pos.le hψ_nn) (mul_nonneg hB₀_c_pos.le hψ_nn) hg_cd hg_bd hg_grad
  rw [weightedEqHessExt_def]
  refine ⟨hmem, hbd.trans_eq ?_⟩
  dsimp only [C_tot]; ring

/-- **Combined $Z_1$ regularity and weighted equatorial Dirichlet estimate** (eq. (3.3),
): for $N \ge 3$ and $\alpha \in (0, 1)$, there exists $C > 0$ depending
only on $N$ and $\alpha$ such that whenever $\psi \in C^{3/2+\alpha}(\overline{D})$ and $Z_1$
solves `IsBallDirichletSolution ψ Z₁` on $D$, one has $Z_1 \in C^{1+\alpha}(\overline{D})$,
$\mathrm{liftEquatorialFn}\,Z_1 \in C^{1+\alpha}(\overline{B})$,
$x_N \partial^2_{x_i x_j}(\mathrm{liftEquatorialFn}\,Z_1) \in C^\alpha(\overline{B})$, and
$|\mathrm{liftEquatorialFn}\,Z_1|_{1+\alpha,\overline{B}} +
|x_N D^2_{x'}(\mathrm{liftEquatorialFn}\,Z_1)|_{\alpha,\overline{B}} \le C\,
|\psi|_{3/2+\alpha,\overline{D}}$. -/
theorem exists_equatorialDirichlet_Z1_le (hN : 3 ≤ N) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ {ψ Z₁ : EuclideanSpace ℝ (Fin (N - 1)) → ℝ},
      MemRealHolderClosedBall 1 (3 / 2 + α) ψ → IsBallDirichletSolution ψ Z₁ →
        MemCkHolderClosedBall 1 1 α Z₁ ∧
        MemCkHolderClosedBall 1 1 α (liftEquatorialFn (N := N) Z₁) ∧
        (∀ i j : Fin (N - 1),
          MemCkHolderClosedBall 1 0 α
            (weightedEqHessExt (by omega) (liftEquatorialFn (N := N) Z₁) i j)) ∧
        ckHolderNorm 1 1 α (liftEquatorialFn (N := N) Z₁) +
          weightedEqHessHolderNorm (by omega) α (liftEquatorialFn (N := N) Z₁) ≤
            C * realHolderNorm 1 (3 / 2 + α) ψ := by
  have hN1 : 1 ≤ N := by omega
  have hNm1 : 2 ≤ N - 1 := by omega
  obtain ⟨C_e1a, hC_e1a, he1a⟩ := exists_realHolderNorm_le_of_le (N := N - 1)
    (s₁ := 1 + α) (s₂ := 3 / 2 + α) (by linarith) (by linarith)
  obtain ⟨C_dir, hC_dir, hdir⟩ := exists_ckHolderNorm_one_ballDirichlet_le (N := N - 1)
    hNm1 hα0 hα1
  have hhess_ex := fun i j : Fin (N - 1) ↦ exists_weightedEqHessExt_lift_Z1_le hN hα0 hα1 i j
  let C_h : Fin (N - 1) → Fin (N - 1) → ℝ := fun i j ↦ (hhess_ex i j).choose
  have hC_h_pos : ∀ i j, 0 < C_h i j := fun i j ↦ (hhess_ex i j).choose_spec.1
  set C_tot : ℝ := C_dir * C_e1a + ∑ i : Fin (N - 1), ∑ j : Fin (N - 1), C_h i j
  have hC_tot_pos : 0 < C_tot := by
    have hs : 0 ≤ ∑ i : Fin (N - 1), ∑ j : Fin (N - 1), C_h i j :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ (hC_h_pos i j).le
    have h1 : 0 < C_dir * C_e1a := mul_pos hC_dir hC_e1a
    linarith
  refine ⟨C_tot, hC_tot_pos, fun {ψ Z₁} hψ hZ₁ ↦ ?_⟩
  obtain ⟨hψ_1ar, hnorm_1ar⟩ := he1a ψ hψ
  have hψ_1a : MemCkHolderClosedBall 1 1 α ψ :=
    (memRealHolderClosedBall_nat_add (R := 1) 1 hα0.le hα1).mp (by rwa [Nat.cast_one])
  have hnorm_1a : ckHolderNorm 1 1 α ψ ≤ C_e1a * realHolderNorm 1 (3 / 2 + α) ψ := by
    rw [← realHolderNorm_nat_add 1 1 hα0.le hα1, Nat.cast_one]
    exact hnorm_1ar
  obtain ⟨hZ₁_1a, hZ₁_norm⟩ := hdir hψ_1a hZ₁
  obtain ⟨hLift_1a, hLift_norm⟩ := memCkHolderClosedBall_one_liftEquatorialFn (N := N) hZ₁_1a
  have hHess_all : ∀ i j : Fin (N - 1),
      MemCkHolderClosedBall 1 0 α
          (weightedEqHessExt hN1 (liftEquatorialFn (N := N) Z₁) i j) ∧
        holderNormOn α (Metric.closedBall 0 1)
          (weightedEqHessExt hN1 (liftEquatorialFn (N := N) Z₁) i j) ≤
            C_h i j * realHolderNorm 1 (3 / 2 + α) ψ :=
    fun i j ↦ (hhess_ex i j).choose_spec.2 hψ hZ₁
  refine ⟨hZ₁_1a, hLift_1a, fun i j ↦ (hHess_all i j).1, ?_⟩
  have h1 : ckHolderNorm 1 1 α (liftEquatorialFn (N := N) Z₁) ≤
      C_dir * C_e1a * realHolderNorm 1 (3 / 2 + α) ψ := by
    calc ckHolderNorm 1 1 α (liftEquatorialFn (N := N) Z₁)
        ≤ ckHolderNorm 1 1 α Z₁ := hLift_norm
      _ ≤ C_dir * ckHolderNorm 1 1 α ψ := hZ₁_norm
      _ ≤ C_dir * (C_e1a * realHolderNorm 1 (3 / 2 + α) ψ) :=
          mul_le_mul_of_nonneg_left hnorm_1a hC_dir.le
      _ = C_dir * C_e1a * realHolderNorm 1 (3 / 2 + α) ψ := by ring
  have h2 : weightedEqHessHolderNorm hN1 α (liftEquatorialFn (N := N) Z₁) ≤
      (∑ i : Fin (N - 1), ∑ j : Fin (N - 1), C_h i j) * realHolderNorm 1 (3 / 2 + α) ψ := by
    rw [weightedEqHessHolderNorm_def, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ ↦ (hHess_all i j).2
  calc ckHolderNorm 1 1 α (liftEquatorialFn (N := N) Z₁) +
        weightedEqHessHolderNorm hN1 α (liftEquatorialFn (N := N) Z₁)
      ≤ C_dir * C_e1a * realHolderNorm 1 (3 / 2 + α) ψ +
          (∑ i : Fin (N - 1), ∑ j : Fin (N - 1), C_h i j) * realHolderNorm 1 (3 / 2 + α) ψ :=
        add_le_add h1 h2
    _ = C_tot * realHolderNorm 1 (3 / 2 + α) ψ := by dsimp only [C_tot]; ring

end Papers.arxiv_2212_00413
