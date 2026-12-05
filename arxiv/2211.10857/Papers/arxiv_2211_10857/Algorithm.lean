module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongdong Liu, Ting Hu, and Xifu Liu,
   "Restarted Nonnegativity Preserving Tensor Splitting Methods via Relaxed Anderson
   Acceleration for Solving Multi-linear Systems", arXiv:2211.10857v2,
   https://arxiv.org/abs/2211.10857v2. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FixedPoint.DifferenceCoordinates
public import Papers.arxiv_2211_10857.MTensorSpectral

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Restarted Tensor Splitting Method with Relaxed Anderson Acceleration (RTSMRAA)

Formalization of Algorithm 1 (`\label{TSMAA}`), Remark `\ref{re}`, Proposition `\ref{lemma2}`,
Remark `\ref{re2}`, and the Section 5 depth-zero remark from
*Restarted Nonnegativity Preserving Tensor Splitting Methods via Relaxed Anderson Acceleration
for Solving Multilinear Systems* (`arXiv:2211.10857`).

## Main declarations

- `IsRtsmraaTrajectory`, `exists_isRtsmraaTrajectory_linearEquiv`,
  `exists_isRtsmraaTrajectory`: trajectory specification for Algorithm 1 (RTSMRAA) parameterized
  over any norm on $\mathbb{R}^n$, together with unconditional existence of trajectories for
  any norm induced by a linear equivalence (including $\ell_\infty$, $\ell_2$, and
  `weightedInfNorm`).
- `isAffineWeight_minimizer_iff_diffMinimizer`, `rtsmraa_unconstrained_step_eq`: equivalence
  between the affine-constrained problem `\eqref{sq2}` and the unconstrained square difference
  problem `\eqref{sq}`, together with the update formula `\eqref{upaa}` via
  `andersonWeightToDiff`, `andersonDiffToWeight`, and `andersonDiffStep` from
  `PaperLib.Analysis.FixedPoint.DifferenceCoordinates` (Remark `\ref{re}`).
- `IsRtsmraaTrajectory.mem_posOrthant`, `IsRtsmraaTrajectory.next_mem_posOrthant_of_nonneg`:
  strict positivity preservation $\mathbf{z}_k \in \mathbb{R}_{++}^n$ for all $k \ge 1$ when
  $\theta_k \in [0, 1)$ (Proposition `\ref{lemma2}`) and one-step positivity recovery when
  $\theta_k = 1$ (Remark `\ref{re2}`).
- `rtsmraa_depth_zero_eq_tsm`: reduction of RTSMRAA with $m = 0$ to the unaccelerated tensor
  splitting method (`\eqref{sp0}`, Section 5 Remark).

## Source correspondence

- Algorithm 1 (`\label{TSMAA}`, `anderson.tex`, Section 3):
  `IsRtsmraaTrajectory`, `exists_isRtsmraaTrajectory_linearEquiv`, `exists_isRtsmraaTrajectory`.
- Remark `\label{re}` (`anderson.tex`, Section 3):
  `isAffineWeight_minimizer_iff_diffMinimizer`, `rtsmraa_unconstrained_step_eq`.
- Proposition `\label{lemma2}` (`anderson.tex`, Section 4):
  `IsRtsmraaTrajectory.mem_posOrthant`.
- Remark `\label{re2}` (`anderson.tex`, Section 4):
  `IsRtsmraaTrajectory.next_mem_posOrthant_of_nonneg`.
- Section 5 Remark (`anderson.tex`, Section 5):
  `rtsmraa_depth_zero_eq_tsm`.
-/

@[expose] public section

namespace Papers.arxiv_2211_10857

open scoped BigOperators Matrix
open Hypermatrix

/-! ### 1. Algorithm 1 (RTSMRAA) trajectory definition and constructive existence -/

section AlgorithmDef

/-- Sliding residual window $(f_{k - m_k}, \dots, f_k)$ of length $m_k + 1$ with
$m_k = \min(m, k)$ ordered from oldest iterate $k - m_k$ to current iterate $k$, matching
$Q_k = (f_{k - m_k}, \dots, f_k)$ in Step 6 of Algorithm 1. -/
noncomputable def rtsmraaResWindow {ord n : ℕ} (E F : Hypermatrix (ord + 2) (Fin n) ℝ)
    (b : Fin n → ℝ) (z : ℕ → Fin n → ℝ) (m k : ℕ) :
    Fin (min m k + 1) → Fin n → ℝ :=
  fun i ↦ tsmResidual E F b (z (k - min m k + i.1))

/-- Definitional unfolding of `rtsmraaResWindow`. -/
lemma rtsmraaResWindow_def {ord n : ℕ} (E F : Hypermatrix (ord + 2) (Fin n) ℝ)
    (b : Fin n → ℝ) (z : ℕ → Fin n → ℝ) (m k : ℕ) :
    rtsmraaResWindow E F b z m k =
      fun i ↦ tsmResidual E F b (z (k - min m k + i.1)) :=
  rfl

/-- Coordinate evaluation of `rtsmraaResWindow`. -/
@[simp, grind =]
lemma rtsmraaResWindow_apply {ord n : ℕ} (E F : Hypermatrix (ord + 2) (Fin n) ℝ)
    (b : Fin n → ℝ) (z : ℕ → Fin n → ℝ) (m k : ℕ) (i : Fin (min m k + 1)) :
    rtsmraaResWindow E F b z m k i = tsmResidual E F b (z (k - min m k + i.1)) :=
  rfl

/-- Sliding fixed-point image window $(g_{\mathcal{E}}(\mathbf{z}_{k - m_k}), \dots,
g_{\mathcal{E}}(\mathbf{z}_k))$ of length $m_k + 1$ matching Step 8 of Algorithm 1. -/
noncomputable def rtsmraaStepWindow {ord n : ℕ} (E F : Hypermatrix (ord + 2) (Fin n) ℝ)
    (b : Fin n → ℝ) (z : ℕ → Fin n → ℝ) (m k : ℕ) :
    Fin (min m k + 1) → Fin n → ℝ :=
  fun i ↦ tsmStep E F b (z (k - min m k + i.1))

/-- Definitional unfolding of `rtsmraaStepWindow`. -/
lemma rtsmraaStepWindow_def {ord n : ℕ} (E F : Hypermatrix (ord + 2) (Fin n) ℝ)
    (b : Fin n → ℝ) (z : ℕ → Fin n → ℝ) (m k : ℕ) :
    rtsmraaStepWindow E F b z m k =
      fun i ↦ tsmStep E F b (z (k - min m k + i.1)) :=
  rfl

/-- Coordinate evaluation of `rtsmraaStepWindow`. -/
@[simp, grind =]
lemma rtsmraaStepWindow_apply {ord n : ℕ} (E F : Hypermatrix (ord + 2) (Fin n) ℝ)
    (b : Fin n → ℝ) (z : ℕ → Fin n → ℝ) (m k : ℕ) (i : Fin (min m k + 1)) :
    rtsmraaStepWindow E F b z m k i = tsmStep E F b (z (k - min m k + i.1)) :=
  rfl

/-- Trajectory predicate for **Algorithm 1 (RTSMRAA)** (`\label{TSMAA}`):
given splitting $\mathcal{A} = \mathcal{E} - \mathcal{F}$, positive right-hand side $\mathbf{b}$,
ambient norm `normFn` used in the least-squares subproblem `\eqref{sq2}`, memory depth $m$,
safeguarding threshold $\kappa_\alpha$, and relaxation parameters $\theta_k \in [0, 1]$, sequences
$(\mathbf{z}_k, \boldsymbol{\mu}_k, \mathbf{y}_k, \boldsymbol{\alpha}^{(k)})$ form an RTSMRAA
trajectory if:
- Initialization (Step 2): $\mathbf{z}_1 = \boldsymbol{\mu}_1 = \mathbf{y}_1 =
  g_{\mathcal{E}}(\mathbf{z}_0)$;
- Step 5: $\boldsymbol{\mu}_{k+1} = g_{\mathcal{E}}(\mathbf{z}_k)$;
- Step 7 (`\eqref{sq2}`): $\boldsymbol{\alpha}^{(k)}$ minimizes `normFn (Q_k α)` subject to
  $\sum_{i=0}^{m_k} \alpha_i = 1$ where $m_k = \min(m, k)$;
- Step 8: $\mathbf{y}_{k+1} = \sum_{i=0}^{m_k} \alpha_i^{(k)}
  g_{\mathcal{E}}(\mathbf{z}_{k - m_k + i})$;
- Steps 9–13: if $\mathbf{y}_{k+1} \ge 0$ entrywise and
  $\sum_{i=0}^{m_k} |\alpha_i^{(k)}| \le \kappa_\alpha$, then
  $\mathbf{z}_{k+1} = \theta_k \mathbf{y}_{k+1} + (1 - \theta_k)\boldsymbol{\mu}_{k+1}$;
  otherwise $\mathbf{z}_{k+1} = \boldsymbol{\mu}_{k+1}$. -/
def IsRtsmraaTrajectory {ord n : ℕ} (E F : Hypermatrix (ord + 2) (Fin n) ℝ)
    (b : Fin n → ℝ) (normFn : (Fin n → ℝ) → ℝ) (m : ℕ) (κ_α : ℝ)
    (θ : ℕ → ℝ) (z μ y : ℕ → Fin n → ℝ)
    (α : (k : ℕ) → Fin (min m k + 1) → ℝ) : Prop :=
  z 1 = tsmStep E F b (z 0) ∧
  μ 1 = z 1 ∧
  y 1 = z 1 ∧
  ∀ k : ℕ, 1 ≤ k →
    μ (k + 1) = tsmStep E F b (z k) ∧
    IsAffineWeight (α k) ∧
    (∀ α' : Fin (min m k + 1) → ℝ, IsAffineWeight α' →
      normFn (affineComb (rtsmraaResWindow E F b z m k) (α k)) ≤
        normFn (affineComb (rtsmraaResWindow E F b z m k) α')) ∧
    y (k + 1) = affineComb (rtsmraaStepWindow E F b z m k) (α k) ∧
    ((∀ j : Fin n, 0 ≤ y (k + 1) j) ∧ (∑ i : Fin (min m k + 1), |α k i|) ≤ κ_α →
      z (k + 1) = θ k • y (k + 1) + (1 - θ k) • μ (k + 1)) ∧
    (¬ ((∀ j : Fin n, 0 ≤ y (k + 1) j) ∧ (∑ i : Fin (min m k + 1), |α k i|) ≤ κ_α) →
      z (k + 1) = μ (k + 1))

/-- Every optimal weight $\boldsymbol{\alpha}^{(k)}$ in Step 7 of Algorithm 1 satisfies
$\|Q_k \boldsymbol{\alpha}^{(k)}\| \le \|f_{\mathcal{E}}(\mathbf{z}_k)\|$ because the unit
weight $e_{m_k} = (0, \dots, 0, 1)^T$ is feasible and $Q_k e_{m_k} = f_k$. -/
theorem IsRtsmraaTrajectory.norm_affineComb_res_le {ord n : ℕ}
    {E F : Hypermatrix (ord + 2) (Fin n) ℝ} {b : Fin n → ℝ}
    {normFn : (Fin n → ℝ) → ℝ} {m : ℕ} {κ_α : ℝ} {θ : ℕ → ℝ}
    {z μ y : ℕ → Fin n → ℝ} {α : (k : ℕ) → Fin (min m k + 1) → ℝ}
    (htraj : IsRtsmraaTrajectory E F b normFn m κ_α θ z μ y α) {k : ℕ} (hk : 1 ≤ k) :
    normFn (affineComb (rtsmraaResWindow E F b z m k) (α k)) ≤
      normFn (tsmResidual E F b (z k)) := by
  have hmin := (htraj.2.2.2 k hk).2.2.1 (Pi.single (Fin.last (min m k)) (1 : ℝ))
    (isAffineWeight_single (Fin.last (min m k)))
  have hlast : affineComb (rtsmraaResWindow E F b z m k)
      (Pi.single (Fin.last (min m k)) (1 : ℝ)) = tsmResidual E F b (z k) := by
    rw [affineComb_single, rtsmraaResWindow, Fin.val_last]
    congr 2
    exact Nat.sub_add_cancel (min_le_right m k)
  rwa [hlast] at hmin

/-- In any finite-dimensional real normed space, the affine-constrained minimization problem
$\min_{\sum_{i=0}^d \alpha_i = 1} \|\sum_{i=0}^d \alpha_i w_i\|$ attains its minimum. -/
theorem exists_affineWeight_min_norm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (d : ℕ) (w : Fin (d + 1) → V) :
    ∃ α : Fin (d + 1) → ℝ, IsAffineWeight α ∧
      ∀ α' : Fin (d + 1) → ℝ, IsAffineWeight α' →
        ‖affineComb w α‖ ≤ ‖affineComb w α'‖ := by
  let L : (Fin d → ℝ) →ₗ[ℝ] V :=
    ∑ i : Fin d, (LinearMap.proj i).smulRight (w 0 - w i.succ)
  let S : Set V := Set.range (fun γ : Fin d → ℝ ↦ w 0 - L γ)
  have hS_closed : IsClosed S := by
    have hrange_closed : IsClosed (LinearMap.range L : Set V) :=
      Submodule.isClosed_of_finiteDimensional (LinearMap.range L)
    have hshift : S = (fun v ↦ w 0 - v) '' (LinearMap.range L : Set V) := by
      ext v
      simp only [S, Set.mem_range, Set.mem_image, SetLike.mem_coe, LinearMap.mem_range]
      constructor
      · rintro ⟨γ, rfl⟩; exact ⟨L γ, ⟨γ, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨γ, rfl⟩, rfl⟩; exact ⟨γ, rfl⟩
    rw [hshift]
    exact (Homeomorph.subLeft (w 0)).isClosed_image.mpr hrange_closed
  let B : Set V := Metric.closedBall (0 : V) ‖w 0‖ ∩ S
  have hB_compact : IsCompact B := (isCompact_closedBall (0 : V) ‖w 0‖).inter_right hS_closed
  have hw0_mem_S : w 0 ∈ S := ⟨0, by simp⟩
  have hB_ne : B.Nonempty := ⟨w 0, ⟨by simp [dist_zero_right], hw0_mem_S⟩⟩
  obtain ⟨vStar, ⟨_, hvStar_S⟩, hvStar_min⟩ :=
    hB_compact.exists_isMinOn hB_ne continuous_norm.continuousOn
  obtain ⟨γStar, rfl⟩ := hvStar_S
  refine ⟨(affineWeightEquiv d).symm γStar, ((affineWeightEquiv d).symm γStar).2, ?_⟩
  intro α' hα'
  let γ' : Fin d → ℝ := affineWeightEquiv d ⟨α', hα'⟩
  have hcomb_star : affineComb w ((affineWeightEquiv d).symm γStar) = w 0 - L γStar := by
    rw [affineComb_symm_affineWeightEquiv]
    simp [L, LinearMap.sum_apply, LinearMap.smulRight_apply]
  have hcomb_prime : affineComb w α' = w 0 - L γ' := by
    have heq : (affineWeightEquiv d).symm γ' = ⟨α', hα'⟩ :=
      (affineWeightEquiv d).symm_apply_apply ⟨α', hα'⟩
    have hval : ((affineWeightEquiv d).symm γ' : Fin (d + 1) → ℝ) = α' := congrArg Subtype.val heq
    rw [← hval, affineComb_symm_affineWeightEquiv]
    simp [L, LinearMap.sum_apply, LinearMap.smulRight_apply]
  rw [hcomb_star, hcomb_prime]
  by_cases hle : ‖w 0 - L γ'‖ ≤ ‖w 0‖
  · exact hvStar_min ⟨by simpa [dist_zero_right] using hle, ⟨γ', rfl⟩⟩
  · push Not at hle
    exact le_trans (hvStar_min ⟨by simp [dist_zero_right], hw0_mem_S⟩) hle.le

/-- Existence of an affine-constrained minimizer under any norm of the form `v ↦ ‖e v‖`
induced by a linear equivalence `e : V ≃ₗ[ℝ] W` into a finite-dimensional real normed space
(covering Euclidean $\ell_2$, sup norm $\ell_\infty$, and `weightedInfNorm`). -/
theorem exists_affineWeight_min_linearEquiv {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (e : V ≃ₗ[ℝ] W) (d : ℕ) (w : Fin (d + 1) → V) :
    ∃ α : Fin (d + 1) → ℝ, IsAffineWeight α ∧
      ∀ α' : Fin (d + 1) → ℝ, IsAffineWeight α' →
        ‖e (affineComb w α)‖ ≤ ‖e (affineComb w α')‖ := by
  obtain ⟨α, hα, hmin⟩ := exists_affineWeight_min_norm d (fun i ↦ e (w i))
  refine ⟨α, hα, fun α' hα' ↦ ?_⟩
  have hmap : ∀ β : Fin (d + 1) → ℝ, affineComb (fun i ↦ e (w i)) β = e (affineComb w β) :=
    fun β ↦ by simp [affineComb_def, map_sum, map_smul]
  simpa [hmap] using hmin α' hα'

private noncomputable def rtsmraaStepState {ord n : ℕ} {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (e : (Fin n → ℝ) ≃ₗ[ℝ] W) (E F : Hypermatrix (ord + 2) (Fin n) ℝ)
    (b : Fin n → ℝ) (m : ℕ) (κ_α : ℝ) (θ : ℕ → ℝ) (k : ℕ)
    (hist : Fin (k + 1) → Fin n → ℝ) :
    (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) × (Fin (min m k + 1) → ℝ) :=
  let W_res : Fin (min m k + 1) → Fin n → ℝ :=
    fun i ↦ tsmResidual E F b (hist ⟨k - min m k + i.1, by omega⟩)
  let W_step : Fin (min m k + 1) → Fin n → ℝ :=
    fun i ↦ tsmStep E F b (hist ⟨k - min m k + i.1, by omega⟩)
  let α_k := (exists_affineWeight_min_linearEquiv e (min m k) W_res).choose
  let μ_next := tsmStep E F b (hist ⟨k, Nat.lt_succ_self k⟩)
  let y_next := affineComb W_step α_k
  let z_next :=
    if (∀ j : Fin n, 0 ≤ y_next j) ∧ (∑ i : Fin (min m k + 1), |α_k i|) ≤ κ_α then
      θ k • y_next + (1 - θ k) • μ_next
    else μ_next
  (z_next, μ_next, y_next, α_k)

private noncomputable def rtsmraaBuildHist {ord n : ℕ} {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (e : (Fin n → ℝ) ≃ₗ[ℝ] W) (E F : Hypermatrix (ord + 2) (Fin n) ℝ)
    (b : Fin n → ℝ) (m : ℕ) (κ_α : ℝ) (θ : ℕ → ℝ) (z₀ : Fin n → ℝ) :
    (k : ℕ) → Fin (k + 1) → Fin n → ℝ
  | 0 => fun _ ↦ z₀
  | 1 => fun j ↦ if j.1 = 0 then z₀ else tsmStep E F b z₀
  | k + 2 => fun j ↦
      if h : j.1 < k + 2 then rtsmraaBuildHist e E F b m κ_α θ z₀ (k + 1) ⟨j.1, h⟩
      else (rtsmraaStepState e E F b m κ_α θ (k + 1)
        (rtsmraaBuildHist e E F b m κ_α θ z₀ (k + 1))).1

/-- **Existence of RTSMRAA trajectories for transported norms**: for any norm `v ↦ ‖e v‖`
induced by a linear equivalence `e : (Fin n → ℝ) ≃ₗ[ℝ] W` into a finite-dimensional real normed
space, any splitting $(E, F)$, right-hand side $\mathbf{b}$, depth $m$, bound $\kappa_\alpha$,
relaxation schedule $\theta$, and initial vector $\mathbf{z}_0$, there exists an RTSMRAA
trajectory starting at $\mathbf{z}_0$. -/
theorem exists_isRtsmraaTrajectory_linearEquiv {ord n : ℕ} {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (e : (Fin n → ℝ) ≃ₗ[ℝ] W) (E F : Hypermatrix (ord + 2) (Fin n) ℝ)
    (b : Fin n → ℝ) (m : ℕ) (κ_α : ℝ) (θ : ℕ → ℝ) (z₀ : Fin n → ℝ) :
    ∃ (z μ y : ℕ → Fin n → ℝ) (α : (k : ℕ) → Fin (min m k + 1) → ℝ),
      z 0 = z₀ ∧
        IsRtsmraaTrajectory E F b (fun v ↦ ‖e v‖) m κ_α θ z μ y α := by
  classical
  let buildHist := rtsmraaBuildHist e E F b m κ_α θ z₀
  have hbuild_agree : ∀ (k : ℕ) (j : Fin (k + 1)),
      buildHist k j = buildHist (j.1) ⟨j.1, Nat.lt_succ_self j.1⟩ := by
    intro k
    induction k with
    | zero =>
      intro j
      have hj : j = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp j.2)
      rw [hj]
    | succ k ih =>
      cases k with
      | zero =>
        intro j
        rcases Nat.lt_succ_iff_lt_or_eq.mp j.2 with hj0 | hj1
        · have hj : j = ⟨0, by omega⟩ := Fin.ext (Nat.lt_one_iff.mp hj0)
          rw [hj]
          rfl
        · have hj : j = ⟨1, by omega⟩ := Fin.ext hj1
          rw [hj]
      | succ k' =>
        intro j
        by_cases hlt : j.1 < k' + 2
        · have hLHS : buildHist (k' + 2) j =
              buildHist (k' + 1) ⟨j.1, hlt⟩ := by
            change (if h : j.1 < k' + 2 then
              buildHist (k' + 1) ⟨j.1, h⟩ else _) = _
            exact dite_eq_left hlt
          rw [hLHS]
          exact ih ⟨j.1, hlt⟩
        · have hjlt := j.isLt
          have hjval : j.1 = k' + 2 := by omega
          have hj : j = ⟨k' + 2, Nat.lt_succ_self (k' + 2)⟩ := Fin.ext hjval
          rw [hj]
  let z : ℕ → Fin n → ℝ := fun k ↦ buildHist k ⟨k, Nat.lt_succ_self k⟩
  let μ : ℕ → Fin n → ℝ := fun k ↦
    match k with
    | 0 => z₀
    | 1 => tsmStep E F b z₀
    | k + 2 => (rtsmraaStepState e E F b m κ_α θ (k + 1) (buildHist (k + 1))).2.1
  let y : ℕ → Fin n → ℝ := fun k ↦
    match k with
    | 0 => z₀
    | 1 => tsmStep E F b z₀
    | k + 2 => (rtsmraaStepState e E F b m κ_α θ (k + 1) (buildHist (k + 1))).2.2.1
  let α : (k : ℕ) → Fin (min m k + 1) → ℝ := fun k ↦
    (exists_affineWeight_min_linearEquiv e (min m k) (rtsmraaResWindow E F b z m k)).choose
  have hW_res_eq : ∀ k : ℕ,
      (fun i : Fin (min m k + 1) ↦
        tsmResidual E F b (buildHist k ⟨k - min m k + i.1, by omega⟩)) =
      rtsmraaResWindow E F b z m k := by
    intro k
    ext i
    simp only [rtsmraaResWindow, z, hbuild_agree k ⟨k - min m k + i.1, by omega⟩]
  have hW_step_eq : ∀ k : ℕ,
      (fun i : Fin (min m k + 1) ↦
        tsmStep E F b (buildHist k ⟨k - min m k + i.1, by omega⟩)) =
      rtsmraaStepWindow E F b z m k := by
    intro k
    ext i
    simp only [rtsmraaStepWindow, z, hbuild_agree k ⟨k - min m k + i.1, by omega⟩]
  have hchoose_eq : ∀ {d : ℕ} {W₁ W₂ : Fin (d + 1) → Fin n → ℝ}, W₁ = W₂ →
      (exists_affineWeight_min_linearEquiv e d W₁).choose =
        (exists_affineWeight_min_linearEquiv e d W₂).choose := by
    rintro d W₁ W₂ rfl; rfl
  refine ⟨z, μ, y, α, rfl, rfl, rfl, rfl, ?_⟩
  intro k hk
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hz_k : buildHist (k' + 1) ⟨k' + 1, Nat.lt_succ_self _⟩ = z (k' + 1) := rfl
  have hα_spec := (exists_affineWeight_min_linearEquiv e (min m (k' + 1))
    (rtsmraaResWindow E F b z m (k' + 1))).choose_spec
  have hα_choose :
      (exists_affineWeight_min_linearEquiv e (min m (k' + 1))
        (fun i : Fin (min m (k' + 1) + 1) ↦
          tsmResidual E F b
            (buildHist (k' + 1) ⟨k' + 1 - min m (k' + 1) + i.1, by omega⟩))).choose =
        α (k' + 1) :=
    hchoose_eq (hW_res_eq (k' + 1))
  have hμ_eq : tsmStep E F b (z (k' + 1)) = μ (k' + 2) := by
    dsimp only [μ, rtsmraaStepState]
  have hy_eq : affineComb (rtsmraaStepWindow E F b z m (k' + 1)) (α (k' + 1)) = y (k' + 2) := by
    dsimp only [y, rtsmraaStepState]
    rw [hchoose_eq (hW_res_eq (k' + 1)), hW_step_eq (k' + 1)]
  have hz_succ_eq : z (k' + 2) =
      if (∀ j : Fin n, 0 ≤ y (k' + 2) j) ∧
          (∑ i : Fin (min m (k' + 1) + 1), |α (k' + 1) i|) ≤ κ_α then
        θ (k' + 1) • y (k' + 2) + (1 - θ (k' + 1)) • μ (k' + 2)
      else μ (k' + 2) := by
    have hz_succ : z (k' + 2) =
        (rtsmraaStepState e E F b m κ_α θ (k' + 1) (buildHist (k' + 1))).1 := by
      dsimp only [z, buildHist, rtsmraaBuildHist]
      exact dite_eq_right (by omega)
    rw [hz_succ]
    dsimp only [rtsmraaStepState]
    rw [hα_choose, hW_step_eq (k' + 1)]
    change (if (∀ j : Fin n, 0 ≤ affineComb (rtsmraaStepWindow E F b z m (k' + 1))
          (α (k' + 1)) j) ∧
          (∑ i : Fin (min m (k' + 1) + 1), |α (k' + 1) i|) ≤ κ_α then
        θ (k' + 1) • affineComb (rtsmraaStepWindow E F b z m (k' + 1)) (α (k' + 1)) +
          (1 - θ (k' + 1)) • tsmStep E F b (buildHist (k' + 1) ⟨k' + 1, Nat.lt_succ_self _⟩)
      else tsmStep E F b (buildHist (k' + 1) ⟨k' + 1, Nat.lt_succ_self _⟩)) = _
    rw [hz_k, hy_eq, hμ_eq]
  refine ⟨hμ_eq.symm, hα_spec.1, hα_spec.2, hy_eq.symm, ?_, ?_⟩
  · intro hcond
    rw [hz_succ_eq]
    exact ite_eq_left hcond
  · intro hcond
    rw [hz_succ_eq]
    exact ite_eq_right hcond

/-- **Existence of RTSMRAA trajectories**: specialization of
`exists_isRtsmraaTrajectory_linearEquiv` to the standard norm `v ↦ ‖v‖` on $\mathbb{R}^n$. -/
theorem exists_isRtsmraaTrajectory {ord n : ℕ} (E F : Hypermatrix (ord + 2) (Fin n) ℝ)
    (b : Fin n → ℝ) (m : ℕ) (κ_α : ℝ) (θ : ℕ → ℝ) (z₀ : Fin n → ℝ) :
    ∃ (z μ y : ℕ → Fin n → ℝ) (α : (k : ℕ) → Fin (min m k + 1) → ℝ),
      z 0 = z₀ ∧ IsRtsmraaTrajectory E F b (fun v ↦ ‖v‖) m κ_α θ z μ y α :=
  exists_isRtsmraaTrajectory_linearEquiv (LinearEquiv.refl ℝ (Fin n → ℝ)) E F b m κ_α θ z₀

end AlgorithmDef

/-! ### 2. Remark `\ref{re}`: Unconstrained difference-form least squares -/

section UnconstrainedEquivalence

/-- **Remark `\ref{re}` (Unconstrained equivalence `\eqref{sq2}` $\leftrightarrow$ `\eqref{sq}`)**:
for an arbitrary objective `normFn : E → ℝ` and window $w : \mathrm{Fin}(d + 1) \to E$, a vector
$\boldsymbol{\zeta} \in \mathbb{R}^d$ solves the unconstrained square problem `\eqref{sq}` if and
only if $\boldsymbol{\alpha} = \mathrm{andersonDiffToWeight}\,\boldsymbol{\zeta}$ solves the
unit-sum constrained problem `\eqref{sq2}`. -/
theorem isAffineWeight_minimizer_iff_diffMinimizer {E : Type*} [AddCommGroup E] [Module ℝ E]
    (normFn : E → ℝ) {d : ℕ} (w : Fin (d + 1) → E) (ζ : Fin d → ℝ) :
    (∀ ζ' : Fin d → ℝ,
      normFn (w (Fin.last d) - ∑ j : Fin d, ζ j • (w j.succ - w j.castSucc)) ≤
        normFn (w (Fin.last d) - ∑ j : Fin d, ζ' j • (w j.succ - w j.castSucc))) ↔
    ∀ α' : Fin (d + 1) → ℝ, IsAffineWeight α' →
      normFn (affineComb w (andersonDiffToWeight ζ)) ≤ normFn (affineComb w α') := by
  constructor
  · intro hmin α' hα'
    have hα'_eq : α' = andersonDiffToWeight (andersonWeightToDiff α') :=
      (andersonDiffToWeight_andersonWeightToDiff hα').symm
    rw [hα'_eq, affineComb_andersonDiffToWeight, affineComb_andersonDiffToWeight]
    exact hmin (andersonWeightToDiff α')
  · intro hmin ζ'
    rw [← affineComb_andersonDiffToWeight w ζ, ← affineComb_andersonDiffToWeight w ζ']
    exact hmin (andersonDiffToWeight ζ') (isAffineWeight_andersonDiffToWeight ζ')

/-- **Remark `\ref{re}` (`\eqref{sq}` and `\eqref{upaa}`)**: along any RTSMRAA trajectory, at
every iteration $k \ge 1$, the prefix-sum difference vector
$\boldsymbol{\zeta}^{(k)} = \mathrm{andersonWeightToDiff}(\boldsymbol{\alpha}^{(k)}) \in
\mathbb{R}^{m_k}$ satisfies $\boldsymbol{\alpha}^{(k)} =
\mathrm{andersonDiffToWeight}\,\boldsymbol{\zeta}^{(k)}$, solves the unconstrained least-squares
problem `\eqref{sq}` ($f_k - F_k \boldsymbol{\zeta}^{(k)}$), and expresses the Step 8 candidate
via `\eqref{upaa}`:
$$\mathbf{y}_{k+1} = \boldsymbol{\mu}_{k+1} - G_k \boldsymbol{\zeta}^{(k)} =
\mathrm{andersonDiffStep}(g_{\mathcal{E}}, (\mathbf{z}_{k-m_k}, \dots, \mathbf{z}_k),
\boldsymbol{\zeta}^{(k)}).$$ -/
theorem rtsmraa_unconstrained_step_eq {ord n : ℕ}
    {E F : Hypermatrix (ord + 2) (Fin n) ℝ} {b : Fin n → ℝ}
    {normFn : (Fin n → ℝ) → ℝ} {m : ℕ} {κ_α : ℝ} {θ : ℕ → ℝ}
    {z μ y : ℕ → Fin n → ℝ} {α : (k : ℕ) → Fin (min m k + 1) → ℝ}
    (htraj : IsRtsmraaTrajectory E F b normFn m κ_α θ z μ y α) {k : ℕ} (hk : 1 ≤ k) :
    let ζ : Fin (min m k) → ℝ := andersonWeightToDiff (α k)
    α k = andersonDiffToWeight ζ ∧
    (∀ ζ' : Fin (min m k) → ℝ,
      normFn (tsmResidual E F b (z k) -
        ∑ j : Fin (min m k),
          ζ j • (rtsmraaResWindow E F b z m k j.succ -
            rtsmraaResWindow E F b z m k j.castSucc)) ≤
      normFn (tsmResidual E F b (z k) -
        ∑ j : Fin (min m k),
          ζ' j • (rtsmraaResWindow E F b z m k j.succ -
            rtsmraaResWindow E F b z m k j.castSucc))) ∧
    y (k + 1) = μ (k + 1) -
      ∑ j : Fin (min m k),
        ζ j • (rtsmraaStepWindow E F b z m k j.succ -
          rtsmraaStepWindow E F b z m k j.castSucc) ∧
    y (k + 1) =
      andersonDiffStep (tsmStep E F b) (fun i ↦ z (k - min m k + i.1)) ζ := by
  have hstep := htraj.2.2.2 k hk
  have hα_eq : α k = andersonDiffToWeight (andersonWeightToDiff (α k)) :=
    (andersonDiffToWeight_andersonWeightToDiff hstep.2.1).symm
  have hres_last : rtsmraaResWindow E F b z m k (Fin.last (min m k)) = tsmResidual E F b (z k) := by
    simp only [rtsmraaResWindow, Fin.val_last]
    congr 2
    exact Nat.sub_add_cancel (min_le_right m k)
  have hstep_last : rtsmraaStepWindow E F b z m k (Fin.last (min m k)) = μ (k + 1) := by
    rw [hstep.1]
    simp only [rtsmraaStepWindow, Fin.val_last]
    congr 2
    exact Nat.sub_add_cancel (min_le_right m k)
  refine ⟨hα_eq, ?_, ?_, ?_⟩
  · have hmin := (isAffineWeight_minimizer_iff_diffMinimizer normFn
      (rtsmraaResWindow E F b z m k) (andersonWeightToDiff (α k))).mpr ?_
    · simpa only [hres_last] using hmin
    · simpa only [← hα_eq] using hstep.2.2.1
  · rw [hstep.2.2.2.1]
    conv_lhs => rw [hα_eq, affineComb_andersonDiffToWeight]
    rw [hstep_last]
  · conv_lhs => rw [hstep.2.2.2.1, hα_eq, affineComb_def]
    rw [andersonDiffStep_eq_sum_smul]
    rfl

end UnconstrainedEquivalence

/-! ### 3. Proposition `\ref{lemma2}` and Remark `\ref{re2}`: Nonnegativity preservation -/

section NonnegativityPreservation

/-- **Remark `\ref{re2}`**: If $\mathbf{z}_k \in \mathbb{R}_+^n$ (for instance when
$\theta_k = 1$ at step $k$ so $\mathbf{z}_k = \mathbf{y}_k \ge 0$), then the next Picard step
$\boldsymbol{\mu}_{k+1} = g_{\mathcal{E}}(\mathbf{z}_k)$ lies in $\mathbb{R}_{++}^n$, and if
$\theta_{k+1} \in [0, 1)$, then $\mathbf{z}_{k+1} \in \mathbb{R}_{++}^n$. -/
theorem IsRtsmraaTrajectory.next_mem_posOrthant_of_nonneg {ord n : ℕ}
    {A E F : Hypermatrix (ord + 2) (Fin n) ℝ} (hsplit : IsWeakRegularSplitting A E F)
    {b : Fin n → ℝ} (hb : b ∈ posOrthant (Fin n))
    {normFn : (Fin n → ℝ) → ℝ} {m : ℕ} {κ_α : ℝ} {θ : ℕ → ℝ}
    {z μ y : ℕ → Fin n → ℝ} {α : (k : ℕ) → Fin (min m k + 1) → ℝ}
    (htraj : IsRtsmraaTrajectory E F b normFn m κ_α θ z μ y α)
    {k : ℕ} (hk : 1 ≤ k) (hzk_nn : z k ∈ nonnegOrthant (Fin n))
    (hθ_nn : 0 ≤ θ k) (hθ_lt : θ k < 1) :
    μ (k + 1) ∈ posOrthant (Fin n) ∧ z (k + 1) ∈ posOrthant (Fin n) := by
  have hstep := htraj.2.2.2 k hk
  have hμ_pos : μ (k + 1) ∈ posOrthant (Fin n) := by
    rw [hstep.1]
    exact tsmStep_mem_posOrthant hsplit hb hzk_nn
  refine ⟨hμ_pos, ?_⟩
  by_cases hcond : (∀ j : Fin n, 0 ≤ y (k + 1) j) ∧ (∑ i : Fin (min m k + 1), |α k i|) ≤ κ_α
  · rw [hstep.2.2.2.2.1 hcond]
    intro j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_pos_of_nonneg_of_pos (mul_nonneg hθ_nn (hcond.1 j))
      (mul_pos (sub_pos.mpr hθ_lt) (hμ_pos j))
  · rw [hstep.2.2.2.2.2 hcond]
    exact hμ_pos

/-- **Proposition `\ref{lemma2}`**: Under the assumptions of Lemma `\ref{lemma0}`, for any
initial vector $\mathbf{z}_0 \in \mathbb{R}_{++}^n$ (in particular with
$\mathbf{0} < \mathcal{A}\mathbf{z}_0^{l-1} \le \mathbf{b}$), if $\theta_k \in [0, 1)$ for all
$k \ge 1$ in Step 10 of RTSMRAA, then $\mathbf{z}_k \in \mathbb{R}_{++}^n$ and
$\boldsymbol{\mu}_k \in \mathbb{R}_{++}^n$ for all $k \ge 1$. -/
theorem IsRtsmraaTrajectory.mem_posOrthant {ord n : ℕ}
    {A E F : Hypermatrix (ord + 2) (Fin n) ℝ} (hsplit : IsWeakRegularSplitting A E F)
    {b : Fin n → ℝ} (hb : b ∈ posOrthant (Fin n))
    {normFn : (Fin n → ℝ) → ℝ} {m : ℕ} {κ_α : ℝ} {θ : ℕ → ℝ}
    {z μ y : ℕ → Fin n → ℝ} {α : (k : ℕ) → Fin (min m k + 1) → ℝ}
    (htraj : IsRtsmraaTrajectory E F b normFn m κ_α θ z μ y α)
    (hz₀_pos : z 0 ∈ posOrthant (Fin n))
    (hθ : ∀ k : ℕ, 1 ≤ k → 0 ≤ θ k ∧ θ k < 1) :
    ∀ k : ℕ, 1 ≤ k → z k ∈ posOrthant (Fin n) ∧ μ k ∈ posOrthant (Fin n) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    have hz₁_pos : z 1 ∈ posOrthant (Fin n) := by
      rw [htraj.1]
      exact tsmStep_mem_posOrthant hsplit hb (fun j ↦ (hz₀_pos j).le)
    exact ⟨hz₁_pos, by rwa [htraj.2.1]⟩
  | succ k hk ih =>
    have hnext := htraj.next_mem_posOrthant_of_nonneg hsplit hb hk
      (fun j ↦ (ih.1 j).le) (hθ k hk).1 (hθ k hk).2
    exact ⟨hnext.2, hnext.1⟩

/-- **Section 5 Remark ($m = 0$)**: When memory depth $m = 0$, every RTSMRAA trajectory reduces
identically to the unaccelerated tensor splitting method
$\mathbf{z}_k = g_{\mathcal{E}}^{[k]}(\mathbf{z}_0)$ for all $k \ge 1$. -/
theorem rtsmraa_depth_zero_eq_tsm {ord n : ℕ}
    {E F : Hypermatrix (ord + 2) (Fin n) ℝ} {b : Fin n → ℝ}
    {normFn : (Fin n → ℝ) → ℝ} {κ_α : ℝ} {θ : ℕ → ℝ}
    {z μ y : ℕ → Fin n → ℝ} {α : (k : ℕ) → Fin (min 0 k + 1) → ℝ}
    (htraj : IsRtsmraaTrajectory E F b normFn 0 κ_α θ z μ y α) :
    ∀ k : ℕ, 1 ≤ k → z k = (tsmStep E F b)^[k] (z 0) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    simpa using htraj.1
  | succ k hk ih =>
    have hstep := htraj.2.2.2 k hk
    have hα0 : α k ⟨0, by omega⟩ = 1 := by
      have hsum := hstep.2.1
      rw [isAffineWeight_iff] at hsum
      have hsingle : (∑ j : Fin (min 0 k + 1), α k j) = α k ⟨0, by omega⟩ :=
        Finset.sum_eq_single ⟨0, by omega⟩
          (fun j _ hj ↦ absurd (Fin.ext (by omega)) hj)
          (fun hmem ↦ absurd (Finset.mem_univ _) hmem)
      linarith
    have hy_eq_μ : y (k + 1) = μ (k + 1) := by
      rw [hstep.2.2.2.1, hstep.1, affineComb_def]
      have hsingle : (∑ i : Fin (min 0 k + 1), α k i • rtsmraaStepWindow E F b z 0 k i) =
          α k ⟨0, by omega⟩ • rtsmraaStepWindow E F b z 0 k ⟨0, by omega⟩ :=
        Finset.sum_eq_single ⟨0, by omega⟩
          (fun j _ hj ↦ absurd (Fin.ext (by omega)) hj)
          (fun hmem ↦ absurd (Finset.mem_univ _) hmem)
      rw [hsingle, hα0, one_smul, rtsmraaStepWindow]
      congr 2
    have hz_succ : z (k + 1) = μ (k + 1) := by
      by_cases hcond : (∀ j : Fin n, 0 ≤ y (k + 1) j) ∧ (∑ i : Fin (min 0 k + 1), |α k i|) ≤ κ_α
      · rw [hstep.2.2.2.2.1 hcond, hy_eq_μ]
        ext j
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      · exact hstep.2.2.2.2.2 hcond
    rw [hz_succ, hstep.1, ih, Function.iterate_succ_apply']

end NonnegativityPreservation

end Papers.arxiv_2211_10857
