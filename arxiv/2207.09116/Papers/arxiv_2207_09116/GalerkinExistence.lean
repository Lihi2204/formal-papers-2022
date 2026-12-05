module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huimin Yu, Xiaomin Zhang, Jiawei Sun,
   "Time-periodic solution to nonhomogeneous isentropic compressible Euler equations with
   time-periodic boundary conditions", arXiv:2207.09116, https://arxiv.org/abs/2207.09116.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2207_09116.ClassicalSystems
public import Papers.arxiv_2207_09116.GalerkinODE

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Spatial Existence of Time-Periodic Perturbation Solutions via Spectral Galerkin Limit

Passes to the limit $N \to \infty$ in the finite-dimensional Galerkin ODE approximations of
`(4.1)` / `(4.3)` on `ℝ × [0, L]`, establishing existence of $P$-periodic $C^1$ classical
perturbation solutions anchored at any spatial slice $x_0 \in [0, L]$ with $H^2(0, P)$ Grönwall
energy control and uniform supersonic characteristic bounds (`arXiv:2207.09116v1`).

## Main declarations

- `Papers.arxiv_2207_09116.exists_periodic_perturbation_from_slice`: given any spatial anchor
  $x_0 \in [0, L]$ and small real-valued $H^2(0, P)$ data $(a_{0,1}, a_{0,2})$, constructs curves
  $u_1, u_2 : \mathbb{R} \to H^2(0, P)$ and a $P$-periodic $C^1$ classical solution $m$ of
  `SatisfiesPerturbationPDEOn` on `fullStripDomain L` with $m(\cdot, x_0) = (a_{0,1}, a_{0,2})$ and
  $H^2$ energy estimate `(4.20)`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2207_09116

open Complex CompressibleEuler Filter MeasureTheory Set TauCeti
open scoped ContDiff Real Topology

section GalerkinPassageToLimit

private lemma l2_limit_of_galerkin_cauchy {L C_L2 : ℝ}
    {uN : ℕ → ℝ → CircleSobolev 0 ℂ}
    (hcauchy : ∀ N M, N ≤ M → ∀ x ∈ Icc 0 L,
      ‖uN M x - uN N x‖ ^ 2 ≤ C_L2 * (1 + (N : ℝ)) ^ (-2 : ℝ)) :
    ∃ u : ℝ → CircleSobolev 0 ℂ,
      (∀ x ∈ Icc 0 L, Tendsto (fun N ↦ uN N x) atTop (𝓝 (u x))) ∧
      (∀ N, ∀ x ∈ Icc 0 L, ‖u x - uN N x‖ ^ 2 ≤ C_L2 * (1 + (N : ℝ)) ^ (-2 : ℝ)) := by
  have hrate : Tendsto (fun N : ℕ ↦ C_L2 * (1 + (N : ℝ)) ^ (-2 : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ ↦ 1 + (N : ℝ)) atTop atTop :=
      tendsto_atTop_add_const_left atTop 1 tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun N : ℕ ↦ (1 + (N : ℝ)) ^ (-2 : ℝ)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).comp h1
    simpa using h2.const_mul C_L2
  have hex : ∀ x : ℝ, ∃ y : CircleSobolev 0 ℂ,
      x ∈ Icc 0 L → Tendsto (fun N ↦ uN N x) atTop (𝓝 y) := by
    intro x
    by_cases hx : x ∈ Icc 0 L
    · have hcs : CauchySeq (fun N ↦ uN N x) := by
        rw [Metric.cauchySeq_iff]; intro ε hε
        obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
          (hrate.eventually (gt_mem_nhds (sq_pos_of_pos hε)))
        refine ⟨N₀, fun M hM N hN ↦ ?_⟩
        rw [dist_eq_norm]
        rcases le_total N M with hNM | hMN
        · have h1 := (hcauchy N M hNM x hx).trans_lt (hN₀ N hN)
          exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le two_ne_zero).1 h1
        · rw [norm_sub_rev]
          have h1 := (hcauchy M N hMN x hx).trans_lt (hN₀ M hM)
          exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le two_ne_zero).1 h1
      obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcs
      exact ⟨y, fun _ ↦ hy⟩
    · exact ⟨0, fun h ↦ absurd h hx⟩
  refine ⟨fun x ↦ (hex x).choose, fun x hx ↦ (hex x).choose_spec hx, fun N x hx ↦ ?_⟩
  have htend : Tendsto (fun M ↦ ‖uN M x - uN N x‖ ^ 2) atTop (𝓝 (‖(hex x).choose - uN N x‖ ^ 2)) :=
    (((hex x).choose_spec hx).sub_const (uN N x)).norm.pow 2
  refine le_of_tendsto htend ?_
  filter_upwards [eventually_ge_atTop N] with M hNM
  exact hcauchy N M hNM x hx

private lemma inclusion_trigPolyToSobolev_zero {N : ℕ} (w : trigPolySubmodule N) :
    CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) (trigPolyToSobolev 2 N w) =
      (w : CircleSobolev 0 ℂ) :=
  CircleSobolev.ext (funext fun n ↦ by simp)

private lemma uniform_c1_slice_convergence (P : ℝ) [hP : Fact (0 < P)] {L B C_L2 : ℝ}
    (hB : 0 ≤ B) (hCL2 : 0 < C_L2)
    {uN : ℕ → ℝ → CircleSobolev 2 ℂ} {u : ℝ → CircleSobolev 2 ℂ}
    (hEuN : ∀ N, ∀ x ∈ Icc 0 L, periodicH2EnergySq P (uN N x) ≤ B)
    (hEu : ∀ x ∈ Icc 0 L, periodicH2EnergySq P (u x) ≤ B)
    (hL2 : ∀ N, ∀ x ∈ Icc 0 L,
      ‖CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) (u x) -
        CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) (uN N x)‖ ^ 2 ≤
        C_L2 * (1 + (N : ℝ)) ^ (-2 : ℝ)) :
    (∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ x ∈ Icc 0 L, ∀ t : ℝ,
      |realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 2) (uN N x) t -
        realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 2) (u x) t| ≤ ε) ∧
    (∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ x ∈ Icc 0 L, ∀ t : ℝ,
      |deriv (realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 2) (uN N x)) t -
        deriv (realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 2) (u x)) t| ≤ ε) := by
  have hP0 := hP.out
  obtain ⟨c₂, _, hc₂, _, hequiv₂⟩ := exists_periodicH2EnergySq_equiv P
  let M₂ : ℝ := Real.sqrt (B / c₂)
  have hM₂ : 0 ≤ M₂ := Real.sqrt_nonneg _
  have hnorm_uN : ∀ N, ∀ x ∈ Icc 0 L, ‖uN N x‖ ≤ M₂ := fun N x hx ↦
    (pow_le_pow_iff_left₀ (norm_nonneg _) hM₂ two_ne_zero).1
      (by rw [Real.sq_sqrt (by positivity), le_div_iff₀ hc₂, mul_comm]
          exact (hequiv₂ _).1.trans (hEuN N x hx))
  have hnorm_u : ∀ x ∈ Icc 0 L, ‖u x‖ ≤ M₂ := fun x hx ↦
    (pow_le_pow_iff_left₀ (norm_nonneg _) hM₂ two_ne_zero).1
      (by rw [Real.sq_sqrt (by positivity), le_div_iff₀ hc₂, mul_comm]
          exact (hequiv₂ _).1.trans (hEu x hx))
  have hL2_norm : ∀ N, ∀ x ∈ Icc 0 L,
      ‖CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) (uN N x - u x)‖ ≤
        Real.sqrt C_L2 * (1 + (N : ℝ)) ^ (-1 : ℝ) := by
    intro N x hx
    rw [map_sub, norm_sub_rev]
    have hsq : ‖CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) (u x) -
        CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) (uN N x)‖ ^ 2 ≤
        (Real.sqrt C_L2 * (1 + (N : ℝ)) ^ (-1 : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hCL2.le, ← Real.rpow_natCast ((1 + (N : ℝ)) ^ (-1 : ℝ)) 2,
        ← Real.rpow_mul (by positivity), show (-1 : ℝ) * (2 : ℕ) = -2 by norm_num]
      exact hL2 N x hx
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq
  have h74_conv : ∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ x ∈ Icc 0 L,
      ‖CircleSobolev.inclusion (by norm_num : (7 : ℝ) / 4 ≤ 2) (uN N x - u x)‖ ≤ ε := by
    intro ε hε
    let η : ℝ := ε / (4 * (M₂ + 1))
    have hη : 0 < η := by positivity
    obtain ⟨C_η, hCη, hinterp⟩ := norm_inclusion_le_of_h0_h2 (by norm_num : (0 : ℝ) ≤ 7 / 4)
      (by norm_num : (7 : ℝ) / 4 < 2) hη
    have hrate : Tendsto (fun N : ℕ ↦ C_η * (Real.sqrt C_L2 * (1 + (N : ℝ)) ^ (-1 : ℝ)))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ ↦ 1 + (N : ℝ)) atTop atTop :=
        tendsto_atTop_add_const_left atTop 1 tendsto_natCast_atTop_atTop
      have h2 : Tendsto (fun N : ℕ ↦ (1 + (N : ℝ)) ^ (-1 : ℝ)) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop zero_lt_one).comp h1
      simpa using (h2.const_mul (Real.sqrt C_L2)).const_mul C_η
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hrate.eventually (gt_mem_nhds (half_pos hε)))
    refine ⟨N₀, fun N hN x hx ↦ ?_⟩
    have hdiff_h2 : ‖uN N x - u x‖ ≤ 2 * (M₂ + 1) := by
      linarith [norm_sub_le (uN N x) (u x), hnorm_uN N x hx, hnorm_u x hx]
    have hterm1 : η * ‖uN N x - u x‖ ≤ ε / 2 := by
      calc η * ‖uN N x - u x‖ ≤ η * (2 * (M₂ + 1)) := mul_le_mul_of_nonneg_left hdiff_h2 hη.le
        _ = ε / 2 := by
          dsimp only [η]
          rw [show (4 : ℝ) * (M₂ + 1) = 2 * (2 * (M₂ + 1)) by ring, div_mul_eq_div_div,
            div_mul_cancel₀ _ (show 2 * (M₂ + 1) ≠ 0 by positivity)]
    have hterm2 : C_η * ‖CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) (uN N x - u x)‖ ≤
        ε / 2 :=
      (mul_le_mul_of_nonneg_left (hL2_norm N x hx) hCη.le).trans (hN₀ N hN).le
    linarith [hinterp (uN N x - u x)]
  let K0 : ℝ := circleEmbedConst (7 / 4) + 1
  have hK0 : 0 < K0 := by dsimp only [K0]; linarith [circleEmbedConst_nonneg (7 / 4)]
  let K1 : ℝ := circleEmbedConst (3 / 4) * (2 * π / P) + 1
  have hK1 : 0 < K1 := by
    dsimp only [K1]; linarith [mul_nonneg (circleEmbedConst_nonneg (3 / 4))
      (show 0 ≤ 2 * π / P by positivity)]
  refine ⟨fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩
  · obtain ⟨N₀, hN₀⟩ := h74_conv (ε / K0) (div_pos hε hK0)
    refine ⟨N₀, fun N hN x hx t ↦ ?_⟩
    rw [← realToContinuousMap_sub,
      ← realToContinuousMap_inclusion P (by norm_num : (1 : ℝ) / 2 < 7 / 4)
        (by norm_num : (7 : ℝ) / 4 ≤ 2) (uN N x - u x) t]
    have hbd := abs_realToContinuousMap_le P (by norm_num : (1 : ℝ) / 2 < 7 / 4)
      (CircleSobolev.inclusion (by norm_num : (7 : ℝ) / 4 ≤ 2) (uN N x - u x)) t
    have hK0_le : circleEmbedConst (7 / 4) ≤ K0 := by dsimp only [K0]; linarith
    calc |realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 7 / 4)
          (CircleSobolev.inclusion (by norm_num : (7 : ℝ) / 4 ≤ 2) (uN N x - u x)) t|
        ≤ circleEmbedConst (7 / 4) *
            ‖CircleSobolev.inclusion (by norm_num : (7 : ℝ) / 4 ≤ 2) (uN N x - u x)‖ := hbd
      _ ≤ K0 * (ε / K0) := mul_le_mul hK0_le (hN₀ N hN x hx) (norm_nonneg _) hK0.le
      _ = ε := mul_div_cancel₀ ε hK0.ne'
  · obtain ⟨N₀, hN₀⟩ := h74_conv (ε / K1) (div_pos hε hK1)
    refine ⟨N₀, fun N hN x hx t ↦ ?_⟩
    have hdN := (hasDerivAt_realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 1)
      (by norm_num : (1 : ℝ) + 1 ≤ 2) (uN N x) t).deriv
    have hdu := (hasDerivAt_realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 1)
      (by norm_num : (1 : ℝ) + 1 ≤ 2) (u x) t).deriv
    rw [hdN, hdu, ← realToContinuousMap_sub, ← map_sub,
      ← realToContinuousMap_inclusion P (by norm_num : (1 : ℝ) / 2 < 3 / 4)
        (by norm_num : (3 : ℝ) / 4 ≤ 1)]
    have hinc_comm : CircleSobolev.inclusion (by norm_num : (3 : ℝ) / 4 ≤ 1)
        (CircleSobolev.derivative P (s := 1) (by norm_num : (1 : ℝ) + 1 ≤ 2) (uN N x - u x)) =
        CircleSobolev.derivative P (s := 3 / 4) (by norm_num : (3 : ℝ) / 4 + 1 ≤ 7 / 4)
          (CircleSobolev.inclusion (by norm_num : (7 : ℝ) / 4 ≤ 2) (uN N x - u x)) :=
      CircleSobolev.ext (funext fun n ↦ by simp)
    rw [hinc_comm]
    have hbd := abs_realToContinuousMap_le P (by norm_num : (1 : ℝ) / 2 < 3 / 4)
      (CircleSobolev.derivative P (s := 3 / 4) (by norm_num : (3 : ℝ) / 4 + 1 ≤ 7 / 4)
        (CircleSobolev.inclusion (by norm_num : (7 : ℝ) / 4 ≤ 2) (uN N x - u x))) t
    have hder_bd := CircleSobolev.norm_derivative_le P (by norm_num : (3 : ℝ) / 4 + 1 ≤ 7 / 4)
      (CircleSobolev.inclusion (by norm_num : (7 : ℝ) / 4 ≤ 2) (uN N x - u x))
    have hK1_le : circleEmbedConst (3 / 4) * (2 * π / P) ≤ K1 := by dsimp only [K1]; linarith
    calc |realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 3 / 4) _ t|
        ≤ circleEmbedConst (3 / 4) *
            ((2 * π / P) * ‖CircleSobolev.inclusion (by norm_num : (7 : ℝ) / 4 ≤ 2)
              (uN N x - u x)‖) :=
          hbd.trans (mul_le_mul_of_nonneg_left hder_bd (circleEmbedConst_nonneg (3 / 4)))
      _ = (circleEmbedConst (3 / 4) * (2 * π / P)) *
            ‖CircleSobolev.inclusion (by norm_num : (7 : ℝ) / 4 ≤ 2) (uN N x - u x)‖ := by ring
      _ ≤ K1 * (ε / K1) := mul_le_mul hK1_le (hN₀ N hN x hx) (norm_nonneg _) hK1.le
      _ = ε := mul_div_cancel₀ ε hK1.ne'

private lemma continuousOn_realToContinuousMap_slice (P : ℝ) [Fact (0 < P)] {s : ℝ}
    (hs : 1 / 2 < s) {L : ℝ} {w : ℝ → CircleSobolev s ℂ} (hw : ContinuousOn w (Icc 0 L)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ realToContinuousMap P hs (w p.2) p.1) (fullStripDomain L) := by
  rw [Metric.continuousOn_iff]; intro p₀ hp₀ ε hε
  let K : ℝ := circleEmbedConst s + 1
  have hK : 0 < K := by dsimp only [K]; linarith [circleEmbedConst_nonneg s]
  obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := Metric.continuousOn_iff.mp hw p₀.2 hp₀.2 (ε / (2 * K))
    (div_pos hε (by positivity))
  obtain ⟨δ₂, hδ₂, hδ₂_spec⟩ := Metric.continuous_iff.mp
    (continuous_realToContinuousMap P hs (w p₀.2)) p₀.1 (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun p hp hdist ↦ ?_⟩
  rw [Prod.dist_eq] at hdist
  have hd1 : dist p.1 p₀.1 < δ₂ := (le_max_left _ _).trans_lt (hdist.trans_le (min_le_right _ _))
  have hd2 : dist p.2 p₀.2 < δ₁ := (le_max_right _ _).trans_lt (hdist.trans_le (min_le_left _ _))
  have h1 : |realToContinuousMap P hs (w p.2) p.1 - realToContinuousMap P hs (w p₀.2) p.1| ≤
      ε / 2 := by
    rw [← realToContinuousMap_sub]
    have hle := abs_realToContinuousMap_le P hs (w p.2 - w p₀.2) p.1
    have hK_le : circleEmbedConst s ≤ K := by dsimp only [K]; linarith
    have hw_dist : ‖w p.2 - w p₀.2‖ ≤ ε / (2 * K) := by
      rw [← dist_eq_norm]; exact (hδ₁_spec p.2 hp.2 hd2).le
    calc |realToContinuousMap P hs (w p.2 - w p₀.2) p.1|
        ≤ circleEmbedConst s * ‖w p.2 - w p₀.2‖ := hle
      _ ≤ K * (ε / (2 * K)) := mul_le_mul hK_le hw_dist (norm_nonneg _) hK.le
      _ = ε / 2 := by field_simp [hK.ne']
  have h2 : |realToContinuousMap P hs (w p₀.2) p.1 - realToContinuousMap P hs (w p₀.2) p₀.1| <
      ε / 2 := by
    simpa [Real.dist_eq] using hδ₂_spec p.1 hd1
  rw [Real.dist_eq]
  have htri := abs_add_le
    (realToContinuousMap P hs (w p.2) p.1 - realToContinuousMap P hs (w p₀.2) p.1)
    (realToContinuousMap P hs (w p₀.2) p.1 - realToContinuousMap P hs (w p₀.2) p₀.1)
  rw [show realToContinuousMap P hs (w p.2) p.1 - realToContinuousMap P hs (w p₀.2) p₀.1 =
    (realToContinuousMap P hs (w p.2) p.1 - realToContinuousMap P hs (w p₀.2) p.1) +
    (realToContinuousMap P hs (w p₀.2) p.1 - realToContinuousMap P hs (w p₀.2) p₀.1) by ring]
  linarith

private lemma tendstoUniformlyOn_pertRhs_of_unif_c1 {L P lamMin M_f M_df : ℝ}
    [hP : Fact (0 < P)] (hlamMin : 0 < lamMin) (hMf : 0 ≤ M_f) (hMdf : 0 ≤ M_df)
    {α : ℝ → ℝ} (hα : IsAdmissibleForcing P α)
    {fN₁ fN₂ : ℕ → ℝ → ℝ → ℝ} {f₁ f₂ : ℝ → ℝ → ℝ}
    (hf_sum_bd : ∀ N, ∀ p ∈ fullStripDomain L, |fN₁ N p.2 p.1 + fN₂ N p.2 p.1| ≤ 2 * M_f)
    {lamN : ℕ → ℝ × ℝ → ℝ} {lam : ℝ × ℝ → ℝ}
    (hlamN_lb : ∀ N, ∀ p ∈ fullStripDomain L, lamMin ≤ lamN N p)
    (hlam_lb : ∀ p ∈ fullStripDomain L, lamMin ≤ lam p)
    (hlam_unif : ∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ p ∈ fullStripDomain L, |lamN N p - lam p| ≤ ε)
    (hu₁_unif : ∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ x ∈ Icc 0 L, ∀ t : ℝ,
      |fN₁ N x t - f₁ x t| ≤ ε)
    (hu₂_unif : ∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ x ∈ Icc 0 L, ∀ t : ℝ,
      |fN₂ N x t - f₂ x t| ≤ ε)
    {dfN : ℕ → ℝ × ℝ → ℝ} {df : ℝ × ℝ → ℝ}
    (hdf_bd : ∀ N, ∀ p ∈ fullStripDomain L, |dfN N p| ≤ M_df)
    (hdf_unif : ∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ p ∈ fullStripDomain L, |dfN N p - df p| ≤ ε) :
    TendstoUniformlyOn
      (fun N (p : ℝ × ℝ) ↦
        -(1 / lamN N p) * dfN N p + (α p.1 / 2) * (1 / lamN N p) * (fN₁ N p.2 p.1 + fN₂ N p.2 p.1))
      (fun p : ℝ × ℝ ↦
        -(1 / lam p) * df p + (α p.1 / 2) * (1 / lam p) * (f₁ p.2 p.1 + f₂ p.2 p.1))
      atTop (fullStripDomain L) := by
  have hP0 := hP.out
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  let M_α : ℝ := sSup ((fun t ↦ |α t|) '' Icc 0 P) + 1
  have hMα : 0 ≤ M_α := by
    dsimp only [M_α]
    linarith [Real.sSup_nonneg (s := (fun t ↦ |α t|) '' Icc 0 P) (by
      rintro _ ⟨t, _, rfl⟩; exact abs_nonneg _)]
  have hMα_bd : ∀ t : ℝ, |α t| ≤ M_α := fun t ↦ by
    obtain ⟨τ, hτ, hper⟩ := hα.periodic.exists_mem_Ico hP0 t 0
    rw [zero_add] at hτ
    rw [hper]
    have hle := le_csSup (isCompact_Icc.image hα.continuous.abs).bddAbove
      (mem_image_of_mem _ (Ico_subset_Icc_self hτ))
    dsimp only [M_α]; linarith
  let W_lam : ℝ := (1 / lamMin ^ 2) * (M_df + M_α * M_f) + 1
  have hWlam : 0 < W_lam := by dsimp only [W_lam]; positivity
  let η₂ : ℝ := ε / (4 * ((1 / lamMin) * (1 + M_α) + 1))
  have hη₂ : 0 < η₂ := by positivity
  obtain ⟨N₀, hN₀⟩ := hlam_unif (ε / (4 * W_lam)) (by positivity)
  obtain ⟨N₁, hN₁⟩ := hu₁_unif η₂ hη₂
  obtain ⟨N₂, hN₂⟩ := hu₂_unif η₂ hη₂
  obtain ⟨N₃, hN₃⟩ := hdf_unif η₂ hη₂
  filter_upwards [eventually_ge_atTop (max (max N₀ N₁) (max N₂ N₃))] with N hN p hp
  have hlam_diff : |lamN N p - lam p| ≤ ε / (4 * W_lam) :=
    hN₀ N ((le_max_left _ _).trans ((le_max_left _ _).trans hN)) p hp
  have hf1_d : |fN₁ N p.2 p.1 - f₁ p.2 p.1| ≤ η₂ :=
    hN₁ N ((le_max_right _ _).trans ((le_max_left _ _).trans hN)) p.2 hp.2 p.1
  have hf2_d : |fN₂ N p.2 p.1 - f₂ p.2 p.1| ≤ η₂ :=
    hN₂ N ((le_max_left _ _).trans ((le_max_right _ _).trans hN)) p.2 hp.2 p.1
  have hdf_d : |dfN N p - df p| ≤ η₂ :=
    hN₃ N ((le_max_right _ _).trans ((le_max_right _ _).trans hN)) p hp
  have hlamN_pos : 0 < lamN N p := lt_of_lt_of_le hlamMin (hlamN_lb N p hp)
  have hlam_pos : 0 < lam p := lt_of_lt_of_le hlamMin (hlam_lb p hp)
  have hinv_diff : |1 / lamN N p - 1 / lam p| ≤ (1 / lamMin ^ 2) * |lamN N p - lam p| := by
    rw [show 1 / lamN N p - 1 / lam p = -(lamN N p - lam p) / (lamN N p * lam p) by
      field_simp [hlamN_pos.ne', hlam_pos.ne']; ring,
      abs_div, abs_neg, abs_of_pos (mul_pos hlamN_pos hlam_pos)]
    have hprod_ge : lamMin ^ 2 ≤ lamN N p * lam p := by
      have h1 := hlamN_lb N p hp; have h2 := hlam_lb p hp; nlinarith
    rw [div_eq_mul_inv, mul_comm, one_div]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ (sq_pos_of_pos hlamMin) hprod_ge) (abs_nonneg _)
  let AN := -dfN N p + (α p.1 / 2) * (fN₁ N p.2 p.1 + fN₂ N p.2 p.1)
  let A := -df p + (α p.1 / 2) * (f₁ p.2 p.1 + f₂ p.2 p.1)
  have hAN_bd : |AN| ≤ M_df + M_α * M_f := by
    have h1 : |-dfN N p| ≤ M_df := by rw [abs_neg]; exact hdf_bd N p hp
    have h2 : |(α p.1 / 2) * (fN₁ N p.2 p.1 + fN₂ N p.2 p.1)| ≤ M_α * M_f := by
      rw [abs_mul, abs_div, abs_two]
      have ha_le : |α p.1| / 2 ≤ M_α / 2 := div_le_div_of_nonneg_right (hMα_bd p.1) two_pos.le
      calc (|α p.1| / 2) * |fN₁ N p.2 p.1 + fN₂ N p.2 p.1|
          ≤ (M_α / 2) * (2 * M_f) :=
            mul_le_mul ha_le (hf_sum_bd N p hp) (abs_nonneg _) (by positivity)
        _ = M_α * M_f := by ring
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  have hA_diff : |AN - A| ≤ (1 + M_α) * η₂ := by
    have heq : AN - A = -(dfN N p - df p) +
        (α p.1 / 2) * ((fN₁ N p.2 p.1 - f₁ p.2 p.1) + (fN₂ N p.2 p.1 - f₂ p.2 p.1)) := by
      dsimp only [AN, A]; ring
    rw [heq]
    have h1 : |-(dfN N p - df p)| ≤ η₂ := by rw [abs_neg]; exact hdf_d
    have h2 : |(α p.1 / 2) * ((fN₁ N p.2 p.1 - f₁ p.2 p.1) + (fN₂ N p.2 p.1 - f₂ p.2 p.1))| ≤
        M_α * η₂ := by
      rw [abs_mul, abs_div, abs_two]
      have ha_le : |α p.1| / 2 ≤ M_α / 2 := div_le_div_of_nonneg_right (hMα_bd p.1) two_pos.le
      have hf_le : |(fN₁ N p.2 p.1 - f₁ p.2 p.1) + (fN₂ N p.2 p.1 - f₂ p.2 p.1)| ≤ 2 * η₂ :=
        (abs_add_le _ _).trans (by linarith)
      calc (|α p.1| / 2) * |(fN₁ N p.2 p.1 - f₁ p.2 p.1) + (fN₂ N p.2 p.1 - f₂ p.2 p.1)|
          ≤ (M_α / 2) * (2 * η₂) := mul_le_mul ha_le hf_le (abs_nonneg _) (by positivity)
        _ = M_α * η₂ := by ring
    linarith [abs_add_le (-(dfN N p - df p))
      ((α p.1 / 2) * ((fN₁ N p.2 p.1 - f₁ p.2 p.1) + (fN₂ N p.2 p.1 - f₂ p.2 p.1)))]
  have hrhs_eq : (-(1 / lamN N p) * dfN N p +
        (α p.1 / 2) * (1 / lamN N p) * (fN₁ N p.2 p.1 + fN₂ N p.2 p.1)) -
      (-(1 / lam p) * df p + (α p.1 / 2) * (1 / lam p) * (f₁ p.2 p.1 + f₂ p.2 p.1)) =
      (1 / lamN N p - 1 / lam p) * AN + (1 / lam p) * (AN - A) := by
    dsimp only [AN, A]; ring
  rw [Real.dist_eq, abs_sub_comm, hrhs_eq]
  have ht1 : |(1 / lamN N p - 1 / lam p) * AN| ≤ ε / 4 := by
    rw [abs_mul]
    calc |1 / lamN N p - 1 / lam p| * |AN|
        ≤ ((1 / lamMin ^ 2) * |lamN N p - lam p|) * (M_df + M_α * M_f) :=
          mul_le_mul hinv_diff hAN_bd (abs_nonneg _) (by positivity)
      _ = ((1 / lamMin ^ 2) * (M_df + M_α * M_f)) * |lamN N p - lam p| := by ring
      _ ≤ W_lam * (ε / (4 * W_lam)) :=
          mul_le_mul (by dsimp only [W_lam]; linarith) hlam_diff (abs_nonneg _) hWlam.le
      _ = ε / 4 := by field_simp [hWlam.ne']
  have ht2 : |(1 / lam p) * (AN - A)| ≤ ε / 4 := by
    rw [abs_mul, abs_of_pos (one_div_pos.mpr hlam_pos)]
    have hinv_le : 1 / lam p ≤ 1 / lamMin := one_div_le_one_div_of_le hlamMin (hlam_lb p hp)
    calc (1 / lam p) * |AN - A|
        ≤ (1 / lamMin) * ((1 + M_α) * η₂) :=
          mul_le_mul hinv_le hA_diff (abs_nonneg _) (by positivity)
      _ ≤ ((1 / lamMin) * (1 + M_α) + 1) * (ε / (4 * ((1 / lamMin) * (1 + M_α) + 1))) := by
        dsimp only [η₂]; nlinarith [show 0 ≤ ε / (4 * ((1 / lamMin) * (1 + M_α) + 1)) by positivity]
      _ = ε / 4 := by field_simp [(show (1 / lamMin) * (1 + M_α) + 1 ≠ 0 by positivity)]
  linarith [abs_add_le ((1 / lamN N p - 1 / lam p) * AN) ((1 / lam p) * (AN - A)), half_lt_self hε]

private lemma contDiffOn_one_fullStrip_of_partials {L : ℝ} (hL : 0 < L)
    {g gt gx : ℝ × ℝ → ℝ}
    (hgt_cont : ContinuousOn gt (fullStripDomain L))
    (hgx_cont : ContinuousOn gx (fullStripDomain L))
    (hdt : ∀ p ∈ fullStripDomain L, HasDerivAt (fun t ↦ g (t, p.2)) (gt p) p.1)
    (hdx : ∀ p ∈ fullStripDomain L,
      HasDerivWithinAt (fun x ↦ g (p.1, x)) (gx p) (Icc 0 L) p.2) :
    ContDiffOn ℝ 1 g (fullStripDomain L) ∧
      (∀ p ∈ fullStripDomain L, partialT (fullStripDomain L) g p = gt p) ∧
      (∀ p ∈ fullStripDomain L, partialX (fullStripDomain L) g p = gx p) := by
  let L_lin : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ := fun p ↦
    gt p • ContinuousLinearMap.fst ℝ ℝ ℝ + gx p • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hfderiv : ∀ p₀ ∈ fullStripDomain L,
      HasFDerivWithinAt g (L_lin p₀) (fullStripDomain L) p₀ := by
    intro p₀ hp₀
    rw [hasFDerivWithinAt_iff_tendsto, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := Metric.continuousOn_iff.mp hgt_cont p₀ hp₀ (ε / 4)
      (by positivity)
    obtain ⟨δ₂, hδ₂, hδ₂_spec⟩ := Metric.continuousOn_iff.mp hgx_cont p₀ hp₀ (ε / 4)
      (by positivity)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun p hp hdist ↦ ?_⟩
    have hdist0 := hdist
    rw [Prod.dist_eq] at hdist
    have hdt_p : |p.1 - p₀.1| < min δ₁ δ₂ :=
      (le_max_left _ _).trans_lt (by simpa [Real.dist_eq] using hdist)
    have hdx_p : |p.2 - p₀.2| < min δ₁ δ₂ :=
      (le_max_right _ _).trans_lt (by simpa [Real.dist_eq] using hdist)
    have hgt_bound : ∀ τ : ℝ, |τ - p₀.1| ≤ |p.1 - p₀.1| → |gt (τ, p.2) - gt p₀| ≤ ε / 4 := by
      intro τ hτ
      have hmem : (τ, p.2) ∈ fullStripDomain L := ⟨trivial, hp.2⟩
      have htau_d : dist τ p₀.1 < δ₁ := by
        rw [Real.dist_eq]; exact hτ.trans_lt (hdt_p.trans_le (min_le_left _ _))
      have hpx_d : dist p.2 p₀.2 < δ₁ := by
        rw [Real.dist_eq]; exact hdx_p.trans_le (min_le_left _ _)
      have hd : dist (τ, p.2) p₀ < δ₁ := by
        rw [Prod.dist_eq]; exact max_lt htau_d hpx_d
      simpa [Real.dist_eq] using (hδ₁_spec (τ, p.2) hmem hd).le
    have hgx_bound : ∀ ξ ∈ Icc 0 L, |ξ - p₀.2| ≤ |p.2 - p₀.2| →
        |gx (p₀.1, ξ) - gx p₀| ≤ ε / 4 := by
      intro ξ hξ hξ_le
      have hmem : (p₀.1, ξ) ∈ fullStripDomain L := ⟨trivial, hξ⟩
      have hxi_d : dist ξ p₀.2 < δ₂ := by
        rw [Real.dist_eq]; exact hξ_le.trans_lt (hdx_p.trans_le (min_le_right _ _))
      have hd : dist (p₀.1, ξ) p₀ < δ₂ := by
        rw [Prod.dist_eq]; exact max_lt (by simpa [Real.dist_eq] using hδ₂) hxi_d
      simpa [Real.dist_eq] using (hδ₂_spec (p₀.1, ξ) hmem hd).le
    have hrem_t : |g (p.1, p.2) - g (p₀.1, p.2) - gt p₀ * (p.1 - p₀.1)| ≤
        (ε / 4) * |p.1 - p₀.1| := by
      have hsub := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun τ ↦ g (τ, p.2) - gt p₀ * τ)
        (f' := fun τ ↦ gt (τ, p.2) - gt p₀)
        (s := uIcc p₀.1 p.1)
        (fun τ _ ↦ (((hdt (τ, p.2) ⟨trivial, hp.2⟩).sub
          ((hasDerivAt_id τ).const_mul (gt p₀))).congr_deriv (by ring)).hasDerivWithinAt)
        (fun τ hτ ↦ by
          rw [Real.norm_eq_abs]; apply hgt_bound
          rcases le_total p₀.1 p.1 with hle | hle
          · rw [uIcc_of_le hle] at hτ; rw [abs_of_nonneg (by linarith [hτ.1]),
              abs_of_nonneg (by linarith)]; linarith [hτ.2]
          · rw [uIcc_of_ge hle] at hτ; rw [abs_of_nonpos (by linarith [hτ.2]),
              abs_of_nonpos (by linarith)]; linarith [hτ.1])
        (convex_uIcc _ _) left_mem_uIcc right_mem_uIcc
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at hsub
      convert hsub using 2; ring
    have hrem_x : |g (p₀.1, p.2) - g (p₀.1, p₀.2) - gx p₀ * (p.2 - p₀.2)| ≤
        (ε / 4) * |p.2 - p₀.2| := by
      have huIcc_sub : uIcc p₀.2 p.2 ⊆ Icc 0 L := uIcc_subset_Icc hp₀.2 hp.2
      have hsub := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun ξ ↦ g (p₀.1, ξ) - gx p₀ * ξ)
        (f' := fun ξ ↦ gx (p₀.1, ξ) - gx p₀)
        (s := uIcc p₀.2 p.2)
        (fun ξ hξ ↦ (((hdx (p₀.1, ξ) ⟨trivial, huIcc_sub hξ⟩).mono huIcc_sub).sub
          ((hasDerivAt_id ξ).const_mul (gx p₀)).hasDerivWithinAt).congr_deriv (by ring))
        (fun ξ hξ ↦ by
          rw [Real.norm_eq_abs]; apply hgx_bound ξ (huIcc_sub hξ)
          rcases le_total p₀.2 p.2 with hle | hle
          · rw [uIcc_of_le hle] at hξ; rw [abs_of_nonneg (by linarith [hξ.1]),
              abs_of_nonneg (by linarith)]; linarith [hξ.2]
          · rw [uIcc_of_ge hle] at hξ; rw [abs_of_nonpos (by linarith [hξ.2]),
              abs_of_nonpos (by linarith)]; linarith [hξ.1])
        (convex_uIcc _ _) left_mem_uIcc right_mem_uIcc
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at hsub
      convert hsub using 2; ring
    have hlin_eval : L_lin p₀ (p - p₀) = gt p₀ * (p.1 - p₀.1) + gx p₀ * (p.2 - p₀.2) := by
      simp [L_lin]
    have hsplit : g p - g p₀ - L_lin p₀ (p - p₀) =
        (g (p.1, p.2) - g (p₀.1, p.2) - gt p₀ * (p.1 - p₀.1)) +
          (g (p₀.1, p.2) - g (p₀.1, p₀.2) - gx p₀ * (p.2 - p₀.2)) := by
      rw [hlin_eval]; ring
    have hnorm_ge : max |p.1 - p₀.1| |p.2 - p₀.2| ≤ ‖p - p₀‖ := by
      simp [Prod.norm_def, Real.norm_eq_abs]
    by_cases hp_eq : p = p₀
    · subst hp_eq; simp [hε]
    have hnorm_pos : 0 < ‖p - p₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp_eq)
    rw [Real.dist_eq, sub_zero, abs_mul, abs_inv, abs_norm, abs_norm,
      inv_mul_lt_iff₀ hnorm_pos, hsplit]
    have htri := abs_add_le
      (g (p.1, p.2) - g (p₀.1, p.2) - gt p₀ * (p.1 - p₀.1))
      (g (p₀.1, p.2) - g (p₀.1, p₀.2) - gx p₀ * (p.2 - p₀.2))
    have h1' : (ε / 4) * |p.1 - p₀.1| ≤ (ε / 4) * ‖p - p₀‖ :=
      mul_le_mul_of_nonneg_left ((le_max_left _ _).trans hnorm_ge) (by positivity)
    have h2' : (ε / 4) * |p.2 - p₀.2| ≤ (ε / 4) * ‖p - p₀‖ :=
      mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hnorm_ge) (by positivity)
    calc |g (p.1, p.2) - g (p₀.1, p.2) - gt p₀ * (p.1 - p₀.1) +
            (g (p₀.1, p.2) - g (p₀.1, p₀.2) - gx p₀ * (p.2 - p₀.2))|
        ≤ (ε / 4) * ‖p - p₀‖ + (ε / 4) * ‖p - p₀‖ := by linarith
      _ = (ε / 2) * ‖p - p₀‖ := by ring
      _ < ‖p - p₀‖ * ε := by
        rw [mul_comm ‖p - p₀‖ ε]; exact mul_lt_mul_of_pos_right (by linarith) hnorm_pos
  have huniq := uniqueDiffOn_fullStripDomain hL
  have hcont_L : ContinuousOn L_lin (fullStripDomain L) :=
    (hgt_cont.smul continuousOn_const).add (hgx_cont.smul continuousOn_const)
  have hcd : ContDiffOn ℝ 1 g (fullStripDomain L) :=
    contDiffOn_succ_of_fderivWithin (n := 0)
      (fun p hp ↦ (hfderiv p hp).differentiableWithinAt) (by simp)
      (contDiffOn_zero.mpr (hcont_L.congr fun p hp ↦ (hfderiv p hp).fderivWithin (huniq p hp)))
  refine ⟨hcd, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · rw [partialT_eq_of_hasFDerivWithinAt huniq hp (hfderiv p hp)]; simp [L_lin]
  · rw [partialX_eq_of_hasFDerivWithinAt huniq hp (hfderiv p hp)]; simp [L_lin]

private lemma satisfiesPerturbationPDEOn_of_integral_eq {a γ L P ρBar uBar x₀ : ℝ}
    [hP : Fact (0 < P)] (ha : 0 < a) (hγ : 1 < γ) (hL : 0 < L) (hρBar : 0 < ρBar)
    (hsnc : isenSoundSpeed a γ ρBar < uBar)
    (hx₀ : x₀ ∈ Icc 0 L) {α : ℝ → ℝ} {u₁ u₂ : ℝ → CircleSobolev 2 ℂ}
    (hdf₁_cont : ContinuousOn
      (fun p : ℝ × ℝ ↦
        deriv (realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 2) (u₁ p.2)) p.1)
      (fullStripDomain L))
    (hdf₂_cont : ContinuousOn
      (fun p : ℝ × ℝ ↦
        deriv (realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 2) (u₂ p.2)) p.1)
      (fullStripDomain L))
    (hR₁_cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ pertRhs1 a γ ρBar uBar α
        (realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 2) (u₁ p.2))
        (realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 2) (u₂ p.2)) p.1)
      (fullStripDomain L))
    (hR₂_cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ pertRhs2 a γ ρBar uBar α
        (realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 2) (u₁ p.2))
        (realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 2) (u₂ p.2)) p.1)
      (fullStripDomain L))
    (hlam_lb : ∀ p ∈ fullStripDomain L,
      let f₁ := realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 2) (u₁ p.2)
      let f₂ := realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 2) (u₂ p.2)
      (uBar - isenSoundSpeed a γ ρBar) / 2 ≤ pertLambda1 a γ ρBar uBar α f₁ f₂ p.1 ∧
      (uBar + isenSoundSpeed a γ ρBar) / 2 ≤ pertLambda2 a γ ρBar uBar α f₁ f₂ p.1)
    (hint_id : ∀ x ∈ Icc 0 L, ∀ t : ℝ,
      let f₁ := fun x ↦ realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 2) (u₁ x)
      let f₂ := fun x ↦ realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 2) (u₂ x)
      f₁ x t - f₁ x₀ t = ∫ ξ in x₀..x, pertRhs1 a γ ρBar uBar α (f₁ ξ) (f₂ ξ) t ∧
      f₂ x t - f₂ x₀ t = ∫ ξ in x₀..x, pertRhs2 a γ ρBar uBar α (f₁ ξ) (f₂ ξ) t) :
    SatisfiesPerturbationPDEOn a γ ρBar uBar α (fullStripDomain L)
      (fun p ↦ vec2OfComponents
        (realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 2) (u₁ p.2) p.1)
        (realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 2) (u₂ p.2) p.1)) := by
  let f₁ : ℝ → ℝ → ℝ := fun x t ↦ realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 2) (u₁ x) t
  let f₂ : ℝ → ℝ → ℝ := fun x t ↦ realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 2) (u₂ x) t
  let R₁ : ℝ × ℝ → ℝ := fun p ↦ pertRhs1 a γ ρBar uBar α (f₁ p.2) (f₂ p.2) p.1
  let R₂ : ℝ × ℝ → ℝ := fun p ↦ pertRhs2 a γ ρBar uBar α (f₁ p.2) (f₂ p.2) p.1
  have hdx1 : ∀ p ∈ fullStripDomain L,
      HasDerivWithinAt (fun x ↦ f₁ x p.1) (R₁ p) (Icc 0 L) p.2 := by
    intro p hp
    let gext : ℝ → ℝ := fun ξ ↦ R₁ (p.1, (projIcc 0 L hL.le ξ : ℝ))
    have hgext_c : Continuous gext :=
      hR₁_cont.comp_continuous
        (continuous_const.prodMk (continuous_subtype_val.comp continuous_projIcc)) fun ξ ↦
        ⟨trivial, (projIcc 0 L hL.le ξ).2⟩
    have hd_int : HasDerivWithinAt (fun x ↦ ∫ ξ in x₀..x, gext ξ)
        (gext p.2) (Icc 0 L) p.2 :=
      (intervalIntegral.integral_hasDerivAt_right
        (hgext_c.intervalIntegrable x₀ p.2) (hgext_c.stronglyMeasurableAtFilter _ _)
        hgext_c.continuousAt).hasDerivWithinAt
    have hgext_p : gext p.2 = R₁ p := by
      dsimp only [gext]; rw [congrArg Subtype.val (projIcc_of_mem hL.le hp.2)]
    rw [hgext_p] at hd_int
    have hcongr : (fun x ↦ f₁ x p.1) =ᶠ[𝓝[Icc 0 L] p.2]
        fun x ↦ f₁ x₀ p.1 + ∫ ξ in x₀..x, gext ξ :=
      Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun x hx ↦ by
        have hint_eq : ∫ ξ in x₀..x, gext ξ = ∫ ξ in x₀..x, R₁ (p.1, ξ) :=
          intervalIntegral.integral_congr fun ξ hξ ↦ by
            dsimp only [gext]
            rw [congrArg Subtype.val (projIcc_of_mem hL.le (uIcc_subset_Icc hx₀ hx hξ))]
        rw [hint_eq]; linarith [(hint_id x hx p.1).1]
    exact (hd_int.const_add (f₁ x₀ p.1)).congr_of_eventuallyEq hcongr
      (hcongr.self_of_nhdsWithin hp.2)
  have hdx2 : ∀ p ∈ fullStripDomain L,
      HasDerivWithinAt (fun x ↦ f₂ x p.1) (R₂ p) (Icc 0 L) p.2 := by
    intro p hp
    let gext : ℝ → ℝ := fun ξ ↦ R₂ (p.1, (projIcc 0 L hL.le ξ : ℝ))
    have hgext_c : Continuous gext :=
      hR₂_cont.comp_continuous
        (continuous_const.prodMk (continuous_subtype_val.comp continuous_projIcc)) fun ξ ↦
        ⟨trivial, (projIcc 0 L hL.le ξ).2⟩
    have hd_int : HasDerivWithinAt (fun x ↦ ∫ ξ in x₀..x, gext ξ)
        (gext p.2) (Icc 0 L) p.2 :=
      (intervalIntegral.integral_hasDerivAt_right
        (hgext_c.intervalIntegrable x₀ p.2) (hgext_c.stronglyMeasurableAtFilter _ _)
        hgext_c.continuousAt).hasDerivWithinAt
    have hgext_p : gext p.2 = R₂ p := by
      dsimp only [gext]; rw [congrArg Subtype.val (projIcc_of_mem hL.le hp.2)]
    rw [hgext_p] at hd_int
    have hcongr : (fun x ↦ f₂ x p.1) =ᶠ[𝓝[Icc 0 L] p.2]
        fun x ↦ f₂ x₀ p.1 + ∫ ξ in x₀..x, gext ξ :=
      Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun x hx ↦ by
        have hint_eq : ∫ ξ in x₀..x, gext ξ = ∫ ξ in x₀..x, R₂ (p.1, ξ) :=
          intervalIntegral.integral_congr fun ξ hξ ↦ by
            dsimp only [gext]
            rw [congrArg Subtype.val (projIcc_of_mem hL.le (uIcc_subset_Icc hx₀ hx hξ))]
        rw [hint_eq]; linarith [(hint_id x hx p.1).2]
    exact (hd_int.const_add (f₂ x₀ p.1)).congr_of_eventuallyEq hcongr
      (hcongr.self_of_nhdsWithin hp.2)
  have hdt1 : ∀ p ∈ fullStripDomain L,
      HasDerivAt (fun t ↦ f₁ p.2 t) (deriv (f₁ p.2) p.1) p.1 := fun p _ ↦
    ((hasDerivAt_realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 1)
      (by norm_num : (1 : ℝ) + 1 ≤ 2) (u₁ p.2) p.1).differentiableAt).hasDerivAt
  have hdt2 : ∀ p ∈ fullStripDomain L,
      HasDerivAt (fun t ↦ f₂ p.2 t) (deriv (f₂ p.2) p.1) p.1 := fun p _ ↦
    ((hasDerivAt_realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 1)
      (by norm_num : (1 : ℝ) + 1 ≤ 2) (u₂ p.2) p.1).differentiableAt).hasDerivAt
  obtain ⟨hcd1, hpt1, hpx1⟩ := contDiffOn_one_fullStrip_of_partials (g := fun p ↦ f₁ p.2 p.1)
    hL hdf₁_cont hR₁_cont hdt1 hdx1
  obtain ⟨hcd2, hpt2, hpx2⟩ := contDiffOn_one_fullStrip_of_partials (g := fun p ↦ f₂ p.2 p.1)
    hL hdf₂_cont hR₂_cont hdt2 hdx2
  let m : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun p ↦ vec2OfComponents (f₁ p.2 p.1) (f₂ p.2 p.1)
  have hm_cd : ContDiffOn ℝ 1 m (fullStripDomain L) := contDiffOn_vec2OfComponents hcd1 hcd2
  have huniq := uniqueDiffOn_fullStripDomain hL
  refine ⟨hm_cd, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · have hc_nn : 0 ≤ isenSoundSpeed a γ ρBar := (isenSoundSpeed_pos ha (by linarith) hρBar).le
    have h0 : m p 0 = realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 2) (u₁ p.2) p.1 :=
      vec2OfComponents_zero_apply _ _
    have h1 : m p 1 = realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 2) (u₂ p.2) p.1 :=
      vec2OfComponents_one_apply _ _
    have hl1 := (hlam_lb p hp).1
    have hl2 := (hlam_lb p hp).2
    rw [pertLambda1_def] at hl1
    rw [pertLambda2_def] at hl2
    rw [h0, h1]
    exact ⟨by linarith, by linarith⟩
  · have hdiff_m : DifferentiableWithinAt ℝ m (fullStripDomain L) p :=
      (hm_cd.differentiableOn one_ne_zero) p hp
    have h0 : m p 0 = f₁ p.2 p.1 := vec2OfComponents_zero_apply _ _
    have h1 : m p 1 = f₂ p.2 p.1 := vec2OfComponents_one_apply _ _
    have hm0_fn : (fun q ↦ m q 0) = fun q ↦ f₁ q.2 q.1 :=
      funext fun q ↦ vec2OfComponents_zero_apply _ _
    have hm1_fn : (fun q ↦ m q 1) = fun q ↦ f₂ q.2 q.1 :=
      funext fun q ↦ vec2OfComponents_one_apply _ _
    have hpt0 : partialT (fullStripDomain L) m p 0 = deriv (f₁ p.2) p.1 := by
      rw [partialT_euclidean2_apply huniq hp hdiff_m 0, hm0_fn]; exact hpt1 p hp
    have hpt1' : partialT (fullStripDomain L) m p 1 = deriv (f₂ p.2) p.1 := by
      rw [partialT_euclidean2_apply huniq hp hdiff_m 1, hm1_fn]; exact hpt2 p hp
    have hpx0 : partialX (fullStripDomain L) m p 0 = R₁ p := by
      rw [partialX_euclidean2_apply huniq hp hdiff_m 0, hm0_fn]; exact hpx1 p hp
    have hpx1' : partialX (fullStripDomain L) m p 1 = R₂ p := by
      rw [partialX_euclidean2_apply huniq hp hdiff_m 1, hm1_fn]; exact hpx2 p hp
    dsimp only
    rw [h0, h1, hpt0, hpt1', hpx0, hpx1']
    refine ⟨?_, ?_⟩
    · dsimp only [R₁]; rw [pertRhs1_def, ← pertLambda1_def]
      rw [div_eq_mul_inv (α p.1) (2 * _), mul_inv, one_div]; ring
    · dsimp only [R₂]; rw [pertRhs2_def, ← pertLambda2_def]
      rw [div_eq_mul_inv (α p.1) (2 * _), mul_inv, one_div]; ring

private lemma tendsto_intervalIntegral_of_uniform {L x₀ x : ℝ} (hx₀ : x₀ ∈ Icc 0 L)
    (hx : x ∈ Icc 0 L) (gN : ℕ → ℝ → ℝ) (R : ℝ → ℝ)
    (hgN_c : ∀ N, ContinuousOn (gN N) (Icc 0 L)) (hR_c : ContinuousOn R (Icc 0 L))
    (hunif : ∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ ξ ∈ Icc 0 L, |gN N ξ - R ξ| ≤ ε) :
    Tendsto (fun N ↦ ∫ ξ in x₀..x, gN N ξ) atTop (𝓝 (∫ ξ in x₀..x, R ξ)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  let δ_i : ℝ := ε / (2 * (|x - x₀| + 1))
  have hδi : 0 < δ_i := div_pos hε (by positivity)
  obtain ⟨N₀, hN₀⟩ := hunif δ_i hδi
  filter_upwards [eventually_ge_atTop N₀] with N hN
  have hsub := uIcc_subset_Icc hx₀ hx
  have hi_g : IntervalIntegrable (gN N) volume x₀ x := ((hgN_c N).mono hsub).intervalIntegrable
  have hi_R : IntervalIntegrable R volume x₀ x := (hR_c.mono hsub).intervalIntegrable
  rw [Real.dist_eq, ← intervalIntegral.integral_sub hi_g hi_R]
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := δ_i)
    (fun ξ hξ ↦ by rw [Real.norm_eq_abs]; exact hN₀ N hN ξ (hsub (Ioc_subset_Icc_self hξ)))
  rw [Real.norm_eq_abs] at hbd
  calc |(∫ ξ in x₀..x, (gN N ξ - R ξ))| ≤ δ_i * |x - x₀| := hbd
    _ ≤ δ_i * (|x - x₀| + 1) := mul_le_mul_of_nonneg_left (by linarith) hδi.le
    _ = ε / 2 := by dsimp only [δ_i]; rw [div_mul_eq_div_div, div_mul_cancel₀ _ (by positivity)]
    _ < ε := half_lt_self hε

private lemma integral_eq_of_galerkin_limit {a γ L P ρBar uBar x₀ δ C_rhs c₁ : ℝ}
    [hP : Fact (0 < P)] (ha : 0 < a) (hγ : 1 < γ) (hρBar : 0 < ρBar)
    (hsnc : isenSoundSpeed a γ ρBar < uBar) (hx₀ : x₀ ∈ Icc 0 L)
    (hδ : 0 < δ) (hCrhs : 0 < C_rhs) (hc₁ : 0 < c₁)
    (hequiv₁ : ∀ w : CircleSobolev 1 ℂ, c₁ * ‖w‖ ^ 2 ≤ periodicH1EnergySq P w)
    {α : ℝ → ℝ} (hα : IsAdmissibleForcing P α)
    {v : (N : ℕ) → ℝ → GalerkinState N}
    (hv_cont : ∀ N, ContinuousOn (v N) (Icc 0 L))
    (hv_h2 : ∀ N, ∀ x ∈ Icc 0 L, galerkinH2EnergySq P (v N x) ≤ (δ / 2) ^ 2)
    (hv_ode : ∀ N, ∀ x ∈ Icc 0 L,
      let f₁ := realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 4)
        (trigPolyToSobolev 4 N (v N x).1)
      let f₂ := realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 4)
        (trigPolyToSobolev 4 N (v N x).2)
      ∃ (v' : GalerkinState N) (R₁_s R₂_s : CircleSobolev 1 ℂ),
        HasDerivWithinAt (v N) v' (Icc 0 L) x ∧
        (v'.1 : CircleSobolev 0 ℂ) =
          projN 0 N (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) R₁_s) ∧
        (v'.2 : CircleSobolev 0 ℂ) =
          projN 0 N (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) R₂_s) ∧
        IsRealValued R₁_s ∧ IsRealValued R₂_s ∧
        (∀ t : ℝ, realToContinuousMap P (by norm_num) R₁_s t = pertRhs1 a γ ρBar uBar α f₁ f₂ t) ∧
        (∀ t : ℝ, realToContinuousMap P (by norm_num) R₂_s t = pertRhs2 a γ ρBar uBar α f₁ f₂ t) ∧
        periodicH1EnergySq P R₁_s + periodicH1EnergySq P R₂_s ≤
          C_rhs * galerkinH2EnergySq P (v N x) ∧
        ∀ t : ℝ,
          (uBar - isenSoundSpeed a γ ρBar) / 2 ≤ pertLambda1 a γ ρBar uBar α f₁ f₂ t ∧
          (uBar + isenSoundSpeed a γ ρBar) / 2 ≤ pertLambda2 a γ ρBar uBar α f₁ f₂ t)
    {u₁ u₂ : ℝ → CircleSobolev 2 ℂ}
    (hu₁_conv : ∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ x ∈ Icc 0 L, ∀ t : ℝ,
      |realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 2) (trigPolyToSobolev 2 N (v N x).1) t -
        realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 2) (u₁ x) t| ≤ ε)
    (hu₂_conv : ∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ x ∈ Icc 0 L, ∀ t : ℝ,
      |realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 2) (trigPolyToSobolev 2 N (v N x).2) t -
        realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 2) (u₂ x) t| ≤ ε)
    (hR₁_cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ pertRhs1 a γ ρBar uBar α
        (realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 2) (u₁ p.2))
        (realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 2) (u₂ p.2)) p.1)
      (fullStripDomain L))
    (hR₂_cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ pertRhs2 a γ ρBar uBar α
        (realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 2) (u₁ p.2))
        (realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 2) (u₂ p.2)) p.1)
      (fullStripDomain L))
    (hRN₁_unif : TendstoUniformlyOn
      (fun N (p : ℝ × ℝ) ↦ pertRhs1 a γ ρBar uBar α
        (realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 4) (trigPolyToSobolev 4 N (v N p.2).1))
        (realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 4) (trigPolyToSobolev 4 N (v N p.2).2))
        p.1)
      (fun p : ℝ × ℝ ↦ pertRhs1 a γ ρBar uBar α
        (realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 2) (u₁ p.2))
        (realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 2) (u₂ p.2)) p.1)
      atTop (fullStripDomain L))
    (hRN₂_unif : TendstoUniformlyOn
      (fun N (p : ℝ × ℝ) ↦ pertRhs2 a γ ρBar uBar α
        (realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 4) (trigPolyToSobolev 4 N (v N p.2).1))
        (realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 4) (trigPolyToSobolev 4 N (v N p.2).2))
        p.1)
      (fun p : ℝ × ℝ ↦ pertRhs2 a γ ρBar uBar α
        (realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 2) (u₁ p.2))
        (realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 2) (u₂ p.2)) p.1)
      atTop (fullStripDomain L)) :
    ∀ x ∈ Icc 0 L, ∀ t : ℝ,
      let f₁ := fun x ↦ realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 2) (u₁ x)
      let f₂ := fun x ↦ realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 2) (u₂ x)
      f₁ x t - f₁ x₀ t = ∫ ξ in x₀..x, pertRhs1 a γ ρBar uBar α (f₁ ξ) (f₂ ξ) t ∧
      f₂ x t - f₂ x₀ t = ∫ ξ in x₀..x, pertRhs2 a γ ρBar uBar α (f₁ ξ) (f₂ ξ) t := by
  intro x hx t
  let f₁ : ℝ → ℝ → ℝ := fun x t ↦ realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 2) (u₁ x) t
  let f₂ : ℝ → ℝ → ℝ := fun x t ↦ realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 2) (u₂ x) t
  let fN₁ : ℕ → ℝ → ℝ → ℝ := fun N x t ↦
    realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 4) (trigPolyToSobolev 4 N (v N x).1) t
  let fN₂ : ℕ → ℝ → ℝ → ℝ := fun N x t ↦
    realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 4) (trigPolyToSobolev 4 N (v N x).2) t
  have hfN₁_eq : ∀ N x t, fN₁ N x t =
      realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 2)
        (trigPolyToSobolev 2 N (v N x).1) t := fun N x t ↦ by
    dsimp only [fN₁]
    rw [← inclusion_trigPolyToSobolev (by norm_num : (2 : ℝ) ≤ 4) N (v N x).1,
      realToContinuousMap_inclusion]
  have hfN₂_eq : ∀ N x t, fN₂ N x t =
      realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 2)
        (trigPolyToSobolev 2 N (v N x).2) t := fun N x t ↦ by
    dsimp only [fN₂]
    rw [← inclusion_trigPolyToSobolev (by norm_num : (2 : ℝ) ≤ 4) N (v N x).2,
      realToContinuousMap_inclusion]
  let R₁ : ℝ × ℝ → ℝ := fun p ↦ pertRhs1 a γ ρBar uBar α (f₁ p.2) (f₂ p.2) p.1
  let R₂ : ℝ × ℝ → ℝ := fun p ↦ pertRhs2 a γ ρBar uBar α (f₁ p.2) (f₂ p.2) p.1
  let ev1 (N : ℕ) : GalerkinState N →L[ℝ] ℝ :=
    (Complex.reCLM.comp
      (((ContinuousMap.evalCLM ℂ (t : AddCircle P)).comp
        (CircleSobolev.toContinuousMap P (by norm_num : (1 : ℝ) / 2 < 4))).restrictScalars
        ℝ)).comp
      ((trigPolyToSobolev 4 N).comp (ContinuousLinearMap.fst ℝ _ _))
  let ev2 (N : ℕ) : GalerkinState N →L[ℝ] ℝ :=
    (Complex.reCLM.comp
      (((ContinuousMap.evalCLM ℂ (t : AddCircle P)).comp
        (CircleSobolev.toContinuousMap P (by norm_num : (1 : ℝ) / 2 < 4))).restrictScalars
        ℝ)).comp
      ((trigPolyToSobolev 4 N).comp (ContinuousLinearMap.snd ℝ _ _))
  let F_vec := fun N ↦ galerkinVecField a γ P ρBar uBar hγ hsnc hα.continuous hα.periodic
    (forcingIntegral_periodic hα) δ N
  let gN₁ : ℕ → ℝ → ℝ := fun N ξ ↦ ev1 N (F_vec N (v N ξ))
  let gN₂ : ℕ → ℝ → ℝ := fun N ξ ↦ ev2 N (F_vec N (v N ξ))
  have hF_lip : ∀ N, Continuous (F_vec N) ∧
      ∃ K : ℝ, ∀ w₁ w₂, ‖F_vec N w₁ - F_vec N w₂‖ ≤ K * ‖w₁ - w₂‖ := fun N ↦
    galerkinVecField_continuous_and_lipschitz (a := a) (γ := γ) (P := P) (ρBar := ρBar)
      (uBar := uBar) hγ hsnc hα hδ N
  have hv'_eq_F : ∀ N, ∀ (ξ : ℝ) (hξ : ξ ∈ Icc 0 L), (hv_ode N ξ hξ).choose = F_vec N (v N ξ) := by
    intro N ξ hξ
    let R₁_s := (hv_ode N ξ hξ).choose_spec.choose
    let R₂_s := (hv_ode N ξ hξ).choose_spec.choose_spec.choose
    have hsp := (hv_ode N ξ hξ).choose_spec.choose_spec.choose_spec
    have hE_le : galerkinH2EnergySq P (v N ξ) ≤ (3 * δ / 4) ^ 2 := by
      have := hv_h2 N ξ hξ; nlinarith
    have hcut : galerkinCutoff δ (galerkinH2EnergySq P (v N ξ)) = 1 :=
      galerkinCutoff_eq_one_of_le hδ hE_le
    have hc_nn : 0 ≤ isenSoundSpeed a γ ρBar := (isenSoundSpeed_pos ha (by linarith) hρBar).le
    have hcl1 : galerkinClampedRhs1 a γ P ρBar uBar α (v N ξ) =
        pertRhs1 a γ ρBar uBar α (fN₁ N ξ) (fN₂ N ξ) := funext fun s ↦ by
      rw [galerkinClampedRhs1_def, pertRhs1_def]; dsimp only
      rw [max_eq_right (hsp.2.2.2.2.2.2.2.2 s).1]
    have hcl2 : galerkinClampedRhs2 a γ P ρBar uBar α (v N ξ) =
        pertRhs2 a γ ρBar uBar α (fN₁ N ξ) (fN₂ N ξ) := funext fun s ↦ by
      rw [galerkinClampedRhs2_def, pertRhs2_def]; dsimp only
      rw [max_eq_right (le_trans (by linarith) (hsp.2.2.2.2.2.2.2.2 s).2)]
    have hR1_c : Continuous (pertRhs1 a γ ρBar uBar α (fN₁ N ξ) (fN₂ N ξ)) :=
      (continuous_realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 1) R₁_s).congr
        hsp.2.2.2.2.2.1
    have hR2_c : Continuous (pertRhs2 a γ ρBar uBar α (fN₁ N ξ) (fN₂ N ξ)) :=
      (continuous_realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 1) R₂_s).congr
        hsp.2.2.2.2.2.2.1
    have hR1_p : Function.Periodic (pertRhs1 a γ ρBar uBar α (fN₁ N ξ) (fN₂ N ξ)) P := fun s ↦ by
      rw [← hsp.2.2.2.2.2.1 (s + P), ← hsp.2.2.2.2.2.1 s]
      exact realToContinuousMap_periodic P _ R₁_s s
    have hR2_p : Function.Periodic (pertRhs2 a γ ρBar uBar α (fN₁ N ξ) (fN₂ N ξ)) P := fun s ↦ by
      rw [← hsp.2.2.2.2.2.2.1 (s + P), ← hsp.2.2.2.2.2.2.1 s]
      exact realToContinuousMap_periodic P _ R₂_s s
    have hp1 : periodicRealToCircleC (continuous_periodic_galerkinClampedRhs hγ hsnc hα.continuous
          hα.periodic (forcingIntegral_periodic hα) (v N ξ)).1
          (continuous_periodic_galerkinClampedRhs hγ hsnc hα.continuous hα.periodic
            (forcingIntegral_periodic hα) (v N ξ)).2.1 =
        periodicRealToCircleC hR1_c hR1_p :=
      ContinuousMap.ext fun y ↦ by
        obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective y
        change (galerkinClampedRhs1 a γ P ρBar uBar α (v N ξ) s : ℂ) =
          (pertRhs1 a γ ρBar uBar α (fN₁ N ξ) (fN₂ N ξ) s : ℂ)
        rw [hcl1]
    have hp2 : periodicRealToCircleC (continuous_periodic_galerkinClampedRhs hγ hsnc hα.continuous
          hα.periodic (forcingIntegral_periodic hα) (v N ξ)).2.2.1
          (continuous_periodic_galerkinClampedRhs hγ hsnc hα.continuous hα.periodic
            (forcingIntegral_periodic hα) (v N ξ)).2.2.2 =
        periodicRealToCircleC hR2_c hR2_p :=
      ContinuousMap.ext fun y ↦ by
        obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective y
        change (galerkinClampedRhs2 a γ P ρBar uBar α (v N ξ) s : ℂ) =
          (pertRhs2 a γ ρBar uBar α (fN₁ N ξ) (fN₂ N ξ) s : ℂ)
        rw [hcl2]
    have hs1_eq : CircleSobolev.ofContinuousMap P
        (periodicRealToCircleC (continuous_periodic_galerkinClampedRhs hγ hsnc hα.continuous
          hα.periodic (forcingIntegral_periodic hα) (v N ξ)).1
          (continuous_periodic_galerkinClampedRhs hγ hsnc hα.continuous hα.periodic
            (forcingIntegral_periodic hα) (v N ξ)).2.1) =
        CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) R₁_s :=
      (congrArg (CircleSobolev.ofContinuousMap P) hp1).trans
        (ofContinuousMap_periodicReal_eq_inclusion (by norm_num : (1 : ℝ) / 2 < 1)
          hsp.2.2.2.1 hR1_c hR1_p (funext hsp.2.2.2.2.2.1))
    have hs2_eq : CircleSobolev.ofContinuousMap P
        (periodicRealToCircleC (continuous_periodic_galerkinClampedRhs hγ hsnc hα.continuous
          hα.periodic (forcingIntegral_periodic hα) (v N ξ)).2.2.1
          (continuous_periodic_galerkinClampedRhs hγ hsnc hα.continuous hα.periodic
            (forcingIntegral_periodic hα) (v N ξ)).2.2.2) =
        CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) R₂_s :=
      (congrArg (CircleSobolev.ofContinuousMap P) hp2).trans
        (ofContinuousMap_periodicReal_eq_inclusion (by norm_num : (1 : ℝ) / 2 < 1)
          hsp.2.2.2.2.1 hR2_c hR2_p (funext hsp.2.2.2.2.2.2.1))
    apply Prod.ext <;> apply Subtype.ext
    · rw [hsp.2.1]; dsimp only [F_vec]; rw [galerkinVecField_def]; dsimp only
      rw [hcut, one_smul, coe_projToTrigPoly, hs1_eq]
    · rw [hsp.2.2.1]; dsimp only [F_vec]; rw [galerkinVecField_def]; dsimp only
      rw [hcut, one_smul, coe_projToTrigPoly, hs2_eq]
  have hv_deriv_F : ∀ N, ∀ ξ ∈ Icc 0 L, HasDerivWithinAt (v N) (F_vec N (v N ξ)) (Icc 0 L) ξ :=
    fun N ξ hξ ↦ hv'_eq_F N ξ hξ ▸ (hv_ode N ξ hξ).choose_spec.choose_spec.choose_spec.1
  have hftc_N : ∀ N : ℕ,
      fN₁ N x t - fN₁ N x₀ t = ∫ ξ in x₀..x, gN₁ N ξ ∧
      fN₂ N x t - fN₂ N x₀ t = ∫ ξ in x₀..x, gN₂ N ξ := by
    intro N
    have hsub := uIcc_subset_Icc hx₀ hx
    have hF_cont : ContinuousOn (fun ξ ↦ F_vec N (v N ξ)) (Icc 0 L) :=
      (hF_lip N).1.comp_continuousOn (hv_cont N)
    have hd1 : ∀ ξ ∈ uIcc x₀ x, HasDerivWithinAt (fun η ↦ fN₁ N η t) (gN₁ N ξ) (uIcc x₀ x) ξ :=
      fun ξ hξ ↦ (ev1 N).hasFDerivAt.comp_hasDerivWithinAt ξ
        ((hv_deriv_F N ξ (hsub hξ)).mono hsub)
    have hd2 : ∀ ξ ∈ uIcc x₀ x, HasDerivWithinAt (fun η ↦ fN₂ N η t) (gN₂ N ξ) (uIcc x₀ x) ξ :=
      fun ξ hξ ↦ (ev2 N).hasFDerivAt.comp_hasDerivWithinAt ξ
        ((hv_deriv_F N ξ (hsub hξ)).mono hsub)
    have hint1 := intervalIntegral.integral_eq_sub_of_hasDeriv_right
      ((ev1 N).continuous.comp_continuousOn ((hv_cont N).mono hsub))
      (fun ξ hξ ↦ (hd1 ξ (Ioo_subset_Icc_self hξ)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGT_of_mem ⟨(Ioo_subset_Icc_self hξ).1, hξ.2⟩))
      ((ev1 N).continuous.comp_continuousOn (hF_cont.mono hsub)).intervalIntegrable
    have hint2 := intervalIntegral.integral_eq_sub_of_hasDeriv_right
      ((ev2 N).continuous.comp_continuousOn ((hv_cont N).mono hsub))
      (fun ξ hξ ↦ (hd2 ξ (Ioo_subset_Icc_self hξ)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGT_of_mem ⟨(Ioo_subset_Icc_self hξ).1, hξ.2⟩))
      ((ev2 N).continuous.comp_continuousOn (hF_cont.mono hsub)).intervalIntegrable
    exact ⟨hint1.symm, hint2.symm⟩
  have hgN_unif : (∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ ξ ∈ Icc 0 L, |gN₁ N ξ - R₁ (t, ξ)| ≤ ε) ∧
      (∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ ξ ∈ Icc 0 L, |gN₂ N ξ - R₂ (t, ξ)| ≤ ε) := by
    let B_R : ℝ := Real.sqrt (C_rhs * (δ / 2) ^ 2 / c₁)
    have hBR : 0 ≤ B_R := Real.sqrt_nonneg _
    have hce34 : 0 ≤ circleEmbedConst (3 / 4) := circleEmbedConst_nonneg (3 / 4)
    let K_tail : ℝ := circleEmbedConst (3 / 4) * B_R + 1
    have hKtail : 0 < K_tail := by dsimp only [K_tail]; positivity
    have htail_rate : Tendsto (fun N : ℕ ↦ K_tail * (1 + (N : ℝ)) ^ (-(1 : ℝ) / 4))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ ↦ 1 + (N : ℝ)) atTop atTop :=
        tendsto_atTop_add_const_left atTop 1 tendsto_natCast_atTop_atTop
      have h2 : Tendsto (fun N : ℕ ↦ (1 + (N : ℝ)) ^ (-(1 : ℝ) / 4)) atTop (𝓝 0) := by
        simpa [Function.comp_def, neg_div] using
          (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp h1
      simpa using h2.const_mul K_tail
    have hgN_diff : ∀ N, ∀ ξ ∈ Icc 0 L,
        |gN₁ N ξ - R₁ (t, ξ)| ≤ K_tail * (1 + (N : ℝ)) ^ (-(1 : ℝ) / 4) +
          |pertRhs1 a γ ρBar uBar α (fN₁ N ξ) (fN₂ N ξ) t - R₁ (t, ξ)| ∧
        |gN₂ N ξ - R₂ (t, ξ)| ≤ K_tail * (1 + (N : ℝ)) ^ (-(1 : ℝ) / 4) +
          |pertRhs2 a γ ρBar uBar α (fN₁ N ξ) (fN₂ N ξ) t - R₂ (t, ξ)| := by
      intro N ξ hξ
      obtain ⟨R₁_s, R₂_s, _, hv'1, hv'2, _, _, hR1_eq, hR2_eq, hR_en, _⟩ :=
        (hv_ode N ξ hξ).choose_spec
      have hR1_norm : ‖R₁_s‖ ≤ B_R := (pow_le_pow_iff_left₀ (norm_nonneg _) hBR two_ne_zero).1
        (by
          rw [Real.sq_sqrt (by positivity), le_div_iff₀ hc₁, mul_comm]
          exact (hequiv₁ _).trans
            (by linarith [periodicH1EnergySq_nonneg P R₂_s, hR_en,
              mul_le_mul_of_nonneg_left (hv_h2 N ξ hξ) hCrhs.le]))
      have hR2_norm : ‖R₂_s‖ ≤ B_R := (pow_le_pow_iff_left₀ (norm_nonneg _) hBR two_ne_zero).1
        (by
          rw [Real.sq_sqrt (by positivity), le_div_iff₀ hc₁, mul_comm]
          exact (hequiv₁ _).trans
            (by linarith [periodicH1EnergySq_nonneg P R₁_s, hR_en,
              mul_le_mul_of_nonneg_left (hv_h2 N ξ hξ) hCrhs.le]))
      have htail_bd (Rs : CircleSobolev 1 ℂ) (hRs : ‖Rs‖ ≤ B_R) :
          |realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 1) (projN 1 N Rs - Rs) t| ≤
            K_tail * (1 + (N : ℝ)) ^ (-(1 : ℝ) / 4) := by
        rw [← realToContinuousMap_inclusion P (by norm_num : (1 : ℝ) / 2 < 3 / 4)
          (by norm_num : (3 : ℝ) / 4 ≤ 1)]
        have h1 := abs_realToContinuousMap_le P (by norm_num : (1 : ℝ) / 2 < 3 / 4)
          (CircleSobolev.inclusion (by norm_num : (3 : ℝ) / 4 ≤ 1) (projN 1 N Rs - Rs)) t
        have h2 : ‖CircleSobolev.inclusion (by norm_num : (3 : ℝ) / 4 ≤ 1) (projN 1 N Rs - Rs)‖ ≤
            (1 + (N : ℝ)) ^ (-(1 : ℝ) / 4) * B_R := by
          have := norm_inclusion_sub_projN_le (by norm_num : (3 : ℝ) / 4 ≤ 1) N Rs
          have hneg : projN 1 N Rs - Rs = -(Rs - projN 1 N Rs) := (neg_sub _ _).symm
          rw [hneg, map_neg, norm_neg]
          simpa [show (3 : ℝ) / 4 - 1 = -(1 : ℝ) / 4 by norm_num] using
            this.trans (mul_le_mul_of_nonneg_left hRs (by positivity))
        have hK_le : circleEmbedConst (3 / 4) * B_R ≤ K_tail := by dsimp only [K_tail]; linarith
        calc |realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 3 / 4) _ t|
            ≤ circleEmbedConst (3 / 4) * ((1 + (N : ℝ)) ^ (-(1 : ℝ) / 4) * B_R) :=
              h1.trans (mul_le_mul_of_nonneg_left h2 hce34)
          _ = (circleEmbedConst (3 / 4) * B_R) * (1 + (N : ℝ)) ^ (-(1 : ℝ) / 4) := by ring
          _ ≤ K_tail * (1 + (N : ℝ)) ^ (-(1 : ℝ) / 4) :=
              mul_le_mul_of_nonneg_right hK_le (by positivity)
      have hg1_eq : gN₁ N ξ =
          realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 1) (projN 1 N R₁_s) t := by
        dsimp only [gN₁, ev1]; rw [← hv'_eq_F N ξ hξ]
        change realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 4)
          (trigPolyToSobolev 4 N (hv_ode N ξ hξ).choose.1) t = _
        rw [← realToContinuousMap_inclusion P (by norm_num : (1 : ℝ) / 2 < 1)
          (by norm_num : (1 : ℝ) ≤ 4)]
        congr 1; apply CircleSobolev.ext; funext k
        have hk0 := congrArg (fun w : CircleSobolev 0 ℂ ↦ w.coeff k) hv'1; simpa using hk0
      have hg2_eq : gN₂ N ξ =
          realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 1) (projN 1 N R₂_s) t := by
        dsimp only [gN₂, ev2]; rw [← hv'_eq_F N ξ hξ]
        change realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 4)
          (trigPolyToSobolev 4 N (hv_ode N ξ hξ).choose.2) t = _
        rw [← realToContinuousMap_inclusion P (by norm_num : (1 : ℝ) / 2 < 1)
          (by norm_num : (1 : ℝ) ≤ 4)]
        congr 1; apply CircleSobolev.ext; funext k
        have hk0 := congrArg (fun w : CircleSobolev 0 ℂ ↦ w.coeff k) hv'2; simpa using hk0
      have htri_step (Rs : CircleSobolev 1 ℂ) (g_val R_val : ℝ) (hRs : ‖Rs‖ ≤ B_R)
          (hg_eq : g_val = realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 1) (projN 1 N Rs) t) :
          |g_val - R_val| ≤ K_tail * (1 + (N : ℝ)) ^ (-(1 : ℝ) / 4) +
            |realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 1) Rs t - R_val| := by
        have hsub_t : realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 1) (projN 1 N Rs - Rs) t =
            g_val - realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 1) Rs t := by
          rw [realToContinuousMap_sub, hg_eq]
        have htri := abs_add_le
          (realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 1) (projN 1 N Rs - Rs) t)
          (realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 1) Rs t - R_val)
        rw [hsub_t, sub_add_sub_cancel] at htri
        have hbd := htail_bd Rs hRs
        rw [hsub_t] at hbd
        linarith
      exact ⟨by simpa only [hR1_eq t] using htri_step R₁_s (gN₁ N ξ) (R₁ (t, ξ)) hR1_norm hg1_eq,
        by simpa only [hR2_eq t] using htri_step R₂_s (gN₂ N ξ) (R₂ (t, ξ)) hR2_norm hg2_eq⟩
    refine ⟨fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩
    · obtain ⟨N₁, hN₁⟩ := (htail_rate.eventually (ge_mem_nhds (half_pos hε))).exists
      obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp
        (Metric.tendstoUniformlyOn_iff.mp hRN₁_unif (ε / 2) (half_pos hε))
      refine ⟨max N₁ N₂, fun N hN ξ hξ ↦ ?_⟩
      have h1 : K_tail * (1 + (N : ℝ)) ^ (-(1 : ℝ) / 4) ≤ ε / 2 :=
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (by positivity)
            (by exact_mod_cast Nat.add_le_add_left ((le_max_left _ _).trans hN) 1) (by norm_num))
          hKtail.le).trans hN₁
      have h2 : |pertRhs1 a γ ρBar uBar α (fN₁ N ξ) (fN₂ N ξ) t - R₁ (t, ξ)| ≤ ε / 2 := by
        have := hN₂ N ((le_max_right _ _).trans hN) (t, ξ) ⟨trivial, hξ⟩
        rw [Real.dist_eq, abs_sub_comm] at this; exact this.le
      linarith [(hgN_diff N ξ hξ).1]
    · obtain ⟨N₁, hN₁⟩ := (htail_rate.eventually (ge_mem_nhds (half_pos hε))).exists
      obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp
        (Metric.tendstoUniformlyOn_iff.mp hRN₂_unif (ε / 2) (half_pos hε))
      refine ⟨max N₁ N₂, fun N hN ξ hξ ↦ ?_⟩
      have h1 : K_tail * (1 + (N : ℝ)) ^ (-(1 : ℝ) / 4) ≤ ε / 2 :=
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (by positivity)
            (by exact_mod_cast Nat.add_le_add_left ((le_max_left _ _).trans hN) 1) (by norm_num))
          hKtail.le).trans hN₁
      have h2 : |pertRhs2 a γ ρBar uBar α (fN₁ N ξ) (fN₂ N ξ) t - R₂ (t, ξ)| ≤ ε / 2 := by
        have := hN₂ N ((le_max_right _ _).trans hN) (t, ξ) ⟨trivial, hξ⟩
        rw [Real.dist_eq, abs_sub_comm] at this; exact this.le
      linarith [(hgN_diff N ξ hξ).2]
  have hgN1_c : ∀ N, ContinuousOn (gN₁ N) (Icc 0 L) := fun N ↦
    ((ev1 N).continuous.comp (hF_lip N).1).comp_continuousOn (hv_cont N)
  have hgN2_c : ∀ N, ContinuousOn (gN₂ N) (Icc 0 L) := fun N ↦
    ((ev2 N).continuous.comp (hF_lip N).1).comp_continuousOn (hv_cont N)
  have hR1_slice_c : ContinuousOn (fun ξ ↦ R₁ (t, ξ)) (Icc 0 L) :=
    hR₁_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun ξ hξ ↦ ⟨trivial, hξ⟩
  have hR2_slice_c : ContinuousOn (fun ξ ↦ R₂ (t, ξ)) (Icc 0 L) :=
    hR₂_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun ξ hξ ↦ ⟨trivial, hξ⟩
  have ht_lhs1 : Tendsto (fun N ↦ fN₁ N x t - fN₁ N x₀ t) atTop (𝓝 (f₁ x t - f₁ x₀ t)) := by
    have hp_t (ξ : ℝ) (hξ : ξ ∈ Icc 0 L) : Tendsto (fun N ↦ fN₁ N ξ t) atTop (𝓝 (f₁ ξ t)) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      obtain ⟨N₀, hN₀⟩ := hu₁_conv (ε / 2) (half_pos hε)
      filter_upwards [eventually_ge_atTop N₀] with N hN
      rw [Real.dist_eq, hfN₁_eq]; exact (hN₀ N hN ξ hξ t).trans_lt (half_lt_self hε)
    exact (hp_t x hx).sub (hp_t x₀ hx₀)
  have ht_lhs2 : Tendsto (fun N ↦ fN₂ N x t - fN₂ N x₀ t) atTop (𝓝 (f₂ x t - f₂ x₀ t)) := by
    have hp_t (ξ : ℝ) (hξ : ξ ∈ Icc 0 L) : Tendsto (fun N ↦ fN₂ N ξ t) atTop (𝓝 (f₂ ξ t)) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      obtain ⟨N₀, hN₀⟩ := hu₂_conv (ε / 2) (half_pos hε)
      filter_upwards [eventually_ge_atTop N₀] with N hN
      rw [Real.dist_eq, hfN₂_eq]; exact (hN₀ N hN ξ hξ t).trans_lt (half_lt_self hε)
    exact (hp_t x hx).sub (hp_t x₀ hx₀)
  exact ⟨tendsto_nhds_unique ht_lhs1
      ((tendsto_intervalIntegral_of_uniform hx₀ hx gN₁ (fun ξ ↦ R₁ (t, ξ))
        hgN1_c hR1_slice_c hgN_unif.1).congr' (Eventually.of_forall fun N ↦ (hftc_N N).1.symm)),
    tendsto_nhds_unique ht_lhs2
      ((tendsto_intervalIntegral_of_uniform hx₀ hx gN₂ (fun ξ ↦ R₂ (t, ξ))
        hgN2_c hR2_slice_c hgN_unif.2).congr' (Eventually.of_forall fun N ↦ (hftc_N N).2.symm))⟩

/-- Existence of a $P$-periodic $C^1$ classical perturbation solution on `ℝ × [0, L]` anchored
at any spatial slice $x_0 \in [0, L]$, via the spectral Galerkin limit $N \to \infty$. -/
theorem exists_periodic_perturbation_from_slice {a γ L P ρBar uBar : ℝ} [hP : Fact (0 < P)]
    (ha : 0 < a) (hγ : 1 < γ) (hL : 0 < L) (hρBar : 0 < ρBar) (huBar : 0 < uBar)
    (hsnc : isenSoundSpeed a γ ρBar < uBar) {α : ℝ → ℝ} (hα : IsAdmissibleForcing P α) :
    ∃ δ : ℝ, δ > 0 ∧ ∃ C : ℝ, C > 0 ∧ ∃ C_rhs : ℝ, C_rhs > 0 ∧
      ∀ {x₀ : ℝ}, x₀ ∈ Icc 0 L →
      ∀ {a₀₁ a₀₂ : CircleSobolev 2 ℂ}, IsRealValued a₀₁ → IsRealValued a₀₂ →
        (periodicH2EnergySq P a₀₁ + periodicH2EnergySq P a₀₂) * Real.exp (C * L) ≤
          (δ / 2) ^ 2 →
        ∃ (u₁ u₂ : ℝ → CircleSobolev 2 ℂ) (m : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)),
          u₁ x₀ = a₀₁ ∧ u₂ x₀ = a₀₂ ∧
          (∀ x ∈ Icc 0 L, IsRealValued (u₁ x) ∧ IsRealValued (u₂ x)) ∧
          (∀ x ∈ Icc 0 L, periodicH2EnergySq P (u₁ x) + periodicH2EnergySq P (u₂ x) ≤
            (periodicH2EnergySq P a₀₁ + periodicH2EnergySq P a₀₂) * Real.exp (C * |x - x₀|)) ∧
          (∀ t x, m (t, x) = vec2OfComponents
            (realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 2) (u₁ x) t)
            (realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 2) (u₂ x) t)) ∧
          SatisfiesPerturbationPDEOn a γ ρBar uBar α (fullStripDomain L) m ∧
          (∀ p ∈ fullStripDomain L,
            let f₁ := realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 2) (u₁ p.2)
            let f₂ := realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 2) (u₂ p.2)
            (uBar - isenSoundSpeed a γ ρBar) / 2 ≤ pertLambda1 a γ ρBar uBar α f₁ f₂ p.1 ∧
            (uBar + isenSoundSpeed a γ ρBar) / 2 ≤ pertLambda2 a γ ρBar uBar α f₁ f₂ p.1) := by
  have hP0 := hP.out
  obtain ⟨δ, hδ, C, hC, C_rhs, hCrhs, C_L2, hCL2, hgal⟩ :=
    exists_galerkin_ode_family ha hγ hL hρBar huBar hsnc hα
  obtain ⟨c₁, _, hc₁, _, hequiv₁⟩ := exists_periodicH1EnergySq_equiv P
  obtain ⟨c₂, _, hc₂, _, hequiv₂⟩ := exists_periodicH2EnergySq_equiv P
  refine ⟨δ, hδ, C, hC, C_rhs, hCrhs, fun {x₀} hx₀ {a₀₁ a₀₂} ha₀₁ ha₀₂ hE₀_exp ↦ ?_⟩
  obtain ⟨v, hv_init, hv_cont, hv_h2, hv_ode, hv_cauchy⟩ := hgal hx₀ ha₀₁ ha₀₂ hE₀_exp
  let uN₁ : ℕ → ℝ → CircleSobolev 2 ℂ := fun N x ↦ trigPolyToSobolev 2 N (v N x).1
  let uN₂ : ℕ → ℝ → CircleSobolev 2 ℂ := fun N x ↦ trigPolyToSobolev 2 N (v N x).2
  have huN_inc1 : ∀ N x, CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) (uN₁ N x) =
      ((v N x).1 : CircleSobolev 0 ℂ) := fun N x ↦ inclusion_trigPolyToSobolev_zero (v N x).1
  have huN_inc2 : ∀ N x, CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) (uN₂ N x) =
      ((v N x).2 : CircleSobolev 0 ℂ) := fun N x ↦ inclusion_trigPolyToSobolev_zero (v N x).2
  obtain ⟨u₀₁, hu₀₁_tend, hu₀₁_bd⟩ := l2_limit_of_galerkin_cauchy fun N M hNM x hx ↦
    le_trans (le_add_of_nonneg_right (sq_nonneg _)) (hv_cauchy N M hNM x hx)
  obtain ⟨u₀₂, hu₀₂_tend, hu₀₂_bd⟩ := l2_limit_of_galerkin_cauchy fun N M hNM x hx ↦
    le_trans (le_add_of_nonneg_left (sq_nonneg _)) (hv_cauchy N M hNM x hx)
  let B : ℝ → ℝ := fun x ↦
    (periodicH2EnergySq P a₀₁ + periodicH2EnergySq P a₀₂) * Real.exp (C * |x - x₀|)
  have hB_le : ∀ x ∈ Icc 0 L, B x ≤ (δ / 2) ^ 2 := fun x hx ↦ by
    have habs : |x - x₀| ≤ L :=
      abs_sub_le_iff.mpr ⟨by linarith [hx.2, hx₀.1], by linarith [hx.1, hx₀.2]⟩
    calc B x ≤ (periodicH2EnergySq P a₀₁ + periodicH2EnergySq P a₀₂) * Real.exp (C * L) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left habs hC.le))
            (add_nonneg (periodicH2EnergySq_nonneg P a₀₁) (periodicH2EnergySq_nonneg P a₀₂))
      _ ≤ (δ / 2) ^ 2 := hE₀_exp
  have hex_u1 : ∀ x : ℝ, ∃ a : CircleSobolev 2 ℂ, x ∈ Icc 0 L →
      IsRealValued a ∧ CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) a = u₀₁ x ∧
      periodicH2EnergySq P a ≤ B x := fun x ↦ by
    by_cases hx : x ∈ Icc 0 L
    · obtain ⟨a, ha_real, ha_inc, ha_en⟩ := exists_h2_of_tendsto_h0_and_energy_le P
        (u := fun N ↦ uN₁ N x) (u0 := u₀₁ x) (B := B x)
        (fun N ↦ isRealValued_trigPolyToSobolev 2 N (v N x).1)
        (fun N ↦ by
          have h := hv_h2 N x hx; rw [galerkinH2EnergySq_def] at h
          linarith [periodicH2EnergySq_nonneg P (uN₂ N x)])
        (by simpa only [huN_inc1] using hu₀₁_tend x hx)
      exact ⟨a, fun _ ↦ ⟨ha_real, ha_inc, ha_en⟩⟩
    · exact ⟨0, fun h ↦ absurd h hx⟩
  have hex_u2 : ∀ x : ℝ, ∃ a : CircleSobolev 2 ℂ, x ∈ Icc 0 L →
      IsRealValued a ∧ CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) a = u₀₂ x ∧
      periodicH2EnergySq P a ≤ B x := fun x ↦ by
    by_cases hx : x ∈ Icc 0 L
    · obtain ⟨a, ha_real, ha_inc, ha_en⟩ := exists_h2_of_tendsto_h0_and_energy_le P
        (u := fun N ↦ uN₂ N x) (u0 := u₀₂ x) (B := B x)
        (fun N ↦ isRealValued_trigPolyToSobolev 2 N (v N x).2)
        (fun N ↦ by
          have h := hv_h2 N x hx; rw [galerkinH2EnergySq_def] at h
          linarith [periodicH2EnergySq_nonneg P (uN₁ N x)])
        (by simpa only [huN_inc2] using hu₀₂_tend x hx)
      exact ⟨a, fun _ ↦ ⟨ha_real, ha_inc, ha_en⟩⟩
    · exact ⟨0, fun h ↦ absurd h hx⟩
  let u₁ : ℝ → CircleSobolev 2 ℂ := fun x ↦ (hex_u1 x).choose
  let u₂ : ℝ → CircleSobolev 2 ℂ := fun x ↦ (hex_u2 x).choose
  have hu₁_init : u₁ x₀ = a₀₁ := by
    have h0 : Tendsto (fun N ↦ ((v N x₀).1 : CircleSobolev 0 ℂ)) atTop
        (𝓝 (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) a₀₁)) := by
      simpa only [hv_init, coe_projToTrigPoly] using
        tendsto_projN 0 (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) a₀₁)
    have hinc := ((hex_u1 x₀).choose_spec hx₀).2.1.trans (tendsto_nhds_unique (hu₀₁_tend x₀ hx₀) h0)
    exact CircleSobolev.ext (funext fun n ↦ by
      have := congrArg (fun w : CircleSobolev 0 ℂ ↦ w.coeff n) hinc
      simpa only [CircleSobolev.coeff_inclusion] using this)
  have hu₂_init : u₂ x₀ = a₀₂ := by
    have h0 : Tendsto (fun N ↦ ((v N x₀).2 : CircleSobolev 0 ℂ)) atTop
        (𝓝 (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) a₀₂)) := by
      simpa only [hv_init, coe_projToTrigPoly] using
        tendsto_projN 0 (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) a₀₂)
    have hinc := ((hex_u2 x₀).choose_spec hx₀).2.1.trans (tendsto_nhds_unique (hu₀₂_tend x₀ hx₀) h0)
    exact CircleSobolev.ext (funext fun n ↦ by
      have := congrArg (fun w : CircleSobolev 0 ℂ ↦ w.coeff n) hinc
      simpa only [CircleSobolev.coeff_inclusion] using this)
  have hsum_en : ∀ x ∈ Icc 0 L,
      periodicH2EnergySq P (u₁ x) + periodicH2EnergySq P (u₂ x) ≤ B x := fun x hx ↦ by
    have hcoeff1 : ∀ k : ℤ, Tendsto (fun N ↦ (uN₁ N x).coeff k) atTop (𝓝 ((u₁ x).coeff k)) :=
      fun k ↦ by
        have ht := ((CircleSobolev.coeffCLM (s := 0) (E := ℂ) k).continuous.tendsto (u₀₁ x)).comp
          (hu₀₁_tend x hx)
        have heq_k : (u₀₁ x).coeff k = (u₁ x).coeff k := by
          rw [← ((hex_u1 x).choose_spec hx).2.1, CircleSobolev.coeff_inclusion]
        simpa only [Function.comp_def, CircleSobolev.coeffCLM_apply, ← huN_inc1,
          CircleSobolev.coeff_inclusion, heq_k] using ht
    have hcoeff2 : ∀ k : ℤ, Tendsto (fun N ↦ (uN₂ N x).coeff k) atTop (𝓝 ((u₂ x).coeff k)) :=
      fun k ↦ by
        have ht := ((CircleSobolev.coeffCLM (s := 0) (E := ℂ) k).continuous.tendsto (u₀₂ x)).comp
          (hu₀₂_tend x hx)
        have heq_k : (u₀₂ x).coeff k = (u₂ x).coeff k := by
          rw [← ((hex_u2 x).choose_spec hx).2.1, CircleSobolev.coeff_inclusion]
        simpa only [Function.comp_def, CircleSobolev.coeffCLM_apply, ← huN_inc2,
          CircleSobolev.coeff_inclusion, heq_k] using ht
    have hhasSum (w : CircleSobolev 2 ℂ) : HasSum (fun k : ℤ ↦
        P * (1 + (2 * π * (k : ℝ) / P) ^ 2 + (2 * π * (k : ℝ) / P) ^ 4) * ‖w.coeff k‖ ^ 2)
        (periodicH2EnergySq P w) := by
      have hs := (((CircleSobolev.hasSum_norm_sq
          (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) w)).add
          (CircleSobolev.hasSum_norm_sq (CircleSobolev.derivative P (s := 0) (by norm_num)
            (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) w)))).add
          (CircleSobolev.hasSum_norm_sq (CircleSobolev.derivative P (s := 0) (by norm_num)
            (CircleSobolev.derivative P (s := 1) (by norm_num) w)))).mul_left P
      rw [← periodicH2EnergySq_def] at hs
      refine hs.congr_fun fun k ↦ ?_
      simp only [CircleSobolev.coeff_inclusion, CircleSobolev.coeff_derivative, mul_zero,
        CircleSobolev.weight_zero_left, one_mul, norm_smul]
      have hnorm : ‖(2 * (π : ℂ) * I * (k : ℂ) / (P : ℂ))‖ = 2 * π / P * |(k : ℝ)| := by
        simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, abs_of_pos hP0]; ring
      rw [hnorm]; have hk : (2 * π / P * |(k : ℝ)|) ^ 2 = (2 * π * (k : ℝ) / P) ^ 2 := by
        rw [mul_pow, sq_abs]; ring
      rw [show (2 * π * (k : ℝ) / P) ^ 4 = ((2 * π * (k : ℝ) / P) ^ 2) ^ 2 by ring, ← hk]; ring
    have hfin : ∀ S : Finset ℤ,
        ∑ k ∈ S, (P * (1 + (2 * π * (k : ℝ) / P) ^ 2 + (2 * π * (k : ℝ) / P) ^ 4) *
          ‖(u₁ x).coeff k‖ ^ 2 +
          P * (1 + (2 * π * (k : ℝ) / P) ^ 2 + (2 * π * (k : ℝ) / P) ^ 4) *
          ‖(u₂ x).coeff k‖ ^ 2) ≤ B x := fun S ↦
      le_of_tendsto (tendsto_finsetSum S fun k _ ↦
        (((hcoeff1 k).norm.pow 2).const_mul _).add (((hcoeff2 k).norm.pow 2).const_mul _))
        (Eventually.of_forall fun N ↦ by
          rw [Finset.sum_add_distrib]
          exact (add_le_add (sum_le_hasSum S (fun _ _ ↦ by positivity) (hhasSum (uN₁ N x)))
            (sum_le_hasSum S (fun _ _ ↦ by positivity) (hhasSum (uN₂ N x)))).trans
            (hv_h2 N x hx))
    exact le_of_tendsto ((hhasSum (u₁ x)).add (hhasSum (u₂ x))) (Eventually.of_forall hfin)
  have hu₁_conv := uniform_c1_slice_convergence P (uN := uN₁) (u := u₁)
    (by positivity : (0 : ℝ) ≤ (δ / 2) ^ 2) hCL2
    (fun N x hx ↦ by
      have h := hv_h2 N x hx
      rw [galerkinH2EnergySq_def] at h
      linarith [periodicH2EnergySq_nonneg P (uN₂ N x), hB_le x hx])
    (fun x hx ↦ ((hex_u1 x).choose_spec hx).2.2.trans (hB_le x hx))
    (fun N x hx ↦ by rw [((hex_u1 x).choose_spec hx).2.1, huN_inc1]; exact hu₀₁_bd N x hx)
  have hu₂_conv := uniform_c1_slice_convergence P (uN := uN₂) (u := u₂)
    (by positivity : (0 : ℝ) ≤ (δ / 2) ^ 2) hCL2
    (fun N x hx ↦ by
      have h := hv_h2 N x hx
      rw [galerkinH2EnergySq_def] at h
      linarith [periodicH2EnergySq_nonneg P (uN₁ N x), hB_le x hx])
    (fun x hx ↦ ((hex_u2 x).choose_spec hx).2.2.trans (hB_le x hx))
    (fun N x hx ↦ by rw [((hex_u2 x).choose_spec hx).2.1, huN_inc2]; exact hu₀₂_bd N x hx)
  let f₁ : ℝ → ℝ → ℝ := fun x t ↦ realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 2) (u₁ x) t
  let f₂ : ℝ → ℝ → ℝ := fun x t ↦ realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 2) (u₂ x) t
  let fN₁ : ℕ → ℝ → ℝ → ℝ := fun N x t ↦
    realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 4) (trigPolyToSobolev 4 N (v N x).1) t
  let fN₂ : ℕ → ℝ → ℝ → ℝ := fun N x t ↦
    realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 4) (trigPolyToSobolev 4 N (v N x).2) t
  have hfN₁_eq : ∀ N x t, fN₁ N x t =
      realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 2) (uN₁ N x) t := fun N x t ↦ by
    dsimp only [fN₁, uN₁]
    rw [← inclusion_trigPolyToSobolev (by norm_num : (2 : ℝ) ≤ 4) N (v N x).1,
      realToContinuousMap_inclusion]
  have hfN₂_eq : ∀ N x t, fN₂ N x t =
      realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 2) (uN₂ N x) t := fun N x t ↦ by
    dsimp only [fN₂, uN₂]
    rw [← inclusion_trigPolyToSobolev (by norm_num : (2 : ℝ) ≤ 4) N (v N x).2,
      realToContinuousMap_inclusion]
  have hfN₁_unif : TendstoUniformlyOn (fun N (p : ℝ × ℝ) ↦ fN₁ N p.2 p.1)
      (fun p : ℝ × ℝ ↦ f₁ p.2 p.1) atTop (fullStripDomain L) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    obtain ⟨N₀, hN₀⟩ := hu₁_conv.1 (ε / 2) (half_pos hε)
    filter_upwards [eventually_ge_atTop N₀] with N hN p hp
    rw [Real.dist_eq, abs_sub_comm, hfN₁_eq]
    exact (hN₀ N hN p.2 hp.2 p.1).trans_lt (half_lt_self hε)
  have hfN₂_unif : TendstoUniformlyOn (fun N (p : ℝ × ℝ) ↦ fN₂ N p.2 p.1)
      (fun p : ℝ × ℝ ↦ f₂ p.2 p.1) atTop (fullStripDomain L) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    obtain ⟨N₀, hN₀⟩ := hu₂_conv.1 (ε / 2) (half_pos hε)
    filter_upwards [eventually_ge_atTop N₀] with N hN p hp
    rw [Real.dist_eq, abs_sub_comm, hfN₂_eq]
    exact (hN₀ N hN p.2 hp.2 p.1).trans_lt (half_lt_self hε)
  have hdfN₁_unif : TendstoUniformlyOn (fun N (p : ℝ × ℝ) ↦ deriv (fN₁ N p.2) p.1)
      (fun p : ℝ × ℝ ↦ deriv (f₁ p.2) p.1) atTop (fullStripDomain L) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    obtain ⟨N₀, hN₀⟩ := hu₁_conv.2 (ε / 2) (half_pos hε)
    filter_upwards [eventually_ge_atTop N₀] with N hN p hp
    have heq : fN₁ N p.2 = realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 2) (uN₁ N p.2) :=
      funext (hfN₁_eq N p.2)
    rw [Real.dist_eq, abs_sub_comm, heq]
    exact (hN₀ N hN p.2 hp.2 p.1).trans_lt (half_lt_self hε)
  have hdfN₂_unif : TendstoUniformlyOn (fun N (p : ℝ × ℝ) ↦ deriv (fN₂ N p.2) p.1)
      (fun p : ℝ × ℝ ↦ deriv (f₂ p.2) p.1) atTop (fullStripDomain L) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    obtain ⟨N₀, hN₀⟩ := hu₂_conv.2 (ε / 2) (half_pos hε)
    filter_upwards [eventually_ge_atTop N₀] with N hN p hp
    have heq : fN₂ N p.2 = realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 2) (uN₂ N p.2) :=
      funext (hfN₂_eq N p.2)
    rw [Real.dist_eq, abs_sub_comm, heq]
    exact (hN₀ N hN p.2 hp.2 p.1).trans_lt (half_lt_self hε)
  have hf₁_cont : ContinuousOn (fun p : ℝ × ℝ ↦ f₁ p.2 p.1) (fullStripDomain L) :=
    hfN₁_unif.continuousOn (Eventually.of_forall fun N ↦
      continuousOn_realToContinuousMap_slice P _
        ((trigPolyToSobolev 4 N).continuous.comp_continuousOn
          (continuous_fst.comp_continuousOn (hv_cont N)))).frequently
  have hf₂_cont : ContinuousOn (fun p : ℝ × ℝ ↦ f₂ p.2 p.1) (fullStripDomain L) :=
    hfN₂_unif.continuousOn (Eventually.of_forall fun N ↦
      continuousOn_realToContinuousMap_slice P _
        ((trigPolyToSobolev 4 N).continuous.comp_continuousOn
          (continuous_snd.comp_continuousOn (hv_cont N)))).frequently
  have hdf₁_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (f₁ p.2) p.1) (fullStripDomain L) :=
    hdfN₁_unif.continuousOn (Eventually.of_forall fun N ↦ by
      have heq : (fun p : ℝ × ℝ ↦ deriv (fN₁ N p.2) p.1) = fun p : ℝ × ℝ ↦
          realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 3)
            (CircleSobolev.derivative P (s := 3) (by norm_num) (trigPolyToSobolev 4 N (v N p.2).1))
            p.1 := funext fun p ↦ (contDiff_three_of_four P _).2.1 ▸ rfl
      rw [heq]
      exact continuousOn_realToContinuousMap_slice P _
        (((CircleSobolev.derivative P (s := 3) (by norm_num)).continuous.comp
          (trigPolyToSobolev 4 N).continuous).comp_continuousOn
          (continuous_fst.comp_continuousOn (hv_cont N)))).frequently
  have hdf₂_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (f₂ p.2) p.1) (fullStripDomain L) :=
    hdfN₂_unif.continuousOn (Eventually.of_forall fun N ↦ by
      have heq : (fun p : ℝ × ℝ ↦ deriv (fN₂ N p.2) p.1) = fun p : ℝ × ℝ ↦
          realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 3)
            (CircleSobolev.derivative P (s := 3) (by norm_num) (trigPolyToSobolev 4 N (v N p.2).2))
            p.1 := funext fun p ↦ (contDiff_three_of_four P _).2.1 ▸ rfl
      rw [heq]
      exact continuousOn_realToContinuousMap_slice P _
        (((CircleSobolev.derivative P (s := 3) (by norm_num)).continuous.comp
          (trigPolyToSobolev 4 N).continuous).comp_continuousOn
          (continuous_snd.comp_continuousOn (hv_cont N)))).frequently
  let lamMin : ℝ := (uBar - isenSoundSpeed a γ ρBar) / 2
  have hlamMin : 0 < lamMin := half_pos (sub_pos.mpr hsnc)
  have hγ_ne' : γ ≠ 1 := by linarith
  have hlam_lb : ∀ p ∈ fullStripDomain L,
      lamMin ≤ pertLambda1 a γ ρBar uBar α (f₁ p.2) (f₂ p.2) p.1 ∧
      (uBar + isenSoundSpeed a γ ρBar) / 2 ≤ pertLambda2 a γ ρBar uBar α (f₁ p.2) (f₂ p.2) p.1 := by
    intro p hp
    have ht1 : Tendsto (fun N ↦ fN₁ N p.2 p.1) atTop (𝓝 (f₁ p.2 p.1)) :=
      hfN₁_unif.tendsto_at hp
    have ht2 : Tendsto (fun N ↦ fN₂ N p.2 p.1) atTop (𝓝 (f₂ p.2 p.1)) :=
      hfN₂_unif.tendsto_at hp
    have hcont1 : Continuous fun q : ℝ × ℝ ↦
        bgVelocity uBar α p.1 - isenSoundSpeed a γ ρBar +
          ((γ + 1) / 2) * q.1 - ((γ - 3) / 2) * q.2 :=
      (continuous_const.add (continuous_const.mul continuous_fst)).sub
        (continuous_const.mul continuous_snd)
    have hcont2 : Continuous fun q : ℝ × ℝ ↦
        bgVelocity uBar α p.1 + isenSoundSpeed a γ ρBar +
          ((3 - γ) / 2) * q.1 + ((γ + 1) / 2) * q.2 :=
      (continuous_const.add (continuous_const.mul continuous_fst)).add
        (continuous_const.mul continuous_snd)
    have hl1_N : ∀ N, lamMin ≤ pertLambda1 a γ ρBar uBar α (fN₁ N p.2) (fN₂ N p.2) p.1 :=
      fun N ↦ ((hv_ode N p.2 hp.2).choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2.2 p.1).1
    have hl2_N : ∀ N, (uBar + isenSoundSpeed a γ ρBar) / 2 ≤
        pertLambda2 a γ ρBar uBar α (fN₁ N p.2) (fN₂ N p.2) p.1 :=
      fun N ↦ ((hv_ode N p.2 hp.2).choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2.2 p.1).2
    refine ⟨?_, ?_⟩
    · rw [pertLambda1_eq hγ_ne']
      exact ge_of_tendsto ((hcont1.tendsto (f₁ p.2 p.1, f₂ p.2 p.1)).comp (ht1.prodMk_nhds ht2))
        (Eventually.of_forall fun N ↦ by
          dsimp only [Function.comp_def]; rw [← pertLambda1_eq hγ_ne']; exact hl1_N N)
    · rw [pertLambda2_eq hγ_ne']
      exact ge_of_tendsto ((hcont2.tendsto (f₁ p.2 p.1, f₂ p.2 p.1)).comp (ht1.prodMk_nhds ht2))
        (Eventually.of_forall fun N ↦ by
          dsimp only [Function.comp_def]; rw [← pertLambda2_eq hγ_ne']; exact hl2_N N)
  let R₁ : ℝ × ℝ → ℝ := fun p ↦ pertRhs1 a γ ρBar uBar α (f₁ p.2) (f₂ p.2) p.1
  let R₂ : ℝ × ℝ → ℝ := fun p ↦ pertRhs2 a γ ρBar uBar α (f₁ p.2) (f₂ p.2) p.1
  have hbg_cont : Continuous (bgVelocity uBar α) :=
    (Real.continuous_exp.comp (contDiff_forcingIntegral hα.contDiff).continuous).mul
      continuous_const
  have hcont_rhs (lam df : ℝ × ℝ → ℝ) (hlam_c : ContinuousOn lam (fullStripDomain L))
      (hlam_pos : ∀ p ∈ fullStripDomain L, 0 < lam p)
      (hdf_c : ContinuousOn df (fullStripDomain L)) : ContinuousOn (fun p ↦
        -(1 / lam p) * df p + α p.1 / 2 * (1 / lam p) * (f₁ p.2 p.1 + f₂ p.2 p.1))
        (fullStripDomain L) := by
    have hinv := (continuousOn_const (c := (1 : ℝ))).div hlam_c fun p hp ↦ (hlam_pos p hp).ne'
    exact (hinv.neg.mul hdf_c).add
      ((((hα.continuous.comp continuous_fst).continuousOn.div_const 2).mul hinv).mul
        (hf₁_cont.add hf₂_cont))
  have hR₁_cont : ContinuousOn R₁ (fullStripDomain L) :=
    hcont_rhs _ _ (by
      simp only [pertLambda1_eq hγ_ne']
      exact (((hbg_cont.comp continuous_fst).continuousOn.sub continuousOn_const).add
        (continuousOn_const.mul hf₁_cont)).sub (continuousOn_const.mul hf₂_cont))
      (fun p hp ↦ lt_of_lt_of_le hlamMin (hlam_lb p hp).1) hdf₁_cont
  have hR₂_cont : ContinuousOn R₂ (fullStripDomain L) := by
    have hc_nn : 0 ≤ isenSoundSpeed a γ ρBar := (isenSoundSpeed_pos ha (by linarith) hρBar).le
    exact hcont_rhs _ _ (by
      simp only [pertLambda2_eq hγ_ne']
      exact (((hbg_cont.comp continuous_fst).continuousOn.add continuousOn_const).add
        (continuousOn_const.mul hf₁_cont)).add (continuousOn_const.mul hf₂_cont))
      (fun p hp ↦ by have := (hlam_lb p hp).2; linarith) hdf₂_cont
  let B₀ : ℝ := Real.sqrt ((δ / 2) ^ 2 / c₂)
  have hB0_nn : 0 ≤ B₀ := Real.sqrt_nonneg _
  have hce2 : 0 ≤ circleEmbedConst 2 := circleEmbedConst_nonneg 2
  have hce1 : 0 ≤ circleEmbedConst 1 := circleEmbedConst_nonneg 1
  let M_f : ℝ := circleEmbedConst 2 * B₀ + 1
  let M_df : ℝ := circleEmbedConst 1 * (2 * π / P) * B₀ + 1
  have hf_bd : ∀ N, ∀ x ∈ Icc 0 L, ∀ t : ℝ, |fN₁ N x t| ≤ M_f ∧ |fN₂ N x t| ≤ M_f ∧
      |deriv (fN₁ N x) t| ≤ M_df ∧ |deriv (fN₂ N x) t| ≤ M_df ∧
      |f₁ x t| ≤ M_f ∧ |f₂ x t| ≤ M_f ∧ |deriv (f₁ x) t| ≤ M_df ∧ |deriv (f₂ x) t| ≤ M_df :=
    fun N x hx t ↦ by
      have hB0 : 0 ≤ (δ / 2) ^ 2 / c₂ := by positivity
      have hnN1 : ‖uN₁ N x‖ ≤ B₀ := (pow_le_pow_iff_left₀ (norm_nonneg _) hB0_nn
        two_ne_zero).1 (by
          rw [Real.sq_sqrt hB0, le_div_iff₀ hc₂, mul_comm]
          have h := hv_h2 N x hx; rw [galerkinH2EnergySq_def] at h
          exact (hequiv₂ _).1.trans
            (by linarith [periodicH2EnergySq_nonneg P (uN₂ N x), hB_le x hx]))
      have hnN2 : ‖uN₂ N x‖ ≤ B₀ := (pow_le_pow_iff_left₀ (norm_nonneg _) hB0_nn
        two_ne_zero).1 (by
          rw [Real.sq_sqrt hB0, le_div_iff₀ hc₂, mul_comm]
          have h := hv_h2 N x hx; rw [galerkinH2EnergySq_def] at h
          exact (hequiv₂ _).1.trans
            (by linarith [periodicH2EnergySq_nonneg P (uN₁ N x), hB_le x hx]))
      have hnu1 : ‖u₁ x‖ ≤ B₀ := (pow_le_pow_iff_left₀ (norm_nonneg _) hB0_nn
        two_ne_zero).1 (by
          rw [Real.sq_sqrt hB0, le_div_iff₀ hc₂, mul_comm]
          exact (hequiv₂ _).1.trans (((hex_u1 x).choose_spec hx).2.2.trans (hB_le x hx)))
      have hnu2 : ‖u₂ x‖ ≤ B₀ := (pow_le_pow_iff_left₀ (norm_nonneg _) hB0_nn
        two_ne_zero).1 (by
          rw [Real.sq_sqrt hB0, le_div_iff₀ hc₂, mul_comm]
          exact (hequiv₂ _).1.trans (((hex_u2 x).choose_spec hx).2.2.trans (hB_le x hx)))
      have b0 (w : CircleSobolev 2 ℂ) (hw : ‖w‖ ≤ B₀) :
          |realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 2) w t| ≤ M_f := by
        have := (abs_realToContinuousMap_le P (by norm_num : (1 : ℝ) / 2 < 2) w t).trans
          (mul_le_mul_of_nonneg_left hw hce2)
        dsimp only [M_f]; linarith
      have b1 (w : CircleSobolev 2 ℂ) (hw : ‖w‖ ≤ B₀) :
          |deriv (realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 2) w) t| ≤ M_df := by
        rw [(hasDerivAt_realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 1)
          (by norm_num : (1 : ℝ) + 1 ≤ 2) w t).deriv]
        have := (abs_realToContinuousMap_le P (by norm_num : (1 : ℝ) / 2 < 1)
          (CircleSobolev.derivative P (s := 1) (by norm_num) w) t).trans
          (mul_le_mul_of_nonneg_left
            ((CircleSobolev.norm_derivative_le P (by norm_num : (1 : ℝ) + 1 ≤ 2) w).trans
              (mul_le_mul_of_nonneg_left hw (by positivity))) hce1)
        dsimp only [M_df]; linarith
      have heq1 : fN₁ N x = realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 2) (uN₁ N x) :=
        funext (hfN₁_eq N x)
      have heq2 : fN₂ N x = realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 2) (uN₂ N x) :=
        funext (hfN₂_eq N x)
      rw [heq1, heq2]
      exact ⟨b0 _ hnN1, b0 _ hnN2, b1 _ hnN1, b1 _ hnN2, b0 _ hnu1, b0 _ hnu2, b1 _ hnu1, b1 _ hnu2⟩
  have hMf : 0 ≤ M_f := by dsimp only [M_f]; positivity
  have hMdf : 0 ≤ M_df := by dsimp only [M_df]; positivity
  have hval1_unif : ∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ x ∈ Icc 0 L, ∀ t : ℝ,
      |fN₁ N x t - f₁ x t| ≤ ε := fun ε hε ↦ by
    obtain ⟨N₀, hN₀⟩ := hu₁_conv.1 ε hε
    exact ⟨N₀, fun N hN x hx t ↦ by rw [hfN₁_eq]; exact hN₀ N hN x hx t⟩
  have hval2_unif : ∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ x ∈ Icc 0 L, ∀ t : ℝ,
      |fN₂ N x t - f₂ x t| ≤ ε := fun ε hε ↦ by
    obtain ⟨N₀, hN₀⟩ := hu₂_conv.1 ε hε
    exact ⟨N₀, fun N hN x hx t ↦ by rw [hfN₂_eq]; exact hN₀ N hN x hx t⟩
  have hder1_unif : ∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ p ∈ fullStripDomain L,
      |deriv (fN₁ N p.2) p.1 - deriv (f₁ p.2) p.1| ≤ ε := fun ε hε ↦ by
    obtain ⟨N₀, hN₀⟩ := hu₁_conv.2 ε hε
    exact ⟨N₀, fun N hN p hp ↦ by
      have heq : fN₁ N p.2 = realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 2) (uN₁ N p.2) :=
        funext (hfN₁_eq N p.2)
      rw [heq]; exact hN₀ N hN p.2 hp.2 p.1⟩
  have hder2_unif : ∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ p ∈ fullStripDomain L,
      |deriv (fN₂ N p.2) p.1 - deriv (f₂ p.2) p.1| ≤ ε := fun ε hε ↦ by
    obtain ⟨N₀, hN₀⟩ := hu₂_conv.2 ε hε
    exact ⟨N₀, fun N hN p hp ↦ by
      have heq : fN₂ N p.2 = realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 2) (uN₂ N p.2) :=
        funext (hfN₂_eq N p.2)
      rw [heq]; exact hN₀ N hN p.2 hp.2 p.1⟩
  have hRN₁_unif : TendstoUniformlyOn
      (fun N (p : ℝ × ℝ) ↦ pertRhs1 a γ ρBar uBar α (fN₁ N p.2) (fN₂ N p.2) p.1)
      R₁ atTop (fullStripDomain L) := by
    have hγ_ne : γ ≠ 1 := by linarith
    let K_l : ℝ := |(γ + 1) / 2| + |(γ - 3) / 2| + 1
    have hKl : 0 < K_l := by dsimp only [K_l]; positivity
    simpa only [pertRhs1_def, R₁] using
      tendstoUniformlyOn_pertRhs_of_unif_c1 hlamMin hMf hMdf hα
        (fun N p hp ↦ (abs_add_le _ _).trans
          (by linarith [(hf_bd N p.2 hp.2 p.1).1, (hf_bd N p.2 hp.2 p.1).2.1]))
        (fun N p hp ↦
          ((hv_ode N p.2 hp.2).choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2.2 p.1).1)
        (fun p hp ↦ (hlam_lb p hp).1)
        (fun ε hε ↦ by
          obtain ⟨N₁, hN₁⟩ := hval1_unif (ε / K_l) (div_pos hε hKl)
          obtain ⟨N₂, hN₂⟩ := hval2_unif (ε / K_l) (div_pos hε hKl)
          refine ⟨max N₁ N₂, fun N hN p hp ↦ ?_⟩
          rw [pertLambda1_eq hγ_ne, pertLambda1_eq hγ_ne]
          have heq : (bgVelocity uBar α p.1 - isenSoundSpeed a γ ρBar +
                ((γ + 1) / 2) * fN₁ N p.2 p.1 - ((γ - 3) / 2) * fN₂ N p.2 p.1) -
              (bgVelocity uBar α p.1 - isenSoundSpeed a γ ρBar +
                ((γ + 1) / 2) * f₁ p.2 p.1 - ((γ - 3) / 2) * f₂ p.2 p.1) =
              ((γ + 1) / 2) * (fN₁ N p.2 p.1 - f₁ p.2 p.1) -
                ((γ - 3) / 2) * (fN₂ N p.2 p.1 - f₂ p.2 p.1) := by ring
          rw [heq]
          have hd1 := hN₁ N ((le_max_left _ _).trans hN) p.2 hp.2 p.1
          have hd2 := hN₂ N ((le_max_right _ _).trans hN) p.2 hp.2 p.1
          have htri := abs_sub (((γ + 1) / 2) * (fN₁ N p.2 p.1 - f₁ p.2 p.1))
            (((γ - 3) / 2) * (fN₂ N p.2 p.1 - f₂ p.2 p.1))
          rw [abs_mul, abs_mul] at htri
          calc |((γ + 1) / 2) * (fN₁ N p.2 p.1 - f₁ p.2 p.1) -
                  ((γ - 3) / 2) * (fN₂ N p.2 p.1 - f₂ p.2 p.1)|
              ≤ |(γ + 1) / 2| * (ε / K_l) + |(γ - 3) / 2| * (ε / K_l) := by
                nlinarith [abs_nonneg ((γ + 1) / 2), abs_nonneg ((γ - 3) / 2)]
            _ ≤ K_l * (ε / K_l) := by dsimp only [K_l]; nlinarith [show 0 ≤ ε / K_l by positivity]
            _ = ε := mul_div_cancel₀ ε hKl.ne')
        hval1_unif hval2_unif (fun N p hp ↦ (hf_bd N p.2 hp.2 p.1).2.2.1) hder1_unif
  have hRN₂_unif : TendstoUniformlyOn
      (fun N (p : ℝ × ℝ) ↦ pertRhs2 a γ ρBar uBar α (fN₁ N p.2) (fN₂ N p.2) p.1)
      R₂ atTop (fullStripDomain L) := by
    have hc_nn : 0 ≤ isenSoundSpeed a γ ρBar := (isenSoundSpeed_pos ha (by linarith) hρBar).le
    have hγ_ne : γ ≠ 1 := by linarith
    let K_l : ℝ := |(3 - γ) / 2| + |(γ + 1) / 2| + 1
    have hKl : 0 < K_l := by dsimp only [K_l]; positivity
    simpa only [pertRhs2_def, R₂] using
      tendstoUniformlyOn_pertRhs_of_unif_c1 hlamMin hMf hMdf hα
        (fun N p hp ↦ (abs_add_le _ _).trans
          (by linarith [(hf_bd N p.2 hp.2 p.1).1, (hf_bd N p.2 hp.2 p.1).2.1]))
        (fun N p hp ↦ by
          have :=
            ((hv_ode N p.2 hp.2).choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2.2 p.1).2
          dsimp only [lamMin]; linarith)
        (fun p hp ↦ by have := (hlam_lb p hp).2; dsimp only [lamMin]; linarith)
        (fun ε hε ↦ by
          obtain ⟨N₁, hN₁⟩ := hval1_unif (ε / K_l) (div_pos hε hKl)
          obtain ⟨N₂, hN₂⟩ := hval2_unif (ε / K_l) (div_pos hε hKl)
          refine ⟨max N₁ N₂, fun N hN p hp ↦ ?_⟩
          rw [pertLambda2_eq hγ_ne, pertLambda2_eq hγ_ne]
          have heq : (bgVelocity uBar α p.1 + isenSoundSpeed a γ ρBar +
                ((3 - γ) / 2) * fN₁ N p.2 p.1 + ((γ + 1) / 2) * fN₂ N p.2 p.1) -
              (bgVelocity uBar α p.1 + isenSoundSpeed a γ ρBar +
                ((3 - γ) / 2) * f₁ p.2 p.1 + ((γ + 1) / 2) * f₂ p.2 p.1) =
              ((3 - γ) / 2) * (fN₁ N p.2 p.1 - f₁ p.2 p.1) +
                ((γ + 1) / 2) * (fN₂ N p.2 p.1 - f₂ p.2 p.1) := by ring
          rw [heq]
          have hd1 := hN₁ N ((le_max_left _ _).trans hN) p.2 hp.2 p.1
          have hd2 := hN₂ N ((le_max_right _ _).trans hN) p.2 hp.2 p.1
          have htri := abs_add_le (((3 - γ) / 2) * (fN₁ N p.2 p.1 - f₁ p.2 p.1))
            (((γ + 1) / 2) * (fN₂ N p.2 p.1 - f₂ p.2 p.1))
          rw [abs_mul, abs_mul] at htri
          calc |((3 - γ) / 2) * (fN₁ N p.2 p.1 - f₁ p.2 p.1) +
                  ((γ + 1) / 2) * (fN₂ N p.2 p.1 - f₂ p.2 p.1)|
              ≤ |(3 - γ) / 2| * (ε / K_l) + |(γ + 1) / 2| * (ε / K_l) := by
                nlinarith [abs_nonneg ((3 - γ) / 2), abs_nonneg ((γ + 1) / 2)]
            _ ≤ K_l * (ε / K_l) := by dsimp only [K_l]; nlinarith [show 0 ≤ ε / K_l by positivity]
            _ = ε := mul_div_cancel₀ ε hKl.ne')
        hval1_unif hval2_unif (fun N p hp ↦ (hf_bd N p.2 hp.2 p.1).2.2.2.1) hder2_unif
  have hint_id := integral_eq_of_galerkin_limit ha hγ hρBar hsnc hx₀ hδ hCrhs hc₁
    (fun w ↦ (hequiv₁ w).1) hα hv_cont (fun N x hx ↦ (hv_h2 N x hx).trans (hB_le x hx))
    hv_ode hu₁_conv.1 hu₂_conv.1 hR₁_cont hR₂_cont hRN₁_unif hRN₂_unif
  exact ⟨u₁, u₂,
    fun p ↦ vec2OfComponents
      (realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 2) (u₁ p.2) p.1)
      (realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 2) (u₂ p.2) p.1),
    hu₁_init, hu₂_init,
    fun x hx ↦ ⟨((hex_u1 x).choose_spec hx).1, ((hex_u2 x).choose_spec hx).1⟩,
    hsum_en, fun t x ↦ rfl,
    satisfiesPerturbationPDEOn_of_integral_eq ha hγ hL hρBar hsnc hx₀
      hdf₁_cont hdf₂_cont hR₁_cont hR₂_cont hlam_lb hint_id,
    hlam_lb⟩

end GalerkinPassageToLimit

end Papers.arxiv_2207_09116

end
