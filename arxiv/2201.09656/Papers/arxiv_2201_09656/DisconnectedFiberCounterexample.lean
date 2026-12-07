module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Benfenati, Alessio Marta, "A
   singular Riemannian geometry approach to Deep Neural Networks I. Theoretical foundations",
   arXiv:2201.09656 (v2), https://arxiv.org/abs/2201.09656. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_09656.ChainFramework
public import Papers.arxiv_2201_09656.DisconnectedFiberSetup
public import Papers.arxiv_2201_09656.QuotientGeometry
public import Papers.arxiv_2201_09656.SmoothLayer

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Non-Manifold Metric Quotient Counterexample (`disconnectedFiberSigmoidNet`)

This module proves that the metric identification quotient $M_0 / {\sim_0}$ of the full-rank
submersion network `disconnectedFiberSigmoidNet` exhibits a three-way branching point at
$[p_m]_0 = [p_p]_0$ and therefore admits no topological (or smooth) manifold structure of any
dimension $d : \mathbb{N}$, refuting Proposition 6 (`\label{prop:characterization_of_quotient}`) in
Section 4 of Alessandro Benfenati and Alessio Marta, *A singular Riemannian geometry approach to
Deep Neural Networks I. Theoretical foundations* (`arXiv:2201.09656v2`).

## Main declarations

* `Papers.«arxiv-2201.09656».disconnectedFiberSigmoidNet_not_isManifold_metricQuotient`: proof that
  `ChartedSpace (EuclideanSpace ℝ (Fin d))` on
  `disconnectedFiberSigmoidNet.toManifoldChain.MetricQuotient 0` is empty for every
  $d : \mathbb{N}$.

## Source correspondence

* `\label{prop:characterization_of_quotient}` (Proposition 6) counterexample:
  `disconnectedFiberSigmoidNet_not_isManifold_metricQuotient`.
-/

public noncomputable section

open Bundle Filter Function Manifold MeasureTheory Set Topology
open scoped ContDiff ENNReal Manifold Topology

namespace Papers.arxiv_2201_09656

private def clamp01 (s : ℝ) : ℝ := max 0 (min 1 s)
private theorem clamp01_mem (s : ℝ) : clamp01 s ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
private theorem clamp01_of_mem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : clamp01 s = s := by
  simp [clamp01, min_eq_right hs.2, max_eq_right hs.1]

private theorem two_mul_sigmoid_neg_two_lt_half : 2 * Real.sigmoid (-2) < 1 / 2 := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h4 : (4 : ℝ) ≤ Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
  rw [Real.sigmoid_def, neg_neg, ← div_eq_mul_inv,
    div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
  linarith

private theorem fiberPathEquiv_affine_const (p q : openUnitCube 3)
    (ha : 8 * p.1 0 - p.1 1 - 6 = 8 * q.1 0 - q.1 1 - 6)
    (hb : -8 * p.1 0 - p.1 2 + 2 = -8 * q.1 0 - q.1 2 + 2) :
    disconnectedFiberSigmoidNet.toManifoldChain.FiberPathEquiv 0 p q := by
  let C := disconnectedFiberSigmoidNet.toManifoldChain
  let z : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦ (1 - s) • p.1 + s • q.1
  have hz_mem : ∀ s ∈ Icc (0 : ℝ) 1, z s ∈ openUnitCube 3 := fun s hs i ↦ by
    change (1 - s) * p.1 i + s * q.1 i ∈ Ioo (0 : ℝ) 1
    obtain ⟨hp_lo, hp_hi⟩ := p.2 i; obtain ⟨hq_lo, hq_hi⟩ := q.2 i
    rcases eq_or_lt_of_le hs.1 with rfl | hs0
    · exact ⟨by simpa using hp_lo, by simpa using hp_hi⟩
    · exact ⟨by linarith [mul_nonneg (sub_nonneg.mpr hs.2) hp_lo.le, mul_pos hs0 hq_lo],
        by linarith [mul_le_mul_of_nonneg_left hp_hi.le (sub_nonneg.mpr hs.2),
          mul_lt_mul_of_pos_left hq_hi hs0]⟩
  let γ_open : ℝ → openUnitCube 3 := fun s ↦ ⟨z (clamp01 s), hz_mem (clamp01 s) (clamp01_mem s)⟩
  let γ : ℝ → C.manifold 0 := γ_open
  have hγ_smooth : ContMDiffOn 𝓘(ℝ) (eucModel (C.dim 0)) 1 γ (Icc 0 1) := by
    change ContMDiffOn 𝓘(ℝ) (eucModel 3) 1 γ_open (Icc 0 1)
    rw [← TauCeti.ContMDiffOn.subtypeVal_comp_iff (openUnitCube 3)]
    have hz_smooth : ContDiff ℝ ∞ z :=
      ((contDiff_const.sub contDiff_id).smul contDiff_const).add (contDiff_id.smul contDiff_const)
    exact (hz_smooth.contMDiff.contMDiffOn.of_le (by simp)).congr fun s hs ↦ by
      simp [γ_open, clamp01_of_mem hs]
  let px : C.manifold 0 := p; let qx : C.manifold 0 := q
  change C.FiberPathEquiv 0 px qx
  rw [C.fiberPathEquiv_def]
  refine ⟨γ, TauCeti.Manifold.IsPiecewiseContMDiffOn.of_contMDiffOn zero_lt_one hγ_smooth,
    Subtype.ext (by change z (clamp01 0) = p.1; simp [clamp01, z]),
    Subtype.ext (by
      change z (clamp01 1) = q.1; rw [clamp01_of_mem ⟨zero_le_one, le_rfl⟩]; simp [z]),
    fun s hs ↦ ?_⟩
  rw [C.tailMap_zero]; apply Subtype.ext; ext k; fin_cases k
  change (sigOut1 (C.networkMap (γ s))).1 0 = (sigOut1 (C.networkMap px)).1 0
  rw [disconnectedFiberSigmoidNet_networkMap_coord, disconnectedFiberSigmoidNet_networkMap_coord]
  congr 1; change sigmoidHiddenSum (z (clamp01 s)) = sigmoidHiddenSum p.1
  rw [clamp01_of_mem hs, sigmoidHiddenSum_def, sigmoidHiddenSum_def]
  simp only [z, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [show 8 * ((1 - s) * p.1 0 + s * q.1 0) - ((1 - s) * p.1 1 + s * q.1 1) - 6 =
        8 * p.1 0 - p.1 1 - 6 by linear_combination -s * ha,
      show -8 * ((1 - s) * p.1 0 + s * q.1 0) - ((1 - s) * p.1 2 + s * q.1 2) + 2 =
        -8 * p.1 0 - p.1 2 + 2 by linear_combination -s * hb]

private theorem fiberPathEquiv_pp_of_half_lt (x : openUnitCube 3) (hx0 : 1 / 2 < x.1 0)
    (hsum : sigmoidHiddenSum x.1 = 2 * Real.sigmoid (-2)) :
    disconnectedFiberSigmoidNet.toManifoldChain.FiberPathEquiv 0
      (x : disconnectedFiberSigmoidNet.toManifoldChain.manifold 0)
      (rightArmPt (1 / 2) (by norm_num) (by norm_num)) := by
  let C := disconnectedFiberSigmoidNet.toManifoldChain
  let c₀ : ℝ := 2 * Real.sigmoid (-2)
  let pp : C.manifold 0 := rightArmPt (1 / 2) (by norm_num) (by norm_num)
  let ppOpen : openUnitCube 3 := sigIn3 pp
  let aX : ℝ := 8 * x.1 0 - x.1 1 - 6
  let bX : ℝ := -8 * x.1 0 - x.1 2 + 2
  let a₀ : ℝ := 8 * ppOpen.1 0 - ppOpen.1 1 - 6
  let b₀ : ℝ := -8 * ppOpen.1 0 - ppOpen.1 2 + 2
  have hpp_sum : sigmoidHiddenSum ppOpen.1 = c₀ :=
    sigmoidHiddenSum_rightArmPt (1 / 2) (by norm_num) (by norm_num)
  have hpp0 : 1 / 2 < ppOpen.1 0 := by
    dsimp only [ppOpen, pp]; rw [rightArmPt_coord0]; norm_num
  have h_bounds : ∀ (y : openUnitCube 3), 1 / 2 < y.1 0 → sigmoidHiddenSum y.1 = c₀ →
      (-2 < 8 * y.1 0 - y.1 1 - 6 ∧ 8 * y.1 0 - y.1 1 - 6 < 0) ∧
        (-8 * y.1 0 - y.1 2 + 2 < -2) := fun y hy0 hysum ↦ by
    have hb_lt : -8 * y.1 0 - y.1 2 + 2 < -2 := by linarith [(y.2 2).1]
    rw [sigmoidHiddenSum_def] at hysum
    have hsig_gt : Real.sigmoid (-2) < Real.sigmoid (8 * y.1 0 - y.1 1 - 6) := by
      have hb_sig := Real.sigmoid_strictMono hb_lt
      dsimp only [c₀] at hysum; linarith
    have hsig_lt : Real.sigmoid (8 * y.1 0 - y.1 1 - 6) < c₀ := by
      dsimp only [c₀] at *; linarith [Real.sigmoid_pos (-8 * y.1 0 - y.1 2 + 2)]
    have ha_gt : -2 < 8 * y.1 0 - y.1 1 - 6 := Real.sigmoid_strictMono.lt_iff_lt.mp hsig_gt
    have ha_lt : 8 * y.1 0 - y.1 1 - 6 < 0 := Real.sigmoid_strictMono.lt_iff_lt.mp
      (hsig_lt.trans (two_mul_sigmoid_neg_two_lt_half.trans_eq
        (by simp [Real.sigmoid_zero, one_div])))
    exact ⟨⟨ha_gt, ha_lt⟩, hb_lt⟩
  obtain ⟨⟨haX_gt, haX_lt⟩, hbX_lt⟩ := h_bounds x hx0 hsum
  obtain ⟨⟨ha0_gt, ha0_lt⟩, hb0_lt⟩ := h_bounds ppOpen hpp0 hpp_sum
  let m : ℝ := min aX a₀; let M : ℝ := max aX a₀
  have hm_gt : -2 < m := lt_min haX_gt ha0_gt
  have hM_sig : Real.sigmoid M < c₀ := by
    have h1 : Real.sigmoid aX < c₀ := by
      rw [sigmoidHiddenSum_def] at hsum; dsimp only [aX, bX, c₀] at *
      linarith [Real.sigmoid_pos bX]
    have h2 : Real.sigmoid a₀ < c₀ := by
      rw [sigmoidHiddenSum_def] at hpp_sum; dsimp only [a₀, b₀, c₀] at *
      linarith [Real.sigmoid_pos b₀]
    rcases le_total aX a₀ with hle | hle
    · simpa [M, max_eq_right hle] using h2
    · simpa [M, max_eq_left hle] using h1
  let wFn : ℝ → ℝ := fun t ↦ c₀ - Real.sigmoid t
  let bFn : ℝ → ℝ := fun t ↦ Real.log (wFn t) - Real.log (1 - wFn t)
  let sumFn : ℝ → ℝ := fun t ↦ -t - bFn t - 4
  have hw_Ioo : ∀ t ∈ Icc m M, wFn t ∈ Ioo (0 : ℝ) (Real.sigmoid (-2)) := fun t ht ↦
    ⟨sub_pos.mpr ((Real.sigmoid_strictMono.monotone ht.2).trans_lt hM_sig), by
      have hgt : Real.sigmoid (-2) < Real.sigmoid t :=
        Real.sigmoid_strictMono (hm_gt.trans_le ht.1)
      dsimp [wFn, c₀]; linarith⟩
  have hsig_neg2_lt1 : Real.sigmoid (-2) < 1 := Real.sigmoid_lt_one (-2)
  have h_inv_sig : ∀ t ∈ Icc m M, Real.sigmoid (bFn t) = wFn t ∧ bFn t < -2 := fun t ht ↦ by
    have hw := hw_Ioo t ht
    have hw1 : wFn t ∈ Ioo (0 : ℝ) 1 := ⟨hw.1, hw.2.trans hsig_neg2_lt1⟩
    have harg : bFn t = sigmoidDiffeomorph.symm ⟨wFn t, hw1⟩ := by
      rw [sigmoidDiffeomorph_symm_apply, Real.log_div hw1.1.ne' (sub_pos.mpr hw1.2).ne']
    have hsig : Real.sigmoid (bFn t) = wFn t := by
      rw [harg]
      simpa only [sigmoidDiffeomorph_apply_coe] using
        congrArg Subtype.val (sigmoidDiffeomorph.apply_symm_apply ⟨wFn t, hw1⟩)
    exact ⟨hsig, Real.sigmoid_strictMono.lt_iff_lt.mp (hsig ▸ hw.2)⟩
  have h_b_match : ∀ (y : openUnitCube 3) (hy : (8 * y.1 0 - y.1 1 - 6) ∈ Icc m M),
      sigmoidHiddenSum y.1 = c₀ →
        bFn (8 * y.1 0 - y.1 1 - 6) = -8 * y.1 0 - y.1 2 + 2 := fun y hy hysum ↦ by
    apply Real.sigmoid_strictMono.injective
    rw [sigmoidHiddenSum_def] at hysum
    rw [(h_inv_sig _ hy).1]
    dsimp only [wFn, c₀] at *; linarith
  have haX_mem : aX ∈ Icc m M := ⟨min_le_left _ _, le_max_left _ _⟩
  have ha0_mem : a₀ ∈ Icc m M := ⟨min_le_right _ _, le_max_right _ _⟩
  have hbX_eq : bFn aX = bX := h_b_match x haX_mem hsum
  have hb0_eq : bFn a₀ = b₀ := h_b_match ppOpen ha0_mem hpp_sum
  have hsum_aX : sumFn aX = x.1 1 + x.1 2 := by dsimp [sumFn]; rw [hbX_eq]; dsimp [aX, bX]; ring
  have hsum_a0 : sumFn a₀ = ppOpen.1 1 + ppOpen.1 2 := by
    dsimp [sumFn]; rw [hb0_eq]; dsimp [a₀, b₀]; ring
  have hsum_deriv : ∀ t ∈ Icc m M,
      HasDerivAt sumFn
        (Real.sigmoid t * (1 - Real.sigmoid t) / (wFn t * (1 - wFn t)) - 1) t ∧
        0 < Real.sigmoid t * (1 - Real.sigmoid t) / (wFn t * (1 - wFn t)) - 1 := fun t ht ↦ by
    have hw := hw_Ioo t ht
    have hw1 : 0 < 1 - wFn t := by linarith [hw.2, hsig_neg2_lt1]
    have hsig_d := Real.hasDerivAt_sigmoid t
    have hw_d : HasDerivAt wFn (-(Real.sigmoid t * (1 - Real.sigmoid t))) t :=
      (hasDerivAt_const t c₀).sub hsig_d |>.congr_deriv (by ring)
    have hlog1 := (Real.hasDerivAt_log hw.1.ne').comp t hw_d
    have hlog2 := (Real.hasDerivAt_log hw1.ne').comp t ((hasDerivAt_const t (1 : ℝ)).sub hw_d)
    have hb_d : HasDerivAt bFn
        (-(Real.sigmoid t * (1 - Real.sigmoid t)) / (wFn t * (1 - wFn t))) t := by
      refine (hlog1.sub hlog2).congr_deriv ?_; field_simp [hw.1.ne', hw1.ne']; ring
    have hs_d : HasDerivAt sumFn
        (Real.sigmoid t * (1 - Real.sigmoid t) / (wFn t * (1 - wFn t)) - 1) t :=
      ((hasDerivAt_id t).neg.sub hb_d).sub_const 4 |>.congr_deriv (by ring)
    have hM_lt0 : M < 0 := max_lt haX_lt ha0_lt
    have ht_lt0 : t < 0 := ht.2.trans_lt hM_lt0
    have hsig_lt_half : Real.sigmoid t < 1 / 2 := by
      simpa [Real.sigmoid_zero, one_div] using Real.sigmoid_strictMono ht_lt0
    have hw_lt_sig : wFn t < Real.sigmoid t := by
      have h1 : Real.sigmoid (-2) < Real.sigmoid t :=
        Real.sigmoid_strictMono (hm_gt.trans_le ht.1)
      dsimp [wFn, c₀]; linarith
    have hprod_lt : wFn t * (1 - wFn t) < Real.sigmoid t * (1 - Real.sigmoid t) := by
      have hdiff : Real.sigmoid t * (1 - Real.sigmoid t) - wFn t * (1 - wFn t) =
          (Real.sigmoid t - wFn t) * (1 - Real.sigmoid t - wFn t) := by ring
      have hpos : 0 < (Real.sigmoid t - wFn t) * (1 - Real.sigmoid t - wFn t) :=
        mul_pos (by linarith) (by linarith)
      linarith
    have hpos : 0 < Real.sigmoid t * (1 - Real.sigmoid t) / (wFn t * (1 - wFn t)) - 1 := by
      rw [sub_pos, one_lt_div (mul_pos hw.1 hw1)]; exact hprod_lt
    exact ⟨hs_d, hpos⟩
  have hsum_mono : StrictMonoOn sumFn (Icc m M) :=
    strictMonoOn_of_deriv_pos (convex_Icc m M)
      (fun t ht ↦ (hsum_deriv t ht).1.continuousAt.continuousWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        have hmem := Ioo_subset_Icc_self ht
        rw [(hsum_deriv t hmem).1.deriv]
        exact (hsum_deriv t hmem).2)
  have hsum_Ioo : ∀ t ∈ Icc m M, sumFn t ∈ Ioo (0 : ℝ) 2 := fun t ht ↦ by
    have hlo : 0 < min (sumFn aX) (sumFn a₀) := lt_min
      (hsum_aX ▸ add_pos (x.2 1).1 (x.2 2).1)
      (hsum_a0 ▸ add_pos (ppOpen.2 1).1 (ppOpen.2 2).1)
    have hhi : max (sumFn aX) (sumFn a₀) < 2 := max_lt
      (hsum_aX ▸ by linarith [(x.2 1).2, (x.2 2).2])
      (hsum_a0 ▸ by linarith [(ppOpen.2 1).2, (ppOpen.2 2).2])
    have hm_le : min (sumFn aX) (sumFn a₀) ≤ sumFn m := by
      rcases le_total aX a₀ with hle | hle <;> simp [m, hle]
    have hM_le : sumFn M ≤ max (sumFn aX) (sumFn a₀) := by
      rcases le_total aX a₀ with hle | hle <;> simp [M, hle]
    exact ⟨hlo.trans_le (hm_le.trans (hsum_mono.monotoneOn ⟨le_rfl, min_le_max⟩ ht ht.1)),
      (hsum_mono.monotoneOn ht ⟨min_le_max, le_rfl⟩ ht.2).trans_lt (hM_le.trans_lt hhi)⟩
  let midVec : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦
    WithLp.toLp 2 ![1 / 2 + (t + 2 + sumFn t / 2) / 8, sumFn t / 2, sumFn t / 2]
  have hmid_mem : ∀ t ∈ Icc m M, midVec t ∈ openUnitCube 3 := fun t ht i ↦ by
    have hs := hsum_Ioo t ht
    have ht_lt0 : t < 0 := ht.2.trans_lt (max_lt haX_lt ha0_lt)
    have ht_gt2 : -2 < t := hm_gt.trans_le ht.1
    fin_cases i
    · exact ⟨by change (0 : ℝ) < 1 / 2 + (t + 2 + sumFn t / 2) / 8; linarith [hs.1],
        by change 1 / 2 + (t + 2 + sumFn t / 2) / 8 < (1 : ℝ); linarith [hs.2]⟩
    · exact ⟨by change (0 : ℝ) < sumFn t / 2; linarith [hs.1],
        by change sumFn t / 2 < (1 : ℝ); linarith [hs.2]⟩
    · exact ⟨by change (0 : ℝ) < sumFn t / 2; linarith [hs.1],
        by change sumFn t / 2 < (1 : ℝ); linarith [hs.2]⟩
  have hmid_ab : ∀ t ∈ Icc m M,
      8 * (midVec t) 0 - (midVec t) 1 - 6 = t ∧
        -8 * (midVec t) 0 - (midVec t) 2 + 2 = bFn t := fun t _ ↦ by
    constructor
    · change 8 * (1 / 2 + (t + 2 + sumFn t / 2) / 8) - sumFn t / 2 - 6 = t; ring
    · change -8 * (1 / 2 + (t + 2 + sumFn t / 2) / 8) - sumFn t / 2 + 2 = bFn t
      dsimp [sumFn]; ring
  let midX : openUnitCube 3 := ⟨midVec aX, hmid_mem aX haX_mem⟩
  let mid0 : openUnitCube 3 := ⟨midVec a₀, hmid_mem a₀ ha0_mem⟩
  let midX_m : C.manifold 0 := midX
  let mid0_m : C.manifold 0 := mid0
  have h1 : C.FiberPathEquiv 0 (x : C.manifold 0) midX_m :=
    fiberPathEquiv_affine_const x midX
      (hmid_ab aX haX_mem).1.symm ((hmid_ab aX haX_mem).2.trans hbX_eq).symm
  have h3 : C.FiberPathEquiv 0 mid0_m (ppOpen : C.manifold 0) :=
    fiberPathEquiv_affine_const mid0 ppOpen
      (hmid_ab a₀ ha0_mem).1 ((hmid_ab a₀ ha0_mem).2.trans hb0_eq)
  have h2 : C.FiberPathEquiv 0 midX_m mid0_m := by
    let α : ℝ → ℝ := fun s ↦ (1 - s) * aX + s * a₀
    have hα_mem : ∀ s ∈ Icc (0 : ℝ) 1, α s ∈ Icc m M := fun s hs ↦
      ⟨by nlinarith [min_le_left aX a₀, min_le_right aX a₀, hs.1, hs.2],
       by nlinarith [le_max_left aX a₀, le_max_right aX a₀, hs.1, hs.2]⟩
    let γ_open : ℝ → openUnitCube 3 := fun s ↦
      ⟨midVec (α (clamp01 s)), hmid_mem _ (hα_mem _ (clamp01_mem s))⟩
    let γ : ℝ → C.manifold 0 := γ_open
    have hγ_smooth : ContMDiffOn 𝓘(ℝ) (eucModel (C.dim 0)) 1 γ (Icc 0 1) := by
      change ContMDiffOn 𝓘(ℝ) (eucModel 3) 1 γ_open (Icc 0 1)
      rw [← TauCeti.ContMDiffOn.subtypeVal_comp_iff (openUnitCube 3)]
      have h_cd : ContDiffOn ℝ 1 (midVec ∘ α) (Icc 0 1) := by
        intro s hs
        have hts := hα_mem s hs
        have hw := hw_Ioo (α s) hts
        have hw1 : 0 < 1 - wFn (α s) := by linarith [hw.2, hsig_neg2_lt1]
        have hα_cd : ContDiffAt ℝ 1 α s :=
          (((contDiff_const.sub contDiff_id).mul contDiff_const).add
            (contDiff_id.mul contDiff_const)).contDiffAt
        have hsig_cd : ContDiffAt ℝ 1 (fun t ↦ Real.sigmoid t) (α s) :=
          contDiff_sigmoid.contDiffAt.of_le (by simp)
        have hw_cd : ContDiffAt ℝ 1 wFn (α s) := contDiffAt_const.sub hsig_cd
        have hlog0 : ContDiffAt ℝ 1 (fun t ↦ Real.log (wFn t)) (α s) :=
          (Real.contDiffAt_log.mpr hw.1.ne').comp (α s) hw_cd
        have h1w : ContDiffAt ℝ 1 (fun t ↦ 1 - wFn t) (α s) := contDiffAt_const.sub hw_cd
        have hlog1 : ContDiffAt ℝ 1 (fun t ↦ Real.log (1 - wFn t)) (α s) :=
          (Real.contDiffAt_log (x := 1 - wFn (α s)).mpr hw1.ne').comp (g := Real.log) (α s) h1w
        have hb_cd : ContDiffAt ℝ 1 (fun t ↦ Real.log (wFn t) - Real.log (1 - wFn t)) (α s) :=
          hlog0.sub hlog1
        have hsum_cd : ContDiffAt ℝ 1 sumFn (α s) :=
          (contDiffAt_id.neg.sub hb_cd).sub contDiffAt_const
        have hmid_cd : ContDiffAt ℝ 1 midVec (α s) := by
          refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.contDiffAt |>.comp
            (α s) (contDiffAt_pi.mpr fun i ↦ ?_)
          fin_cases i
          · exact contDiffAt_const.add (((((contDiffAt_id.add contDiffAt_const).add
              (hsum_cd.div_const 2))).div_const 8))
          · exact hsum_cd.div_const 2
          · exact hsum_cd.div_const 2
        exact (hmid_cd.comp s hα_cd).contDiffWithinAt
      exact (contMDiffOn_iff_contDiffOn.mpr h_cd).congr fun s hs ↦ by
        simp [γ_open, clamp01_of_mem hs]
    rw [C.fiberPathEquiv_def]
    refine ⟨γ, TauCeti.Manifold.IsPiecewiseContMDiffOn.of_contMDiffOn zero_lt_one hγ_smooth,
      Subtype.ext (by change midVec (α (clamp01 0)) = midVec aX; simp [clamp01, α]),
      Subtype.ext (by
        change midVec (α (clamp01 1)) = midVec a₀
        rw [clamp01_of_mem ⟨zero_le_one, le_rfl⟩]; simp [α]),
      fun s hs ↦ ?_⟩
    rw [C.tailMap_zero]; apply Subtype.ext; ext k; fin_cases k
    change (sigOut1 (C.networkMap (γ s))).1 0 = (sigOut1 (C.networkMap midX_m)).1 0
    rw [disconnectedFiberSigmoidNet_networkMap_coord, disconnectedFiberSigmoidNet_networkMap_coord]
    congr 1
    change sigmoidHiddenSum (midVec (α (clamp01 s))) = sigmoidHiddenSum (midVec aX)
    rw [clamp01_of_mem hs, sigmoidHiddenSum_def, sigmoidHiddenSum_def]
    have h1 := hmid_ab (α s) (hα_mem s hs); have h2 := hmid_ab aX haX_mem
    simp only [h1.1, h1.2, h2.1, h2.2,
      (h_inv_sig (α s) (hα_mem s hs)).1, (h_inv_sig aX haX_mem).1]
    dsimp [wFn]; ring
  exact C.fiberPathEquiv_trans 0 h1 (C.fiberPathEquiv_trans 0 h2 h3)

private theorem equivClass_pm_iff (q : disconnectedFiberSigmoidNet.toManifoldChain.manifold 0) :
    q ∈ disconnectedFiberSigmoidNet.toManifoldChain.equivClass 0
        (leftArmPt (1 / 2) (by norm_num) (by norm_num)) ↔
      sigmoidHiddenSum (sigIn3 q).1 = 2 * Real.sigmoid (-2) := by
  let C := disconnectedFiberSigmoidNet.toManifoldChain
  let pm := leftArmPt (1 / 2) (by norm_num) (by norm_num)
  let pp := rightArmPt (1 / 2) (by norm_num) (by norm_num)
  have hpm_sum : sigmoidHiddenSum (sigIn3 pm).1 = 2 * Real.sigmoid (-2) :=
    sigmoidHiddenSum_leftArmPt (1 / 2) (by norm_num) (by norm_num)
  constructor
  · intro hq
    have hnet := C.networkMap_eq_of_indistinguishable ((C.mem_equivClass_iff 0 pm q).mp hq)
    have hcoord := congrArg (fun z : C.manifold (Fin.last 2) ↦ (sigOut1 z).1 0) hnet
    rw [disconnectedFiberSigmoidNet_networkMap_coord,
      disconnectedFiberSigmoidNet_networkMap_coord] at hcoord
    exact (Real.sigmoid_strictMono.injective hcoord).symm.trans hpm_sum
  · intro hsum
    have hind_pm_pp : C.indistinguishable 0 pm pp := indistinguishable_leftArm_rightArm
    rcases lt_trichotomy ((sigIn3 q).1 0) (1 / 2) with hlt | heq | hgt
    · have hmir0 : 1 / 2 < (sigIn3 (mirrorPt q)).1 0 := by
        rw [mirrorPt_coord0]; linarith
      have hmir_sum : sigmoidHiddenSum (sigIn3 (mirrorPt q)).1 = 2 * Real.sigmoid (-2) :=
        (sigmoidHiddenSum_mirrorPt q).trans hsum
      have hfib_mir := fiberPathEquiv_pp_of_half_lt (sigIn3 (mirrorPt q)) hmir0 hmir_sum
      have hfib_q := fiberPathEquiv_mirrorPt hfib_mir
      rw [mirrorPt_involutive q, ← leftArmPt_def] at hfib_q
      exact (C.mem_equivClass_iff 0 pm q).mpr
        (C.indistinguishable_symm 0 (C.indistinguishable_of_fiberPathEquiv 0 hfib_q))
    · exact False.elim ((sigmoidHiddenSum_lt_at_half (sigIn3 q) heq).ne hsum)
    · exact (C.mem_equivClass_iff 0 pm q).mpr
        (C.indistinguishable_trans 0 hind_pm_pp
          (C.indistinguishable_symm 0
            (C.indistinguishable_of_fiberPathEquiv 0
              (fiberPathEquiv_pp_of_half_lt (sigIn3 q) hgt hsum))))

private theorem abs_sub_le_pseudoDist_openUnitCube1 (z₁ z₂ : openUnitCube 1) :
    |z₁.1 0 - z₂.1 0| ≤
      (Manifold.SingularRiemannianMetric.ofRiemannianMetric
        (opensEuclideanMetric (openUnitCube 1))).pseudoDist z₁ z₂ := by
  let φ : openUnitCube 1 → ℝ := fun z ↦ z.1 0
  have hφ : ContMDiff (eucModel 1) 𝓘(ℝ) ((∞ : ℕ∞ω) + 1) φ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).contDiff.contMDiff.comp contMDiff_subtype_val
  have heq : Manifold.SingularRiemannianMetric.ofRiemannianMetric
        (opensEuclideanMetric (openUnitCube 1)) =
      Manifold.SingularRiemannianMetric.euclideanReal.pullback φ hφ := by
    ext x v w
    rw [Manifold.SingularRiemannianMetric.ofRiemannianMetric_form,
      Manifold.SingularRiemannianMetric.pullback_form,
      opensEuclideanMetric_inner, euclideanRiemannianMetric_inner]
    let a : ℝ := mfderiv (eucModel 1) 𝓘(ℝ) φ x v
    let b : ℝ := mfderiv (eucModel 1) 𝓘(ℝ) φ x w
    have hform : (Manifold.SingularRiemannianMetric.euclideanReal.form (φ x))
        (mfderiv (eucModel 1) 𝓘(ℝ) φ x v) (mfderiv (eucModel 1) 𝓘(ℝ) φ x w) = a * b :=
      Manifold.SingularRiemannianMetric.euclideanReal_form _ a b
    rw [hform]
    have hmf : ∀ u : TangentSpace (eucModel 1) x, mfderiv (eucModel 1) 𝓘(ℝ) φ x u =
        NormedSpace.fromTangentSpace x.1
          (mfderiv (eucModel 1) (eucModel 1) Subtype.val x u) 0 := fun u ↦ by
      change mfderiv (eucModel 1) 𝓘(ℝ) (EuclideanSpace.proj 0 ∘ Subtype.val) x u = _
      rw [← mvfderiv_apply_eq_mfderiv_apply,
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).mvfderiv_comp_apply
          ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)),
        mvfderiv_apply_eq_mfderiv_apply]; rfl
    dsimp only [a, b]
    rw [hmf v, hmf w, PiLp.inner_apply, Fin.sum_univ_one]
    exact mul_comm _ _
  have heuc := Manifold.SingularRiemannianMetric.euclideanReal_pseudoDist_eq (φ z₁) (φ z₂)
  rw [← heuc, heq]
  exact Manifold.SingularRiemannianMetric.euclideanReal.le_pseudoDist_pullback φ hφ z₁ z₂

private theorem abs_sub_le_pseudoDist_last
    (z₁ z₂ : disconnectedFiberSigmoidNet.toManifoldChain.manifold (Fin.last 2)) :
    |(sigOut1 z₁).1 0 - (sigOut1 z₂).1 0| ≤
      disconnectedFiberSigmoidNet.toManifoldChain.pseudoDist (Fin.last 2) z₁ z₂ := by
  let C := disconnectedFiberSigmoidNet.toManifoldChain
  rw [C.pseudoDist_def, C.pullbackMetric_last, C.outputSingularMetric_def]
  exact abs_sub_le_pseudoDist_openUnitCube1 (sigOut1 z₁) (sigOut1 z₂)

private theorem pseudoDist_left_right_ge (x y : openUnitCube 3)
    (hx0 : x.1 0 < 1 / 2) (hy0 : 1 / 2 < y.1 0) :
    Real.sigmoid (sigmoidHiddenSum x.1) - Real.sigmoid (2 * Real.sigmoid (-2)) ≤
      disconnectedFiberSigmoidNet.toManifoldChain.pseudoDist 0
        (x : disconnectedFiberSigmoidNet.toManifoldChain.manifold 0) y := by
  let C := disconnectedFiberSigmoidNet.toManifoldChain
  let px : C.manifold 0 := x
  let py : C.manifold 0 := y
  let coord0 : C.manifold 0 → ℝ := fun q ↦ (sigIn3 q).1 0
  have hcoord0_cont : Continuous coord0 :=
    (PiLp.continuous_apply 2 _ (0 : Fin 3)).comp continuous_subtype_val
  obtain ⟨γ₀, hγ₀, hγ₀0, hγ₀1⟩ := Manifold.exists_isPiecewiseContMDiffOn_of_connectedSpace
    (I := eucModel (C.dim 0)) px py
  change _ ≤ C.pseudoDist 0 px py
  rw [C.pseudoDist_def 0, Manifold.SingularRiemannianMetric.pseudoDist_def]
  refine le_csInf ⟨(C.pullbackMetric 0).pseudoLength γ₀ 0 1, γ₀, hγ₀, hγ₀0, hγ₀1, rfl⟩ ?_
  rintro L ⟨γ, hγ, h0, h1, rfl⟩
  have hivt : (1 / 2 : ℝ) ∈ (coord0 ∘ γ) '' Icc 0 1 :=
    intermediate_value_Icc zero_le_one (hcoord0_cont.comp_continuousOn hγ.continuousOn)
      ⟨by change (sigIn3 (γ 0)).1 0 ≤ 1 / 2; rw [h0]; exact hx0.le,
       by change 1 / 2 ≤ (sigIn3 (γ 1)).1 0; rw [h1]; exact hy0.le⟩
  rcases hivt with ⟨s₀, hs₀, hs₀_half⟩
  have hs₀_pos : 0 < s₀ := lt_of_le_of_ne hs₀.1 fun h ↦ by
    rw [← h, Function.comp_apply, h0] at hs₀_half; exact hx0.ne hs₀_half
  have hs₀_lt : s₀ < 1 := lt_of_le_of_ne hs₀.2 fun h ↦ by
    rw [h, Function.comp_apply, h1] at hs₀_half; exact hy0.ne' hs₀_half
  have hγ_left := hγ.mono le_rfl hs₀_pos hs₀_lt.le
  rw [← (C.pullbackMetric 0).pseudoLength_add hγ_left (hγ.mono hs₀_pos.le hs₀_lt le_rfl)]
  have hright_nn := (C.pullbackMetric 0).pseudoLength_nonneg γ s₀ 1
  have hdist_left : C.pseudoDist 0 px (γ s₀) ≤
      (C.pullbackMetric 0).pseudoLength γ 0 s₀ := by
    rw [← (C.pullbackMetric 0).pseudoLength_comp_affine γ hs₀_pos.le, C.pseudoDist_def]
    exact (C.pullbackMetric 0).pseudoDist_le_pseudoLength
      (Manifold.SingularRiemannianMetric.isPiecewiseContMDiffOn_comp_affine hγ_left)
      (by simpa using h0) (by simp)
  have htail := (C.le_pseudoDist_tailMap 0 px (γ s₀)).trans hdist_left
  have habs := (abs_sub_le_pseudoDist_last (C.tailMap 0 px) (C.tailMap 0 (γ s₀))).trans htail
  rw [C.tailMap_zero, disconnectedFiberSigmoidNet_networkMap_coord,
    disconnectedFiberSigmoidNet_networkMap_coord] at habs
  change |Real.sigmoid (sigmoidHiddenSum x.1) -
      Real.sigmoid (sigmoidHiddenSum (sigIn3 (γ s₀)).1)| ≤
    (C.pullbackMetric 0).pseudoLength γ 0 s₀ at habs
  have hs0_lt_sum := Real.sigmoid_strictMono (sigmoidHiddenSum_lt_at_half (sigIn3 (γ s₀)) hs₀_half)
  have hle_diff : Real.sigmoid (sigmoidHiddenSum x.1) - Real.sigmoid (2 * Real.sigmoid (-2)) ≤
      |Real.sigmoid (sigmoidHiddenSum x.1) - Real.sigmoid (sigmoidHiddenSum (sigIn3 (γ s₀)).1)| :=
    by linarith [le_abs_self (Real.sigmoid (sigmoidHiddenSum x.1) -
      Real.sigmoid (sigmoidHiddenSum (sigIn3 (γ s₀)).1))]
  linarith

private theorem isConnected_ball_compl_euclidean {d : ℕ} (hd : 2 ≤ d)
    (z : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    IsConnected (Metric.ball z r \ {z}) := by
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  have hi_ne : i₀ ≠ i₁ := by simp [Fin.ext_iff, i₀, i₁]
  let e₀ : EuclideanSpace ℝ (Fin d) := z + (r / 2) • EuclideanSpace.single i₀ (1 : ℝ)
  have he₀_norm : ‖EuclideanSpace.single i₀ (1 : ℝ)‖ = 1 := by simp
  have he₀_mem : e₀ ∈ Metric.ball z r \ {z} := by
    refine ⟨?_, fun heq ↦ ?_⟩
    · rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (half_pos hr), he₀_norm, mul_one]; exact half_lt_self hr
    · have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin d) ↦ w i₀) heq
      simp only [e₀, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        EuclideanSpace.single, PiLp.single_apply, ↓reduceIte, mul_one] at h0
      linarith
  have hjoin : ∀ p ∈ Metric.ball z r \ {z}, JoinedIn (Metric.ball z r \ {z}) p e₀ := by
    intro p ⟨hp_ball, hp_ne⟩
    have hwp : p - z ≠ 0 := sub_ne_zero.mpr hp_ne
    have h_or : (∀ c : ℝ, EuclideanSpace.single i₀ (1 : ℝ) ≠ c • (p - z)) ∨
        (∀ c : ℝ, EuclideanSpace.single i₁ (1 : ℝ) ≠ c • (p - z)) := by
      by_contra hboth; push Not at hboth
      obtain ⟨⟨c₀, hc₀⟩, ⟨c₁, hc₁⟩⟩ := hboth
      have h00 := congrArg (fun w ↦ w i₀) hc₀
      have h10 := congrArg (fun w ↦ w i₀) hc₁
      have h11 := congrArg (fun w ↦ w i₁) hc₁
      simp only [PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single, PiLp.single_apply,
        ↓reduceIte, hi_ne] at h00 h10 h11
      have hp0_ne : (p - z) i₀ ≠ 0 := fun h ↦ by rw [h, mul_zero] at h00; norm_num at h00
      have hc1_0 : c₁ = 0 := by
        rcases mul_eq_zero.mp h10.symm with h | h
        · exact h
        · exact False.elim (hp0_ne h)
      rw [hc1_0, zero_mul] at h11; norm_num at h11
    let segJoin : ∀ (j : Fin d), (∀ c : ℝ, EuclideanSpace.single j (1 : ℝ) ≠ c • (p - z)) →
        ∀ (a : EuclideanSpace ℝ (Fin d)), a = z + (r / 2) • EuclideanSpace.single j (1 : ℝ) →
        JoinedIn (Metric.ball z r \ {z}) p a := fun j hj a ha ↦ by
      refine JoinedIn.ofLine (f := fun t : ℝ ↦ (1 - t) • p + t • a) ?_ ?_ ?_ ?_
      · exact ((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const) |>.continuousOn
      · simp
      · simp
      · rintro _ ⟨t, ht, rfl⟩
        refine ⟨?_, fun heq ↦ ?_⟩
        · rw [Metric.mem_ball, dist_eq_norm, show (1 - t) • p + t • a - z =
              (1 - t) • (p - z) + t • (a - z) by module]
          have ha_n : ‖a - z‖ = r / 2 := by
            rw [ha, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (half_pos hr).le]
            simp
          have hp_n : ‖p - z‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hp_ball
          calc ‖(1 - t) • (p - z) + t • (a - z)‖
              ≤ ‖(1 - t) • (p - z)‖ + ‖t • (a - z)‖ := norm_add_le _ _
            _ = (1 - t) * ‖p - z‖ + t * (r / 2) := by
                rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2),
                  Real.norm_of_nonneg ht.1, ha_n]
            _ < (1 - t) * r + t * r := by
                rcases eq_or_lt_of_le ht.2 with rfl | ht1
                · linarith
                · nlinarith [mul_pos (sub_pos.mpr ht1) (sub_pos.mpr hp_n),
                    mul_nonneg ht.1 (sub_pos.mpr (half_lt_self hr)).le]
            _ = r := by ring
        · rw [Set.mem_singleton_iff] at heq
          dsimp only at heq
          have haz : a - z = (r / 2) • EuclideanSpace.single j (1 : ℝ) := by
            rw [ha, add_sub_cancel_left]
          have heq' : (1 - t) • (p - z) + t • ((r / 2) • EuclideanSpace.single j (1 : ℝ)) = 0 := by
            rw [haz.symm, show (1 - t) • (p - z) + t • (a - z) = (1 - t) • p + t • a - z by module,
              heq, sub_self]
          rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
          · simp only [sub_zero, one_smul, zero_smul, add_zero] at heq'
            exact hwp heq'
          · refine hj (-((1 - t) / (t * (r / 2)))) ?_
            have htr : t * (r / 2) ≠ 0 := (mul_pos ht_pos (half_pos hr)).ne'
            rw [smul_smul] at heq'
            have hneg := eq_neg_of_add_eq_zero_right heq'
            calc EuclideanSpace.single j (1 : ℝ)
                = (t * (r / 2))⁻¹ • ((t * (r / 2)) • EuclideanSpace.single j (1 : ℝ)) := by
                  rw [smul_smul, inv_mul_cancel₀ htr, one_smul]
              _ = (t * (r / 2))⁻¹ • (-((1 - t) • (p - z))) := by rw [hneg]
              _ = (-((1 - t) / (t * (r / 2)))) • (p - z) := by
                  rw [smul_neg, smul_smul, ← neg_smul]; congr 1; field_simp
    rcases h_or with h0 | h1
    · exact segJoin i₀ h0 e₀ rfl
    · let e₁ : EuclideanSpace ℝ (Fin d) := z + (r / 2) • EuclideanSpace.single i₁ (1 : ℝ)
      have hpe₁ := segJoin i₁ h1 e₁ rfl
      have he₁e₀ : JoinedIn (Metric.ball z r \ {z}) e₁ e₀ := by
        refine JoinedIn.ofLine (f := fun t : ℝ ↦ (1 - t) • e₁ + t • e₀) ?_ (by simp) (by simp) ?_
        · exact ((continuous_const.sub continuous_id).smul continuous_const).add
            (continuous_id.smul continuous_const) |>.continuousOn
        · rintro _ ⟨t, ht, rfl⟩
          refine ⟨?_, fun heq ↦ ?_⟩
          · rw [Metric.mem_ball, dist_eq_norm, show (1 - t) • e₁ + t • e₀ - z =
                (1 - t) • (e₁ - z) + t • (e₀ - z) by module]
            have h1n : ‖e₁ - z‖ = r / 2 := by
              dsimp [e₁]; rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (half_pos hr).le]
              simp
            have h0n : ‖e₀ - z‖ = r / 2 := by
              dsimp [e₀]; rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (half_pos hr).le]
              simp
            calc ‖(1 - t) • (e₁ - z) + t • (e₀ - z)‖
                ≤ (1 - t) * (r / 2) + t * (r / 2) := by
                  refine (norm_add_le _ _).trans ?_
                  rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2),
                    Real.norm_of_nonneg ht.1, h1n, h0n]
              _ = r / 2 := by ring
              _ < r := half_lt_self hr
          · rw [Set.mem_singleton_iff] at heq
            have h0c := congrArg (fun w ↦ w i₀) heq
            have h1c := congrArg (fun w ↦ w i₁) heq
            simp only [e₀, e₁, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
              EuclideanSpace.single, PiLp.single_apply, ↓reduceIte, hi_ne, hi_ne.symm] at h0c h1c
            nlinarith
      exact hpe₁.trans he₁e₀
  have hpath : IsPathConnected (Metric.ball z r \ {z}) :=
    ⟨e₀, he₀_mem, fun p hp ↦ (hjoin p hp).symm⟩
  exact hpath.isConnected

/-- The metric identification quotient $M_0 / {\sim_0}$ of `disconnectedFiberSigmoidNet` has a
three-way branching point at $[p_m]_0 = [p_p]_0$ and therefore admits no topological (nor smooth)
manifold structure modelled on `EuclideanSpace ℝ (Fin d)` for any dimension `d : ℕ`. -/
theorem disconnectedFiberSigmoidNet_not_isManifold_metricQuotient :
    ∀ d : ℕ,
      IsEmpty (ChartedSpace (EuclideanSpace ℝ (Fin d))
        (disconnectedFiberSigmoidNet.toManifoldChain.MetricQuotient 0)) := by
  intro d
  refine ⟨fun cs ↦ ?_⟩
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin d))
      (disconnectedFiberSigmoidNet.toManifoldChain.MetricQuotient 0) := cs
  let C := disconnectedFiberSigmoidNet.toManifoldChain
  let π₀ : C.manifold 0 → C.MetricQuotient 0 := C.metricQuotientMk 0
  let pm := leftArmPt (1 / 2) (by norm_num) (by norm_num)
  let pp := rightArmPt (1 / 2) (by norm_num) (by norm_num)
  let q₀ : C.MetricQuotient 0 := π₀ pm
  have hind_pm_pp : C.indistinguishable 0 pm pp := indistinguishable_leftArm_rightArm
  have hq₀_pp : π₀ pp = q₀ :=
    (C.metricQuotientMk_eq_iff 0 pp pm).mpr (C.indistinguishable_symm 0 hind_pm_pp)
  let fOut : C.manifold 0 → ℝ := fun p ↦ (sigOut1 (C.networkMap p)).1 0
  let outVal : C.MetricQuotient 0 → ℝ := fun q ↦ fOut (C.surjective_metricQuotientMk 0 q).choose
  have houtVal_mk : ∀ p : C.manifold 0, outVal (π₀ p) = fOut p := fun p ↦ by
    dsimp only [outVal]
    have hp' : π₀ (C.surjective_metricQuotientMk 0 (π₀ p)).choose = π₀ p :=
      (C.surjective_metricQuotientMk 0 (π₀ p)).choose_spec
    have hnet := C.networkMap_eq_of_indistinguishable ((C.metricQuotientMk_eq_iff 0 _ p).mp hp')
    exact congrArg (fun z : C.manifold (Fin.last 2) ↦ (sigOut1 z).1 0) hnet
  have houtVal_lip : ∀ u v : C.MetricQuotient 0, |outVal u - outVal v| ≤ dist u v := by
    intro u v
    obtain ⟨x, rfl⟩ := C.surjective_metricQuotientMk 0 u
    obtain ⟨y, rfl⟩ := C.surjective_metricQuotientMk 0 v
    rw [houtVal_mk x, houtVal_mk y]
    calc |fOut x - fOut y|
        ≤ C.pseudoDist (Fin.last 2) (C.tailMap 0 x) (C.tailMap 0 y) := by
          simpa only [fOut, C.tailMap_zero] using
            abs_sub_le_pseudoDist_last (C.tailMap 0 x) (C.tailMap 0 y)
      _ ≤ C.pseudoDist 0 x y := C.le_pseudoDist_tailMap 0 x y
      _ = dist (π₀ x) (π₀ y) := (C.dist_metricQuotientMk 0 x y).symm
  have houtVal_cont : Continuous outVal := Metric.continuous_iff.mpr fun u ε hε ↦
    ⟨ε, hε, fun v hv ↦ by
      rw [Real.dist_eq, abs_sub_comm]
      exact (houtVal_lip u v).trans_lt (by simpa [dist_comm] using hv)⟩
  let c₀ : ℝ := Real.sigmoid (2 * Real.sigmoid (-2))
  have hpm_sum : sigmoidHiddenSum (sigIn3 pm).1 = 2 * Real.sigmoid (-2) :=
    sigmoidHiddenSum_leftArmPt (1 / 2) (by norm_num) (by norm_num)
  have hq₀_val : outVal q₀ = c₀ := by
    rw [houtVal_mk]
    dsimp only [fOut, c₀]
    rw [disconnectedFiberSigmoidNet_networkMap_coord, hpm_sum]
  let U_lt : Set (C.MetricQuotient 0) := {u | outVal u < c₀}
  let U_L : Set (C.MetricQuotient 0) :=
    {u | c₀ < outVal u ∧ ∃ x : C.manifold 0, π₀ x = u ∧ (sigIn3 x).1 0 < 1 / 2}
  let U_R : Set (C.MetricQuotient 0) :=
    {u | c₀ < outVal u ∧ ∃ x : C.manifold 0, π₀ x = u ∧ 1 / 2 < (sigIn3 x).1 0}
  have hU_lt_open : IsOpen U_lt := isOpen_lt houtVal_cont continuous_const
  have hU_L_open : IsOpen U_L := by
    rw [Metric.isOpen_iff]
    rintro u ⟨hu_gt, x, rfl, hx0⟩
    refine ⟨outVal (π₀ x) - c₀, sub_pos.mpr hu_gt, fun v hv ↦ ?_⟩
    have hdist : dist (π₀ x) v < outVal (π₀ x) - c₀ := by simpa [dist_comm] using hv
    have hv_gt : c₀ < outVal v := by
      have h1 := (abs_sub_lt_iff.mp ((houtVal_lip (π₀ x) v).trans_lt hdist)).1
      linarith
    obtain ⟨y, rfl⟩ := C.surjective_metricQuotientMk 0 v
    refine ⟨hv_gt, y, rfl, ?_⟩
    rcases lt_trichotomy ((sigIn3 y).1 0) (1 / 2) with hlt | heq | hgt
    · exact hlt
    · rw [houtVal_mk] at hv_gt
      have hsig := Real.sigmoid_strictMono (sigmoidHiddenSum_lt_at_half (sigIn3 y) heq)
      have hy_lt : fOut y < c₀ := by
        dsimp only [fOut, c₀]; rw [disconnectedFiberSigmoidNet_networkMap_coord]; exact hsig
      linarith
    · have hpd := pseudoDist_left_right_ge (sigIn3 x) (sigIn3 y) hx0 hgt
      have hdist' : dist (C.metricQuotientMk 0 x) (C.metricQuotientMk 0 y) <
          outVal (π₀ x) - c₀ := hdist
      rw [houtVal_mk x, C.dist_metricQuotientMk 0 x y] at hdist'
      dsimp only [fOut, c₀] at hdist'
      rw [disconnectedFiberSigmoidNet_networkMap_coord] at hdist'
      have hpd' : Real.sigmoid (sigmoidHiddenSum (sigIn3 x).1) - c₀ ≤ C.pseudoDist 0 x y := hpd
      linarith
  have hU_R_open : IsOpen U_R := by
    rw [Metric.isOpen_iff]
    rintro u ⟨hu_gt, y, rfl, hy0⟩
    refine ⟨(outVal (π₀ y) - c₀) / 2, half_pos (sub_pos.mpr hu_gt), fun v hv ↦ ?_⟩
    have hdist : dist v (π₀ y) < (outVal (π₀ y) - c₀) / 2 := hv
    have hv_gt : c₀ + (outVal (π₀ y) - c₀) / 2 < outVal v := by
      have h1 := (abs_sub_lt_iff.mp ((houtVal_lip v (π₀ y)).trans_lt hdist)).2
      linarith
    have hv_c0 : c₀ < outVal v := by linarith [sub_pos.mpr hu_gt]
    obtain ⟨x, rfl⟩ := C.surjective_metricQuotientMk 0 v
    refine ⟨hv_c0, x, rfl, ?_⟩
    rcases lt_trichotomy ((sigIn3 x).1 0) (1 / 2) with hlt | heq | hgt
    · have hpd := pseudoDist_left_right_ge (sigIn3 x) (sigIn3 y) hlt hy0
      have hdist' : dist (C.metricQuotientMk 0 x) (C.metricQuotientMk 0 y) <
          (outVal (π₀ y) - c₀) / 2 := hdist
      rw [C.dist_metricQuotientMk 0 x y] at hdist'
      rw [houtVal_mk x] at hv_gt
      dsimp only [fOut] at hv_gt
      rw [disconnectedFiberSigmoidNet_networkMap_coord] at hv_gt
      have hpd' : Real.sigmoid (sigmoidHiddenSum (sigIn3 x).1) - c₀ ≤ C.pseudoDist 0 x y := hpd
      linarith
    · rw [houtVal_mk] at hv_c0
      have hsig := Real.sigmoid_strictMono (sigmoidHiddenSum_lt_at_half (sigIn3 x) heq)
      have hx_lt : fOut x < c₀ := by
        dsimp only [fOut, c₀]; rw [disconnectedFiberSigmoidNet_networkMap_coord]; exact hsig
      linarith
    · exact hgt
  have hdisj_lt_LR : Disjoint U_lt (U_L ∪ U_R) := Set.disjoint_left.2 fun u h1 h2 ↦ by
    change outVal u < c₀ at h1
    rcases h2 with hL | hR
    · linarith [hL.1]
    · linarith [hR.1]
  have hdisj_L_R : Disjoint U_L U_R := Set.disjoint_left.2 fun u hL hR ↦ by
    obtain ⟨hu, x, hx_mk, hx0⟩ := hL
    obtain ⟨_, y, hy_mk, hy0⟩ := hR
    have hx_sum : 2 * Real.sigmoid (-2) < sigmoidHiddenSum (sigIn3 x).1 := by
      rw [← hx_mk, houtVal_mk] at hu
      dsimp only [fOut, c₀] at hu
      rw [disconnectedFiberSigmoidNet_networkMap_coord] at hu
      exact Real.sigmoid_strictMono.lt_iff_lt.mp hu
    have hpd : Real.sigmoid (sigmoidHiddenSum (sigIn3 x).1) - c₀ ≤ C.pseudoDist 0 x y :=
      pseudoDist_left_right_ge (sigIn3 x) (sigIn3 y) hx0 hy0
    have hdist0 : C.pseudoDist 0 x y = 0 := by
      rw [← C.dist_metricQuotientMk 0 x y]; change dist (π₀ x) (π₀ y) = 0
      rw [hx_mk, hy_mk, dist_self]
    have hsig_lt : c₀ < Real.sigmoid (sigmoidHiddenSum (sigIn3 x).1) :=
      Real.sigmoid_strictMono hx_sum
    linarith
  have hcover : ∀ u : C.MetricQuotient 0, u ≠ q₀ → u ∈ U_lt ∪ U_L ∪ U_R := fun u hu_ne ↦ by
    obtain ⟨x, rfl⟩ := C.surjective_metricQuotientMk 0 u
    have hne_val : outVal (π₀ x) ≠ c₀ := fun heq ↦ by
      rw [houtVal_mk] at heq
      dsimp only [fOut, c₀] at heq
      rw [disconnectedFiberSigmoidNet_networkMap_coord] at heq
      have hsum : sigmoidHiddenSum (sigIn3 x).1 = 2 * Real.sigmoid (-2) :=
        Real.sigmoid_strictMono.injective heq
      have hind_pm_x : C.indistinguishable 0 pm x :=
        (C.mem_equivClass_iff 0 pm x).mp ((equivClass_pm_iff x).mpr hsum)
      exact hu_ne ((C.metricQuotientMk_eq_iff 0 x pm).mpr (C.indistinguishable_symm 0 hind_pm_x))
    rcases lt_or_gt_of_ne hne_val with hlt | hgt
    · exact Or.inl (Or.inl hlt)
    · rcases lt_trichotomy ((sigIn3 x).1 0) (1 / 2) with hx_lt | hx_eq | hx_gt
      · exact Or.inl (Or.inr ⟨hgt, x, rfl, hx_lt⟩)
      · rw [houtVal_mk] at hgt
        have hsig := Real.sigmoid_strictMono (sigmoidHiddenSum_lt_at_half (sigIn3 x) hx_eq)
        have hfx : fOut x < c₀ := by
          dsimp only [fOut, c₀]; rw [disconnectedFiberSigmoidNet_networkMap_coord]; exact hsig
        exact False.elim (by linarith)
      · exact Or.inr ⟨hgt, x, rfl, hx_gt⟩
  have hsep_lt_LR : ∀ {S : Set (C.MetricQuotient 0)}, IsPreconnected S →
      S ⊆ U_lt ∪ (U_L ∪ U_R) → ∀ p₁ ∈ S, p₁ ∈ U_lt → ∀ p₂ ∈ S, p₂ ∈ U_L ∪ U_R → False :=
    fun {S} hpre hsub p₁ hp₁ hp₁A p₂ hp₂ hp₂B ↦ by
      obtain ⟨q, _, hqA, hqB⟩ := hpre U_lt (U_L ∪ U_R) hU_lt_open (hU_L_open.union hU_R_open) hsub
        ⟨p₁, hp₁, hp₁A⟩ ⟨p₂, hp₂, hp₂B⟩
      exact Set.disjoint_left.mp hdisj_lt_LR hqA hqB
  have hsep_L_R : ∀ {S : Set (C.MetricQuotient 0)}, IsPreconnected S →
      S ⊆ U_lt ∪ (U_L ∪ U_R) → ∀ p₁ ∈ S, p₁ ∈ U_L → ∀ p₂ ∈ S, p₂ ∈ U_R → False :=
    fun {S} hpre hsub p₁ hp₁ hp₁A p₂ hp₂ hp₂B ↦ by
      have hsub' : S ⊆ U_L ∪ (U_lt ∪ U_R) := fun u hu ↦ by
        rcases hsub hu with h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      have hdisj' : Disjoint U_L (U_lt ∪ U_R) :=
        Set.disjoint_left.2 fun u hL h2 ↦ by
          rcases h2 with hlt | hR
          · exact Set.disjoint_left.mp hdisj_lt_LR hlt (Or.inl hL)
          · exact Set.disjoint_left.mp hdisj_L_R hL hR
      obtain ⟨q, _, hqA, hqB⟩ := hpre U_L (U_lt ∪ U_R) hU_L_open (hU_lt_open.union hU_R_open) hsub'
        ⟨p₁, hp₁, hp₁A⟩ ⟨p₂, hp₂, Or.inr hp₂B⟩
      exact Set.disjoint_left.mp hdisj' hqA hqB
  let φ := chartAt (EuclideanSpace ℝ (Fin d)) q₀
  have hq₀_src : q₀ ∈ φ.source := mem_chart_source _ q₀
  have hφq₀_tgt : φ q₀ ∈ φ.target := φ.map_source hq₀_src
  obtain ⟨r, hr, hball_sub⟩ := Metric.isOpen_iff.mp φ.open_target (φ q₀) hφq₀_tgt
  let V : Set (C.MetricQuotient 0) := φ.source ∩ φ ⁻¹' Metric.ball (φ q₀) r
  have hV_open : IsOpen V := φ.continuousOn.isOpen_inter_preimage φ.open_source Metric.isOpen_ball
  have hq₀_V : q₀ ∈ V := ⟨hq₀_src, Metric.mem_ball_self hr⟩
  let perturb1 : openUnitCube 3 → ℝ → EuclideanSpace ℝ (Fin 3) := fun y₀ s ↦
    WithLp.toLp 2 ![y₀.1 0, y₀.1 1 + s, y₀.1 2]
  have hcont_p : ∀ y₀ : openUnitCube 3, Continuous (perturb1 y₀) := fun y₀ ↦
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun i ↦ by
      fin_cases i
      · exact continuous_const
      · exact continuous_const.add continuous_id
      · exact continuous_const)
  let aPM : ℝ := min ((sigIn3 pm).1 1) (1 - (sigIn3 pm).1 1)
  let aPP : ℝ := min ((sigIn3 pp).1 1) (1 - (sigIn3 pp).1 1)
  let M : ℝ := min aPM aPP / 2
  have haPM_pos : 0 < aPM := lt_min ((sigIn3 pm).2 1).1 (sub_pos.mpr ((sigIn3 pm).2 1).2)
  have haPP_pos : 0 < aPP := lt_min ((sigIn3 pp).2 1).1 (sub_pos.mpr ((sigIn3 pp).2 1).2)
  have hM_pos : 0 < M := div_pos (lt_min haPM_pos haPP_pos) two_pos
  have hmem_p : ∀ (y₀ : openUnitCube 3),
      ∀ {s : ℝ}, |s| < min (y₀.1 1) (1 - y₀.1 1) → perturb1 y₀ s ∈ openUnitCube 3 :=
    fun y₀ s hs i ↦ by
      obtain ⟨hs1, hs2⟩ := abs_lt.mp hs
      fin_cases i
      · exact (y₀.2 0)
      · change y₀.1 1 + s ∈ Ioo (0 : ℝ) 1
        exact ⟨by linarith [min_le_left (y₀.1 1) (1 - y₀.1 1)],
          by linarith [min_le_right (y₀.1 1) (1 - y₀.1 1)]⟩
      · exact (y₀.2 2)
  let mkPt : (y₀ : openUnitCube 3) → ℝ → C.manifold 0 := fun y₀ s ↦
    if hs : |s| < min (y₀.1 1) (1 - y₀.1 1) then ⟨perturb1 y₀ s, hmem_p y₀ hs⟩ else y₀
  have hmk : ∀ (y₀ : openUnitCube 3) {s : ℝ} (hs : |s| < min (y₀.1 1) (1 - y₀.1 1)),
      mkPt y₀ s = (⟨perturb1 y₀ s, hmem_p y₀ hs⟩ : openUnitCube 3) :=
    fun y₀ s hs ↦ by dsimp only [mkPt]; exact dite_eq_left hs
  have htend_mk : ∀ y₀ : openUnitCube 3,
      Tendsto (fun s ↦ π₀ (mkPt y₀ s)) (𝓝 (0 : ℝ)) (𝓝 (π₀ (y₀ : C.manifold 0))) := fun y₀ ↦ by
    have hmin_pos : 0 < min (y₀.1 1) (1 - y₀.1 1) :=
      lt_min (y₀.2 1).1 (sub_pos.mpr (y₀.2 1).2)
    have hlim_vec :
        Tendsto (fun s ↦ (mkPt y₀ s : openUnitCube 3).1) (𝓝 0) (𝓝 y₀.1) := by
      have h0 : perturb1 y₀ 0 = y₀.1 := by ext i; fin_cases i <;> simp [perturb1]
      have hcont0 : Tendsto (perturb1 y₀) (𝓝 0) (𝓝 y₀.1) := h0 ▸ (hcont_p y₀).tendsto 0
      refine hcont0.congr' ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hmin_pos] with s hs
      have habs : |s| < min (y₀.1 1) (1 - y₀.1 1) := by simpa [Real.dist_eq] using hs
      exact (congrArg (fun q : C.manifold 0 ↦ (sigIn3 q).1) (hmk y₀ habs)).symm
    have hlim_m : Tendsto (mkPt y₀) (𝓝 0) (𝓝 (y₀ : C.manifold 0)) :=
      tendsto_subtype_rng.mpr hlim_vec
    exact (C.continuous_metricQuotientMk 0).continuousAt.tendsto.comp hlim_m
  have hlim_lt : Tendsto (fun δ ↦ π₀ (mkPt (sigIn3 pm) δ)) (𝓝[>] 0) (𝓝 q₀) :=
    (htend_mk (sigIn3 pm)).mono_left nhdsWithin_le_nhds
  have hlim_L : Tendsto (fun δ ↦ π₀ (mkPt (sigIn3 pm) (-δ))) (𝓝[>] 0) (𝓝 q₀) := by
    have hneg : Tendsto (fun δ : ℝ ↦ -δ) (𝓝[>] 0) (𝓝 0) :=
      (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds |>.trans_eq (by simp)
    exact (htend_mk (sigIn3 pm)).comp hneg
  have hlim_R : Tendsto (fun δ ↦ π₀ (mkPt (sigIn3 pp) (-δ))) (𝓝[>] 0) (𝓝 q₀) := by
    have hneg : Tendsto (fun δ : ℝ ↦ -δ) (𝓝[>] 0) (𝓝 0) :=
      (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds |>.trans_eq (by simp)
    exact hq₀_pp ▸ (htend_mk (sigIn3 pp)).comp hneg
  obtain ⟨δ, hV_lt, hV_L, hV_R, hδ_mem⟩ :=
    ((hlim_lt.eventually (hV_open.mem_nhds hq₀_V)).and
      ((hlim_L.eventually (hV_open.mem_nhds hq₀_V)).and
        ((hlim_R.eventually (hV_open.mem_nhds hq₀_V)).and (Ioo_mem_nhdsGT hM_pos)))).exists
  have hδ_pos : 0 < δ := hδ_mem.1
  have hδ_pm : |δ| < aPM := by
    rw [abs_of_pos hδ_pos]
    have hm : M ≤ aPM := (half_le_self (lt_min haPM_pos haPP_pos).le).trans (min_le_left aPM aPP)
    exact hδ_mem.2.trans_le hm
  have hδ_pm_neg : |-δ| < aPM := by rwa [abs_neg]
  have hδ_pp_neg : |-δ| < aPP := by
    rw [abs_neg, abs_of_pos hδ_pos]
    have hm : M ≤ aPP := (half_le_self (lt_min haPM_pos haPP_pos).le).trans (min_le_right aPM aPP)
    exact hδ_mem.2.trans_le hm
  let x_lt := mkPt (sigIn3 pm) δ
  let x_L := mkPt (sigIn3 pm) (-δ)
  let x_R := mkPt (sigIn3 pp) (-δ)
  let p_lt : C.MetricQuotient 0 := π₀ x_lt
  let p_L : C.MetricQuotient 0 := π₀ x_L
  let p_R : C.MetricQuotient 0 := π₀ x_R
  have hp_lt_in : p_lt ∈ U_lt := by
    change outVal (π₀ x_lt) < c₀
    rw [houtVal_mk]
    dsimp only [fOut, c₀]
    rw [disconnectedFiberSigmoidNet_networkMap_coord]
    apply Real.sigmoid_strictMono
    have hx : (sigIn3 x_lt).1 = perturb1 (sigIn3 pm) δ :=
      congrArg (fun q : C.manifold 0 ↦ (sigIn3 q).1) (hmk (sigIn3 pm) hδ_pm)
    have hcoord : (sigIn3 x_lt).1 0 = (sigIn3 pm).1 0 ∧
        (sigIn3 x_lt).1 1 = (sigIn3 pm).1 1 + δ ∧
        (sigIn3 x_lt).1 2 = (sigIn3 pm).1 2 := by
      rw [hx]; exact ⟨rfl, rfl, rfl⟩
    rw [sigmoidHiddenSum_def, hcoord.1, hcoord.2.1, hcoord.2.2, ← hpm_sum, sigmoidHiddenSum_def]
    linarith [Real.sigmoid_strictMono (by linarith :
      8 * (sigIn3 pm).1 0 - ((sigIn3 pm).1 1 + δ) - 6 < 8 * (sigIn3 pm).1 0 - (sigIn3 pm).1 1 - 6)]
  have hp_L_in : p_L ∈ U_L := by
    have hxL : (sigIn3 x_L).1 = perturb1 (sigIn3 pm) (-δ) :=
      congrArg (fun q : C.manifold 0 ↦ (sigIn3 q).1) (hmk (sigIn3 pm) hδ_pm_neg)
    have hxL_coord : (sigIn3 x_L).1 0 = (sigIn3 pm).1 0 ∧
        (sigIn3 x_L).1 1 = (sigIn3 pm).1 1 - δ ∧
        (sigIn3 x_L).1 2 = (sigIn3 pm).1 2 := by
      rw [hxL]; refine ⟨rfl, ?_, rfl⟩; change (sigIn3 pm).1 1 + -δ = _; ring
    have hgt : c₀ < outVal (π₀ x_L) := by
      rw [houtVal_mk]
      dsimp only [fOut, c₀]
      rw [disconnectedFiberSigmoidNet_networkMap_coord]
      apply Real.sigmoid_strictMono
      rw [sigmoidHiddenSum_def, hxL_coord.1, hxL_coord.2.1, hxL_coord.2.2, ← hpm_sum,
        sigmoidHiddenSum_def]
      linarith [Real.sigmoid_strictMono (by linarith :
        8 * (sigIn3 pm).1 0 - (sigIn3 pm).1 1 - 6 <
          8 * (sigIn3 pm).1 0 - ((sigIn3 pm).1 1 - δ) - 6)]
    refine ⟨hgt, x_L, rfl, ?_⟩
    rw [hxL_coord.1]; dsimp only [pm]; rw [leftArmPt_coord0]; norm_num
  have hp_R_in : p_R ∈ U_R := by
    have hpp_sum : sigmoidHiddenSum (sigIn3 pp).1 = 2 * Real.sigmoid (-2) :=
      sigmoidHiddenSum_rightArmPt (1 / 2) (by norm_num) (by norm_num)
    have hxR : (sigIn3 x_R).1 = perturb1 (sigIn3 pp) (-δ) :=
      congrArg (fun q : C.manifold 0 ↦ (sigIn3 q).1) (hmk (sigIn3 pp) hδ_pp_neg)
    have hxR_coord : (sigIn3 x_R).1 0 = (sigIn3 pp).1 0 ∧
        (sigIn3 x_R).1 1 = (sigIn3 pp).1 1 - δ ∧
        (sigIn3 x_R).1 2 = (sigIn3 pp).1 2 := by
      rw [hxR]; refine ⟨rfl, ?_, rfl⟩; change (sigIn3 pp).1 1 + -δ = _; ring
    have hgt : c₀ < outVal (π₀ x_R) := by
      rw [houtVal_mk]
      dsimp only [fOut, c₀]
      rw [disconnectedFiberSigmoidNet_networkMap_coord]
      apply Real.sigmoid_strictMono
      rw [sigmoidHiddenSum_def, hxR_coord.1, hxR_coord.2.1, hxR_coord.2.2, ← hpp_sum,
        sigmoidHiddenSum_def]
      linarith [Real.sigmoid_strictMono (by linarith :
        8 * (sigIn3 pp).1 0 - (sigIn3 pp).1 1 - 6 <
          8 * (sigIn3 pp).1 0 - ((sigIn3 pp).1 1 - δ) - 6)]
    refine ⟨hgt, x_R, rfl, ?_⟩
    rw [hxR_coord.1]; dsimp only [pp]; rw [rightArmPt_coord0]; norm_num
  have hV_image_ne : ∀ {p : C.MetricQuotient 0}, p ∈ V → p ≠ q₀ →
      φ p ∈ Metric.ball (φ q₀) r \ {φ q₀} := fun {p} hpV hpne ↦
    ⟨hpV.2, fun heq ↦ hpne (by rw [← φ.left_inv hpV.1, ← φ.left_inv hq₀_src, heq])⟩
  have hsymm_sub : ∀ z ∈ Metric.ball (φ q₀) r \ {φ q₀}, φ.symm z ∈ U_lt ∪ (U_L ∪ U_R) :=
    fun z hz ↦ by
      have hz_ne : φ.symm z ≠ q₀ := fun heq ↦ hz.2 (by
        rw [← φ.right_inv (hball_sub hz.1), heq, Set.mem_singleton_iff])
      rcases hcover (φ.symm z) hz_ne with (h | h) | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
  rcases Nat.lt_trichotomy d 1 with hd0 | rfl | hd2
  · have hd0' : d = 0 := by omega
    subst hd0'
    have hp_lt_ne : p_lt ≠ q₀ := fun heq ↦ by
      change outVal p_lt < c₀ at hp_lt_in
      rw [heq, hq₀_val] at hp_lt_in; exact lt_irrefl c₀ hp_lt_in
    have hsub_eq : φ p_lt = φ q₀ := Subsingleton.elim _ _
    exact (hV_image_ne hV_lt hp_lt_ne).2 hsub_eq
  · have hp_lt_ne : p_lt ≠ q₀ := fun heq ↦ by
      change outVal p_lt < c₀ at hp_lt_in
      rw [heq, hq₀_val] at hp_lt_in; exact lt_irrefl c₀ hp_lt_in
    have hp_L_ne : p_L ≠ q₀ := fun heq ↦ by
      change c₀ < outVal p_L ∧ _ at hp_L_in
      rw [heq, hq₀_val] at hp_L_in; exact lt_irrefl c₀ hp_L_in.1
    have hp_R_ne : p_R ≠ q₀ := fun heq ↦ by
      change c₀ < outVal p_R ∧ _ at hp_R_in
      rw [heq, hq₀_val] at hp_R_in; exact lt_irrefl c₀ hp_R_in.1
    have hball_lt := hV_image_ne hV_lt hp_lt_ne
    have hball_L := hV_image_ne hV_L hp_L_ne
    have hball_R := hV_image_ne hV_R hp_R_ne
    have hne0 : ∀ {z : EuclideanSpace ℝ (Fin 1)}, z ≠ φ q₀ → z 0 ≠ φ q₀ 0 := fun hne h0 ↦
      hne (by ext i; fin_cases i; exact h0)
    have hseg : ∀ {p₁ p₂ : C.MetricQuotient 0}, p₁ ∈ V → p₂ ∈ V →
        φ p₁ ∈ Metric.ball (φ q₀) r → φ p₂ ∈ Metric.ball (φ q₀) r →
        ((φ p₁ 0 < φ q₀ 0 ∧ φ p₂ 0 < φ q₀ 0) ∨ (φ q₀ 0 < φ p₁ 0 ∧ φ q₀ 0 < φ p₂ 0)) →
        ∃ S : Set (C.MetricQuotient 0),
          IsPreconnected S ∧ S ⊆ U_lt ∪ (U_L ∪ U_R) ∧ p₁ ∈ S ∧ p₂ ∈ S := by
      intro p₁ p₂ hp₁V hp₂V hb₁ hb₂ hsame
      let γ : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ (1 - t) • φ p₁ + t • φ p₂
      have hγ_ball : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Metric.ball (φ q₀) r \ {φ q₀} := fun t ht ↦ by
        refine ⟨(convex_ball (φ q₀) r) hb₁ hb₂ (sub_nonneg.mpr ht.2) ht.1 (by ring), fun heq ↦ ?_⟩
        have hc := congrArg (fun w : EuclideanSpace ℝ (Fin 1) ↦ w 0) heq
        simp only [γ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hc
        rcases eq_or_lt_of_le ht.1 with rfl | ht0
        · rcases hsame with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
        · rcases hsame with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_pos.mpr h1).le,
              mul_pos ht0 (sub_pos.mpr h2)]
          · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_pos.mpr h1).le,
              mul_pos ht0 (sub_pos.mpr h2)]
      let f : ℝ → C.MetricQuotient 0 := φ.symm ∘ γ
      have hf_cont : ContinuousOn f (Icc 0 1) := by
        have hγ_cont : Continuous γ :=
          ((continuous_const.sub continuous_id).smul continuous_const).add
            (continuous_id.smul continuous_const)
        exact φ.continuousOn_symm.comp hγ_cont.continuousOn fun t ht ↦
          hball_sub (hγ_ball t ht).1
      refine ⟨f '' Icc 0 1, isPreconnected_Icc.image f hf_cont, ?_,
        ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [f, γ, φ.left_inv hp₁V.1]⟩,
        ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [f, γ, φ.left_inv hp₂V.1]⟩⟩
      rintro _ ⟨t, ht, rfl⟩
      exact hsymm_sub (γ t) (hγ_ball t ht)
    rcases lt_or_gt_of_ne (hne0 hball_lt.2) with hlt0 | hlt0 <;>
      rcases lt_or_gt_of_ne (hne0 hball_L.2) with hL0 | hL0 <;>
      rcases lt_or_gt_of_ne (hne0 hball_R.2) with hR0 | hR0
    · obtain ⟨S, hpre, hsub, h1, h2⟩ := hseg hV_lt hV_L hball_lt.1 hball_L.1 (Or.inl ⟨hlt0, hL0⟩)
      exact hsep_lt_LR hpre hsub p_lt h1 hp_lt_in p_L h2 (Or.inl hp_L_in)
    · obtain ⟨S, hpre, hsub, h1, h2⟩ := hseg hV_lt hV_L hball_lt.1 hball_L.1 (Or.inl ⟨hlt0, hL0⟩)
      exact hsep_lt_LR hpre hsub p_lt h1 hp_lt_in p_L h2 (Or.inl hp_L_in)
    · obtain ⟨S, hpre, hsub, h1, h2⟩ := hseg hV_lt hV_R hball_lt.1 hball_R.1 (Or.inl ⟨hlt0, hR0⟩)
      exact hsep_lt_LR hpre hsub p_lt h1 hp_lt_in p_R h2 (Or.inr hp_R_in)
    · obtain ⟨S, hpre, hsub, h1, h2⟩ := hseg hV_L hV_R hball_L.1 hball_R.1 (Or.inr ⟨hL0, hR0⟩)
      exact hsep_L_R hpre hsub p_L h1 hp_L_in p_R h2 hp_R_in
    · obtain ⟨S, hpre, hsub, h1, h2⟩ := hseg hV_L hV_R hball_L.1 hball_R.1 (Or.inl ⟨hL0, hR0⟩)
      exact hsep_L_R hpre hsub p_L h1 hp_L_in p_R h2 hp_R_in
    · obtain ⟨S, hpre, hsub, h1, h2⟩ := hseg hV_lt hV_R hball_lt.1 hball_R.1 (Or.inr ⟨hlt0, hR0⟩)
      exact hsep_lt_LR hpre hsub p_lt h1 hp_lt_in p_R h2 (Or.inr hp_R_in)
    · obtain ⟨S, hpre, hsub, h1, h2⟩ := hseg hV_lt hV_L hball_lt.1 hball_L.1 (Or.inr ⟨hlt0, hL0⟩)
      exact hsep_lt_LR hpre hsub p_lt h1 hp_lt_in p_L h2 (Or.inl hp_L_in)
    · obtain ⟨S, hpre, hsub, h1, h2⟩ := hseg hV_lt hV_L hball_lt.1 hball_L.1 (Or.inr ⟨hlt0, hL0⟩)
      exact hsep_lt_LR hpre hsub p_lt h1 hp_lt_in p_L h2 (Or.inl hp_L_in)
  · have hp_lt_ne : p_lt ≠ q₀ := fun heq ↦ by
      change outVal p_lt < c₀ at hp_lt_in
      rw [heq, hq₀_val] at hp_lt_in; exact lt_irrefl c₀ hp_lt_in
    have hp_L_ne : p_L ≠ q₀ := fun heq ↦ by
      change c₀ < outVal p_L ∧ _ at hp_L_in
      rw [heq, hq₀_val] at hp_L_in; exact lt_irrefl c₀ hp_L_in.1
    let S := φ.symm '' (Metric.ball (φ q₀) r \ {φ q₀})
    have hpre : IsPreconnected S :=
      (isConnected_ball_compl_euclidean hd2 (φ q₀) hr).isPreconnected.image _
        (φ.continuousOn_symm.mono (Set.sdiff_subset.trans hball_sub))
    have hsub : S ⊆ U_lt ∪ (U_L ∪ U_R) := by rintro _ ⟨z, hz, rfl⟩; exact hsymm_sub z hz
    exact hsep_lt_LR hpre hsub p_lt ⟨φ p_lt, hV_image_ne hV_lt hp_lt_ne, φ.left_inv hV_lt.1⟩
      hp_lt_in p_L ⟨φ p_L, hV_image_ne hV_L hp_L_ne, φ.left_inv hV_L.1⟩ (Or.inl hp_L_in)

end Papers.arxiv_2201_09656
