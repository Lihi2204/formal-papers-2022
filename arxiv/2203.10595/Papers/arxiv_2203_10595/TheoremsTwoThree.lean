/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuhki Hosoya, "On the Fragility of the
   Basis on the Hamilton-Jacobi-Bellman Equation in Economic Dynamics", arXiv:2203.10595 (v1),
   https://arxiv.org/abs/2203.10595, DOI: https://doi.org/10.1016/j.jmateco.2024.102940.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.ScalarSubdifferential
public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2203_10595.Bellman
public import Papers.arxiv_2203_10595.ComparisonAndPureAccum
public import Papers.arxiv_2203_10595.Defs
public import Papers.arxiv_2203_10595.FeedbackODE
public import Papers.arxiv_2203_10595.TheoremOne

import PaperLib.Analysis.ODE.Caratheodory
import PaperLib.Analysis.ODE.CauchyPeano
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Theorems 2 and 3: Feedback Optimal Policy and Uniqueness of Classical HJB Solutions

Existence of optimal trajectories via the feedback ordinary differential equation (,
Theorem 2) and uniqueness of the concave increasing classical solution to the
Hamilton--Jacobi--Bellman equation (Theorem 3).

## Main declarations

* `Papers.arxiv_2203_10595.exists_feedback_optimal_of_classical_hjb`:
  global positive feedback trajectory and value identity for any concave classical HJB solution
  with strictly positive derivative.
* `Papers.arxiv_2203_10595.theorem2`, `Papers.arxiv_2203_10595.theorem3`:
  Theorem 2 and Theorem 3 of Hosoya (`arXiv:2203.10595v1`).

## Source correspondence

* `main.tex` (`arXiv:2203.10595v1`):
  Section 4 (`Theorem 2`, `Theorem 3`, ) and Appendix Subsections C.3--C.4.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2203_10595

section FeedbackODEAndTheorems2And3

private lemma continuous_exp_neg_mul {ρ : ℝ} : Continuous (fun s : ℝ ↦ Real.exp (-ρ * s)) :=
  Real.continuous_exp.comp (continuous_const.mul continuous_id)

private lemma hasDerivAt_exp_neg_mul {ρ t : ℝ} :
    HasDerivAt (fun s : ℝ ↦ Real.exp (-ρ * s)) (-ρ * Real.exp (-ρ * t)) t := by
  simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-ρ)).exp

/-- **Feedback ODE Existence and Value Identity.**
Under Assumptions R, U, and F and conditions `(i)` and `(ii)` of Theorem 2, for any concave
classical HJB solution $V$ with $V' > 0$ on $\mathbb{R}_{++}$ and any $k > 0$, there exists a
globally defined positive solution $k^*(t)$ to $\dot{k}(t) = f(k(t)) - (u')^{-1}(V'(k(t)))$,
$k(0) = k$, such that $(k^*, c^*)$ with $c^*(t) = (u')^{-1}(V'(k^*(t)))$ is admissible and
$\int_0^\infty e^{-\rho t} u(c^*(t))\,dt = V(k)$. -/
theorem exists_feedback_optimal_of_classical_hjb {ρ : ℝ} {u : ℝ → EReal} {f V : ℝ → ℝ}
    (hR : AssumptionR ρ) (hU : AssumptionU u) (hF : AssumptionF f)
    (hi : Theorem2HypI u) (hii : Theorem2ConditionII ρ f)
    (hV_conc : ConcaveOn ℝ (Ioi 0) V) (hV_pos_deriv : ∀ x > 0, 0 < deriv V x)
    (hV_hjb : IsClassicalHJBSolution ρ u f V)
    {k : ℝ} (hk : 0 < k) :
    ∃ kstar cstar : ℝ → ℝ,
      kstar 0 = k ∧
      (∃ ε' > 0, ∀ t ≥ 0, ε' ≤ kstar t ∧ kstar t ≤ pureAccumPath f k t) ∧
      (∀ t ≥ 0, HasDerivWithinAt kstar
        (f (kstar t) - uPrimeInv u (deriv V (kstar t))) (Ici 0) t) ∧
      cstar = (fun t ↦ uPrimeInv u (deriv V (kstar t))) ∧
      IsAdmissible ρ u f k kstar cstar ∧
      discountedUtility ρ u cstar = ((V k : ℝ) : EReal) := by
  have ⟨k₁, hk₁, k₂, _, p₂, hp₂_sub, hd₁_gt, _, hp₂⟩ := hii
  have hd₁ : 0 < derivWithin f (Ioi k₁) k₁ := hR.trans hd₁_gt
  obtain ⟨hA_nn, _⟩ := hF.le_tangent_of_mem_scalarSubdiff hp₂_sub
  let g : ℝ → ℝ := fun x ↦ f x - uPrimeInv u (deriv V x)
  have hdV_cont : ContinuousOn (deriv V) (Ioi 0) :=
    hV_hjb.contDiffOn.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl
  have hg_cont : ContinuousOn g (Ioi 0) :=
    (hF.continuousOn.mono Ioi_subset_Ici_self).sub
      ((uPrimeInv_continuousOn hi).comp hdV_cont fun x hx ↦ hV_pos_deriv x hx)
  let ε' : ℝ := min k k₁ / 2
  have hε'_pos : 0 < ε' := half_pos (lt_min hk hk₁)
  have hε'_le_k : ε' ≤ k := by dsimp [ε']; linarith [min_le_left k k₁]
  have hk_le_kPlus : ∀ T : ℝ, 0 < T → k ≤ kPlus f p₂ k₂ k T := fun T hT ↦ by
    simpa only [kPlus_zero] using
      kPlus_monotoneOn hp₂ hk hA_nn (le_rfl : (0 : ℝ) ∈ Ici 0) hT.le hT.le
  have hfin_bounds : ∀ (T : ℝ) (hT : 0 < T) (y : ℝ → ℝ),
      y 0 = k → (∀ t ∈ Icc 0 T, 0 < y t) →
      (∀ t ∈ Icc 0 T, HasDerivWithinAt y (g (y t)) (Icc 0 T) t) →
      ∀ t ∈ Icc 0 T, ε' ≤ y t ∧ y t ≤ pureAccumPath f k t := fun T hT y hy0 hy_pos hy_deriv ↦ by
    have hlo := feedback_finite_horizon_lower_bound hR hU hF hi hk₁ hd₁_gt
      hV_conc hV_pos_deriv hV_hjb hk hy0 hy_pos hy_deriv
    have hy_cont : ContinuousOn y (Icc 0 T) := fun t ht ↦ (hy_deriv t ht).continuousWithinAt
    have hp_cont : ContinuousOn (pureAccumPath f k) (Icc 0 T) :=
      (pureAccumPath_continuousOn hF hk₁ hp₂_sub hd₁ hp₂ hk).mono Icc_subset_Ici_self
    have hcont_f : ContinuousOn (Function.uncurry (fun _ x : ℝ ↦ f x)) (Ici (0 : ℝ) ×ˢ Ioi 0) :=
      hF.1.comp continuousOn_snd fun _ hp ↦ hp.2.le
    have hlip_f : ∀ t₀ ∈ Ici (0 : ℝ), ∀ x₀ ∈ Ioi (0 : ℝ),
        ∃ U ∈ 𝓝[(Ici (0 : ℝ) ×ˢ Ioi (0 : ℝ))] (t₀, x₀), ∃ L : ℝ,
          ∀ t x y, (t, x) ∈ U → (t, y) ∈ U → |f x - f y| ≤ L * |x - y| := fun t₀ _ x₀ hx₀ ↦ by
      have hx₀_int : x₀ ∈ interior (Ici (0 : ℝ)) := by rwa [interior_Ici]
      obtain ⟨K, U₀, hU₀, hK⟩ := hF.2.1.locallyLipschitzOn_interior hx₀_int
      rw [isOpen_interior.nhdsWithin_eq hx₀_int] at hU₀
      have hprod : (univ ×ˢ U₀ : Set (ℝ × ℝ)) ∈ 𝓝 (t₀, x₀) := by
        rw [nhds_prod_eq]; exact Filter.prod_mem_prod Filter.univ_mem hU₀
      exact ⟨univ ×ˢ U₀, nhdsWithin_le_nhds hprod, (K : ℝ),
        fun _ x y hx hy ↦ by simpa [Real.dist_eq] using hK.dist_le_mul x hx.2 y hy.2⟩
    have hhi := lemma1_comparison_of_hasDerivWithinAt hT.le le_rfl
      (fun _ _ x hx ↦ by dsimp [g]; linarith [uPrimeInv_pos hi (hV_pos_deriv x hx)])
      (Or.inr ⟨hcont_f, hlip_f⟩) hy0 (pureAccumPath_zero hF hk₁ hp₂_sub hd₁ hp₂ hk)
      hy_pos (fun t ht ↦ pureAccumPath_pos hF hk₁ hp₂_sub hd₁ hp₂ hk ht.1)
      hy_cont hp_cont (hg_cont.comp hy_cont hy_pos)
      (hF.1.comp hp_cont fun t ht ↦ (pureAccumPath_pos hF hk₁ hp₂_sub hd₁ hp₂ hk ht.1).le)
      hy_deriv (fun t ht ↦
        (pureAccumPath_hasDerivWithinAt hF hk₁ hp₂_sub hd₁ hp₂ hk ht.1).mono Icc_subset_Ici_self)
    exact fun t ht ↦ ⟨hlo t ht, hhi t ht⟩
  obtain ⟨y_raw, hy_raw0, hy_raw_all⟩ := ODE.exists_forall_ge_hasDerivWithinAt_Ici_of_bounds
    hk hg_cont (fun _ _ ↦ hε'_pos) (fun T hT ↦ hε'_le_k.trans (hk_le_kPlus T hT))
    (fun _ _ _ _ _ ↦ le_rfl) ((kPlus_monotoneOn hp₂ hk hA_nn).mono fun _ hx ↦ le_of_lt hx)
    (fun T hT ↦ ⟨hε'_le_k, hk_le_kPlus T hT⟩)
    (fun T hT z hz0 hz_pos hz_deriv t ht ↦ by
      rw [zero_add] at hz_pos hz_deriv ht
      obtain ⟨hlo, hhi⟩ := hfin_bounds T hT z hz0 hz_pos hz_deriv t ht
      exact ⟨hlo, hhi.trans ((pureAccumPath_le_kPlus hF hk₁ hp₂_sub hd₁ hp₂ hk ht.1).trans
        (kPlus_monotoneOn hp₂ hk hA_nn ht.1 hT.le ht.2))⟩)
  let kstar : ℝ → ℝ := fun t ↦ y_raw (max t 0)
  let cstar : ℝ → ℝ := fun t ↦ uPrimeInv u (deriv V (kstar t))
  have hkstar_eq_raw : ∀ t ≥ 0, kstar t = y_raw t := fun t ht ↦ by
    dsimp [kstar]; rw [max_eq_left ht]
  have hkstar0 : kstar 0 = k := by rw [hkstar_eq_raw 0 le_rfl, hy_raw0]
  have hkstar_deriv : ∀ t ≥ 0, HasDerivWithinAt kstar (g (kstar t)) (Ici 0) t := fun t ht ↦ by
    rw [hkstar_eq_raw t ht]
    exact (hy_raw_all t ht).2.congr_of_eventuallyEq
      (eventually_nhdsWithin_of_forall fun s hs ↦ hkstar_eq_raw s hs) (hkstar_eq_raw t ht)
  have hkstar_bounds : ∀ t ≥ 0, ε' ≤ kstar t ∧ kstar t ≤ pureAccumPath f k t := fun t ht ↦ by
    rw [hkstar_eq_raw t ht]
    exact hfin_bounds (t + 1) (by linarith) y_raw hy_raw0 (fun s hs ↦ (hy_raw_all s hs.1).1)
      (fun s hs ↦ (hy_raw_all s hs.1).2.mono Icc_subset_Ici_self) t ⟨ht, by linarith⟩
  have hkstar_cont_all : Continuous kstar := by
    rw [continuous_iff_continuousAt]; intro t
    let T : ℝ := max 0 t + 1
    have hy_c : ContinuousOn y_raw (Icc 0 T) := fun s hs ↦
      ((hy_raw_all s hs.1).2.mono Icc_subset_Ici_self).continuousWithinAt
    exact (hy_c.comp (continuous_id.max continuous_const).continuousOn fun s hs ↦
      ⟨le_max_right s 0, max_le (mem_Iio.mp hs).le (by dsimp [T]; linarith [le_max_left (0 : ℝ) t])⟩
      ).continuousAt (Iio_mem_nhds (by dsimp [T]; linarith [le_max_right (0 : ℝ) t]))
  have hkstar_ge_all : ∀ t : ℝ, ε' ≤ kstar t := fun t ↦ by
    have h := (hkstar_bounds (max t 0) (le_max_right t 0)).1
    dsimp [kstar] at h ⊢; simpa [max_assoc] using h
  have hkstar_pos_all : ∀ t : ℝ, 0 < kstar t := fun t ↦ hε'_pos.trans_le (hkstar_ge_all t)
  have hcstar_cont_all : Continuous cstar :=
    (uPrimeInv_continuousOn hi).comp_continuous
      (hdV_cont.comp_continuous hkstar_cont_all hkstar_pos_all)
      fun t ↦ hV_pos_deriv (kstar t) (hkstar_pos_all t)
  have hcstar_pos_all : ∀ t : ℝ, 0 < cstar t := fun t ↦
    uPrimeInv_pos hi (hV_pos_deriv (kstar t) (hkstar_pos_all t))
  set c_min : ℝ := uPrimeInv u (deriv V ε')
  have hc_min_pos : 0 < c_min := uPrimeInv_pos hi (hV_pos_deriv ε' hε'_pos)
  have hcstar_ge_min : ∀ t : ℝ, c_min ≤ cstar t := fun t ↦ by
    have hV_diff_all : ∀ x ∈ Ioi (0 : ℝ), DifferentiableAt ℝ V x := fun x hx ↦
      (hV_hjb.contDiffOn.differentiableOn one_ne_zero x hx).differentiableAt (Ioi_mem_nhds hx)
    exact (uPrimeInv_strictAntiOn hi).antitoneOn
      (hV_pos_deriv (kstar t) (hkstar_pos_all t)) (hV_pos_deriv ε' hε'_pos)
      (hV_conc.antitoneOn_deriv hV_diff_all hε'_pos (hkstar_pos_all t) (hkstar_ge_all t))
  have hmeas_u : Measurable (fun t ↦ u (cstar t)) :=
    (hU.continuousOn.comp_continuous hcstar_cont_all fun t ↦ (hcstar_pos_all t).le).measurable
  have hneg_lt : negDiscountedIntegral ρ u cstar < ⊤ := by
    let B_neg : ℝ := |(u c_min).toReal|
    have hle : negDiscountedIntegral ρ u cstar ≤
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-ρ * t) * B_neg) := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
      have humin : ((u c_min).toReal : EReal) ≤ u (cstar t) := by
        rw [hU.coe_toReal hc_min_pos]
        exact hU.monotoneOn hc_min_pos.le (hcstar_pos_all t).le (hcstar_ge_min t)
      have htoenn : (-u (cstar t)).toENNReal ≤ ENNReal.ofReal B_neg := by
        cases huc : u (cstar t) with
        | bot => rw [huc] at humin; exact absurd humin (not_le_of_gt (EReal.bot_lt_coe _))
        | top => simp
        | coe r =>
          rw [huc, EReal.coe_le_coe_iff] at humin; rw [← EReal.coe_neg, EReal.real_coe_toENNReal]
          exact ENNReal.ofReal_le_ofReal (by linarith [neg_le_abs ((u c_min).toReal)])
      calc ENNReal.ofReal (Real.exp (-ρ * t)) * (-u (cstar t)).toENNReal
        _ ≤ ENNReal.ofReal (Real.exp (-ρ * t)) * ENNReal.ofReal B_neg := mul_le_mul_right htoenn _
        _ = ENNReal.ofReal (Real.exp (-ρ * t) * B_neg) :=
            (ENNReal.ofReal_mul (Real.exp_nonneg _)).symm
    exact hle.trans_lt ((lintegral_exp_neg_mul_const_Ioi_le hR
      (abs_nonneg ((u c_min).toReal))).trans_lt ENNReal.ofReal_lt_top)
  have hadm : IsAdmissible ρ u f k kstar cstar := by
    refine isAdmissible_iff.mpr ⟨fun t _ ↦ (hkstar_pos_all t).le, fun t _ ↦ (hcstar_pos_all t).le,
      fun T hT ↦ ?_, hcstar_cont_all.continuousOn.locallyIntegrableOn measurableSet_Ici,
      integralDefined_iff.mpr ⟨hmeas_u, Or.inr hneg_lt⟩, ?_, hkstar0⟩
    · have hg_k_cont : ContinuousOn (fun t ↦ g (kstar t)) (Icc 0 T) :=
        hg_cont.comp hkstar_cont_all.continuousOn fun t _ ↦ hkstar_pos_all t
      refine ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        hT.le hg_k_cont.integrableOn_Icc).mpr fun t ht ↦ ?_).1
      rw [hkstar0]
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · simp [hkstar0]
      have hd_ioo : ∀ s ∈ Ioo (0 : ℝ) t, HasDerivAt kstar (f (kstar s) - cstar s) s := fun s hs ↦
        (hkstar_deriv s hs.1.le).hasDerivAt
          (Filter.mem_of_superset (Ioi_mem_nhds hs.1) Ioi_subset_Ici_self)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto ht_pos hd_ioo
        ((hg_k_cont.mono (uIcc_of_le ht_pos.le ▸ Icc_subset_Icc_right ht.2)).intervalIntegrable)
        hkstar_cont_all.continuousAt.continuousWithinAt
        hkstar_cont_all.continuousAt.continuousWithinAt
      linarith [hkstar0]
    · rw [ae_restrict_iff' measurableSet_Ioi]
      exact Eventually.of_forall fun t ht ↦ (hkstar_deriv t ht.le).hasDerivAt
        (Filter.mem_of_superset (Ioi_mem_nhds ht) Ioi_subset_Ici_self)
  have hV_smono : StrictMonoOn V (Ioi 0) :=
    strictMonoOn_of_deriv_pos (convex_Ioi 0) hV_hjb.contDiffOn.continuousOn fun x hx ↦ by
      rw [interior_Ioi] at hx; exact hV_pos_deriv x hx
  have hW_deriv : ∀ t > 0,
      HasDerivAt (fun s ↦ Real.exp (-ρ * s) * V (kstar s))
        (-(Real.exp (-ρ * t) * (u (cstar t)).toReal)) t := fun t ht ↦ by
    have hd_k : HasDerivAt kstar (f (kstar t) - cstar t) t :=
      (hkstar_deriv t ht.le).hasDerivAt
        (Filter.mem_of_superset (Ioi_mem_nhds ht) Ioi_subset_Ici_self)
    have hd_V : HasDerivAt V (deriv V (kstar t)) (kstar t) :=
      ((hV_hjb.contDiffOn.differentiableOn one_ne_zero (kstar t)
        (hkstar_pos_all t)).differentiableAt (Ioi_mem_nhds (hkstar_pos_all t))).hasDerivAt
    have hhjb_t : ρ * V (kstar t) =
        (f (kstar t) - cstar t) * deriv V (kstar t) + (u (cstar t)).toReal := by
      have h1 := hV_hjb.hjb_eq (hkstar_pos_all t)
      rw [hjbHamiltonian_eq_of_deriv_u_eq hU (hcstar_pos_all t)
        (deriv_uPrimeInv hi (hV_pos_deriv _ (hkstar_pos_all t)))] at h1
      exact EReal.coe_eq_coe_iff.mp h1.symm
    refine (hasDerivAt_exp_neg_mul.mul (hd_V.comp t hd_k)).congr_deriv ?_
    dsimp [Function.comp]; linear_combination -Real.exp (-ρ * t) * hhjb_t
  have hW_tend_zero :=
    tendsto_exp_mul_of_bounds hR hF hii hV_conc hV_smono.monotoneOn hk hε'_pos hkstar_bounds
  have hu_toReal_cont : Continuous (fun s ↦ (u (cstar s)).toReal) :=
    continuous_iff_continuousAt.mpr fun s ↦ ((hU.contDiffOn_toReal.continuousOn.continuousAt
      (Ioi_mem_nhds (hcstar_pos_all s)))).comp hcstar_cont_all.continuousAt
  have hu_cont : Continuous (fun s ↦ Real.exp (-ρ * s) * (u (cstar s)).toReal) :=
    continuous_exp_neg_mul.mul hu_toReal_cont
  have h_ftc_T : ∀ T : ℝ, 0 ≤ T →
      (∫ t in (0 : ℝ)..T, Real.exp (-ρ * t) * (u (cstar t)).toReal) =
        V k - Real.exp (-ρ * T) * V (kstar T) := fun T hT ↦ by
    rcases eq_or_lt_of_le hT with rfl | hT_pos
    · simp [hkstar0]
    have hW_cont : Continuous (fun s ↦ Real.exp (-ρ * s) * V (kstar s)) :=
      continuous_exp_neg_mul.mul
        (hV_hjb.contDiffOn.continuousOn.comp_continuous hkstar_cont_all hkstar_pos_all)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hT_pos
      (fun s hs ↦ (hW_deriv s hs.1).neg) (hu_cont.intervalIntegrable 0 T).neg.neg
      (hW_cont.continuousAt (x := 0)).continuousWithinAt.neg
      (hW_cont.continuousAt (x := T)).continuousWithinAt.neg
    simp only [Pi.neg_apply, mul_zero, Real.exp_zero, one_mul, hkstar0, neg_neg] at hftc
    linarith
  have hpos_lt : posDiscountedIntegral ρ u cstar < ⊤ := by
    let B_min : ℝ := |(u c_min).toReal|
    let h_pos : ℝ → ℝ := fun t ↦ Real.exp (-ρ * t) * ((u (cstar t)).toReal + B_min)
    have hh_nn : ∀ t : ℝ, 0 ≤ h_pos t := fun t ↦ by
      have h1 := hU.monotoneOn hc_min_pos.le (hcstar_pos_all t).le (hcstar_ge_min t)
      rw [← hU.coe_toReal hc_min_pos, ← hU.coe_toReal (hcstar_pos_all t), EReal.coe_le_coe_iff]
        at h1
      exact mul_nonneg (Real.exp_nonneg _) (by linarith [neg_le_abs ((u c_min).toReal)])
    have hh_int_T : ∀ n : ℕ,
        (∫ t in (0 : ℝ)..((n + 1 : ℕ) : ℝ), h_pos t) ≤ max (V k) 0 + |V ε'| + B_min / ρ + 1 := by
      intro n; let T : ℝ := (n + 1 : ℕ); have hT : 0 < T := by dsimp [T]; positivity
      have hsplit : (∫ t in (0 : ℝ)..T, h_pos t) =
          (∫ t in (0 : ℝ)..T, Real.exp (-ρ * t) * (u (cstar t)).toReal) +
            ∫ t in (0 : ℝ)..T, Real.exp (-ρ * t) * B_min := by
        have heq : h_pos = fun t ↦ Real.exp (-ρ * t) * (u (cstar t)).toReal +
            Real.exp (-ρ * t) * B_min := by ext t; dsimp [h_pos]; ring
        rw [heq]; dsimp only
        exact intervalIntegral.integral_add (hu_cont.intervalIntegrable 0 T)
          ((continuous_exp_neg_mul.mul continuous_const).intervalIntegrable 0 T)
      have hB_le : (∫ t in (0 : ℝ)..T, Real.exp (-ρ * t) * B_min) ≤ B_min / ρ := by
        rw [intervalIntegral.integral_mul_const, integral_exp_neg_mul_Ioc hR.ne']
        exact (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-ρ * T)]) hR.le)
          (abs_nonneg _)).trans_eq (one_div_mul_eq_div ρ B_min)
      have hWT_ge : -|V ε'| ≤ Real.exp (-ρ * T) * V (kstar T) := by
        have h1 := mul_le_mul_of_nonneg_left (hV_smono.monotoneOn hε'_pos
          (hε'_pos.trans_le (hkstar_bounds T hT.le).1) (hkstar_bounds T hT.le).1)
          (Real.exp_nonneg (-ρ * T))
        have hexp1 : Real.exp (-ρ * T) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        have h2 := mul_le_mul_of_nonneg_left (neg_abs_le (V ε')) (Real.exp_nonneg (-ρ * T))
        have h3 : -|V ε'| ≤ Real.exp (-ρ * T) * (-|V ε'|) := by nlinarith [abs_nonneg (V ε')]
        linarith
      linarith [h_ftc_T T hT.le, (le_max_left (V k) 0 : V k ≤ max (V k) 0)]
    let φ_pos : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (h_pos t)
    have hφ_meas : Measurable φ_pos := by fun_prop
    have hlint_h_lt : (∫⁻ t in Ioi (0 : ℝ), φ_pos t) < ⊤ := by
      refine (lintegral_Ioi_le_of_Ioc_nat_le
        (B := ENNReal.ofReal (max (V k) 0 + |V ε'| + B_min / ρ + 1))
        hφ_meas.aemeasurable fun n ↦ ?_).trans_lt ENNReal.ofReal_lt_top
      have hT_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hh_cont : Continuous h_pos :=
        continuous_exp_neg_mul.mul (hu_toReal_cont.add continuous_const)
      rw [← ofReal_integral_eq_lintegral_ofReal
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT_pos.le).mp
          (hh_cont.intervalIntegrable 0 _))
        (Eventually.of_forall fun t ↦ hh_nn t), ← intervalIntegral.integral_of_le hT_pos.le]
      exact ENNReal.ofReal_le_ofReal (hh_int_T n)
    have hpos_le : posDiscountedIntegral ρ u cstar ≤ ∫⁻ t in Ioi (0 : ℝ), φ_pos t := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
      have htoenn : (u (cstar t)).toENNReal ≤ ENNReal.ofReal ((u (cstar t)).toReal + B_min) := by
        cases huc : u (cstar t) with
        | bot => simp
        | top => have htop := hU.lt_top (hcstar_pos_all t).le; rw [huc] at htop; simp at htop
        | coe r =>
          rw [EReal.real_coe_toENNReal, EReal.toReal_coe]
          exact ENNReal.ofReal_le_ofReal (by linarith [abs_nonneg ((u c_min).toReal)])
      calc ENNReal.ofReal (Real.exp (-ρ * t)) * (u (cstar t)).toENNReal
        _ ≤ ENNReal.ofReal (Real.exp (-ρ * t)) * ENNReal.ofReal ((u (cstar t)).toReal + B_min) :=
            mul_le_mul_right htoenn _
        _ = φ_pos t := (ENNReal.ofReal_mul (Real.exp_nonneg _)).symm
    exact hpos_le.trans_lt hlint_h_lt
  obtain ⟨hint_u, _⟩ := integrableOn_discounted_toReal_of_finite_parts hmeas_u hpos_lt hneg_lt
  have hval_eq : discountedUtility ρ u cstar = ((V k : ℝ) : EReal) := by
    rw [discountedUtility_eq_integral_of_integrableOn hmeas_u hpos_lt hneg_lt, EReal.coe_eq_coe_iff]
    let g_int : ℝ → ℝ := fun t ↦ Real.exp (-ρ * t) * (u (cstar t)).toReal
    have hlim1 :
        Tendsto (fun n : ℕ ↦ ∫ t in (0 : ℝ)..((n + 1 : ℕ) : ℝ), g_int t) atTop (𝓝 (V k)) := by
      have heq_fn : (fun n : ℕ ↦ ∫ t in (0 : ℝ)..((n + 1 : ℕ) : ℝ), g_int t) =
          fun n : ℕ ↦ V k - Real.exp (-ρ * ((n + 1 : ℕ) : ℝ)) * V (kstar ((n + 1 : ℕ) : ℝ)) := by
        ext n; exact h_ftc_T ((n + 1 : ℕ) : ℝ) (by positivity)
      rw [heq_fn]
      simpa using tendsto_const_nhds.sub
        (hW_tend_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
    exact tendsto_nhds_unique (tendsto_intervalIntegral_to_Ioi hint_u) hlim1
  exact ⟨kstar, cstar, hkstar0, ⟨ε', hε'_pos, hkstar_bounds⟩, hkstar_deriv, rfl, hadm, hval_eq⟩

/-- **Theorem 2 (Converse to Theorem 1 via the Feedback ODE ).**
Suppose Assumptions R, U, and F hold together with conditions `(i)` and `(ii)`, and suppose the
value function $\bar{V}$ is a classical solution to the stationary HJB equation. Then for every
$k > 0$, there exists a global positive solution $k^*(t)$ to
$\dot{k}(t) = f(k(t)) - (u')^{-1}(\bar{V}'(k(t)))$ with $k^*(0) = k$, and setting
$c^*(t) = (u')^{-1}(\bar{V}'(k^*(t)))$ yields an optimal solution $(k^*, c^*) \in A_k$. -/
theorem theorem2 {ρ : ℝ} {u : ℝ → EReal} {f : ℝ → ℝ}
    (hR : AssumptionR ρ) (hU : AssumptionU u) (hF : AssumptionF f)
    (hi : Theorem2HypI u) (hii : Theorem2ConditionII ρ f)
    (hV_sol : IsClassicalHJBSolution ρ u f (valueFunctionReal ρ u f)) :
    ∀ k > 0, ∃ kstar : ℝ → ℝ,
      kstar 0 = k ∧
      (∀ t ≥ 0, 0 < kstar t) ∧
      (∀ t ≥ 0, HasDerivWithinAt kstar
        (f (kstar t) - uPrimeInv u (deriv (valueFunctionReal ρ u f) (kstar t))) (Ici 0) t) ∧
      IsOptimalSolution ρ u f k kstar
        (fun t ↦ uPrimeInv u (deriv (valueFunctionReal ρ u f) (kstar t))) := by
  have hfin : ∀ k > 0, ∃ v : ℝ, valueFunction ρ u f k = (v : EReal) := fun k hk ↦
    valueFunction_finite_of_ii hR hU hF hi hii hk
  have hV_conc := valueFunctionReal_concaveOn hU hF hfin
  have hV_pos : ∀ k > 0, 0 < deriv (valueFunctionReal ρ u f) k := fun k hk ↦
    deriv_valueFunctionReal_pos hR hU hF hi hii hV_sol hk
  intro k hk
  obtain ⟨kstar, cstar, hkstar0, ⟨ε', hε'_pos, hkstar_bnd⟩, hkstar_deriv, hcstar_eq,
    hadm, hval_eq⟩ :=
    exists_feedback_optimal_of_classical_hjb hR hU hF hi hii hV_conc hV_pos hV_sol hk
  subst hcstar_eq
  refine ⟨kstar, hkstar0, fun t ht ↦ hε'_pos.trans_le (hkstar_bnd t ht).1, hkstar_deriv,
    isOptimalSolution_iff.mpr ⟨hadm, ⟨valueFunctionReal ρ u f k, hval_eq⟩, fun k' c' hadm' ↦ ?_⟩⟩
  calc discountedUtility ρ u c'
    _ ≤ valueFunction ρ u f k := le_valueFunction_of_isAdmissible hadm'
    _ = ((valueFunctionReal ρ u f k : ℝ) : EReal) :=
        (coe_valueFunctionReal_of_finite (hfin k hk)).symm
    _ = discountedUtility ρ u (fun t ↦ uPrimeInv u (deriv (valueFunctionReal ρ u f) (kstar t))) :=
        hval_eq.symm

private theorem theorem3_of_hjb {ρ : ℝ} {u : ℝ → EReal} {f : ℝ → ℝ}
    (hR : AssumptionR ρ) (hU : AssumptionU u) (hF : AssumptionF f)
    (hi : Theorem2HypI u) (hii : Theorem2ConditionII ρ f)
    (hex : ∀ k > 0, ∃ kstar cstar,
      IsOptimalSolution ρ u f k kstar cstar ∧ ContinuousOn cstar (Ici 0))
    (hVbar_sol : IsClassicalHJBSolution ρ u f (valueFunctionReal ρ u f)) :
    ConcaveOn ℝ (Ioi 0) (valueFunctionReal ρ u f) ∧
      StrictMonoOn (valueFunctionReal ρ u f) (Ioi 0) ∧
      IsClassicalHJBSolution ρ u f (valueFunctionReal ρ u f) ∧
      ∀ V : ℝ → ℝ, ConcaveOn ℝ (Ioi 0) V → StrictMonoOn V (Ioi 0) →
        IsClassicalHJBSolution ρ u f V → EqOn V (valueFunctionReal ρ u f) (Ioi 0) := by
  have hfin : ∀ k > 0, ∃ v : ℝ, valueFunction ρ u f k = (v : EReal) := fun k hk ↦ by
    obtain ⟨_, _, hopt, _⟩ := hex k hk; exact ⟨_, hopt.valueFunction_eq.2.choose_spec.1⟩
  have hVbar_conc := valueFunctionReal_concaveOn hU hF hfin
  have hVbar_pos : ∀ k > 0, 0 < deriv (valueFunctionReal ρ u f) k := fun k hk ↦
    deriv_valueFunctionReal_pos hR hU hF hi hii hVbar_sol hk
  have hVbar_smono : StrictMonoOn (valueFunctionReal ρ u f) (Ioi 0) :=
    strictMonoOn_of_deriv_pos (convex_Ioi 0) hVbar_sol.contDiffOn.continuousOn fun x hx ↦ by
      rw [interior_Ioi] at hx; exact hVbar_pos x hx
  refine ⟨hVbar_conc, hVbar_smono, hVbar_sol, fun V hV_conc hV_smono hV_sol k hk ↦ ?_⟩
  have hV_pos : ∀ x > 0, 0 < deriv V x := by
    have hV_diff_all : ∀ z ∈ Ioi (0 : ℝ), DifferentiableAt ℝ V z := fun z hz ↦
      (hV_sol.contDiffOn.differentiableOn one_ne_zero z hz).differentiableAt (Ioi_mem_nhds hz)
    have hV_nn : ∀ z > 0, 0 ≤ deriv V z := fun z hz ↦ by
      have ht := (hasDerivAt_iff_tendsto_slope.mp (hV_diff_all z hz).hasDerivAt).mono_left
        (nhdsWithin_mono (s := Ioi z) z fun ⦃_⦄ (hy : z < _) ↦ ne_of_gt hy)
      refine ge_of_tendsto ht (eventually_nhdsWithin_of_forall fun y hy ↦ ?_)
      rw [slope_def_field]
      exact div_nonneg (sub_nonneg.mpr (hV_smono.monotoneOn hz (hz.trans hy) hy.le))
        (sub_nonneg.mpr hy.le)
    intro x hx; by_contra hnot
    have hd0 : deriv V x = 0 := le_antisymm (not_lt.mp hnot) (hV_nn x hx)
    have hconst : ∀ z ∈ Icc x (x + 1), deriv V z = 0 := fun z hz ↦
      le_antisymm (hd0 ▸ hV_conc.antitoneOn_deriv hV_diff_all hx (hx.trans_le hz.1) hz.1)
        (hV_nn z (hx.trans_le hz.1))
    have heq1 : V (x + 1) = V x :=
      (convex_Icc x (x + 1)).is_const_of_fderivWithin_eq_zero
        (fun z hz ↦ (hV_diff_all z (hx.trans_le hz.1)).differentiableWithinAt)
        (fun z hz ↦ by
          rw [(hV_diff_all z (hx.trans_le hz.1)).hasFDerivAt.hasFDerivWithinAt.fderivWithin
            (uniqueDiffOn_Icc (by linarith : x < x + 1) z hz)]
          exact ContinuousLinearMap.ext fun _ ↦ by simp [hconst z hz])
        (right_mem_Icc.mpr (by linarith)) (left_mem_Icc.mpr (by linarith))
    have hx_ioi : x ∈ Ioi (0 : ℝ) := hx
    have hx1_ioi : x + 1 ∈ Ioi (0 : ℝ) := by rw [mem_Ioi]; linarith
    linarith [heq1, hV_smono hx_ioi hx1_ioi (by linarith : x < x + 1)]
  apply le_antisymm
  · obtain ⟨_, _, _, _, _, _, hadmV, hvalV⟩ :=
      exists_feedback_optimal_of_classical_hjb hR hU hF hi hii hV_conc hV_pos hV_sol hk
    have hle := le_valueFunction_of_isAdmissible hadmV
    rwa [hvalV, ← coe_valueFunctionReal_of_finite (hfin k hk), EReal.coe_le_coe_iff] at hle
  · obtain ⟨kstar, cstar, hkstar0, ⟨ε', hε'_pos, hkstar_bnd⟩, hkstar_deriv, hcstar_eq,
      hadm_bar, hval_bar⟩ :=
      exists_feedback_optimal_of_classical_hjb hR hU hF hi hii hVbar_conc hVbar_pos hVbar_sol hk
    have hkstar_pos : ∀ t ≥ 0, 0 < kstar t := fun t ht ↦ hε'_pos.trans_le (hkstar_bnd t ht).1
    have hcstar_pos : ∀ t ≥ 0, 0 < cstar t := fun t ht ↦ by
      rw [hcstar_eq]; exact uPrimeInv_pos hi (hVbar_pos _ (hkstar_pos t ht))
    have hkstar_cont : ContinuousOn kstar (Ici 0) := fun t ht ↦
      (hkstar_deriv t ht).continuousWithinAt
    have hcstar_cont : ContinuousOn cstar (Ici 0) := by
      rw [hcstar_eq]
      exact (uPrimeInv_continuousOn hi).comp
        ((hVbar_sol.contDiffOn.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl).comp
          hkstar_cont hkstar_pos) fun t ht ↦ hVbar_pos _ (hkstar_pos t ht)
    have hW_deriv : ∀ t > 0,
        HasDerivAt (fun s ↦ Real.exp (-ρ * s) * V (kstar s))
          (-(Real.exp (-ρ * t) *
            (ρ * V (kstar t) - (f (kstar t) - cstar t) * deriv V (kstar t)))) t := fun t ht ↦ by
      have hd_k : HasDerivAt kstar (f (kstar t) - cstar t) t := by
        have h1 := (hkstar_deriv t ht.le).hasDerivAt
          (Filter.mem_of_superset (Ioi_mem_nhds ht) Ioi_subset_Ici_self)
        have hc_t := congrFun hcstar_eq t; rwa [← hc_t] at h1
      have hd_V : HasDerivAt V (deriv V (kstar t)) (kstar t) :=
        ((hV_sol.contDiffOn.differentiableOn one_ne_zero (kstar t)
          (hkstar_pos t ht.le)).differentiableAt (Ioi_mem_nhds (hkstar_pos t ht.le))).hasDerivAt
      refine (hasDerivAt_exp_neg_mul.mul (hd_V.comp t hd_k)).congr_deriv ?_
      dsimp [Function.comp]; ring
    have hu_le_hjb : ∀ t ≥ 0,
        Real.exp (-ρ * t) * (u (cstar t)).toReal ≤
          Real.exp (-ρ * t) *
            (ρ * V (kstar t) - (f (kstar t) - cstar t) * deriv V (kstar t)) := fun t ht ↦ by
      have h1 := (le_hjbHamiltonian_of_nonneg (u := u) (f := f)
        (k := kstar t) (p := deriv V (kstar t)) (hcstar_pos t ht).le).trans_eq
        (hV_sol.hjb_eq (hkstar_pos t ht))
      rw [← hU.coe_toReal (hcstar_pos t ht), ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
      exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_nonneg _)
    have h_int_T_le : ∀ n : ℕ,
        (∫ t in (0 : ℝ)..((n + 1 : ℕ) : ℝ), Real.exp (-ρ * t) * (u (cstar t)).toReal) ≤
          V k - Real.exp (-ρ * ((n + 1 : ℕ) : ℝ)) * V (kstar ((n + 1 : ℕ) : ℝ)) := fun n ↦ by
      let T : ℝ := (n + 1 : ℕ); have hT : 0 < T := by dsimp [T]; positivity
      have hu_c : ContinuousOn (fun t ↦ Real.exp (-ρ * t) * (u (cstar t)).toReal) (Icc 0 T) :=
        continuous_exp_neg_mul.continuousOn.mul fun t ht ↦
          ((hU.contDiffOn_toReal.continuousOn.continuousAt
            (Ioi_mem_nhds (hcstar_pos t ht.1))).comp_continuousWithinAt
            (hcstar_cont t ht.1)).mono Icc_subset_Ici_self
      have hW_ci : ContinuousOn (fun t ↦ Real.exp (-ρ * t) * V (kstar t)) (Ici 0) :=
        continuous_exp_neg_mul.continuousOn.mul
          (hV_sol.contDiffOn.continuousOn.comp hkstar_cont hkstar_pos)
      have hrhs_c : ContinuousOn (fun t ↦
          Real.exp (-ρ * t) *
            (ρ * V (kstar t) - (f (kstar t) - cstar t) * deriv V (kstar t))) (Icc 0 T) :=
        continuous_exp_neg_mul.continuousOn.mul ((continuousOn_const.mul
          (hV_sol.contDiffOn.continuousOn.comp (hkstar_cont.mono Icc_subset_Ici_self)
            fun t ht ↦ hkstar_pos t ht.1)).sub
          (((hF.continuousOn.comp (hkstar_cont.mono Icc_subset_Ici_self)
              fun t ht ↦ (hkstar_pos t ht.1).le).sub (hcstar_cont.mono Icc_subset_Ici_self)).mul
            ((hV_sol.contDiffOn.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl).comp
              (hkstar_cont.mono Icc_subset_Ici_self) fun t ht ↦ hkstar_pos t ht.1)))
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hT
        (fun s hs ↦ (hW_deriv s hs.1).neg)
        (hrhs_c.intervalIntegrable_of_Icc (μ := volume) hT.le).neg.neg
        ((hW_ci 0 le_rfl).mono Ioi_subset_Ici_self).neg
        (((hW_ci T hT.le).continuousAt (Ici_mem_nhds hT)).continuousWithinAt).neg
      simp only [Pi.neg_apply, mul_zero, Real.exp_zero, one_mul, hkstar0, neg_neg] at hftc
      have hmono := intervalIntegral.integral_mono_on hT.le
        (hu_c.intervalIntegrable_of_Icc (μ := volume) hT.le)
        (hrhs_c.intervalIntegrable_of_Icc (μ := volume) hT.le)
        fun t ht ↦ hu_le_hjb t ht.1
      dsimp [T] at hftc hmono; linarith
    have hW_tend :=
      (tendsto_exp_mul_of_bounds hR hF hii hV_conc hV_smono.monotoneOn hk hε'_pos hkstar_bnd).comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    have hfin_parts := finite_parts_of_discountedUtility_eq_coe hadm_bar.integralDefined hval_bar
    obtain ⟨hint_u, _⟩ := integrableOn_discounted_toReal_of_finite_parts
      hadm_bar.integralDefined.measurable hfin_parts.1 hfin_parts.2
    have hval_eq := discountedUtility_eq_integral_of_integrableOn
      hadm_bar.integralDefined.measurable hfin_parts.1 hfin_parts.2
    rw [hval_bar, EReal.coe_eq_coe_iff] at hval_eq
    have hlim_lhs : Tendsto (fun n : ℕ ↦
        ∫ t in (0 : ℝ)..((n + 1 : ℕ) : ℝ), Real.exp (-ρ * t) * (u (cstar t)).toReal)
        atTop (𝓝 (valueFunctionReal ρ u f k)) := by
      rw [hval_eq]; exact tendsto_intervalIntegral_to_Ioi hint_u
    have hlim_rhs : Tendsto (fun n : ℕ ↦
        V k - Real.exp (-ρ * ((n + 1 : ℕ) : ℝ)) * V (kstar ((n + 1 : ℕ) : ℝ)))
        atTop (𝓝 (V k)) := by simpa using tendsto_const_nhds.sub hW_tend
    exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Eventually.of_forall h_int_T_le)

/-- **Theorem 3 (Uniqueness of Concave Increasing Classical HJB Solution).**
Suppose Assumptions R, U, and F hold together with conditions `(i)` and `(ii)` of Theorem 2, and
suppose that for every $k > 0$ there exists an optimal solution $(k^*, c^*) \in A_k$ such that
$c^*$ is continuous on $\mathbb{R}_+$. Then the value function $\bar{V}$ is concave and strictly
increasing on $\mathbb{R}_{++}$, is a classical solution to the HJB equation, and is the unique
concave strictly increasing classical solution to the HJB equation on $\mathbb{R}_{++}$. -/
theorem theorem3 {ρ : ℝ} {u : ℝ → EReal} {f : ℝ → ℝ}
    (hR : AssumptionR ρ) (hU : AssumptionU u) (hF : AssumptionF f)
    (hi : Theorem2HypI u) (hii : Theorem2ConditionII ρ f)
    (hex : ∀ k > 0, ∃ kstar cstar,
      IsOptimalSolution ρ u f k kstar cstar ∧ ContinuousOn cstar (Ici 0)) :
    ConcaveOn ℝ (Ioi 0) (valueFunctionReal ρ u f) ∧
      StrictMonoOn (valueFunctionReal ρ u f) (Ioi 0) ∧
      IsClassicalHJBSolution ρ u f (valueFunctionReal ρ u f) ∧
      ∀ V : ℝ → ℝ, ConcaveOn ℝ (Ioi 0) V → StrictMonoOn V (Ioi 0) →
        IsClassicalHJBSolution ρ u f V → EqOn V (valueFunctionReal ρ u f) (Ioi 0) :=
  theorem3_of_hjb hR hU hF hi hii hex (theorem1 hR hU hF hex)

end FeedbackODEAndTheorems2And3

end Papers.arxiv_2203_10595
