module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guanlong Bao, Fangqin Ye, "A Carleson type
   measure and a family of M\"obius invariant function spaces", arXiv:2208.03706v1,
   https://arxiv.org/abs/2208.03706. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CoronaCauchyBeltrami.FrostmanBlaschke.Dyadic
public import Papers.arxiv_2208_03706.BasicProperties
public import Papers.arxiv_2208_03706.InterpolatingBlaschke
public import Papers.arxiv_2208_03706.LemmaD

import PaperLib.Analysis.CoronaCauchyBeltrami.BlaschkeFactor
import PaperLib.Analysis.CoronaCauchyBeltrami.FrostmanBlaschke.Defs
import PaperLib.Analysis.CoronaCauchyBeltrami.HardyBoundary
import PaperLib.Analysis.CoronaCauchyBeltrami.StolzFrostmanBounds
import PaperLib.Analysis.InnerFunctionRegularity.Sharpness
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Convex.Contractible
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Complex.Conformal.Area
import TauCeti.Analysis.Complex.Conformal.Hyperbolic.Triangle

/-!
# Inner Functions and Blaschke Products in $F(p, p-2, s)$

Formalizes the Pérez-González–Rättyä characterizations of Blaschke products and general inner
functions in the Möbius-invariant spaces $F(p, p-2, s)$ for $0 < s < 1$, proved in Lean with
standard axioms for Guanlong Bao and Fangqin Ye, *"A Carleson type measure and a family of Möbius
invariant function spaces"* (`arXiv:2208.03706v1`).

## Main declarations
- **Sufficiency for Blaschke products**:
  `fSpaceEnergy_blaschke_le_sCarlesonSup`, `blaschke_memFSpace_of_isSCarlesonMeasure`,
  `blaschke_memFSpace_of_isSCarlesonMeasure_radial`.
- **Necessity for Blaschke products**:
  `isSCarlesonMeasure_of_blaschke_memFSpace`, `isSCarlesonMeasure_radial_of_blaschke_memFSpace`,
  `blaschke_memFSpace_iff_isSCarlesonMeasure`, `blaschke_memFSpace_iff_isSCarlesonMeasure_radial`.
- **Elimination of singular inner factors and general inner characterization**:
  `exists_blaschke_of_inner_memFSpace`, `not_memFSpace_atomicDiskSingularInner`,
  `inner_memFSpace_iff_blaschke_isSCarlesonMeasure`,
  `inner_memFSpace_iff_blaschke_isSCarlesonMeasure_sq`.
- **Non-vacuity witnesses on the infinite dyadic Blaschke sequence**:
  `isSCarlesonMeasure_dyadicBlaschkeSeq`, `memFSpace_blaschkeSeqMap_dyadicBlaschkeSeq`.

## Source correspondence
`main.tex` (`arXiv:2208.03706v1`):
- Section 2, Theorem A (`\label{1F-Inner}`, lines 199–202):
  `inner_memFSpace_iff_blaschke_isSCarlesonMeasure`,
  `inner_memFSpace_iff_blaschke_isSCarlesonMeasure_sq`.
- Section 3, Pérez-González–Rättyä Blaschke necessity criterion (`main.tex` line 386):
  `isSCarlesonMeasure_of_blaschke_memFSpace`,
  `blaschke_memFSpace_iff_isSCarlesonMeasure`.
-/

@[expose] public section

namespace Papers.arxiv_2208_03706

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal NNReal Real

noncomputable section

/-! ### 1. Conformal Defect Change of Variables and Subadditive `ℝ≥0∞` Sums -/

section FoundationalHelpers

private lemma priv_diskArea_ae_mem_ball : ∀ᵐ z ∂Complex.diskArea, z ∈ ball (0 : ℂ) 1 := by
  rw [ae_iff, Complex.diskArea_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.restrict_apply' measurableSet_ball,
    show {z : ℂ | z ∉ ball (0 : ℂ) 1} ∩ ball (0 : ℂ) 1 = ∅ from
      Set.eq_empty_iff_forall_notMem.mpr fun _ h ↦ h.1 h.2, measure_empty, mul_zero]

private lemma priv_one_sub_norm_sq_pos {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 0 < 1 - ‖z‖ ^ 2 :=
  TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp hz)

private lemma priv_measurable_mobiusInvolution (a : ℂ) :
    Measurable (Complex.mobiusInvolution a) := by
  rw [funext (Complex.mobiusInvolution_def a)]; fun_prop

private lemma priv_measurableSet_pseudoHyperbolicDisk (a : ℂ) (r : ℝ) :
    MeasurableSet (pseudoHyperbolicDisk a r) := by
  simp_rw [pseudoHyperbolicDisk_def, pseudoHyperbolicExpr_eq_norm_mobiusInvolution]
  exact measurableSet_ball.inter
    (measurableSet_lt (priv_measurable_mobiusInvolution a).norm measurable_const)

private lemma priv_measurable_indicator_ball {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E] [Zero E] {R : ℝ} {g : ℂ → E} (hg : ContinuousOn g (ball (0 : ℂ) R)) :
    Measurable ((ball (0 : ℂ) R).indicator g) := by
  refine measurable_of_isOpen fun V hV ↦ ?_; rw [Set.indicator_preimage]
  have h1 : MeasurableSet (g ⁻¹' V ∩ ball (0 : ℂ) R) :=
    Set.inter_comm _ _ ▸ (hg.isOpen_inter_preimage isOpen_ball hV).measurableSet
  by_cases h0 : (0 : E) ∈ V
  · rw [Set.ite, show ((0 : ℂ → E) ⁻¹' V) = Set.univ from Set.ext fun _ ↦ ⟨fun _ ↦ trivial,
      fun _ ↦ h0⟩, Set.sdiff_eq, Set.univ_inter]
    exact h1.union (measurableSet_ball (x := (0 : ℂ)) (ε := R)).compl
  · rw [Set.ite, show ((0 : ℂ → E) ⁻¹' V) = ∅ from Set.ext fun _ ↦ ⟨fun h ↦ h0 h, False.elim⟩,
      Set.empty_sdiff, Set.union_empty]; exact h1

private lemma priv_lintegral_defect_mobius_eq (q s : ℝ) (H : ℂ → ℂ) {a : ℂ}
    (ha : a ∈ ball (0 : ℂ) 1) :
    ∫⁻ z, ENNReal.ofReal
        ((1 - ‖H z‖ ^ 2) ^ q * (1 - ‖z‖ ^ 2) ^ (-2 : ℝ) *
          (1 - ‖Complex.mobiusInvolution a z‖ ^ 2) ^ s) ∂Complex.diskArea =
      ∫⁻ w, ENNReal.ofReal
        ((1 - ‖H (Complex.mobiusInvolution a w)‖ ^ 2) ^ q *
          (1 - ‖w‖ ^ 2) ^ (s - 2)) ∂Complex.diskArea := by
  have hφ := isDiskAutomorphism_mobiusInvolution ha
  rw [Complex.diskArea_def, lintegral_smul_measure, lintegral_smul_measure]
  congr 1
  have hc := TauCeti.lintegral_image_eq_lintegral_enorm_deriv_sq_mul
    (fun w hw ↦ hφ.1.differentiableAt (isOpen_ball.mem_nhds hw)) measurableSet_ball hφ.injOn
    (fun z ↦ ENNReal.ofReal ((1 - ‖H z‖ ^ 2) ^ q * (1 - ‖z‖ ^ 2) ^ (-2 : ℝ) *
      (1 - ‖Complex.mobiusInvolution a z‖ ^ 2) ^ s))
  rw [hφ.bijOn.image_eq] at hc; rw [hc]
  refine setLIntegral_congr_fun measurableSet_ball fun w hw ↦ ?_
  have hw_pos := priv_one_sub_norm_sq_pos hw
  have hsp := norm_deriv_aut_mul_one_sub_sq hφ hw
  have hd_pos : 0 < ‖deriv (Complex.mobiusInvolution a) w‖ :=
    pos_of_mul_pos_left (hsp.symm ▸ priv_one_sub_norm_sq_pos (hφ.mapsTo hw)) hw_pos.le
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _),
    Complex.mobiusInvolution_involutive (mem_ball_zero_iff.mp ha) (mem_ball_zero_iff.mp hw).le]
  congr 1
  rw [← hsp, Real.mul_rpow hd_pos.le hw_pos.le,
    show ‖deriv (Complex.mobiusInvolution a) w‖ ^ 2 *
        ((1 - ‖H (Complex.mobiusInvolution a w)‖ ^ 2) ^ q *
          (‖deriv (Complex.mobiusInvolution a) w‖ ^ (-2 : ℝ) * (1 - ‖w‖ ^ 2) ^ (-2 : ℝ)) *
          (1 - ‖w‖ ^ 2) ^ s) =
      (1 - ‖H (Complex.mobiusInvolution a w)‖ ^ 2) ^ q *
        (‖deriv (Complex.mobiusInvolution a) w‖ ^ (2 : ℝ) *
          ‖deriv (Complex.mobiusInvolution a) w‖ ^ (-2 : ℝ)) *
        ((1 - ‖w‖ ^ 2) ^ s * (1 - ‖w‖ ^ 2) ^ (-2 : ℝ)) by rw [Real.rpow_two]; ring,
    ← Real.rpow_add hd_pos, add_neg_cancel, Real.rpow_zero, mul_one,
    ← Real.rpow_add hw_pos, ← sub_eq_add_neg]

private lemma priv_ennreal_add_rpow_le {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (x y : ℝ≥0∞) :
    (x + y) ^ p ≤ x ^ p + y ^ p := by
  by_cases hx_top : x = ⊤
  · subst hx_top; simp [ENNReal.top_rpow_of_pos hp0]
  by_cases hy_top : y = ⊤
  · subst hy_top; simp [ENNReal.top_rpow_of_pos hp0]
  by_cases hx0 : x = 0
  · subst hx0; simp [ENNReal.zero_rpow_of_pos hp0]
  by_cases hy0 : y = 0
  · subst hy0; simp [ENNReal.zero_rpow_of_pos hp0]
  have ha_pos : 0 < x.toReal := ENNReal.toReal_pos hx0 hx_top
  have hb_pos : 0 < y.toReal := ENNReal.toReal_pos hy0 hy_top
  have hab_pos : 0 < x.toReal + y.toReal := add_pos ha_pos hb_pos
  rw [← ENNReal.ofReal_toReal hx_top, ← ENNReal.ofReal_toReal hy_top,
    ← ENNReal.ofReal_add ha_pos.le hb_pos.le,
    ENNReal.ofReal_rpow_of_nonneg hab_pos.le hp0.le,
    ENNReal.ofReal_rpow_of_nonneg ha_pos.le hp0.le,
    ENNReal.ofReal_rpow_of_nonneg hb_pos.le hp0.le,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : x.toReal / (x.toReal + y.toReal) ≤ (x.toReal / (x.toReal + y.toReal)) ^ p := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge (div_pos ha_pos hab_pos)
        ((div_le_one hab_pos).mpr (by linarith)) hp1
  have h2 : y.toReal / (x.toReal + y.toReal) ≤ (y.toReal / (x.toReal + y.toReal)) ^ p := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge (div_pos hb_pos hab_pos)
        ((div_le_one hab_pos).mpr (by linarith)) hp1
  rw [Real.div_rpow ha_pos.le hab_pos.le] at h1
  rw [Real.div_rpow hb_pos.le hab_pos.le] at h2
  have hsum : 1 ≤ (x.toReal ^ p + y.toReal ^ p) / (x.toReal + y.toReal) ^ p := by
    calc (1 : ℝ) = x.toReal / (x.toReal + y.toReal) + y.toReal / (x.toReal + y.toReal) := by
          rw [← add_div, div_self hab_pos.ne']
      _ ≤ x.toReal ^ p / (x.toReal + y.toReal) ^ p +
            y.toReal ^ p / (x.toReal + y.toReal) ^ p := add_le_add h1 h2
      _ = (x.toReal ^ p + y.toReal ^ p) / (x.toReal + y.toReal) ^ p := (add_div _ _ _).symm
  exact (one_le_div (Real.rpow_pos_of_pos hab_pos p)).mp hsum

private lemma priv_ennreal_finset_sum_rpow_le {ι : Type*} {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (s : Finset ι) (f : ι → ℝ≥0∞) :
    (∑ k ∈ s, f k) ^ p ≤ ∑ k ∈ s, (f k) ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ENNReal.zero_rpow_of_pos hp0]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (priv_ennreal_add_rpow_le hp0 hp1 _ _).trans (add_le_add le_rfl ih)

private lemma priv_ennreal_tsum_rpow_le {ι : Type*} {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (f : ι → ℝ≥0∞) :
    (∑' k : ι, f k) ^ p ≤ ∑' k : ι, (f k) ^ p := by
  rw [tsum_eq_iSup_sum, tsum_eq_iSup_sum]
  have hlim : Tendsto (fun s : Finset ι ↦ (∑ k ∈ s, f k) ^ p) atTop
      (𝓝 ((⨆ s : Finset ι, ∑ k ∈ s, f k) ^ p)) :=
    (ENNReal.continuous_rpow_const.tendsto _).comp
      (tendsto_atTop_iSup fun s t hst ↦ Finset.sum_le_sum_of_subset hst)
  refine le_of_tendsto hlim (Eventually.of_forall fun s ↦ ?_)
  exact (priv_ennreal_finset_sum_rpow_le hp0 hp1 s f).trans
    (le_iSup (fun t : Finset ι ↦ ∑ k ∈ t, (f k) ^ p) s)

private lemma priv_exp_decay_param_bound_of_defect_integral_le {s q K t : ℝ}
    (_hs0 : 0 < s) (hs1 : s < 1) (hq : 0 ≤ q) (hK : 0 ≤ K) {G : ℂ → ℂ}
    (hG_int : ∫⁻ w, ENNReal.ofReal ((1 - ‖G w‖ ^ 2) ^ q * (1 - ‖w‖ ^ 2) ^ (s - 2))
        ∂Complex.diskArea ≤ ENNReal.ofReal K)
    (hG_dec : ∀ w ∈ ball (0 : ℂ) 1,
      ‖G w‖ ^ 2 ≤ Real.exp (-(t / 3) * (1 - ‖w‖ ^ 2))) :
    t ≤ 3 * (1 + (1 - s) * (2 : ℝ) ^ q * K) ^ (1 / (1 - s)) + 3 := by
  have h1ms : 0 < 1 - s := sub_pos.mpr hs1
  have hbase_ge : 1 ≤ (1 + (1 - s) * (2 : ℝ) ^ q * K) ^ (1 / (1 - s)) :=
    Real.one_le_rpow
      (by linarith [mul_nonneg (mul_nonneg h1ms.le (Real.rpow_nonneg zero_le_two q)) hK])
      (by positivity)
  by_cases ht6 : t < 6
  · linarith
  push Not at ht6
  have ht_pos : 0 < t := by linarith
  set δ : ℝ := 3 / t
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hδ_le_half : δ ≤ 1 / 2 := by
    dsimp [δ]; rw [div_le_div_iff₀ ht_pos zero_lt_two]; linarith
  set R : ℝ := √(1 - δ)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by linarith)
  have hR_lt1 : R < 1 := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
  have h1R2 : 1 - R ^ 2 = δ := by dsimp [R]; rw [Real.sq_sqrt (by linarith)]; ring
  have hexp_neg1 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le zero_lt_two (by linarith [Real.add_one_le_exp (1 : ℝ)])
  have hpt_ball : ∀ w ∈ ball (0 : ℂ) R,
      ENNReal.ofReal ((2 : ℝ) ^ (-q) * (1 - ‖w‖ ^ 2) ^ (s - 2)) ≤
        ENNReal.ofReal ((1 - ‖G w‖ ^ 2) ^ q * (1 - ‖w‖ ^ 2) ^ (s - 2)) := fun w hw ↦ by
    have hwR : ‖w‖ < R := mem_ball_zero_iff.mp hw
    have hw1 : w ∈ ball (0 : ℂ) 1 := ball_subset_ball hR_lt1.le hw
    have hw_sq_lt : ‖w‖ ^ 2 < R ^ 2 := pow_lt_pow_left₀ hwR (norm_nonneg w) two_ne_zero
    have h1w2_gt : δ < 1 - ‖w‖ ^ 2 := by linarith [h1R2]
    have hexp_lt : -(t / 3) * (1 - ‖w‖ ^ 2) < -1 := by
      have hmul : 1 < (t / 3) * (1 - ‖w‖ ^ 2) := by
        calc (1 : ℝ) = (t / 3) * δ := by dsimp [δ]; field_simp [ht_pos.ne']
          _ < (t / 3) * (1 - ‖w‖ ^ 2) := mul_lt_mul_of_pos_left h1w2_gt (by positivity)
      linarith
    have hGw_le : ‖G w‖ ^ 2 ≤ 1 / 2 :=
      (hG_dec w hw1).trans ((Real.exp_le_exp.mpr hexp_lt.le).trans hexp_neg1)
    have hdef_ge : (2 : ℝ) ^ (-q) ≤ (1 - ‖G w‖ ^ 2) ^ q := by
      rw [Real.rpow_neg zero_le_two, ← Real.inv_rpow zero_le_two, inv_eq_one_div]
      exact Real.rpow_le_rpow (by norm_num) (by linarith) hq
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hdef_ge
      (Real.rpow_nonneg (priv_one_sub_norm_sq_pos hw1).le _))
  have hpolar := setLIntegral_ball_diskArea_eq_lintegral_circleAverage hR_lt1.le
    (F := fun w : ℂ ↦ (2 : ℝ) ^ (-q) * (1 - ‖w‖ ^ 2) ^ (s - 2))
    (continuousOn_const.mul
      ((continuousOn_const.sub (continuous_norm.pow 2).continuousOn).rpow_const
        fun w hw ↦ Or.inl (priv_one_sub_norm_sq_pos hw).ne'))
    (fun w hw ↦ mul_nonneg (by positivity) (Real.rpow_nonneg (priv_one_sub_norm_sq_pos hw).le _))
  have hca_eq : ∀ ρ ∈ Ioo (0 : ℝ) R,
      ENNReal.ofReal (2 * ρ *
          Real.circleAverage (fun w : ℂ ↦ (2 : ℝ) ^ (-q) * (1 - ‖w‖ ^ 2) ^ (s - 2)) 0 ρ) =
        ENNReal.ofReal ((2 : ℝ) ^ (-q) * (2 * ρ * (1 - ρ ^ 2) ^ (s - 2))) := fun ρ hρ ↦ by
    congr 1
    rw [Real.circleAverage_def,
      intervalIntegral.integral_congr (μ := volume)
        (f := fun θ ↦ (2 : ℝ) ^ (-q) * (1 - ‖circleMap 0 ρ θ‖ ^ 2) ^ (s - 2))
        (g := fun _ ↦ (2 : ℝ) ^ (-q) * (1 - ρ ^ 2) ^ (s - 2)) fun θ _ ↦ by
        dsimp only; rw [norm_circleMap_zero, abs_of_pos hρ.1],
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, smul_eq_mul]
    field_simp [Real.two_pi_pos.ne']
  have hrad_val : ∫⁻ ρ in Ioo (0 : ℝ) R,
      ENNReal.ofReal ((2 : ℝ) ^ (-q) * (2 * ρ * (1 - ρ ^ 2) ^ (s - 2))) =
        ENNReal.ofReal ((2 : ℝ) ^ (-q) * (((t / 3) ^ (1 - s) - 1) / (1 - s))) := by
    have hcont : ContinuousOn
        (fun ρ : ℝ ↦ (2 : ℝ) ^ (-q) * (2 * ρ * (1 - ρ ^ 2) ^ (s - 2))) (Icc (0 : ℝ) R) :=
      continuousOn_const.mul ((continuous_const.mul continuous_id).continuousOn.mul
        ((continuousOn_const.sub (continuous_pow 2).continuousOn).rpow_const fun ρ hρ ↦
          Or.inl (by
            have hpos : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2, hR_lt1]
            exact hpos.ne')))
    rw [← ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        (ae_restrict_of_forall_mem measurableSet_Ioo fun ρ hρ ↦ by
          have hpos : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2, hR_lt1]
          exact mul_nonneg (by positivity) (mul_nonneg (by linarith [hρ.1])
            (Real.rpow_nonneg hpos.le _))),
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR_pos.le,
      intervalIntegral.integral_const_mul]
    congr 2
    have hd : ∀ ρ ∈ uIcc (0 : ℝ) R,
        HasDerivAt (fun x : ℝ ↦ (1 - s)⁻¹ * (1 - x ^ 2) ^ (s - 1))
          (2 * ρ * (1 - ρ ^ 2) ^ (s - 2)) ρ := fun ρ hρ ↦ by
      rw [uIcc_of_le hR_pos.le] at hρ
      have h1x : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2, hR_lt1]
      have hp2 : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-(2 * ρ)) ρ := by
        simpa using (hasDerivAt_pow 2 ρ).const_sub 1
      refine ((hp2.rpow_const (Or.inl h1x.ne')).const_mul (1 - s)⁻¹).congr_deriv ?_
      rw [show s - 1 - 1 = s - 2 by ring]
      field_simp [h1ms.ne']
      ring
    have hc2 : ContinuousOn (fun ρ : ℝ ↦ 2 * ρ * (1 - ρ ^ 2) ^ (s - 2)) (uIcc (0 : ℝ) R) := by
      rw [uIcc_of_le hR_pos.le]
      exact (continuous_const.mul continuous_id).continuousOn.mul
        ((continuousOn_const.sub (continuous_pow 2).continuousOn).rpow_const fun ρ hρ ↦
          Or.inl (by
            have hpos : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2, hR_lt1]
            exact hpos.ne'))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc2.intervalIntegrable]
    simp only [zero_pow two_ne_zero, sub_zero, Real.one_rpow, mul_one]
    have hRR : 1 - R * R = 3 / t := by rw [← sq, h1R2]
    have hpow_eq : (3 / t) ^ (s - 1) = (t / 3) ^ (1 - s) := by
      rw [show s - 1 = -(1 - s) by ring, Real.rpow_neg (by positivity),
        Real.div_rpow zero_le_three ht_pos.le, inv_div, Real.div_rpow ht_pos.le zero_le_three]
    rw [sq, hRR, hpow_eq]
    ring
  have hineq_enn :
      ENNReal.ofReal ((2 : ℝ) ^ (-q) * (((t / 3) ^ (1 - s) - 1) / (1 - s))) ≤
        ENNReal.ofReal K := by
    rw [← hrad_val, ← setLIntegral_congr_fun measurableSet_Ioo hca_eq, ← hpolar]
    exact ((setLIntegral_mono' measurableSet_ball hpt_ball).trans
      (setLIntegral_le_lintegral _ _)).trans hG_int
  have hreal := (ENNReal.ofReal_le_ofReal_iff hK).mp hineq_enn
  have hpow_le : (t / 3) ^ (1 - s) ≤ 1 + (1 - s) * (2 : ℝ) ^ q * K := by
    have hm := mul_le_mul_of_nonneg_left hreal (mul_nonneg h1ms.le (Real.rpow_nonneg zero_le_two q))
    have hlhs : (1 - s) * (2 : ℝ) ^ q *
        ((2 : ℝ) ^ (-q) * (((t / 3) ^ (1 - s) - 1) / (1 - s))) = (t / 3) ^ (1 - s) - 1 := by
      calc (1 - s) * (2 : ℝ) ^ q * ((2 : ℝ) ^ (-q) * (((t / 3) ^ (1 - s) - 1) / (1 - s)))
          = ((2 : ℝ) ^ q * (2 : ℝ) ^ (-q)) * ((1 - s) * (((t / 3) ^ (1 - s) - 1) / (1 - s))) := by
            ring
        _ = (t / 3) ^ (1 - s) - 1 := by
            rw [← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero, one_mul,
              mul_div_cancel₀ _ h1ms.ne']
    rw [hlhs] at hm
    linarith
  have ht3_le : t / 3 ≤ (1 + (1 - s) * (2 : ℝ) ^ q * K) ^ (1 / (1 - s)) := by
    calc t / 3 = ((t / 3) ^ (1 - s)) ^ (1 / (1 - s)) := by
          rw [← Real.rpow_mul (by positivity), mul_one_div_cancel h1ms.ne', Real.rpow_one]
      _ ≤ (1 + (1 - s) * (2 : ℝ) ^ q * K) ^ (1 / (1 - s)) :=
          Real.rpow_le_rpow (by positivity) hpow_le (by positivity)
  linarith

end FoundationalHelpers

/-! ### 2. Sufficiency: $s$-Carleson Zeros Imply $B \in F(p, p-2, s)$ -/

section BlaschkeSufficiency

/-- **Quantitative $F(p, p-2, s)$ energy bound for Blaschke products**: for $0 < s < 1$ and
$p > \max\{s, 1 - s\}$, there exists $C > 0$ depending only on $(p, s)$ such that every Blaschke
product $B$ on $\mathbb{D}$ with zero family $z : \iota \to \mathbb{C}$ satisfies
`fSpaceEnergy p s B ≤ ENNReal.ofReal C * sCarlesonSup s (seqCarlesonMeasureSq s z)`. -/
theorem fSpaceEnergy_blaschke_le_sCarlesonSup {p s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hp : max s (1 - s) < p) :
    ∃ C > 0, ∀ {ι : Type*} {z : ι → ℂ} {B : ℂ → ℂ},
      Complex.IsDiskBlaschkeProductWithZeros B z →
      fSpaceEnergy p s B ≤ ENNReal.ofReal C * sCarlesonSup s (seqCarlesonMeasureSq s z) := by
  let p₀ : ℝ := min p ((max s (1 - s) + 1) / 2)
  have hmax_lt1 : max s (1 - s) < 1 := max_lt hs1 (by linarith)
  have hp₀_gt_max : max s (1 - s) < p₀ := lt_min hp (by linarith)
  have hp₀_gt_s : s < p₀ := (le_max_left s (1 - s)).trans_lt hp₀_gt_max
  have hp₀_gt_1ms : 1 - s < p₀ := (le_max_right s (1 - s)).trans_lt hp₀_gt_max
  have hp₀_pos : 0 < p₀ := hs0.trans hp₀_gt_s
  have hp₀_le1 : p₀ ≤ 1 := (min_le_right _ _).trans (by linarith)
  have hp₀_lep : p₀ ≤ p := min_le_left _ _
  obtain ⟨C_FR, hC_FR_pos, hFR⟩ := forelliRudin_diskArea_le
    (α := p₀ + s - 2) (β := p₀ - s) (by linarith) (by linarith)
  refine ⟨C_FR, hC_FR_pos, fun {ι z B} hB ↦ ?_⟩
  obtain ⟨hB_diff, hz_bl, u, hB_eq⟩ :=
    isDiskBlaschkeProductWithZeros_iff_exists_blaschkeSeqMap.mp hB
  have _ : Countable ι := countable_of_isBlaschkeSeq hz_bl
  have hmono := fSpaceEnergy_mono_of_norm_le_one hp₀_pos hp₀_lep s hB_diff
    (fun _ hw ↦ hB.isDiskInnerFunction.norm_le_one hw)
  refine hmono.trans ?_
  rw [fSpaceEnergy_def]
  refine iSup₂_le fun a ha ↦ ?_
  have hsp_le : ∫⁻ w, ENNReal.ofReal
        (‖deriv B w‖ ^ p₀ * (1 - ‖w‖ ^ 2) ^ (p₀ - 2) *
          (1 - ‖Complex.mobiusInvolution a w‖ ^ 2) ^ s) ∂Complex.diskArea ≤
      ∫⁻ w, ENNReal.ofReal
        ((1 - ‖B w‖ ^ 2) ^ p₀ * (1 - ‖w‖ ^ 2) ^ (-2 : ℝ) *
          (1 - ‖Complex.mobiusInvolution a w‖ ^ 2) ^ s) ∂Complex.diskArea := by
    have h1 := innerDerivIntegral_le_innerDefectIntegral hp₀_pos (p₀ - 2) s 0 1
      hB.isDiskInnerFunction ha
    rw [innerDerivIntegral_def, innerDefectIntegral_def] at h1
    simpa only [Real.rpow_zero, one_mul, show p₀ - 2 - p₀ = (-2 : ℝ) by ring] using h1
  rw [priv_lintegral_defect_mobius_eq p₀ s B ha] at hsp_le
  let w_seq : ι → ℂ := fun k ↦ Complex.mobiusInvolution a (z k)
  have hw_ball : ∀ k : ι, w_seq k ∈ ball (0 : ℂ) 1 :=
    fun k ↦ Complex.mapsTo_mobiusInvolution_ball ha (hz_bl.1 k)
  let g_term : ι → ℂ → ℝ≥0∞ := fun k ζ ↦
    ENNReal.ofReal ((1 - ‖Complex.mobiusInvolution (w_seq k) ζ‖ ^ 2) ^ p₀ *
      (1 - ‖ζ‖ ^ 2) ^ (s - 2))
  have hg_meas : ∀ k : ι, Measurable (g_term k) := fun k ↦
    (((measurable_const.sub
      ((priv_measurable_mobiusInvolution (w_seq k)).norm.pow_const 2)).pow_const p₀).mul
        ((measurable_const.sub (measurable_norm.pow_const 2)).pow_const
          (s - 2))).ennreal_ofReal
  have hpt_ae : ∀ᵐ ζ ∂Complex.diskArea,
      ENNReal.ofReal ((1 - ‖B (Complex.mobiusInvolution a ζ)‖ ^ 2) ^ p₀ *
          (1 - ‖ζ‖ ^ 2) ^ (s - 2)) ≤
        ∑' k : ι, g_term k ζ := by
    filter_upwards [priv_diskArea_ae_mem_ball] with ζ hζ
    have haζ : Complex.mobiusInvolution a ζ ∈ ball (0 : ℂ) 1 :=
      Complex.mapsTo_mobiusInvolution_ball ha hζ
    have hB_le1 : ‖B (Complex.mobiusInvolution a ζ)‖ ≤ 1 := hB.isDiskInnerFunction.norm_le_one haζ
    have hdef_nn : 0 ≤ 1 - ‖B (Complex.mobiusInvolution a ζ)‖ ^ 2 := by
      nlinarith [norm_nonneg (B (Complex.mobiusInvolution a ζ))]
    have htsum_real := Complex.one_sub_tsum_le_sq_norm_blaschkeSeqMap u hz_bl haζ
    rw [← hB_eq _ haζ] at htsum_real
    have hsum_bl := Complex.summable_one_sub_sq_norm_normalizedBlaschkeFactor hz_bl haζ
    have hiso : ∀ k : ι,
        1 - ‖Complex.normalizedBlaschkeFactor (z k) (Complex.mobiusInvolution a ζ)‖ ^ 2 =
          1 - ‖Complex.mobiusInvolution (w_seq k) ζ‖ ^ 2 := fun k ↦ by
      congr 2
      rw [Complex.norm_normalizedBlaschkeFactor_eq_pseudoHyperbolicExpr,
        TauCeti.pseudoHyperbolicExpr_comm,
        show w_seq k = Complex.mobiusInvolution a (z k) from rfl,
        ← pseudoHyperbolicExpr_eq_norm_mobiusInvolution,
        ← pseudoHyperbolicExpr_aut_eq (isDiskAutomorphism_mobiusInvolution ha) (hz_bl.1 k) haζ,
        Complex.mobiusInvolution_involutive (mem_ball_zero_iff.mp ha)
          (mem_ball_zero_iff.mp hζ).le]
    have hdef_le_enn : ENNReal.ofReal (1 - ‖B (Complex.mobiusInvolution a ζ)‖ ^ 2) ≤
        ∑' k : ι, ENNReal.ofReal (1 - ‖Complex.mobiusInvolution (w_seq k) ζ‖ ^ 2) := by
      calc ENNReal.ofReal (1 - ‖B (Complex.mobiusInvolution a ζ)‖ ^ 2)
          ≤ ENNReal.ofReal
              (∑' k : ι, (1 - ‖Complex.normalizedBlaschkeFactor (z k)
                (Complex.mobiusInvolution a ζ)‖ ^ 2)) :=
            ENNReal.ofReal_le_ofReal (by linarith)
        _ = ∑' k : ι, ENNReal.ofReal
              (1 - ‖Complex.normalizedBlaschkeFactor (z k)
                (Complex.mobiusInvolution a ζ)‖ ^ 2) :=
            ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by
              rw [hiso k]
              exact (priv_one_sub_norm_sq_pos
                (Complex.mapsTo_mobiusInvolution_ball (hw_ball k) hζ)).le) hsum_bl
        _ = ∑' k : ι, ENNReal.ofReal (1 - ‖Complex.mobiusInvolution (w_seq k) ζ‖ ^ 2) :=
            tsum_congr fun k ↦ by rw [hiso k]
    have hrpow_le : ENNReal.ofReal ((1 - ‖B (Complex.mobiusInvolution a ζ)‖ ^ 2) ^ p₀) ≤
        ∑' k : ι, ENNReal.ofReal ((1 - ‖Complex.mobiusInvolution (w_seq k) ζ‖ ^ 2) ^ p₀) := by
      rw [← ENNReal.ofReal_rpow_of_nonneg hdef_nn hp₀_pos.le]
      refine (ENNReal.rpow_le_rpow hdef_le_enn hp₀_pos.le).trans ?_
      refine (priv_ennreal_tsum_rpow_le hp₀_pos hp₀_le1 _).trans_eq (tsum_congr fun k ↦ ?_)
      exact ENNReal.ofReal_rpow_of_nonneg
        (priv_one_sub_norm_sq_pos (Complex.mapsTo_mobiusInvolution_ball (hw_ball k) hζ)).le
        hp₀_pos.le
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hdef_nn p₀)]
    refine (mul_le_mul_left hrpow_le _).trans_eq ?_
    rw [← ENNReal.tsum_mul_right]
    refine tsum_congr fun k ↦ ?_
    dsimp only [g_term]
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg
      (priv_one_sub_norm_sq_pos (Complex.mapsTo_mobiusInvolution_ball (hw_ball k) hζ)).le p₀)]
  have hterm_bound : ∀ k : ι,
      ∫⁻ ζ, g_term k ζ ∂Complex.diskArea ≤
        ENNReal.ofReal C_FR * ENNReal.ofReal ((1 - ‖w_seq k‖ ^ 2) ^ s) := fun k ↦ by
    have hwk_pos := priv_one_sub_norm_sq_pos (hw_ball k)
    have hwk1 : ‖w_seq k‖ < 1 := mem_ball_zero_iff.mp (hw_ball k)
    have hrew : ∫⁻ ζ, g_term k ζ ∂Complex.diskArea =
        ENNReal.ofReal ((1 - ‖w_seq k‖ ^ 2) ^ p₀) *
          ∫⁻ ζ, ENNReal.ofReal ((1 - ‖ζ‖ ^ 2) ^ (p₀ + s - 2) /
            ‖1 - star (w_seq k) * ζ‖ ^ (2 + (p₀ + s - 2) + (p₀ - s))) ∂Complex.diskArea := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr_ae ?_
      filter_upwards [priv_diskArea_ae_mem_ball] with ζ hζ
      have hζ_pos := priv_one_sub_norm_sq_pos hζ
      have hd_pos : 0 < ‖1 - star (w_seq k) * ζ‖ :=
        norm_pos_iff.mpr (Complex.one_sub_star_mul_ne_zero hwk1 (mem_ball_zero_iff.mp hζ).le)
      dsimp only [g_term]
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hwk_pos.le p₀),
        one_sub_norm_mobiusInvolution_sq (hw_ball k) hζ,
        Real.div_rpow (mul_nonneg hwk_pos.le hζ_pos.le) (sq_nonneg _),
        Real.mul_rpow hwk_pos.le hζ_pos.le,
        ← Real.rpow_natCast ‖1 - star (w_seq k) * ζ‖ 2, Nat.cast_ofNat,
        ← Real.rpow_mul hd_pos.le, show 2 + (p₀ + s - 2) + (p₀ - s) = 2 * p₀ by ring]
      congr 1
      calc (1 - ‖w_seq k‖ ^ 2) ^ p₀ * (1 - ‖ζ‖ ^ 2) ^ p₀ / ‖1 - star (w_seq k) * ζ‖ ^ (2 * p₀) *
            (1 - ‖ζ‖ ^ 2) ^ (s - 2)
          = (1 - ‖w_seq k‖ ^ 2) ^ p₀ *
              (((1 - ‖ζ‖ ^ 2) ^ p₀ * (1 - ‖ζ‖ ^ 2) ^ (s - 2)) /
                ‖1 - star (w_seq k) * ζ‖ ^ (2 * p₀)) := by ring
        _ = (1 - ‖w_seq k‖ ^ 2) ^ p₀ *
              ((1 - ‖ζ‖ ^ 2) ^ (p₀ + s - 2) / ‖1 - star (w_seq k) * ζ‖ ^ (2 * p₀)) := by
            rw [← Real.rpow_add hζ_pos, show p₀ + (s - 2) = p₀ + s - 2 by ring]
    rw [hrew]
    refine (mul_le_mul_right (hFR (w_seq k) (hw_ball k)) _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hwk_pos.le p₀),
      ← ENNReal.ofReal_mul hC_FR_pos.le]
    congr 1
    calc (1 - ‖w_seq k‖ ^ 2) ^ p₀ * (C_FR * (1 - ‖w_seq k‖ ^ 2) ^ (-(p₀ - s)))
        = C_FR * ((1 - ‖w_seq k‖ ^ 2) ^ p₀ * (1 - ‖w_seq k‖ ^ 2) ^ (-(p₀ - s))) := by ring
      _ = C_FR * (1 - ‖w_seq k‖ ^ 2) ^ s := by
          rw [← Real.rpow_add hwk_pos, show p₀ + -(p₀ - s) = s by ring]
  calc ∫⁻ w, ENNReal.ofReal
          (‖deriv B w‖ ^ p₀ * (1 - ‖w‖ ^ 2) ^ (p₀ - 2) *
            (1 - ‖Complex.mobiusInvolution a w‖ ^ 2) ^ s) ∂Complex.diskArea
      ≤ ∫⁻ ζ, ∑' k : ι, g_term k ζ ∂Complex.diskArea :=
        hsp_le.trans (lintegral_mono_ae hpt_ae)
    _ = ∑' k : ι, ∫⁻ ζ, g_term k ζ ∂Complex.diskArea :=
        lintegral_tsum fun k ↦ (hg_meas k).aemeasurable
    _ ≤ ∑' k : ι, ENNReal.ofReal C_FR * ENNReal.ofReal ((1 - ‖w_seq k‖ ^ 2) ^ s) :=
        tsum_le_tsum hterm_bound
    _ = ENNReal.ofReal C_FR * ∑' k : ι, ENNReal.ofReal ((1 - ‖w_seq k‖ ^ 2) ^ s) :=
        ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal C_FR * sCarlesonSup s (seqCarlesonMeasureSq s z) := by
        rw [sCarlesonSup_seqCarlesonMeasureSq s hz_bl.1]
        exact mul_le_mul_right (le_biSup (fun b ↦ ∑' k : ι,
          ENNReal.ofReal ((1 - ‖Complex.mobiusInvolution b (z k)‖ ^ 2) ^ s)) ha) _

/-- **Sufficiency of $s$-Carleson zeros for $B \in F(p, p-2, s)$**: for $0 < s < 1$ and
$p > \max\{s, 1 - s\}$, every Blaschke product $B$ on $\mathbb{D}$ whose zero family $(z_k)$
satisfies `IsSCarlesonMeasure s (seqCarlesonMeasureSq s z)` belongs to $F(p, p-2, s)$. -/
theorem blaschke_memFSpace_of_isSCarlesonMeasure {ι : Type*} {z : ι → ℂ} {B : ℂ → ℂ}
    {p s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hp : max s (1 - s) < p)
    (hB : Complex.IsDiskBlaschkeProductWithZeros B z)
    (hcar : IsSCarlesonMeasure s (seqCarlesonMeasureSq s z)) :
    MemFSpace p s B := by
  obtain ⟨C, _, hle⟩ := fSpaceEnergy_blaschke_le_sCarlesonSup hs0 hs1 hp
  have hsup_lt : sCarlesonSup s (seqCarlesonMeasureSq s z) < ⊤ :=
    (isSCarlesonMeasure_iff_sCarlesonSup_lt_top hs0 _).mp hcar
  exact ⟨hB.isDiskInnerFunction.differentiableOn,
    (hle hB).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hsup_lt)⟩

/-- Radial-weight counterpart of `blaschke_memFSpace_of_isSCarlesonMeasure`. -/
theorem blaschke_memFSpace_of_isSCarlesonMeasure_radial {ι : Type*} {z : ι → ℂ} {B : ℂ → ℂ}
    {p s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hp : max s (1 - s) < p)
    (hB : Complex.IsDiskBlaschkeProductWithZeros B z)
    (hcar : IsSCarlesonMeasure s (seqCarlesonMeasureRadial s z)) :
    MemFSpace p s B :=
  blaschke_memFSpace_of_isSCarlesonMeasure hs0 hs1 hp hB
    ((isSCarlesonMeasure_seqCarlesonMeasureSq_iff_radial hs0.le
      hB.satisfiesDiskBlaschkeCondition.mem_ball).mpr hcar)

end BlaschkeSufficiency

/-! ### 3. Necessity: $B \in F(p, p-2, s)$ Implies $s$-Carleson Zeros -/

section BlaschkeNecessity

private lemma priv_norm_blaschke_le_finset_prod {ι : Type*} {z : ι → ℂ} {B : ℂ → ℂ}
    (hB : Complex.IsDiskBlaschkeProductWithZeros B z) (F : Finset ι)
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    ‖B w‖ ≤ ∏ k ∈ F, TauCeti.pseudoHyperbolicExpr (z k) w := by
  obtain ⟨_, hz_bl, u, hB_eq⟩ := isDiskBlaschkeProductWithZeros_iff_exists_blaschkeSeqMap.mp hB
  rw [hB_eq w hw, Complex.blaschkeSeqMap_def, norm_mul, Circle.norm_coe, one_mul]
  have hm := Complex.multipliable_normalizedBlaschkeFactor hz_bl hw
  have hnorm : HasProd (fun k : ι ↦ ‖Complex.normalizedBlaschkeFactor (z k) w‖)
      ‖∏' k : ι, Complex.normalizedBlaschkeFactor (z k) w‖ := by
    simpa only [HasProd, Function.comp_def, norm_prod] using
      continuous_norm.continuousAt.tendsto.comp hm.hasProd
  have hrew : (∏ k ∈ F, TauCeti.pseudoHyperbolicExpr (z k) w) =
      ∏ k ∈ F, ‖Complex.normalizedBlaschkeFactor (z k) w‖ :=
    Finset.prod_congr rfl fun k _ ↦ by
      rw [Complex.norm_normalizedBlaschkeFactor_eq_pseudoHyperbolicExpr,
        TauCeti.pseudoHyperbolicExpr_comm]
  rw [hrew]
  refine le_of_tendsto hnorm ?_
  filter_upwards [Filter.eventually_ge_atTop F] with E hFE
  exact Finset.prod_le_prod_of_subset_of_le_one₀ hFE (fun _ _ ↦ norm_nonneg _) fun k _ _ ↦ by
    rw [Complex.norm_normalizedBlaschkeFactor_eq_pseudoHyperbolicExpr]
    exact (TauCeti.pseudoHyperbolicExpr_lt_one_of_mem_ball hw (hz_bl.1 k)).le

private lemma priv_pseudoHyperbolic_sq_le_exp_of_lt_half {u w : ℂ}
    (hu : ‖u‖ < 1 / 2) (hw : w ∈ ball (0 : ℂ) 1) :
    TauCeti.pseudoHyperbolicExpr u w ^ 2 ≤ Real.exp (-(1 / 3 : ℝ) * (1 - ‖w‖ ^ 2)) := by
  have hu_ball : u ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hu.trans (by norm_num))
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have h1w2_pos : 0 < 1 - ‖w‖ ^ 2 := priv_one_sub_norm_sq_pos hw
  have hden_le : ‖1 - star u * w‖ ≤ 3 / 2 :=
    (norm_sub_le 1 _).trans (by
      rw [norm_one, norm_mul, norm_star]; nlinarith [norm_nonneg u, norm_nonneg w, hu, hw1])
  have hden_pos : 0 < ‖1 - star u * w‖ :=
    norm_pos_iff.mpr (Complex.one_sub_star_mul_ne_zero (hu.trans (by norm_num)) hw1.le)
  have h1u2_ge : 3 / 4 ≤ 1 - ‖u‖ ^ 2 := by
    have hsq : ‖u‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg u) hu.le 2
    linarith
  have hdef_ge : (1 / 3 : ℝ) * (1 - ‖w‖ ^ 2) ≤ 1 - TauCeti.pseudoHyperbolicExpr u w ^ 2 := by
    rw [pseudoHyperbolicExpr_eq_norm_mobiusInvolution, one_sub_norm_mobiusInvolution_sq hu_ball hw]
    calc (1 / 3 : ℝ) * (1 - ‖w‖ ^ 2)
        = ((3 / 4 : ℝ) * (1 - ‖w‖ ^ 2)) / (3 / 2 : ℝ) ^ 2 := by ring
      _ ≤ ((1 - ‖u‖ ^ 2) * (1 - ‖w‖ ^ 2)) / ‖1 - star u * w‖ ^ 2 :=
          div_le_div₀ (mul_nonneg (by linarith) h1w2_pos.le)
            (mul_le_mul_of_nonneg_right h1u2_ge h1w2_pos.le)
            (pow_pos hden_pos 2) (pow_le_pow_left₀ hden_pos.le hden_le 2)
  linarith [Real.add_one_le_exp (-(1 / 3 : ℝ) * (1 - ‖w‖ ^ 2))]

/-- **Pérez-González–Rättyä Blaschke necessity theorem**: for $0 < p < \infty$ and $0 < s < 1$, if
a Blaschke product $B$ on $\mathbb{D}$ with zero family $z : \iota \to \mathbb{C}$ belongs to
$F(p, p-2, s)$, then `seqCarlesonMeasureSq s z` is an $s$-Carleson measure on $\mathbb{D}$. -/
theorem isSCarlesonMeasure_of_blaschke_memFSpace {ι : Type*} {z : ι → ℂ} {B : ℂ → ℂ}
    {p s : ℝ} (hp : 0 < p) (hs0 : 0 < s) (hs1 : s < 1)
    (hB : Complex.IsDiskBlaschkeProductWithZeros B z) (hmem : MemFSpace p s B) :
    IsSCarlesonMeasure s (seqCarlesonMeasureSq s z) := by
  classical
  have hz_ball : ∀ k : ι, z k ∈ ball (0 : ℂ) 1 := hB.satisfiesDiskBlaschkeCondition.mem_ball
  let q : ℝ := max p 2
  have hq_ge2 : 2 ≤ q := le_max_right p 2
  have hq_ge1 : 1 ≤ q := by linarith
  have hq_pos : 0 < q := by linarith
  have hq_fin : fSpaceEnergy q s B < ⊤ :=
    (fSpaceEnergy_mono_of_norm_le_one hp (le_max_left p 2) s
      hB.isDiskInnerFunction.differentiableOn
      (fun _ hw ↦ hB.isDiskInnerFunction.norm_le_one hw)).trans_lt hmem.2
  obtain ⟨C_D, _, hLemD⟩ := innerDefectIntegral_le_mul_innerDerivIntegral_zero
    (p := q) (q := q - 2) (s := s) hq_ge1 (by linarith) hs0.le (by linarith) (by linarith)
  let K_enn : ℝ≥0∞ := ENNReal.ofReal C_D * fSpaceEnergy q s B
  have hK_lt_top : K_enn < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hq_fin
  set K : ℝ := K_enn.toReal
  have hK_nn : 0 ≤ K := ENNReal.toReal_nonneg
  have hdef_le_K : ∀ a ∈ ball (0 : ℂ) 1,
      ∫⁻ w, ENNReal.ofReal
          ((1 - ‖B w‖ ^ 2) ^ q * (1 - ‖w‖ ^ 2) ^ (-2 : ℝ) *
            (1 - ‖Complex.mobiusInvolution a w‖ ^ 2) ^ s) ∂Complex.diskArea ≤
        ENNReal.ofReal K := fun a ha ↦ by
    have hd := hLemD 1 hB.isDiskInnerFunction ha
    rw [innerDefectIntegral_def, innerDerivIntegral_def] at hd
    simp only [Pi.one_apply, norm_one, Real.one_rpow, one_mul,
      show q - 2 - q = (-2 : ℝ) by ring] at hd
    have hslice : ∫⁻ w, ENNReal.ofReal
          (‖deriv B w‖ ^ q * (1 - ‖w‖ ^ 2) ^ (q - 2) *
            (1 - ‖Complex.mobiusInvolution a w‖ ^ 2) ^ s) ∂Complex.diskArea ≤
        fSpaceEnergy q s B := by
      rw [fSpaceEnergy_def]
      exact le_biSup (fun b ↦ ∫⁻ w, ENNReal.ofReal
        (‖deriv B w‖ ^ q * (1 - ‖w‖ ^ 2) ^ (q - 2) *
          (1 - ‖Complex.mobiusInvolution b w‖ ^ 2) ^ s) ∂Complex.diskArea) ha
    exact (hd.trans (mul_le_mul_right hslice _)).trans_eq (ENNReal.ofReal_toReal hK_lt_top.ne).symm
  let B_mult : ℝ := 3 * (1 + (1 - s) * (2 : ℝ) ^ q * K) ^ (1 / (1 - s)) + 3
  let M₀ : ℕ := Nat.floor B_mult + 1
  have hcard_half : ∀ z₀ ∈ ball (0 : ℂ) 1, ∀ F : Finset ι,
      (∀ k ∈ F, z k ∈ pseudoHyperbolicDisk z₀ (1 / 2)) → F.card ≤ M₀ := by
    intro z₀ hz₀ F hF_mem
    have hG_int : ∫⁻ w, ENNReal.ofReal
          ((1 - ‖B (Complex.mobiusInvolution z₀ w)‖ ^ 2) ^ q *
            (1 - ‖w‖ ^ 2) ^ (s - 2)) ∂Complex.diskArea ≤
        ENNReal.ofReal K := by
      rw [← priv_lintegral_defect_mobius_eq q s B hz₀]; exact hdef_le_K z₀ hz₀
    have hG_dec : ∀ w ∈ ball (0 : ℂ) 1,
        ‖B (Complex.mobiusInvolution z₀ w)‖ ^ 2 ≤
          Real.exp (-((F.card : ℝ) / 3) * (1 - ‖w‖ ^ 2)) := fun w hw ↦ by
      have hz₀w : Complex.mobiusInvolution z₀ w ∈ ball (0 : ℂ) 1 :=
        Complex.mapsTo_mobiusInvolution_ball hz₀ hw
      have hprod := priv_norm_blaschke_le_finset_prod hB F hz₀w
      have hsq : ‖B (Complex.mobiusInvolution z₀ w)‖ ^ 2 ≤
          ∏ k ∈ F, TauCeti.pseudoHyperbolicExpr (z k) (Complex.mobiusInvolution z₀ w) ^ 2 :=
        (pow_le_pow_left₀ (norm_nonneg _) hprod 2).trans_eq (Finset.prod_pow F 2 _).symm
      refine hsq.trans ?_
      have hterm : ∀ k ∈ F,
          TauCeti.pseudoHyperbolicExpr (z k) (Complex.mobiusInvolution z₀ w) ^ 2 ≤
            Real.exp (-(1 / 3 : ℝ) * (1 - ‖w‖ ^ 2)) := fun k hk ↦ by
        have hiso : TauCeti.pseudoHyperbolicExpr (z k) (Complex.mobiusInvolution z₀ w) =
            TauCeti.pseudoHyperbolicExpr (Complex.mobiusInvolution z₀ (z k)) w := by
          rw [← pseudoHyperbolicExpr_aut_eq (isDiskAutomorphism_mobiusInvolution hz₀)
            (hz_ball k) hz₀w, Complex.mobiusInvolution_involutive
              (mem_ball_zero_iff.mp hz₀) (mem_ball_zero_iff.mp hw).le]
        rw [hiso]
        exact priv_pseudoHyperbolic_sq_le_exp_of_lt_half
          (pseudoHyperbolicExpr_eq_norm_mobiusInvolution z₀ (z k) ▸ (hF_mem k hk).2) hw
      calc ∏ k ∈ F, TauCeti.pseudoHyperbolicExpr (z k) (Complex.mobiusInvolution z₀ w) ^ 2
          ≤ ∏ _k ∈ F, Real.exp (-(1 / 3 : ℝ) * (1 - ‖w‖ ^ 2)) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ sq_nonneg _) hterm
        _ = Real.exp (-((F.card : ℝ) / 3) * (1 - ‖w‖ ^ 2)) := by
            rw [Finset.prod_const, ← Real.exp_nat_mul]; congr 1; ring
    have hcard_real : (F.card : ℝ) ≤ B_mult :=
      priv_exp_decay_param_bound_of_defect_integral_le hs0 hs1 hq_pos.le hK_nn hG_int hG_dec
    have h1ms : 0 < 1 - s := sub_pos.mpr hs1
    have hB_nn : 0 ≤ B_mult := by dsimp [B_mult]; positivity
    exact (Nat.le_floor hcard_real).trans (Nat.le_succ _)
  have hoverlap : ∀ (E : Finset ι) (w : ℂ),
      (∑ k ∈ E, (pseudoHyperbolicDisk (z k) (1 / 4)).indicator (fun _ ↦ (1 : ℝ≥0∞)) w) ≤ M₀ := by
    intro E w
    let F : Finset ι := E.filter fun k ↦ w ∈ pseudoHyperbolicDisk (z k) (1 / 4)
    have hsum_eq : (∑ k ∈ E,
        (pseudoHyperbolicDisk (z k) (1 / 4)).indicator (fun _ ↦ (1 : ℝ≥0∞)) w) = F.card := by
      have hrew : (∑ k ∈ E,
            (pseudoHyperbolicDisk (z k) (1 / 4)).indicator (fun _ ↦ (1 : ℝ≥0∞)) w) =
          ∑ _k ∈ F, (1 : ℝ≥0∞) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hm : w ∈ pseudoHyperbolicDisk (z k) (1 / 4)
        · rw [Set.indicator_of_mem hm, ite_eq_left_iff.mpr fun h ↦ absurd hm h]
        · rw [Set.indicator_of_notMem hm, ite_eq_right_iff.mpr fun h ↦ absurd h hm]
      rw [hrew, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum_eq]
    by_cases hF : F.Nonempty
    · obtain ⟨k₀, hk₀⟩ := hF
      have hw_k₀ : w ∈ pseudoHyperbolicDisk (z k₀) (1 / 4) := (Finset.mem_filter.mp hk₀).2
      have hsub_half : ∀ k ∈ F, z k ∈ pseudoHyperbolicDisk (z k₀) (1 / 2) := fun k hk ↦ by
        have hw_k : w ∈ pseudoHyperbolicDisk (z k) (1 / 4) := (Finset.mem_filter.mp hk).2
        refine ⟨hz_ball k, ?_⟩
        have htri := TauCeti.pseudoHyperbolicExpr_triangle
          (mem_ball_zero_iff.mp (hz_ball k₀)) (mem_ball_zero_iff.mp (hz_ball k))
          (mem_ball_zero_iff.mp hw_k₀.1)
        have hd1 : TauCeti.pseudoHyperbolicExpr (z k₀) w < 1 / 4 := hw_k₀.2
        have hd2 : TauCeti.pseudoHyperbolicExpr w (z k) < 1 / 4 := by
          rw [TauCeti.pseudoHyperbolicExpr_comm]; exact hw_k.2
        linarith
      exact_mod_cast hcard_half (z k₀) (hz_ball k₀) F hsub_half
    · rw [Finset.not_nonempty_iff_eq_empty.mp hF, Finset.card_empty, Nat.cast_zero]
      exact zero_le
  let c_low : ℝ := (15 / 16 : ℝ) ^ q * (3 / 5 : ℝ) ^ 2 * (3 / 5 : ℝ) ^ (3 * s) *
    ((1 / 4 : ℝ) ^ 2 / (5 / 4 : ℝ) ^ 4)
  have hc_low_pos : 0 < c_low := by dsimp [c_low]; positivity
  have hsingle_le : ∀ a ∈ ball (0 : ℂ) 1, ∀ k : ι,
      ENNReal.ofReal c_low * ENNReal.ofReal ((1 - ‖Complex.mobiusInvolution a (z k)‖ ^ 2) ^ s) ≤
        ∫⁻ w in pseudoHyperbolicDisk (z k) (1 / 4),
          ENNReal.ofReal ((1 - ‖B w‖ ^ 2) ^ q * (1 - ‖w‖ ^ 2) ^ (-2 : ℝ) *
            (1 - ‖Complex.mobiusInvolution a w‖ ^ 2) ^ s) ∂Complex.diskArea := by
    intro a ha k
    have hm_disk : MeasurableSet (pseudoHyperbolicDisk (z k) (1 / 4)) :=
      priv_measurableSet_pseudoHyperbolicDisk (z k) (1 / 4)
    have hzk_pos := priv_one_sub_norm_sq_pos (hz_ball k)
    have hmob_k_pos :=
      priv_one_sub_norm_sq_pos (Complex.mapsTo_mobiusInvolution_ball ha (hz_ball k))
    have harea := (diskArea_pseudoHyperbolicDisk_bounds (hz_ball k)
      (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1)).1
    have hpt_disk : ∀ w ∈ pseudoHyperbolicDisk (z k) (1 / 4),
        ENNReal.ofReal ((15 / 16 : ℝ) ^ q * (3 / 5 : ℝ) ^ 2 * (3 / 5 : ℝ) ^ (3 * s) *
            (1 - ‖z k‖ ^ 2) ^ (-2 : ℝ) *
            (1 - ‖Complex.mobiusInvolution a (z k)‖ ^ 2) ^ s) ≤
          ENNReal.ofReal ((1 - ‖B w‖ ^ 2) ^ q * (1 - ‖w‖ ^ 2) ^ (-2 : ℝ) *
            (1 - ‖Complex.mobiusInvolution a w‖ ^ 2) ^ s) := fun w hw ↦ by
      have hBw_le : ‖B w‖ < 1 / 4 := by
        have h1 := priv_norm_blaschke_le_finset_prod hB {k} hw.1
        rw [Finset.prod_singleton] at h1; exact h1.trans_lt hw.2
      have h1Bw_ge : (15 / 16 : ℝ) ^ q ≤ (1 - ‖B w‖ ^ 2) ^ q := by
        have hsq : ‖B w‖ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hBw_le.le 2
        exact Real.rpow_le_rpow (by norm_num) (by linarith) hq_pos.le
      have hrad := (pseudoHyperbolicDisk_radial_bounds (hz_ball k)
        (by norm_num : (1 / 4 : ℝ) < 1) hw).2.1
      have h1w2_pos := priv_one_sub_norm_sq_pos hw.1
      have hrad_inv : (3 / 5 : ℝ) ^ 2 * (1 - ‖z k‖ ^ 2) ^ (-2 : ℝ) ≤
          (1 - ‖w‖ ^ 2) ^ (-2 : ℝ) := by
        have hle53 : 1 - ‖w‖ ^ 2 ≤ (5 / 3 : ℝ) * (1 - ‖z k‖ ^ 2) := by
          have h53 : ((1 : ℝ) + 1 / 4) / (1 - 1 / 4) = 5 / 3 := by norm_num
          rwa [h53] at hrad
        have hrp := Real.rpow_le_rpow_of_nonpos h1w2_pos hle53 (by norm_num : (-2 : ℝ) ≤ 0)
        refine (le_of_eq ?_).trans hrp
        rw [Real.mul_rpow (by norm_num) hzk_pos.le]
        congr 1; norm_num
      have hkern := (pseudoHyperbolicDisk_kernel_bounds ha (hz_ball k)
        (by norm_num : (1 / 4 : ℝ) < 1) hw).2.2.1
      have hkern_s : (3 / 5 : ℝ) ^ (3 * s) * (1 - ‖Complex.mobiusInvolution a (z k)‖ ^ 2) ^ s ≤
          (1 - ‖Complex.mobiusInvolution a w‖ ^ 2) ^ s := by
        have hge35 : (3 / 5 : ℝ) ^ 3 * (1 - ‖Complex.mobiusInvolution a (z k)‖ ^ 2) ≤
            1 - ‖Complex.mobiusInvolution a w‖ ^ 2 := by
          have h35 : ((1 : ℝ) - 1 / 4) / (1 + 1 / 4) = 3 / 5 := by norm_num
          rwa [h35] at hkern
        have hrp := Real.rpow_le_rpow (by positivity) hge35 hs0.le
        refine (le_of_eq ?_).trans hrp
        rw [Real.mul_rpow (by norm_num) hmob_k_pos.le,
          ← Real.rpow_natCast (3 / 5 : ℝ) 3, ← Real.rpow_mul (by norm_num), Nat.cast_ofNat]
      have h1Bw_nn : 0 ≤ (1 - ‖B w‖ ^ 2) ^ q :=
        Real.rpow_nonneg
          (by nlinarith [hB.isDiskInnerFunction.norm_le_one hw.1, norm_nonneg (B w)]) q
      have hw_rpow_nn : 0 ≤ (1 - ‖w‖ ^ 2) ^ (-2 : ℝ) := Real.rpow_nonneg h1w2_pos.le _
      refine ENNReal.ofReal_le_ofReal ?_
      calc (15 / 16 : ℝ) ^ q * (3 / 5 : ℝ) ^ 2 * (3 / 5 : ℝ) ^ (3 * s) *
              (1 - ‖z k‖ ^ 2) ^ (-2 : ℝ) *
              (1 - ‖Complex.mobiusInvolution a (z k)‖ ^ 2) ^ s
          = (15 / 16 : ℝ) ^ q * ((3 / 5 : ℝ) ^ 2 * (1 - ‖z k‖ ^ 2) ^ (-2 : ℝ)) *
              ((3 / 5 : ℝ) ^ (3 * s) * (1 - ‖Complex.mobiusInvolution a (z k)‖ ^ 2) ^ s) := by ring
        _ ≤ (1 - ‖B w‖ ^ 2) ^ q * (1 - ‖w‖ ^ 2) ^ (-2 : ℝ) *
              (1 - ‖Complex.mobiusInvolution a w‖ ^ 2) ^ s :=
            mul_le_mul (mul_le_mul h1Bw_ge hrad_inv (by positivity) h1Bw_nn)
              hkern_s (by positivity) (mul_nonneg h1Bw_nn hw_rpow_nn)
    calc ENNReal.ofReal c_low *
            ENNReal.ofReal ((1 - ‖Complex.mobiusInvolution a (z k)‖ ^ 2) ^ s)
        = ENNReal.ofReal ((15 / 16 : ℝ) ^ q * (3 / 5 : ℝ) ^ 2 * (3 / 5 : ℝ) ^ (3 * s) *
              (1 - ‖z k‖ ^ 2) ^ (-2 : ℝ) *
              (1 - ‖Complex.mobiusInvolution a (z k)‖ ^ 2) ^ s) *
            ENNReal.ofReal ((1 / 4 : ℝ) ^ 2 * (1 - ‖z k‖ ^ 2) ^ 2 / (1 + 1 / 4 : ℝ) ^ 4) := by
          rw [← ENNReal.ofReal_mul hc_low_pos.le, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hcancel : (1 - ‖z k‖ ^ 2) ^ (-2 : ℝ) * (1 - ‖z k‖ ^ 2) ^ 2 = 1 := by
            rw [← Real.rpow_natCast (1 - ‖z k‖ ^ 2) 2, Nat.cast_ofNat,
              ← Real.rpow_add hzk_pos, neg_add_cancel, Real.rpow_zero]
          dsimp [c_low]
          calc (15 / 16 : ℝ) ^ q * (3 / 5 : ℝ) ^ 2 * (3 / 5 : ℝ) ^ (3 * s) *
                  ((1 / 4 : ℝ) ^ 2 / (5 / 4 : ℝ) ^ 4) *
                  (1 - ‖Complex.mobiusInvolution a (z k)‖ ^ 2) ^ s
              = (15 / 16 : ℝ) ^ q * (3 / 5 : ℝ) ^ 2 * (3 / 5 : ℝ) ^ (3 * s) *
                  ((1 - ‖z k‖ ^ 2) ^ (-2 : ℝ) * (1 - ‖z k‖ ^ 2) ^ 2) *
                  ((1 / 4 : ℝ) ^ 2 / (1 + 1 / 4 : ℝ) ^ 4) *
                  (1 - ‖Complex.mobiusInvolution a (z k)‖ ^ 2) ^ s := by
                rw [hcancel, show (1 : ℝ) + 1 / 4 = 5 / 4 by norm_num]; ring
            _ = _ := by ring
      _ ≤ ENNReal.ofReal ((15 / 16 : ℝ) ^ q * (3 / 5 : ℝ) ^ 2 * (3 / 5 : ℝ) ^ (3 * s) *
              (1 - ‖z k‖ ^ 2) ^ (-2 : ℝ) *
              (1 - ‖Complex.mobiusInvolution a (z k)‖ ^ 2) ^ s) *
            Complex.diskArea (pseudoHyperbolicDisk (z k) (1 / 4)) :=
          mul_le_mul_right harea _
      _ = ∫⁻ _ in pseudoHyperbolicDisk (z k) (1 / 4),
            ENNReal.ofReal ((15 / 16 : ℝ) ^ q * (3 / 5 : ℝ) ^ 2 * (3 / 5 : ℝ) ^ (3 * s) *
              (1 - ‖z k‖ ^ 2) ^ (-2 : ℝ) *
              (1 - ‖Complex.mobiusInvolution a (z k)‖ ^ 2) ^ s) ∂Complex.diskArea :=
          (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ w in pseudoHyperbolicDisk (z k) (1 / 4),
            ENNReal.ofReal ((1 - ‖B w‖ ^ 2) ^ q * (1 - ‖w‖ ^ 2) ^ (-2 : ℝ) *
              (1 - ‖Complex.mobiusInvolution a w‖ ^ 2) ^ s) ∂Complex.diskArea :=
          setLIntegral_mono' hm_disk hpt_disk
  refine (isSCarlesonMeasure_iff_sCarlesonSup_lt_top hs0 _).mpr ?_
  rw [sCarlesonSup_seqCarlesonMeasureSq s hz_ball]
  refine lt_of_le_of_lt (b := ENNReal.ofReal (c_low⁻¹ * (M₀ : ℝ) * K)) ?_ ENNReal.ofReal_lt_top
  refine iSup₂_le fun a ha ↦ ?_
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun E ↦ ?_
  let F_def : ℂ → ℝ≥0∞ := fun w ↦
    (ball (0 : ℂ) 1).indicator (fun z ↦ ENNReal.ofReal
      ((1 - ‖B z‖ ^ 2) ^ q * (1 - ‖z‖ ^ 2) ^ (-2 : ℝ) *
        (1 - ‖Complex.mobiusInvolution a z‖ ^ 2) ^ s)) w
  have hF_meas : Measurable F_def :=
    priv_measurable_indicator_ball
      (ENNReal.continuous_ofReal.comp_continuousOn
        ((((continuousOn_const.sub
          (hB.isDiskInnerFunction.differentiableOn.continuousOn.norm.pow 2)).rpow_const
            fun _ _ ↦ Or.inr hq_pos.le).mul
          ((continuousOn_const.sub (continuous_norm.pow 2).continuousOn).rpow_const
            fun z hz ↦ Or.inl (priv_one_sub_norm_sq_pos hz).ne')).mul
          ((continuousOn_const.sub
            ((Complex.differentiableOn_mobiusInvolution
              (mem_ball_zero_iff.mp ha)).continuousOn.norm.pow 2)).rpow_const
              fun _ _ ↦ Or.inr hs0.le)))
  have hmul_sum : ENNReal.ofReal c_low *
        (∑ k ∈ E, ENNReal.ofReal ((1 - ‖Complex.mobiusInvolution a (z k)‖ ^ 2) ^ s)) ≤
      (M₀ : ℝ≥0∞) * ENNReal.ofReal K := by
    rw [Finset.mul_sum]
    calc ∑ k ∈ E, ENNReal.ofReal c_low *
            ENNReal.ofReal ((1 - ‖Complex.mobiusInvolution a (z k)‖ ^ 2) ^ s)
        ≤ ∑ k ∈ E, ∫⁻ w in pseudoHyperbolicDisk (z k) (1 / 4), F_def w ∂Complex.diskArea :=
          Finset.sum_le_sum fun k _ ↦ (hsingle_le a ha k).trans_eq <|
            setLIntegral_congr_fun (priv_measurableSet_pseudoHyperbolicDisk (z k) (1 / 4))
              fun w hw ↦ by simp [F_def, Set.indicator_of_mem hw.1]
      _ = ∑ k ∈ E, ∫⁻ w,
            (pseudoHyperbolicDisk (z k) (1 / 4)).indicator
              (fun _ ↦ (1 : ℝ≥0∞)) w * F_def w ∂Complex.diskArea :=
          Finset.sum_congr rfl fun k _ ↦ by
            rw [← lintegral_indicator (priv_measurableSet_pseudoHyperbolicDisk (z k) (1 / 4))]
            refine lintegral_congr fun w ↦ ?_
            by_cases hw : w ∈ pseudoHyperbolicDisk (z k) (1 / 4)
            · rw [Set.indicator_of_mem hw, Set.indicator_of_mem hw, one_mul]
            · rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem hw, zero_mul]
      _ = ∫⁻ w, (∑ k ∈ E, (pseudoHyperbolicDisk (z k) (1 / 4)).indicator
            (fun _ ↦ (1 : ℝ≥0∞)) w) * F_def w ∂Complex.diskArea := by
          have hfin := lintegral_finsetSum (μ := Complex.diskArea) E
            (f := fun k w ↦
              (pseudoHyperbolicDisk (z k) (1 / 4)).indicator (fun _ ↦ (1 : ℝ≥0∞)) w * F_def w)
            fun k _ ↦
              (measurable_const.indicator
                (priv_measurableSet_pseudoHyperbolicDisk (z k) (1 / 4))).mul hF_meas
          rw [← hfin]
          exact lintegral_congr fun w ↦ (Finset.sum_mul E _ (F_def w)).symm
      _ ≤ ∫⁻ w, (M₀ : ℝ≥0∞) * F_def w ∂Complex.diskArea :=
          lintegral_mono fun w ↦ mul_le_mul_left (hoverlap E w) (F_def w)
      _ = (M₀ : ℝ≥0∞) * ∫⁻ w, F_def w ∂Complex.diskArea := lintegral_const_mul _ hF_meas
      _ ≤ (M₀ : ℝ≥0∞) * ENNReal.ofReal K := by
          have heq_int : ∫⁻ w, F_def w ∂Complex.diskArea =
              ∫⁻ w, ENNReal.ofReal ((1 - ‖B w‖ ^ 2) ^ q * (1 - ‖w‖ ^ 2) ^ (-2 : ℝ) *
                (1 - ‖Complex.mobiusInvolution a w‖ ^ 2) ^ s) ∂Complex.diskArea :=
            lintegral_congr_ae (priv_diskArea_ae_mem_ball.mono fun w hw ↦ by
              simp [F_def, Set.indicator_of_mem hw])
          rw [heq_int]; exact mul_le_mul_right (hdef_le_K a ha) _
  calc ∑ k ∈ E, ENNReal.ofReal ((1 - ‖Complex.mobiusInvolution a (z k)‖ ^ 2) ^ s)
      = ENNReal.ofReal c_low⁻¹ * (ENNReal.ofReal c_low *
          ∑ k ∈ E, ENNReal.ofReal ((1 - ‖Complex.mobiusInvolution a (z k)‖ ^ 2) ^ s)) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc_low_pos.le),
          inv_mul_cancel₀ hc_low_pos.ne', ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal c_low⁻¹ * ((M₀ : ℝ≥0∞) * ENNReal.ofReal K) :=
        mul_le_mul_right hmul_sum _
    _ = ENNReal.ofReal (c_low⁻¹ * (M₀ : ℝ) * K) := by
        rw [show (M₀ : ℝ≥0∞) = ENNReal.ofReal (M₀ : ℝ) from (ENNReal.ofReal_natCast M₀).symm,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg M₀),
          ← ENNReal.ofReal_mul (inv_nonneg.mpr hc_low_pos.le)]
        congr 1; ring

/-- Radial-weight counterpart of `isSCarlesonMeasure_of_blaschke_memFSpace`. -/
theorem isSCarlesonMeasure_radial_of_blaschke_memFSpace {ι : Type*} {z : ι → ℂ} {B : ℂ → ℂ}
    {p s : ℝ} (hp : 0 < p) (hs0 : 0 < s) (hs1 : s < 1)
    (hB : Complex.IsDiskBlaschkeProductWithZeros B z) (hmem : MemFSpace p s B) :
    IsSCarlesonMeasure s (seqCarlesonMeasureRadial s z) :=
  (isSCarlesonMeasure_seqCarlesonMeasureSq_iff_radial hs0.le
    hB.satisfiesDiskBlaschkeCondition.mem_ball).mp
      (isSCarlesonMeasure_of_blaschke_memFSpace hp hs0 hs1 hB hmem)

/-- **Characterization of Blaschke products in $F(p, p-2, s)$**: for $0 < s < 1$ and
$p > \max\{s, 1 - s\}$, a Blaschke product $B$ on $\mathbb{D}$ with zero family $(z_k)$ belongs to
$F(p, p-2, s)$ if and only if `seqCarlesonMeasureSq s z` is an $s$-Carleson measure. -/
theorem blaschke_memFSpace_iff_isSCarlesonMeasure {ι : Type*} {z : ι → ℂ} {B : ℂ → ℂ}
    {p s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hp : max s (1 - s) < p)
    (hB : Complex.IsDiskBlaschkeProductWithZeros B z) :
    MemFSpace p s B ↔ IsSCarlesonMeasure s (seqCarlesonMeasureSq s z) :=
  ⟨isSCarlesonMeasure_of_blaschke_memFSpace (hs0.trans ((le_max_left s (1 - s)).trans_lt hp))
    hs0 hs1 hB, blaschke_memFSpace_of_isSCarlesonMeasure hs0 hs1 hp hB⟩

/-- Radial-weight characterization of Blaschke products in $F(p, p-2, s)$ for $0 < s < 1$ and
$p > \max\{s, 1 - s\}$. -/
theorem blaschke_memFSpace_iff_isSCarlesonMeasure_radial {ι : Type*} {z : ι → ℂ} {B : ℂ → ℂ}
    {p s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hp : max s (1 - s) < p)
    (hB : Complex.IsDiskBlaschkeProductWithZeros B z) :
    MemFSpace p s B ↔ IsSCarlesonMeasure s (seqCarlesonMeasureRadial s z) :=
  (blaschke_memFSpace_iff_isSCarlesonMeasure hs0 hs1 hp hB).trans
    (isSCarlesonMeasure_seqCarlesonMeasureSq_iff_radial hs0.le
      hB.satisfiesDiskBlaschkeCondition.mem_ball)

end BlaschkeNecessity

/-! ### 4. Elimination of Singular Inner Factors and General Inner Characterization -/

section GeneralInnerCharacterization

private lemma priv_isInnerElement_of_isDiskInnerFunction {Θ : ℂ → ℂ}
    (hΘ : Complex.IsDiskInnerFunction Θ) :
    Complex.IsInnerElement
      (Complex.toHInftyBanachAlg ⟨hΘ.differentiableOn, 1, zero_le_one,
        fun _ hz ↦ hΘ.norm_le_one hz⟩) := by
  let hbh : Complex.IsBoundedHolomorphicOn (ball (0 : ℂ) 1) Θ :=
    ⟨hΘ.differentiableOn, 1, zero_le_one, fun _ hz ↦ hΘ.norm_le_one hz⟩
  let Θ_alg : Complex.HInftyBanachAlg (ball (0 : ℂ) 1) := Complex.toHInftyBanachAlg hbh
  have hnorm : ‖Θ_alg‖ ≤ 1 :=
    (BoundedContinuousFunction.norm_le zero_le_one).mpr fun z ↦ hΘ.norm_le_one z.2
  refine Complex.isInnerElement_iff.mpr ⟨hnorm, ?_⟩
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hmp1 : MeasurePreserving ((↑) : ℝ → UnitAddCircle)
      (volume.restrict (Set.Ioc 0 (0 + (1 : ℝ)))) (volume : Measure UnitAddCircle) :=
    AddCircle.measurePreserving_mk (1 : ℝ) 0
  rw [zero_add] at hmp1
  let scale : ℝ → ℝ := fun u ↦ (2 * Real.pi) * u
  have hscale_meas : Measurable scale := measurable_const.mul measurable_id
  have hqmp_scale : MeasureTheory.QuasiMeasurePreserving scale
      (volume.restrict (Set.Ioc 0 1)) (volume.restrict (Set.Ioc 0 (2 * Real.pi))) := by
    refine ⟨hscale_meas.aemeasurable, Measure.AbsolutelyContinuous.mk fun E hE h0 ↦ ?_⟩
    rw [Measure.map_apply hscale_meas hE, Measure.restrict_apply (hE.preimage hscale_meas)]
    rw [Measure.restrict_apply hE] at h0
    have hpre : scale ⁻¹' E ∩ Set.Ioc 0 1 = scale ⁻¹' (E ∩ Set.Ioc 0 (2 * Real.pi)) := by
      ext u; simp only [scale, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioc]
      exact ⟨fun ⟨h1, hu0, hu1⟩ ↦ ⟨h1, mul_pos Real.two_pi_pos hu0, by nlinarith [Real.two_pi_pos]⟩,
        fun ⟨h1, hu0, _⟩ ↦ ⟨h1, pos_of_mul_pos_right hu0 Real.two_pi_pos.le,
          by nlinarith [Real.two_pi_pos]⟩⟩
    rw [hpre]; dsimp only [scale]
    rw [Real.volume_preimage_mul_left Real.two_pi_pos.ne', h0, mul_zero]
  have hae_u : ∀ᵐ u : ℝ ∂volume.restrict (Set.Ioc 0 1),
      Tendsto (fun r : ℝ ↦ ‖Θ ((r : ℂ) * (AddCircle.toCircle (u : UnitAddCircle) : ℂ))‖)
        (𝓝[<] 1) (𝓝 1) := by
    refine (hqmp_scale.ae hΘ.ae_tendsto_norm_one).mono fun u hu ↦ hu.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r _
    rw [AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp]
  have hfatou := Complex.fatouRadialLimitProperty Θ_alg
  let r_seq : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hr_pos : ∀ n : ℕ, 0 < r_seq n := fun n ↦ by
    dsimp [r_seq]; linarith [show 1 / ((n : ℝ) + 2) < 1 from (div_lt_one (by positivity)).mpr
      (by linarith)]
  have hr_lt1 : ∀ n : ℕ, r_seq n < 1 := fun n ↦ by
    dsimp [r_seq]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]
  have hr_tend : Tendsto r_seq atTop (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall hr_lt1)
    have hinv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [r_seq] using tendsto_const_nhds.sub hinv
  let f_seq : ℕ → UnitAddCircle → ℝ := fun n t ↦ ‖Θ ((r_seq n : ℂ) * (AddCircle.toCircle t : ℂ))‖
  have hf_cont : ∀ n : ℕ, Continuous (f_seq n) := fun n ↦
    continuous_norm.comp (hΘ.differentiableOn.continuousOn.comp_continuous
      (continuous_const.mul (continuous_subtype_val.comp AddCircle.continuous_toCircle)) fun _ ↦ by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg (hr_pos n).le, Circle.norm_coe,
          mul_one]; exact hr_lt1 n)
  let bad : Set UnitAddCircle :=
    ⋃ k : ℕ, ⋂ N : ℕ, ⋃ (n : ℕ) (_ : N ≤ n), {t : UnitAddCircle | ((k : ℝ) + 1)⁻¹ ≤ |f_seq n t - 1|}
  have hbad_meas : MeasurableSet bad :=
    MeasurableSet.iUnion fun _ ↦ MeasurableSet.iInter fun _ ↦
      MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦
        (isClosed_le continuous_const ((hf_cont n).sub continuous_const).abs).measurableSet
  have hbad_null : volume bad = 0 := by
    rw [← hmp1.map_eq, Measure.map_apply measurable_quotient_mk'' hbad_meas]
    have hae_not : ∀ᵐ u : ℝ ∂volume.restrict (Set.Ioc 0 1), (u : UnitAddCircle) ∉ bad :=
      hae_u.mono fun u hu hmem ↦ by
        rcases Set.mem_iUnion.mp hmem with ⟨k, hk⟩
        obtain ⟨N, hN⟩ :=
          Metric.tendsto_atTop.mp (hu.comp hr_tend) (((k : ℝ) + 1)⁻¹) (by positivity)
        rcases Set.mem_iUnion₂.mp (Set.mem_iInter.mp hk N) with ⟨n, hn, hge⟩
        have hlt := hN n hn; rw [Real.dist_eq] at hlt; exact not_le_of_gt hlt hge
    simpa only [Set.preimage, Set.mem_ofPred_eq, not_not] using ae_iff.mp hae_not
  have hae_not_bad : ∀ᵐ t : UnitAddCircle ∂volume, t ∉ bad := by
    rw [ae_iff, show {t : UnitAddCircle | ¬ t ∉ bad} = bad by ext t; simp]; exact hbad_null
  filter_upwards [hfatou, hae_not_bad] with t ⟨L, hL⟩ hnot
  refine ⟨L, hL, ?_⟩
  have hlim1 : Tendsto (fun n : ℕ ↦ f_seq n t) atTop (𝓝 1) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε; rw [one_div] at hk
    by_contra! hno; apply hnot
    refine Set.mem_iUnion.mpr ⟨k, Set.mem_iInter.mpr fun N ↦ ?_⟩
    obtain ⟨n, hn, hge⟩ := hno N; rw [Real.dist_eq] at hge
    exact Set.mem_iUnion₂.mpr ⟨n, hn, hk.le.trans hge⟩
  have hlimL : Tendsto (fun n : ℕ ↦ f_seq n t) atTop (𝓝 ‖L‖) := by
    refine ((Complex.hasRadialBoundaryLimitAt_iff.mp hL).norm.comp hr_tend).congr fun n ↦ ?_
    dsimp only [Function.comp_apply, f_seq]
    have hmem : (r_seq n : ℂ) * (AddCircle.toCircle t : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg (hr_pos n).le, Circle.norm_coe,
        mul_one]; exact hr_lt1 n
    rw [Complex.bcfZeroExtend_of_mem _ hmem, Complex.coe_toHInftyBanachAlg_apply]
  exact tendsto_nhds_unique hlimL hlim1

private lemma priv_cayley_schwarz_harnack {g : ℂ → ℂ}
    (hg_hol : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hg_pos : ∀ w ∈ ball (0 : ℂ) 1, 0 < (g w).re)
    {w₀ : ℂ} (hw₀ : w₀ ∈ ball (0 : ℂ) 1) :
    (g 0).re * (1 - ‖w₀‖) / (1 + ‖w₀‖) ≤ (g w₀).re := by
  set a : ℝ := (g 0).re
  have ha_pos : 0 < a := hg_pos 0 (mem_ball_self zero_lt_one)
  let g₁ : ℂ → ℂ := fun w ↦ g w - ((g 0).im : ℂ) * Complex.I
  have hg₁_hol : DifferentiableOn ℂ g₁ (ball (0 : ℂ) 1) := hg_hol.sub (differentiableOn_const _)
  have hg₁_re : ∀ w, (g₁ w).re = (g w).re := fun w ↦ by simp [g₁]
  have hg₁_0 : g₁ 0 = (a : ℂ) := by apply Complex.ext <;> simp [g₁, a]
  have hden_ne : ∀ w ∈ ball (0 : ℂ) 1, g₁ w + (a : ℂ) ≠ 0 := by
    intro w hw h0; have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re, hg₁_re] at hre
    linarith [hg_pos w hw]
  let h : ℂ → ℂ := fun w ↦ (g₁ w - (a : ℂ)) / (g₁ w + (a : ℂ))
  have hh_hol : DifferentiableOn ℂ h (ball (0 : ℂ) 1) :=
    (hg₁_hol.sub (differentiableOn_const _)).div (hg₁_hol.add (differentiableOn_const _)) hden_ne
  have hh_0 : h 0 = 0 := by simp [h, hg₁_0]
  have hsq_diff : ∀ w : ℂ, ‖g₁ w + (a : ℂ)‖ ^ 2 - ‖g₁ w - (a : ℂ)‖ ^ 2 = 4 * a * (g w).re := by
    intro w
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, add_zero, sub_zero, hg₁_re]; ring
  have hh_lt : ∀ w ∈ ball (0 : ℂ) 1, ‖h w‖ < 1 := by
    intro w hw; have hpos_d : 0 < ‖g₁ w + (a : ℂ)‖ := norm_pos_iff.mpr (hden_ne w hw)
    dsimp only [h]; rw [norm_div, div_lt_one hpos_d]
    have h4 : 0 < 4 * a * (g w).re := mul_pos (mul_pos (by norm_num) ha_pos) (hg_pos w hw)
    nlinarith [hsq_diff w, norm_nonneg (g₁ w - (a : ℂ))]
  have hschwarz : ‖h w₀‖ ≤ ‖w₀‖ :=
    Complex.norm_le_norm_of_mapsTo_ball hh_hol
      (fun w hw ↦ mem_closedBall_zero_iff.mpr (hh_lt w hw).le) hh_0 (mem_ball_zero_iff.mp hw₀)
  have hden0_pos : 0 < ‖g₁ w₀ + (a : ℂ)‖ := norm_pos_iff.mpr (hden_ne w₀ hw₀)
  have h1sub_h : 1 - h w₀ = (2 * (a : ℂ)) / (g₁ w₀ + (a : ℂ)) := by
    dsimp only [h]; rw [one_sub_div (hden_ne w₀ hw₀)]; congr 1; ring
  have hnorm_1sub : ‖1 - h w₀‖ = 2 * a / ‖g₁ w₀ + (a : ℂ)‖ := by
    rw [h1sub_h, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_of_nonneg ha_pos.le]
  have h1sub_sq : 1 - ‖h w₀‖ ^ 2 = 4 * a * (g w₀).re / ‖g₁ w₀ + (a : ℂ)‖ ^ 2 := by
    dsimp only [h]
    rw [norm_div, div_pow, one_sub_div (pow_ne_zero 2 hden0_pos.ne'), hsq_diff w₀]
  have h1sub_le : ‖1 - h w₀‖ ≤ 1 + ‖h w₀‖ := by
    have h1 := norm_sub_le (1 : ℂ) (h w₀); rwa [norm_one] at h1
  have h1sub_pos : 0 < ‖1 - h w₀‖ := by rw [hnorm_1sub]; positivity
  have hre_eq : (g w₀).re = a * (1 - ‖h w₀‖ ^ 2) / ‖1 - h w₀‖ ^ 2 := by
    rw [h1sub_sq, hnorm_1sub]; field_simp [hden0_pos.ne', ha_pos.ne']; ring
  have hhw₀_lt : ‖h w₀‖ < 1 := hh_lt w₀ hw₀
  have hstep1 : a * (1 - ‖h w₀‖) / (1 + ‖h w₀‖) ≤ (g w₀).re := by
    rw [hre_eq]
    have h1 : a * (1 - ‖h w₀‖ ^ 2) / (1 + ‖h w₀‖) ^ 2 ≤
        a * (1 - ‖h w₀‖ ^ 2) / ‖1 - h w₀‖ ^ 2 :=
      div_le_div_of_nonneg_left (mul_nonneg ha_pos.le (by nlinarith [norm_nonneg (h w₀)]))
        (pow_pos h1sub_pos 2) (pow_le_pow_left₀ h1sub_pos.le h1sub_le 2)
    have h2 : a * (1 - ‖h w₀‖) / (1 + ‖h w₀‖) = a * (1 - ‖h w₀‖ ^ 2) / (1 + ‖h w₀‖) ^ 2 := by
      have hpos1 : (0 : ℝ) < 1 + ‖h w₀‖ := by linarith [norm_nonneg (h w₀)]
      field_simp [hpos1.ne']; ring
    linarith
  have hstep2 : a * (1 - ‖w₀‖) / (1 + ‖w₀‖) ≤ a * (1 - ‖h w₀‖) / (1 + ‖h w₀‖) := by
    have hpos_w : (0 : ℝ) < 1 + ‖w₀‖ := by linarith [norm_nonneg w₀]
    have hpos_h : (0 : ℝ) < 1 + ‖h w₀‖ := by linarith [norm_nonneg (h w₀)]
    rw [div_le_div_iff₀ hpos_w hpos_h]; nlinarith
  exact hstep2.trans hstep1

private lemma priv_isUnit_inner_eq_algebraMap_circle
    {S : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hS : Complex.IsInnerElement S) (hunit : IsUnit S) :
    ∃ u : Circle, S = algebraMap ℂ (Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) (u : ℂ) := by
  have hout : Complex.IsOuterElement S := Complex.isOuterElement_of_isUnit hunit
  have hlog_ae : ∀ᵐ t : UnitAddCircle ∂volume, Real.log ‖Complex.radialBoundaryValue S t‖ = 0 := by
    filter_upwards [hS.2] with t ⟨L, hL, hnorm⟩
    rw [hL.radialBoundaryValue_eq, hnorm, Real.log_one]
  have hlog0 : Real.log ‖S.1 ⟨0, mem_ball_self zero_lt_one⟩‖ = 0 := by
    rw [hout.2.2.2.2, MeasureTheory.integral_eq_zero_of_ae hlog_ae]
  have hnorm0 : ‖S.1 ⟨0, mem_ball_self zero_lt_one⟩‖ = 1 := by
    rw [← Real.exp_log (norm_pos_iff.mpr (hout.1 ⟨0, mem_ball_self zero_lt_one⟩)), hlog0,
      Real.exp_zero]
  have hmax : IsMaxOn (norm ∘ Complex.bcfZeroExtend S.1) (ball (0 : ℂ) 1) 0 := by
    intro z hz
    change ‖Complex.bcfZeroExtend S.1 z‖ ≤ ‖Complex.bcfZeroExtend S.1 0‖
    rw [Complex.bcfZeroExtend_of_mem S.1 hz,
      Complex.bcfZeroExtend_of_mem S.1 (mem_ball_self zero_lt_one), hnorm0]
    exact (BoundedContinuousFunction.norm_coe_le_norm S.1 ⟨z, hz⟩).trans hS.1
  have heqOn := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
    (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball
    (Complex.isBoundedHolomorphicOn_bcfZeroExtend S).1 (mem_ball_self zero_lt_one) hmax
  let u : Circle := ⟨S.1 ⟨0, mem_ball_self zero_lt_one⟩, mem_sphere_zero_iff_norm.mpr hnorm0⟩
  refine ⟨u, Subtype.ext ?_⟩; ext z
  have hz_eq := heqOn z.2
  rw [Complex.bcfZeroExtend_of_mem S.1 z.2, Function.const_apply,
    Complex.bcfZeroExtend_of_mem S.1 (mem_ball_self zero_lt_one)] at hz_eq
  simpa [u, Algebra.algebraMap_eq_smul_one] using hz_eq

private lemma priv_exists_countable_blaschkeSeq_of_isBlaschkeElement
    {B : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)} (hB : Complex.IsBlaschkeElement B) :
    ∃ (ι : Type) (_ : Countable ι) (u : Circle) (z : ι → ℂ) (hz : Complex.IsBlaschkeSeq z),
      B = Complex.blaschkeSeqHInfty u hz := by
  rcases hB with ⟨u, A, hA, rfl⟩ | ⟨u, z, hz, rfl⟩
  · obtain ⟨L, rfl⟩ := Quotient.exists_rep A
    let z : Fin L.length → ℂ := fun i ↦ L.get i
    have hz : Complex.IsBlaschkeSeq z := Complex.isBlaschkeSeq_of_finite fun i ↦
      mem_ball_zero_iff.mpr (hA (L.get i) (List.get_mem L i))
    obtain ⟨u', _, heq⟩ := Complex.blaschkeSeqHInfty_eq_finiteBlaschkeHInfty 1 hz
    have hmap : Finset.univ.val.map z = (L : Multiset ℂ) := by
      have h1 : (List.ofFn z : Multiset ℂ) = (L : Multiset ℂ) := by rw [List.ofFn_get]
      rw [← h1, List.ofFn_eq_map, ← Multiset.map_coe]; rfl
    let v : Circle := u * u'⁻¹
    refine ⟨Fin L.length, inferInstance, v, z, hz, Subtype.ext ?_⟩; ext w
    have h1 := congrArg (fun f : Complex.HInftyBanachAlg (ball (0 : ℂ) 1) ↦ f.1 w) heq
    simp only [Complex.coe_blaschkeSeqHInfty_apply, Complex.blaschkeSeqMap_def,
      Circle.coe_one, one_mul, Complex.coe_finiteBlaschkeHInfty_apply,
      Complex.blaschkeProduct_def, hmap] at h1 ⊢
    rw [h1]
    have hcoe : (v : ℂ) * (u' : ℂ) = (u : ℂ) := by
      dsimp only [v]
      rw [Circle.coe_mul, mul_assoc, Circle.coe_inv_eq_conj, mul_comm (conj (u' : ℂ)),
        Complex.mul_conj', Circle.norm_coe, Complex.ofReal_one, one_pow, mul_one]
    calc (u : ℂ) * (Multiset.map (fun a ↦ Complex.blaschkeFactor a w.1) ↑L).prod
        = ((v : ℂ) * (u' : ℂ)) * (Multiset.map (fun a ↦ Complex.blaschkeFactor a w.1) ↑L).prod := by
          rw [hcoe]
      _ = (v : ℂ) * ((u' : ℂ) * (Multiset.map (fun a ↦ Complex.blaschkeFactor a w.1) ↑L).prod) := by
          ring
  · exact ⟨ℕ, inferInstance, u, z, hz, rfl⟩

/-- **Elimination of singular inner factors in $F(p, p-2, s)$**: for $0 < p < \infty$ and
$0 < s < 1$, every inner function $\Theta$ on $\mathbb{D}$ belonging to $F(p, p-2, s)$ is a
Blaschke product on $\mathbb{D}$. -/
theorem exists_blaschke_of_inner_memFSpace {Θ : ℂ → ℂ} {p s : ℝ}
    (hp : 0 < p) (hs0 : 0 < s) (hs1 : s < 1)
    (hΘ : Complex.IsDiskInnerFunction Θ) (hmem : MemFSpace p s Θ) :
    ∃ (ι : Type) (_ : Countable ι) (z : ι → ℂ), Complex.IsDiskBlaschkeProductWithZeros Θ z := by
  let hbh : Complex.IsBoundedHolomorphicOn (ball (0 : ℂ) 1) Θ :=
    ⟨hΘ.differentiableOn, 1, zero_le_one, fun _ hz ↦ hΘ.norm_le_one hz⟩
  let Θ_alg : Complex.HInftyBanachAlg (ball (0 : ℂ) 1) := Complex.toHInftyBanachAlg hbh
  have hΘ_in : Complex.IsInnerElement Θ_alg := priv_isInnerElement_of_isDiskInnerFunction hΘ
  have hΘ_ne : Θ_alg ≠ 0 := fun h0 ↦ Complex.not_isInnerElement_zero (h0 ▸ hΘ_in)
  obtain ⟨B₀, S, hB₀_bl, hfac, hS_nz, _, hS_in_imp⟩ :=
    Complex.exists_blaschke_mul_nonvanishing hΘ_ne
  have hS_in : Complex.IsInnerElement S := hS_in_imp hΘ_in
  let S_fn : ℂ → ℂ := Complex.bcfZeroExtend S.1
  have hS_fn_hol : DifferentiableOn ℂ S_fn (ball (0 : ℂ) 1) :=
    (Complex.isBoundedHolomorphicOn_bcfZeroExtend S).1
  have hS_fn_le1 : ∀ w ∈ ball (0 : ℂ) 1, ‖S_fn w‖ ≤ 1 := fun w hw ↦ by
    dsimp [S_fn]; rw [Complex.bcfZeroExtend_of_mem S.1 hw]
    exact (BoundedContinuousFunction.norm_coe_le_norm S.1 ⟨w, hw⟩).trans hS_in.1
  have hΘ_le_S : ∀ w ∈ ball (0 : ℂ) 1, ‖Θ w‖ ≤ ‖S_fn w‖ := fun w hw ↦ by
    have happ := congrArg (fun F : Complex.HInftyBanachAlg (ball (0 : ℂ) 1) ↦ F.1 ⟨w, hw⟩) hfac
    change Θ w = B₀.1 ⟨w, hw⟩ * S.1 ⟨w, hw⟩ at happ
    have hB₀_le1 : ‖B₀.1 ⟨w, hw⟩‖ ≤ 1 :=
      (BoundedContinuousFunction.norm_coe_le_norm B₀.1 ⟨w, hw⟩).trans hB₀_bl.isInnerElement.1
    rw [happ, norm_mul]; dsimp [S_fn]; rw [Complex.bcfZeroExtend_of_mem S.1 hw]
    exact mul_le_of_le_one_left (norm_nonneg _) hB₀_le1
  let q : ℝ := max p 2
  have hq_ge1 : 1 ≤ q := le_trans (by norm_num) (le_max_right p 2)
  have hq_pos : 0 < q := by linarith
  have hq_fin : fSpaceEnergy q s Θ < ⊤ :=
    (fSpaceEnergy_mono_of_norm_le_one hp (le_max_left p 2) s hΘ.differentiableOn
      (fun _ hw ↦ hΘ.norm_le_one hw)).trans_lt hmem.2
  obtain ⟨C_D, _, hLemD⟩ := innerDefectIntegral_le_mul_innerDerivIntegral_zero
    (p := q) (q := q - 2) (s := s) hq_ge1 (by linarith) hs0.le (by linarith) (by linarith)
  let K_enn : ℝ≥0∞ := ENNReal.ofReal C_D * fSpaceEnergy q s Θ
  have hK_lt_top : K_enn < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hq_fin
  set K : ℝ := K_enn.toReal
  have hK_nn : 0 ≤ K := ENNReal.toReal_nonneg
  have hS_def_le : ∀ a ∈ ball (0 : ℂ) 1,
      ∫⁻ w, ENNReal.ofReal
          ((1 - ‖S_fn (Complex.mobiusInvolution a w)‖ ^ 2) ^ q *
            (1 - ‖w‖ ^ 2) ^ (s - 2)) ∂Complex.diskArea ≤
        ENNReal.ofReal K := fun a ha ↦ by
    rw [← priv_lintegral_defect_mobius_eq q s S_fn ha]
    have hd := hLemD 1 hΘ ha
    rw [innerDefectIntegral_def, innerDerivIntegral_def] at hd
    simp only [Pi.one_apply, norm_one, Real.one_rpow, one_mul,
      show q - 2 - q = (-2 : ℝ) by ring] at hd
    have hmono_S : ∫⁻ z, ENNReal.ofReal
          ((1 - ‖S_fn z‖ ^ 2) ^ q * (1 - ‖z‖ ^ 2) ^ (-2 : ℝ) *
            (1 - ‖Complex.mobiusInvolution a z‖ ^ 2) ^ s) ∂Complex.diskArea ≤
        ∫⁻ z, ENNReal.ofReal
          ((1 - ‖Θ z‖ ^ 2) ^ q * (1 - ‖z‖ ^ 2) ^ (-2 : ℝ) *
            (1 - ‖Complex.mobiusInvolution a z‖ ^ 2) ^ s) ∂Complex.diskArea := by
      refine lintegral_mono_ae (priv_diskArea_ae_mem_ball.mono fun z hz ↦ ?_)
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (priv_one_sub_norm_sq_pos hz).le _))
        (Real.rpow_nonneg
          (priv_one_sub_norm_sq_pos (Complex.mapsTo_mobiusInvolution_ball ha hz)).le _))
      have hsq : ‖Θ z‖ ^ 2 ≤ ‖S_fn z‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hΘ_le_S z hz) 2
      have hS1 := hS_fn_le1 z hz
      exact Real.rpow_le_rpow (by nlinarith [norm_nonneg (S_fn z)]) (by linarith) hq_pos.le
    have hslice : ∫⁻ z, ENNReal.ofReal
          (‖deriv Θ z‖ ^ q * (1 - ‖z‖ ^ 2) ^ (q - 2) *
            (1 - ‖Complex.mobiusInvolution a z‖ ^ 2) ^ s) ∂Complex.diskArea ≤
        fSpaceEnergy q s Θ := by
      rw [fSpaceEnergy_def]
      exact le_biSup (fun b ↦ ∫⁻ z, ENNReal.ofReal
        (‖deriv Θ z‖ ^ q * (1 - ‖z‖ ^ 2) ^ (q - 2) *
          (1 - ‖Complex.mobiusInvolution b z‖ ^ 2) ^ s) ∂Complex.diskArea) ha
    exact (hmono_S.trans (hd.trans (mul_le_mul_right hslice _))).trans_eq
      (ENNReal.ofReal_toReal hK_lt_top.ne).symm
  have hS_lb : ∃ δ > 0, ∀ z : ball (0 : ℂ) 1, δ ≤ ‖S.1 z‖ := by
    by_contra! hno_lb
    let t₀ : ℝ := 2 * (1 + (1 - s) * (2 : ℝ) ^ q * K) ^ (1 / (1 - s)) + 3
    have ht₀_pos : 0 < t₀ := by
      have h1ms : 0 < 1 - s := sub_pos.mpr hs1; dsimp [t₀]; positivity
    obtain ⟨⟨a, ha⟩, ha_small⟩ := hno_lb (Real.exp (-t₀)) (Real.exp_pos _)
    let G : ℂ → ℂ := fun w ↦ S_fn (Complex.mobiusInvolution a w)
    have hG_hol : DifferentiableOn ℂ G (ball (0 : ℂ) 1) :=
      hS_fn_hol.comp (Complex.differentiableOn_mobiusInvolution (mem_ball_zero_iff.mp ha))
        (Complex.mapsTo_mobiusInvolution_ball ha)
    have hG_nz : ∀ w ∈ ball (0 : ℂ) 1, G w ≠ 0 := fun w hw ↦ by
      dsimp [G, S_fn]
      rw [Complex.bcfZeroExtend_of_mem S.1 (Complex.mapsTo_mobiusInvolution_ball ha hw)]
      exact hS_nz ⟨_, Complex.mapsTo_mobiusInvolution_ball ha hw⟩
    have hsc : IsSimplyConnected (ball (0 : ℂ) 1) := by
      have : ContractibleSpace (ball (0 : ℂ) 1) :=
        (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, mem_ball_self zero_lt_one⟩
      exact SimplyConnectedSpace.ofContractible _
    have h0_notMem : (0 : ℂ) ∉ G '' ball (0 : ℂ) 1 := by
      rintro ⟨w, hw, hw0⟩; exact hG_nz w hw hw0
    obtain ⟨L, hL_hol, hL_exp⟩ :=
      TauCeti.exists_differentiableOn_eqOn_exp_comp hsc isOpen_ball hG_hol h0_notMem
    let g : ℂ → ℂ := fun w ↦ -L w
    have hg_hol : DifferentiableOn ℂ g (ball (0 : ℂ) 1) := hL_hol.neg
    have hG_norm_exp : ∀ w ∈ ball (0 : ℂ) 1, ‖G w‖ = Real.exp (-(g w).re) := fun w hw ↦ by
      have hexp_w : Complex.exp (L w) = G w := hL_exp hw
      rw [← hexp_w, Complex.norm_exp]; simp [g]
    have hG0_lt : ‖G 0‖ < Real.exp (-t₀) := by
      dsimp [G, S_fn]
      rwa [Complex.mobiusInvolution_zero_right, Complex.bcfZeroExtend_of_mem S.1 ha]
    have hg0_gt : t₀ < (g 0).re := by
      have h1 := hG0_lt
      rw [hG_norm_exp 0 (mem_ball_self zero_lt_one), Real.exp_lt_exp] at h1; linarith
    have hG_lt1 : ∀ w ∈ ball (0 : ℂ) 1, ‖G w‖ < 1 := fun w hw ↦ by
      have hle : ‖G w‖ ≤ 1 := hS_fn_le1 _ (Complex.mapsTo_mobiusInvolution_ball ha hw)
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact hlt
      · exfalso
        have hmax : IsMaxOn (norm ∘ G) (ball (0 : ℂ) 1) w := fun u hu ↦ by
          change ‖G u‖ ≤ ‖G w‖
          rw [heq]; exact hS_fn_le1 _ (Complex.mapsTo_mobiusInvolution_ball ha hu)
        have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
          (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball hG_hol hw hmax
        have h0_eq : ‖G 0‖ = 1 := by
          rw [hconst (mem_ball_self zero_lt_one), Function.const_apply, heq]
        have hexp_lt1 : Real.exp (-t₀) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
        linarith [hG0_lt]
    have hg_pos : ∀ w ∈ ball (0 : ℂ) 1, 0 < (g w).re := fun w hw ↦ by
      have h1 := hG_lt1 w hw; rw [hG_norm_exp w hw, Real.exp_lt_one_iff] at h1; linarith
    have hG_dec : ∀ w ∈ ball (0 : ℂ) 1,
        ‖G w‖ ^ 2 ≤ Real.exp (-(((3 * t₀ / 2) / 3) * (1 - ‖w‖ ^ 2))) := fun w hw ↦ by
      have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
      have hharn := priv_cayley_schwarz_harnack hg_hol hg_pos hw
      have hrat : (1 - ‖w‖ ^ 2) / 4 ≤ (1 - ‖w‖) / (1 + ‖w‖) := by
        have hpos1 : 0 < 1 + ‖w‖ := by linarith [norm_nonneg w]
        rw [div_le_div_iff₀ (by norm_num) hpos1]
        have hfac_eq : (1 - ‖w‖ ^ 2) * (1 + ‖w‖) = (1 - ‖w‖) * (1 + ‖w‖) ^ 2 := by ring
        have hsq_le : (1 + ‖w‖) ^ 2 ≤ 4 := by nlinarith [norm_nonneg w]
        rw [hfac_eq]; nlinarith [sub_nonneg.mpr hw1.le]
      have hre_ge : (t₀ / 4) * (1 - ‖w‖ ^ 2) ≤ (g w).re := by
        calc (t₀ / 4) * (1 - ‖w‖ ^ 2)
            = t₀ * ((1 - ‖w‖ ^ 2) / 4) := by ring
          _ ≤ (g 0).re * ((1 - ‖w‖) / (1 + ‖w‖)) :=
              mul_le_mul hg0_gt.le hrat (div_nonneg (priv_one_sub_norm_sq_pos hw).le (by norm_num))
                (hg_pos 0 (mem_ball_self zero_lt_one)).le
          _ = (g 0).re * (1 - ‖w‖) / (1 + ‖w‖) := (mul_div_assoc _ _ _).symm
          _ ≤ (g w).re := hharn
      rw [hG_norm_exp w hw, ← Real.exp_nat_mul]
      refine Real.exp_le_exp.mpr ?_
      have h2re : ((2 : ℕ) : ℝ) * -(g w).re = -2 * (g w).re := by push_cast; ring
      linarith
    have hbound := priv_exp_decay_param_bound_of_defect_integral_le hs0 hs1 hq_pos.le hK_nn
      (hS_def_le a ha) (fun w hw ↦ by
        simpa only [neg_div, neg_mul] using hG_dec w hw)
    have heq_t : 3 * t₀ / 2 =
        3 * (1 + (1 - s) * (2 : ℝ) ^ q * K) ^ (1 / (1 - s)) + 9 / 2 := by dsimp [t₀]; ring
    linarith
  obtain ⟨δ, hδ_pos, hS_ge⟩ := hS_lb
  have hS_unit : IsUnit S := by
    let inv_fn : ℂ → ℂ := fun z ↦ (S_fn z)⁻¹
    have hS_fn_ne : ∀ z ∈ ball (0 : ℂ) 1, S_fn z ≠ 0 := fun z hz ↦ by
      dsimp [S_fn]; rw [Complex.bcfZeroExtend_of_mem S.1 hz]; exact hS_nz ⟨z, hz⟩
    have hinv_bh : Complex.IsBoundedHolomorphicOn (ball (0 : ℂ) 1) inv_fn :=
      ⟨hS_fn_hol.inv hS_fn_ne, δ⁻¹, inv_nonneg.mpr hδ_pos.le, fun z hz ↦ by
        dsimp [inv_fn, S_fn]; rw [norm_inv, Complex.bcfZeroExtend_of_mem S.1 hz]
        exact inv_anti₀ hδ_pos (hS_ge ⟨z, hz⟩)⟩
    let S_inv : Complex.HInftyBanachAlg (ball (0 : ℂ) 1) := Complex.toHInftyBanachAlg hinv_bh
    refine isUnit_iff_exists_inv.mpr ⟨S_inv, Subtype.ext ?_⟩; ext z
    change S.1 z * (S_fn z.1)⁻¹ = 1
    have h1 : S_fn z.1 = S.1 z := Complex.bcfZeroExtend_of_mem S.1 z.2
    rw [h1, mul_inv_cancel₀ (hS_nz z)]
  obtain ⟨u_S, rfl⟩ := priv_isUnit_inner_eq_algebraMap_circle hS_in hS_unit
  obtain ⟨ι, hcnt, u_B, z, hz_bl, rfl⟩ :=
    priv_exists_countable_blaschkeSeq_of_isBlaschkeElement hB₀_bl
  refine ⟨ι, hcnt, z, isDiskBlaschkeProductWithZeros_iff_exists_blaschkeSeqMap.mpr
    ⟨hΘ.differentiableOn, hz_bl, u_B * u_S, fun w hw ↦ ?_⟩⟩
  have happ := congrArg (fun F : Complex.HInftyBanachAlg (ball (0 : ℂ) 1) ↦ F.1 ⟨w, hw⟩) hfac
  change Θ w = (Complex.blaschkeSeqHInfty u_B hz_bl).1 ⟨w, hw⟩ *
    ((algebraMap ℂ (Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) (u_S : ℂ)).1 ⟨w, hw⟩) at happ
  rw [happ, Complex.coe_blaschkeSeqHInfty_apply, Complex.blaschkeSeqMap_def,
    Complex.blaschkeSeqMap_def, Algebra.algebraMap_eq_smul_one]
  change (u_B : ℂ) * (∏' n : ι, Complex.normalizedBlaschkeFactor (z n) w) * ((u_S : ℂ) * 1) =
    ((u_B * u_S : Circle) : ℂ) * ∏' n : ι, Complex.normalizedBlaschkeFactor (z n) w
  rw [Circle.coe_mul]; ring

/-- **Exclusion of the atomic singular inner function from $F(p, p-2, s)$**: for every
$0 < p < \infty$ and $0 < s < 1$, `Complex.atomicDiskSingularInner`
($z \mapsto \exp((z+1)/(z-1))$) does not belong to $F(p, p-2, s)$. -/
theorem not_memFSpace_atomicDiskSingularInner {p s : ℝ}
    (hp : 0 < p) (hs0 : 0 < s) (hs1 : s < 1) :
    ¬ MemFSpace p s Complex.atomicDiskSingularInner := fun hmem ↦ by
  obtain ⟨ι, _, z, hB⟩ := exists_blaschke_of_inner_memFSpace hp hs0 hs1
    Complex.isDiskInnerFunction_atomicDiskSingularInner hmem
  exact Complex.not_exists_isDiskBlaschkeProductWithZeros_atomicDiskSingularInner ⟨ι, z, hB⟩

/-- **Pérez-González–Rättyä inner-function characterization in $F(p, p-2, s)$** (radial weight):
for $0 < s < 1$ and $p > \max\{s, 1 - s\}$, an inner function $\Theta$ on $\mathbb{D}$ belongs to
$F(p, p-2, s)$ if and only if $\Theta$ is a Blaschke product associated with a countable zero
family $(z_k)$ in $\mathbb{D}$ for which $\sum_k (1 - \|z_k\|)^s \delta_{z_k}$ is an $s$-Carleson
measure. -/
theorem inner_memFSpace_iff_blaschke_isSCarlesonMeasure {Θ : ℂ → ℂ} {p s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hp : max s (1 - s) < p)
    (hΘ : Complex.IsDiskInnerFunction Θ) :
    MemFSpace p s Θ ↔ ∃ (ι : Type) (_ : Countable ι) (z : ι → ℂ),
      Complex.IsDiskBlaschkeProductWithZeros Θ z ∧
        IsSCarlesonMeasure s (seqCarlesonMeasureRadial s z) := by
  have hp_pos : 0 < p := hs0.trans ((le_max_left s (1 - s)).trans_lt hp)
  constructor
  · intro hmem
    obtain ⟨ι, hcnt, z, hB⟩ := exists_blaschke_of_inner_memFSpace hp_pos hs0 hs1 hΘ hmem
    exact ⟨ι, hcnt, z, hB, isSCarlesonMeasure_radial_of_blaschke_memFSpace hp_pos hs0 hs1 hB hmem⟩
  · rintro ⟨_, _, z, hB, hcar⟩
    exact blaschke_memFSpace_of_isSCarlesonMeasure_radial hs0 hs1 hp hB hcar

/-- Squared-weight counterpart of `inner_memFSpace_iff_blaschke_isSCarlesonMeasure`. -/
theorem inner_memFSpace_iff_blaschke_isSCarlesonMeasure_sq {Θ : ℂ → ℂ} {p s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hp : max s (1 - s) < p)
    (hΘ : Complex.IsDiskInnerFunction Θ) :
    MemFSpace p s Θ ↔ ∃ (ι : Type) (_ : Countable ι) (z : ι → ℂ),
      Complex.IsDiskBlaschkeProductWithZeros Θ z ∧
        IsSCarlesonMeasure s (seqCarlesonMeasureSq s z) := by
  rw [inner_memFSpace_iff_blaschke_isSCarlesonMeasure hs0 hs1 hp hΘ]
  refine ⟨fun ⟨ι, hcnt, z, hB, hcar⟩ ↦ ⟨ι, hcnt, z, hB,
    (isSCarlesonMeasure_seqCarlesonMeasureSq_iff_radial hs0.le
      hB.satisfiesDiskBlaschkeCondition.mem_ball).mpr hcar⟩,
    fun ⟨ι, hcnt, z, hB, hcar⟩ ↦ ⟨ι, hcnt, z, hB,
      (isSCarlesonMeasure_seqCarlesonMeasureSq_iff_radial hs0.le
        hB.satisfiesDiskBlaschkeCondition.mem_ball).mp hcar⟩⟩

end GeneralInnerCharacterization

/-! ### 5. Non-Vacuity Benchmarks on the Infinite Dyadic Blaschke Sequence -/

section DyadicBenchmarks

private lemma priv_norm_dyadicBlaschkeSeq (n : ℕ) :
    ‖Complex.dyadicBlaschkeSeq n‖ = 1 - (1 / 8 : ℝ) ^ (n + 1) := by
  have hlt1 : (1 / 8 : ℝ) ^ (n + 1) < 1 :=
    pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero n)
  rw [Complex.dyadicBlaschkeSeq_apply, Complex.norm_of_nonneg (by linarith)]

/-- For every $s > 0$, the discrete measure `seqCarlesonMeasureSq s Complex.dyadicBlaschkeSeq`
associated with the infinite interpolating sequence $z_n = 1 - 8^{-(n+1)}$ is an $s$-Carleson
measure on $\mathbb{D}$. -/
theorem isSCarlesonMeasure_dyadicBlaschkeSeq {s : ℝ} (hs0 : 0 < s) :
    IsSCarlesonMeasure s (seqCarlesonMeasureSq s Complex.dyadicBlaschkeSeq) := by
  classical
  have hz_ball : ∀ n : ℕ, Complex.dyadicBlaschkeSeq n ∈ ball (0 : ℂ) 1 :=
    Complex.isUniformlySeparatedSeq_dyadicBlaschkeSeq.isBlaschkeSeq.1
  rw [isSCarlesonMeasure_seqCarlesonMeasureSq_iff_radial hs0.le hz_ball]
  let q : ℝ := (1 / 8 : ℝ) ^ s
  have hq_pos : 0 < q := by dsimp [q]; positivity
  have hq_lt1 : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hs0
  have h1mq_pos : 0 < 1 - q := sub_pos.mpr hq_lt1
  have hsum_geom : Summable (fun j : ℕ ↦ q ^ j) := summable_geometric_of_lt_one hq_pos.le hq_lt1
  have htsum_geom : (∑' j : ℕ, q ^ j) = (1 - q)⁻¹ := tsum_geometric_of_lt_one hq_pos.le hq_lt1
  have hrad_term : ∀ n : ℕ, (1 - ‖Complex.dyadicBlaschkeSeq n‖) ^ s = q ^ (n + 1) := fun n ↦ by
    rw [priv_norm_dyadicBlaschkeSeq n, sub_sub_cancel, ← Real.rpow_natCast (1 / 8 : ℝ) (n + 1),
      ← Real.rpow_mul (by norm_num), mul_comm ((n + 1 : ℕ) : ℝ),
      Real.rpow_mul (by norm_num), Real.rpow_natCast]
  refine isSCarlesonMeasure_iff.mpr ⟨?_, (1 - q)⁻¹, inv_nonneg.mpr h1mq_pos.le, fun θ₀ ℓ hℓ ↦ ?_⟩
  · rw [seqCarlesonMeasureRadial_def, Measure.sum_apply _ measurableSet_ball]
    have hterm_ball : ∀ n : ℕ,
        (ENNReal.ofReal ((1 - ‖Complex.dyadicBlaschkeSeq n‖) ^ s) •
          Measure.dirac (Complex.dyadicBlaschkeSeq n)) (ball (0 : ℂ) 1) =
          ENNReal.ofReal (q ^ (n + 1)) := fun n ↦ by
      rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ measurableSet_ball,
        Set.indicator_of_mem (hz_ball n), Pi.one_apply, mul_one, hrad_term n]
    simp_rw [hterm_ball]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ pow_nonneg hq_pos.le (n + 1))
      ((summable_nat_add_iff 1).mpr hsum_geom)]
    exact ENNReal.ofReal_lt_top
  · rw [seqCarlesonMeasureRadial_def, Measure.sum_apply _ (measurableSet_carlesonBox θ₀ ℓ)]
    let P : ℕ → Prop := fun n ↦ Complex.dyadicBlaschkeSeq n ∈ carlesonBox θ₀ ℓ
    by_cases hex : ∃ n : ℕ, P n
    · let n₀ : ℕ := Nat.find hex
      have hn₀_mem : Complex.dyadicBlaschkeSeq n₀ ∈ carlesonBox θ₀ ℓ := Nat.find_spec hex
      rcases hn₀_mem with ⟨_, r, hr_gt, _, ζ, hζ_arc, hz_eq⟩
      have hζ_norm : ‖ζ‖ = 1 := by
        rcases hζ_arc with ⟨θ, _, rfl⟩; exact Complex.norm_exp_ofReal_mul_I θ
      have hr_pos : 0 < r := by
        have hle : ℓ / (2 * Real.pi) ≤ 1 := (div_le_one Real.two_pi_pos).mpr hℓ.2
        linarith [sub_nonneg.mpr hle]
      have hnorm_n₀ : ‖Complex.dyadicBlaschkeSeq n₀‖ = r := by
        rw [hz_eq, norm_mul, Complex.norm_of_nonneg hr_pos.le, hζ_norm, mul_one]
      have h1mr_lt : (1 / 8 : ℝ) ^ (n₀ + 1) < ℓ := by
        have h1 : 1 - (1 / 8 : ℝ) ^ (n₀ + 1) = r := by
          rw [← priv_norm_dyadicBlaschkeSeq n₀, hnorm_n₀]
        have h2 : (1 / 8 : ℝ) ^ (n₀ + 1) < ℓ / (2 * Real.pi) := by linarith
        have hdiv_lt : ℓ / (2 * Real.pi) < ℓ :=
          div_lt_self hℓ.1 (by linarith [Real.two_le_pi])
        exact h2.trans hdiv_lt
      have hqn₀_le : q ^ (n₀ + 1) ≤ ℓ ^ s := by
        rw [← hrad_term n₀, priv_norm_dyadicBlaschkeSeq n₀, sub_sub_cancel]
        exact Real.rpow_le_rpow (by positivity) h1mr_lt.le hs0.le
      rw [tsum_eq_iSup_sum]
      refine iSup_le fun E ↦ ?_
      let E' : Finset ℕ := E.filter fun n ↦ n₀ ≤ n
      have hsum_le : (∑ n ∈ E,
            (ENNReal.ofReal ((1 - ‖Complex.dyadicBlaschkeSeq n‖) ^ s) •
              Measure.dirac (Complex.dyadicBlaschkeSeq n)) (carlesonBox θ₀ ℓ)) ≤
          ∑ j ∈ E'.image (fun n ↦ n - n₀), ENNReal.ofReal (ℓ ^ s * q ^ j) := by
        have hfilter_eq : (∑ n ∈ E,
              (ENNReal.ofReal ((1 - ‖Complex.dyadicBlaschkeSeq n‖) ^ s) •
                Measure.dirac (Complex.dyadicBlaschkeSeq n)) (carlesonBox θ₀ ℓ)) =
            ∑ n ∈ E', (ENNReal.ofReal ((1 - ‖Complex.dyadicBlaschkeSeq n‖) ^ s) •
              Measure.dirac (Complex.dyadicBlaschkeSeq n)) (carlesonBox θ₀ ℓ) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          by_cases hle : n₀ ≤ n
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h]
          · have hnot : Complex.dyadicBlaschkeSeq n ∉ carlesonBox θ₀ ℓ :=
              Nat.find_min hex (lt_of_not_ge hle)
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hle, smul_apply, smul_eq_mul,
              Measure.dirac_apply' _ (measurableSet_carlesonBox θ₀ ℓ),
              Set.indicator_of_notMem hnot, mul_zero]
        rw [hfilter_eq, Finset.sum_image fun a ha b hb hab ↦ by
          have ha0 : n₀ ≤ a := (Finset.mem_filter.mp ha).2
          have hb0 : n₀ ≤ b := (Finset.mem_filter.mp hb).2; omega]
        refine Finset.sum_le_sum fun n hn ↦ ?_
        have hn0 : n₀ ≤ n := (Finset.mem_filter.mp hn).2
        rw [smul_apply, smul_eq_mul,
          Measure.dirac_apply' _ (measurableSet_carlesonBox θ₀ ℓ), hrad_term n]
        have hind_le :
            (carlesonBox θ₀ ℓ).indicator (1 : ℂ → ℝ≥0∞) (Complex.dyadicBlaschkeSeq n) ≤ 1 := by
          by_cases hm : Complex.dyadicBlaschkeSeq n ∈ carlesonBox θ₀ ℓ
          · rw [Set.indicator_of_mem hm, Pi.one_apply]
          · rw [Set.indicator_of_notMem hm]; exact zero_le
        refine (mul_le_of_le_one_right zero_le hind_le).trans (ENNReal.ofReal_le_ofReal ?_)
        have hexp_split : n + 1 = (n₀ + 1) + (n - n₀) := by omega
        rw [hexp_split, pow_add]
        exact mul_le_mul_of_nonneg_right hqn₀_le (pow_nonneg hq_pos.le _)
      refine hsum_le.trans ?_
      rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ mul_nonneg (Real.rpow_nonneg hℓ.1.le s)
        (pow_nonneg hq_pos.le j), ← Finset.mul_sum]
      refine ENNReal.ofReal_le_ofReal ?_
      have hgeom_le : (∑ j ∈ E'.image (fun n ↦ n - n₀), q ^ j) ≤ (1 - q)⁻¹ :=
        (hsum_geom.sum_le_tsum _ fun _ _ ↦ pow_nonneg hq_pos.le _).trans_eq htsum_geom
      exact (mul_le_mul_of_nonneg_left hgeom_le (Real.rpow_nonneg hℓ.1.le s)).trans_eq
        (mul_comm _ _)
    · push Not at hex
      have h0 : ∀ n : ℕ, (ENNReal.ofReal ((1 - ‖Complex.dyadicBlaschkeSeq n‖) ^ s) •
            Measure.dirac (Complex.dyadicBlaschkeSeq n)) (carlesonBox θ₀ ℓ) = 0 := fun n ↦ by
        rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_carlesonBox θ₀ ℓ),
          Set.indicator_of_notMem (hex n), mul_zero]
      simp_rw [h0, tsum_zero]; exact zero_le

/-- **Intended-domain non-vacuity benchmark**: for all $0 < s < 1$ and $p > \max\{s, 1 - s\}$, the
infinite interpolating Blaschke product `Complex.blaschkeSeqMap 1 Complex.dyadicBlaschkeSeq` is a
non-constant inner function belonging to $F(p, p-2, s)$. -/
theorem memFSpace_blaschkeSeqMap_dyadicBlaschkeSeq {p s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hp : max s (1 - s) < p) :
    Complex.IsDiskInnerFunction (Complex.blaschkeSeqMap 1 Complex.dyadicBlaschkeSeq) ∧
      (¬ ∃ c : ℂ, ∀ w ∈ ball (0 : ℂ) 1,
        Complex.blaschkeSeqMap 1 Complex.dyadicBlaschkeSeq w = c) ∧
      MemFSpace p s (Complex.blaschkeSeqMap 1 Complex.dyadicBlaschkeSeq) := by
  have hz_bl := Complex.isUniformlySeparatedSeq_dyadicBlaschkeSeq.isBlaschkeSeq
  have hB := isDiskBlaschkeProductWithZeros_blaschkeSeqMap 1 hz_bl
  refine ⟨hB.isDiskInnerFunction, fun ⟨c, hc⟩ ↦ Complex.not_exists_const_dyadicBlaschkeHInfty
    ⟨c, fun w ↦ by rw [Complex.coe_dyadicBlaschkeHInfty_apply, hc w.1 w.2]⟩,
    blaschke_memFSpace_of_isSCarlesonMeasure hs0 hs1 hp hB
      (isSCarlesonMeasure_dyadicBlaschkeSeq hs0)⟩

end DyadicBenchmarks

end

end Papers.arxiv_2208_03706
