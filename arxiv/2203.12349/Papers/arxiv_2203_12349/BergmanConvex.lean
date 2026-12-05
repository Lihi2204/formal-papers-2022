module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksei Kulikov, "Functionals with extrema
   at reproducing kernels", arXiv:2203.12349, https://arxiv.org/abs/2203.12349, DOI:
   https://doi.org/10.1007/s00039-022-00608-5. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.DiskSpace.WeightedBergman
public import Papers.arxiv_2203_12349.BergmanExtrema

import PaperLib.Analysis.UnconditionalBasisRigidity.PolydiscHardyCore
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2203_12349.DirichletBohr

/-!
# Convex Bergman Extrema, Uniqueness, Contractivity, and Canonical Space Bridge

This module formalizes Theorem 1.2, Remark 4.3 (uniqueness of reproducing-kernel extremizers under
strict convexity), Bergman-to-Bergman contractivity, and the canonical bridge to
`Complex.DiskWeightedBergmanSpace` from Kulikov (`arXiv:2203.12349v1`).

## Main results

- `bergman_functional_integral_le_maxProfile`, `bergman_functional_integral_le`,
  `bergman_functional_integral_le_of_monotone`, `bergman_functional_lintegral_le_of_monotone`:
  Theorem 1.2 (`\label{Bergman}`, `\eqref{bergmanineq}`, `main.tex:231-237, 356-410`).
- `bergman_functional_eq_iff_reproKernel_of_strictConvex`: Remark 4.3 (`main.tex:414-416`),
  showing that for strictly convex `G` the normalized reproducing kernels (up to unimodular
  scalars) are the unique extremizers.
- `bergmanToWeightedBergman`, `norm_bergmanToWeightedBergman_le`,
  `norm_bergmanToWeightedBergman_constOne_smul`, `norm_bergmanToWeightedBergman_reproKernel`:
  Bergman-to-Bergman contractivity (`main.tex:239-243`).
- `weightedBergmanMeasure_eq_smul_weightedDiskAreaMeasure`, `ofDiskWeightedBergmanSpace`,
  `toDiskWeightedBergmanSpace`, `norm_ofDiskWeightedBergmanSpace`,
  `norm_toDiskWeightedBergmanSpace`: canonical correspondence with
  `Complex.DiskWeightedBergmanSpace`.

All theorems are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2203_12349

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

/-! ### 4. Theorem 1.2: Convex Bergman Functional Extremum (`main.tex:231-237, 356-410`) -/

section ConvexBergman

private def convexRightDeriv (G : ℝ → ℝ) (t : ℝ) : ℝ :=
  derivWithin G (Ici t) t

private lemma hasDerivWithinAt_convexRightDeriv {G : ℝ → ℝ} (hG : ConvexOn ℝ (Ici (0 : ℝ)) G)
    {t : ℝ} (ht : 0 < t) :
    HasDerivWithinAt G (convexRightDeriv G t) (Ioi t) t := by
  let q : ℝ → ℝ := fun y ↦ (G y - G t) / (y - t)
  have hmono : MonotoneOn q (Ioi t) := fun x hx y hy hxy ↦
    hG.secant_mono ht.le (ht.trans hx).le (ht.trans hy).le (ne_of_gt hx) (ne_of_gt hy) hxy
  have hbdd : BddBelow (q '' Ioi t) := by
    refine ⟨(G t - G (t / 2)) / (t - t / 2), ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hG.slope_mono_adjacent (show (0 : ℝ) ≤ t / 2 by linarith) (ht.trans hy).le
      (by linarith) hy
  have hne : (q '' Ioi t).Nonempty := ⟨q (t + 1), t + 1, show t < t + 1 by linarith, rfl⟩
  let L : ℝ := sInf (q '' Ioi t)
  have htend : Tendsto q (𝓝[>] t) (𝓝 L) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨_, ⟨y₀, hy₀, rfl⟩, hy₀_lt⟩ := exists_lt_of_csInf_lt hne (by linarith : L < L + ε)
    have hmem : Ioo t y₀ ∈ 𝓝[>] t := Ioo_mem_nhdsGT hy₀
    filter_upwards [hmem] with y hy
    rw [Real.dist_eq, abs_lt]
    have hL_le : L ≤ q y := csInf_le hbdd ⟨y, hy.1, rfl⟩
    have hqy_le : q y ≤ q y₀ := hmono hy.1 hy₀ hy.2.le
    exact ⟨by linarith, by linarith⟩
  have hd_Ioi : HasDerivWithinAt G L (Ioi t) t := by
    rw [hasDerivWithinAt_iff_tendsto_slope, show Ioi t \ {t} = Ioi t by simp]
    refine htend.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [slope_def_field]
  have hd_Ici : HasDerivWithinAt G L (Ici t) t :=
    hasDerivWithinAt_Ioi_iff_Ici.mp hd_Ioi
  have hL_eq : L = convexRightDeriv G t :=
    (hd_Ici.derivWithin (uniqueDiffWithinAt_Ici t)).symm
  rwa [← hL_eq]

private lemma convexRightDeriv_le_slope {G : ℝ → ℝ} (hG : ConvexOn ℝ (Ici (0 : ℝ)) G)
    {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    convexRightDeriv G x ≤ (G y - G x) / (y - x) := by
  have hd := hasDerivWithinAt_convexRightDeriv hG hx
  rw [hasDerivWithinAt_iff_tendsto_slope, show Ioi x \ {x} = Ioi x by simp] at hd
  refine le_of_tendsto hd ?_
  filter_upwards [Ioo_mem_nhdsGT hxy] with z hz
  rw [slope_def_field]
  exact hG.secant_mono hx.le (hx.trans hz.1).le (hx.trans hxy).le
    (ne_of_gt hz.1) (ne_of_gt hxy) hz.2.le

private lemma slope_le_convexRightDeriv {G : ℝ → ℝ} (hG : ConvexOn ℝ (Ici (0 : ℝ)) G)
    {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    (G y - G x) / (y - x) ≤ convexRightDeriv G y := by
  have hd := hasDerivWithinAt_convexRightDeriv hG (hx.trans hxy)
  rw [hasDerivWithinAt_iff_tendsto_slope, show Ioi y \ {y} = Ioi y by simp] at hd
  refine ge_of_tendsto hd ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [slope_def_field]
  exact hG.slope_mono_adjacent hx.le ((hx.trans hxy).trans hz).le hxy hz

private lemma monotoneOn_convexRightDeriv {G : ℝ → ℝ} (hG : ConvexOn ℝ (Ici (0 : ℝ)) G) :
    MonotoneOn (convexRightDeriv G) (Ioi (0 : ℝ)) := fun x hx y hy hxy ↦ by
  rcases hxy.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact (convexRightDeriv_le_slope hG hx hlt).trans (slope_le_convexRightDeriv hG hx hlt)

private lemma strictMonoOn_convexRightDeriv {G : ℝ → ℝ}
    (hG : StrictConvexOn ℝ (Ici (0 : ℝ)) G) :
    StrictMonoOn (convexRightDeriv G) (Ioi (0 : ℝ)) := fun x hx y hy hxy ↦ by
  let m : ℝ := (x + y) / 2
  have hxm : x < m := by dsimp [m]; linarith
  have hmy : m < y := by dsimp [m]; linarith
  calc convexRightDeriv G x
      ≤ (G m - G x) / (m - x) := convexRightDeriv_le_slope hG.convexOn hx hxm
    _ < (G y - G m) / (y - m) := hG.slope_strict_mono_adjacent hx.le hy.le hxm hmy
    _ ≤ convexRightDeriv G y := slope_le_convexRightDeriv hG.convexOn (hx.trans hxm) hmy

private lemma convex_integral_rightDeriv_eq {G : ℝ → ℝ} (hG : ConvexOn ℝ (Ici (0 : ℝ)) G)
    (hG0 : Tendsto G (𝓝[>] 0) (𝓝 0)) {b : ℝ} (hb : 0 < b) :
    IntervalIntegrable (convexRightDeriv G) volume 0 b ∧
      G b = ∫ r in (0 : ℝ)..b, convexRightDeriv G r := by
  let g := convexRightDeriv G
  have hmono : MonotoneOn g (Ioi (0 : ℝ)) := monotoneOn_convexRightDeriv hG
  have hcont : ContinuousOn G (Ioi (0 : ℝ)) := by
    have h := hG.continuousOn_interior
    rwa [interior_Ici] at h
  have hftc : ∀ a ∈ Ioo (0 : ℝ) b, ∫ r in a..b, g r = G b - G a := fun a ha ↦ by
    have hcont_ab : ContinuousOn G (uIcc a b) :=
      hcont.mono (by rw [uIcc_of_le ha.2.le]; intro x hx; exact ha.1.trans_le hx.1)
    have hderiv : ∀ x ∈ Ioo (min a b) (max a b), HasDerivWithinAt G (g x) (Ioi x) x :=
      fun x hx ↦ hasDerivWithinAt_convexRightDeriv hG
        (ha.1.trans (min_eq_left ha.2.le ▸ hx.1))
    have hint : IntervalIntegrable g volume a b :=
      (hmono.mono
        (by rw [uIcc_of_le ha.2.le]; intro x hx; exact ha.1.trans_le hx.1)).intervalIntegrable
    exact intervalIntegral.integral_eq_sub_of_hasDeriv_right hcont_ab hderiv hint
  let gp : ℝ → ℝ := fun t ↦ max (g t) 0
  let gn : ℝ → ℝ := fun t ↦ max (-g t) 0
  have hgp_mono : MonotoneOn gp (Ioi 0) := fun x hx y hy hxy ↦ max_le_max_right 0 (hmono hx hy hxy)
  have hgp_bdd : ∀ t ∈ Ioc 0 b, 0 ≤ gp t ∧ gp t ≤ max (g b) 0 := fun t ht ↦
    ⟨le_max_right _ _, max_le_max_right 0 (hmono ht.1 hb ht.2)⟩
  have hgp_int : IntervalIntegrable gp volume 0 b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le]
    have haesm : AEStronglyMeasurable gp (volume.restrict (Ioc 0 b)) :=
      (aemeasurable_restrict_of_monotoneOn measurableSet_Ioc
        (hgp_mono.mono Ioc_subset_Ioi_self)).aestronglyMeasurable
    refine (integrableOn_const (C := max (g b) 0) (hs := measure_Ioc_lt_top.ne)).mono' haesm ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards with t ht
    rw [Real.norm_of_nonneg (hgp_bdd t ht).1]
    exact (hgp_bdd t ht).2
  have hgn_anti : AntitoneOn gn (Ioi 0) := fun x hx y hy hxy ↦
    max_le_max_right 0 (neg_le_neg (hmono hx hy hxy))
  let seq : ℕ → ℝ := fun n ↦ b / ((n : ℝ) + 2)
  have hseq_mem : ∀ n : ℕ, seq n ∈ Ioo (0 : ℝ) b := fun n ↦
    ⟨div_pos hb (by positivity), div_lt_self hb (by linarith)⟩
  have hseq_lim : Tendsto seq atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ (2 : ℝ) tendsto_natCast_atTop_atTop),
      Eventually.of_forall fun n ↦ (hseq_mem n).1⟩
  have hgn_int : IntervalIntegrable gn volume 0 b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le]
    have haesm : AEStronglyMeasurable gn (volume.restrict (Ioc 0 b)) :=
      (aemeasurable_restrict_of_antitoneOn measurableSet_Ioc
        (hgn_anti.mono Ioc_subset_Ioi_self)).aestronglyMeasurable
    have hnn : 0 ≤ᵐ[volume.restrict (Ioc 0 b)] gn :=
      Eventually.of_forall fun _ ↦ le_max_right _ _
    refine ⟨haesm, (hasFiniteIntegral_iff_ofReal hnn).mpr ?_⟩
    let F : ℕ → ℝ → ℝ≥0∞ := fun n t ↦ (Ioc (seq n) b).indicator (fun r ↦ ENNReal.ofReal (gn r)) t
    have hF_mono : ∀ᵐ t ∂(volume.restrict (Ioc 0 b)), Monotone fun n ↦ F n t :=
      Eventually.of_forall fun t m n hmn ↦ by
        dsimp [F]
        have hseq_anti : seq n ≤ seq m := by dsimp [seq]; gcongr
        by_cases ht : t ∈ Ioc (seq m) b
        · have ht' : t ∈ Ioc (seq n) b := ⟨hseq_anti.trans_lt ht.1, ht.2⟩
          rw [indicator_of_mem ht, indicator_of_mem ht']
        · rw [indicator_of_notMem ht]; exact bot_le
    have hF_meas : ∀ n : ℕ, AEMeasurable (F n) (volume.restrict (Ioc 0 b)) := fun n ↦
      haesm.aemeasurable.ennreal_ofReal.indicator measurableSet_Ioc
    have hF_sup : ∀ t ∈ Ioc (0 : ℝ) b, (⨆ n : ℕ, F n t) = ENNReal.ofReal (gn t) := fun t ht ↦ by
      refine le_antisymm (iSup_le fun n ↦ ?_) ?_
      · dsimp [F]; by_cases h : t ∈ Ioc (seq n) b
        · rw [indicator_of_mem h]
        · rw [indicator_of_notMem h]; exact bot_le
      · obtain ⟨N, hN⟩ :=
          ((tendsto_order.mp (tendsto_nhdsWithin_iff.mp hseq_lim).1).2 t ht.1).exists
        have hmem : t ∈ Ioc (seq N) b := ⟨hN, ht.2⟩
        exact le_iSup_of_le N (by
          dsimp [F]
          have hmem' : t ∈ Ioc (seq N) b := hmem
          rw [indicator_of_mem hmem'])
    have hMCT := lintegral_iSup' hF_meas hF_mono
    rw [setLIntegral_congr_fun measurableSet_Ioc (fun t ht ↦ (hF_sup t ht).symm), hMCT]
    have hbd : ∀ n : ℕ, ∫⁻ t in Ioc 0 b, F n t ≤
        ENNReal.ofReal ((∫ r in (0 : ℝ)..b, gp r) - G b + G (seq n)) := fun n ↦ by
      have ha := hseq_mem n
      have hgp_ab : IntervalIntegrable gp volume (seq n) b :=
        hgp_int.mono_set (uIcc_subset_uIcc_right (by rw [uIcc_of_le hb.le]; exact ⟨ha.1.le,
          ha.2.le⟩))
      have hgn_ab : IntervalIntegrable gn volume (seq n) b :=
        (hgn_anti.mono (by
          rw [uIcc_of_le ha.2.le]; intro x hx; exact ha.1.trans_le hx.1)).intervalIntegrable
      have hsub_eq : ∫ r in (seq n)..b, gn r = (∫ r in (seq n)..b, gp r) - (G b - G (seq n)) := by
        have hmono_ab : IntervalIntegrable g volume (seq n) b :=
          (hmono.mono (by
            rw [uIcc_of_le ha.2.le]; intro x hx; exact ha.1.trans_le hx.1)).intervalIntegrable
        rw [← hftc (seq n) ha, ← intervalIntegral.integral_sub hgp_ab hmono_ab]
        refine intervalIntegral.integral_congr fun r _ ↦ ?_
        simp [gp, gn, max_def]; split_ifs <;> linarith
      have hgp_le : ∫ r in (seq n)..b, gp r ≤ ∫ r in (0 : ℝ)..b, gp r := by
        rw [intervalIntegral.integral_of_le ha.2.le, intervalIntegral.integral_of_le hb.le]
        exact setIntegral_mono_set
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).mp hgp_int)
          (Eventually.of_forall fun _ ↦ le_max_right _ _)
          (Eventually.of_forall fun _ hx ↦ Ioc_subset_Ioc_left ha.1.le hx)
      have hlhs_eq : ∫⁻ t in Ioc 0 b, F n t = ENNReal.ofReal (∫ r in (seq n)..b, gn r) := by
        rw [intervalIntegral.integral_of_le ha.2.le,
          ofReal_integral_eq_lintegral_ofReal
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha.2.le).mp hgn_ab)
            (Eventually.of_forall fun _ ↦ le_max_right _ _)]
        rw [lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
          inter_eq_left.mpr (Ioc_subset_Ioc_left ha.1.le)]
      rw [hlhs_eq, hsub_eq]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    have hlim_bd : Tendsto (fun n ↦ (∫ r in (0 : ℝ)..b, gp r) - G b + G (seq n)) atTop
        (𝓝 ((∫ r in (0 : ℝ)..b, gp r) - G b + 0)) :=
      tendsto_const_nhds.add (hG0.comp hseq_lim)
    obtain ⟨C, hC⟩ := (hlim_bd.bddAbove_range : BddAbove (range _))
    refine (iSup_le fun n ↦ (hbd n).trans (ENNReal.ofReal_le_ofReal (hC ⟨n, rfl⟩))).trans_lt
      ENNReal.ofReal_lt_top
  have hg_int : IntervalIntegrable g volume 0 b := by
    refine (hgp_int.sub hgn_int).congr fun r _ ↦ ?_
    simp [gp, gn, max_def]; split_ifs <;> linarith
  refine ⟨hg_int, ?_⟩
  have hlim_lhs : Tendsto (fun n ↦ ∫ r in (seq n)..b, g r) atTop (𝓝 (∫ r in (0 : ℝ)..b, g r)) := by
    have hcont_prim : ContinuousOn (fun a ↦ ∫ r in a..b, g r) (uIcc 0 b) := by
      have h0 : ContinuousOn (fun a ↦ ∫ r in (0 : ℝ)..a, g r) (uIcc 0 b) :=
        intervalIntegral.continuousOn_primitive_interval' hg_int
          (by rw [uIcc_of_le hb.le]; exact left_mem_Icc.mpr hb.le)
      have hcongr : EqOn (fun a ↦ (∫ r in (0 : ℝ)..b, g r) - ∫ r in (0 : ℝ)..a, g r)
          (fun a ↦ ∫ r in a..b, g r) (uIcc 0 b) := fun a ha ↦ by
        rw [uIcc_of_le hb.le] at ha
        have ha0 := hg_int.mono_set
          (uIcc_subset_uIcc_left (by rw [uIcc_of_le hb.le]; exact ha))
        have hab := hg_int.mono_set
          (uIcc_subset_uIcc_right (by rw [uIcc_of_le hb.le]; exact ha))
        linarith [intervalIntegral.integral_add_adjacent_intervals ha0 hab]
      exact (continuousOn_const.sub h0).congr hcongr.symm
    have hcont_at : ContinuousWithinAt (fun a ↦ ∫ r in a..b, g r) (Ioi 0) 0 :=
      (hcont_prim 0
        (by rw [uIcc_of_le hb.le]; exact left_mem_Icc.mpr hb.le)).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (Ioc_mem_nhdsGT hb)
          (by rw [uIcc_of_le hb.le]; exact Ioc_subset_Icc_self))
    exact hcont_at.tendsto.comp hseq_lim
  have hlim_rhs : Tendsto (fun n ↦ G b - G (seq n)) atTop (𝓝 (G b - 0)) :=
    tendsto_const_nhds.sub (hG0.comp hseq_lim)
  have heq_n : ∀ n : ℕ, ∫ r in (seq n)..b, g r = G b - G (seq n) :=
    fun n ↦ hftc (seq n) (hseq_mem n)
  simpa using (tendsto_nhds_unique hlim_lhs (hlim_rhs.congr fun n ↦ (heq_n n).symm)).symm

private lemma intervalIntegrable_convex_s_of_constOne {p α : ℝ} {G : ℝ → ℝ} (hp : 0 < p)
    (hα : 1 < α) (hG : ConvexOn ℝ (Ici (0 : ℝ)) G) (hG0 : Tendsto G (𝓝[>] 0) (𝓝 0))
    (hG_1 : Integrable (fun z ↦ G (superlevelWeight (WeightedBergman.constOne p α) p α z))
      hypMeasure) :
    IntervalIntegrable (fun x ↦ convexRightDeriv G (x ^ (α / (α - 1)))) volume 0 1 := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hq : 0 < α / (α - 1) := div_pos hα0 hα1
  let g := convexRightDeriv G
  let s : ℝ → ℝ := fun x ↦ g (x ^ (α / (α - 1)))
  have hmono_g : MonotoneOn g (Ioi 0) := monotoneOn_convexRightDeriv hG
  have hmono_s : MonotoneOn s (Ioi 0) := fun x hx y hy hxy ↦
    hmono_g (Real.rpow_pos_of_pos hx _) (Real.rpow_pos_of_pos hy _)
      (Real.rpow_le_rpow hx.le hxy hq.le)
  have hg_int : IntervalIntegrable g volume 0 1 :=
    (convex_integral_rightDeriv_eq hG hG0 zero_lt_one).1
  have hG_eq : ∀ t ∈ Ioc (0 : ℝ) 1, G t = ∫ r in (0 : ℝ)..t, g r :=
    fun t ht ↦ (convex_integral_rightDeriv_eq hG hG0 ht.1).2
  have hC : ∀ t ∈ Ioc (0 : ℝ) 1, g t ≤ g 1 := fun t ht ↦ hmono_g ht.1 zero_lt_one ht.2
  have hprod := integrableOn_hypDistFun_mul_of_bddAbove hp hα
    (WeightedBergman.norm_constOne hp hα) hg_int hG_eq hC hG_1
  have hsub := (MeasureTheory.integrableOn_Ioi_comp_rpow_iff
    (f := fun t ↦ hypDistFun (WeightedBergman.constOne p α) p α t * g t)
    (p := α / (α - 1)) hq.ne').mpr hprod
  have hIoc := (hsub.mono_set (Ioc_subset_Ioi_self : Ioc (0 : ℝ) 1 ⊆ Ioi 0)).const_mul
    (α / (α - 1))⁻¹
  have hconst_eq : ∀ x ∈ Ioc (0 : ℝ) 1,
      (α / (α - 1))⁻¹ * ((|α / (α - 1)| * x ^ (α / (α - 1) - 1)) •
        (hypDistFun (WeightedBergman.constOne p α) p α (x ^ (α / (α - 1))) *
          g (x ^ (α / (α - 1))))) =
      (1 - x ^ (1 / (α - 1))) * s x := fun x hx ↦ by
    have hxpow_pos : 0 < x ^ (α / (α - 1)) := Real.rpow_pos_of_pos hx.1 _
    have hxpow_le : x ^ (α / (α - 1)) ≤ 1 := Real.rpow_le_one hx.1.le hx.2 hq.le
    calc (α / (α - 1))⁻¹ * ((|α / (α - 1)| * x ^ (α / (α - 1) - 1)) •
          (hypDistFun (WeightedBergman.constOne p α) p α (x ^ (α / (α - 1))) *
            g (x ^ (α / (α - 1)))))
        = ((α / (α - 1))⁻¹ * (α / (α - 1))) *
            (x ^ (1 / (α - 1)) *
              hypDistFun (WeightedBergman.constOne p α) p α (x ^ (α / (α - 1)))) *
            g (x ^ (α / (α - 1))) := by
          rw [smul_eq_mul, abs_of_pos hq,
            show α / (α - 1) - 1 = 1 / (α - 1) by field_simp [hα1.ne']; ring]
          ring
      _ = (1 - x ^ (1 / (α - 1))) * s x := by
          rw [inv_mul_cancel₀ hq.ne', one_mul,
            rpow_mul_hypDistFun_eq_monotoneFunc_sub hα (WeightedBergman.constOne p α) hx.1]
          have hset : superlevelSet (WeightedBergman.constOne p α) p α (x ^ (α / (α - 1))) =
              superlevelSet (fun _ : ℂ ↦ (1 : ℂ)) p α (x ^ (α / (α - 1))) := by
            ext z; simp only [superlevelSet_def, superlevelWeight_def, mem_ofPred_eq]
            exact ⟨fun ⟨hz, hlt⟩ ↦
                ⟨hz, by rwa [WeightedBergman.constOne_apply_of_mem p α hz] at hlt⟩,
              fun ⟨hz, hlt⟩ ↦ ⟨hz, by rwa [WeightedBergman.constOne_apply_of_mem p α hz]⟩⟩
          have hm1 : monotoneFunc (WeightedBergman.constOne p α) p α (x ^ (α / (α - 1))) = 1 := by
            rw [monotoneFunc_def, hypDistFun_def, hset, ← hypDistFun_def, ← monotoneFunc_def]
            exact monotoneFunc_const_one_eq_one p hα0 ⟨hxpow_pos, hxpow_le⟩
          rw [hm1]
  have hwt_int : IntegrableOn (fun x ↦ (1 - x ^ (1 / (α - 1))) * s x) (Ioc 0 1) volume :=
    IntegrableOn.congr_fun hIoc hconst_eq measurableSet_Ioc
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  have hunion : Ioc (0 : ℝ) 1 = Ioc (0 : ℝ) (1 / 2) ∪ Ioc (1 / 2) 1 := by
    ext x; simp only [mem_Ioc, mem_union]; constructor
    · intro ⟨h0, h1⟩; by_cases hx : x ≤
      1 / 2 <;> [exact Or.inl ⟨h0, hx⟩; exact Or.inr ⟨lt_of_not_ge hx, h1⟩]
    · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩) <;> exact ⟨by linarith, by linarith⟩
  rw [hunion]
  refine IntegrableOn.union ?_ ?_
  · let c : ℝ := 1 - (1 / 2 : ℝ) ^ (1 / (α - 1))
    have hc_pos : 0 < c := by
      have hlt : (1 / 2 : ℝ) ^ (1 / (α - 1)) < 1 :=
        Real.rpow_lt_one (by norm_num) (by norm_num) (div_pos zero_lt_one hα1)
      dsimp [c]; linarith
    have haesm : AEStronglyMeasurable s (volume.restrict (Ioc 0 (1 / 2))) :=
      (aemeasurable_restrict_of_monotoneOn measurableSet_Ioc
        (hmono_s.mono fun _ (hx : _ ∈ Ioc (0 : ℝ) (1 / 2)) ↦ hx.1)).aestronglyMeasurable
    have hdom :=
      ((hwt_int.mono_set (Ioc_subset_Ioc_right (by norm_num : (1 / 2 : ℝ) ≤ 1))).norm).const_mul c⁻¹
    refine hdom.mono' haesm ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards with x hx
    have hpow : x ^ (1 / (α - 1)) ≤ (1 / 2 : ℝ) ^ (1 / (α - 1)) :=
      Real.rpow_le_rpow hx.1.le hx.2 (div_pos zero_lt_one hα1).le
    have h1x : c ≤ 1 - x ^ (1 / (α - 1)) := by dsimp [c]; linarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hc_pos.le.trans h1x)]
    calc |s x| = c⁻¹ * (c * |s x|) := by field_simp [hc_pos.ne']
      _ ≤ c⁻¹ * ((1 - x ^ (1 / (α - 1))) * |s x|) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1x (abs_nonneg _))
            (inv_nonneg.mpr hc_pos.le)
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)).mp
      ((hmono_s.mono (by
        rw [uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)]
        intro x hx; exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) hx.1)).intervalIntegrable)

private lemma starShaped_of_monotoneOn_Ioi {s : ℝ → ℝ} (hmono : MonotoneOn s (Ioi (0 : ℝ)))
    (hs : IntervalIntegrable s volume 0 1) :
    ∀ X ∈ Icc (0 : ℝ) 1, ∫ x in (0 : ℝ)..X, s x ≤ X * s X := by
  intro X hX
  rcases hX.1.eq_or_lt with rfl | hX_pos
  · simp
  · have hs_X : IntervalIntegrable s volume 0 X :=
      hs.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le zero_le_one]; exact hX))
    rw [intervalIntegral.integral_of_le hX.1]
    calc ∫ x in Ioc 0 X, s x
        ≤ ∫ _ in Ioc 0 X, s X := by
          refine setIntegral_mono_on
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le hX.1).mp hs_X)
            (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun x hx ↦
            hmono hx.1 hX_pos hx.2
      _ = X * s X := by simp [sub_zero, max_eq_left hX.1]

/-- **Remark 4.3 `A(x₀)` intermediate bound for convex `G`**:
for `G` convex on `Set.Ici 0` with `Tendsto G (𝓝[>] 0) (𝓝 0)` and `‖f‖ = 1`,
`∫ z, G (superlevelWeight f p α z) ∂hypMeasure ≤ (α / (α - 1)) * bergmanMaxProfile α s x₀`
where `s x = derivWithin G (Set.Ici _) (x ^ (α / (α - 1)))`. -/
theorem bergman_functional_integral_le_maxProfile {p α : ℝ} {G : ℝ → ℝ} (hp : 0 < p) (hα : 1 < α)
    (hG : ConvexOn ℝ (Ici (0 : ℝ)) G) (hG0 : Tendsto G (𝓝[>] 0) (𝓝 0))
    {f : WeightedBergman p α} (hf : ‖f‖ = 1)
    (hG_f : Integrable (fun z ↦ G (superlevelWeight f p α z)) hypMeasure)
    (hG_1 : Integrable (fun z ↦ G (superlevelWeight (WeightedBergman.constOne p α) p α z))
      hypMeasure) :
    ∫ z, G (superlevelWeight f p α z) ∂hypMeasure ≤
      (α / (α - 1)) * bergmanMaxProfile α (fun x ↦ derivWithin G (Ici (x ^ (α / (α - 1))))
        (x ^ (α / (α - 1))))
        ((sSup (superlevelWeight f p α '' ball (0 : ℂ) 1)) ^ ((α - 1) / α)) ∧
    (α / (α - 1)) * bergmanMaxProfile α (fun x ↦ derivWithin G (Ici (x ^ (α / (α - 1))))
        (x ^ (α / (α - 1))))
        ((sSup (superlevelWeight f p α '' ball (0 : ℂ) 1)) ^ ((α - 1) / α)) ≤
      ∫ z, G (superlevelWeight (WeightedBergman.constOne p α) p α z) ∂hypMeasure := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hq : 0 < α / (α - 1) := div_pos hα0 hα1
  let g := convexRightDeriv G
  have hmono_g : MonotoneOn g (Ioi 0) := monotoneOn_convexRightDeriv hG
  have hmono_s : MonotoneOn (fun x ↦ g (x ^ (α / (α - 1)))) (Ioi 0) := fun x hx y hy hxy ↦
    hmono_g (Real.rpow_pos_of_pos hx _) (Real.rpow_pos_of_pos hy _)
      (Real.rpow_le_rpow hx.le hxy hq.le)
  have hs := intervalIntegrable_convex_s_of_constOne hp hα hG hG0 hG_1
  have hg_int := (convex_integral_rightDeriv_eq hG hG0 zero_lt_one).1
  have hG_eq : ∀ t ∈ Ioc (0 : ℝ) 1, G t = ∫ r in (0 : ℝ)..t, g r :=
    fun t ht ↦ (convex_integral_rightDeriv_eq hG hG0 ht.1).2
  have hC : ∀ t ∈ Ioc (0 : ℝ) 1, g t ≤ g 1 := fun t ht ↦ hmono_g ht.1 zero_lt_one ht.2
  have hprod := integrableOn_hypDistFun_mul_of_bddAbove hp hα hf hg_int hG_eq hC hG_f
  have hstar := starShaped_of_monotoneOn_Ioi hmono_s hs
  exact bergman_functional_le_maxProfile_of_starShaped hp hα hf hG_eq hs hstar hprod

/-- **Theorem 1.2 (`\label{Bergman}`, `\eqref{bergmanineq}`, `main.tex:231-237, 356-410`)**:
if `G : ℝ → ℝ` is convex on `[0, ∞)` with `lim_{t → 0⁺} G(t) = 0`, then for every
`f : WeightedBergman p α` with `‖f‖ = 1` (`0 < p`, `1 < α`) such that both integrals converge,
`∫ z, G (|f z|^p (1 - |z|^2)^α) ∂hypMeasure ≤ ∫ z, G ((1 - |z|^2)^α) ∂hypMeasure`. -/
theorem bergman_functional_integral_le {p α : ℝ} {G : ℝ → ℝ} (hp : 0 < p) (hα : 1 < α)
    (hG : ConvexOn ℝ (Ici (0 : ℝ)) G) (hG0 : Tendsto G (𝓝[>] 0) (𝓝 0))
    {f : WeightedBergman p α} (hf : ‖f‖ = 1)
    (hG_f : Integrable (fun z ↦ G (superlevelWeight f p α z)) hypMeasure)
    (hG_1 : Integrable (fun z ↦ G (superlevelWeight (WeightedBergman.constOne p α) p α z))
      hypMeasure) :
    ∫ z, G (superlevelWeight f p α z) ∂hypMeasure ≤
      ∫ z, G (superlevelWeight (WeightedBergman.constOne p α) p α z) ∂hypMeasure := by
  have h := bergman_functional_integral_le_maxProfile hp hα hG hG0 hf hG_f hG_1
  exact h.1.trans h.2

/-- **Automatic integrability for monotone convex `G` with `lim_{t → 0⁺} G(t) = 0`**:
if `G` is convex and increasing on `[0, ∞)` with `Tendsto G (𝓝[>] 0) (𝓝 0)`, then
`G ∘ superlevelWeight f p α` is automatically `hypMeasure`-integrable for every `f` with `‖f‖ =
  1`. -/
theorem integrable_comp_superlevelWeight_of_convex_monotone {p α : ℝ} {G : ℝ → ℝ} (hp : 0 < p)
    (hα : 1 < α) (hG : ConvexOn ℝ (Ici (0 : ℝ)) G) (hG_mono : MonotoneOn G (Ici (0 : ℝ)))
    (hG0 : Tendsto G (𝓝[>] 0) (𝓝 0)) {f : WeightedBergman p α} (hf : ‖f‖ = 1) :
    Integrable (fun z ↦ G (superlevelWeight f p α z)) hypMeasure := by
  have : Fact (0 < p) := ⟨hp⟩
  let g := convexRightDeriv G
  have hmono_g : MonotoneOn g (Ioi 0) := monotoneOn_convexRightDeriv hG
  have hgnn : ∀ t ∈ Ioc (0 : ℝ) 1, 0 ≤ g t := fun t ht ↦ by
    have hd := hasDerivWithinAt_convexRightDeriv hG ht.1
    rw [hasDerivWithinAt_iff_tendsto_slope, show Ioi t \ {t} = Ioi t by simp] at hd
    refine ge_of_tendsto hd ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [slope_def_field]
    exact div_nonneg (sub_nonneg.mpr (hG_mono ht.1.le (ht.1.trans hy).le hy.le))
      (sub_pos.mpr hy).le
  have hG_nn : ∀ t ∈ Ioc (0 : ℝ) 1, 0 ≤ G t := fun t ht ↦ by
    rw [(convex_integral_rightDeriv_eq hG hG0 ht.1).2, intervalIntegral.integral_of_le ht.1.le]
    exact setIntegral_nonneg measurableSet_Ioc fun r hr ↦ hgnn r ⟨hr.1, hr.2.trans ht.2⟩
  have hG_le : ∀ t ∈ Ioc (0 : ℝ) 1, G t ≤ g 1 * t := fun t ht ↦ by
    rw [(convex_integral_rightDeriv_eq hG hG0 ht.1).2, intervalIntegral.integral_of_le ht.1.le]
    calc ∫ r in Ioc 0 t, g r
        ≤ ∫ _ in Ioc 0 t, g 1 := by
          refine setIntegral_mono_on
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le).mp
              (convex_integral_rightDeriv_eq hG hG0 ht.1).1)
            (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun r hr ↦
            hmono_g hr.1 zero_lt_one (hr.2.trans ht.2)
      _ = g 1 * t := by simp [sub_zero, max_eq_left ht.1.le, mul_comm]
  have haesm : AEStronglyMeasurable (fun z ↦ G (superlevelWeight f p α z)) hypMeasure := by
    have hcont : ContinuousOn G (Ioi (0 : ℝ)) := by
      have h := hG.continuousOn_interior; rwa [interior_Ici] at h
    have hf_ne : f ≠ 0 := by
      intro h0; rw [h0, WeightedBergman.norm_zero] at hf; exact zero_ne_one hf
    let U : Set ℂ := {z ∈ ball (0 : ℂ) 1 | f z ≠ 0}
    have hU_open : IsOpen U :=
      f.continuousOn.isOpen_inter_preimage isOpen_ball isOpen_ne
    have hU_ae : ∀ᵐ z ∂hypMeasure, z ∈ U := by
      have hZ0 := hypMeasure_zero_set_weightedBergman hp hα hf_ne
      have hnotZ : ∀ᵐ z ∂hypMeasure, z ∉ {w ∈ ball (0 : ℂ) 1 | f w = 0} :=
        ae_iff.mpr (by simpa using hZ0)
      filter_upwards [ae_mem_ball_hypMeasure, hnotZ] with z hz hnz
      exact ⟨hz, fun h0 ↦ hnz ⟨hz, h0⟩⟩
    have hcomp : ContinuousOn (fun z ↦ G (superlevelWeight f p α z)) U := by
      refine hcont.comp
        ((continuousOn_superlevelWeight hp.le (zero_lt_one.trans hα).le f.differentiableOn).mono
          (fun _ hz ↦ hz.1))
        (fun z hz ↦ ?_)
      have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [_root_.norm_nonneg z, mem_ball_zero_iff.mp hz.1]
      rw [mem_Ioi, superlevelWeight_def]
      exact mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hz.2) p) (Real.rpow_pos_of_pos h1z α)
    have hres : AEStronglyMeasurable (fun z ↦ G (superlevelWeight f p α z))
        (hypMeasure.restrict U) := hcomp.aestronglyMeasurable hU_open.measurableSet
    rwa [Measure.restrict_eq_self_of_ae_mem hU_ae] at hres
  refine ((integrable_superlevelWeight hp hα f).const_mul (g 1)).mono' haesm ?_
  filter_upwards [ae_superlevelWeight_mem_Ioc hp hα hf] with z hz
  rw [Real.norm_of_nonneg (hG_nn _ hz)]
  exact hG_le _ hz

/-- **Theorem 1.2 for monotone convex `G` (zero integrability hypotheses)**:
if `G` is convex and monotone on `[0, ∞)` with `Tendsto G (𝓝[>] 0) (𝓝 0)`, then for every
`f : WeightedBergman p α` with `‖f‖ = 1` (`0 < p`, `1 < α`),
`∫ z, G (superlevelWeight f p α z) ∂hypMeasure ≤
  ∫ z, G (superlevelWeight constOne p α z) ∂hypMeasure`. -/
theorem bergman_functional_integral_le_of_monotone {p α : ℝ} {G : ℝ → ℝ} (hp : 0 < p) (hα : 1 < α)
    (hG : ConvexOn ℝ (Ici (0 : ℝ)) G) (hG_mono : MonotoneOn G (Ici (0 : ℝ)))
    (hG0 : Tendsto G (𝓝[>] 0) (𝓝 0)) {f : WeightedBergman p α} (hf : ‖f‖ = 1) :
    ∫ z, G (superlevelWeight f p α z) ∂hypMeasure ≤
      ∫ z, G (superlevelWeight (WeightedBergman.constOne p α) p α z) ∂hypMeasure :=
  bergman_functional_integral_le hp hα hG hG0 hf
    (integrable_comp_superlevelWeight_of_convex_monotone hp hα hG hG_mono hG0 hf)
    (integrable_comp_superlevelWeight_of_convex_monotone hp hα hG hG_mono hG0
      (WeightedBergman.norm_constOne hp hα))

/-- Unconditional `∫⁻` version of Theorem 1.2 for monotone convex `G` with `G(t) → 0` (`t → 0⁺`). -/
theorem bergman_functional_lintegral_le_of_monotone {p α : ℝ} {G : ℝ → ℝ} (hp : 0 < p)
    (hα : 1 < α) (hG : ConvexOn ℝ (Ici (0 : ℝ)) G) (hG_mono : MonotoneOn G (Ici (0 : ℝ)))
    (hG0 : Tendsto G (𝓝[>] 0) (𝓝 0)) {f : WeightedBergman p α} (hf : ‖f‖ = 1) :
    ∫⁻ z, ENNReal.ofReal (G (superlevelWeight f p α z)) ∂hypMeasure ≤
      ∫⁻ z, ENNReal.ofReal (G (superlevelWeight (WeightedBergman.constOne p α) p α z))
        ∂hypMeasure := by
  have hG_nn : ∀ t ∈ Ioc (0 : ℝ) 1, 0 ≤ G t := fun t ht ↦
    le_of_tendsto hG0 (by
      filter_upwards [Ioo_mem_nhdsGT ht.1] with r hr
      exact hG_mono (show (0 : ℝ) ≤ r from hr.1.le) ht.1.le hr.2.le)
  have hf_int := integrable_comp_superlevelWeight_of_convex_monotone hp hα hG hG_mono hG0 hf
  have h1_int := integrable_comp_superlevelWeight_of_convex_monotone hp hα hG hG_mono hG0
    (WeightedBergman.norm_constOne hp hα)
  have hf_nn : 0 ≤ᵐ[hypMeasure] fun z ↦ G (superlevelWeight f p α z) :=
    (ae_superlevelWeight_mem_Ioc hp hα hf).mono fun _ hz ↦ hG_nn _ hz
  have h1_nn :
      0 ≤ᵐ[hypMeasure] fun z ↦ G (superlevelWeight (WeightedBergman.constOne p α) p α z) :=
    (ae_superlevelWeight_mem_Ioc hp hα (WeightedBergman.norm_constOne hp hα)).mono fun _ hz ↦
      hG_nn _ hz
  rw [← ofReal_integral_eq_lintegral_ofReal hf_int hf_nn,
    ← ofReal_integral_eq_lintegral_ofReal h1_int h1_nn]
  exact ENNReal.ofReal_le_ofReal
    (bergman_functional_integral_le_of_monotone hp hα hG hG_mono hG0 hf)

end ConvexBergman

/-! ### 5. Remark 4.3: Strict Convexity & Reproducing Kernel Uniqueness (`main.tex:414-416`) -/

section Uniqueness

private lemma bergmanMaxProfile_lt_one_of_strictMonoOn_Ioc {α x₀ : ℝ} {s : ℝ → ℝ} (hα : 1 < α)
    (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) (hs_int : IntervalIntegrable s volume 0 1)
    (hs_smono : StrictMonoOn s (Ioc (0 : ℝ) 1)) :
    bergmanMaxProfile α s x₀ < bergmanMaxProfile α s 1 := by
  rcases hx₀ with ⟨hx₀_pos, hx₀_lt⟩
  have hs_mono : MonotoneOn s (Ioc (0 : ℝ) 1) := hs_smono.monotoneOn
  have hstar : ∀ X ∈ Icc (0 : ℝ) 1, ∫ x in (0 : ℝ)..X, s x ≤ X * s X := by
    intro X hX
    rcases hX.1.eq_or_lt with rfl | hX_pos
    · simp
    · have hs_X : IntervalIntegrable s volume 0 X :=
        hs_int.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le zero_le_one]; exact hX))
      rw [intervalIntegral.integral_of_le hX.1]
      calc ∫ x in Ioc 0 X, s x
          ≤ ∫ _ in Ioc 0 X, s X := by
            refine setIntegral_mono_on
              ((intervalIntegrable_iff_integrableOn_Ioc_of_le hX.1).mp hs_X)
              (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun x hx ↦
              hs_mono ⟨hx.1, hx.2.trans hX.2⟩ ⟨hX_pos, hX.2⟩ hx.2
        _ = X * s X := by simp [sub_zero, max_eq_left hX.1]
  set m₀ : ℝ := (3 * x₀ + 1) / 4
  set m₁ : ℝ := (x₀ + 1) / 2
  set m₂ : ℝ := (x₀ + 3) / 4
  have hx₀m₀ : x₀ < m₀ := by dsimp [m₀]; linarith
  have hm₀m₁ : m₀ < m₁ := by dsimp [m₀, m₁]; linarith
  have hm₁m₂ : m₁ < m₂ := by dsimp [m₁, m₂]; linarith
  have hm₂1 : m₂ < 1 := by dsimp [m₂]; linarith
  have hm₀ : m₀ ∈ Ioc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hm₁ : m₁ ∈ Ioc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hm₂_pos : 0 < m₂ := by linarith
  let g : ℝ → ℝ := fun x ↦
    ((1 - x ^ (α / (α - 1))) / (α * x ^ 2)) * (x * s x - ∫ u in (0 : ℝ)..x, s u)
  have hα_exp : 0 < α / (α - 1) := div_pos (zero_lt_one.trans hα) (sub_pos.mpr hα)
  have hg_int : IntervalIntegrable g volume x₀ 1 := by
    have hs_ab := hs_int.mono_set
      (uIcc_subset_uIcc_right (by rw [uIcc_of_le zero_le_one]; exact ⟨hx₀_pos.le, hx₀_lt.le⟩))
    have hS_cont : ContinuousOn (fun x ↦ ∫ u in (0 : ℝ)..x, s u) (uIcc x₀ 1) :=
      (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸
        intervalIntegral.continuousOn_primitive_interval' hs_int left_mem_uIcc).mono
        (by rw [uIcc_of_le hx₀_lt.le]; exact Icc_subset_Icc_left hx₀_pos.le)
    have hw_cont : ContinuousOn (fun x : ℝ ↦ (1 - x ^ (α / (α -
      1))) / (α * x ^ 2)) (uIcc x₀ 1) := by
      intro x hx; rw [uIcc_of_le hx₀_lt.le] at hx
      have hx_ne : x ≠ 0 := (hx₀_pos.trans_le hx.1).ne'
      exact ((continuousAt_const.sub (continuousAt_id.rpow_const (Or.inl hx_ne))).div
        (continuousAt_const.mul (continuousAt_id.pow 2))
        (mul_ne_zero (zero_lt_one.trans hα).ne' (pow_ne_zero 2 hx_ne))).continuousWithinAt
    exact ((hs_ab.continuousOn_mul continuousOn_id).sub hS_cont.intervalIntegrable).continuousOn_mul
      hw_cont
  have hg_nonneg : ∀ x ∈ Icc x₀ 1, 0 ≤ g x := fun x hx ↦
    mul_nonneg (div_nonneg (sub_nonneg.mpr (Real.rpow_le_one (hx₀_pos.trans_le hx.1).le hx.2
      hα_exp.le)) (mul_nonneg (zero_lt_one.trans hα).le (sq_nonneg x)))
      (sub_nonneg.mpr (hstar x ⟨(hx₀_pos.trans_le hx.1).le, hx.2⟩))
  set c₀ : ℝ := ((1 - m₂ ^ (α / (α - 1))) / α) * (m₀ * (s m₁ - s m₀))
  have hm₂_pow_lt : m₂ ^ (α / (α - 1)) < 1 := Real.rpow_lt_one hm₂_pos.le hm₂1 hα_exp
  have hc₀_pos : 0 < c₀ := mul_pos (div_pos (sub_pos.mpr hm₂_pow_lt) (zero_lt_one.trans hα))
    (mul_pos (hx₀_pos.trans hx₀m₀) (sub_pos.mpr (hs_smono hm₀ hm₁ hm₀m₁)))
  have hc₀_le : ∀ x ∈ Icc m₁ m₂, c₀ ≤ g x := fun x hx ↦ by
    have hx_pos : 0 < x := (hx₀_pos.trans hx₀m₀ |>.trans hm₀m₁).trans_le hx.1
    have hx_Ioc : x ∈ Ioc (0 : ℝ) 1 := ⟨hx_pos, hx.2.trans hm₂1.le⟩
    have hm₀x : m₀ ≤ x := hm₀m₁.le.trans hx.1
    have hs_0m₀ : IntervalIntegrable s volume 0 m₀ := hs_int.mono_set
      (uIcc_subset_uIcc_left (by rw [uIcc_of_le zero_le_one]; exact ⟨hm₀.1.le, hm₀.2⟩))
    have hs_m₀x : IntervalIntegrable s volume m₀ x := hs_int.mono_set (by
      rw [uIcc_of_le zero_le_one, uIcc_of_le hm₀x]; exact Icc_subset_Icc hm₀.1.le hx_Ioc.2)
    have h_m₀x : ∫ u in m₀..x, s u ≤ (x - m₀) * s x := by
      calc ∫ u in m₀..x, s u ≤ ∫ _ in m₀..x, s x :=
            intervalIntegral.integral_mono_on hm₀x hs_m₀x intervalIntegrable_const fun u hu ↦
              hs_mono ⟨hm₀.1.trans_le hu.1, hu.2.trans hx_Ioc.2⟩ hx_Ioc hu.2
        _ = (x - m₀) * s x := by simp
    have h_inner_ge : m₀ * (s m₁ - s m₀) ≤ x * s x - ∫ u in (0 : ℝ)..x, s u := by
      rw [← intervalIntegral.integral_add_adjacent_intervals hs_0m₀ hs_m₀x]
      have h_m₀ := hstar m₀ ⟨hm₀.1.le, hm₀.2⟩
      have hs_m₁x := hs_mono hm₁ hx_Ioc hx.1
      nlinarith
    have hpow_le := Real.rpow_le_rpow hx_pos.le hx.2 hα_exp.le
    have h_wt_ge : (1 - m₂ ^ (α / (α - 1))) / α ≤ (1 - x ^ (α / (α - 1))) / (α * x ^ 2) := by
      have hden_le : α * x ^ 2 ≤ α := by
        have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx_Ioc.2]
        nlinarith [zero_lt_one.trans hα]
      exact (div_le_div_of_nonneg_right (sub_le_sub_left hpow_le 1) (zero_lt_one.trans hα).le).trans
        (div_le_div_of_nonneg_left (sub_nonneg.mpr (hpow_le.trans hm₂_pow_lt.le))
          (mul_pos (zero_lt_one.trans hα) (sq_pos_of_pos hx_pos)) hden_le)
    exact mul_le_mul h_wt_ge h_inner_ge
      (mul_nonneg hm₀.1.le (sub_nonneg.mpr (hs_mono hm₀ hm₁ hm₀m₁.le)))
      (div_nonneg (sub_nonneg.mpr (hpow_le.trans hm₂_pow_lt.le))
        (mul_nonneg (zero_lt_one.trans hα).le (sq_nonneg x)))
  have hg_x₀m₁ : IntervalIntegrable g volume x₀ m₁ := hg_int.mono_set (by
    rw [uIcc_of_le hx₀_lt.le, uIcc_of_le (hx₀m₀.trans hm₀m₁).le]
    exact Icc_subset_Icc_right (hm₁m₂.trans hm₂1).le)
  have hg_m₁1 : IntervalIntegrable g volume m₁ 1 := hg_int.mono_set (by
    rw [uIcc_of_le hx₀_lt.le, uIcc_of_le (hm₁m₂.trans hm₂1).le]
    exact Icc_subset_Icc_left (hx₀m₀.trans hm₀m₁).le)
  have hg_m₁m₂ : IntervalIntegrable g volume m₁ m₂ := hg_m₁1.mono_set (by
    rw [uIcc_of_le (hm₁m₂.trans hm₂1).le, uIcc_of_le hm₁m₂.le]
    exact Icc_subset_Icc_right hm₂1.le)
  have hg_m₂1 : IntervalIntegrable g volume m₂ 1 := hg_m₁1.mono_set (by
    rw [uIcc_of_le (hm₁m₂.trans hm₂1).le, uIcc_of_le hm₂1.le]
    exact Icc_subset_Icc_left hm₁m₂.le)
  have hint_x₀m₁ : 0 ≤ ∫ x in x₀..m₁, g x := intervalIntegral.integral_nonneg
    (hx₀m₀.trans hm₀m₁).le fun x hx ↦ hg_nonneg x ⟨hx.1, hx.2.trans (hm₁m₂.trans hm₂1).le⟩
  have hint_m₂1 : 0 ≤ ∫ x in m₂..1, g x := intervalIntegral.integral_nonneg hm₂1.le fun x hx ↦
    hg_nonneg x ⟨(hx₀m₀.trans hm₀m₁ |>.trans hm₁m₂).le.trans hx.1, hx.2⟩
  have hint_m₁m₂ : 0 < ∫ x in m₁..m₂, g x :=
    (show 0 < ∫ _ in m₁..m₂, c₀ by
      rw [intervalIntegral.integral_const, smul_eq_mul]; exact mul_pos (sub_pos.mpr hm₁m₂) hc₀_pos)
    |>.trans_le (intervalIntegral.integral_mono_on hm₁m₂.le intervalIntegrable_const hg_m₁m₂ hc₀_le)
  rw [← sub_pos, bergmanMaxProfile_sub_eq_integral hα hx₀_pos hx₀_lt.le hs_int]
  change 0 < ∫ x in x₀..1, g x
  rw [← intervalIntegral.integral_add_adjacent_intervals hg_x₀m₁ hg_m₁1,
    ← intervalIntegral.integral_add_adjacent_intervals hg_m₁m₂ hg_m₂1]
  linarith

private lemma circleAverage_norm_rpow_ge_zero {p : ℝ} (hp : 0 < p) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ‖g 0‖ ^ p ≤ Real.circleAverage (fun z ↦ ‖g z‖ ^ p) 0 r := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hmono :=
    PolydiscHardyCore.integral_norm_rpow_mono_of_differentiableOn hg hp le_rfl hr0.le hr1
  have hlhs :
      ∫ θ, ‖g (((0 : ℝ) : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ p
          ∂PolydiscHardyCore.unitCircleMeasure = ‖g 0‖ ^ p := by
    simp [MeasureTheory.probReal_univ]
  have hrhs :
      ∫ θ, ‖g ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ p
          ∂PolydiscHardyCore.unitCircleMeasure =
        Real.circleAverage (fun z ↦ ‖g z‖ ^ p) 0 r := by
    rw [PolydiscHardyCore.unitCircleMeasure_def, AddCircle.integral_haarAddCircle,
      ← AddCircle.intervalIntegral_preimage (T := (1 : ℝ)) 0, zero_add]
    simp only [inv_one, one_smul]
    have hcomp : ∀ t : ℝ,
        ‖g ((r : ℂ) * PolydiscHardyCore.circleChar (t : AddCircle (1 : ℝ)))‖ ^ p =
        ‖g (circleMap 0 r (2 * Real.pi * t))‖ ^ p := fun t ↦ by
      rw [PolydiscHardyCore.circleChar_coe_real, circleMap, zero_add,
        show 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) =
          ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by push_cast; ring]
    simp_rw [hcomp]
    rw [Real.circleAverage_def, smul_eq_mul]
    simpa [smul_eq_mul] using intervalIntegral.integral_comp_mul_left
      (fun θ : ℝ ↦ ‖g (circleMap 0 r θ)‖ ^ p) (a := (0 : ℝ)) (b := (1 : ℝ))
      (c := 2 * Real.pi) Real.two_pi_pos.ne'
  linarith

private lemma const_of_norm_zero_eq_norm {p α : ℝ} (hp : 0 < p) (hα : 1 < α)
    {g : WeightedBergman p α} (hg : ‖g‖ = 1) (hg0 : ‖g 0‖ ^ p = 1) :
    ∀ z ∈ ball (0 : ℂ) 1, g z = g 0 := by
  have : Fact (0 < p) := ⟨hp⟩
  have hg0_norm : ‖g 0‖ = 1 :=
    Real.rpow_left_injOn hp.ne' (_root_.norm_nonneg (g 0)) zero_le_one
      (by dsimp only; rw [hg0, Real.one_rpow])
  have hg0_ne : g 0 ≠ 0 := norm_ne_zero_iff.mp (by rw [hg0_norm]; exact one_ne_zero)
  -- Step 1: `circleAverage (‖g ·‖^p) 0 r = 1` for all `r ∈ Ioo 0 1`.
  have havg_eq : ∀ r ∈ Ioo (0 : ℝ) 1, Real.circleAverage (fun z ↦ ‖g z‖ ^ p) 0 r = 1 := by
    let w : ℝ → ℝ := fun r ↦ 2 * (α - 1) * r * (1 - r ^ 2) ^ (α - 2)
    let φ : ℝ → ℝ := fun r ↦ Real.circleAverage (fun z ↦ ‖g z‖ ^ p) 0 r - 1
    have hφ_nn : ∀ r ∈ Ioo (0 : ℝ) 1, 0 ≤ φ r := fun r hr ↦ by
      dsimp [φ]; linarith [circleAverage_norm_rpow_ge_zero hp g.differentiableOn hr.1 hr.2]
    have hw_pos : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < w r := fun r hr ↦ by
      dsimp [w]
      exact mul_pos (mul_pos (mul_pos zero_lt_two (sub_pos.mpr hα)) hr.1)
        (Real.rpow_pos_of_pos (by nlinarith [hr.1, hr.2]) _)
    have hcont_φ : ContinuousOn φ (Ioo (0 : ℝ) 1) := by
      refine (Real.ContinuousOn.circleAverage ?_
        (fun _ (hr : _ ∈ Ioo (0 : ℝ) 1) ↦ hr.1.le)).sub continuousOn_const
      refine (g.continuousOn.norm.rpow_const fun _ _ ↦ Or.inr hp.le).mono ?_
      intro z (hz : ‖z - 0‖ ∈ Ioo (0 : ℝ) 1)
      rw [sub_zero] at hz
      exact mem_ball_zero_iff.mpr hz.2
    have hcont_w : ContinuousOn w (Ioo (0 : ℝ) 1) := fun r hr ↦ by
      have h1r : 1 - r ^ 2 ≠ 0 := by nlinarith [hr.1, hr.2]
      exact ((((continuousAt_const.mul continuousAt_id).mul
        ((continuousAt_const.sub (continuousAt_id.pow 2)).rpow_const
          (Or.inl h1r))))).continuousWithinAt
    have hint_w : IntegrableOn w (Ioo (0 : ℝ) 1) volume := by
      simpa [w, pow_one] using integrableOn_rpow_mul_one_sub_rpow hα 0
    have hint_wg : IntegrableOn (fun r ↦ w r * Real.circleAverage (fun z ↦ ‖g z‖ ^ p) 0 r)
        (Ioo (0 : ℝ) 1) volume :=
      integrableOn_radial_circleAverage_weightedBergman hα g.integrable_norm_rpow
    have hint_wφ : IntegrableOn (fun r ↦ w r * φ r) (Ioo (0 : ℝ) 1) volume := by
      refine (hint_wg.sub hint_w).congr_fun (fun r _ ↦ by dsimp [φ]; ring) measurableSet_Ioo
    have hint_zero : ∫ r in Ioo (0 : ℝ) 1, w r * φ r = 0 := by
      have hw_val : ∫ r in Ioo (0 : ℝ) 1, w r = 1 := by
        have h0 := integral_rpow_mul_one_sub_rpow_eq_inv_genBinom hα 0
        rw [genBinom_zero, inv_one] at h0
        simpa [w, pow_one] using h0
      have hwg_val : ∫ r in Ioo (0 : ℝ) 1, w r * Real.circleAverage (fun z ↦ ‖g z‖ ^ p) 0 r =
        1 := by
        have hrew : (fun r : ℝ ↦ w r * Real.circleAverage (fun z ↦ ‖g z‖ ^ p) 0 r) =
            fun r : ℝ ↦ (2 * (α - 1) * r * (1 - r ^ 2) ^ (α - 2)) •
              Real.circleAverage (fun z ↦ ‖g z‖ ^ p) 0 r := by
          funext r; rw [smul_eq_mul]
        rw [hrew,
          ← integral_weightedBergmanMeasure_eq_integral_circleAverage hα g.integrable_norm_rpow,
          ← WeightedBergman.norm_rpow_eq_integral hp g, hg, Real.one_rpow]
      have hsub : ∫ r in Ioo (0 : ℝ) 1, w r * φ r =
          (∫ r in Ioo (0 : ℝ) 1, w r * Real.circleAverage (fun z ↦ ‖g z‖ ^ p) 0 r) -
            ∫ r in Ioo (0 : ℝ) 1, w r := by
        rw [← integral_sub hint_wg hint_w]
        refine setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ by dsimp [φ]; ring
      rw [hsub, hwg_val, hw_val, sub_self]
    have hae_zero : (fun r ↦ w r * φ r) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] 0 := by
      refine (integral_eq_zero_iff_of_nonneg_ae ?_ hint_wφ).mp hint_zero
      rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioo]
      filter_upwards with r hr
      exact mul_nonneg (hw_pos r hr).le (hφ_nn r hr)
    intro r hr
    have hcont_wφ : ContinuousOn (fun x ↦ w x * φ x) (Ioo (0 : ℝ) 1) := hcont_w.mul hcont_φ
    have hwφ_zero : w r * φ r = 0 := by
      by_contra hne
      have hpos : 0 < w r * φ r :=
        lt_of_le_of_ne (mul_nonneg (hw_pos r hr).le (hφ_nn r hr)) (Ne.symm hne)
      have hev : ∀ᶠ x in 𝓝 r, x ∈ Ioo (0 : ℝ) 1 ∧ 0 < w x * φ x :=
        Filter.Eventually.and (isOpen_Ioo.mem_nhds hr)
          ((hcont_wφ r hr).continuousAt (isOpen_Ioo.mem_nhds hr) |>.eventually (Ioi_mem_nhds hpos))
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
      have hpos_meas : 0 < volume (ball r ε ∩ Ioo (0 : ℝ) 1) := by
        have hsub : ball r ε ⊆ Ioo (0 : ℝ) 1 := fun x hx ↦ (hball hx).1
        rw [inter_eq_left.mpr hsub]
        exact Metric.measure_ball_pos volume r hε
      have hnull : volume (ball r ε ∩ Ioo (0 : ℝ) 1) = 0 := by
        have hsub : ball r ε ∩ Ioo (0 : ℝ) 1 ⊆ {x | w x * φ x ≠ 0} ∩ Ioo (0 : ℝ) 1 :=
          fun x hx ↦ ⟨(hball hx.1).2.ne', hx.2⟩
        have h0 : (volume.restrict (Ioo (0 : ℝ) 1)) {x | w x * φ x ≠ 0} = 0 := ae_iff.mp hae_zero
        rw [Measure.restrict_apply' measurableSet_Ioo] at h0
        exact measure_mono_null hsub h0
      exact hpos_meas.ne' hnull
    have hφ0 : φ r = 0 := (mul_eq_zero.mp hwφ_zero).resolve_left (hw_pos r hr).ne'
    dsimp [φ] at hφ0; linarith
  -- Step 2: Construct holomorphic `h(z) = exp ((p/2) * log (g z / g 0))` near `0`.
  have hcont_div : ContinuousAt (fun z ↦ g z / g 0) 0 :=
    ((g.continuousOn 0 (mem_ball_self zero_lt_one)).continuousAt
      (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).div_const (g 0)
  have hev_div : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ ball (0 : ℂ) 1 ∧ ‖g z / g 0 - 1‖ < 1 := by
    have h1 : ∀ᶠ z in 𝓝 (0 : ℂ), ‖g z / g 0 - 1‖ < 1 := by
      have hlim : Tendsto (fun z ↦ ‖g z / g 0 - 1‖) (𝓝 0) (𝓝 0) := by
        have hc : ContinuousAt (fun z ↦ ‖g z / g 0 - 1‖) 0 :=
          (hcont_div.sub (continuousAt_const (y := (1 : ℂ)))).norm
        simpa [div_self hg0_ne] using hc.tendsto
      exact hlim.eventually (Iio_mem_nhds zero_lt_one)
    exact Filter.Eventually.and (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)) h1
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev_div
  let h : ℂ → ℂ := fun z ↦ Complex.exp (((p / 2 : ℝ) : ℂ) * Complex.log (g z / g 0))
  have hh0 : h 0 = 1 := by simp [h, div_self hg0_ne]
  have hh_diff : DifferentiableOn ℂ h (ball (0 : ℂ) δ) := fun z hz ↦ by
    have hmem : dist z 0 < δ := mem_ball.mp hz
    have hzb := (hδ hmem).1
    have hslit : g z / g 0 ∈ Complex.slitPlane := by
      left
      have hre : |(g z / g 0).re - 1| < 1 := by
        calc |(g z / g 0).re - 1| = |(g z / g 0 - 1).re| := by simp
          _ ≤ ‖g z / g 0 - 1‖ := Complex.abs_re_le_norm _
          _ < 1 := (hδ hmem).2
      linarith [(abs_lt.mp hre).1]
    have hd_g : DifferentiableAt ℂ g z :=
      (g.differentiableOn z hzb).differentiableAt (isOpen_ball.mem_nhds hzb)
    have hd_log : DifferentiableAt ℂ (fun w ↦ Complex.log (g w / g 0)) z := by
      simpa [Function.comp_def] using
        (Complex.hasDerivAt_log hslit).differentiableAt.comp z (hd_g.div_const (g 0))
    exact (hd_log.const_mul (((p / 2 : ℝ) : ℂ))).cexp.differentiableWithinAt
  have hh_norm_sq : ∀ z ∈ ball (0 : ℂ) δ, ‖h z‖ ^ 2 = ‖g z‖ ^ p := fun z hz ↦ by
    have hmem : dist z 0 < δ := mem_ball.mp hz
    have hgz_ne : g z ≠ 0 := by
      intro h0
      have hlt := (hδ hmem).2
      rw [h0, zero_div, zero_sub, norm_neg, norm_one] at hlt
      exact lt_irrefl 1 hlt
    have hdiv_norm : ‖g z / g 0‖ = ‖g z‖ := by rw [norm_div, hg0_norm, div_one]
    have hre : ((((p / 2 : ℝ) : ℂ) * Complex.log (g z / g 0)).re) = (p / 2) * Real.log ‖g z‖ := by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.log_re, hdiv_norm]
    rw [show ‖h z‖ = Real.exp ((p / 2) * Real.log ‖g z‖) by
      dsimp [h]; rw [Complex.norm_exp, hre],
      ← Real.exp_nat_mul, show (2 : ℕ) * ((p / 2) * Real.log ‖g z‖) = Real.log ‖g z‖ * p by
        push_cast; ring,
      ← Real.rpow_def_of_pos (norm_pos_iff.mpr hgz_ne)]
  -- Step 3: For every `0 < r < min δ 1`, `circleAverage (‖h · - 1‖^2) 0 r = 0`, so `h ≡ 1`.
  let δ₀ : ℝ := min δ 1
  have hδ₀_pos : 0 < δ₀ := lt_min hδ_pos zero_lt_one
  have hh_eq_one : ∀ z ∈ ball (0 : ℂ) δ₀, h z = 1 := fun z hz ↦ by
    by_cases hz0 : z = 0
    · rw [hz0, hh0]
    · let r : ℝ := ‖z‖
      have hr0 : 0 < r := norm_pos_iff.mpr hz0
      have hrδ : r < δ := (mem_ball_zero_iff.mp hz).trans_le (min_le_left δ 1)
      have hr1 : r < 1 := (mem_ball_zero_iff.mp hz).trans_le (min_le_right δ 1)
      have hsub_cl : closedBall (0 : ℂ) r ⊆ ball (0 : ℂ) δ :=
        closedBall_subset_ball hrδ
      have hmv : Real.circleAverage h 0 r = 1 := by
        rw [← hh0]
        refine DiffContOnCl.circleAverage ⟨?_, ?_⟩
        · rw [abs_of_pos hr0]
          exact hh_diff.mono (ball_subset_closedBall.trans hsub_cl)
        · rw [abs_of_pos hr0, closure_ball (0 : ℂ) hr0.ne']
          exact hh_diff.continuousOn.mono hsub_cl
      have hre_avg : Real.circleAverage (fun w ↦ (h w).re) 0 r = 1 := by
        have hcont_h : ContinuousOn h (sphere (0 : ℂ) r) :=
          hh_diff.continuousOn.mono (sphere_subset_closedBall.trans hsub_cl)
        have hci : CircleIntegrable h 0 r := hcont_h.circleIntegrable hr0.le
        have hre := Complex.reCLM.circleAverage_comp_comm hci
        rw [Function.comp_def, hmv] at hre
        simpa [Complex.reCLM_apply] using hre
      have hsq_avg : Real.circleAverage (fun w ↦ ‖h w‖ ^ 2) 0 r = 1 := by
        have hcongr : Real.circleAverage (fun w ↦ ‖h w‖ ^ 2) 0 r =
            Real.circleAverage (fun w ↦ ‖g w‖ ^ p) 0 r := by
          refine Real.circleAverage_congr_sphere fun w hw ↦ ?_
          rw [mem_sphere_zero_iff_norm, abs_of_pos hr0] at hw
          exact hh_norm_sq w (mem_ball_zero_iff.mpr (hw.symm ▸ hrδ))
        rw [hcongr, havg_eq r ⟨hr0, hr1⟩]
      have hdiff_avg : Real.circleAverage (fun w ↦ ‖h w - 1‖ ^ 2) 0 r = 0 := by
        have hcont_sp : ContinuousOn h (sphere (0 : ℂ) r) :=
          hh_diff.continuousOn.mono (sphere_subset_closedBall.trans hsub_cl)
        have h1 : CircleIntegrable (fun w ↦ ‖h w‖ ^ 2) 0 r :=
          (hcont_sp.norm.pow 2).circleIntegrable hr0.le
        have h2 : CircleIntegrable (fun w ↦ 2 * (h w).re) 0 r :=
          (continuousOn_const.mul
            (Complex.continuous_re.comp_continuousOn hcont_sp)).circleIntegrable hr0.le
        have h3 : CircleIntegrable (fun _ : ℂ ↦ (1 : ℝ)) 0 r :=
          continuousOn_const.circleIntegrable hr0.le
        have hid : ∀ w : ℂ, ‖h w - 1‖ ^ 2 = ‖h w‖ ^ 2 - 2 * (h w).re + 1 := fun w ↦ by
          rw [Complex.sq_norm, Complex.normSq_apply]
          simp [Complex.sq_norm, Complex.normSq_apply]; ring
        simp_rw [hid]
        rw [show (fun w ↦ ‖h w‖ ^ 2 - 2 * (h w).re + 1) =
            (fun w ↦ ‖h w‖ ^ 2) - (fun w ↦ 2 * (h w).re) + fun _ ↦ (1 : ℝ) from rfl,
          Real.circleAverage_add (h1.sub h2) h3, Real.circleAverage_sub h1 h2,
          show (fun w : ℂ ↦ (2 : ℝ) * (h w).re) = (2 : ℝ) • fun w ↦ (h w).re from rfl,
          Real.circleAverage_smul, Real.circleAverage_const, hsq_avg, hre_avg, smul_eq_mul]
        ring
      -- Nonnegative continuous integrand with zero integral vanishes at `z` (`‖z‖ = r`).
      rw [Real.circleAverage_def, smul_eq_mul, mul_eq_zero] at hdiff_avg
      have hint0 : ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖h (circleMap 0 r θ) - 1‖ ^ 2 = 0 :=
        hdiff_avg.resolve_left (inv_ne_zero Real.two_pi_pos.ne')
      have hcont_θ : Continuous (fun θ : ℝ ↦ ‖h (circleMap 0 r θ) - 1‖ ^ 2) := by
        have hcm : Continuous (circleMap (0 : ℂ) r) := continuous_circleMap 0 r
        have hmaps : ∀ θ, circleMap (0 : ℂ) r θ ∈ ball (0 : ℂ) δ := fun θ ↦ by
          rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hr0]; exact hrδ
        exact ((hh_diff.continuousOn.comp_continuous hcm hmaps).sub continuous_const).norm.pow 2
      have hzero_all : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), ‖h (circleMap 0 r θ) - 1‖ ^ 2 = 0 := by
        have hint0' : ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), ‖h (circleMap 0 r θ) - 1‖ ^ 2 = 0 := by
          rwa [← intervalIntegral.integral_of_le Real.two_pi_pos.le]
        have heq0 : (fun θ : ℝ ↦ ‖h (circleMap 0 r θ) - 1‖ ^ 2) =ᵐ[
            volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))] 0 :=
          (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp
              (hcont_θ.intervalIntegrable 0 (2 * Real.pi)))).mp hint0'
        have heq_open : EqOn (fun θ : ℝ ↦ ‖h (circleMap 0 r θ) - 1‖ ^ 2) 0
            (Ioo (0 : ℝ) (2 * Real.pi)) :=
          Measure.eqOn_open_of_ae_eq
            (ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioc_self heq0)
            isOpen_Ioo hcont_θ.continuousOn continuousOn_const
        have hclosed : IsClosed {θ : ℝ | ‖h (circleMap 0 r θ) - 1‖ ^ 2 = 0} :=
          isClosed_eq hcont_θ continuous_const
        have hsub_cl : Icc (0 : ℝ) (2 * Real.pi) ⊆
            {θ : ℝ | ‖h (circleMap 0 r θ) - 1‖ ^ 2 = 0} := by
          rw [← closure_Ioo Real.two_pi_pos.ne]
          exact hclosed.closure_subset_iff.mpr heq_open
        exact fun θ hθ ↦ hsub_cl hθ
      -- Express `z = circleMap 0 r θ` for some `θ ∈ Icc 0 (2 * π)`.
      let θ : ℝ := if 0 ≤ z.arg then z.arg else z.arg + 2 * Real.pi
      have hθ_mem : θ ∈ Icc (0 : ℝ) (2 * Real.pi) := by
        dsimp [θ]; split_ifs with harg
        · exact ⟨harg, (Complex.arg_le_pi z).trans (by linarith [Real.pi_pos])⟩
        · push Not at harg
          exact ⟨by linarith [Complex.neg_pi_lt_arg z], by linarith⟩
      have hcm_eq : circleMap 0 r θ = z := by
        rw [circleMap, zero_add]
        have hexp : Complex.exp ((θ : ℂ) * Complex.I) = Complex.exp ((z.arg : ℂ) * Complex.I) := by
          dsimp [θ]; split_ifs
          · rfl
          · push_cast; rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
        rw [hexp]
        exact Complex.norm_mul_exp_arg_mul_I z
      have h0 := hzero_all θ hθ_mem
      rw [hcm_eq, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at h0
      exact h0
  -- Step 4: `h ≡ 1` on `ball 0 δ₀` implies `deriv g = 0` on `ball 0 δ₀`, so `g ≡ g 0` on `ball 0
  -- 1`.
  have hg_const_small : ∀ z ∈ ball (0 : ℂ) δ₀, g z = g 0 := by
    have hderiv0 : ∀ z ∈ ball (0 : ℂ) δ₀, deriv g z = 0 := fun z hz ↦ by
      have hzδ : z ∈ ball (0 : ℂ) δ := ball_subset_ball (min_le_left δ 1) hz
      have hzb : z ∈ ball (0 : ℂ) 1 := (hδ (mem_ball.mp hzδ)).1
      have hslit : g z / g 0 ∈ Complex.slitPlane := by
        left
        have hre : |(g z / g 0).re - 1| < 1 :=
          (Complex.abs_re_le_norm _).trans_lt (by simpa using (hδ (mem_ball.mp hzδ)).2)
        linarith [(abs_lt.mp hre).1]
      have hd_g : HasDerivAt g (deriv g z) z :=
        ((g.differentiableOn z hzb).differentiableAt (isOpen_ball.mem_nhds hzb)).hasDerivAt
      have hd_div : HasDerivAt (fun w ↦ g w / g 0) (deriv g z / g 0) z := hd_g.div_const (g 0)
      have hd_log : HasDerivAt (fun w ↦ Complex.log (g w / g 0))
          ((g z / g 0)⁻¹ * (deriv g z / g 0)) z := by
        simpa [Function.comp_def] using (Complex.hasDerivAt_log hslit).comp z hd_div
      have hd_h : HasDerivAt h
          (h z * (((p / 2 : ℝ) : ℂ) * ((g z / g 0)⁻¹ * (deriv g z / g 0)))) z := by
        simpa [h, mul_comm] using (hd_log.const_mul (((p / 2 : ℝ) : ℂ))).cexp
      have hd_h0 : deriv h z = 0 := by
        have hev : h =ᶠ[𝓝 z] fun _ ↦ (1 : ℂ) :=
          Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) hh_eq_one
        rw [hev.deriv_eq, deriv_const]
      rw [hd_h.deriv, hh_eq_one z hz, one_mul] at hd_h0
      have hp2_ne : (((p / 2 : ℝ) : ℂ)) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (div_pos hp zero_lt_two).ne'
      have hquot0 : (g z / g 0)⁻¹ * (deriv g z / g 0) = 0 :=
        (mul_eq_zero.mp hd_h0).resolve_left hp2_ne
      have hgz_ne : g z ≠ 0 := by
        intro h0
        have hlt := (hδ (mem_ball.mp hzδ)).2
        rw [h0, zero_div, zero_sub, norm_neg, norm_one] at hlt
        exact lt_irrefl 1 hlt
      have hinv_ne : (g z / g 0)⁻¹ ≠ 0 := inv_ne_zero (div_ne_zero hgz_ne hg0_ne)
      have hdiv0 : deriv g z / g 0 = 0 := (mul_eq_zero.mp hquot0).resolve_left hinv_ne
      exact (div_eq_zero_iff.mp hdiv0).resolve_right hg0_ne
    intro z hz
    exact (convex_ball (0 : ℂ) δ₀).is_const_of_fderivWithin_eq_zero
      (g.differentiableOn.mono (ball_subset_ball (min_le_right δ 1)))
      (fun w hw ↦ by
        rw [fderivWithin_of_isOpen isOpen_ball hw]
        have h0 : fderiv ℂ g w = 0 := by
          ext
          simp [fderiv_eq_smul_deriv, hderiv0 w hw]
        simp [h0])
      hz (mem_ball_self hδ₀_pos)
  -- Step 5: Identity theorem on `ball 0 1`.
  have hsub_an : AnalyticOnNhd ℂ (fun z ↦ g z - g 0) (ball (0 : ℂ) 1) :=
    g.analyticOnNhd.sub analyticOnNhd_const
  have hev0 : (fun z ↦ g z - g 0) =ᶠ[𝓝 (0 : ℂ)] 0 :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hδ₀_pos))
      fun z hz ↦ sub_eq_zero.mpr (hg_const_small z hz)
  have heq0 := hsub_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball (0 : ℂ) 1).isPreconnected (mem_ball_self zero_lt_one) hev0
  exact fun z hz ↦ sub_eq_zero.mp (heq0 hz)

private lemma eq_smul_reproKernel_of_point_norm_eq {p α : ℝ} (hp : 0 < p) (hα : 1 < α)
    {f : WeightedBergman p α} (hf : ‖f‖ = 1) {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1)
    (hmax : superlevelWeight f p α z₀ = 1) :
    ∃ (c : ℂ) (w : ℂ) (hw : ‖w‖ < 1), ‖c‖ = 1 ∧
      f = c • WeightedBergman.reproKernel p α hp w hw := by
  have : Fact (0 < p) := ⟨hp⟩
  let w : ℂ := -star z₀
  have hw : ‖w‖ < 1 := by simpa [w] using mem_ball_zero_iff.mp hz₀
  let g : WeightedBergman p α := WeightedBergman.moebiusAct p α hp w hw f
  have hg_norm : ‖g‖ = 1 := by rw [WeightedBergman.norm_moebiusAct hp hα hw, hf]
  have hg0 : ‖g 0‖ ^ p = 1 := by
    have hval := WeightedBergman.norm_moebiusAct_rpow_mul_weight hp hw f (mem_ball_self zero_lt_one)
    have hd0 : discMoebius w 0 = z₀ := by simp [w, discMoebius_apply]
    rw [hd0] at hval
    have hval' : ‖g 0‖ ^ p = superlevelWeight f p α z₀ := by
      simpa [g, superlevelWeight_def] using hval
    rw [hval', hmax]
  have hg_const := const_of_norm_zero_eq_norm hp hα hg_norm hg0
  have hc_norm : ‖g 0‖ = 1 :=
    Real.rpow_left_injOn hp.ne' (_root_.norm_nonneg (g 0)) zero_le_one
      (by dsimp only; rw [hg0, Real.one_rpow])
  let w' : ℂ := -w
  have hw' : ‖w'‖ < 1 := by simpa [w'] using hw
  refine ⟨g 0, w', hw', hc_norm, WeightedBergman.ext fun ζ hζ ↦ ?_⟩
  let z : ℂ := discMoebius (-w) ζ
  have hz : z ∈ ball (0 : ℂ) 1 := mapsTo_ball_discMoebius hw' hζ
  have hcomp : discMoebius w z = ζ := by
    simpa [z] using discMoebius_neg_comp (w := -w) hw' hζ
  have hgz : g z = g 0 := hg_const z hz
  rw [WeightedBergman.moebiusAct_apply_of_mem p α hp w hw f hz, hcomp] at hgz
  -- Compute `1 - w * z = (1 - ‖w‖^2) / (1 + w * ζ)` and invert the factor.
  have h1wz_ne : 1 + w * ζ ≠ 0 := by
    have hlt : ‖w * ζ‖ < 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (_root_.norm_nonneg w) (mem_ball_zero_iff.mp hζ).le).trans_lt hw
    intro h0
    have heq : w * ζ = -1 := eq_neg_of_add_eq_zero_right h0
    rw [heq, norm_neg, norm_one] at hlt; exact lt_irrefl 1 hlt
  have h1w_pos : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [_root_.norm_nonneg w, hw]
  have h1wz_eq : 1 - w * z = ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) / (1 + w * ζ) := by
    have hz_def : z = (ζ + star w) / (1 + w * ζ) := by
      simp [z, discMoebius_apply, sub_neg_eq_add]
    rw [hz_def, mul_div_assoc', one_sub_div h1wz_ne]
    congr 1
    have hws : w * star w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.conj_mul']
      norm_cast
    rw [Complex.ofReal_sub, Complex.ofReal_one, ← hws]
    ring
  have hcpow_div : (1 - w * z) ^ ((2 * α / p : ℝ) : ℂ) =
      (((1 - ‖w‖ ^ 2 : ℝ) : ℂ) ^ ((2 * α / p : ℝ) : ℂ)) /
        (1 + w * ζ) ^ ((2 * α / p : ℝ) : ℂ) := by
    have h1wz_sub_ne : 1 - w * z ≠ 0 := by
      have hlt : ‖w * z‖ < 1 := by
        rw [norm_mul]
        exact (mul_le_of_le_one_right (_root_.norm_nonneg w)
          (mem_ball_zero_iff.mp hz).le).trans_lt hw
      intro h0
      have heq : w * z = 1 := (sub_eq_zero.mp h0).symm
      rw [heq, norm_one] at hlt; exact lt_irrefl 1 hlt
    have hre1_pos : 0 < (1 - w * z).re := by
      have hlt : ‖w * z‖ < 1 := by
        rw [norm_mul]
        exact (mul_le_of_le_one_right (_root_.norm_nonneg w)
          (mem_ball_zero_iff.mp hz).le).trans_lt hw
      have hre : |(w * z).re| < 1 := (Complex.abs_re_le_norm _).trans_lt hlt
      simp only [Complex.sub_re, Complex.one_re]; linarith [(abs_lt.mp hre).2]
    have hre2_pos : 0 < (1 + w * ζ).re := by
      have hlt : ‖w * ζ‖ < 1 := by
        rw [norm_mul]
        exact (mul_le_of_le_one_right (_root_.norm_nonneg w)
          (mem_ball_zero_iff.mp hζ).le).trans_lt hw
      have hre : |(w * ζ).re| < 1 := (Complex.abs_re_le_norm _).trans_lt hlt
      simp only [Complex.add_re, Complex.one_re]; linarith [(abs_lt.mp hre).1]
    have harg1 : (1 - w * z).arg ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre1_pos))
    have harg2 : (1 + w * ζ).arg ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre2_pos))
    have hmul_eq : (1 - w * z) * (1 + w * ζ) = ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) := by
      rw [h1wz_eq, div_mul_cancel₀ _ h1wz_ne]
    have hlog : Complex.log ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) =
        Complex.log (1 - w * z) + Complex.log (1 + w * ζ) := by
      rw [← hmul_eq]
      exact (Complex.log_mul_eq_add_log_iff h1wz_sub_ne h1wz_ne).mpr
        ⟨by linarith [harg1.1, harg2.1], by linarith [harg1.2, harg2.2]⟩
    have hcpow_mul : (((1 - ‖w‖ ^ 2 : ℝ) : ℂ) ^ ((2 * α / p : ℝ) : ℂ)) =
        (1 - w * z) ^ ((2 * α / p : ℝ) : ℂ) * (1 + w * ζ) ^ ((2 * α / p : ℝ) : ℂ) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr h1w_pos.ne'),
        Complex.cpow_def_of_ne_zero h1wz_sub_ne, Complex.cpow_def_of_ne_zero h1wz_ne,
        hlog, add_mul, Complex.exp_add]
    have hne : (1 + w * ζ) ^ ((2 * α / p : ℝ) : ℂ) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero h1wz_ne]; exact Complex.exp_ne_zero _
    rw [hcpow_mul, mul_div_cancel_right₀ _ hne]
  have h1w_rpow_ne : (((1 - ‖w‖ ^ 2 : ℝ) ^ (α / p) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos h1w_pos _).ne'
  have h1wz_cpow_ne : (1 + w * ζ) ^ ((2 * α / p : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero h1wz_ne]; exact Complex.exp_ne_zero _
  have h1w_cpow_eq : (((1 - ‖w‖ ^ 2 : ℝ) : ℂ) ^ ((2 * α / p : ℝ) : ℂ)) =
      (((1 - ‖w‖ ^ 2 : ℝ) ^ (α / p) : ℝ) : ℂ) * (((1 - ‖w‖ ^ 2 : ℝ) ^ (α / p) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_cpow h1w_pos.le, ← Complex.ofReal_mul, ← Real.rpow_add h1w_pos]
    congr 2; ring
  have hfz : f ζ = g 0 * (((1 - ‖w‖ ^ 2 : ℝ) ^ (α / p) : ℝ) : ℂ) /
      (1 + w * ζ) ^ ((2 * α / p : ℝ) : ℂ) := by
    rw [hcpow_div, h1w_cpow_eq] at hgz
    have hmul := congrArg (· * ((((1 - ‖w‖ ^ 2 : ℝ) ^ (α / p) : ℝ) : ℂ) *
      (((1 - ‖w‖ ^ 2 : ℝ) ^ (α / p) : ℝ) : ℂ) / (1 + w * ζ) ^ ((2 * α / p : ℝ) : ℂ))) hgz
    rw [div_mul_cancel₀ _ (div_ne_zero (mul_ne_zero h1w_rpow_ne h1w_rpow_ne) h1wz_cpow_ne)] at hmul
    apply mul_right_cancel₀ h1w_rpow_ne
    calc f ζ * (((1 - ‖w‖ ^ 2 : ℝ) ^ (α / p) : ℝ) : ℂ)
        = g 0 * ((((1 - ‖w‖ ^ 2 : ℝ) ^ (α / p) : ℝ) : ℂ) *
            (((1 - ‖w‖ ^ 2 : ℝ) ^ (α / p) : ℝ) : ℂ) /
            (1 + w * ζ) ^ ((2 * α / p : ℝ) : ℂ)) := hmul
      _ = g 0 * (((1 - ‖w‖ ^ 2 : ℝ) ^ (α / p) : ℝ) : ℂ) /
            (1 + w * ζ) ^ ((2 * α / p : ℝ) : ℂ) * (((1 - ‖w‖ ^ 2 : ℝ) ^ (α / p) : ℝ) : ℂ) := by
          ring
  rw [hfz, WeightedBergman.smul_apply, WeightedBergman.reproKernel_apply_of_mem p α hp w' hw' hζ]
  simp only [w', norm_neg, neg_mul, sub_neg_eq_add]
  ring

/-- **Remark 4.3 (`main.tex:414-416`)**:
when `G` is strictly convex on `Set.Ici 0` with `Tendsto G (𝓝[>] 0) (𝓝 0)`, equality holds in
Theorem 1.2 for `f : WeightedBergman p α` with `‖f‖ = 1` if and only if `f` is a unimodular
scalar multiple of a normalized reproducing kernel `WeightedBergman.reproKernel`. -/
theorem bergman_functional_eq_iff_reproKernel_of_strictConvex {p α : ℝ} {G : ℝ → ℝ} (hp : 0 < p)
    (hα : 1 < α) (hG : StrictConvexOn ℝ (Ici (0 : ℝ)) G) (hG0 : Tendsto G (𝓝[>] 0) (𝓝 0))
    {f : WeightedBergman p α} (hf : ‖f‖ = 1)
    (hG_f : Integrable (fun z ↦ G (superlevelWeight f p α z)) hypMeasure)
    (hG_1 : Integrable (fun z ↦ G (superlevelWeight (WeightedBergman.constOne p α) p α z))
      hypMeasure) :
    ∫ z, G (superlevelWeight f p α z) ∂hypMeasure =
        ∫ z, G (superlevelWeight (WeightedBergman.constOne p α) p α z) ∂hypMeasure ↔
      ∃ (c : ℂ) (w : ℂ) (hw : ‖w‖ < 1),
        ‖c‖ = 1 ∧ f = c • WeightedBergman.reproKernel p α hp w hw := by
  have : Fact (0 < p) := ⟨hp⟩
  constructor
  · intro heq
    have hα0 : 0 < α := zero_lt_one.trans hα
    have hα1 : 0 < α - 1 := sub_pos.mpr hα
    have hq : 0 < α / (α - 1) := div_pos hα0 hα1
    have hinvq : 0 < (α - 1) / α := div_pos hα1 hα0
    have hf_ne : f ≠ 0 := by
      intro h0; rw [h0, WeightedBergman.norm_zero] at hf; exact zero_ne_one hf
    set t₀ := sSup (superlevelWeight f p α '' ball (0 : ℂ) 1)
    set x₀ := t₀ ^ ((α - 1) / α)
    have ht₀_pos : 0 < t₀ := sSup_superlevelWeight_pos hp hα hf_ne
    have ht₀_le : t₀ ≤ 1 := sSup_superlevelWeight_le_one hp hα hf
    have hx₀_pos : 0 < x₀ := Real.rpow_pos_of_pos ht₀_pos _
    have hx₀_le : x₀ ≤ 1 := Real.rpow_le_one ht₀_pos.le ht₀_le hinvq.le
    have hx₀_eq_one : x₀ = 1 := by
      by_contra hne
      have hx₀_lt : x₀ < 1 := lt_of_le_of_ne hx₀_le hne
      let s : ℝ → ℝ := fun x ↦ convexRightDeriv G (x ^ (α / (α - 1)))
      have hs_int := intervalIntegrable_convex_s_of_constOne hp hα hG.convexOn hG0 hG_1
      have hs_smono : StrictMonoOn s (Ioc (0 : ℝ) 1) := fun x hx y hy hxy ↦
        strictMonoOn_convexRightDeriv hG (Real.rpow_pos_of_pos hx.1 _)
          (Real.rpow_pos_of_pos hy.1 _) (Real.rpow_lt_rpow hx.1.le hxy hq)
      have hlt := bergmanMaxProfile_lt_one_of_strictMonoOn_Ioc hα ⟨hx₀_pos, hx₀_lt⟩ hs_int hs_smono
      have hbd := bergman_functional_integral_le_maxProfile hp hα hG.convexOn hG0 hf hG_f hG_1
      have h1 := (bergman_integral_constOne_eq_maxProfile hp hα hs_int
        (fun t ht ↦ (convex_integral_rightDeriv_eq hG.convexOn hG0 ht.1).2)).2
      have hstrict :
          ∫ z, G (superlevelWeight f p α z) ∂hypMeasure <
            ∫ z, G (superlevelWeight (WeightedBergman.constOne p α) p α z) ∂hypMeasure := by
        calc ∫ z, G (superlevelWeight f p α z) ∂hypMeasure
            ≤ (α / (α - 1)) * bergmanMaxProfile α s x₀ := hbd.1
          _ < (α / (α - 1)) * bergmanMaxProfile α s 1 := mul_lt_mul_of_pos_left hlt hq
          _ = ∫ z, G (superlevelWeight (WeightedBergman.constOne p α) p α z) ∂hypMeasure := h1.symm
      exact hstrict.ne heq
    have ht₀_eq_one : t₀ = 1 := by
      have hpow : x₀ ^ (α / (α - 1)) = t₀ := by
        rw [← Real.rpow_mul ht₀_pos.le,
          show (α - 1) / α * (α / (α - 1)) = 1 by field_simp [hα0.ne', hα1.ne'], Real.rpow_one]
      rw [← hpow, hx₀_eq_one, Real.one_rpow]
    obtain ⟨z₀, hz₀, hz₀_max⟩ := exists_isMaxOn_superlevelWeight_of_decay hp.le hα0.le
      f.differentiableOn (WeightedBergman.tendsto_weightedBergman_weight_zero hp hα f) ht₀_pos
    have hval1 : superlevelWeight f p α z₀ = 1 := by
      rw [← ht₀_eq_one]
      refine le_antisymm ?_ ?_
      · have hbdd := bddAbove_superlevelWeight_of_decay hp.le hα0.le f.differentiableOn
          (WeightedBergman.tendsto_weightedBergman_weight_zero hp hα f)
        exact le_csSup hbdd ⟨z₀, hz₀, rfl⟩
      · refine csSup_le ⟨superlevelWeight f p α z₀, z₀, hz₀, rfl⟩ ?_
        rintro _ ⟨z, hz, rfl⟩
        exact hz₀_max.1 hz
    exact eq_smul_reproKernel_of_point_norm_eq hp hα hf hz₀ hval1
  · rintro ⟨c, w, hw, hc, rfl⟩
    exact bergman_integral_eq_reproKernel hp G w hw hc

end Uniqueness

/-! ### 6. Bergman-to-Bergman Contractivity (`main.tex:239-243`) -/

section BergmanContractivity

private lemma superlevelWeight_rpow_eq {p q α β : ℝ} (hp : 0 < p) (hα : 1 < α)
    (hrel : p / α = q / β) (f : WeightedBergman p α) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (superlevelWeight f p α z) ^ (q / p) = superlevelWeight f q β z := by
  have h1z : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [_root_.norm_nonneg z, mem_ball_zero_iff.mp hz]
  have hα0 : α ≠ 0 := (zero_lt_one.trans hα).ne'
  have hβ_eq : α * (q / p) = β := by
    have hqβ : β ≠ 0 := by
      intro h0; rw [h0, div_zero] at hrel
      exact (div_pos hp (zero_lt_one.trans hα)).ne' hrel
    field_simp [hp.ne', hα0, hqβ] at hrel ⊢; linarith
  rw [superlevelWeight_def, superlevelWeight_def,
    Real.mul_rpow (Real.rpow_nonneg (_root_.norm_nonneg _) _) (Real.rpow_nonneg h1z _),
    ← Real.rpow_mul (_root_.norm_nonneg _), ← Real.rpow_mul h1z,
    mul_div_cancel₀ q hp.ne', hβ_eq]

/-- Integrability of `‖f z‖ ^ q` against `weightedBergmanMeasure β` for `f : WeightedBergman p α`
under the contractive scaling `0 < p < q`, `1 < α < β`, and `p / α = q / β`. -/
lemma integrable_norm_rpow_bergman_of_contractive {p q α β : ℝ} (hp : 0 < p) (hpq : p < q)
    (hα : 1 < α) (hαβ : α < β) (hrel : p / α = q / β) (f : WeightedBergman p α) :
    Integrable (fun z ↦ ‖f z‖ ^ q) (weightedBergmanMeasure β) := by
  have : Fact (0 < p) := ⟨hp⟩
  have hq : 0 < q := hp.trans hpq
  have hβ : 1 < β := hα.trans hαβ
  have hβ1 : 0 < β - 1 := sub_pos.mpr hβ
  have hs1 : 1 < q / p := (one_lt_div hp).mpr hpq
  by_cases hf0 : f = 0
  · subst hf0; simp [Real.zero_rpow hq.ne']
  · have hfn_pos : 0 < ‖f‖ :=
      lt_of_le_of_ne (WeightedBergman.norm_nonneg f)
        (Ne.symm (mt (WeightedBergman.norm_eq_zero_iff hp hα f).mp hf0))
    let f₁ : WeightedBergman p α := ((‖f‖ : ℂ)⁻¹) • f
    have hf₁_norm : ‖f₁‖ = 1 := by
      rw [WeightedBergman.norm_smul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hfn_pos.le, inv_mul_cancel₀ hfn_pos.ne']
    have hG_conv : ConvexOn ℝ (Ici (0 : ℝ)) (fun t : ℝ ↦ t ^ (q / p)) :=
      convexOn_rpow hs1.le
    have hG_mono : MonotoneOn (fun t : ℝ ↦ t ^ (q / p)) (Ici (0 : ℝ)) := fun x hx y _ hxy ↦
      Real.rpow_le_rpow hx hxy (zero_lt_one.trans hs1).le
    have hG0 : Tendsto (fun t : ℝ ↦ t ^ (q / p)) (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun t : ℝ ↦ t ^ (q / p)) 0 :=
        continuousAt_id.rpow_const (Or.inr (zero_lt_one.trans hs1).le)
      simpa [Real.zero_rpow (zero_lt_one.trans hs1).ne'] using
        hc.tendsto.mono_left nhdsWithin_le_nhds
    have hint_hyp : Integrable (fun z ↦ (superlevelWeight f₁ p α z) ^ (q / p)) hypMeasure :=
      integrable_comp_superlevelWeight_of_convex_monotone hp hα hG_conv hG_mono hG0 hf₁_norm
    have hw_meas :
        Measurable (fun z : ℂ ↦ ENNReal.ofReal ((β - 1) * (1 - ‖z‖ ^ 2) ^ β)) := by fun_prop
    rw [weightedBergmanMeasure_def,
      integrable_withDensity_iff_integrable_smul' hw_meas
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have hcongr :
        (fun z ↦ ((β - 1) * ‖f‖ ^ q) * (superlevelWeight f₁ p α z) ^ (q / p)) =ᵐ[hypMeasure]
        fun z ↦ (ENNReal.ofReal ((β - 1) * (1 - ‖z‖ ^ 2) ^ β)).toReal • ‖f z‖ ^ q := by
      filter_upwards [ae_mem_ball_hypMeasure] with z hz
      have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [_root_.norm_nonneg z, mem_ball_zero_iff.mp hz]
      rw [superlevelWeight_rpow_eq hp hα hrel f₁ hz, superlevelWeight_def,
        ENNReal.toReal_ofReal (mul_nonneg hβ1.le (Real.rpow_nonneg h1z.le _)), smul_eq_mul]
      have hnorm_f₁ : ‖f₁ z‖ ^ q = (‖f‖ ^ q)⁻¹ * ‖f z‖ ^ q := by
        rw [WeightedBergman.smul_apply, norm_mul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg hfn_pos.le, Real.mul_rpow (inv_nonneg.mpr hfn_pos.le)
            (_root_.norm_nonneg _), Real.inv_rpow hfn_pos.le]
      rw [hnorm_f₁]
      have hfq_ne : ‖f‖ ^ q ≠ 0 := (Real.rpow_pos_of_pos hfn_pos q).ne'
      field_simp [hfq_ne]
    exact (hint_hyp.const_mul ((β - 1) * ‖f‖ ^ q)).congr hcongr

/-- **Canonical Bergman-to-Bergman inclusion (`main.tex:239-243`)**:
for `0 < p < q`, `1 < α < β` with `p / α = q / β`, every `f : WeightedBergman p α` belongs to
`WeightedBergman q β` with the same values on `ball 0 1`. -/
@[expose] def bergmanToWeightedBergman {p q α β : ℝ} (hp : 0 < p) (hpq : p < q) (hα : 1 < α)
    (hαβ : α < β) (hrel : p / α = q / β) (f : WeightedBergman p α) : WeightedBergman q β :=
  WeightedBergman.mkOfDifferentiableOn q β f f.differentiableOn
    (integrable_norm_rpow_bergman_of_contractive hp hpq hα hαβ hrel f)

theorem bergmanToWeightedBergman_def {p q α β : ℝ} (hp : 0 < p) (hpq : p < q) (hα : 1 < α)
    (hαβ : α < β) (hrel : p / α = q / β) (f : WeightedBergman p α) (z : ℂ) :
    bergmanToWeightedBergman hp hpq hα hαβ hrel f z = (ball (0 : ℂ) 1).indicator f z :=
  rfl

@[simp, grind =]
theorem bergmanToWeightedBergman_apply {p q α β : ℝ} (hp : 0 < p) (hpq : p < q) (hα : 1 < α)
    (hαβ : α < β) (hrel : p / α = q / β) (f : WeightedBergman p α) (z : ℂ) :
    bergmanToWeightedBergman hp hpq hα hαβ hrel f z = f z := by
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · exact WeightedBergman.mkOfDifferentiableOn_apply_of_mem q β _ _ _ hz
  · rw [bergmanToWeightedBergman,
      WeightedBergman.mkOfDifferentiableOn_apply_of_notMem q β _ _ _ hz, f.apply_of_notMem hz]

/-- **Bergman-to-Bergman contractivity (`main.tex:239-243`, Bergman half)**:
`‖bergmanToWeightedBergman hp hpq hα hαβ hrel f‖ ≤ ‖f‖` for all `0 < p < q`, `1 < α < β` with
`p / α = q / β`. -/
theorem norm_bergmanToWeightedBergman_le {p q α β : ℝ} (hp : 0 < p) (hpq : p < q) (hα : 1 < α)
    (hαβ : α < β) (hrel : p / α = q / β) (f : WeightedBergman p α) :
    ‖bergmanToWeightedBergman hp hpq hα hαβ hrel f‖ ≤ ‖f‖ := by
  have : Fact (0 < p) := ⟨hp⟩
  have hq : 0 < q := hp.trans hpq
  have : Fact (0 < q) := ⟨hq⟩
  have hβ : 1 < β := hα.trans hαβ
  have hβ1 : 0 < β - 1 := sub_pos.mpr hβ
  have hs1 : 1 < q / p := (one_lt_div hp).mpr hpq
  by_cases hf0 : f = 0
  · subst hf0
    have h0 : bergmanToWeightedBergman hp hpq hα hαβ hrel 0 = 0 :=
      WeightedBergman.ext fun z _ ↦ by simp
    rw [h0, WeightedBergman.norm_zero, WeightedBergman.norm_zero]
  · have hfn_pos : 0 < ‖f‖ :=
      lt_of_le_of_ne (WeightedBergman.norm_nonneg f)
        (Ne.symm (mt (WeightedBergman.norm_eq_zero_iff hp hα f).mp hf0))
    let f₁ : WeightedBergman p α := ((‖f‖ : ℂ)⁻¹) • f
    have hf₁_norm : ‖f₁‖ = 1 := by
      rw [WeightedBergman.norm_smul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hfn_pos.le, inv_mul_cancel₀ hfn_pos.ne']
    have hG_conv : ConvexOn ℝ (Ici (0 : ℝ)) (fun t : ℝ ↦ t ^ (q / p)) := convexOn_rpow hs1.le
    have hG_mono : MonotoneOn (fun t : ℝ ↦ t ^ (q / p)) (Ici (0 : ℝ)) := fun x hx y _ hxy ↦
      Real.rpow_le_rpow hx hxy (zero_lt_one.trans hs1).le
    have hG0 : Tendsto (fun t : ℝ ↦ t ^ (q / p)) (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun t : ℝ ↦ t ^ (q / p)) 0 :=
        continuousAt_id.rpow_const (Or.inr (zero_lt_one.trans hs1).le)
      simpa [Real.zero_rpow (zero_lt_one.trans hs1).ne'] using
        hc.tendsto.mono_left nhdsWithin_le_nhds
    have hineq := bergman_functional_integral_le_of_monotone hp hα hG_conv hG_mono hG0 hf₁_norm
    have hlhs : ∫ z, (superlevelWeight f₁ p α z) ^ (q / p) ∂hypMeasure =
        ‖bergmanToWeightedBergman hp hpq hα hαβ hrel f₁‖ ^ q / (β - 1) := by
      rw [← integral_superlevelWeight hq hβ (bergmanToWeightedBergman hp hpq hα hαβ hrel f₁)]
      refine integral_congr_ae (ae_mem_ball_hypMeasure.mono fun z hz ↦ ?_)
      dsimp only
      rw [superlevelWeight_rpow_eq hp hα hrel f₁ hz]
      simp [superlevelWeight_def]
    have hrhs : ∫ z, (superlevelWeight (WeightedBergman.constOne p α) p α z) ^ (q / p)
        ∂hypMeasure = 1 / (β - 1) := by
      have h1 := integral_superlevelWeight hq hβ (WeightedBergman.constOne q β)
      rw [WeightedBergman.norm_constOne hq hβ, Real.one_rpow] at h1
      rw [← h1]
      refine integral_congr_ae (ae_mem_ball_hypMeasure.mono fun z hz ↦ ?_)
      dsimp only
      rw [superlevelWeight_rpow_eq hp hα hrel (WeightedBergman.constOne p α) hz]
      simp [superlevelWeight_def, WeightedBergman.constOne_apply_of_mem _ _ hz]
    rw [hlhs, hrhs] at hineq
    have hle1 : ‖bergmanToWeightedBergman hp hpq hα hαβ hrel f₁‖ ^ q ≤ 1 := by
      exact (div_le_div_iff_of_pos_right hβ1).mp hineq
    have hle1' : ‖bergmanToWeightedBergman hp hpq hα hαβ hrel f₁‖ ≤ 1 := by
      have h := Real.rpow_le_rpow (Real.rpow_nonneg (WeightedBergman.norm_nonneg _) _) hle1
        (inv_pos.mpr hq).le
      rwa [← Real.rpow_mul (WeightedBergman.norm_nonneg _), mul_inv_cancel₀ hq.ne',
        Real.rpow_one, Real.one_rpow] at h
    have hscale : bergmanToWeightedBergman hp hpq hα hαβ hrel f₁ =
        ((‖f‖ : ℂ)⁻¹) • bergmanToWeightedBergman hp hpq hα hαβ hrel f :=
      WeightedBergman.ext fun z _ ↦ by simp [f₁]
    rw [hscale, WeightedBergman.norm_smul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hfn_pos.le, inv_mul_le_iff₀ hfn_pos, mul_one] at hle1'
    exact hle1'

/-- Equality in Bergman-to-Bergman contractivity for all scalar multiples `c • constOne p α`. -/
theorem norm_bergmanToWeightedBergman_constOne_smul {p q α β : ℝ} (hp : 0 < p) (hpq : p < q)
    (hα : 1 < α) (hαβ : α < β) (hrel : p / α = q / β) (c : ℂ) :
    ‖bergmanToWeightedBergman hp hpq hα hαβ hrel (c • WeightedBergman.constOne p α)‖ =
      ‖c • WeightedBergman.constOne p α‖ := by
  have : Fact (0 < p) := ⟨hp⟩
  have : Fact (0 < q) := ⟨hp.trans hpq⟩
  have heq : bergmanToWeightedBergman hp hpq hα hαβ hrel (c • WeightedBergman.constOne p α) =
      c • WeightedBergman.constOne q β :=
    WeightedBergman.ext fun z hz ↦ by simp [WeightedBergman.constOne_apply_of_mem _ _ hz]
  rw [heq, WeightedBergman.norm_smul, WeightedBergman.norm_smul,
    WeightedBergman.norm_constOne (hp.trans hpq) (hα.trans hαβ),
    WeightedBergman.norm_constOne hp hα]

/-- Equality in Bergman-to-Bergman contractivity for all scalar multiples of reproducing kernels. -/
theorem norm_bergmanToWeightedBergman_reproKernel {p q α β : ℝ} (hp : 0 < p) (hpq : p < q)
    (hα : 1 < α) (hαβ : α < β) (hrel : p / α = q / β) (c w : ℂ) (hw : ‖w‖ < 1) :
    ‖bergmanToWeightedBergman hp hpq hα hαβ hrel
        (c • WeightedBergman.reproKernel p α hp w hw)‖ =
      ‖c • WeightedBergman.reproKernel p α hp w hw‖ := by
  have : Fact (0 < p) := ⟨hp⟩
  have hq : 0 < q := hp.trans hpq
  have : Fact (0 < q) := ⟨hq⟩
  have hβ : 1 < β := hα.trans hαβ
  have hrat : α / p = β / q := by
    have := congrArg (·⁻¹) hrel; simpa [inv_div] using this
  have heq : bergmanToWeightedBergman hp hpq hα hαβ hrel
      (c • WeightedBergman.reproKernel p α hp w hw) =
      c • WeightedBergman.reproKernel q β hq w hw :=
    WeightedBergman.ext fun z hz ↦ by
      simp only [bergmanToWeightedBergman_apply, WeightedBergman.smul_apply,
        WeightedBergman.reproKernel_apply_of_mem _ _ _ w hw hz]
      rw [hrat, show 2 * α / p = 2 * (α / p) by ring, show 2 * β / q = 2 * (β / q) by ring, hrat]
  rw [heq, WeightedBergman.norm_smul, WeightedBergman.norm_smul,
    WeightedBergman.norm_reproKernel hq hβ w hw, WeightedBergman.norm_reproKernel hp hα w hw]

end BergmanContractivity

/-! ### 7. Canonical `Complex.DiskWeightedBergmanSpace` Bridge -/

section DiskWeightedBergmanBridge

/-- Measure bridge between `weightedBergmanMeasure α` and `Complex.weightedDiskAreaMeasure (α - 2)`
for `1 < α`. -/
theorem weightedBergmanMeasure_eq_smul_weightedDiskAreaMeasure {α : ℝ} (hα : 1 < α) :
    weightedBergmanMeasure α =
      ENNReal.ofReal (α - 1) • Complex.weightedDiskAreaMeasure (α - 2) := by
  have hα1 : 0 ≤ α - 1 := (sub_pos.mpr hα).le
  ext s hs
  rw [weightedBergmanMeasure_eq_withDensity_diskAreaMeasure α, smul_apply, smul_eq_mul,
    Complex.weightedDiskAreaMeasure_def (α - 2), withDensity_apply _ hs, withDensity_apply _ hs,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun hs fun z _ ↦ ?_
  rw [ENNReal.ofReal_mul hα1]

/-- Canonical map from `Complex.DiskWeightedBergmanSpace p (α - 2)` into `WeightedBergman p α`
for `1 ≤ p` and `1 < α`. -/
@[expose] def ofDiskWeightedBergmanSpace (p α : ℝ) [Fact (1 ≤ p)] (hα : 1 < α)
    (f : Complex.DiskWeightedBergmanSpace p (α - 2)) : WeightedBergman p α :=
  WeightedBergman.mkOfDifferentiableOn p α f f.differentiableOn (by
    rw [weightedBergmanMeasure_eq_smul_weightedDiskAreaMeasure hα]
    exact f.integrable_norm_rpow.smul_measure ENNReal.ofReal_ne_top)

theorem ofDiskWeightedBergmanSpace_def (p α : ℝ) [Fact (1 ≤ p)] (hα : 1 < α)
    (f : Complex.DiskWeightedBergmanSpace p (α - 2)) (z : ℂ) :
    ofDiskWeightedBergmanSpace p α hα f z = (ball (0 : ℂ) 1).indicator f z :=
  rfl

@[simp, grind =]
theorem ofDiskWeightedBergmanSpace_apply (p α : ℝ) [Fact (1 ≤ p)] (hα : 1 < α)
    (f : Complex.DiskWeightedBergmanSpace p (α - 2)) (z : ℂ) :
    ofDiskWeightedBergmanSpace p α hα f z = f z := by
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · exact WeightedBergman.mkOfDifferentiableOn_apply_of_mem p α _ _ _ hz
  · rw [ofDiskWeightedBergmanSpace,
    WeightedBergman.mkOfDifferentiableOn_apply_of_notMem p α _ _ _ hz,
      f.eq_zero_of_notMem hz]

/-- Norm scaling identity:
`‖ofDiskWeightedBergmanSpace p α hα f‖ = (α - 1) ^ (1 / p) * ‖f‖`. -/
theorem norm_ofDiskWeightedBergmanSpace (p α : ℝ) [Fact (1 ≤ p)] (hα : 1 < α)
    (f : Complex.DiskWeightedBergmanSpace p (α - 2)) :
    ‖ofDiskWeightedBergmanSpace p α hα f‖ = (α - 1) ^ (1 / p) * ‖f‖ := by
  have hp1 : (1 : ℝ) ≤ p := Fact.out
  have hp : 0 < p := zero_lt_one.trans_le hp1
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hpow : ‖ofDiskWeightedBergmanSpace p α hα f‖ ^ p = ((α - 1) ^ (1 / p) * ‖f‖) ^ p := by
    rw [WeightedBergman.norm_rpow_eq_integral hp,
      weightedBergmanMeasure_eq_smul_weightedDiskAreaMeasure hα, integral_smul_measure,
      ENNReal.toReal_ofReal hα1.le, smul_eq_mul]
    simp_rw [ofDiskWeightedBergmanSpace_apply]
    rw [← f.norm_rpow_eq_integral,
      Real.mul_rpow (Real.rpow_nonneg hα1.le _) (_root_.norm_nonneg f),
      ← Real.rpow_mul hα1.le, one_div_mul_cancel hp.ne', Real.rpow_one]
  exact Real.rpow_left_injOn hp.ne' (WeightedBergman.norm_nonneg _)
    (mul_nonneg (Real.rpow_nonneg hα1.le _) (_root_.norm_nonneg f)) hpow

/-- Canonical inverse map from `WeightedBergman p α` into `DiskWeightedBergmanSpace p (α - 2)`
for `1 ≤ p` and `1 < α`. -/
@[expose] def toDiskWeightedBergmanSpace (p α : ℝ) [Fact (1 ≤ p)] (hα : 1 < α)
    (f : WeightedBergman p α) : Complex.DiskWeightedBergmanSpace p (α - 2) :=
  Complex.DiskWeightedBergmanSpace.mkOfDifferentiableOn p (α - 2) f f.differentiableOn (by
    have hp1 : (1 : ℝ) ≤ p := Fact.out
    have hp : 0 < p := zero_lt_one.trans_le hp1
    have hα1 : 0 < α - 1 := sub_pos.mpr hα
    have hint_w : Integrable (fun z ↦ ‖f z‖ ^ p) (Complex.weightedDiskAreaMeasure (α - 2)) := by
      have hf_int := f.integrable_norm_rpow
      rw [weightedBergmanMeasure_eq_smul_weightedDiskAreaMeasure hα] at hf_int
      have hsmul := hf_int.smul_measure (c := (ENNReal.ofReal (α - 1))⁻¹) (by
        rw [ENNReal.inv_ne_top]; exact (ENNReal.ofReal_pos.mpr hα1).ne')
      rwa [smul_smul, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hα1).ne' ENNReal.ofReal_ne_top,
        one_smul] at hsmul
    have haesm : AEStronglyMeasurable f (Complex.weightedDiskAreaMeasure (α - 2)) :=
      Complex.aestronglyMeasurable_weightedDiskAreaMeasure_of_continuousOn f.continuousOn
    have hlt_top : eLpNorm f (ENNReal.ofReal p) (Complex.weightedDiskAreaMeasure (α - 2)) < ⊤ := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal
          (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top haesm,
        ENNReal.toReal_ofReal hp.le]
      refine ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hp.le) ?_
      have hlt := hint_w.hasFiniteIntegral
      rw [hasFiniteIntegral_iff_ofReal
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (_root_.norm_nonneg _) _)] at hlt
      convert hlt.ne using 2
      ext z
      rw [← ENNReal.ofReal_rpow_of_nonneg (_root_.norm_nonneg _) hp.le, ofReal_norm]
    exact hlt_top)

theorem toDiskWeightedBergmanSpace_def (p α : ℝ) [Fact (1 ≤ p)] (hα : 1 < α)
    (f : WeightedBergman p α) (z : ℂ) :
    toDiskWeightedBergmanSpace p α hα f z = (ball (0 : ℂ) 1).indicator f z :=
  rfl

@[simp, grind =]
theorem toDiskWeightedBergmanSpace_apply (p α : ℝ) [Fact (1 ≤ p)] (hα : 1 < α)
    (f : WeightedBergman p α) (z : ℂ) :
    toDiskWeightedBergmanSpace p α hα f z = f z := by
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · exact Complex.DiskWeightedBergmanSpace.mkOfDifferentiableOn_apply_of_mem p (α - 2) _ _ _ hz
  · rw [toDiskWeightedBergmanSpace,
      Complex.DiskWeightedBergmanSpace.mkOfDifferentiableOn_apply_of_notMem p (α - 2) _ _ _ hz,
      f.apply_of_notMem hz]

@[simp, grind =]
theorem ofDiskWeightedBergmanSpace_toDiskWeightedBergmanSpace (p α : ℝ) [Fact (1 ≤ p)] (hα : 1 < α)
    (f : WeightedBergman p α) :
    ofDiskWeightedBergmanSpace p α hα (toDiskWeightedBergmanSpace p α hα f) = f :=
  WeightedBergman.ext fun z _ ↦ by simp

@[simp, grind =]
theorem toDiskWeightedBergmanSpace_ofDiskWeightedBergmanSpace (p α : ℝ) [Fact (1 ≤ p)] (hα : 1 < α)
    (f : Complex.DiskWeightedBergmanSpace p (α - 2)) :
    toDiskWeightedBergmanSpace p α hα (ofDiskWeightedBergmanSpace p α hα f) = f :=
  Complex.DiskWeightedBergmanSpace.ext fun z _ ↦ by simp

/-- Norm scaling identity for `toDiskWeightedBergmanSpace`:
`‖f‖ = (α - 1) ^ (1 / p) * ‖toDiskWeightedBergmanSpace p α hα f‖`. -/
theorem norm_toDiskWeightedBergmanSpace (p α : ℝ) [Fact (1 ≤ p)] (hα : 1 < α)
    (f : WeightedBergman p α) :
    ‖f‖ = (α - 1) ^ (1 / p) * ‖toDiskWeightedBergmanSpace p α hα f‖ := by
  have h := norm_ofDiskWeightedBergmanSpace p α hα (toDiskWeightedBergmanSpace p α hα f)
  rwa [ofDiskWeightedBergmanSpace_toDiskWeightedBergmanSpace] at h

end DiskWeightedBergmanBridge

end Papers.arxiv_2203_12349

end
