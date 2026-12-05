module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre-Emmanuel Jabin and Benoît Perthame,
   "Collective motion driven by nutrient consumption", arXiv:2209.00100 (staged 2022-08-31),
   https://arxiv.org/abs/2209.00100. Original paper copyright (c) 2022 the authors, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_00100.HopfColeBounds

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Space-Time $L^p$ Estimates for $\partial_t \varphi_\varepsilon$

Uniform-in-$\varepsilon$ local $L^p((0, T) \times (-R, R))$ estimates ($1 \le p \le 2$) and
fixed-$\varepsilon$ local $L^p$ integrability and bounds ($1 \le p < \infty$) for
`\eqref{bd:dxphi}` (`arXiv:2209.00100`, Section 3; see `HopfColeDerivTCounterexamples.lean` for
the Case-1 counterexamples for global $L^p$ and uniform local $p \ge 3$).

## Main declarations

- `IsSmoothHopfColeSol.fullHopfCole_deriv_t_l2_bound`,
  `IsDiffSol.fullHopfCole_deriv_t_l2_bound_of_initAssump`: uniform-in-$\varepsilon$ local $L^2$
  bound on $\partial_t \varphi_\varepsilon$ for $0 < \varepsilon \le 1$.
- `IsSmoothHopfColeSol.fullHopfCole_deriv_t_lp_le_two_bound`,
  `IsDiffSol.fullHopfCole_deriv_t_lp_le_two_bound_of_initAssump`: uniform-in-$\varepsilon$ local
  $L^p$ bound on $\partial_t \varphi_\varepsilon$ for $1 \le p \le 2$.
- `IsSmoothHopfColeSol.fullHopfCole_deriv_t_lp_integrable`,
  `IsDiffSol.fullHopfCole_deriv_t_lp_integrable_of_initAssump`: local $L^p$ integrability for
  all $1 \le p < \infty$ at fixed $\varepsilon$.
- `IsSmoothHopfColeSol.fullHopfCole_deriv_t_lp_bound_of_fixed_eps`,
  `IsDiffSol.fullHopfCole_deriv_t_lp_bound_of_fixed_eps_of_initAssump`: finite local $L^p$ bound
  for all $1 \le p < \infty$ at fixed $\varepsilon$.

## Source correspondence

`NutrientConsume_dim1_29_8.tex` (`arXiv:2209.00100`), Section 3
(`\label{sec:full}`, lines 414--440): `\eqref{bd:dxphi}`, lines 420 and 439.

## Formalization notes

- Line 420 (`\eqref{bd:dxphi}`) states $\|\partial_t \varphi_\varepsilon\|_{L^p_{t,x}} \le C(p)$
  for all $p \in [1, \infty)$ under `\eqref{assumption2}`--`\eqref{assumption1}`. Globally on
  $(0, T) \times \mathbb{R}$ this fails even with a two-sided bound on
  $\varepsilon \partial_{xx}^2 \varphi_\varepsilon^0$, and locally on $(0, T) \times (-R, R)$
  uniform-in-data bounds under `IsFullInitAssump` hold for $1 \le p \le 2$
  (`fullHopfCole_deriv_t_lp_le_two_bound`) while failing for all $p \ge 3$
  (see `HopfColeDerivTCounterexamples.lean`). At fixed $\varepsilon$ and fixed initial data, local
  $L^p((0, T) \times (-R, R))$ integrability holds for every $1 \le p < \infty$
  (`fullHopfCole_deriv_t_lp_bound_of_fixed_eps`).
-/

public section

namespace Papers.arxiv_2209_00100

open Filter Function MeasureTheory Metric Set
open scoped ENNReal Interval NNReal Topology

noncomputable section

/-! ### Elementary power inequalities -/

private lemma rpow_le_one_add_sq {a p : ℝ} (ha : 0 ≤ a) (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    a ^ p ≤ 1 + a ^ 2 := by
  rcases le_total a 1 with ha1 | ha1
  · linarith [Real.rpow_le_one ha ha1 (by linarith : 0 ≤ p), sq_nonneg a]
  · have h1 : a ^ p ≤ a ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le ha1 hp2
    rw [Real.rpow_two] at h1; linarith

private lemma le_one_add_rpow {a p : ℝ} (ha : 0 ≤ a) (hp1 : 1 ≤ p) : a ≤ 1 + a ^ p := by
  rcases le_total a 1 with ha1 | ha1
  · linarith [Real.rpow_nonneg ha p]
  · have h1 : a ≤ a ^ p := by
      conv_lhs => rw [← Real.rpow_one a]
      exact Real.rpow_le_rpow_of_exponent_le ha1 hp1
    linarith

private lemma le_add_rpow_div {a K p : ℝ} (ha : 0 ≤ a) (hK : 0 < K) (hp : 1 ≤ p) :
    a ≤ K + a ^ p / K ^ (p - 1) := by
  rcases le_total a K with hle | hge
  · exact le_add_of_le_of_nonneg hle (div_nonneg (Real.rpow_nonneg ha p) (by positivity))
  · have hKp : 0 < K ^ (p - 1) := Real.rpow_pos_of_pos hK (p - 1)
    have hmul : a * K ^ (p - 1) ≤ a ^ p := by
      rw [show a ^ p = a ^ (p - 1) * a by
        rw [← Real.rpow_add_one (hK.trans_le hge).ne', sub_add_cancel], mul_comm (a ^ (p - 1)) a]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hK.le hge (sub_nonneg.mpr hp)) ha
    linarith [(le_div_iff₀ hKp).mpr hmul]

/-! ### Steklov time averages and uniform local $L^2$ / $L^p$ ($1 \le p \le 2$) bounds -/

private def steklovAvg (f : ℝ → ℝ → ℝ) (h t x : ℝ) : ℝ := h⁻¹ * ∫ r in t..(t + h), f r x

private lemma hasDerivAt_steklovAvg_t {f : ℝ → ℝ → ℝ}
    (hf_cont : ContinuousOn (Function.uncurry f) (Ici 0 ×ˢ univ))
    {h t : ℝ} (hh : 0 < h) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun r ↦ steklovAvg f h r x) (h⁻¹ * (f (t + h) x - f t x)) t := by
  have hf_sl : ContinuousOn (fun s ↦ f s x) (Ici 0) :=
    hf_cont.comp (continuous_id.prodMk continuous_const).continuousOn fun s hs ↦ ⟨hs, mem_univ x⟩
  have hf_int : ∀ b ≥ (0 : ℝ), IntervalIntegrable (fun s ↦ f s x) volume 0 b := fun b hb ↦
    (hf_sl.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hb
  let F : ℝ → ℝ := fun r ↦ ∫ s in (0 : ℝ)..r, f s x
  have hFd : ∀ {r : ℝ}, 0 < r → HasDerivAt F (f r x) r := fun {r} hr ↦
    intervalIntegral.integral_hasDerivAt_right (hf_int r hr.le)
      (AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem
        ((hf_sl.mono (Ioo_subset_Icc_self.trans Icc_subset_Ici_self)).aestronglyMeasurable
          measurableSet_Ioo) (Ioo_mem_nhds hr (lt_add_one r)))
      (hf_sl.continuousAt (Ici_mem_nhds hr))
  have hF2_raw := (hFd (by linarith : 0 < t + h)).comp t ((hasDerivAt_id' t).add_const h)
  have hF2 : HasDerivAt (fun r ↦ F (r + h)) (f (t + h) x) t := by
    rw [mul_one] at hF2_raw
    exact hF2_raw
  have hev : (fun r ↦ steklovAvg f h r x) =ᶠ[𝓝 t] fun r ↦ h⁻¹ * (F (r + h) - F r) :=
    eventually_of_mem (Ioo_mem_nhds (half_lt_self ht) (lt_add_one t)) fun r hr ↦ by
      dsimp only [F, steklovAvg]
      rw [intervalIntegral.integral_interval_sub_left (hf_int (r + h) (by linarith [hr.1]))
        (hf_int r (half_pos ht |>.le.trans hr.1.le))]
  exact ((hF2.sub (hFd ht)).const_mul h⁻¹).congr_of_eventuallyEq hev

private lemma abs_steklovAvg_le {f : ℝ → ℝ → ℝ} {t h x C : ℝ} (hh : 0 < h)
    (hbd : ∀ r ∈ Icc t (t + h), |f r x| ≤ C) : |h⁻¹ * ∫ r in t..(t + h), f r x| ≤ C := by
  have hn := intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := t + h)
    (f := fun r ↦ f r x) (C := C) fun r hr ↦ by
      rw [Set.uIoc_of_le (by linarith : t ≤ t + h)] at hr
      simpa [Real.norm_eq_abs] using hbd r ⟨hr.1.le, hr.2⟩
  rw [Real.norm_eq_abs, show t + h - t = h by ring, abs_of_pos hh] at hn
  rw [abs_mul, abs_of_pos (inv_pos.mpr hh)]
  exact (mul_le_mul_of_nonneg_left hn (inv_nonneg.mpr hh.le)).trans_eq (by field_simp [hh.ne'])

private lemma continuousOn_deriv_x_fullHopfCole {ε μ C₀ : ℝ}
    {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ} (h : IsSmoothHopfColeSol ε μ u₀ v₀ u v)
    (hAssump : IsFullInitAssump ε μ C₀ u₀ v₀) :
    ContinuousOn (Function.uncurry fun t x ↦ deriv (fullHopfCole ε u t) x) (Ici 0 ×ˢ univ) := by
  have hu₀ : ∀ x, 0 < u₀ x := fun x ↦ (hAssump.2.2.2.2.2.1 x).1
  refine (((continuousOn_const (c := ε)).mul h.1.2.2.2.1).div h.1.1.continuousOn_u fun p hp ↦
    (h.1.1.pos_u hAssump.1 hu₀ p.1 hp.1 p.2).ne').congr fun p hp ↦
    (h.1.hasDerivAt_fullHopfCole_x hAssump.1 hu₀ hp.1 p.2).deriv

private lemma continuousOn_deriv_xx_fullHopfCole {ε μ C₀ : ℝ}
    {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ} (h : IsSmoothHopfColeSol ε μ u₀ v₀ u v)
    (hAssump : IsFullInitAssump ε μ C₀ u₀ v₀) :
    ContinuousOn (Function.uncurry fun t x ↦ deriv (deriv (fullHopfCole ε u t)) x)
      (Ioi 0 ×ˢ univ) := by
  have hu₀ : ∀ x, 0 < u₀ x := fun x ↦ (hAssump.2.2.2.2.2.1 x).1
  have hu_c := h.1.1.continuousOn_u.mono (prod_mono Ioi_subset_Ici_self Subset.rfl)
  have hdx_c := h.1.2.2.2.1.mono (prod_mono Ioi_subset_Ici_self Subset.rfl)
  refine ((((continuousOn_const (c := ε)).mul h.1.2.2.2.2.1).div hu_c fun p hp ↦
    (h.1.1.pos_u hAssump.1 hu₀ p.1 hp.1.le p.2).ne').sub ((continuousOn_const (c := ε)).mul
      ((hdx_c.div hu_c fun p hp ↦ (h.1.1.pos_u hAssump.1 hu₀ p.1 hp.1.le p.2).ne').pow 2))).congr
    fun p hp ↦ (h.1.hasDerivAt_deriv_fullHopfCole_x hAssump.1 hu₀ hp.1.le p.2).deriv

private lemma hasDerivAt_integral_param_compact {f df : ℝ → ℝ → ℝ} {a b x : ℝ} (hab : a ≤ b)
    (hf_cont : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ))
    (hdf_cont : ContinuousOn (Function.uncurry df) (Icc a b ×ˢ univ))
    (hderiv : ∀ r ∈ Icc a b, ∀ y, HasDerivAt (f r) (df r y) y) :
    HasDerivAt (fun y ↦ ∫ r in a..b, f r y) (∫ r in a..b, df r x) x := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod (isCompact_Icc (a := x - 1) (b := x + 1)))
    |>.exists_bound_of_continuousOn (hdf_cont.mono (prod_mono Subset.rfl (subset_univ _)))
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun y r ↦ f r y)
    (F' := fun y r ↦ df r y) (bound := fun _ ↦ M) (Metric.ball_mem_nhds x zero_lt_one)
    (Eventually.of_forall fun y ↦ ?_) ?_ ?_ (ae_of_all _ fun r hr y hy ↦ ?_)
    intervalIntegrable_const (ae_of_all _ fun r hr y _ ↦ ?_)).2
  · rw [Set.uIoc_of_le hab]
    exact ((hf_cont.comp (continuous_id.prodMk continuous_const).continuousOn
      fun r hr ↦ ⟨hr, mem_univ y⟩).aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
  · exact (hf_cont.comp (continuous_id.prodMk continuous_const).continuousOn
      fun r hr ↦ ⟨hr, mem_univ x⟩).intervalIntegrable_of_Icc hab
  · rw [Set.uIoc_of_le hab]
    exact ((hdf_cont.comp (continuous_id.prodMk continuous_const).continuousOn
      fun r hr ↦ ⟨hr, mem_univ x⟩).aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
  · rw [Set.uIoc_of_le hab] at hr
    have hd := abs_lt.mp (by simpa [Real.dist_eq] using hy)
    simpa [Real.norm_eq_abs] using hM (r, y) ⟨⟨hr.1.le, hr.2⟩, ⟨by linarith, by linarith⟩⟩
  · rw [Set.uIoc_of_le hab] at hr; exact hderiv r ⟨hr.1.le, hr.2⟩ y

private lemma continuousOn_intervalIntegral_param {α : Type*} [TopologicalSpace α]
    [FirstCountableTopology α] {a b : ℝ} (hab : a ≤ b) {S : Set α} (hS : IsCompact S)
    {g : ℝ → α → ℝ} (hg : ContinuousOn (fun q : ℝ × α ↦ g q.1 q.2) (Icc a b ×ˢ S)) :
    ContinuousOn (fun x ↦ ∫ s in a..b, g s x) S := by
  rw [continuousOn_iff_continuous_domRestrict]
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod hS).exists_bound_of_continuousOn hg
  refine intervalIntegral.continuous_of_dominated_interval (μ := volume)
    (F := fun (x : S) s ↦ g s x.1) (bound := fun _ ↦ M) (fun x ↦ ?_)
    (fun x ↦ ae_of_all _ fun s hs ↦ ?_) intervalIntegrable_const (ae_of_all _ fun s hs ↦ ?_)
  · rw [Set.uIoc_of_le hab]
    exact ((hg.comp (continuous_id.prodMk continuous_const).continuousOn
      fun s hs ↦ ⟨hs, x.2⟩).aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
  · rw [Set.uIoc_of_le hab] at hs
    simpa [Real.norm_eq_abs] using hM (s, x.1) ⟨⟨hs.1.le, hs.2⟩, x.2⟩
  · rw [Set.uIoc_of_le hab] at hs
    exact hg.comp_continuous (continuous_const.prodMk continuous_subtype_val)
      fun x ↦ ⟨⟨hs.1.le, hs.2⟩, x.2⟩

private lemma continuousOn_steklovDiff {g dg : ℝ → ℝ → ℝ} {a b c d h : ℝ} (ha : 0 ≤ a) (hh : 0 < h)
    (hg : ContinuousOn (Function.uncurry g) (Ici 0 ×ˢ univ))
    (hdg : EqOn (fun p : ℝ × ℝ ↦ dg p.1 p.2)
      (fun p : ℝ × ℝ ↦ h⁻¹ * (g (p.1 + h) p.2 - g p.1 p.2)) (Icc a b ×ˢ Icc c d)) :
    ContinuousOn (Function.uncurry dg) (Icc a b ×ˢ Icc c d) :=
  ((continuousOn_const (c := h⁻¹)).mul ((hg.comp'
    ((by fun_prop : Continuous fun p : ℝ × ℝ ↦ (p.1 + h, p.2)).continuousOn
      (s := Icc a b ×ˢ Icc c d))
    fun _ hp ↦ ⟨mem_Ici.mpr (by linarith [ha, hp.1.1, hh]), mem_univ _⟩).sub
    (hg.mono (Set.prod_mono (fun _ ht ↦ ha.trans ht.1) (subset_univ _))))).congr
    fun p hp ↦ by dsimp only [Function.uncurry, Pi.mul_apply, Pi.sub_apply]; exact hdg hp

private lemma steklovAvg_continuousOn_of_continuousOn {f : ℝ → ℝ → ℝ} {a b h R : ℝ}
    (_hab : a ≤ b) (hh : 0 ≤ h) (_hR : 0 ≤ R)
    (hf : ContinuousOn (Function.uncurry f) (Icc a (b + h) ×ˢ univ)) :
    ContinuousOn (Function.uncurry (steklovAvg f h)) (Icc a b ×ˢ Icc (-R) R) := by
  have hmap : Continuous fun q : ℝ × (ℝ × ℝ) ↦ (q.2.1 + q.1, q.2.2) := by fun_prop
  have hint : ContinuousOn (fun p : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..h, f (p.1 + s) p.2)
      (Icc a b ×ˢ Icc (-R) R) :=
    continuousOn_intervalIntegral_param hh (isCompact_Icc.prod isCompact_Icc)
      (hf.comp' (hmap.continuousOn (s := Icc 0 h ×ˢ (Icc a b ×ˢ Icc (-R) R))) fun q hq ↦
        ⟨mem_Icc.mpr ⟨by linarith [hq.2.1.1, hq.1.1], by linarith [hq.2.1.2, hq.1.2]⟩,
          mem_univ _⟩)
  refine ((continuousOn_const (c := h⁻¹)).mul hint).congr fun p _ ↦ ?_
  dsimp only [Function.uncurry, Pi.mul_apply, steklovAvg]; congr 1
  simpa using
    (intervalIntegral.integral_comp_add_left (fun r ↦ f r p.2) p.1 (a := 0) (b := h)).symm

private lemma continuousOn_intervalIntegral_box_x {f : ℝ × ℝ → ℝ} {a b c d : ℝ}
    (hab : a ≤ b) (_hcd : c ≤ d) (hf : ContinuousOn f (Icc a b ×ˢ Icc c d)) :
    ContinuousOn (fun x ↦ ∫ t in a..b, f (t, x)) (Icc c d) :=
  continuousOn_intervalIntegral_param hab isCompact_Icc hf

private lemma continuousOn_intervalIntegral_box_t {f : ℝ × ℝ → ℝ} {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) (hf : ContinuousOn f (Icc a b ×ˢ Icc c d)) :
    ContinuousOn (fun t ↦ ∫ x in c..d, f (t, x)) (Icc a b) :=
  continuousOn_intervalIntegral_box_x hcd hab
    (hf.comp continuous_swap.continuousOn fun _ hq ↦ ⟨hq.2, hq.1⟩)

private lemma intervalIntegral_swap_box {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {F : ℝ → ℝ → ℝ} (hF : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ Icc c d)) :
    (∫ t in a..b, ∫ x in c..d, F t x) = ∫ x in c..d, ∫ t in a..b, F t x := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  simp_rw [intervalIntegral.integral_of_le hcd, intervalIntegral.integral_of_le hab]
  exact MeasureTheory.integral_integral_swap (by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact (hF.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self))

private lemma setIntegral_prod_Ioc {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) {F : ℝ × ℝ → ℝ}
    (hF : Integrable F ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d)))) :
    (∫ p in Ioc a b ×ˢ Ioc c d, F p) = ∫ x in a..b, ∫ y in c..d, F (x, y) := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, MeasureTheory.integral_prod F hF,
    ← intervalIntegral.integral_of_le hab]
  exact intervalIntegral.integral_congr_ae (ae_of_all _ fun x _ ↦
    (intervalIntegral.integral_of_le hcd).symm)

private lemma steklov_spatial_slice_bound {R₂ L M_F ε : ℝ} (hR₂ : 2 ≤ R₂) (hε : 0 < ε)
    (hε1 : ε ≤ 1) {dtφ dxφ dxxφ mxtφ F_x : ℝ → ℝ}
    (hdx_bd : ∀ x, |dxφ x| ≤ L) (hF_bd : ∀ x, |F_x x| ≤ M_F)
    (hpde : ∀ x, dtφ x - ε * dxxφ x = F_x x)
    (hdx_has : ∀ x, HasDerivAt dxφ (dxxφ x) x) (hdt_has : ∀ x, HasDerivAt dtφ (mxtφ x) x)
    (hdt_c : ContinuousOn dtφ (Icc (-R₂) R₂)) (hdx_c : ContinuousOn dxφ (Icc (-R₂) R₂))
    (hdxx_c : ContinuousOn dxxφ (Icc (-R₂) R₂)) (hmxt_c : ContinuousOn mxtφ (Icc (-R₂) R₂)) :
    (∫ x in (-R₂)..R₂, ((1 / 2 : ℝ) * (1 - (x / R₂) ^ 2) ^ 2 * (dtφ x) ^ 2 +
      ε * (1 - (x / R₂) ^ 2) ^ 2 * dxφ x * mxtφ x)) ≤ R₂ * (2 * L + M_F) ^ 2 := by
  have hR₂_pos : 0 < R₂ := by linarith
  have hR₂_le : -R₂ ≤ R₂ := by linarith
  let η : ℝ → ℝ := fun x ↦ 1 - (x / R₂) ^ 2
  let dη : ℝ → ℝ := fun x ↦ -2 * x / R₂ ^ 2
  have hη_diff : ∀ x, HasDerivAt η (dη x) x := fun x ↦
    ((((hasDerivAt_id x).div_const R₂).fun_pow 2).const_sub 1).congr_deriv
      (by
        dsimp only [dη, id_eq]
        simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
        field_simp [hR₂_pos.ne'])
  have hη_c : Continuous η := by dsimp only [η]; fun_prop
  have hdη_c : Continuous dη := by dsimp only [dη]; fun_prop
  let P : ℝ → ℝ := fun x ↦ (η x) ^ 2 * dxφ x * dtφ x
  let dP : ℝ → ℝ := fun x ↦ 2 * η x * dη x * dxφ x * dtφ x +
    (η x) ^ 2 * dxxφ x * dtφ x + (η x) ^ 2 * dxφ x * mxtφ x
  have hdP_at : ∀ x, HasDerivAt P (dP x) x := fun x ↦ by
    have hη2 := (hη_diff x).fun_pow 2
    exact ((hη2.fun_mul (hdx_has x)).fun_mul (hdt_has x)).congr_deriv
      (by dsimp only [dP]; simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring)
  have hdP_c : ContinuousOn dP (Icc (-R₂) R₂) :=
    (((((continuousOn_const.mul hη_c.continuousOn).mul hdη_c.continuousOn).mul hdx_c).mul
      hdt_c).add (((hη_c.pow 2).continuousOn.mul hdxx_c).mul hdt_c)).add
      (((hη_c.pow 2).continuousOn.mul hdx_c).mul hmxt_c)
  have hP_int0 : (∫ x in (-R₂)..R₂, ε * dP x) = 0 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR₂_le
      (fun x _ ↦ (hdP_at x).continuousAt.continuousWithinAt) (fun x _ ↦ hdP_at x)
      (hdP_c.intervalIntegrable_of_Icc hR₂_le)
    have hη_end : η (-R₂) = 0 ∧ η R₂ = 0 := by
      dsimp only [η]; constructor <;> (field_simp [hR₂_pos.ne']; ring)
    rw [intervalIntegral.integral_const_mul, hftc, show P R₂ - P (-R₂) = 0 by
      dsimp only [P]; rw [hη_end.1, hη_end.2]; ring, mul_zero]
  have hpt_le : ∀ x ∈ Icc (-R₂) R₂,
      (1 / 2 : ℝ) * (η x) ^ 2 * (dtφ x) ^ 2 + ε * (η x) ^ 2 * dxφ x * mxtφ x ≤
        ε * dP x + (1 / 2 : ℝ) * (2 * L + M_F) ^ 2 := fun x hx ↦ by
    have hx_abs : |x| ≤ R₂ := abs_le.mpr hx
    have hx_sq : (x / R₂) ^ 2 ≤ 1 := by
      rw [div_pow, div_le_one (sq_pos_of_pos hR₂_pos), ← sq_abs]
      exact sq_le_sq' (by linarith [abs_nonneg x]) hx_abs
    have hη_b : 0 ≤ η x ∧ η x ≤ 1 := ⟨by dsimp only [η]; linarith,
      by dsimp only [η]; linarith [sq_nonneg (x / R₂)]⟩
    have hdη_b : |dη x| ≤ 1 := by
      dsimp only [dη]; rw [show -2 * x / R₂ ^ 2 = -(2 * x / R₂ ^ 2) by ring, abs_neg, abs_div,
        abs_mul, abs_of_pos two_pos, abs_of_pos (sq_pos_of_pos hR₂_pos),
        div_le_one (sq_pos_of_pos hR₂_pos)]; nlinarith
    let a : ℝ := η x * dtφ x
    let b : ℝ := -2 * ε * dη x * dxφ x + η x * F_x x
    have h1 : |-2 * ε * dη x * dxφ x| ≤ 2 * L := by
      rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos two_pos, abs_of_pos hε]
      exact (mul_le_mul (by nlinarith : 2 * ε * |dη x| ≤ 2) (hdx_bd x) (abs_nonneg _)
        (by positivity)).trans_eq (by ring)
    have h2 : |η x * F_x x| ≤ M_F := by
      rw [abs_mul, abs_of_nonneg hη_b.1]
      exact (mul_le_mul hη_b.2 (hF_bd x) (abs_nonneg _) zero_le_one).trans_eq (one_mul M_F)
    have hb_abs : |b| ≤ 2 * L + M_F := (abs_add_le _ _).trans (add_le_add h1 h2)
    have hb_sq : b ^ 2 ≤ (2 * L + M_F) ^ 2 := by
      rw [← sq_abs b]; exact sq_le_sq' (by linarith [abs_nonneg b]) hb_abs
    have hid : (1 / 2 : ℝ) * (η x) ^ 2 * (dtφ x) ^ 2 + ε * (η x) ^ 2 * dxφ x * mxtφ x -
        ε * dP x = a * b - (1 / 2 : ℝ) * a ^ 2 := by
      dsimp only [dP, a, b]; linear_combination (η x) ^ 2 * dtφ x * hpde x
    linarith [sq_nonneg (a - b)]
  have hi_l : IntervalIntegrable (fun x ↦
      (1 / 2 : ℝ) * (η x) ^ 2 * (dtφ x) ^ 2 + ε * (η x) ^ 2 * dxφ x * mxtφ x) volume (-R₂) R₂ :=
    (((continuousOn_const.mul (hη_c.pow 2).continuousOn).mul (hdt_c.pow 2)).add
      (((continuousOn_const.mul (hη_c.pow 2).continuousOn).mul hdx_c).mul
        hmxt_c)).intervalIntegrable_of_Icc hR₂_le
  have hm := intervalIntegral.integral_mono_on (μ := volume) hR₂_le hi_l
    ((hdP_c.const_mul ε).intervalIntegrable_of_Icc hR₂_le |>.add
      (intervalIntegrable_const (c := (1 / 2 : ℝ) * (2 * L + M_F) ^ 2))) hpt_le
  rw [intervalIntegral.integral_add ((hdP_c.const_mul ε).intervalIntegrable_of_Icc hR₂_le)
    (intervalIntegrable_const (c := (1 / 2 : ℝ) * (2 * L + M_F) ^ 2)), hP_int0, zero_add,
    intervalIntegral.integral_const, smul_eq_mul] at hm
  exact hm.trans_eq (by ring)

private lemma steklov_B_time_lower_bound {δ T' R₂ L ε : ℝ} (hδT' : δ ≤ T') (hR₂ : 0 ≤ R₂)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {η : ℝ → ℝ} {dxφ mxtφ : ℝ → ℝ → ℝ}
    (hη_c : Continuous η) (hη_bd : ∀ x ∈ Icc (-R₂) R₂, (η x) ^ 2 ≤ 1)
    (hdx_c : ContinuousOn (Function.uncurry dxφ) (Icc δ T' ×ˢ Icc (-R₂) R₂))
    (hmxt_c : ContinuousOn (Function.uncurry mxtφ) (Icc δ T' ×ˢ Icc (-R₂) R₂))
    (hmixed : ∀ x ∈ Icc (-R₂) R₂, ∀ t ∈ Ioo δ T', HasDerivAt (fun s ↦ dxφ s x) (mxtφ t x) t)
    (hdx_δ : ∀ x ∈ Icc (-R₂) R₂, |dxφ δ x| ≤ L) :
    -(R₂ * L ^ 2) ≤ ∫ t in δ..T', ∫ x in (-R₂)..R₂, ε * (η x) ^ 2 * dxφ t x * mxtφ t x := by
  have hR₂_le : -R₂ ≤ R₂ := by linarith
  let B_int : ℝ → ℝ → ℝ := fun t x ↦ ε * (η x) ^ 2 * dxφ t x * mxtφ t x
  have hB_cont : ContinuousOn (Function.uncurry B_int) (Icc δ T' ×ˢ Icc (-R₂) R₂) :=
    ((continuousOn_const.mul ((hη_c.pow 2).comp continuous_snd).continuousOn).mul hdx_c).mul hmxt_c
  rw [intervalIntegral_swap_box hδT' hR₂_le hB_cont]
  have hm_x := intervalIntegral.integral_mono_on (μ := volume) hR₂_le
    (intervalIntegrable_const (c := -(1 / 2 : ℝ) * L ^ 2))
    ((continuousOn_intervalIntegral_box_x hδT' hR₂_le hB_cont).intervalIntegrable_of_Icc
      (μ := volume) hR₂_le)
    fun x hx ↦ by
      let Q : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * ε * (η x) ^ 2 * (dxφ t x) ^ 2
      have hQ_c : ContinuousOn Q (Icc δ T') :=
        ((hdx_c.comp (s := Icc δ T') (continuous_id.prodMk continuous_const).continuousOn
          fun t ht ↦ ⟨ht, hx⟩).fun_pow 2).const_mul ((1 / 2 : ℝ) * ε * (η x) ^ 2)
      have hB_sl_int : IntervalIntegrable (fun t ↦ B_int t x) volume δ T' :=
        (hB_cont.comp (s := Icc δ T') (continuous_id.prodMk continuous_const).continuousOn
          fun t ht ↦ ⟨ht, hx⟩).intervalIntegrable_of_Icc (μ := volume) hδT'
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hδT' hQ_c
        (fun t ht ↦ (((hmixed x hx t ht).fun_pow 2).const_mul
          ((1 / 2 : ℝ) * ε * (η x) ^ 2)).congr_deriv
          (by dsimp only [B_int]; simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring))
        hB_sl_int
      dsimp only [Function.uncurry_apply_pair]
      rw [hftc]
      have hQ_T' : 0 ≤ Q T' := by dsimp only [Q]; positivity
      have hdx_d : (dxφ δ x) ^ 2 ≤ L ^ 2 :=
        sq_le_sq' (abs_le.mp (hdx_δ x hx)).1 (abs_le.mp (hdx_δ x hx)).2
      have hprod1 : ε * (η x) ^ 2 ≤ 1 :=
        (mul_le_mul hε1 (hη_bd x hx) (sq_nonneg _) zero_le_one).trans_eq (one_mul 1)
      have hQ_δ : Q δ ≤ (1 / 2 : ℝ) * L ^ 2 := by
        dsimp only [Q]; nlinarith [mul_le_mul hprod1 hdx_d (sq_nonneg _) zero_le_one]
      calc
        -(1 / 2 : ℝ) * L ^ 2 ≤ -Q δ := by linarith
        _ ≤ Q T' - Q δ := by linarith
  rw [intervalIntegral.integral_const, smul_eq_mul] at hm_x
  dsimp only [Function.uncurry_apply_pair] at hm_x
  linarith [show (R₂ - -R₂) * (-(1 / 2 : ℝ) * L ^ 2) = -(R₂ * L ^ 2) by ring]

private lemma steklov_A_energy_from_slice {T R δ T' R₂ L C_rhs : ℝ}
    (hR : 0 ≤ R) (hRR₂ : R ≤ R₂) (hδT' : δ ≤ T') (hT'T : T' - δ ≤ T) (hC : 0 ≤ C_rhs)
    {A_int B_int dt_sq : ℝ → ℝ → ℝ}
    (hA_cont : ContinuousOn (Function.uncurry A_int) (Icc δ T' ×ˢ Icc (-R₂) R₂))
    (hB_cont : ContinuousOn (Function.uncurry B_int) (Icc δ T' ×ˢ Icc (-R₂) R₂))
    (hdt_cont : ContinuousOn (Function.uncurry dt_sq) (Icc δ T' ×ˢ Icc (-R₂) R₂))
    (hA_nn : ∀ t x, 0 ≤ A_int t x)
    (hslice : ∀ t ∈ Icc δ T', (∫ x in (-R₂)..R₂, A_int t x + B_int t x) ≤ R₂ * C_rhs)
    (hB_ge : -(R₂ * L ^ 2) ≤ ∫ t in δ..T', ∫ x in (-R₂)..R₂, B_int t x)
    (h_pt_le : ∀ t ∈ Icc δ T', ∀ x ∈ Icc (-R) R, dt_sq t x ≤ 4 * A_int t x) :
    (∫ x in (-R)..R, ∫ t in δ..T', dt_sq t x) ≤ 4 * (R₂ * L ^ 2 + T * R₂ * C_rhs) := by
  have hR_le : -R ≤ R := by linarith
  have hR₂_le : -R₂ ≤ R₂ := by linarith
  have hA_t : ContinuousOn (fun t ↦ ∫ x in (-R₂)..R₂, A_int t x) (Icc δ T') :=
    continuousOn_intervalIntegral_box_t hδT' hR₂_le hA_cont
  have hB_t : ContinuousOn (fun t ↦ ∫ x in (-R₂)..R₂, B_int t x) (Icc δ T') :=
    continuousOn_intervalIntegral_box_t hδT' hR₂_le hB_cont
  have hAB_eq : ∀ t ∈ Icc δ T', (∫ x in (-R₂)..R₂, A_int t x + B_int t x) =
      (∫ x in (-R₂)..R₂, A_int t x) + ∫ x in (-R₂)..R₂, B_int t x := fun t ht ↦
    intervalIntegral.integral_add
      ((hA_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun x hx ↦ ⟨ht, hx⟩).intervalIntegrable_of_Icc (μ := volume) hR₂_le)
      ((hB_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun x hx ↦ ⟨ht, hx⟩).intervalIntegrable_of_Icc (μ := volume) hR₂_le)
  have hm_t := intervalIntegral.integral_mono_on (μ := volume) hδT'
    (((hA_t.add hB_t).congr hAB_eq).intervalIntegrable_of_Icc (μ := volume) hδT')
    (intervalIntegrable_const (c := R₂ * C_rhs)) hslice
  rw [intervalIntegral.integral_const, smul_eq_mul] at hm_t
  have h_congr : (∫ t in δ..T', ∫ x in (-R₂)..R₂, A_int t x + B_int t x) =
      ∫ t in δ..T', ((∫ x in (-R₂)..R₂, A_int t x) + ∫ x in (-R₂)..R₂, B_int t x) :=
    intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht ↦ by
      rw [Set.uIoc_of_le hδT'] at ht; exact hAB_eq t ⟨ht.1.le, ht.2⟩)
  have h_sum_split : (∫ t in δ..T', ∫ x in (-R₂)..R₂, A_int t x + B_int t x) =
      (∫ t in δ..T', ∫ x in (-R₂)..R₂, A_int t x) + ∫ t in δ..T', ∫ x in (-R₂)..R₂, B_int t x :=
    h_congr.trans (intervalIntegral.integral_add (hA_t.intervalIntegrable_of_Icc (μ := volume) hδT')
      (hB_t.intervalIntegrable_of_Icc (μ := volume) hδT'))
  have h_rhs_le : (T' - δ) * (R₂ * C_rhs) ≤ T * R₂ * C_rhs :=
    (mul_le_mul_of_nonneg_right hT'T (mul_nonneg (hR.trans hRR₂) hC)).trans_eq (by ring)
  have hA_tot_le : (∫ x in (-R₂)..R₂, ∫ t in δ..T', A_int t x) ≤ R₂ * L ^ 2 + T * R₂ * C_rhs := by
    rw [← intervalIntegral_swap_box hδT' hR₂_le hA_cont]; linarith
  have h_eta_R : (∫ x in (-R)..R, ∫ t in δ..T', A_int t x) ≤
      ∫ x in (-R₂)..R₂, ∫ t in δ..T', A_int t x := by
    rw [intervalIntegral.integral_of_le hR_le, intervalIntegral.integral_of_le hR₂_le]
    exact setIntegral_mono_set ((continuousOn_intervalIntegral_box_x hδT' hR₂_le
        hA_cont).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (ae_of_all _ fun x ↦ intervalIntegral.integral_nonneg hδT' fun t _ ↦ hA_nn t x)
      (Eventually.of_forall fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  have h_le_R : (∫ x in (-R)..R, ∫ t in δ..T', dt_sq t x) ≤
      4 * ∫ x in (-R)..R, ∫ t in δ..T', A_int t x := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (μ := volume) hR_le
      (((continuousOn_intervalIntegral_box_x hδT' hR₂_le hdt_cont).mono
        (Icc_subset_Icc (by linarith) hRR₂)).intervalIntegrable_of_Icc hR_le)
      ((((continuousOn_intervalIntegral_box_x hδT' hR₂_le hA_cont).mono
        (Icc_subset_Icc (by linarith) hRR₂)).const_mul 4).intervalIntegrable_of_Icc hR_le)
      fun x hx ↦ by
        rw [← intervalIntegral.integral_const_mul]
        have hx₂ : x ∈ Icc (-R₂) R₂ := Icc_subset_Icc (by linarith) hRR₂ hx
        exact intervalIntegral.integral_mono_on (μ := volume) hδT'
          ((hdt_cont.comp (s := Icc δ T') (continuous_id.prodMk continuous_const).continuousOn
            fun t ht ↦ ⟨ht, hx₂⟩).intervalIntegrable_of_Icc hδT')
          ((continuousOn_const.mul (hA_cont.comp (s := Icc δ T')
            (continuous_id.prodMk continuous_const).continuousOn
            fun t ht ↦ ⟨ht, hx₂⟩)).intervalIntegrable_of_Icc hδT') fun t ht ↦ h_pt_le t ht x hx
  calc ∫ x in (-R)..R, ∫ t in δ..T', dt_sq t x
      ≤ 4 * ∫ x in (-R)..R, ∫ t in δ..T', A_int t x := h_le_R
    _ ≤ 4 * ∫ x in (-R₂)..R₂, ∫ t in δ..T', A_int t x := by gcongr
    _ ≤ 4 * (R₂ * L ^ 2 + T * R₂ * C_rhs) := by gcongr

private lemma fullHopfCole_steklov_energy_bound {ε μ C₀ : ℝ} (hε1 : ε ≤ 1)
    {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ} (h : IsSmoothHopfColeSol ε μ u₀ v₀ u v)
    (hAssump : IsFullInitAssump ε μ C₀ u₀ v₀) {T R δ h_step : ℝ}
    (hR : 0 ≤ R) (hδ0 : 0 < δ) (hδT : 2 * δ < T) (hh0 : 0 < h_step) :
    let C₁ : ℝ := C₀ + C₀ ^ 2 + Real.exp C₀
    let L : ℝ := Real.sqrt (C₁ + μ)
    let M_F : ℝ := C₁ + μ + max μ (Real.exp C₀)
    (∫ x in (-R)..R, ∫ t in δ..(T - δ),
      (deriv (fun r ↦ steklovAvg (fullHopfCole ε u) h_step r x) t) ^ 2) ≤
      8 * (R + 1) * (L ^ 2 + T * (2 * L + M_F) ^ 2) := by
  intro C₁ L M_F
  obtain ⟨hε, _, _, _, _, hu₀_bd, _, _, hv₀_pos, _, _, _, _, hw₀_bd⟩ := id hAssump
  have hu₀_pos : ∀ x, 0 < u₀ x := fun x ↦ (hu₀_bd x).1
  have hdx_le : ∀ s ≥ 0, ∀ y, |deriv (fullHopfCole ε u s) y| ≤ L :=
    fun s hs y ↦ h.fullHopfCole_abs_deriv_x_le hAssump hs y
  let φ : ℝ → ℝ → ℝ := fullHopfCole ε u
  let φh : ℝ → ℝ → ℝ := steklovAvg φ h_step
  let R₂ : ℝ := 2 * (R + 1)
  let T' : ℝ := T - δ
  let η : ℝ → ℝ := fun x ↦ 1 - (x / R₂) ^ 2
  have hR₂_ge : 2 ≤ R₂ := by dsimp only [R₂]; linarith
  have hR₂_pos : 0 < R₂ := by linarith
  have hδT' : δ ≤ T' := by dsimp only [T']; linarith
  have hφ_cont : ContinuousOn (Function.uncurry φ) (Ici 0 ×ˢ univ) :=
    continuousOn_const.mul (h.1.1.continuousOn_u.log fun p hp ↦
      (h.1.1.pos_u hε hu₀_pos p.1 hp.1 p.2).ne')
  have hdxφ_cont := continuousOn_deriv_x_fullHopfCole h hAssump
  have hdxxφ_cont := continuousOn_deriv_xx_fullHopfCole h hAssump
  have hdtφh_eq : ∀ {t : ℝ}, 0 < t → ∀ x,
      deriv (fun r ↦ φh r x) t = h_step⁻¹ * (φ (t + h_step) x - φ t x) := fun ht x ↦
    (hasDerivAt_steklovAvg_t hφ_cont hh0 ht x).deriv
  have hdtφh_int : ∀ {t : ℝ}, 0 < t → ∀ x, deriv (fun r ↦ φh r x) t =
      h_step⁻¹ * ∫ r in t..(t + h_step), deriv (fun s ↦ φ s x) r := fun {t} ht x ↦ by
    rw [hdtφh_eq ht x]; congr 1
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith [hh0] : t ≤ t + h_step)
      (hφ_cont.comp (s := Icc t (t + h_step)) (continuous_id.prodMk continuous_const).continuousOn
        fun r hr ↦ ⟨ht.le.trans hr.1, mem_univ x⟩)
      (fun r hr ↦ let hd := h.1.1.hasDerivAt_fullHopfCole_t hε hu₀_pos (lt_trans ht hr.1) x
        hd.congr_deriv hd.deriv.symm)
      ((h.2.1.comp (s := Icc t (t + h_step)) (continuous_id.prodMk continuous_const).continuousOn
        fun r hr ↦ ⟨ht.le.trans hr.1, mem_univ x⟩).intervalIntegrable_of_Icc
        (by linarith [hh0]))).symm
  have hdxφh_eq : ∀ {t : ℝ}, 0 ≤ t → ∀ x,
      deriv (φh t) x = h_step⁻¹ * ∫ r in t..(t + h_step), deriv (φ r) x := fun {t} ht x ↦ by
    have hsub1 : Icc t (t + h_step) ×ˢ (univ : Set ℝ) ⊆ Ici 0 ×ˢ univ :=
      Set.prod_mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ht)) Subset.rfl
    exact ((hasDerivAt_integral_param_compact (x := x) (by linarith [hh0] : t ≤ t + h_step)
      (hφ_cont.mono hsub1) (hdxφ_cont.mono hsub1) fun r hr y ↦
        let hd := h.1.hasDerivAt_fullHopfCole_x hε hu₀_pos (ht.trans hr.1) y
        hd.congr_deriv hd.deriv.symm).const_mul h_step⁻¹).deriv
  have hdxxφh_deriv : ∀ {t : ℝ}, 0 < t → ∀ x, HasDerivAt (deriv (φh t))
      (h_step⁻¹ * ∫ r in t..(t + h_step), deriv (deriv (φ r)) x) x := fun {t} ht x ↦ by
    have hsub1 : Icc t (t + h_step) ×ˢ (univ : Set ℝ) ⊆ Ici 0 ×ˢ univ :=
      Set.prod_mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ht.le)) Subset.rfl
    have hsub2 : Icc t (t + h_step) ×ˢ (univ : Set ℝ) ⊆ Ioi 0 ×ˢ univ :=
      Set.prod_mono (fun r hr ↦ lt_of_lt_of_le ht hr.1) Subset.rfl
    exact ((hasDerivAt_integral_param_compact (x := x) (by linarith [hh0] : t ≤ t + h_step)
      (hdxφ_cont.mono hsub1) (hdxxφ_cont.mono hsub2) fun r hr y ↦
        let hd := h.1.hasDerivAt_deriv_fullHopfCole_x hε hu₀_pos (ht.le.trans hr.1) y
        hd.congr_deriv hd.deriv.symm).const_mul h_step⁻¹).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ hdxφh_eq ht.le y)
  have hmixed_x : ∀ {t : ℝ}, 0 < t → ∀ x, HasDerivAt (fun y ↦ deriv (fun r ↦ φh r y) t)
      (h_step⁻¹ * (deriv (φ (t + h_step)) x - deriv (φ t) x)) x := fun {t} ht x ↦ by
    have h1 := h.1.hasDerivAt_fullHopfCole_x hε hu₀_pos (by linarith [ht, hh0] : 0 ≤ t + h_step) x
    have h2 := h.1.hasDerivAt_fullHopfCole_x hε hu₀_pos ht.le x
    exact (((h1.congr_deriv h1.deriv.symm).sub (h2.congr_deriv h2.deriv.symm)).const_mul
      h_step⁻¹).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ hdtφh_eq ht y)
  have hmixed_t : ∀ {t : ℝ}, 0 < t → ∀ x, HasDerivAt (fun s ↦ deriv (φh s) x)
      (h_step⁻¹ * (deriv (φ (t + h_step)) x - deriv (φ t) x)) t := fun ht x ↦
    (hasDerivAt_steklovAvg_t hdxφ_cont hh0 ht x).congr_of_eventuallyEq
      (eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦ hdxφh_eq hs.le x)
  let F_avg : ℝ → ℝ → ℝ := fun t x ↦
    h_step⁻¹ * ∫ r in t..(t + h_step), ((deriv (φ r) x) ^ 2 + v r x - μ)
  have hF_bd : ∀ {t : ℝ}, 0 ≤ t → ∀ x, |F_avg t x| ≤ M_F := fun {t} ht x ↦
    abs_steklovAvg_le hh0 fun r hr ↦ by
      have hr0 : 0 ≤ r := ht.trans hr.1
      have hv_pos := h.1.1.v_pos hv₀_pos r hr0 x
      have hv_le := h.1.1.v_le_v_zero hε (fun y ↦ (hu₀_bd y).1.le) (fun y ↦ (hv₀_pos y).le) r hr0 x
      have hv0_le : v₀ x ≤ Real.exp C₀ := by
        rw [← Real.exp_log (hv₀_pos x)]
        exact Real.exp_le_exp.mpr (abs_le.mp (by
          linarith [hw₀_bd x, abs_nonneg (deriv (fun y ↦ Real.log (v₀ y)) x)])).2
      have hdx_sq : (deriv (φ r) x) ^ 2 ≤ C₁ + μ := by
        have h1 := sq_le_sq' (by linarith [(abs_le.mp (hdx_le r hr0 x)).1])
          (abs_le.mp (hdx_le r hr0 x)).2
        linarith [Real.sq_sqrt (by dsimp only [C₁]; positivity : 0 ≤ C₁ + μ)]
      have hv_diff : |v r x - μ| ≤ max μ (Real.exp C₀) := abs_le.mpr
        ⟨by linarith [le_max_left μ (Real.exp C₀)], by linarith [le_max_right μ (Real.exp C₀)]⟩
      have htri := abs_add_le ((deriv (φ r) x) ^ 2) (v r x - μ)
      rw [show (deriv (φ r) x) ^ 2 + (v r x - μ) = (deriv (φ r) x) ^ 2 + v r x - μ by ring,
        abs_of_nonneg (sq_nonneg (deriv (φ r) x))] at htri
      dsimp only [M_F]; linarith
  have hdxφh_le : ∀ {t : ℝ}, 0 ≤ t → ∀ x, |deriv (φh t) x| ≤ L := fun {t} ht x ↦ by
    rw [hdxφh_eq ht x]
    exact abs_steklovAvg_le hh0 fun r hr ↦ hdx_le r (ht.trans hr.1) x
  have hpde_avg : ∀ {t : ℝ}, 0 < t → ∀ x,
      deriv (fun r ↦ φh r x) t - ε * deriv (deriv (φh t)) x = F_avg t x := fun {t} ht x ↦ by
    rw [hdtφh_int ht x, (hdxxφh_deriv ht x).deriv]
    have hi1 : IntervalIntegrable (fun r ↦ deriv (fun s ↦ φ s x) r) volume t (t + h_step) :=
      (h.2.1.comp (s := Icc t (t + h_step)) (continuous_id.prodMk continuous_const).continuousOn
        fun r hr ↦ ⟨ht.le.trans hr.1, mem_univ x⟩).intervalIntegrable_of_Icc (μ := volume)
        (by linarith [hh0])
    have hi2 : IntervalIntegrable (fun r ↦ ε * deriv (deriv (φ r)) x) volume t (t + h_step) :=
      ((continuousOn_const (c := ε)).mul (hdxxφ_cont.comp (s := Icc t (t + h_step))
        (continuous_id.prodMk continuous_const).continuousOn
        fun r hr ↦ ⟨lt_of_lt_of_le ht hr.1, mem_univ x⟩)).intervalIntegrable_of_Icc (μ := volume)
        (by linarith [hh0])
    have hcongr : (∫ r in t..(t + h_step), (deriv (fun s ↦ φ s x) r - ε * deriv (deriv (φ r)) x)) =
        ∫ r in t..(t + h_step), ((deriv (φ r) x) ^ 2 + v r x - μ) :=
      intervalIntegral.integral_congr_ae (ae_of_all _ fun r hr ↦ by
        rw [Set.uIoc_of_le (by linarith [hh0] : t ≤ t + h_step)] at hr
        linarith [h.1.fullHopfCole_eikonal_pde hε hu₀_pos (lt_trans ht hr.1) x])
    dsimp only [F_avg]
    rw [← hcongr, intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul]; ring
  have hdt_cont : ContinuousOn (Function.uncurry fun t x ↦ deriv (fun r ↦ φh r x) t)
      (Icc δ T' ×ˢ Icc (-R₂) R₂) :=
    continuousOn_steklovDiff hδ0.le hh0 hφ_cont fun p hp ↦ hdtφh_eq (hδ0.trans_le hp.1.1) p.2
  have hdx_cont : ContinuousOn (Function.uncurry fun t x ↦ deriv (φh t) x)
      (Icc δ T' ×ˢ Icc (-R₂) R₂) :=
    (steklovAvg_continuousOn_of_continuousOn hδT' hh0.le hR₂_pos.le
      (hdxφ_cont.mono (Set.prod_mono (fun t ht ↦ hδ0.le.trans ht.1) Subset.rfl))).congr fun p hp ↦
        by dsimp only [Function.uncurry]; exact hdxφh_eq (hδ0.le.trans hp.1.1) p.2
  have hmxt_cont : ContinuousOn (Function.uncurry fun t x ↦ deriv (fun s ↦ deriv (φh s) x) t)
      (Icc δ T' ×ˢ Icc (-R₂) R₂) :=
    continuousOn_steklovDiff hδ0.le hh0 hdxφ_cont fun p hp ↦
      (hmixed_t (hδ0.trans_le hp.1.1) p.2).deriv
  have hdxx_cont : ContinuousOn (Function.uncurry fun t x ↦ deriv (deriv (φh t)) x)
      (Icc δ T' ×ˢ Icc (-R₂) R₂) :=
    (steklovAvg_continuousOn_of_continuousOn hδT' hh0.le hR₂_pos.le
      (hdxxφ_cont.mono (Set.prod_mono (fun t ht ↦ hδ0.trans_le ht.1) Subset.rfl))).congr
        fun p hp ↦ by
          dsimp only [Function.uncurry]; exact (hdxxφh_deriv (hδ0.trans_le hp.1.1) p.2).deriv
  let dt_sq : ℝ → ℝ → ℝ := fun t x ↦ (deriv (fun r ↦ φh r x) t) ^ 2
  let A_int : ℝ → ℝ → ℝ := fun t x ↦ (1 / 2 : ℝ) * (η x) ^ 2 * dt_sq t x
  let B_int : ℝ → ℝ → ℝ := fun t x ↦
    ε * (η x) ^ 2 * deriv (φh t) x * deriv (fun s ↦ deriv (φh s) x) t
  have hη_cont : Continuous η := by dsimp only [η]; fun_prop
  have hdt_sq_c : ContinuousOn (Function.uncurry dt_sq) (Icc δ T' ×ˢ Icc (-R₂) R₂) := hdt_cont.pow 2
  have hA_c : ContinuousOn (Function.uncurry A_int) (Icc δ T' ×ˢ Icc (-R₂) R₂) :=
    (continuousOn_const.mul ((hη_cont.pow 2).comp continuous_snd).continuousOn).mul hdt_sq_c
  have hB_c : ContinuousOn (Function.uncurry B_int) (Icc δ T' ×ˢ Icc (-R₂) R₂) :=
    ((continuousOn_const.mul ((hη_cont.pow 2).comp continuous_snd).continuousOn).mul hdx_cont).mul
      hmxt_cont
  refine (steklov_A_energy_from_slice hR (by dsimp only [R₂]; linarith) hδT'
    (show T' - δ ≤ T by dsimp only [T']; linarith [hδ0]) (sq_nonneg _) hA_c hB_c hdt_sq_c
    (fun t x ↦ by dsimp only [A_int, dt_sq]; positivity)
    (fun t ht ↦ by
      have ht_pos : 0 < t := hδ0.trans_le ht.1
      have sl (g : ℝ → ℝ → ℝ) (hg : ContinuousOn (Function.uncurry g) (Icc δ T' ×ˢ Icc (-R₂) R₂)) :
          ContinuousOn (fun x ↦ g t x) (Icc (-R₂) R₂) :=
        hg.comp (s := Icc (-R₂) R₂) (continuous_const.prodMk continuous_id).continuousOn
          fun x hx ↦ ⟨ht, hx⟩
      exact steklov_spatial_slice_bound hR₂_ge hε hε1 (hdxφh_le ht_pos.le) (hF_bd ht_pos.le)
        (hpde_avg ht_pos) (fun x ↦ (hdxxφh_deriv ht_pos x).congr_deriv
          (hdxxφh_deriv ht_pos x).deriv.symm)
        (fun x ↦ by rw [(hmixed_t ht_pos x).deriv]; exact hmixed_x ht_pos x)
        (sl _ hdt_cont) (sl _ hdx_cont) (sl _ hdxx_cont) (sl _ hmxt_cont))
    (steklov_B_time_lower_bound hδT' hR₂_pos.le hε.le hε1 hη_cont
      (fun x hx ↦ by
        have hx_sq : (x / R₂) ^ 2 ≤ 1 := by
          rw [div_pow, div_le_one (sq_pos_of_pos hR₂_pos), ← sq_abs]
          exact sq_le_sq' (by linarith [abs_nonneg x]) (abs_le.mpr hx)
        rw [← one_pow 2]
        exact pow_le_pow_left₀ (by dsimp only [η]; linarith)
          (by dsimp only [η]; linarith [sq_nonneg (x / R₂)]) 2)
      hdx_cont hmxt_cont
      (fun x _ t ht ↦ (hmixed_t (hδ0.trans ht.1) x).congr_deriv
        (hmixed_t (hδ0.trans ht.1) x).deriv.symm)
      (fun x _ ↦ hdxφh_le hδ0.le x))
    (fun t _ x hx ↦ by
      have hx_sq : (x / R₂) ^ 2 ≤ 1 / 4 := by
        rw [div_pow, div_le_iff₀ (sq_pos_of_pos hR₂_pos), ← sq_abs]
        have h1 : |x| ≤ R := abs_le.mpr hx
        have h2 : 2 * |x| ≤ R₂ := by dsimp only [R₂]; linarith
        nlinarith [abs_nonneg x, hR₂_pos]
      have hη_ge : (1 / 2 : ℝ) ≤ (η x) ^ 2 := by
        have h34 : (3 / 4 : ℝ) ≤ η x := by dsimp only [η]; linarith
        nlinarith
      dsimp only [A_int]; nlinarith [show 0 ≤ dt_sq t x from sq_nonneg _])).trans_eq
    (by dsimp only [R₂]; ring)

private lemma deriv_steklovAvg_t_eq_integral {ε μ C₀ : ℝ}
    {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ} (h : IsSmoothHopfColeSol ε μ u₀ v₀ u v)
    (hAssump : IsFullInitAssump ε μ C₀ u₀ v₀) {h_step t : ℝ} (hh : 0 < h_step) (ht : 0 < t)
    (x : ℝ) :
    deriv (fun r ↦ steklovAvg (fullHopfCole ε u) h_step r x) t =
      h_step⁻¹ * ∫ r in t..(t + h_step), deriv (fun s ↦ fullHopfCole ε u s x) r := by
  have hu₀ : ∀ y, 0 < u₀ y := fun y ↦ (hAssump.2.2.2.2.2.1 y).1
  have hφ_cont : ContinuousOn (Function.uncurry (fullHopfCole ε u)) (Ici 0 ×ˢ univ) :=
    continuousOn_const.mul (h.1.1.continuousOn_u.log fun p hp ↦
      (h.1.1.pos_u hAssump.1 hu₀ p.1 hp.1 p.2).ne')
  rw [(hasDerivAt_steklovAvg_t hφ_cont hh ht x).deriv]; congr 1
  have hle : t ≤ t + h_step := by linarith
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle
    (hφ_cont.comp (s := Icc t (t + h_step)) (continuous_id.prodMk continuous_const).continuousOn
      fun r hr ↦ ⟨ht.le.trans hr.1, mem_univ _⟩)
    (fun r hr ↦ let hd := h.1.1.hasDerivAt_fullHopfCole_t hAssump.1 hu₀ (lt_trans ht hr.1) x
      hd.congr_deriv hd.deriv.symm)
    ((h.2.1.comp (s := Icc t (t + h_step)) (continuous_id.prodMk continuous_const).continuousOn
      fun r hr ↦ ⟨ht.le.trans hr.1, mem_univ _⟩).intervalIntegrable_of_Icc hle)).symm

private lemma tendsto_deriv_steklovAvg_t {ε μ C₀ : ℝ}
    {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ} (h : IsSmoothHopfColeSol ε μ u₀ v₀ u v)
    (hAssump : IsFullInitAssump ε μ C₀ u₀ v₀) {hn : ℕ → ℝ}
    (hn_pos : ∀ n, 0 < hn n) (hn_lim : Tendsto hn atTop (𝓝 0)) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Tendsto (fun n ↦ deriv (fun r ↦ steklovAvg (fullHopfCole ε u) (hn n) r x) t) atTop
      (𝓝 (deriv (fun s ↦ fullHopfCole ε u s x) t)) := by
  let ψ : ℝ → ℝ → ℝ := fun s y ↦ deriv (fun r ↦ fullHopfCole ε u r y) s
  rw [Metric.tendsto_nhds]
  intro ε' hε'
  obtain ⟨η', hη', hη'_mem⟩ := Metric.continuousAt_iff.mp
    ((h.2.1.comp (continuous_id.prodMk continuous_const).continuousOn
      fun r hr ↦ ⟨hr, mem_univ _⟩).continuousAt (Ici_mem_nhds ht)) ε' hε'
  filter_upwards [hn_lim.eventually (gt_mem_nhds hη')] with n hn_lt
  have hle : t ≤ t + hn n := by linarith [hn_pos n]
  have hψ_sl : ContinuousOn (fun r ↦ ψ r x) (Icc t (t + hn n)) :=
    h.2.1.comp (continuous_id.prodMk continuous_const).continuousOn
      fun r hr ↦ ⟨ht.le.trans hr.1, mem_univ _⟩
  have h_sub : deriv (fun r ↦ steklovAvg (fullHopfCole ε u) (hn n) r x) t - ψ t x =
      (hn n)⁻¹ * ∫ r in t..(t + hn n), (ψ r x - ψ t x) := by
    rw [deriv_steklovAvg_t_eq_integral h hAssump (hn_pos n) ht x,
      intervalIntegral.integral_sub (hψ_sl.intervalIntegrable_of_Icc hle) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, show t + hn n - t = hn n by ring, mul_sub]
    field_simp [(hn_pos n).ne']; ring
  rw [Real.dist_eq, h_sub]
  have hψ_diff_c : ContinuousOn (fun r ↦ |ψ r x - ψ t x|) (Icc t (t + hn n)) :=
    (hψ_sl.sub (continuousOn_const (c := ψ t x))).abs
  obtain ⟨r₀, hr₀, hr₀_max⟩ := isCompact_Icc.exists_isMaxOn ⟨t, le_rfl, hle⟩ hψ_diff_c
  have hM_lt : |ψ r₀ x - ψ t x| < ε' := by
    simpa [Real.dist_eq] using hη'_mem (by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hr₀.1)]; linarith [hr₀.2] : dist r₀ t < η')
  have hbd : ∀ r ∈ Icc t (t + hn n), |ψ r x - ψ t x| ≤ |ψ r₀ x - ψ t x| :=
    fun r hr ↦ hr₀_max hr
  exact (abs_steklovAvg_le (hn_pos n) hbd).trans_lt hM_lt

private lemma fullHopfCole_deriv_t_l2_delta {ε μ C₀ : ℝ} (hε1 : ε ≤ 1)
    {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ} (h : IsSmoothHopfColeSol ε μ u₀ v₀ u v)
    (hAssump : IsFullInitAssump ε μ C₀ u₀ v₀) {T R δ Mψ : ℝ}
    (hR : 0 ≤ R) (hδ0 : 0 < δ) (hδT : 2 * δ < T)
    (hψ_bd_box : ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ Icc (-R) R,
      |deriv (fun s ↦ fullHopfCole ε u s x) t| ≤ Mψ) :
    let C₁ : ℝ := C₀ + C₀ ^ 2 + Real.exp C₀
    let L : ℝ := Real.sqrt (C₁ + μ)
    let M_F : ℝ := C₁ + μ + max μ (Real.exp C₀)
    (∫ x in (-R)..R, ∫ t in δ..(T - δ), |deriv (fun s ↦ fullHopfCole ε u s x) t| ^ 2) ≤
      8 * (R + 1) * (L ^ 2 + T * (2 * L + M_F) ^ 2) := by
  intro C₁ L M_F
  have hu₀ : ∀ x, 0 < u₀ x := fun x ↦ (hAssump.2.2.2.2.2.1 x).1
  let φ : ℝ → ℝ → ℝ := fullHopfCole ε u
  let ψ : ℝ → ℝ → ℝ := fun t x ↦ deriv (fun s ↦ φ s x) t
  have hφ_cont : ContinuousOn (Function.uncurry φ) (Ici 0 ×ˢ univ) :=
    continuousOn_const.mul (h.1.1.continuousOn_u.log fun p hp ↦
      (h.1.1.pos_u hAssump.1 hu₀ p.1 hp.1 p.2).ne')
  have hδT' : δ ≤ T - δ := by linarith
  let hn : ℕ → ℝ := fun n ↦ δ / ((n : ℝ) + 2)
  have hn_pos : ∀ n, 0 < hn n := fun n ↦ div_pos hδ0 (by positivity)
  have hn_le : ∀ n, hn n ≤ δ := fun n ↦ div_le_self hδ0.le
    (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hn_lim : Tendsto hn atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let B_set : Set (ℝ × ℝ) := Ioc (-R) R ×ˢ Ioc δ (T - δ)
  have h_meas_B : MeasurableSet B_set := measurableSet_Ioc.prod measurableSet_Ioc
  let F_n : ℕ → ℝ × ℝ → ℝ := fun n p ↦ (deriv (fun r ↦ steklovAvg φ (hn n) r p.1) p.2) ^ 2
  have hF_meas : ∀ n, AEStronglyMeasurable (F_n n) (volume.restrict B_set) := fun n ↦ by
    have hdt_c0 : ContinuousOn
        (Function.uncurry fun t x ↦ deriv (fun r ↦ steklovAvg φ (hn n) r x) t)
        (Icc δ (T - δ) ×ˢ Icc (-R) R) :=
      continuousOn_steklovDiff hδ0.le (hn_pos n) hφ_cont fun p hp ↦
        (hasDerivAt_steklovAvg_t hφ_cont (hn_pos n) (hδ0.trans_le hp.1.1) p.2).deriv
    have hdt_c : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun r ↦ steklovAvg φ (hn n) r p.1) p.2)
        (Icc (-R) R ×ˢ Icc δ (T - δ)) :=
      hdt_c0.comp continuous_swap.continuousOn fun _ hq ↦ ⟨hq.2, hq.1⟩
    exact ((hdt_c.pow 2).aestronglyMeasurable (isCompact_Icc.prod isCompact_Icc).measurableSet)
      |>.mono_measure (Measure.restrict_mono (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
        le_rfl)
  have hF_bd : ∀ n, ∀ᵐ p ∂(volume.restrict B_set), ‖F_n n p‖ ≤ Mψ ^ 2 := fun n ↦
    ae_restrict_of_forall_mem h_meas_B fun p hp ↦ by
      have ht_pos : 0 < p.2 := hδ0.trans hp.2.1
      have h_norm : |deriv (fun r ↦ steklovAvg φ (hn n) r p.1) p.2| ≤ Mψ := by
        rw [deriv_steklovAvg_t_eq_integral h hAssump (hn_pos n) ht_pos p.1]
        exact abs_steklovAvg_le (hn_pos n) fun r hr ↦ hψ_bd_box r
          ⟨ht_pos.le.trans hr.1, by linarith [hr.2, hp.2.2, hn_le n]⟩ p.1 (Ioc_subset_Icc_self hp.1)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      dsimp only [F_n]; rw [← sq_abs]
      exact sq_le_sq' (by linarith [abs_nonneg (deriv (fun r ↦ steklovAvg φ (hn n) r p.1) p.2)])
        h_norm
  have h_const_int : Integrable (fun _ : ℝ × ℝ ↦ Mψ ^ 2) (volume.restrict B_set) :=
    integrableOn_const (((measure_mono (Set.prod_mono Ioc_subset_Icc_self
      Ioc_subset_Icc_self)).trans_lt (isCompact_Icc.prod isCompact_Icc).measure_lt_top).ne)
  have h_tend : Tendsto (fun n ↦ ∫ p in B_set, F_n n p) atTop
      (𝓝 (∫ p in B_set, |ψ p.2 p.1| ^ 2)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ Mψ ^ 2) hF_meas h_const_int
      hF_bd (ae_restrict_of_forall_mem h_meas_B fun p hp ↦ by
        simpa [F_n, ψ, φ, sq_abs] using (tendsto_deriv_steklovAvg_t h hAssump hn_pos hn_lim
          (hδ0.trans hp.2.1) p.1).pow 2)
  have h_lim_le := le_of_tendsto h_tend (Eventually.of_forall fun n ↦ by
    have h_fn_int : Integrable (F_n n)
        ((volume.restrict (Ioc (-R) R)).prod (volume.restrict (Ioc δ (T - δ)))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact h_const_int.mono' (hF_meas n) ((hF_bd n).mono fun _ hp ↦ by
        simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg Mψ)] using hp)
    rw [setIntegral_prod_Ioc (by linarith : -R ≤ R) hδT' h_fn_int]
    exact fullHopfCole_steklov_energy_bound hε1 h hAssump hR hδ0 hδT (hn_pos n))
  have h_lim_int : Integrable (fun p : ℝ × ℝ ↦ |ψ p.2 p.1| ^ 2)
      ((volume.restrict (Ioc (-R) R)).prod (volume.restrict (Ioc δ (T - δ)))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact ((((h.2.1.comp (s := Icc (-R) R ×ˢ Icc δ (T - δ))
      (continuous_snd.prodMk continuous_fst).continuousOn
      fun p hp ↦ ⟨hδ0.le.trans hp.2.1, mem_univ _⟩).abs).pow 2).integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  dsimp only [B_set] at h_lim_le
  rw [setIntegral_prod_Ioc (by linarith : -R ≤ R) hδT' h_lim_int] at h_lim_le
  dsimp only [ψ, φ] at h_lim_le
  exact h_lim_le

private lemma integral_congr_smoothPastExtend {ε μ : ℝ}
    {u₀ v₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} (g : ℝ → ℝ) {T R : ℝ} (hT : 0 ≤ T) :
    (∫ x in (-R)..R, ∫ t in (0 : ℝ)..T, g |deriv (fun s ↦ fullHopfCole ε u s x) t|) =
      ∫ x in (-R)..R, ∫ t in (0 : ℝ)..T,
        g |deriv (fun s ↦ fullHopfCole ε (smoothPastExtend ε μ u₀ v₀ u) s x) t| := by
  have hinner (x : ℝ) : (∫ t in (0 : ℝ)..T, g |deriv (fun s ↦ fullHopfCole ε u s x) t|) =
      ∫ t in (0 : ℝ)..T,
        g |deriv (fun s ↦ fullHopfCole ε (smoothPastExtend ε μ u₀ v₀ u) s x) t| :=
    intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht ↦ by
      rw [Set.uIoc_of_le hT] at ht
      have hev : (fun s ↦ fullHopfCole ε u s x) =ᶠ[𝓝 t]
          fun s ↦ fullHopfCole ε (smoothPastExtend ε μ u₀ v₀ u) s x :=
        Eventually.mono (isOpen_Ioi.mem_nhds ht.1) fun s hs ↦ by
          simp [fullHopfCole_def, smoothPastExtend_eq_of_nonneg hs.le x]
      rw [hev.deriv_eq])
  simp only [hinner]

private lemma integral_Icc_trim_le {f : ℝ → ℝ} {T δ M : ℝ} (hδ0 : 0 ≤ δ) (hδT : 2 * δ < T)
    (hf_c : ContinuousOn f (Icc 0 T)) (hf_bd : ∀ t ∈ Icc 0 T, f t ≤ M) :
    (∫ t in (0 : ℝ)..T, f t) ≤ (∫ t in δ..(T - δ), f t) + 2 * δ * M := by
  have hi1 := (hf_c.mono (Icc_subset_Icc_right (by linarith : δ ≤ T))).intervalIntegrable_of_Icc
    (μ := volume) hδ0
  have hi2 := (hf_c.mono (Icc_subset_Icc hδ0 (by linarith : T - δ ≤ T))).intervalIntegrable_of_Icc
    (μ := volume) (by linarith : δ ≤ T - δ)
  have hi3 := (hf_c.mono (Icc_subset_Icc_left (by linarith : 0 ≤ T - δ))).intervalIntegrable_of_Icc
    (μ := volume) (by linarith : T - δ ≤ T)
  have hb1 : (∫ t in (0 : ℝ)..δ, f t) ≤ δ * M := by
    have hm := intervalIntegral.integral_mono_on (μ := volume) hδ0 hi1
      (intervalIntegrable_const (c := M)) fun t ht ↦ hf_bd t ⟨ht.1, ht.2.trans (by linarith)⟩
    rwa [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hm
  have hb3 : (∫ t in (T - δ)..T, f t) ≤ δ * M := by
    have hm := intervalIntegral.integral_mono_on (μ := volume) (by linarith : T - δ ≤ T) hi3
      (intervalIntegrable_const (c := M)) fun t ht ↦ hf_bd t ⟨by linarith [ht.1], ht.2⟩
    rwa [intervalIntegral.integral_const, smul_eq_mul, show T - (T - δ) = δ by ring] at hm
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3,
    ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  linarith

/-- Uniform-in-$\varepsilon$ local $L^2((0, T) \times (-R, R))$ bound on
$\partial_t \varphi_\varepsilon$ (`\eqref{bd:dxphi}`) for smooth Hopf--Cole solutions with
$0 < \varepsilon \le 1$. -/
theorem IsSmoothHopfColeSol.fullHopfCole_deriv_t_l2_bound {ε μ C₀ : ℝ} (hε1 : ε ≤ 1)
    {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ} (h : IsSmoothHopfColeSol ε μ u₀ v₀ u v)
    (hAssump : IsFullInitAssump ε μ C₀ u₀ v₀) {T R : ℝ} (hT : 0 ≤ T) (hR : 0 ≤ R) :
    let C₁ : ℝ := C₀ + C₀ ^ 2 + Real.exp C₀
    let L : ℝ := Real.sqrt (C₁ + μ)
    let M_F : ℝ := C₁ + μ + max μ (Real.exp C₀)
    (∫ x in (-R)..R, ∫ t in (0 : ℝ)..T, |deriv (fun s ↦ fullHopfCole ε u s x) t| ^ 2) ≤
      8 * (R + 1) * (L ^ 2 + T * (2 * L + M_F) ^ 2) := by
  intro C₁ L M_F
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · simp only [sq_abs, intervalIntegral.integral_same, intervalIntegral.integral_zero, zero_mul,
      add_zero]
    dsimp only [L]; positivity
  let ψ : ℝ → ℝ → ℝ := fun t x ↦ deriv (fun s ↦ fullHopfCole ε u s x) t
  have hψ_cont : ContinuousOn (fun q : ℝ × ℝ ↦ ψ q.1 q.2) (Icc 0 T ×ˢ Icc (-R) R) :=
    h.2.1.mono (prod_mono Icc_subset_Ici_self (subset_univ _))
  obtain ⟨Mψ, hMψ⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hψ_cont
  have hψ_bd_box : ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ Icc (-R) R, |ψ t x| ≤ Mψ := fun t ht x hx ↦ by
    simpa [Real.norm_eq_abs] using hMψ (t, x) ⟨ht, hx⟩
  have h_delta_eps : ∀ δ : ℝ, 0 < δ → 2 * δ < T →
      (∫ x in (-R)..R, ∫ t in (0 : ℝ)..T, |ψ t x| ^ 2) ≤
        8 * (R + 1) * (L ^ 2 + T * (2 * L + M_F) ^ 2) + 4 * R * Mψ ^ 2 * δ := fun δ hδ0 hδT ↦ by
    have hc_full := continuousOn_intervalIntegral_box_x hT_pos.le (by linarith : -R ≤ R)
      (hψ_cont.abs.pow 2)
    have hc_mid := continuousOn_intervalIntegral_box_x (by linarith : δ ≤ T - δ)
      (by linarith : -R ≤ R)
      ((hψ_cont.mono (prod_mono (Icc_subset_Icc hδ0.le (by linarith)) Subset.rfl)).abs.pow 2)
    have hm_x := intervalIntegral.integral_mono_on (μ := volume) (by linarith : -R ≤ R)
      (hc_full.intervalIntegrable_of_Icc (by linarith))
      ((hc_mid.intervalIntegrable_of_Icc (by linarith)).add intervalIntegrable_const)
      fun x hx ↦ integral_Icc_trim_le hδ0.le hδT
        (((hψ_cont.comp (s := Icc 0 T) (continuous_id.prodMk continuous_const).continuousOn
          fun t ht ↦ ⟨ht, hx⟩).abs).pow 2)
        fun t ht ↦ pow_le_pow_left₀ (abs_nonneg _) (hψ_bd_box t ht x hx) 2
    rw [intervalIntegral.integral_add (hc_mid.intervalIntegrable_of_Icc (by linarith))
      intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul] at hm_x
    simp only [Pi.pow_apply] at hm_x
    have h_d := fullHopfCole_deriv_t_l2_delta hε1 h hAssump hR hδ0 hδT hψ_bd_box
    linarith [show (R - -R) * (2 * δ * Mψ ^ 2) = 4 * R * Mψ ^ 2 * δ by ring]
  let δn : ℕ → ℝ := fun n ↦ T / ((n : ℝ) + 3)
  have hδn_lim : Tendsto (fun n : ℕ ↦ 8 * (R + 1) * (L ^ 2 + T * (2 * L + M_F) ^ 2) +
      4 * R * Mψ ^ 2 * δn n) atTop (𝓝 (8 * (R + 1) * (L ^ 2 + T * (2 * L + M_F) ^ 2))) := by
    have hdiv : Tendsto δn atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using tendsto_const_nhds.add (hdiv.const_mul (4 * R * Mψ ^ 2))
  exact ge_of_tendsto hδn_lim (Eventually.of_forall fun n ↦ h_delta_eps (δn n)
    (div_pos hT_pos (by positivity)) (by
      dsimp only [δn]; rw [mul_div_assoc', div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 3)]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]))

/-- Uniform-in-$\varepsilon$ local $L^2((0, T) \times (-R, R))$ bound on
$\partial_t \varphi_\varepsilon$ (`\eqref{bd:dxphi}`) for global classical solutions `IsDiffSol`
with $0 < \varepsilon \le 1$. -/
theorem IsDiffSol.fullHopfCole_deriv_t_l2_bound_of_initAssump {ε μ C₀ : ℝ} (hε1 : ε ≤ 1)
    {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ} (h : IsDiffSol ε μ u₀ v₀ u v)
    (hAssump : IsFullInitAssump ε μ C₀ u₀ v₀) {T R : ℝ} (hT : 0 ≤ T) (hR : 0 ≤ R) :
    let C₁ : ℝ := C₀ + C₀ ^ 2 + Real.exp C₀
    let L : ℝ := Real.sqrt (C₁ + μ)
    let M_F : ℝ := C₁ + μ + max μ (Real.exp C₀)
    (∫ x in (-R)..R, ∫ t in (0 : ℝ)..T, |deriv (fun s ↦ fullHopfCole ε u s x) t| ^ 2) ≤
      8 * (R + 1) * (L ^ 2 + T * (2 * L + M_F) ^ 2) := by
  rw [integral_congr_smoothPastExtend (fun y ↦ y ^ (2 : ℕ)) hT]
  exact (h.isSmoothHopfColeSol_smoothPastExtend hAssump).fullHopfCole_deriv_t_l2_bound
    hε1 hAssump hT hR

/-- Uniform-in-$\varepsilon$ local $L^p((0, T) \times (-R, R))$ bound on
$\partial_t \varphi_\varepsilon$ (`\eqref{bd:dxphi}`) for all $1 \le p \le 2$ and
$0 < \varepsilon \le 1$. -/
theorem IsSmoothHopfColeSol.fullHopfCole_deriv_t_lp_le_two_bound {ε μ C₀ : ℝ} (hε1 : ε ≤ 1)
    {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ} (h : IsSmoothHopfColeSol ε μ u₀ v₀ u v)
    (hAssump : IsFullInitAssump ε μ C₀ u₀ v₀) {T R : ℝ} (hT : 0 ≤ T) (hR : 0 ≤ R) :
    let C₁ : ℝ := C₀ + C₀ ^ 2 + Real.exp C₀
    let L : ℝ := Real.sqrt (C₁ + μ)
    let M_F : ℝ := C₁ + μ + max μ (Real.exp C₀)
    ∀ p : ℝ, 1 ≤ p → p ≤ 2 →
      (∫ x in (-R)..R, ∫ t in (0 : ℝ)..T, |deriv (fun s ↦ fullHopfCole ε u s x) t| ^ p) ≤
        2 * R * T + 8 * (R + 1) * (L ^ 2 + T * (2 * L + M_F) ^ 2) := by
  intro C₁ L M_F p hp1 hp2
  have hl2 : (∫ x in (-R)..R, ∫ t in (0 : ℝ)..T, |deriv (fun s ↦ fullHopfCole ε u s x) t| ^ 2) ≤
      8 * (R + 1) * (L ^ 2 + T * (2 * L + M_F) ^ 2) :=
    h.fullHopfCole_deriv_t_l2_bound hε1 hAssump hT hR
  let ψ : ℝ → ℝ → ℝ := fun t x ↦ deriv (fun s ↦ fullHopfCole ε u s x) t
  have hψ_cont : ContinuousOn (fun q : ℝ × ℝ ↦ ψ q.1 q.2) (Icc 0 T ×ˢ Icc (-R) R) :=
    h.2.1.mono (prod_mono Icc_subset_Ici_self (subset_univ _))
  have hp_pos : (0 : ℝ) < p := by linarith
  have hm_x := intervalIntegral.integral_mono_on (μ := volume) (by linarith : -R ≤ R)
    ((continuousOn_intervalIntegral_box_x hT (by linarith : -R ≤ R)
      (hψ_cont.abs.rpow_const (p := p) fun _ _ ↦ Or.inr hp_pos.le)).intervalIntegrable_of_Icc
      (μ := volume) (by linarith))
    ((intervalIntegrable_const (c := T)).add ((continuousOn_intervalIntegral_box_x hT
      (by linarith : -R ≤ R) (hψ_cont.abs.pow 2)).intervalIntegrable_of_Icc (μ := volume)
      (by linarith)))
    fun x hx ↦ by
      have hψ_sl := hψ_cont.comp (s := Icc 0 T) (continuous_id.prodMk continuous_const).continuousOn
        fun t ht ↦ ⟨ht, hx⟩
      have hi_2 := (hψ_sl.abs.pow 2).intervalIntegrable_of_Icc (μ := volume) hT
      have hm := intervalIntegral.integral_mono_on (μ := volume) hT
        ((hψ_sl.abs.rpow_const fun _ _ ↦ Or.inr hp_pos.le).intervalIntegrable_of_Icc
          (μ := volume) hT)
        ((intervalIntegrable_const (c := 1)).add hi_2)
        fun t _ ↦ rpow_le_one_add_sq (abs_nonneg _) hp1 hp2
      rwa [intervalIntegral.integral_add (intervalIntegrable_const (c := 1)) hi_2,
        intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one] at hm
  rw [intervalIntegral.integral_add (intervalIntegrable_const (c := T))
    ((continuousOn_intervalIntegral_box_x hT (by linarith : -R ≤ R)
      (hψ_cont.abs.pow 2)).intervalIntegrable_of_Icc (μ := volume) (by linarith)),
    intervalIntegral.integral_const, smul_eq_mul] at hm_x
  simp only [Pi.pow_apply] at hm_x
  dsimp only [ψ] at hm_x
  linarith [show (R - -R) * T = 2 * R * T by ring]

/-- Uniform-in-$\varepsilon$ local $L^p((0, T) \times (-R, R))$ bound on
$\partial_t \varphi_\varepsilon$ (`\eqref{bd:dxphi}`) for global classical solutions `IsDiffSol`
for all $1 \le p \le 2$ and $0 < \varepsilon \le 1$. -/
theorem IsDiffSol.fullHopfCole_deriv_t_lp_le_two_bound_of_initAssump {ε μ C₀ : ℝ} (hε1 : ε ≤ 1)
    {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ} (h : IsDiffSol ε μ u₀ v₀ u v)
    (hAssump : IsFullInitAssump ε μ C₀ u₀ v₀) {T R : ℝ} (hT : 0 ≤ T) (hR : 0 ≤ R) :
    let C₁ : ℝ := C₀ + C₀ ^ 2 + Real.exp C₀
    let L : ℝ := Real.sqrt (C₁ + μ)
    let M_F : ℝ := C₁ + μ + max μ (Real.exp C₀)
    ∀ p : ℝ, 1 ≤ p → p ≤ 2 →
      (∫ x in (-R)..R, ∫ t in (0 : ℝ)..T, |deriv (fun s ↦ fullHopfCole ε u s x) t| ^ p) ≤
        2 * R * T + 8 * (R + 1) * (L ^ 2 + T * (2 * L + M_F) ^ 2) := by
  intro C₁ L M_F p hp1 hp2
  rw [integral_congr_smoothPastExtend (fun y ↦ y ^ p) hT]
  exact (h.isSmoothHopfColeSol_smoothPastExtend hAssump).fullHopfCole_deriv_t_lp_le_two_bound
    hε1 hAssump hT hR p hp1 hp2

/-! ### Fixed-$\varepsilon$ local $L^p$ integrability and bounds for all $1 \le p < \infty$ -/

/-- Local $L^p((0, T) \times (-R, R))$ integrability of $\partial_t \varphi_\varepsilon$
(`\eqref{bd:dxphi}`) for smooth Hopf--Cole solutions and every $1 \le p < \infty$. -/
theorem IsSmoothHopfColeSol.fullHopfCole_deriv_t_lp_integrable {ε μ : ℝ}
    {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ} (h : IsSmoothHopfColeSol ε μ u₀ v₀ u v)
    {T R : ℝ} {p : ℝ} (hp : 1 ≤ p) :
    IntegrableOn (fun q : ℝ × ℝ ↦ |deriv (fun s ↦ fullHopfCole ε u s q.2) q.1| ^ p)
      (Icc 0 T ×ˢ Icc (-R) R) :=
  ((h.2.1.mono (prod_mono Icc_subset_Ici_self (subset_univ _))).abs.rpow_const
    (p := p) fun _ _ ↦ Or.inr (by linarith)).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

/-- Local $L^p((0, T) \times (-R, R))$ integrability of $\partial_t \varphi_\varepsilon$
(`\eqref{bd:dxphi}`) for global classical solutions `IsDiffSol` and every $1 \le p < \infty$. -/
theorem IsDiffSol.fullHopfCole_deriv_t_lp_integrable_of_initAssump {ε μ C₀ : ℝ}
    {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ} (h : IsDiffSol ε μ u₀ v₀ u v)
    (hAssump : IsFullInitAssump ε μ C₀ u₀ v₀) {T R : ℝ} {p : ℝ} (hp : 1 ≤ p) :
    IntegrableOn (fun q : ℝ × ℝ ↦ |deriv (fun s ↦ fullHopfCole ε u s q.2) q.1| ^ p)
      (Icc 0 T ×ˢ Icc (-R) R) := by
  let u_ext := Papers.arxiv_2209_00100.smoothPastExtend ε μ u₀ v₀ u
  have h_ext := (h.isSmoothHopfColeSol_smoothPastExtend hAssump).fullHopfCole_deriv_t_lp_integrable
    (T := T) (R := R) hp
  have hae : volume.restrict (Icc (0 : ℝ) T ×ˢ Icc (-R) R) =
      volume.restrict (Ioc (0 : ℝ) T ×ˢ Icc (-R) R) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict,
      Measure.restrict_congr_set Ioc_ae_eq_Icc]
  rw [IntegrableOn, hae]
  refine ((h_ext.mono_set (prod_mono Ioc_subset_Icc_self Subset.rfl)).congr_fun (fun q hq ↦ ?_)
    (measurableSet_Ioc.prod measurableSet_Icc))
  have hev : (fun s ↦ fullHopfCole ε u s q.2) =ᶠ[𝓝 q.1] fun s ↦ fullHopfCole ε u_ext s q.2 :=
    Eventually.mono (isOpen_Ioi.mem_nhds hq.1.1) fun s hs ↦ by
      simp [u_ext, fullHopfCole_def, smoothPastExtend_eq_of_nonneg hs.le q.2]
  dsimp only; rw [hev.deriv_eq]

/-- Finite local $L^p((0, T) \times (-R, R))$ bound on $\partial_t \varphi_\varepsilon$
(`\eqref{bd:dxphi}`) at fixed $\varepsilon$ for smooth Hopf--Cole solutions and all
$1 \le p < \infty$. -/
theorem IsSmoothHopfColeSol.fullHopfCole_deriv_t_lp_bound_of_fixed_eps {ε μ : ℝ}
    {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ} (h : IsSmoothHopfColeSol ε μ u₀ v₀ u v)
    {T R : ℝ} (hT : 0 ≤ T) (hR : 0 ≤ R) {p : ℝ} (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∫ x in (-R)..R, ∫ t in (0 : ℝ)..T, |deriv (fun s ↦ fullHopfCole ε u s x) t| ^ p) ≤ C := by
  let ψ : ℝ → ℝ → ℝ := fun t x ↦ deriv (fun s ↦ fullHopfCole ε u s x) t
  have hψ_cont : ContinuousOn (fun q : ℝ × ℝ ↦ ψ q.1 q.2) (Icc 0 T ×ˢ Icc (-R) R) :=
    h.2.1.mono (prod_mono Icc_subset_Ici_self (subset_univ _))
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hψ_cont
  let M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  refine ⟨2 * R * T * M ^ p, by positivity, ?_⟩
  have hm_x := intervalIntegral.integral_mono_on (μ := volume) (by linarith : -R ≤ R)
    ((continuousOn_intervalIntegral_box_x hT (by linarith : -R ≤ R)
      (hψ_cont.abs.rpow_const (p := p) fun _ _ ↦ Or.inr (by linarith))).intervalIntegrable_of_Icc
      (by linarith))
    (intervalIntegrable_const (c := T * M ^ p)) fun x hx ↦ by
      have hm := intervalIntegral.integral_mono_on (μ := volume) hT
        (((hψ_cont.comp (s := Icc 0 T) (continuous_id.prodMk continuous_const).continuousOn
          fun t ht ↦ ⟨ht,
            hx⟩).abs.rpow_const fun _ _ ↦ Or.inr (by linarith)).intervalIntegrable_of_Icc
          hT)
        (intervalIntegrable_const (c := M ^ p)) fun t ht ↦ Real.rpow_le_rpow (abs_nonneg _)
          ((by simpa [Real.norm_eq_abs] using hM₀ (t, x) ⟨ht, hx⟩ : |ψ t x| ≤ M₀).trans
            (le_max_left M₀ 0)) (by linarith)
      rwa [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hm
  rw [intervalIntegral.integral_const, smul_eq_mul] at hm_x
  exact hm_x.trans_eq (by ring)

/-- Finite local $L^p((0, T) \times (-R, R))$ bound on $\partial_t \varphi_\varepsilon$
(`\eqref{bd:dxphi}`) at fixed $\varepsilon$ for global classical solutions `IsDiffSol` and all
$1 \le p < \infty$. -/
theorem IsDiffSol.fullHopfCole_deriv_t_lp_bound_of_fixed_eps_of_initAssump {ε μ C₀ : ℝ}
    {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ} (h : IsDiffSol ε μ u₀ v₀ u v)
    (hAssump : IsFullInitAssump ε μ C₀ u₀ v₀) {T R : ℝ} (hT : 0 ≤ T) (hR : 0 ≤ R)
    {p : ℝ} (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∫ x in (-R)..R, ∫ t in (0 : ℝ)..T, |deriv (fun s ↦ fullHopfCole ε u s x) t| ^ p) ≤ C := by
  rw [integral_congr_smoothPastExtend (fun y ↦ y ^ p) hT]
  exact (h.isSmoothHopfColeSol_smoothPastExtend hAssump).fullHopfCole_deriv_t_lp_bound_of_fixed_eps
    hT hR hp


end

end Papers.arxiv_2209_00100
