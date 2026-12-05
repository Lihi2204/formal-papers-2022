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
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.PDE.HeatKernel.Basic
import TauCeti.Analysis.PDE.HeatKernel.CauchyPotential
import TauCeti.Analysis.PDE.HeatKernel.Derivatives
import TauCeti.Analysis.PDE.HeatKernel.HeatEquation
import TauCeti.Analysis.PDE.MaximumPrinciple.Parabolic.WholeLine
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Case-1 Counterexamples for Space-Time $L^p$ Estimates of $\partial_t \varphi_\varepsilon$

Case-1 counterexamples showing the sharpness of the $L^p_{t,x}$ estimate (`\eqref{bd:dxphi}`,
`arXiv:2209.00100`, Section 3, line 420):
- `exists_counterexample_deriv_t_global_lp_diverges`: global $L^p((0, T) \times \mathbb{R})$
  divergence for all $T > 0$ and $1 \le p < \infty$, even under a two-sided initial bound
  $|\varepsilon \partial_{xx}^2 \varphi_\varepsilon^0| \le C_0$.
- `exists_counterexample_deriv_t_local_lp_ge_three_unbounded`: failure of uniform-in-initial-data
  local $L^p((0, 1) \times (-1, 1))$ bounds for all $p \ge 3$ under `IsFullInitAssump` alone.

## Source correspondence

`NutrientConsume_dim1_29_8.tex` (`arXiv:2209.00100`), Section 3
(`\label{sec:full}`, lines 414--440): `\eqref{bd:dxphi}`, line 420.

## Formalization notes

See `HopfColeDerivTLp.lean` for the repaired sharp uniform-in-$\varepsilon$ local $L^p$ bounds
($1 \le p \le 2$) and fixed-$\varepsilon$ local $L^p$ bounds ($1 \le p < \infty$).
-/

public section

namespace Papers.arxiv_2209_00100

open Filter Function InnerProductSpace Laplacian MeasureTheory Metric Set TauCeti TauCeti.PDE
open scoped ENNReal Interval NNReal Topology

noncomputable section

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


private lemma continuousOn_intervalIntegral_box_x {f : ℝ × ℝ → ℝ} {a b c d : ℝ}
    (hab : a ≤ b) (_hcd : c ≤ d) (hf : ContinuousOn f (Icc a b ×ˢ Icc c d)) :
    ContinuousOn (fun x ↦ ∫ t in a..b, f (t, x)) (Icc c d) :=
  continuousOn_intervalIntegral_param hab isCompact_Icc hf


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


/-! ### Case-1 counterexamples for `\eqref{bd:dxphi}` -/

private def ceInit (δ x : ℝ) : ℝ := Real.exp (-Real.sqrt (δ ^ 2 + x ^ 2))

private lemma integrable_integral_exp_neg_abs :
    Integrable (fun x : ℝ ↦ Real.exp (-|x|)) volume ∧ (∫ x : ℝ, Real.exp (-|x|)) = 2 := by
  have hI : Integrable (fun x : ℝ ↦ Real.exp (-|x|)) volume := by
    simpa using TauCeti.integrable_exp_neg_mul_abs zero_lt_one
  have hpos : (∫ x in Ioi (0 : ℝ), Real.exp (-|x|)) = 1 :=
    (setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by rw [abs_of_pos hx] :
      (∫ x in Ioi (0 : ℝ), Real.exp (-|x|)) = ∫ x in Ioi (0 : ℝ), Real.exp (-x)).trans
      integral_exp_neg_Ioi_zero
  have hneg : (∫ x in (Ioi (0 : ℝ))ᶜ, Real.exp (-|x|)) = 1 := by
    rw [compl_Ioi, (setIntegral_congr_fun measurableSet_Iic fun x _ ↦ by rw [abs_neg] :
        (∫ x in Iic (0 : ℝ), Real.exp (-|x|)) = ∫ x in Iic (0 : ℝ), Real.exp (-|-x|)),
      integral_comp_neg_Iic 0 (fun x ↦ Real.exp (-|x|)), neg_zero]
    exact hpos
  have hsum := integral_add_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi hI
  rw [hpos, hneg] at hsum; exact ⟨hI, by linarith⟩

private lemma ceInit_derivs {δ : ℝ} (hδ0 : 0 < δ) :
    (∀ x, 0 < ceInit δ x ∧ ceInit δ x ≤ 1 ∧ ceInit δ x ≤ Real.exp (-|x|)) ∧
    (∀ x, |deriv (ceInit δ) x| ≤ 1) ∧
    (∀ x, HasDerivAt (fun y ↦ Real.log (ceInit δ y)) (-x / Real.sqrt (δ ^ 2 + x ^ 2)) x) ∧
    (∀ x, HasDerivAt (deriv (fun y ↦ Real.log (ceInit δ y)))
      (-(δ ^ 2) / ((δ ^ 2 + x ^ 2) * Real.sqrt (δ ^ 2 + x ^ 2))) x) ∧
    (δ = 1 → ∀ x, deriv (deriv (ceInit δ)) x ≤ ceInit δ x) := by
  let r : ℝ → ℝ := fun x ↦ Real.sqrt (δ ^ 2 + x ^ 2)
  have hr_pos : ∀ x, 0 < r x := fun x ↦ Real.sqrt_pos.mpr (by positivity)
  have hr_sq : ∀ x, r x ^ 2 = δ ^ 2 + x ^ 2 := fun x ↦ Real.sq_sqrt (by positivity)
  have hr_abs : ∀ x, |x| ≤ r x := fun x ↦ by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
  have hr_deriv : ∀ x, HasDerivAt r (x / r x) x := fun x ↦
    (((hasDerivAt_pow 2 x).const_add (δ ^ 2)).sqrt (by positivity)).congr_deriv
      (by dsimp only [r]; norm_num; field_simp [(hr_pos x).ne'])
  have hq_deriv : ∀ x, HasDerivAt (fun y ↦ -y / r y)
      (-(δ ^ 2) / ((δ ^ 2 + x ^ 2) * r x)) x := fun x ↦ by
    refine ((hasDerivAt_neg x).div (hr_deriv x) (hr_pos x).ne').congr_deriv ?_
    calc (-1 * r x - -x * (x / r x)) / r x ^ 2
        = (-r x ^ 2 + x ^ 2) / (r x ^ 2 * r x) := by field_simp [(hr_pos x).ne']; ring
      _ = -(δ ^ 2) / ((δ ^ 2 + x ^ 2) * r x) := by rw [hr_sq x]; ring
  have hlog_d : ∀ x, HasDerivAt (fun y ↦ Real.log (ceInit δ y)) (-x / r x) x := fun x ↦ by
    rw [show (fun y ↦ Real.log (ceInit δ y)) = fun y ↦ -r y from funext fun y ↦ Real.log_exp _]
    exact (hr_deriv x).neg.congr_deriv (by ring)
  have hlog_dd : ∀ x, HasDerivAt (deriv (fun y ↦ Real.log (ceInit δ y)))
      (-(δ ^ 2) / ((δ ^ 2 + x ^ 2) * r x)) x := fun x ↦ by
    rw [show deriv (fun y ↦ Real.log (ceInit δ y)) = fun y ↦ -y / r y from
      funext fun y ↦ (hlog_d y).deriv]
    exact hq_deriv x
  have hce_d : ∀ x, HasDerivAt (ceInit δ) ((-x / r x) * ceInit δ x) x := fun x ↦
    (hr_deriv x).neg.exp.congr_deriv (by dsimp only [ceInit, r, Pi.neg_apply]; ring)
  refine ⟨fun x ↦ ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.sqrt_nonneg _)),
      Real.exp_le_exp.mpr (neg_le_neg (hr_abs x))⟩,
    fun x ↦ ?_, hlog_d, hlog_dd, fun hδ x ↦ ?_⟩
  · rw [(hce_d x).deriv, abs_mul, abs_div, abs_neg]
    have hq1 : |x| / |r x| ≤ 1 := (div_le_one (abs_pos.mpr (hr_pos x).ne')).mpr
      ((hr_abs x).trans_eq (abs_of_pos (hr_pos x)).symm)
    have hce1 : |ceInit δ x| ≤ 1 := (abs_of_pos (Real.exp_pos _)).le.trans
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.sqrt_nonneg _)))
    exact (mul_le_mul hq1 hce1 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  · subst hδ
    have hd : HasDerivAt (fun y ↦ -y / r y * ceInit 1 y)
        (-(1 : ℝ) ^ 2 / ((1 ^ 2 + x ^ 2) * r x) * ceInit 1 x +
          (-x / r x) * ((-x / r x) * ceInit 1 x)) x :=
      ((hq_deriv x).mul (hce_d x)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    rw [show deriv (ceInit 1) = fun y ↦ (-y / r y) * ceInit 1 y from
      funext fun y ↦ (hce_d y).deriv, hd.deriv]
    have hmul : (-x / r x) * ((-x / r x) * ceInit 1 x) = x ^ 2 / (1 + x ^ 2) * ceInit 1 x := by
      have hr2 : r x * r x = 1 + x ^ 2 := by rw [← pow_two, hr_sq x]; ring
      rw [← mul_assoc, div_mul_div_comm, neg_mul_neg, ← sq, hr2]
    rw [hmul, show -(1 : ℝ) ^ 2 / ((1 ^ 2 + x ^ 2) * r x) * ceInit 1 x +
        x ^ 2 / (1 + x ^ 2) * ceInit 1 x =
        (x ^ 2 / (1 + x ^ 2) - 1 / ((1 + x ^ 2) * r x)) * ceInit 1 x by ring]
    have hx2 : x ^ 2 / (1 + x ^ 2) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have hsub : x ^ 2 / (1 + x ^ 2) - 1 / ((1 + x ^ 2) * r x) ≤ 1 := by
      linarith [div_nonneg zero_le_one (mul_nonneg (by positivity : (0 : ℝ) ≤ 1 + x ^ 2)
        (hr_pos x).le)]
    exact (mul_le_mul_of_nonneg_right hsub (Real.exp_pos _).le).trans_eq (one_mul _)

private lemma ceInit_continuous_norm_le {δ : ℝ} (hδ0 : 0 < δ) :
    Continuous (ceInit δ) ∧ ∀ y, ‖ceInit δ y‖ ≤ 1 := by
  have hbd := (ceInit_derivs hδ0).1
  exact ⟨Real.continuous_exp.comp ((continuous_const.add (continuous_id.pow 2)).sqrt).neg,
    fun y ↦ by rw [Real.norm_eq_abs, abs_of_pos (hbd y).1]; exact (hbd y).2.1⟩

private lemma isFullInitAssump_ceInit {δ μ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hμ : 0 < μ) :
    IsFullInitAssump 1 μ 4 (ceInit δ) (fun _ ↦ 1) := by
  obtain ⟨hI, hint2⟩ := integrable_integral_exp_neg_abs
  obtain ⟨hbd, _, hlog_d, hlog_dd, _⟩ := ceInit_derivs hδ0
  have hcd : ContDiff ℝ 2 (ceInit δ) :=
    ((contDiff_const.add (contDiff_id.pow 2)).sqrt (fun x ↦ by positivity)).neg.exp
  refine ⟨zero_lt_one, hμ, by norm_num, hcd, contDiff_const,
    fun x ↦ ⟨(hbd x).1, by linarith [(hbd x).2.1]⟩,
    hI.mono' hcd.continuous.aestronglyMeasurable (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (hbd x).1]; exact (hbd x).2.2),
    (integral_mono_of_nonneg (ae_of_all _ fun x ↦ (hbd x).1.le) hI
      (ae_of_all _ fun x ↦ (hbd x).2.2)).trans (by linarith),
    fun _ ↦ zero_lt_one,
    fun x ↦ by
      simp only [one_mul, (hlog_dd x).deriv]
      exact le_trans (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg δ))
        (by positivity)) (by norm_num),
    fun x ↦ by
      simp only [one_mul, (hlog_d x).deriv, abs_div, abs_neg]
      have hr_pos : 0 < Real.sqrt (δ ^ 2 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
      have hr_abs : |x| ≤ Real.sqrt (δ ^ 2 + x ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
      exact ((div_le_one (abs_pos.mpr hr_pos.ne')).mpr
        (hr_abs.trans_eq (abs_of_pos hr_pos).symm)).trans (by norm_num),
    fun x ↦ by
      simp only [one_mul, ceInit, Real.log_exp]
      have hsqrt : Real.sqrt (δ ^ 2 + x ^ 2) ≤ 1 + |x| := Real.sqrt_le_iff.mpr
        ⟨by positivity, by nlinarith [abs_nonneg x, sq_abs x, hδ0, hδ1]⟩
      linarith [abs_nonneg x],
    fun _ ↦ by simp, fun _ ↦ by simp⟩

private lemma intervalIntegral_abs_rpow_smoothPastExtend {ε μ : ℝ}
    {u₀ v₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {a b p : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (x : ℝ) :
    (∫ t in a..b, |deriv (fun s ↦ fullHopfCole ε u s x) t| ^ p) =
      ∫ t in a..b, |deriv (fun s ↦ fullHopfCole ε
        (smoothPastExtend ε μ u₀ v₀ u) s x) t| ^ p :=
  intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht ↦ by
    rw [Set.uIoc_of_le hab] at ht
    have hev : (fun s ↦ fullHopfCole ε u s x) =ᶠ[𝓝 t]
        fun s ↦ fullHopfCole ε (smoothPastExtend ε μ u₀ v₀ u) s x :=
      Eventually.mono (isOpen_Ioi.mem_nhds (ha.trans_lt ht.1)) fun s hs ↦ by
        simp [fullHopfCole_def, smoothPastExtend_eq_of_nonneg hs.le x]
    rw [hev.deriv_eq])

private lemma sub_le_integral_abs_deriv_t {ε μ C₀ : ℝ} (hε : 0 < ε)
    {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ} (hsol : IsDiffSol ε μ u₀ v₀ u v)
    (hAssump : IsFullInitAssump ε μ C₀ u₀ v₀) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (x : ℝ) :
    fullHopfCole ε u a x - fullHopfCole ε u b x ≤
      ∫ t in a..b, |deriv (fun s ↦ fullHopfCole ε (smoothPastExtend ε μ u₀ v₀ u) s x) t| := by
  let u_ext := smoothPastExtend ε μ u₀ v₀ u
  have hext := hsol.isSmoothHopfColeSol_smoothPastExtend hAssump
  have hu₀_pos : ∀ y, 0 < u₀ y := fun y ↦ (hAssump.2.2.2.2.2.1 y).1
  have hcongr : (∫ t in a..b, deriv (fun s ↦ fullHopfCole ε u s x) t) =
      ∫ t in a..b, deriv (fun s ↦ fullHopfCole ε u_ext s x) t :=
    intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht ↦ by
      rw [Set.uIoc_of_le hab] at ht
      have hev : (fun s ↦ fullHopfCole ε u s x) =ᶠ[𝓝 t] fun s ↦ fullHopfCole ε u_ext s x :=
        Eventually.mono (isOpen_Ioi.mem_nhds (ha.trans_lt ht.1)) fun s hs ↦ by
          simp [u_ext, fullHopfCole_def, smoothPastExtend_eq_of_nonneg hs.le x]
      rw [hev.deriv_eq])
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (continuousOn_const.mul ((hext.1.1.continuousOn_u.comp (s := Icc a b)
      (continuous_id.prodMk continuous_const).continuousOn
      fun t ht ↦ ⟨ha.trans ht.1, mem_univ _⟩).log
      fun t ht ↦ (hext.1.1.pos_u hε hu₀_pos t (ha.trans ht.1) x).ne'))
    (fun t ht ↦ let hd := hext.1.1.hasDerivAt_fullHopfCole_t hε hu₀_pos (ha.trans_lt ht.1) x
      hd.congr_deriv hd.deriv.symm)
    ((hext.2.1.comp (s := Icc a b) (continuous_id.prodMk continuous_const).continuousOn
      fun t ht ↦ ⟨ha.trans ht.1, mem_univ _⟩).intervalIntegrable_of_Icc hab)
  dsimp only [Function.comp_def, Function.uncurry_apply_pair, id_eq] at hftc
  have h_eq : (∫ t in a..b, deriv (fun s ↦ fullHopfCole ε u s x) t) =
      fullHopfCole ε u b x - fullHopfCole ε u a x := by
    rw [hcongr, hftc]
    simp [fullHopfCole_def, smoothPastExtend_eq_of_nonneg ha x,
      smoothPastExtend_eq_of_nonneg (ha.trans hab) x]
  have h1 : fullHopfCole ε u a x - fullHopfCole ε u b x ≤
      |∫ t in a..b, deriv (fun s ↦ fullHopfCole ε u s x) t| := by
    rw [h_eq]; linarith [neg_le_abs (fullHopfCole ε u b x - fullHopfCole ε u a x)]
  have h2 : fullHopfCole ε u a x - fullHopfCole ε u b x ≤
      ∫ t in a..b, |deriv (fun s ↦ fullHopfCole ε u s x) t| ^ (1 : ℝ) := by
    simpa only [Real.rpow_one] using h1.trans (intervalIntegral.abs_integral_le_integral_abs hab)
  simpa only [Real.rpow_one] using h2.trans_eq (intervalIntegral_abs_rpow_smoothPastExtend
    (ε := ε) (μ := μ) (u₀ := u₀) (v₀ := v₀) (u := u) ha hab (p := 1) x)

private lemma parabolic_le_of_sub_const {T c₀ : ℝ} (hc₀ : c₀ ≤ 0) {u v : ℝ → ℝ → ℝ}
    (hu_c : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ))
    (hv_c : ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ univ))
    (hbd : BddAbove ((Function.uncurry (u - v)) '' (Icc 0 T ×ˢ univ)))
    (hu_cd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, ContDiffAt ℝ 2 (u t) x)
    (hv_cd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, ContDiffAt ℝ 2 (v t) x)
    (hu_dt : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hv_dt : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, DifferentiableAt ℝ (fun s ↦ v s x) t)
    (hpde : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x,
      deriv (fun s ↦ u s x) t - (deriv (deriv (u t)) x + c₀ * u t x) ≤
        deriv (fun s ↦ v s x) t - (deriv (deriv (v t)) x + c₀ * v t x))
    (h0 : ∀ x, u 0 x ≤ v 0 x) : ∀ t ∈ Icc 0 T, ∀ x, u t x ≤ v t x :=
  TauCeti.PDE.le_of_deriv_sub_mul_deriv_deriv_add_mul_deriv_add_mul_le_of_le_initial
    (a := fun _ _ ↦ 1) (b := fun _ _ ↦ 0) (c := fun _ _ ↦ c₀) (Lam := 1) (β := 0) (γ := 0)
    (fun _ _ _ ↦ zero_le_one) (fun _ _ x ↦ by nlinarith [sq_nonneg x])
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ hc₀) hu_c hv_c hbd hu_cd hv_cd hu_dt hv_dt
    (fun t ht x ↦ by simpa only [one_mul, zero_mul, add_zero] using hpde ht x) h0

/-- Case-1 counterexample for `\eqref{bd:dxphi}` globally on $(0, T) \times \mathbb{R}$: even
with the strengthened two-sided bound $|\varepsilon \partial_{xx}^2 \varphi_\varepsilon^0| \le C_0$,
$\|\partial_t \varphi_\varepsilon\|_{L^p((0, T) \times (-R, R))}^p \to \infty$ as $R \to \infty$
for every $T > 0$ and $1 \le p < \infty$. -/
theorem exists_counterexample_deriv_t_global_lp_diverges :
    ∃ (u₀ v₀ : ℝ → ℝ) (u v : ℝ → ℝ → ℝ),
      IsFullInitAssump 1 4 4 u₀ v₀ ∧
      (∀ x, |deriv (deriv (fun y ↦ Real.log (u₀ y))) x| ≤ 4) ∧
      IsDiffSol 1 4 u₀ v₀ u v ∧
      ∀ T > 0, ∀ p : ℝ, 1 ≤ p →
        Tendsto (fun R ↦ ∫ x in (-R)..R, ∫ t in (0 : ℝ)..T,
          |deriv (fun s ↦ fullHopfCole 1 u s x) t| ^ p) atTop atTop := by
  let u₀ : ℝ → ℝ := ceInit 1
  let v₀ : ℝ → ℝ := fun _ ↦ 1
  obtain ⟨hbd, hdu₀, _, hlog_dd, hce_dd⟩ := ceInit_derivs zero_lt_one
  have hAssump : IsFullInitAssump 1 4 4 u₀ v₀ :=
    isFullInitAssump_ceInit zero_lt_one le_rfl (by norm_num)
  obtain ⟨u, v, hsol, huv, hu_pos⟩ := exists_isDiffSol_of_bound_deriv (Cu := 1) (Cv := 1)
    zero_lt_one 4 hAssump.2.2.2.1 (fun x ↦ (hbd x).1.le)
    (fun x ↦ (abs_of_pos (hbd x).1).le.trans (hbd x).2.1) hdu₀
    contDiff_const (fun _ ↦ zero_lt_one) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
  have hu_pos' : ∀ t ≥ 0, ∀ x, 0 < u t x := hu_pos (fun x ↦ (hbd x).1)
  refine ⟨u₀, v₀, u, v, hAssump, fun x ↦ ?_, hsol, fun T hT p hp ↦ ?_⟩
  · rw [(hlog_dd x).deriv, abs_div, abs_neg, one_pow, abs_one, abs_of_pos (by positivity)]
    have h1 : 1 ≤ Real.sqrt (1 + x ^ 2) :=
      Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (by linarith [sq_nonneg x]))
    have hr1 : 1 ≤ (1 + x ^ 2) * Real.sqrt (1 + x ^ 2) := by nlinarith [sq_nonneg x]
    exact ((div_le_one (by positivity : 0 < (1 + x ^ 2) * Real.sqrt (1 + x ^ 2))).mpr hr1).trans
      (by norm_num)
  · let W : ℝ → ℝ → ℝ := fun t x ↦ u₀ x * Real.exp (-2 * t)
    obtain ⟨M, hM⟩ := hsol.2.2.2.1 T hT
    have hcomp : ∀ t ∈ Icc 0 T, ∀ x, u t x ≤ W t x :=
      parabolic_le_of_sub_const (c₀ := -3) (by norm_num)
        (hsol.1.mono (Set.prod_mono Icc_subset_Ici_self Subset.rfl))
        ((hAssump.2.2.2.1.continuous.comp continuous_snd).mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_fst))).continuousOn
        ⟨M + 1, by
          rintro _ ⟨⟨t, x⟩, ht, rfl⟩
          have h1 := (abs_le.mp (hM t ht.1 x).1).2
          have h2 : 0 ≤ W t x := mul_nonneg (hbd x).1.le (Real.exp_pos _).le
          dsimp only [Function.uncurry, Pi.sub_apply]; linarith⟩
        (fun t ht x ↦ (hsol.2.2.2.2 t ht.1 x).2.1)
        (fun t _ x ↦ (hAssump.2.2.2.1.contDiffAt).mul contDiffAt_const)
        (fun t ht x ↦ (hsol.2.2.2.2 t ht.1 x).1)
        (fun t _ x ↦ (((hasDerivAt_id t).const_mul (-2)).exp.const_mul (u₀ x)).differentiableAt)
        (fun t ht x ↦ by
          have hpde := (hsol.2.2.2.2 t ht.1 x).2.2.2.2.1
          have huv_bd := huv t ht.1.le x
          have hP_u : deriv (fun s ↦ u s x) t - (deriv (deriv (u t)) x + -3 * u t x) ≤ 0 := by
            rw [show deriv (fun s ↦ u s x) t - (deriv (deriv (u t)) x + -3 * u t x) =
                u t x * (v t x - 1) by linarith]
            exact mul_nonpos_of_nonneg_of_nonpos huv_bd.1 (by linarith [huv_bd.2.2.2])
          have hW_dt : deriv (fun s ↦ W s x) t = -2 * W t x :=
            ((((hasDerivAt_id t).const_mul (-2)).exp.const_mul (u₀ x)).congr_deriv
              (by dsimp only [W, id_eq]; ring)).deriv
          have hW_dd : deriv (deriv (W t)) x = deriv (deriv u₀) x * Real.exp (-2 * t) := by
            rw [show deriv (W t) = fun y ↦ deriv u₀ y * Real.exp (-2 * t) from
              funext fun y ↦ deriv_mul_const_field (Real.exp (-2 * t)),
              deriv_mul_const_field (Real.exp (-2 * t))]
          have hP_W : 0 ≤ deriv (fun s ↦ W s x) t - (deriv (deriv (W t)) x + -3 * W t x) := by
            rw [hW_dt, hW_dd, show -2 * W t x - (deriv (deriv u₀) x * Real.exp (-2 * t) +
                -3 * W t x) = (u₀ x - deriv (deriv u₀) x) * Real.exp (-2 * t) by
              dsimp only [W]; ring]
            exact mul_nonneg (sub_nonneg.mpr (hce_dd rfl x)) (Real.exp_pos _).le
          exact hP_u.trans hP_W)
        (fun x ↦ by dsimp only [W]; rw [(hsol.2.2.1 x).1, mul_zero, Real.exp_zero, mul_one])
    let u_ext := smoothPastExtend 1 4 u₀ v₀ u
    have hext := hsol.isSmoothHopfColeSol_smoothPastExtend hAssump
    have h_inner_ge : ∀ x,
        T ≤ ∫ t in (0 : ℝ)..T, |deriv (fun s ↦ fullHopfCole 1 u_ext s x) t| ^ p := fun x ↦ by
      have h_uT : u T x ≤ u₀ x * Real.exp (-2 * T) := hcomp T ⟨hT.le, le_rfl⟩ x
      have h_log : fullHopfCole 1 u T x - fullHopfCole 1 u 0 x ≤ -2 * T := by
        simp only [fullHopfCole_def, one_mul, (hsol.2.2.1 x).1]
        rw [← Real.log_div (hu_pos' T hT.le x).ne' (hbd x).1.ne']
        exact (Real.log_le_log (div_pos (hu_pos' T hT.le x) (hbd x).1)
          ((div_le_iff₀ (hbd x).1).mpr (by linarith))).trans_eq (Real.log_exp _)
      have h_abs : 2 * T ≤ ∫ t in (0 : ℝ)..T, |deriv (fun s ↦ fullHopfCole 1 u_ext s x) t| := by
        linarith [sub_le_integral_abs_deriv_t zero_lt_one hsol hAssump le_rfl hT.le x]
      have hψ_sl : ContinuousOn
          (fun t ↦ |deriv (fun s ↦ fullHopfCole 1 u_ext s x) t|) (Icc 0 T) :=
        (hext.2.1.comp (s := Icc 0 T)
          (continuous_id.prodMk (continuous_const (y := x))).continuousOn
          fun t ht ↦ ⟨ht.1, mem_univ x⟩).abs
      have hψ_int : IntervalIntegrable
          (fun t ↦ |deriv (fun s ↦ fullHopfCole 1 u_ext s x) t|) volume 0 T :=
        hψ_sl.intervalIntegrable_of_Icc hT.le
      have hψp_int : IntervalIntegrable
          (fun t ↦ |deriv (fun s ↦ fullHopfCole 1 u_ext s x) t| ^ p) volume 0 T :=
        (hψ_sl.rpow_const fun _ _ ↦ Or.inr (by linarith)).intervalIntegrable_of_Icc hT.le
      have hm : ∫ t in (0 : ℝ)..T, |deriv (fun s ↦ fullHopfCole 1 u_ext s x) t| ≤
          T + ∫ t in (0 : ℝ)..T, |deriv (fun s ↦ fullHopfCole 1 u_ext s x) t| ^ p := by
        calc ∫ t in (0 : ℝ)..T, |deriv (fun s ↦ fullHopfCole 1 u_ext s x) t|
            ≤ ∫ t in (0 : ℝ)..T,
                ((1 : ℝ) + |deriv (fun s ↦ fullHopfCole 1 u_ext s x) t| ^ p) :=
              intervalIntegral.integral_mono_on (μ := volume) hT.le hψ_int
                (intervalIntegrable_const.add hψp_int) fun t _ ↦ le_one_add_rpow (abs_nonneg _) hp
          _ = T + ∫ t in (0 : ℝ)..T, |deriv (fun s ↦ fullHopfCole 1 u_ext s x) t| ^ p := by
              rw [intervalIntegral.integral_add intervalIntegrable_const hψp_int,
                intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
      linarith
    have h_outer_ge : ∀ R ≥ (0 : ℝ), 2 * T * R ≤ ∫ x in (-R)..R, ∫ t in (0 : ℝ)..T,
        |deriv (fun s ↦ fullHopfCole 1 u_ext s x) t| ^ p := fun R _ ↦ by
      have hm := intervalIntegral.integral_mono_on (μ := volume) (by linarith : -R ≤ R)
        intervalIntegrable_const ((continuousOn_intervalIntegral_box_x hT.le (by linarith : -R ≤ R)
          ((hext.2.1.mono (Set.prod_mono Icc_subset_Ici_self (subset_univ _))).abs.rpow_const
            fun _ _ ↦ Or.inr (by linarith))).intervalIntegrable_of_Icc (by linarith))
        fun x _ ↦ h_inner_ge x
      rw [intervalIntegral.integral_const, smul_eq_mul] at hm
      exact hm.trans_eq' (by ring)
    rw [show (fun R ↦ ∫ x in (-R)..R, ∫ t in (0 : ℝ)..T,
      |deriv (fun s ↦ fullHopfCole 1 u s x) t| ^ p) =
        fun R ↦ ∫ x in (-R)..R, ∫ t in (0 : ℝ)..T, |deriv (fun s ↦ fullHopfCole 1 u_ext s x) t| ^ p
      from funext fun R ↦ integral_congr_smoothPastExtend (ε := 1) (μ := 4)
        (u₀ := u₀) (v₀ := v₀) (fun y ↦ y ^ p) hT.le]
    exact tendsto_atTop_mono' atTop (eventually_ge_atTop 0 |>.mono h_outer_ge)
      ((tendsto_const_mul_atTop_of_pos (by positivity : 0 < 2 * T)).mpr tendsto_id)

private lemma heatCauchyPotential_ceInit_bounds {δ : ℝ} (hδ0 : 0 < δ) (_hδ1 : δ ≤ 1)
    {u v : ℝ → ℝ → ℝ} (hsol : IsDiffSol 1 1 (ceInit δ) (fun _ ↦ 1) u v)
    (huv : ∀ t ≥ 0, ∀ x, 0 ≤ u t x ∧ u t x ≤ 1 ∧ 0 < v t x ∧ v t x ≤ 1) :
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      Real.exp (-t) * heatCauchyPotential (ceInit δ) t x ≤ u t x ∧
        u t x ≤ heatCauchyPotential (ceInit δ) t x := by
  obtain ⟨hce_c, hnorm_ce⟩ := ceInit_continuous_norm_le hδ0
  let H : ℝ → ℝ → ℝ := heatCauchyPotential (ceInit δ)
  let W : ℝ → ℝ → ℝ := fun t x ↦ Real.exp (-t) * H t x
  have hH_bd : ∀ t x, |H t x| ≤ 1 := fun t x ↦ by
    simpa [Real.norm_eq_abs] using norm_heatCauchyPotential_le hnorm_ce t x
  have hH_c : Continuous fun q : ℝ × ℝ ↦ H q.1 q.2 := continuous_heatCauchyPotential hce_c hnorm_ce
  have hH_cd : ∀ ⦃t⦄, t ∈ Ioo (0 : ℝ) 1 → ∀ x, ContDiffAt ℝ 2 (H t) x := fun t ht x ↦ by
    dsimp only [H]; rw [heatCauchyPotential_eq_convolution_fun _ ht.1]
    exact ((contDiff_heatKernel_convolution ht.1 (ae_of_all _ hnorm_ce)).of_le
      (by norm_cast)).contDiffAt
  have hH_deriv : ∀ ⦃t⦄, t ∈ Ioo (0 : ℝ) 1 → ∀ x,
      HasDerivAt (fun s ↦ H s x) (deriv (deriv (H t)) x) t := fun t ht x ↦ by
    have hd := hasDerivAt_heatCauchyPotential_of_ae_norm_le (ae_of_all _ hnorm_ce) ht.1 x
    rwa [InnerProductSpace.laplacian_eq_iteratedDeriv_real, iteratedDeriv_succ,
      iteratedDeriv_one] at hd
  obtain ⟨M, hM⟩ := hsol.2.2.2.1 1 zero_lt_one
  have h_upper : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, u t x ≤ H t x :=
    parabolic_le_of_sub_const le_rfl (hsol.1.mono (Set.prod_mono Icc_subset_Ici_self Subset.rfl))
      hH_c.continuousOn
      ⟨M + 1, by
        rintro _ ⟨⟨t, x⟩, ht, rfl⟩
        have h1 := (abs_le.mp (hM t ht.1 x).1).2; have h2 := (abs_le.mp (hH_bd t x)).1
        dsimp only [Function.uncurry, Pi.sub_apply]; linarith⟩
      (fun t ht x ↦ (hsol.2.2.2.2 t ht.1 x).2.1) hH_cd (fun t ht x ↦ (hsol.2.2.2.2 t ht.1 x).1)
      (fun t ht x ↦ (hH_deriv ht x).differentiableAt)
      (fun t ht x ↦ by
        have hpde := (hsol.2.2.2.2 t ht.1 x).2.2.2.2.1; have huv_t := huv t ht.1.le x
        rw [(hH_deriv ht x).deriv, show deriv (fun s ↦ u s x) t - (deriv (deriv (u t)) x +
            0 * u t x) = u t x * (v t x - 1) by linarith,
          show deriv (deriv (H t)) x - (deriv (deriv (H t)) x + 0 * H t x) = 0 by ring]
        exact mul_nonpos_of_nonneg_of_nonpos huv_t.1 (by linarith [huv_t.2.2.2]))
      (fun x ↦ by dsimp only [H]; rw [(hsol.2.2.1 x).1, heatCauchyPotential_zero])
  have h_lower : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, W t x ≤ u t x :=
    parabolic_le_of_sub_const (c₀ := -1) (by norm_num)
      ((Real.continuous_exp.comp continuous_fst.neg).mul hH_c).continuousOn
      (hsol.1.mono (Set.prod_mono Icc_subset_Ici_self Subset.rfl))
      ⟨1 + M, by
        rintro _ ⟨⟨t, x⟩, ht, rfl⟩
        have he : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1.1])
        have h1 : W t x ≤ 1 := by nlinarith [Real.exp_pos (-t), abs_le.mp (hH_bd t x)]
        have h2 := (abs_le.mp (hM t ht.1 x).1).1
        dsimp only [Function.uncurry, Pi.sub_apply]; linarith⟩
      (fun t ht x ↦ contDiffAt_const.mul (hH_cd ht x)) (fun t ht x ↦ (hsol.2.2.2.2 t ht.1 x).2.1)
      (fun t ht x ↦ ((hasDerivAt_neg t).exp.mul (hH_deriv ht x)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl) |>.differentiableAt)
      (fun t ht x ↦ (hsol.2.2.2.2 t ht.1 x).1)
      (fun t ht x ↦ by
        have hpde := (hsol.2.2.2.2 t ht.1 x).2.2.2.2.1; have huv_t := huv t ht.1.le x
        have hW_dt : deriv (fun s ↦ W s x) t = -W t x + Real.exp (-t) * deriv (deriv (H t)) x :=
          (((hasDerivAt_neg t).exp.mul (hH_deriv ht x)).congr_of_eventuallyEq
            (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by dsimp only [W]; ring)).deriv
        have hW_dd : deriv (deriv (W t)) x = Real.exp (-t) * deriv (deriv (H t)) x := by
          rw [show deriv (W t) = fun y ↦ Real.exp (-t) * deriv (H t) y from
            funext fun y ↦ deriv_const_mul_field (Real.exp (-t)),
            deriv_const_mul_field (Real.exp (-t))]
        rw [show deriv (fun s ↦ W s x) t - (deriv (deriv (W t)) x + -1 * W t x) = 0 by
            rw [hW_dt, hW_dd]; ring,
          show deriv (fun s ↦ u s x) t - (deriv (deriv (u t)) x + -1 * u t x) = u t x * v t x by
            linarith]
        exact mul_nonneg huv_t.1 huv_t.2.2.1.le)
      (fun x ↦ by dsimp only [W, H]; rw [(hsol.2.2.1 x).1, heatCauchyPotential_zero, neg_zero,
        Real.exp_zero, one_mul])
  exact fun t ht x ↦ ⟨h_lower t ht x, h_upper t ht x⟩

private lemma heatCauchyPotential_ceInit_lower {δ t : ℝ} (hδ0 : 0 < δ) (_ht : 0 ≤ t) (x : ℝ) :
    1 - δ - |x| - √t * (heatKernelMoment ℝ 1 : ℝ) ≤ heatCauchyPotential (ceInit δ) t x := by
  obtain ⟨hcd, hnorm_ce⟩ := ceInit_continuous_norm_le hδ0
  have hint1 := (integrable_heatKernel (E := ℝ) zero_lt_one).const_mul (1 - δ - |x|)
  have hint2 :=
    (integrable_norm_rpow_mul_heatKernel (E := ℝ) zero_lt_one zero_le_one).const_mul (√t)
  have hm := integral_mono (hint1.sub hint2) (by
    simpa [smul_eq_mul] using
      integrable_heatKernel_one_smul_sub_smul_of_norm_le hcd hnorm_ce x (√t))
    fun y ↦ by
      have h1 : Real.sqrt (δ ^ 2 + (x - √t * y) ^ 2) ≤ δ + |x - √t * y| :=
        Real.sqrt_le_iff.mpr ⟨by positivity, by
          rw [← sq_abs (x - √t * y)]; nlinarith [abs_nonneg (x - √t * y), hδ0]⟩
      have h2 : |x - √t * y| ≤ |x| + √t * |y| :=
        (abs_sub _ _).trans_eq (by rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)])
      have hexp_ge : 1 - (δ + |x| + √t * |y|) ≤ ceInit δ (x - √t * y) := by
        have h3 := Real.add_one_le_exp (-Real.sqrt (δ ^ 2 + (x - √t * y) ^ 2))
        dsimp only [ceInit]; linarith
      dsimp only [Pi.sub_apply]
      rw [Real.norm_eq_abs, Real.rpow_one]
      exact (mul_le_mul_of_nonneg_left hexp_ge
        (heatKernel_pos zero_lt_one y).le).trans_eq' (by ring)
  dsimp only [Pi.sub_apply] at hm
  have hmom : (∫ y : ℝ, ‖y‖ ^ (1 : ℝ) * heatKernel 1 y) = (heatKernelMoment ℝ 1 : ℝ) := by
    simpa only [NNReal.coe_one] using (coe_heatKernelMoment (E := ℝ) 1).symm
  rw [integral_sub hint1 hint2, integral_const_mul, integral_const_mul,
    integral_heatKernel zero_lt_one, mul_one, hmom] at hm
  simpa [heatCauchyPotential_def, smul_eq_mul] using hm

private lemma heatCauchyPotential_ceInit_upper {δ r s A x : ℝ} (hδ0 : 0 < δ) (hr : 0 < r)
    (hA : 1 ≤ A) (hAr : 4 * A * r ≤ 1) (hx : |x| ≤ r) (hs : s = (A * r) ^ 2) :
    heatCauchyPotential (ceInit δ) s x ≤ 1 - (1 / 2 : ℝ) * heatKernel (1 : ℝ) (3 : ℝ) * A * r := by
  have hbd := (ceInit_derivs hδ0).1
  obtain ⟨hcd, hnorm_ce⟩ := ceInit_continuous_norm_le hδ0
  let c : ℝ := (1 / 2 : ℝ) * A * r * heatKernel (1 : ℝ) (3 : ℝ)
  have hint_ind : Integrable (indicator (Icc (2 : ℝ) 3) fun _ ↦ c) :=
    (integrable_indicator_iff measurableSet_Icc).mpr continuousOn_const.integrableOn_Icc
  have hm := integral_mono (by
    simpa [smul_eq_mul] using
      integrable_heatKernel_one_smul_sub_smul_of_norm_le hcd hnorm_ce x (√s))
    ((integrable_heatKernel (E := ℝ) zero_lt_one).sub hint_ind) fun y ↦ by
      have hhk_pos := heatKernel_pos zero_lt_one y
      dsimp only [Pi.sub_apply]
      by_cases hy : y ∈ Icc (2 : ℝ) 3
      · rw [indicator_of_mem hy, (show √s = A * r by rw [hs, Real.sqrt_sq (by positivity)])]
        have hAr_nn : 0 ≤ A * r := mul_nonneg (by linarith) hr.le
        have h_2Ar : 2 * (A * r) ≤ A * r * y :=
          (mul_le_mul_of_nonneg_left hy.1 hAr_nn).trans_eq' (by ring)
        have h_3Ar : A * r * y ≤ 3 * (A * r) :=
          (mul_le_mul_of_nonneg_left hy.2 hAr_nn).trans_eq (by ring)
        have h_xr : x ≤ A * r := (abs_le.mp hx).2.trans (le_mul_of_one_le_left hr.le hA)
        have h_xr' : |x| ≤ A * r := hx.trans (le_mul_of_one_le_left hr.le hA)
        have hz_lo : A * r ≤ |x - A * r * y| := by
          rw [abs_sub_comm]; exact (by linarith : A * r ≤ A * r * y - x).trans (le_abs_self _)
        have hz_hi : |x - A * r * y| ≤ 1 := by
          have h1 : |x - A * r * y| ≤ |x| + |A * r * y| := abs_sub _ _
          have h2 : |A * r * y| = A * r * y :=
            abs_of_nonneg (mul_nonneg hAr_nn (by linarith [hy.1]))
          linarith
        have hexp_le : ceInit δ (x - A * r * y) ≤ 1 - (1 / 2 : ℝ) * A * r := by
          have h1 : ceInit δ (x - A * r * y) ≤ Real.exp (-|x - A * r * y|) := by
            apply Real.exp_le_exp.mpr; apply neg_le_neg
            rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
          have h2 : Real.exp (-|x - A * r * y|) ≤ (1 + |x - A * r * y|)⁻¹ := by
            rw [Real.exp_neg]
            exact inv_anti₀ (by linarith [abs_nonneg (x - A * r * y)])
              (by linarith [Real.add_one_le_exp |x - A * r * y|])
          have h3 : (1 + |x - A * r * y|)⁻¹ ≤ 1 - |x - A * r * y| / 2 :=
            (inv_le_iff_one_le_mul₀ (by linarith [abs_nonneg (x - A * r * y)])).mpr
              (by nlinarith [abs_nonneg (x - A * r * y)])
          linarith
        have hhk3 : heatKernel (1 : ℝ) (3 : ℝ) ≤ heatKernel 1 y :=
          heatKernel_le_heatKernel_of_norm_le zero_lt_one (by
            rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith [hy.1]),
              abs_of_nonneg (by norm_num)]; exact hy.2)
        have hmul := mul_le_mul_of_nonneg_left hexp_le hhk_pos.le
        rw [mul_sub, mul_one, mul_comm (heatKernel 1 y)] at hmul
        have hdrop := mul_le_mul_of_nonneg_left hhk3 (by positivity : 0 ≤ (1 / 2 : ℝ) * A * r)
        dsimp only [c]; linarith
      · rw [indicator_of_notMem hy, sub_zero]
        exact (mul_le_mul_of_nonneg_left (hbd _).2.1 hhk_pos.le).trans_eq (mul_one _)
  dsimp only [Pi.sub_apply] at hm
  rw [integral_sub (integrable_heatKernel (E := ℝ) zero_lt_one) hint_ind,
    integral_heatKernel zero_lt_one,
    integral_indicator measurableSet_Icc, setIntegral_const, Measure.real_def,
    Real.volume_Icc] at hm
  simp only [show (3 : ℝ) - 2 = 1 by ring, ENNReal.ofReal_one, ENNReal.toReal_one,
    smul_eq_mul, one_mul, c] at hm
  simpa [heatCauchyPotential_def, smul_eq_mul] using hm.trans_eq (by ring)

private lemma ceInit_dyadic_block_lower {δ p r : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {u v : ℝ → ℝ → ℝ} (hsol : IsDiffSol 1 1 (ceInit δ) (fun _ ↦ 1) u v)
    (hu_pos : ∀ t ≥ 0, ∀ x, 0 < u t x)
    (hcomp : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      Real.exp (-t) * heatCauchyPotential (ceInit δ) t x ≤ u t x ∧
        u t x ≤ heatCauchyPotential (ceInit δ) t x)
    (hp : 3 ≤ p) (hr0 : 0 < r) (_hδr : δ ≤ r)
    (h_small1 : (2 + (heatKernelMoment ℝ 1 : ℝ)) * r ≤ 1 / 2)
    (h_small2 : 4 * max 4 ((6 + 2 * (heatKernelMoment ℝ 1 : ℝ)) /
      ((1 / 2 : ℝ) * heatKernel (1 : ℝ) (3 : ℝ))) * r ≤ 1) :
    let A : ℝ := max 4 ((6 + 2 * (heatKernelMoment ℝ 1 : ℝ)) /
      ((1 / 2 : ℝ) * heatKernel (1 : ℝ) (3 : ℝ)))
    let u_ext := smoothPastExtend 1 1 (ceInit δ) (fun _ ↦ 1) u
    1 / (2 * (2 * (A ^ 2 - 1)) ^ (p - 1)) ≤
      ∫ x in (-r)..r, ∫ t in (r ^ 2)..((A * r) ^ 2),
        |deriv (fun s ↦ fullHopfCole 1 u_ext s x) t| ^ p := by
  intro A u_ext
  let C_hk : ℝ := (heatKernelMoment ℝ 1 : ℝ)
  let c_hk : ℝ := (1 / 2 : ℝ) * heatKernel (1 : ℝ) (3 : ℝ)
  have hc_hk_pos : 0 < c_hk := mul_pos (by norm_num) (heatKernel_pos zero_lt_one (3 : ℝ))
  have hA4 : 4 ≤ A := le_max_left _ _
  have hA2_pos : 0 < A ^ 2 - 1 := by nlinarith
  have hAc : 6 + 2 * C_hk ≤ c_hk * A :=
    (div_le_iff₀ hc_hk_pos).mp (le_max_right 4 _) |>.trans_eq (mul_comm A c_hk)
  have hAr1 : 4 * (A * r) ≤ 1 := by simpa [A, mul_assoc] using h_small2
  have hAr_le : A * r ≤ 1 / 4 := by linarith
  have hAr_nn : 0 ≤ A * r := mul_nonneg (by linarith) hr0.le
  have h2r : 2 * r ≤ (2 + C_hk) * r :=
    mul_le_mul_of_nonneg_right (by linarith [NNReal.coe_nonneg (heatKernelMoment ℝ 1)]) hr0.le
  have hr1 : r ≤ 1 := by linarith
  have ht0_1 : r ^ 2 ∈ Icc (0 : ℝ) 1 := ⟨sq_nonneg r, by nlinarith⟩
  have ht1_1 : (A * r) ^ 2 ∈ Icc (0 : ℝ) 1 := ⟨sq_nonneg _, by nlinarith [hAr_le, hAr_nn]⟩
  have h_le_t : r ^ 2 ≤ (A * r) ^ 2 := by nlinarith
  have hAssump := isFullInitAssump_ceInit hδ0 hδ1 zero_lt_one
  have hext := hsol.isSmoothHopfColeSol_smoothPastExtend hAssump
  let K : ℝ := (2 * (A ^ 2 - 1) * r)⁻¹
  have hK_pos : 0 < K := inv_pos.mpr (by positivity)
  have h_in : ∀ x ∈ Icc (-r) r,
      1 / (2 * (2 * (A ^ 2 - 1)) ^ (p - 1)) * r ^ (2 - p) ≤
        ∫ t in (r ^ 2)..((A * r) ^ 2), |deriv (fun s ↦ fullHopfCole 1 u_ext s x) t| ^ p :=
    fun x hx ↦ by
      have hx_abs : |x| ≤ r := abs_le.mpr hx
      have hH_lo : 1 - (2 + C_hk) * r ≤ heatCauchyPotential (ceInit δ) (r ^ 2) x := by
        have h1 := heatCauchyPotential_ceInit_lower hδ0 (sq_nonneg r) x
        rw [Real.sqrt_sq hr0.le] at h1; dsimp only [C_hk]; linarith
      have hH_lo_pos : 0 < heatCauchyPotential (ceInit δ) (r ^ 2) x := by linarith
      have h_log_lo : -(5 + 2 * C_hk) * r ≤ fullHopfCole 1 u (r ^ 2) x := by
        have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hH_lo_pos)
        rw [Real.log_inv] at hinv
        have hsub : (heatCauchyPotential (ceInit δ) (r ^ 2) x)⁻¹ - 1 ≤ 2 * (2 + C_hk) * r := by
          rw [show (heatCauchyPotential (ceInit δ) (r ^ 2) x)⁻¹ - 1 =
              (1 - heatCauchyPotential (ceInit δ) (r ^ 2) x) /
                heatCauchyPotential (ceInit δ) (r ^ 2) x by field_simp [hH_lo_pos.ne'],
            div_le_iff₀ hH_lo_pos]; nlinarith
        have h1 := Real.log_le_log (mul_pos (Real.exp_pos _) hH_lo_pos) (hcomp (r ^ 2) ht0_1 x).1
        rw [Real.log_mul (Real.exp_pos _).ne' hH_lo_pos.ne', Real.log_exp] at h1
        have hr2_le : r ^ 2 ≤ r := by nlinarith
        simp only [fullHopfCole_def, one_mul]; linarith
      have hH_hi := heatCauchyPotential_ceInit_upper hδ0 hr0 (A := A) (by linarith) (by linarith)
        hx_abs rfl
      have h_log_hi : fullHopfCole 1 u ((A * r) ^ 2) x ≤ -(6 + 2 * C_hk) * r := by
        have hu_le := (hcomp ((A * r) ^ 2) ht1_1 x).2
        have h1 := Real.log_le_log (hu_pos _ (sq_nonneg _) x) hu_le
        have h2 := Real.log_le_sub_one_of_pos ((hu_pos _ (sq_nonneg _) x).trans_le hu_le)
        dsimp only [c_hk] at hAc
        have hAc' := mul_le_mul_of_nonneg_right hAc hr0.le
        simp only [fullHopfCole_def, one_mul]; linarith
      have h_abs : r ≤ ∫ t in (r ^ 2)..((A * r) ^ 2),
          |deriv (fun s ↦ fullHopfCole 1 u_ext s x) t| := by
        linarith [sub_le_integral_abs_deriv_t zero_lt_one hsol hAssump (sq_nonneg r) h_le_t x]
      have hψ_sl : ContinuousOn
          (fun t ↦ |deriv (fun s ↦ fullHopfCole 1 u_ext s x) t|) (Icc (r ^ 2) ((A * r) ^ 2)) :=
        (hext.2.1.comp (s := Icc (r ^ 2) ((A * r) ^ 2))
          (continuous_id.prodMk (continuous_const (y := x))).continuousOn
          fun t ht ↦ ⟨(sq_nonneg r).trans ht.1, mem_univ x⟩).abs
      have hψ_int : IntervalIntegrable
          (fun t ↦ |deriv (fun s ↦ fullHopfCole 1 u_ext s x) t|)
          volume (r ^ 2) ((A * r) ^ 2) :=
        hψ_sl.intervalIntegrable_of_Icc h_le_t
      have hip : IntervalIntegrable
          (fun t ↦ |deriv (fun s ↦ fullHopfCole 1 u_ext s x) t| ^ p)
          volume (r ^ 2) ((A * r) ^ 2) :=
        (hψ_sl.rpow_const fun _ _ ↦ Or.inr (by linarith)).intervalIntegrable_of_Icc
          (μ := volume) h_le_t
      have hm := intervalIntegral.integral_mono_on (μ := volume) h_le_t hψ_int
        (intervalIntegrable_const.add (hip.div_const (K ^ (p - 1))))
        fun t _ ↦ le_add_rpow_div (abs_nonneg _) hK_pos (by linarith)
      rw [intervalIntegral.integral_add intervalIntegrable_const (hip.div_const _),
        intervalIntegral.integral_const, intervalIntegral.integral_div, smul_eq_mul] at hm
      have hK_len : ((A * r) ^ 2 - r ^ 2) * K = r / 2 := by
        dsimp only [K]; field_simp [hA2_pos.ne', hr0.ne']
      have h_mul_ge := (le_div_iff₀ (Real.rpow_pos_of_pos hK_pos (p - 1))).mp (by linarith :
        r / 2 ≤ (∫ t in (r ^ 2)..((A * r) ^ 2),
          |deriv (fun s ↦ fullHopfCole 1 u_ext s x) t| ^ p) / K ^ (p - 1))
      have hK_eq : K ^ (p - 1) = (2 * (A ^ 2 - 1)) ^ (-(p - 1)) * r ^ (-(p - 1)) := by
        dsimp only [K]
        rw [Real.inv_rpow (by positivity), Real.mul_rpow (by positivity) hr0.le, mul_inv,
          ← Real.rpow_neg (by positivity), ← Real.rpow_neg hr0.le]
      have h_pow_eq : r / 2 * K ^ (p - 1) =
          1 / (2 * (2 * (A ^ 2 - 1)) ^ (p - 1)) * r ^ (2 - p) := by
        rw [hK_eq, show r / 2 * ((2 * (A ^ 2 - 1)) ^ (-(p - 1)) * r ^ (-(p - 1))) =
            1 / 2 * (2 * (A ^ 2 - 1)) ^ (-(p - 1)) * (r ^ (-(p - 1)) * r) by ring,
          ← Real.rpow_add_one hr0.ne', Real.rpow_neg (by positivity),
          show -(p - 1) + 1 = 2 - p by ring]; ring
      rw [← h_pow_eq]
      exact h_mul_ge
  have hm_x : (r - -r) * (1 / (2 * (2 * (A ^ 2 - 1)) ^ (p - 1)) * r ^ (2 - p)) ≤
      ∫ x in (-r)..r, ∫ t in (r ^ 2)..((A * r) ^ 2),
        |deriv (fun s ↦ fullHopfCole 1 u_ext s x) t| ^ p := by
    have hbox : ContinuousOn (fun q : ℝ × ℝ ↦
        |deriv (fun s ↦ fullHopfCole 1 u_ext s q.2) q.1| ^ p)
        (Icc (r ^ 2) ((A * r) ^ 2) ×ˢ Icc (-r) r) :=
      (hext.2.1.mono (Set.prod_mono
        (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr (sq_nonneg r)))
        (subset_univ _))).abs.rpow_const fun _ _ ↦ Or.inr (by linarith)
    have hm_raw := intervalIntegral.integral_mono_on (μ := volume) (by linarith : -r ≤ r)
      intervalIntegrable_const
      ((continuousOn_intervalIntegral_box_x h_le_t (by linarith : -r ≤ r)
        hbox).intervalIntegrable_of_Icc (by linarith)) h_in
    rw [intervalIntegral.integral_const, smul_eq_mul] at hm_raw
    exact hm_raw
  have h_r3p : 1 ≤ r ^ (3 - p) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hr0 hr1 (show 3 - p ≤ 0 by linarith)
  have h_c_nn : 0 ≤ 1 / (2 * (2 * (A ^ 2 - 1)) ^ (p - 1)) * r ^ (3 - p) := by positivity
  have hrp : r * r ^ (2 - p) = r ^ (3 - p) := by
    rw [mul_comm, ← Real.rpow_add_one hr0.ne', show 2 - p + 1 = 3 - p by ring]
  have h1 : 1 / (2 * (2 * (A ^ 2 - 1)) ^ (p - 1)) ≤
      1 / (2 * (2 * (A ^ 2 - 1)) ^ (p - 1)) * r ^ (3 - p) :=
    le_mul_of_one_le_right (by positivity) h_r3p
  have h2 : (r - -r) * (1 / (2 * (2 * (A ^ 2 - 1)) ^ (p - 1)) * r ^ (2 - p)) =
      2 * (1 / (2 * (2 * (A ^ 2 - 1)) ^ (p - 1)) * r ^ (3 - p)) := by rw [← hrp]; ring
  calc 1 / (2 * (2 * (A ^ 2 - 1)) ^ (p - 1))
      ≤ 1 / (2 * (2 * (A ^ 2 - 1)) ^ (p - 1)) * r ^ (3 - p) := h1
    _ ≤ 2 * (1 / (2 * (2 * (A ^ 2 - 1)) ^ (p - 1)) * r ^ (3 - p)) := by linarith
    _ = (r - -r) * (1 / (2 * (2 * (A ^ 2 - 1)) ^ (p - 1)) * r ^ (2 - p)) := h2.symm
    _ ≤ ∫ x in (-r)..r, ∫ t in (r ^ 2)..((A * r) ^ 2),
          |deriv (fun s ↦ fullHopfCole 1 u_ext s x) t| ^ p := hm_x

/-- Case-1 counterexample for `\eqref{bd:dxphi}` locally on $(0, 1) \times (-1, 1)$ when $p \ge 3$:
under `IsFullInitAssump` alone (where `\eqref{assumption3}` constrains
$\varepsilon \partial_{xx}^2 \varphi_\varepsilon^0$ only from above), no uniform-in-initial-data
$L^p((0, 1) \times (-1, 1))$ bound on $\partial_t \varphi_\varepsilon$ holds for any $p \ge 3$. -/
theorem exists_counterexample_deriv_t_local_lp_ge_three_unbounded :
    ∃ (u₀ : ℝ → ℝ → ℝ) (v₀ : ℝ → ℝ),
      (∀ δ ∈ Ioc (0 : ℝ) 1, IsFullInitAssump 1 1 4 (u₀ δ) v₀) ∧
      ∀ p : ℝ, 3 ≤ p → ∀ M : ℝ, ∃ δ ∈ Ioc (0 : ℝ) 1, ∃ u v,
        IsDiffSol 1 1 (u₀ δ) v₀ u v ∧
        M < ∫ x in (-1 : ℝ)..1, ∫ t in (0 : ℝ)..1,
          |deriv (fun s ↦ fullHopfCole 1 u s x) t| ^ p := by
  let u₀ : ℝ → ℝ → ℝ := ceInit
  let v₀ : ℝ → ℝ := fun _ ↦ 1
  refine ⟨u₀, v₀, fun δ hδ ↦ isFullInitAssump_ceInit hδ.1 hδ.2 zero_lt_one, fun p hp M ↦ ?_⟩
  let C_hk : ℝ := (heatKernelMoment ℝ 1 : ℝ)
  let c_hk : ℝ := (1 / 2 : ℝ) * heatKernel (1 : ℝ) (3 : ℝ)
  have hc_hk_pos : 0 < c_hk := mul_pos (by norm_num) (heatKernel_pos zero_lt_one (3 : ℝ))
  let A : ℝ := max 4 ((6 + 2 * C_hk) / c_hk)
  have hA4 : 4 ≤ A := le_max_left _ _
  have hA_pos : 0 < A := by linarith
  have hA2_pos : 0 < A ^ 2 - 1 := by nlinarith
  let c_blk : ℝ := 1 / (2 * (2 * (A ^ 2 - 1)) ^ (p - 1))
  have hc_blk_pos : 0 < c_blk := by positivity
  let r_max : ℝ := min (1 / (4 * A)) (1 / (2 * (2 + C_hk)))
  have hr_max_pos : 0 < r_max := lt_min (by positivity) (by positivity)
  have hr_max_lt1 : r_max ≤ 1 / 16 := (min_le_left _ _).trans (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
  obtain ⟨N, hN⟩ := exists_nat_gt (max M 0 / c_blk)
  let δ : ℝ := r_max / A ^ N
  have hδ0 : 0 < δ := div_pos hr_max_pos (pow_pos hA_pos N)
  have hδ1 : δ ≤ 1 := (div_le_self hr_max_pos.le (one_le_pow₀ (by linarith))).trans (by linarith)
  have hAssump := isFullInitAssump_ceInit hδ0 hδ1 zero_lt_one
  obtain ⟨hbd, hdu₀, _, _, _⟩ := ceInit_derivs hδ0
  obtain ⟨u, v, hsol, huv, hu_pos⟩ := exists_isDiffSol_of_bound_deriv (Cu := 1) (Cv := 1)
    zero_lt_one 1 hAssump.2.2.2.1 (fun x ↦ (hbd x).1.le)
    (fun x ↦ (abs_of_pos (hbd x).1).le.trans (hbd x).2.1) hdu₀
    contDiff_const (fun _ ↦ zero_lt_one) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
  have hu_pos' : ∀ t ≥ 0, ∀ x, 0 < u t x := hu_pos (fun x ↦ (hbd x).1)
  have hcomp := heatCauchyPotential_ceInit_bounds hδ0 hδ1 hsol fun t ht x ↦
    ⟨(huv t ht x).1, (huv t ht x).2.1.trans (by simp), (huv t ht x).2.2.1, (huv t ht x).2.2.2⟩
  let u_ext := smoothPastExtend 1 1 (ceInit δ) v₀ u
  have hext := hsol.isSmoothHopfColeSol_smoothPastExtend hAssump
  let r : ℕ → ℝ := fun k ↦ A ^ k * δ
  let tk : ℕ → ℝ := fun k ↦ (r k) ^ 2
  have hr_pos : ∀ k, 0 < r k := fun k ↦ mul_pos (pow_pos hA_pos k) hδ0
  have hr_le_rmax : ∀ k ≤ N, r k ≤ r_max := fun k hk ↦ by
    dsimp only [r, δ]
    calc A ^ k * (r_max / A ^ N) ≤ A ^ N * (r_max / A ^ N) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) hk)
            (div_nonneg hr_max_pos.le (pow_pos hA_pos N).le)
      _ = r_max := by field_simp [(pow_pos hA_pos N).ne']
  have htk_le : ∀ k, tk k ≤ tk (k + 1) := fun k ↦
    pow_le_pow_left₀ (mul_nonneg (pow_pos hA_pos k).le hδ0.le)
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (Nat.le_succ k)) hδ0.le) 2
  have htk_mono : ∀ m, tk 0 ≤ tk m := fun m ↦ by
    induction m with | zero => exact le_rfl | succ j ih => exact ih.trans (htk_le j)
  have htk_mem : ∀ k ≤ N, tk k ∈ Icc (0 : ℝ) 1 := fun k hk ↦ ⟨sq_nonneg _, by
    have h1 : r k ≤ 1 := (hr_le_rmax k hk).trans (by linarith)
    nlinarith [hr_pos k]⟩
  have hbox01 : ContinuousOn (fun q : ℝ × ℝ ↦
      |deriv (fun s ↦ fullHopfCole 1 u_ext s q.2) q.1| ^ p) (Icc 0 1 ×ˢ Icc (-1) 1) :=
    (hext.2.1.mono (Set.prod_mono Icc_subset_Ici_self (subset_univ _))).abs.rpow_const
      fun _ _ ↦ Or.inr (by linarith)
  have h_box_int : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → IntervalIntegrable (fun x ↦ ∫ t in a..b,
      |deriv (fun s ↦ fullHopfCole 1 u_ext s x) t| ^ p) volume (-1) 1 := fun a b ha hab hb ↦
    (continuousOn_intervalIntegral_box_x hab (by norm_num : (-1 : ℝ) ≤ 1)
      (hbox01.mono (Set.prod_mono (Icc_subset_Icc ha hb) Subset.rfl))).intervalIntegrable_of_Icc
      (μ := volume) (by norm_num : (-1 : ℝ) ≤ 1)
  have h_blk : ∀ k < N, c_blk ≤ ∫ x in (-1 : ℝ)..1, ∫ t in (tk k)..(tk (k + 1)),
      |deriv (fun s ↦ fullHopfCole 1 u_ext s x) t| ^ p := fun k hkN ↦ by
    have hkr := hr_le_rmax k hkN.le
    have hk1r : A * r k ≤ r_max := by
      rw [show A * r k = r (k + 1) by dsimp only [r]; ring]; exact hr_le_rmax (k + 1) hkN
    have hsm1 : (2 + C_hk) * r k ≤ 1 / 2 := by
      have hpos : 0 < 2 * (2 + C_hk) := by
        dsimp only [C_hk]; linarith [NNReal.coe_nonneg (heatKernelMoment ℝ 1)]
      linarith [(le_div_iff₀' hpos).mp (hkr.trans (min_le_right _ _))]
    have hsm2 : 4 * A * r k ≤ 1 := by
      have h1 := hk1r.trans (min_le_left _ _)
      have h2 := hk1r.trans hr_max_lt1
      nlinarith
    have h_on_rk := ceInit_dyadic_block_lower hδ0 hδ1 hsol hu_pos' hcomp hp (hr_pos k)
      (le_mul_of_one_le_left hδ0.le (one_le_pow₀ (by linarith))) hsm1 hsm2
    have h_eq_t : tk (k + 1) = (A * r k) ^ 2 := by dsimp only [tk, r]; ring
    rw [h_eq_t]
    refine h_on_rk.trans ?_
    rw [intervalIntegral.integral_of_le (by linarith [hr_pos k] : -(r k) ≤ r k),
      intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact setIntegral_mono_set
      ((continuousOn_intervalIntegral_box_x (by rw [← h_eq_t]; exact htk_le k)
        (by norm_num : (-1 : ℝ) ≤ 1)
        (hbox01.mono (Set.prod_mono (Icc_subset_Icc (htk_mem k hkN.le).1
          (by rw [← h_eq_t]; exact (htk_mem (k + 1) hkN).2)) Subset.rfl))).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self)
      (ae_of_all _ fun x ↦ intervalIntegral.integral_nonneg (by rw [← h_eq_t]; exact htk_le k)
        fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
      (Eventually.of_forall fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  have htel_ge : ∀ m ≤ N, (m : ℝ) * c_blk ≤ ∫ x in (-1 : ℝ)..1, ∫ t in (tk 0)..(tk m),
      |deriv (fun s ↦ fullHopfCole 1 u_ext s x) t| ^ p := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have hmN : m < N := hm
      have ih' := ih hmN.le
      have h_step := h_blk m hmN
      have h_sl (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (x : ℝ)
          (hx : x ∈ Ioc (-1 : ℝ) 1) : IntervalIntegrable
          (fun t ↦ |deriv (fun s ↦ fullHopfCole 1 u_ext s x) t| ^ p) volume a b :=
        (hbox01.comp (s := Icc a b) (continuous_id.prodMk continuous_const).continuousOn
          fun t ht ↦ ⟨⟨ha.trans ht.1, ht.2.trans hb⟩, ⟨hx.1.le,
            hx.2⟩⟩).intervalIntegrable_of_Icc hab
      have hcongr : (∫ x in (-1 : ℝ)..1, ∫ t in (tk 0)..(tk (m + 1)),
          |deriv (fun s ↦ fullHopfCole 1 u_ext s x) t| ^ p) =
          ∫ x in (-1 : ℝ)..1, ((∫ t in (tk 0)..(tk m),
            |deriv (fun s ↦ fullHopfCole 1 u_ext s x) t| ^ p) +
            ∫ t in (tk m)..(tk (m + 1)), |deriv (fun s ↦ fullHopfCole 1 u_ext s x) t| ^ p) :=
        intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx ↦ by
          rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
          exact (intervalIntegral.integral_add_adjacent_intervals
            (h_sl _ _ (htk_mem 0 bot_le).1 (htk_mono m) (htk_mem m hmN.le).2 x hx)
            (h_sl _ _ (htk_mem m hmN.le).1 (htk_le m) (htk_mem (m + 1) hm).2 x hx)).symm)
      rw [hcongr, intervalIntegral.integral_add
        (h_box_int (tk 0) (tk m) (htk_mem 0 bot_le).1 (htk_mono m) (htk_mem m hmN.le).2)
        (h_box_int (tk m) (tk (m + 1)) (htk_mem m hmN.le).1 (htk_le m) (htk_mem (m + 1) hm).2)]
      push_cast; linarith
  have h_sum_ge : (N : ℝ) * c_blk ≤ ∫ x in (-1 : ℝ)..1, ∫ t in (tk 0)..(tk N),
      |deriv (fun s ↦ fullHopfCole 1 u_ext s x) t| ^ p := htel_ge N le_rfl
  have h_full_ge : (∫ x in (-1 : ℝ)..1, ∫ t in (tk 0)..(tk N),
      |deriv (fun s ↦ fullHopfCole 1 u_ext s x) t| ^ p) ≤
      ∫ x in (-1 : ℝ)..1, ∫ t in (0 : ℝ)..1, |deriv (fun s ↦ fullHopfCole 1 u_ext s x) t| ^ p :=
    intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (-1 : ℝ) ≤ 1)
      (h_box_int (tk 0) (tk N) (htk_mem 0 bot_le).1 (htk_mono N) (htk_mem N le_rfl).2)
      (h_box_int 0 1 le_rfl zero_le_one le_rfl) fun x hx ↦ by
        rw [intervalIntegral.integral_of_le (htk_mono N),
          intervalIntegral.integral_of_le zero_le_one]
        exact setIntegral_mono_set
          ((hbox01.comp (s := Icc 0 1) (continuous_id.prodMk continuous_const).continuousOn
            fun t ht ↦ ⟨ht, hx⟩).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
          (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
          (Eventually.of_forall fun t ht ↦ ⟨(sq_nonneg (r 0)).trans_lt ht.1,
            ht.2.trans (htk_mem N le_rfl).2⟩)
  refine ⟨δ, ⟨hδ0, hδ1⟩, u, v, hsol, ?_⟩
  rw [integral_congr_smoothPastExtend (ε := 1) (μ := 1) (u₀ := ceInit δ) (v₀ := v₀)
    (fun y ↦ y ^ p) zero_le_one]
  dsimp only [u_ext] at h_full_ge
  linarith [(div_lt_iff₀ hc_blk_pos).mp hN, le_max_left M 0]

end

end Papers.arxiv_2209_00100
