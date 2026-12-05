module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonid Berezansky, Elena Braverman,
   "Exponential stability for a system of second and first order delay differential equations",
   arXiv:2206.05792, https://arxiv.org/abs/2206.05792, DOI:
   https://doi.org/10.1016/j.aml.2022.108127. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_05792.Defs
public import PaperLib.Analysis.ODE.SecondOrderStability

import Papers.arxiv_2206_05792.BohlPerron
import Papers.arxiv_2206_05792.BohlPerronBound
import PaperLib.Analysis.ODE.IntegratingFactor
import PaperLib.LinearAlgebra.Matrix.InverseMMatrix
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Lemma 1.2 and Theorem 2.1 for Berezansky–Braverman (`arXiv:2206.05792`)

Formalization of:
* Lemma 1.2 (`\label{lemma2.3}`, `main.tex:245–250`): positivity, uniform exponential stability,
  and stiffness integral bound for the undelayed damped second-order linear ODE, together with the
  diagonal counterexample `X(s, s) = 0` to the literal inequality `t ≥ s ≥ t₀` (`main.tex:246`).
* Theorem 2.1 (`\label{theorem3.1}`, `main.tex:276–379`): a priori `L^∞` estimates `(3.1)–(3.5)`
  on compact intervals `Ω = [t₀, t₁]`, the M-matrix / Perron-root estimate `(3.12)`, and uniform
  exponential stability via Lemma 1.1 (`bohlPerron_uniformExpStable`).
-/

public section

namespace Papers.arxiv_2206_05792

open Filter MeasureTheory Set
open scoped ENNReal Matrix Topology

/-! ### 1. Lemma 1.2 (`\label{lemma2.3}`, `main.tex:245–250`) and Diagonal Erratum -/

section Lemma23

/-- **Lemma 1.2** (`\label{lemma2.3}`, `main.tex:245–250`, repaired `t > s ≥ t₀`):
under `0 < α ≤ a(t) ≤ A`, `0 < β ≤ b(t) ≤ B`, and `α² ≥ 4 B` for `t ≥ t₀`, the fundamental
function `X(t, s)` of `x'' + a(t) x' + b(t) x = 0` is strictly positive for `t > s ≥ t₀`
(nonnegative for `t ≥ s ≥ t₀`), satisfies `∫ s in t₀..t, X(t, s) b(s) ds ≤ 1` and uniform
exponential decay bounds, and every homogeneous mild solution decays uniformly exponentially. -/
theorem lemma23_fundamental_stability {a b : ℝ → ℝ} {t₀ α A β B : ℝ}
    (ha : LocallyIntegrable a volume) (hb : LocallyIntegrable b volume)
    (hα : 0 < α) (hβ : 0 < β) (hB : 4 * B ≤ α ^ 2)
    (ha_bounds : ∀ t ≥ t₀, α ≤ a t ∧ a t ≤ A)
    (hb_bounds : ∀ t ≥ t₀, β ≤ b t ∧ b t ≤ B) :
    let μ := min (α / 4) (β / (2 * A))
    0 < μ ∧
    0 < α - 2 * μ ∧
    (∀ s t : ℝ, t₀ ≤ s → s < t → 0 < ODE.secondOrderFundamentalFun a b t s) ∧
    (∀ s t : ℝ, t₀ ≤ s → s ≤ t → 0 ≤ ODE.secondOrderFundamentalFun a b t s) ∧
    (∀ t : ℝ, t₀ ≤ t → ∫ s in t₀..t, ODE.secondOrderFundamentalFun a b t s * b s ≤ 1) ∧
    (∀ s t : ℝ, t₀ ≤ s → s ≤ t →
      ODE.secondOrderFundamentalFun a b t s ≤ (1 / (α - 2 * μ)) * Real.exp (-μ * (t - s))) ∧
    (∀ t : ℝ, t₀ ≤ t →
      ∫ s in t₀..t, ODE.secondOrderFundamentalFun a b t s ≤ 1 / (μ * (α - 2 * μ))) ∧
    (∀ s t : ℝ, t₀ ≤ s → s ≤ t → ∀ y : ℝ → ℝ, ODE.IsSecondOrderDampedMildSol a b 0 y →
      |y t| ≤ (1 + μ / (α - 2 * μ)) * Real.exp (-μ * (t - s)) * |y s| +
        (1 / (α - 2 * μ)) * Real.exp (-μ * (t - s)) * |deriv y s| ∧
      |deriv y t| ≤ (α / 2 + μ) * Real.exp (-μ * (t - s)) * |y s| +
        Real.exp (-μ * (t - s)) * |deriv y s|) := by
  have ha_ae : ∀ᵐ t ∂volume.restrict (Ici t₀), α ≤ a t ∧ a t ≤ A :=
    (ae_restrict_iff' measurableSet_Ici).mpr (Eventually.of_forall ha_bounds)
  have hb_ae : ∀ᵐ t ∂volume.restrict (Ici t₀), β ≤ b t ∧ b t ≤ B :=
    (ae_restrict_iff' measurableSet_Ici).mpr (Eventually.of_forall hb_bounds)
  have hA : 0 < A := hα.trans_le ((ha_bounds t₀ le_rfl).1.trans (ha_bounds t₀ le_rfl).2)
  have ha_lo : ∀ᵐ t ∂volume.restrict (Ici t₀), α ≤ a t := ha_ae.mono fun _ h ↦ h.1
  have hb_hi : ∀ᵐ t ∂volume.restrict (Ici t₀), b t ≤ B := hb_ae.mono fun _ h ↦ h.2
  intro μ
  have hμ_pos : 0 < μ := lt_min (by positivity) (by positivity)
  have hα_sub : 0 < α - 2 * μ := by linarith [min_le_left (α / 4) (β / (2 * A))]
  refine ⟨hμ_pos, hα_sub,
    fun s t hs hst ↦ ODE.secondOrderFundamentalFun_pos ha hb hα hB ha_lo hb_hi hs hst,
    fun s t hs hst ↦ ODE.secondOrderFundamentalFun_nonneg ha hb hα hB ha_lo hb_hi hs hst,
    fun t ht ↦ ODE.integral_secondOrderFundamentalFun_mul_le_one ha hb hα hB ha_lo hb_hi ht,
    fun s t hs hst ↦
      ODE.secondOrderFundamentalFun_exp_bound ha hb hα hβ hB ha_ae hb_ae hs hst,
    fun t ht ↦
      ODE.integral_secondOrderFundamentalFun_le_exp_bound ha hb hα hβ hB ha_ae hb_ae ht,
    fun s t hs hst y hy ↦ ?_⟩
  have heq_fun : y = ODE.secondOrderCauchySol a b (y s) (deriv y s) s :=
    funext fun r ↦ ODE.eq_secondOrderCauchySol ha hb hy s r
  have hys : y t = ODE.secondOrderCauchySol a b (y s) (deriv y s) s t :=
    ODE.eq_secondOrderCauchySol ha hb hy s t
  have hdys : deriv y t = deriv (ODE.secondOrderCauchySol a b (y s) (deriv y s) s) t :=
    congrFun (congrArg deriv (funext fun r ↦ ODE.eq_secondOrderCauchySol ha hb hy s r)) t
  rw [hys, hdys]
  exact ⟨ODE.secondOrderCauchySol_exp_stable ha hb hα hβ hB ha_ae hb_ae hs hst,
    ODE.deriv_secondOrderCauchySol_exp_stable ha hb hα hβ hB ha_ae hb_ae hs hst⟩

/-- Case-1 erratum disproof for the literal `t ≥ s ≥ t₀` strict positivity claim at
`main.tex:246`: for every `a, b, s`, `X(s, s) = 0`, contradicting `0 < X(s, s)`. -/
theorem not_secondOrderFundamentalFun_pos_diagonal (a b : ℝ → ℝ) (s : ℝ) :
    ¬ (0 < ODE.secondOrderFundamentalFun a b s s) := by
  simp

/-- Concrete constant-coefficient witness satisfying every standing and local hypothesis of
Lemma 1.2 (`main.tex:245–249`) whose fundamental function violates literal `X(t, s) > 0` for
`t ≥ s ≥ t₀` at the diagonal `t = s = 0`. -/
theorem exists_lemma23_const_not_pos_diagonal :
    ∃ (a b : ℝ → ℝ) (t₀ α A β B : ℝ),
      LocallyIntegrable a volume ∧ LocallyIntegrable b volume ∧
      0 < α ∧ 0 < β ∧ 4 * B ≤ α ^ 2 ∧
      (∀ t ≥ t₀, α ≤ a t ∧ a t ≤ A) ∧ (∀ t ≥ t₀, β ≤ b t ∧ b t ≤ B) ∧
      ¬ (∀ s t : ℝ, t₀ ≤ s → s ≤ t → 0 < ODE.secondOrderFundamentalFun a b t s) :=
  ⟨fun _ ↦ 2, fun _ ↦ 1, 0, 2, 2, 1, 1, locallyIntegrable_const _, locallyIntegrable_const _,
    by norm_num, by norm_num, by norm_num, fun _ _ ↦ ⟨le_rfl, le_rfl⟩,
    fun _ _ ↦ ⟨le_rfl, le_rfl⟩, fun h ↦
    not_secondOrderFundamentalFun_pos_diagonal _ _ 0 (h 0 0 le_rfl le_rfl)⟩

end Lemma23

/-! ### 2. Private Helpers for `(3.1)–(3.5)` and `(3.12)` -/

section Helpers

private lemma memLp_top_integrableOn_Icc {f : ℝ → ℝ} {t₀ b : ℝ}
    (hf : MemLp f ∞ (volume.restrict (Ici t₀))) : IntegrableOn f (Icc t₀ b) volume := by
  have hf_icc := hf.mono_measure (Measure.restrict_mono (fun _ (ht : _ ∈ Icc t₀ b) ↦ ht.1) le_rfl)
  have _ : IsFiniteMeasure (volume.restrict (Icc t₀ b)) := ⟨by simp⟩
  exact memLp_one_iff_integrable.mp (hf_icc.mono_exponent le_top)

private lemma memLp_top_intervalIntegrable_Icc {f : ℝ → ℝ} {t₀ b t : ℝ}
    (hf : MemLp f ∞ (volume.restrict (Ici t₀))) (ht : t ∈ Icc t₀ b) :
    IntervalIntegrable f volume t₀ t :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
    ((memLp_top_integrableOn_Icc hf).mono_set (Icc_subset_Icc_right ht.2))

private lemma continuous_of_eq_zero_of_le {f : ℝ → ℝ} {t₀ : ℝ}
    (h0 : ∀ t ≤ t₀, f t = 0) (hc : ContinuousOn f (Ici t₀)) : Continuous f := by
  have heq : f = fun t ↦ f (max t t₀) := funext fun t ↦ by
    rcases le_total t t₀ with h | h
    · rw [max_eq_right h, h0 t h, h0 t₀ le_rfl]
    · rw [max_eq_left h]
  rw [heq]
  exact hc.comp_continuous (continuous_id.max continuous_const) fun _ ↦ le_max_right _ _

private lemma continuousOn_Ici_of_forall_Icc {f : ℝ → ℝ} {t₀ : ℝ}
    (h : ∀ T ≥ t₀, ContinuousOn f (Icc t₀ T)) : ContinuousOn f (Ici t₀) := fun t ht ↦
  ((h (t + 1) (le_trans ht (by linarith))).continuousWithinAt
    ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin
    (Filter.mem_of_superset (inter_mem_nhdsWithin (Ici t₀) (Iio_mem_nhds (lt_add_one t)))
      fun _ ⟨h1, h2⟩ ↦ ⟨h1, h2.le⟩)

private lemma continuousOn_intervalIntegral_Ici {f : ℝ → ℝ} {t₀ : ℝ}
    (hf : ∀ T ≥ t₀, IntegrableOn f (Icc t₀ T) volume) :
    ContinuousOn (fun t ↦ ∫ s in t₀..t, f s) (Ici t₀) :=
  continuousOn_Ici_of_forall_Icc fun T hT ↦ uIcc_of_le hT ▸
    intervalIntegral.continuousOn_primitive_interval (by simpa only [uIcc_of_le hT] using hf T hT)

private lemma abs_le_essSupOn_Ici_of_continuousOn {f : ℝ → ℝ} {t₀ : ℝ}
    (hf_cont : ContinuousOn f (Ici t₀)) (hf_mem : MemLp f ∞ (volume.restrict (Ici t₀)))
    {t : ℝ} (ht : t₀ ≤ t) : |f t| ≤ essSupOn (Ici t₀) f := by
  by_contra hlt; push Not at hlt
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp
    (continuous_abs.continuousAt.comp_continuousWithinAt (hf_cont t ht))
    (|f t| - essSupOn (Ici t₀) f) (sub_pos.mpr hlt)
  have hsub : Ioo t (t + δ) ⊆ Ici t₀ := fun _ hs ↦ ht.trans hs.1.le
  have hae_le : ∀ᵐ s ∂volume.restrict (Ioo t (t + δ)), |f s| ≤ essSupOn (Ici t₀) f :=
    (ae_abs_le_essSupOn_of_memLp hf_mem).filter_mono
      (ae_mono (Measure.restrict_mono hsub le_rfl))
  have _ : (ae (volume.restrict (Ioo t (t + δ)))).NeBot :=
    ae_neBot.mpr (by simp [Real.volume_Ioo, hδ_pos])
  have hmem : ∀ᵐ s ∂volume.restrict (Ioo t (t + δ)), s ∈ Ioo t (t + δ) :=
    (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun _ h ↦ h)
  obtain ⟨s, hs_le, hs_mem⟩ := (hae_le.and hmem).exists
  have hdist : dist s t < δ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs_mem.1)]; linarith [hs_mem.2]
  have hfd := hδ (hsub hs_mem) hdist
  rw [Real.dist_eq] at hfd
  dsimp only [Function.comp_apply] at hfd
  linarith [(abs_lt.mp hfd).1]

private lemma locallyIntegrable_ext_const {a : ℝ → ℝ} {t₀ α A : ℝ} (ht₀ : 0 ≤ t₀)
    (ha_mem : MemLp a ∞ (volume.restrict (Ici 0)))
    (ha_bnd : ∀ t ≥ t₀, α ≤ a t ∧ a t ≤ A) (hα : 0 < α) :
    let aExt : ℝ → ℝ := fun s ↦ if t₀ ≤ s then a s else α
    LocallyIntegrable aExt volume ∧
      AEStronglyMeasurable aExt volume ∧
      (∀ t ≥ t₀, aExt t = a t) := by
  intro aExt
  have ha_m : AEStronglyMeasurable a (volume.restrict (Ici t₀)) :=
    aestronglyMeasurable_Ici_sub ht₀ ha_mem
  have h1 : AEStronglyMeasurable ((Ici t₀).indicator a) volume :=
    (aestronglyMeasurable_indicator_iff measurableSet_Ici).mpr ha_m
  have h2 : AEStronglyMeasurable ((Ici t₀)ᶜ.indicator (fun _ ↦ α)) volume :=
    (measurable_const.indicator measurableSet_Ici.compl).aestronglyMeasurable
  have heq_sum : aExt = (Ici t₀).indicator a + (Ici t₀)ᶜ.indicator (fun _ ↦ α) := by
    ext s; by_cases hs : t₀ ≤ s
    · simp [aExt, hs]
    · simp [aExt, hs, not_le.mp hs]
  have hm : AEStronglyMeasurable aExt volume := heq_sum ▸ h1.add h2
  have hA : α ≤ A := (ha_bnd t₀ le_rfl).1.trans (ha_bnd t₀ le_rfl).2
  have hbd : ∀ s : ℝ, |aExt s| ≤ A := fun s ↦ by
    dsimp [aExt]; split_ifs with hs
    · rw [abs_of_nonneg (hα.le.trans (ha_bnd s hs).1)]; exact (ha_bnd s hs).2
    · rw [abs_of_nonneg hα.le]; exact hA
  have hloc : LocallyIntegrable aExt volume := fun x ↦
    ⟨Icc (x - 1) (x + 1), Icc_mem_nhds (sub_one_lt x) (lt_add_one x),
      (integrableOn_const (C := A) (hs := measure_Icc_lt_top.ne)).mono' hm.restrict
        (Eventually.of_forall fun s ↦ by simpa [Real.norm_eq_abs] using hbd s)⟩
  exact ⟨hloc, hm, fun _ hs ↦ by simp [aExt, hs]⟩

private lemma integral_exp_neg_mul_le_one {c : ℝ → ℝ} {t₀ t : ℝ}
    (hc_int : IntervalIntegrable c volume t₀ t) (ht : t₀ ≤ t) :
    ∫ s in t₀..t, Real.exp (-∫ ξ in s..t, c ξ) * c s ≤ 1 := by
  have h_eq : ∀ s ∈ Icc t₀ t, (1 : ℝ) = 1 + ∫ τ in t₀..s, ((-c) τ * 1 + c τ) := fun s _ ↦ by
    simp [Pi.neg_apply]
  have hf := ODE.eq_forwardIntegratingFactor_of_integralEq ht hc_int.neg hc_int
    (hc_int.neg.mul_const 1) h_eq t (right_mem_Icc.mpr ht)
  rw [ODE.forwardIntegratingFactor_apply, one_mul] at hf
  have hint_eq : ∫ τ in t₀..t, Real.exp (∫ ξ in τ..t, (-c) ξ) * c τ =
      ∫ s in t₀..t, Real.exp (-∫ ξ in s..t, c ξ) * c s := by
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp only [Pi.neg_apply, intervalIntegral.integral_neg]
  rw [hint_eq] at hf
  linarith [Real.exp_pos (∫ ξ in t₀..t, (-c) ξ)]

private lemma abs_integral_mul_le_of_nonneg_kernel {K g : ℝ → ℝ} {t₀ t M K_int : ℝ}
    (ht : t₀ ≤ t) (hM : 0 ≤ M)
    (hK_nn : ∀ s ∈ Icc t₀ t, 0 ≤ K s)
    (hg_ae : ∀ᵐ s ∂volume.restrict (Icc t₀ t), |g s| ≤ M)
    (hK_ii : IntervalIntegrable K volume t₀ t)
    (hKg_ii : IntervalIntegrable (fun s ↦ K s * g s) volume t₀ t)
    (hK_int : ∫ s in t₀..t, K s ≤ K_int) :
    |∫ s in t₀..t, K s * g s| ≤ M * K_int := by
  have hae : (fun s ↦ ‖K s * g s‖) ≤ᵐ[volume.restrict (Icc t₀ t)] fun s ↦ K s * M := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hg_ae] with s hs hgs
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nn s hs)]
    exact mul_le_mul_of_nonneg_left hgs (hK_nn s hs)
  have h1 := (Real.norm_eq_abs _ ▸ intervalIntegral.norm_integral_le_integral_norm ht).trans
    (intervalIntegral.integral_mono_ae_restrict ht hKg_ii.norm (hK_ii.mul_const M) hae)
  rw [intervalIntegral.integral_mul_const] at h1
  exact h1.trans ((mul_le_mul_of_nonneg_right hK_int hM).trans_eq (mul_comm _ _))

private lemma abs_integral_exp_neg_forcing_le {c f : ℝ → ℝ} {t₀ t c₀ M : ℝ}
    (ht : t₀ ≤ t) (hc₀ : 0 < c₀) (hM : 0 ≤ M)
    (hc_int : IntervalIntegrable c volume t₀ t)
    (hf_int : IntervalIntegrable f volume t₀ t)
    (hc_ge : ∀ s ∈ Icc t₀ t, c₀ ≤ c s)
    (hf_ae : ∀ᵐ s ∂volume.restrict (Icc t₀ t), |f s| ≤ M) :
    |∫ s in t₀..t, Real.exp (-∫ ξ in s..t, c ξ) * f s| ≤ M / c₀ := by
  have hE_cont : ContinuousOn (fun s ↦ Real.exp (-∫ ξ in s..t, c ξ)) (Icc t₀ t) := by
    have hcont : ContinuousOn (fun s ↦ ∫ ξ in s..t, c ξ) (Icc t₀ t) := by
      rw [← uIcc_of_le ht]
      exact intervalIntegral.continuousOn_primitive_interval_left
        (by rw [uIcc_of_le ht]; exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mp hc_int)
    exact Real.continuous_exp.comp_continuousOn hcont.neg
  have hprod_ii : IntervalIntegrable (fun s ↦ Real.exp (-∫ ξ in s..t, c ξ) * f s) volume t₀ t :=
    hf_int.continuousOn_mul (uIcc_of_le ht ▸ hE_cont)
  have hR_cont : Continuous (fun s ↦ M * Real.exp (-c₀ * (t - s))) :=
    continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_id)))
  have hae_dom : (fun s ↦ ‖Real.exp (-∫ ξ in s..t, c ξ) * f s‖) ≤ᵐ[volume.restrict (Icc t₀ t)]
      fun s ↦ M * Real.exp (-c₀ * (t - s)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hf_ae] with s hs hfs
    have hst : s ≤ t := hs.2
    have hc_st : c₀ * (t - s) ≤ ∫ ξ in s..t, c ξ := by
      rw [← show ∫ _ in s..t, c₀ = c₀ * (t - s) by simp [smul_eq_mul, mul_comm]]
      exact intervalIntegral.integral_mono_on hst intervalIntegrable_const
        (hc_int.mono_set (by rw [uIcc_of_le hst, uIcc_of_le ht]; exact Icc_subset_Icc hs.1 le_rfl))
        fun ξ hξ ↦ hc_ge ξ ⟨hs.1.trans hξ.1, hξ.2⟩
    have hexp_le : Real.exp (-∫ ξ in s..t, c ξ) ≤ Real.exp (-c₀ * (t - s)) :=
      Real.exp_le_exp.mpr (by linarith)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
    exact mul_le_mul hfs hexp_le (Real.exp_pos _).le hM
  have hint_exp : ∫ s in t₀..t, M * Real.exp (-c₀ * (t - s)) =
      M * (1 - Real.exp (-c₀ * (t - t₀))) / c₀ := by
    have hF : ∀ s ∈ uIcc t₀ t, HasDerivAt (fun x ↦ (M / c₀) * Real.exp (-c₀ * (t - x)))
        (M * Real.exp (-c₀ * (t - s))) s := fun s _ ↦
      ((((((hasDerivAt_id' s).const_sub t).const_mul (-c₀)).congr_deriv (by ring)).exp).const_mul
        (M / c₀)).congr_deriv (by field_simp [hc₀.ne'])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hR_cont.intervalIntegrable t₀ t)]
    ring_nf; rw [Real.exp_zero]; field_simp [hc₀.ne']
  have h1 : 1 - Real.exp (-c₀ * (t - t₀)) ≤ 1 := by linarith [Real.exp_pos (-c₀ * (t - t₀))]
  exact ((Real.norm_eq_abs _ ▸ intervalIntegral.norm_integral_le_integral_norm ht).trans
    (intervalIntegral.integral_mono_ae_restrict ht hprod_ii.norm
      (hR_cont.intervalIntegrable t₀ t) hae_dom)).trans
    (hint_exp ▸ div_le_div_of_nonneg_right (mul_le_of_le_one_right hM h1) hc₀.le)

private lemma abs_delay_sub_le_of_integral {y dy : ℝ → ℝ} {t₀ t₁ s h τ C : ℝ}
    (hs : s ∈ Icc t₀ t₁) (h_le : h ≤ s) (h_sub : s - h ≤ τ) (hC : 0 ≤ C)
    (hy0 : ∀ r ≤ t₀, y r = 0)
    (hy_int : ∀ p ∈ Icc t₀ t₁, ∀ q ∈ Icc t₀ t₁, p ≤ q → y q - y p = ∫ ξ in p..q, dy ξ)
    (hdy_ii : IntervalIntegrable dy volume t₀ t₁)
    (hdy_ae : ∀ᵐ ξ ∂volume.restrict (Icc t₀ t₁), |dy ξ| ≤ C) :
    |y s - y h| ≤ τ * C := by
  let p := max t₀ h
  have hp_mem : p ∈ Icc t₀ t₁ := ⟨le_max_left _ _, max_le (hs.1.trans hs.2) (h_le.trans hs.2)⟩
  have hps : p ≤ s := max_le hs.1 h_le
  have hyp : y h = y p := by
    rcases le_or_gt h t₀ with hle | hgt
    · rw [hy0 h hle]; simp only [p]; rw [max_eq_left hle, hy0 t₀ le_rfl]
    · simp only [p]; rw [max_eq_right hgt.le]
  have hsub_icc : Icc p s ⊆ Icc t₀ t₁ := Icc_subset_Icc hp_mem.1 hs.2
  have hii : IntervalIntegrable dy volume p s :=
    hdy_ii.mono_set (by rw [uIcc_of_le hps, uIcc_of_le (hs.1.trans hs.2)]; exact hsub_icc)
  have hae : (fun ξ ↦ ‖dy ξ‖) ≤ᵐ[volume.restrict (Icc p s)] fun _ ↦ C :=
    (hdy_ae.filter_mono (ae_mono (Measure.restrict_mono hsub_icc le_rfl))).mono fun _ h ↦ h
  rw [hyp, hy_int p hp_mem s hs hps]
  have hbound := (Real.norm_eq_abs _ ▸ intervalIntegral.norm_integral_le_integral_norm hps).trans
    ((intervalIntegral.integral_mono_ae_restrict hps hii.norm intervalIntegrable_const hae).trans_eq
      (by rw [intervalIntegral.integral_const, smul_eq_mul]))
  exact hbound.trans (mul_le_mul_of_nonneg_right (by linarith [le_max_right t₀ h]) hC)

private lemma integrableOn_of_aestronglyMeasurable_ae_bound {f : ℝ → ℝ} {S : Set ℝ}
    (hS : MeasureTheory.volume S ≠ ⊤) (hm : AEStronglyMeasurable f (volume.restrict S))
    {C : ℝ} (hae : ∀ᵐ s ∂volume.restrict S, |f s| ≤ C) : IntegrableOn f S volume :=
  (integrableOn_const hS).mono' hm
    (hae.mono fun _ hs ↦ by simpa only [Real.norm_eq_abs] using hs)

private lemma intervalIntegrable_of_aestronglyMeasurable_ae_bound {f : ℝ → ℝ} {t₀ t₁ : ℝ}
    (ht : t₀ ≤ t₁) (hm : AEStronglyMeasurable f (volume.restrict (Icc t₀ t₁)))
    {C : ℝ} (hae : ∀ᵐ s ∂volume.restrict (Icc t₀ t₁), |f s| ≤ C) :
    IntervalIntegrable f volume t₀ t₁ :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr
    (integrableOn_of_aestronglyMeasurable_ae_bound measure_Icc_lt_top.ne hm hae)

private lemma memLp_div_const_ge {a b : ℝ → ℝ} {t₀ β : ℝ} (hβ : 0 < β)
    (ha : MemLp a ∞ (volume.restrict (Ici t₀)))
    (hb : ∀ t ≥ t₀, β ≤ b t) (hb_m : AEStronglyMeasurable b (volume.restrict (Ici t₀))) :
    MemLp (a / b) ∞ (volume.restrict (Ici t₀)) := by
  refine memLp_top_of_bound (ha.aestronglyMeasurable.div₀ hb_m) (essSupOn (Ici t₀) a / β) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici, ae_abs_le_essSupOn_of_memLp ha]
    with t ht hat
  have hbt : β ≤ b t := hb t ht
  rw [Real.norm_eq_abs, Pi.div_apply, abs_div, abs_of_pos (hβ.trans_le hbt)]
  exact div_le_div₀ (essSupOn_nonneg _ _) hat hβ hbt

end Helpers

/-! ### 3. Compact-Interval Estimate `(3.12)` and Theorem 2.1 -/

section Theorem31

private lemma theorem31_interval_matrix_bound {eq : CoupledDelayEq}
    (heq : eq.IsAdmissible) {t₀ α₁ A₁ α₂ A₂ A₃ β₁ B₁ B₂ : ℝ} (ht₀ : 0 ≤ t₀)
    (hb : Theorem31Bounds eq t₀ α₁ A₁ α₂ A₂ A₃ β₁ B₁ B₂)
    {f₁ f₂ x u : ℝ → ℝ} (hf : IsAdmissibleForcing t₀ f₁ f₂)
    (hsol : IsCoupledDelaySol eq t₀ 0 0 0 f₁ f₂ x u) {t₁ : ℝ} (ht₁ : t₀ ≤ t₁) :
    let a₁Ext : ℝ → ℝ := fun s ↦ if t₀ ≤ s then eq.a₁ s else α₁
    let a₂Ext : ℝ → ℝ := fun s ↦ if t₀ ≤ s then eq.a₂ s else α₂
    let f₃ : ℝ → ℝ := fun t ↦ ∫ s in t₀..t, Real.exp (-∫ ξ in s..t, eq.a₁ ξ) * f₁ s
    let f₄ : ℝ → ℝ := fun t ↦ ∫ s in t₀..t, ODE.secondOrderFundamentalFun a₁Ext a₂Ext t s * f₁ s
    let f₅ : ℝ → ℝ := fun t ↦ ∫ s in t₀..t, Real.exp (-∫ ξ in s..t, eq.b₁ ξ) * f₂ s
    let Ω := Icc t₀ t₁
    let v := vel 0 t₀ x
    let X_u : Fin 5 → ℝ := ![sSup ((fun t ↦ |x t|) '' Ω), sSup ((fun t ↦ |v t|) '' Ω),
      essSupOn Ω (deriv v), sSup ((fun t ↦ |u t|) '' Ω), essSupOn Ω (deriv u)]
    let F : Fin 5 → ℝ := ![essSupOn (Ici t₀) f₄, essSupOn (Ici t₀) f₃, essSupOn (Ici t₀) f₁,
      essSupOn (Ici t₀) f₅, essSupOn (Ici t₀) f₂]
    (∀ i : Fin 5, X_u i ≤ (stabilityMatrix t₀ eq *ᵥ X_u + F) i) ∧
    (∃ C : ℝ, ∀ t ≥ t₀, |f₃ t| ≤ C ∧ |f₄ t| ≤ C ∧ |f₅ t| ≤ C) ∧
    MemLp f₃ ∞ (volume.restrict (Ici t₀)) ∧
    MemLp f₄ ∞ (volume.restrict (Ici t₀)) ∧
    MemLp f₅ ∞ (volume.restrict (Ici t₀)) := by
  intro a₁Ext a₂Ext f₃ f₄ f₅ Ω v X_u F
  obtain ⟨ha₁Ext_loc, _, ha₁Ext_eq⟩ := locallyIntegrable_ext_const ht₀ heq.memLp_a₁
    (fun t ht ↦ ⟨hb.a₁_ge ht, hb.a₁_le ht⟩) hb.α₁_pos
  obtain ⟨ha₂Ext_loc, _, ha₂Ext_eq⟩ := locallyIntegrable_ext_const ht₀ heq.memLp_a₂
    (fun t ht ↦ ⟨hb.a₂_ge ht, hb.a₂_le ht⟩) hb.α₂_pos
  have ha₁Ext_ae : ∀ᵐ t ∂volume.restrict (Ici t₀), α₁ ≤ a₁Ext t ∧ a₁Ext t ≤ A₁ :=
    (ae_restrict_iff' measurableSet_Ici).mpr
      (Eventually.of_forall fun t ht ↦ by
        rw [show a₁Ext t = eq.a₁ t from ha₁Ext_eq t ht]
        exact ⟨hb.a₁_ge ht, hb.a₁_le ht⟩)
  have ha₂Ext_ae : ∀ᵐ t ∂volume.restrict (Ici t₀), α₂ ≤ a₂Ext t ∧ a₂Ext t ≤ A₂ :=
    (ae_restrict_iff' measurableSet_Ici).mpr
      (Eventually.of_forall fun t ht ↦ by
        rw [show a₂Ext t = eq.a₂ t from ha₂Ext_eq t ht]
        exact ⟨hb.a₂_ge ht, hb.a₂_le ht⟩)
  have hμ₂_pos : 0 < min (α₁ / 4) (α₂ / (2 * A₁)) := by
    have hα₁ := hb.α₁_pos; have hα₂ := hb.α₂_pos; have hA₁ := hb.A₁_pos; positivity
  let μ₂ := min (α₁ / 4) (α₂ / (2 * A₁))
  have hα₁_sub : 0 < α₁ - 2 * μ₂ := by linarith [min_le_left (α₁ / 4) (α₂ / (2 * A₁))]
  have hx_cont : Continuous x := continuous_of_eq_zero_of_le (fun _ ht ↦ hsol.x_eq_initial ht)
    hsol.continuousOn_x
  have hv_cont : Continuous v := continuous_of_eq_zero_of_le (fun _ ht ↦ vel_apply_of_le _ _ ht)
    hsol.continuousOn_vel
  have hu_cont : Continuous u := continuous_of_eq_zero_of_le (fun _ ht ↦ hsol.u_eq_initial ht)
    hsol.continuousOn_u
  have hX0_bdd : BddAbove ((fun t ↦ |x t|) '' Ω) :=
    isCompact_Icc.bddAbove_image hx_cont.continuousOn.abs
  have hX1_bdd : BddAbove ((fun t ↦ |v t|) '' Ω) :=
    isCompact_Icc.bddAbove_image hv_cont.continuousOn.abs
  have hX3_bdd : BddAbove ((fun t ↦ |u t|) '' Ω) :=
    isCompact_Icc.bddAbove_image hu_cont.continuousOn.abs
  have hX0_nn : 0 ≤ X_u 0 := Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _)
  have hX1_nn : 0 ≤ X_u 1 := Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _)
  have hX2_nn : 0 ≤ X_u 2 := essSupOn_nonneg _ _
  have hX3_nn : 0 ≤ X_u 3 := Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _)
  have hX4_nn : 0 ≤ X_u 4 := essSupOn_nonneg _ _
  have hx_le : ∀ r ≤ t₁, |x r| ≤ X_u 0 := fun r hr ↦ by
    rcases le_or_gt r t₀ with hle | hlt
    · simpa [hsol.x_eq_initial hle] using hX0_nn
    · exact le_csSup hX0_bdd ⟨r, ⟨hlt.le, hr⟩, rfl⟩
  have hv_le : ∀ r ≤ t₁, |v r| ≤ X_u 1 := fun r hr ↦ by
    rcases le_or_gt r t₀ with hle | hlt
    · simpa [v, vel_apply_of_le _ _ hle] using hX1_nn
    · exact le_csSup hX1_bdd ⟨r, ⟨hlt.le, hr⟩, rfl⟩
  have hu_le : ∀ r ≤ t₁, |u r| ≤ X_u 3 := fun r hr ↦ by
    rcases le_or_gt r t₀ with hle | hlt
    · simpa [hsol.u_eq_initial hle] using hX3_nn
    · exact le_csSup hX3_bdd ⟨r, ⟨hlt.le, hr⟩, rfl⟩
  have hres_sub : volume.restrict Ω ≤ volume.restrict (Ici t₀) :=
    Measure.restrict_mono Icc_subset_Ici_self le_rfl
  have hf1_m := hf.memLp_f₁.aestronglyMeasurable.mono_measure hres_sub
  have hf2_m := hf.memLp_f₂.aestronglyMeasurable.mono_measure hres_sub
  have ha1_m_Ici := aestronglyMeasurable_Ici_sub ht₀ heq.memLp_a₁
  have ha2_m_Ici := aestronglyMeasurable_Ici_sub ht₀ heq.memLp_a₂
  have hb1_m_Ici := aestronglyMeasurable_Ici_sub ht₀ heq.memLp_b₁
  have ha1_m := ha1_m_Ici.mono_measure hres_sub
  have ha2_m := ha2_m_Ici.mono_measure hres_sub
  have ha3_m := (aestronglyMeasurable_Ici_sub ht₀ heq.memLp_a₃).mono_measure hres_sub
  have hb1_m := hb1_m_Ici.mono_measure hres_sub
  have hb2_m := (aestronglyMeasurable_Ici_sub ht₀ heq.memLp_b₂).mono_measure hres_sub
  have hres_0 : volume.restrict Ω ≤ volume.restrict (Ici (0 : ℝ)) :=
    Measure.restrict_mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ht₀)) le_rfl
  have hh1_m : AEMeasurable eq.h₁ (volume.restrict Ω) := heq.aemeasurable_h₁.mono_measure hres_0
  have hh2_m : AEMeasurable eq.h₂ (volume.restrict Ω) := heq.aemeasurable_h₂.mono_measure hres_0
  have hh3_m : AEMeasurable eq.h₃ (volume.restrict Ω) := heq.aemeasurable_h₃.mono_measure hres_0
  have hg1_m : AEMeasurable eq.g₁ (volume.restrict Ω) := heq.aemeasurable_g₁.mono_measure hres_0
  have hg2_m : AEMeasurable eq.g₂ (volume.restrict Ω) := heq.aemeasurable_g₂.mono_measure hres_0
  have hcomp : ∀ {φ h : ℝ → ℝ}, Continuous φ → AEMeasurable h (volume.restrict Ω) →
      AEStronglyMeasurable (fun s ↦ φ (h s)) (volume.restrict Ω) :=
    fun hφ hh ↦ (hφ.measurable.comp_aemeasurable hh).aestronglyMeasurable
  have ha₁_ae_Ω : ∀ᵐ s ∂volume.restrict Ω, |eq.a₁ s| ≤ essSupOn (Ici t₀) eq.a₁ :=
    (ae_abs_le_essSupOn_of_memLp (heq.memLp_a₁_Ici ht₀)).filter_mono (ae_mono hres_sub)
  have ha₂_ae_Ω : ∀ᵐ s ∂volume.restrict Ω, |eq.a₂ s| ≤ essSupOn (Ici t₀) eq.a₂ :=
    (ae_abs_le_essSupOn_of_memLp (heq.memLp_a₂_Ici ht₀)).filter_mono (ae_mono hres_sub)
  have ha₃_ae_Ω : ∀ᵐ s ∂volume.restrict Ω, |eq.a₃ s| ≤ essSupOn (Ici t₀) eq.a₃ :=
    (ae_abs_le_essSupOn_of_memLp (heq.memLp_a₃_Ici ht₀)).filter_mono (ae_mono hres_sub)
  have hb₁_ae_Ω : ∀ᵐ s ∂volume.restrict Ω, |eq.b₁ s| ≤ essSupOn (Ici t₀) eq.b₁ :=
    (ae_abs_le_essSupOn_of_memLp (heq.memLp_b₁_Ici ht₀)).filter_mono (ae_mono hres_sub)
  have hb₂_ae_Ω : ∀ᵐ s ∂volume.restrict Ω, |eq.b₂ s| ≤ essSupOn (Ici t₀) eq.b₂ :=
    (ae_abs_le_essSupOn_of_memLp (heq.memLp_b₂_Ici ht₀)).filter_mono (ae_mono hres_sub)
  have hf₁_ae_Ω : ∀ᵐ s ∂volume.restrict Ω, |f₁ s| ≤ essSupOn (Ici t₀) f₁ :=
    (ae_abs_le_essSupOn_of_memLp hf.memLp_f₁).filter_mono (ae_mono hres_sub)
  have hf₂_ae_Ω : ∀ᵐ s ∂volume.restrict Ω, |f₂ s| ≤ essSupOn (Ici t₀) f₂ :=
    (ae_abs_le_essSupOn_of_memLp hf.memLp_f₂).filter_mono (ae_mono hres_sub)
  have hm₁₂ := memLp_div_const_ge hb.α₂_pos (heq.memLp_a₁_Ici ht₀)
    (fun _ ht ↦ hb.a₂_ge ht) ha2_m_Ici
  have hm₂₁ := memLp_div_const_ge hb.α₁_pos (heq.memLp_a₂_Ici ht₀)
    (fun _ ht ↦ hb.a₁_ge ht) ha1_m_Ici
  have hm₃₁ := memLp_div_const_ge hb.α₁_pos (heq.memLp_a₃_Ici ht₀)
    (fun _ ht ↦ hb.a₁_ge ht) ha1_m_Ici
  have hm₃₂ := memLp_div_const_ge hb.α₂_pos (heq.memLp_a₃_Ici ht₀)
    (fun _ ht ↦ hb.a₂_ge ht) ha2_m_Ici
  have hmb₂₁ := memLp_div_const_ge hb.β₁_pos (heq.memLp_b₂_Ici ht₀)
    (fun _ ht ↦ hb.b₁_ge ht) hb1_m_Ici
  have ha₁₂_ae_Ω : ∀ᵐ s ∂volume.restrict Ω,
      |eq.a₁ s / eq.a₂ s| ≤ essSupOn (Ici t₀) (eq.a₁ / eq.a₂) :=
    (ae_abs_le_essSupOn_of_memLp hm₁₂).filter_mono (ae_mono hres_sub)
  have ha₂₁_ae_Ω : ∀ᵐ s ∂volume.restrict Ω,
      |eq.a₂ s / eq.a₁ s| ≤ essSupOn (Ici t₀) (eq.a₂ / eq.a₁) :=
    (ae_abs_le_essSupOn_of_memLp hm₂₁).filter_mono (ae_mono hres_sub)
  have ha₃₁_ae_Ω : ∀ᵐ s ∂volume.restrict Ω,
      |eq.a₃ s / eq.a₁ s| ≤ essSupOn (Ici t₀) (eq.a₃ / eq.a₁) :=
    (ae_abs_le_essSupOn_of_memLp hm₃₁).filter_mono (ae_mono hres_sub)
  have ha₃₂_ae_Ω : ∀ᵐ s ∂volume.restrict Ω,
      |eq.a₃ s / eq.a₂ s| ≤ essSupOn (Ici t₀) (eq.a₃ / eq.a₂) :=
    (ae_abs_le_essSupOn_of_memLp hm₃₂).filter_mono (ae_mono hres_sub)
  have hb₂₁_ae_Ω : ∀ᵐ s ∂volume.restrict Ω,
      |eq.b₂ s / eq.b₁ s| ≤ essSupOn (Ici t₀) (eq.b₂ / eq.b₁) :=
    (ae_abs_le_essSupOn_of_memLp hmb₂₁).filter_mono (ae_mono hres_sub)
  have hf3_bnd : ∀ t ≥ t₀, |f₃ t| ≤ essSupOn (Ici t₀) f₁ / α₁ := fun t ht ↦
    abs_integral_exp_neg_forcing_le ht hb.α₁_pos (essSupOn_nonneg _ _)
      (memLp_top_intervalIntegrable_Icc (heq.memLp_a₁_Ici ht₀) ⟨ht, le_rfl⟩)
      (memLp_top_intervalIntegrable_Icc hf.memLp_f₁ ⟨ht, le_rfl⟩)
      (fun s hs ↦ hb.a₁_ge hs.1)
      ((ae_abs_le_essSupOn_of_memLp hf.memLp_f₁).filter_mono
        (ae_mono (Measure.restrict_mono Icc_subset_Ici_self le_rfl)))
  have hf5_bnd : ∀ t ≥ t₀, |f₅ t| ≤ essSupOn (Ici t₀) f₂ / β₁ := fun t ht ↦
    abs_integral_exp_neg_forcing_le ht hb.β₁_pos (essSupOn_nonneg _ _)
      (memLp_top_intervalIntegrable_Icc (heq.memLp_b₁_Ici ht₀) ⟨ht, le_rfl⟩)
      (memLp_top_intervalIntegrable_Icc hf.memLp_f₂ ⟨ht, le_rfl⟩)
      (fun s hs ↦ hb.b₁_ge hs.1)
      ((ae_abs_le_essSupOn_of_memLp hf.memLp_f₂).filter_mono
        (ae_mono (Measure.restrict_mono Icc_subset_Ici_self le_rfl)))
  have hf4_bnd : ∀ t ≥ t₀, |f₄ t| ≤ essSupOn (Ici t₀) f₁ / (μ₂ * (α₁ - 2 * μ₂)) := fun t ht ↦ by
    have hae : ∀ᵐ s ∂volume.restrict (Icc t₀ t), |f₁ s| ≤ essSupOn (Ici t₀) f₁ :=
      (ae_abs_le_essSupOn_of_memLp hf.memLp_f₁).filter_mono
        (ae_mono (Measure.restrict_mono Icc_subset_Ici_self le_rfl))
    have hX_ii := ODE.secondOrderFundamentalFun_intervalIntegrable_snd ha₁Ext_loc ha₂Ext_loc t t₀ t
    have hX_cont :
        ContinuousOn (fun s ↦ ODE.secondOrderFundamentalFun a₁Ext a₂Ext t s) (uIcc t₀ t) :=
      (ODE.secondOrderFundamentalFun_continuous_snd ha₁Ext_loc ha₂Ext_loc t).continuousOn
    have hXf_ii := (memLp_top_intervalIntegrable_Icc hf.memLp_f₁ ⟨ht, le_rfl⟩).continuousOn_mul
      hX_cont
    have hX_int := ODE.integral_secondOrderFundamentalFun_le_exp_bound ha₁Ext_loc ha₂Ext_loc
      hb.α₁_pos hb.α₂_pos hb.four_mul_A₂_le ha₁Ext_ae ha₂Ext_ae ht
    have hres := abs_integral_mul_le_of_nonneg_kernel ht (essSupOn_nonneg _ _)
      (fun s hs ↦ ODE.secondOrderFundamentalFun_nonneg ha₁Ext_loc ha₂Ext_loc hb.α₁_pos
        hb.four_mul_A₂_le (ha₁Ext_ae.mono fun _ h ↦ h.1) (ha₂Ext_ae.mono fun _ h ↦ h.2) hs.1 hs.2)
      hae hX_ii hXf_ii hX_int
    exact hres.trans_eq (by rw [mul_one_div])
  have hf3_cont : ContinuousOn f₃ (Ici t₀) := by
    have hG_cont := continuousOn_intervalIntegral_Ici
      fun _ _ ↦ memLp_top_integrableOn_Icc (heq.memLp_a₁_Ici ht₀)
    have hE_pos_cont : ContinuousOn (fun s ↦ Real.exp (∫ ξ in t₀..s, eq.a₁ ξ)) (Ici t₀) :=
      Real.continuous_exp.comp_continuousOn hG_cont
    have hI_cont := continuousOn_intervalIntegral_Ici fun T hT ↦
      (memLp_top_integrableOn_Icc hf.memLp_f₁).continuousOn_mul
        (hE_pos_cont.mono Icc_subset_Ici_self) isCompact_Icc
    refine ((Real.continuous_exp.comp_continuousOn hG_cont.neg).mul hI_cont).congr fun t ht ↦ ?_
    have ha1_ii := memLp_top_intervalIntegrable_Icc (heq.memLp_a₁_Ici ht₀) ⟨ht, le_rfl⟩
    have h := ODE.forwardIntegratingFactor_eq_exp_mul ha1_ii.neg (h := f₁) (y₀ := 0)
    rw [ODE.forwardIntegratingFactor_apply, zero_mul, zero_add] at h
    simpa [f₃, Pi.neg_apply, intervalIntegral.integral_neg, zero_add] using h
  have hf5_cont : ContinuousOn f₅ (Ici t₀) := by
    have hG_cont := continuousOn_intervalIntegral_Ici
      fun _ _ ↦ memLp_top_integrableOn_Icc (heq.memLp_b₁_Ici ht₀)
    have hE_pos_cont : ContinuousOn (fun s ↦ Real.exp (∫ ξ in t₀..s, eq.b₁ ξ)) (Ici t₀) :=
      Real.continuous_exp.comp_continuousOn hG_cont
    have hI_cont := continuousOn_intervalIntegral_Ici fun T hT ↦
      (memLp_top_integrableOn_Icc hf.memLp_f₂).continuousOn_mul
        (hE_pos_cont.mono Icc_subset_Ici_self) isCompact_Icc
    refine ((Real.continuous_exp.comp_continuousOn hG_cont.neg).mul hI_cont).congr fun t ht ↦ ?_
    have hb1_ii := memLp_top_intervalIntegrable_Icc (heq.memLp_b₁_Ici ht₀) ⟨ht, le_rfl⟩
    have h := ODE.forwardIntegratingFactor_eq_exp_mul hb1_ii.neg (h := f₂) (y₀ := 0)
    rw [ODE.forwardIntegratingFactor_apply, zero_mul, zero_add] at h
    simpa [f₅, Pi.neg_apply, intervalIntegral.integral_neg, zero_add] using h
  have hf4_cont : ContinuousOn f₄ (Ici t₀) := by
    let u₁ := ODE.secondOrderCauchySol a₁Ext a₂Ext 1 0 0
    let u₂ := ODE.secondOrderCauchySol a₁Ext a₂Ext 0 1 0
    let E : ℝ → ℝ := fun s ↦ Real.exp (∫ ξ in (0 : ℝ)..s, a₁Ext ξ)
    have hu₁_cont : Continuous u₁ :=
      (ODE.isSecondOrderDampedMildSol_secondOrderCauchySol ha₁Ext_loc ha₂Ext_loc 1 0 0).continuous
    have hu₂_cont : Continuous u₂ :=
      (ODE.isSecondOrderDampedMildSol_secondOrderCauchySol ha₁Ext_loc ha₂Ext_loc 0 1 0).continuous
    refine continuousOn_Ici_of_forall_Icc fun T hT ↦ ?_
    have hE_cont : ContinuousOn E (Icc t₀ T) := by
      have hii_m : IntervalIntegrable a₁Ext volume (min 0 t₀) (max 0 T) :=
        (ha₁Ext_loc.integrableOn_isCompact isCompact_uIcc).intervalIntegrable
      have h0_mem : (0 : ℝ) ∈ uIcc (min 0 t₀) (max 0 T) := by
        rw [uIcc_of_le ((min_le_left 0 t₀).trans (le_max_left 0 T))]
        exact ⟨min_le_left 0 t₀, le_max_left 0 T⟩
      exact (Real.continuous_exp.comp_continuousOn
        (intervalIntegral.continuousOn_primitive_interval' hii_m h0_mem)).mono
        (by
          intro s hs
          rw [uIcc_of_le ((min_le_left 0 t₀).trans (le_max_left 0 T))]
          exact ⟨(min_le_right 0 t₀).trans hs.1, hs.2.trans (le_max_right 0 T)⟩)
    have hI1_ii : IntegrableOn (fun s ↦ u₁ s * E s * f₁ s) (Icc t₀ T) volume :=
      (memLp_top_integrableOn_Icc hf.memLp_f₁).continuousOn_mul
        (hu₁_cont.continuousOn.mul hE_cont) isCompact_Icc
    have hI2_ii : IntegrableOn (fun s ↦ u₂ s * E s * f₁ s) (Icc t₀ T) volume :=
      (memLp_top_integrableOn_Icc hf.memLp_f₁).continuousOn_mul
        (hu₂_cont.continuousOn.mul hE_cont) isCompact_Icc
    have hI1_cont : ContinuousOn (fun t ↦ ∫ s in t₀..t, u₁ s * E s * f₁ s) (Icc t₀ T) :=
      uIcc_of_le hT ▸ intervalIntegral.continuousOn_primitive_interval
        (by simpa only [uIcc_of_le hT] using hI1_ii)
    have hI2_cont : ContinuousOn (fun t ↦ ∫ s in t₀..t, u₂ s * E s * f₁ s) (Icc t₀ T) :=
      uIcc_of_le hT ▸ intervalIntegral.continuousOn_primitive_interval
        (by simpa only [uIcc_of_le hT] using hI2_ii)
    refine ((hu₂_cont.continuousOn.mul hI1_cont).sub
      (hu₁_cont.continuousOn.mul hI2_cont)).congr fun t ht ↦ ?_
    have hsub_t : Icc t₀ t ⊆ Icc t₀ T := Icc_subset_Icc_right ht.2
    have hI1_t : IntervalIntegrable (fun s ↦ u₁ s * E s * f₁ s) volume t₀ t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (hI1_ii.mono_set hsub_t)
    have hI2_t : IntervalIntegrable (fun s ↦ u₂ s * E s * f₁ s) volume t₀ t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (hI2_ii.mono_set hsub_t)
    have hcomb := (hI1_t.const_mul (u₂ t)).sub (hI2_t.const_mul (u₁ t))
    dsimp only [Pi.mul_apply, Pi.sub_apply]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hI1_t.const_mul (u₂ t)) (hI2_t.const_mul (u₁ t))]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [ODE.secondOrderFundamentalFun_eq_exp_mul ha₁Ext_loc ha₂Ext_loc t s]
    dsimp only [u₁, u₂, E]; ring
  have hf3_mem : MemLp f₃ ∞ (volume.restrict (Ici t₀)) := memLp_top_of_bound
    (hf3_cont.aestronglyMeasurable measurableSet_Ici) (essSupOn (Ici t₀) f₁ / α₁)
    ((ae_restrict_iff' measurableSet_Ici).mpr (Eventually.of_forall fun t ht ↦ by
      simpa only [Real.norm_eq_abs] using hf3_bnd t ht))
  have hf4_mem : MemLp f₄ ∞ (volume.restrict (Ici t₀)) := memLp_top_of_bound
    (hf4_cont.aestronglyMeasurable measurableSet_Ici) (essSupOn (Ici t₀) f₁ / (μ₂ * (α₁ - 2 * μ₂)))
    ((ae_restrict_iff' measurableSet_Ici).mpr (Eventually.of_forall fun t ht ↦ by
      simpa only [Real.norm_eq_abs] using hf4_bnd t ht))
  have hf5_mem : MemLp f₅ ∞ (volume.restrict (Ici t₀)) := memLp_top_of_bound
    (hf5_cont.aestronglyMeasurable measurableSet_Ici) (essSupOn (Ici t₀) f₂ / β₁)
    ((ae_restrict_iff' measurableSet_Ici).mpr (Eventually.of_forall fun t ht ↦ by
      simpa only [Real.norm_eq_abs] using hf5_bnd t ht))
  have hf3_le : ∀ t ≥ t₀, |f₃ t| ≤ F 1 := fun _ ht ↦
    abs_le_essSupOn_Ici_of_continuousOn hf3_cont hf3_mem ht
  have hf4_le : ∀ t ≥ t₀, |f₄ t| ≤ F 0 := fun _ ht ↦
    abs_le_essSupOn_Ici_of_continuousOn hf4_cont hf4_mem ht
  have hf5_le : ∀ t ≥ t₀, |f₅ t| ≤ F 3 := fun _ ht ↦
    abs_le_essSupOn_Ici_of_continuousOn hf5_cont hf5_mem ht
  -- Integral relations on `Ω = Icc t₀ t₁` for `x`, `v`, `u`.
  have hx_int : ∀ p ∈ Ω, ∀ q ∈ Ω, p ≤ q → x q - x p = ∫ ξ in p..q, v ξ := fun p hp q hq hpq ↦ by
    have hftc := hsol.locallyAC_x.integral_deriv_eq_sub hp.1 hq.1
    have hcongr : ∀ᵐ s, s ∈ uIoc p q → deriv x s = v s := Eventually.of_forall fun s hs ↦ by
      rw [uIoc_of_le hpq] at hs; exact (hsol.hasDerivAt_x_of_gt (hp.1.trans_lt hs.1)).deriv
    rw [intervalIntegral.integral_congr_ae hcongr] at hftc; exact hftc.symm
  have hv_int : ∀ p ∈ Ω, ∀ q ∈ Ω, p ≤ q → v q - v p = ∫ ξ in p..q, deriv v ξ :=
    fun p hp q hq _ ↦ (hsol.locallyAC_vel.integral_deriv_eq_sub hp.1 hq.1).symm
  have hu_int : ∀ p ∈ Ω, ∀ q ∈ Ω, p ≤ q → u q - u p = ∫ ξ in p..q, deriv u ξ :=
    fun p hp q hq _ ↦ (hsol.locallyAC_u.integral_deriv_eq_sub hp.1 hq.1).symm
  have hv_deriv_ae : ∀ᵐ s ∂volume.restrict Ω,
      HasDerivAt v (-eq.a₁ s * v (eq.h₁ s) - eq.a₂ s * x (eq.h₂ s) -
        eq.a₃ s * u (eq.h₃ s) + f₁ s) s :=
    hsol.ae_hasDerivAt_vel_Ici.filter_mono (ae_mono hres_sub)
  have hu_deriv_ae : ∀ᵐ s ∂volume.restrict Ω,
      HasDerivAt u (-eq.b₁ s * u (eq.g₁ s) - eq.b₂ s * x (eq.g₂ s) + f₂ s) s :=
    hsol.ae_hasDerivAt_u_Ici.filter_mono (ae_mono hres_sub)
  -- Row 2 (`3.1`): `‖x''‖_Ω ≤ ‖a₁‖‖x'‖_Ω + ‖a₂‖‖x‖_Ω + ‖a₃‖‖u‖_Ω + ‖f₁‖`.
  have hrow2_ae : ∀ᵐ s ∂volume.restrict Ω,
      |deriv v s| ≤ essSupOn (Ici t₀) eq.a₂ * X_u 0 + essSupOn (Ici t₀) eq.a₁ * X_u 1 +
        essSupOn (Ici t₀) eq.a₃ * X_u 3 + F 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hv_deriv_ae,
      ha₁_ae_Ω, ha₂_ae_Ω, ha₃_ae_Ω, hf₁_ae_Ω] with s hs hdv ha1 ha2 ha3 hf1
    have hs0 := ht₀.trans hs.1
    have hv1 := hv_le (eq.h₁ s) ((heq.h₁_le_self hs0).trans hs.2)
    have hx2 := hx_le (eq.h₂ s) ((heq.h₂_le_self hs0).trans hs.2)
    have hu3 := hu_le (eq.h₃ s) ((heq.h₃_le_self hs0).trans hs.2)
    rw [hdv.deriv]
    have htri : |-eq.a₁ s * v (eq.h₁ s) - eq.a₂ s * x (eq.h₂ s) -
        eq.a₃ s * u (eq.h₃ s) + f₁ s| ≤
        |eq.a₁ s| * |v (eq.h₁ s)| + |eq.a₂ s| * |x (eq.h₂ s)| +
          |eq.a₃ s| * |u (eq.h₃ s)| + |f₁ s| := by
      have h1 := abs_add_le (-eq.a₁ s * v (eq.h₁ s) - eq.a₂ s * x (eq.h₂ s) -
        eq.a₃ s * u (eq.h₃ s)) (f₁ s)
      have h2 := abs_sub (-eq.a₁ s * v (eq.h₁ s) - eq.a₂ s * x (eq.h₂ s)) (eq.a₃ s * u (eq.h₃ s))
      have h3 := abs_sub (-eq.a₁ s * v (eq.h₁ s)) (eq.a₂ s * x (eq.h₂ s))
      simp only [abs_neg, abs_mul] at h1 h2 h3 ⊢; linarith
    refine htri.trans ?_
    have hA₁_n := essSupOn_nonneg (Ici t₀) eq.a₁
    have hA₂_n := essSupOn_nonneg (Ici t₀) eq.a₂
    have hA₃_n := essSupOn_nonneg (Ici t₀) eq.a₃
    dsimp [F]; nlinarith [abs_nonneg (eq.a₁ s), abs_nonneg (eq.a₂ s), abs_nonneg (eq.a₃ s),
      abs_nonneg (v (eq.h₁ s)), abs_nonneg (x (eq.h₂ s)), abs_nonneg (u (eq.h₃ s))]
  have hrow2 : X_u 2 ≤ (stabilityMatrix t₀ eq *ᵥ X_u + F) 2 := by
    have hnn : 0 ≤ essSupOn (Ici t₀) eq.a₂ * X_u 0 + essSupOn (Ici t₀) eq.a₁ * X_u 1 +
        essSupOn (Ici t₀) eq.a₃ * X_u 3 + F 2 :=
      add_nonneg (add_nonneg (add_nonneg (mul_nonneg (essSupOn_nonneg _ _) hX0_nn)
        (mul_nonneg (essSupOn_nonneg _ _) hX1_nn)) (mul_nonneg (essSupOn_nonneg _ _) hX3_nn))
        (essSupOn_nonneg _ _)
    refine (essSupOn_le_of_ae_le hnn hrow2_ae).trans_eq ?_
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, X_u, F]
  have hdv_ae_Ω : ∀ᵐ ξ ∂volume.restrict Ω, |deriv v ξ| ≤ X_u 2 :=
    ae_abs_le_essSupOn_of_memLp (memLp_top_of_bound
      (measurable_deriv v).aestronglyMeasurable _
      (hrow2_ae.mono fun _ h ↦ by simpa only [Real.norm_eq_abs] using h))
  -- Row 4 (`3.4`): `‖u'‖_Ω ≤ ‖b₁‖‖u‖_Ω + ‖b₂‖‖x‖_Ω + ‖f₂‖`.
  have hrow4_ae : ∀ᵐ s ∂volume.restrict Ω,
      |deriv u s| ≤ essSupOn (Ici t₀) eq.b₂ * X_u 0 + essSupOn (Ici t₀) eq.b₁ * X_u 3 + F 4 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hu_deriv_ae,
      hb₁_ae_Ω, hb₂_ae_Ω, hf₂_ae_Ω] with s hs hdu hb1 hb2 hf2
    have hs0 := ht₀.trans hs.1
    have hu1 := hu_le (eq.g₁ s) ((heq.g₁_le_self hs0).trans hs.2)
    have hx2 := hx_le (eq.g₂ s) ((heq.g₂_le_self hs0).trans hs.2)
    rw [hdu.deriv]
    have htri : |-eq.b₁ s * u (eq.g₁ s) - eq.b₂ s * x (eq.g₂ s) + f₂ s| ≤
        |eq.b₁ s| * |u (eq.g₁ s)| + |eq.b₂ s| * |x (eq.g₂ s)| + |f₂ s| := by
      have h1 := abs_add_le (-eq.b₁ s * u (eq.g₁ s) - eq.b₂ s * x (eq.g₂ s)) (f₂ s)
      have h2 := abs_sub (-eq.b₁ s * u (eq.g₁ s)) (eq.b₂ s * x (eq.g₂ s))
      simp only [abs_neg, abs_mul] at h1 h2 ⊢; linarith
    refine htri.trans ?_
    dsimp [F]; nlinarith [essSupOn_nonneg (Ici t₀) eq.b₁, essSupOn_nonneg (Ici t₀) eq.b₂,
      abs_nonneg (eq.b₁ s), abs_nonneg (eq.b₂ s),
      abs_nonneg (u (eq.g₁ s)), abs_nonneg (x (eq.g₂ s))]
  have hrow4 : X_u 4 ≤ (stabilityMatrix t₀ eq *ᵥ X_u + F) 4 := by
    have hnn : 0 ≤ essSupOn (Ici t₀) eq.b₂ * X_u 0 + essSupOn (Ici t₀) eq.b₁ * X_u 3 + F 4 :=
      add_nonneg (add_nonneg (mul_nonneg (essSupOn_nonneg _ _) hX0_nn)
        (mul_nonneg (essSupOn_nonneg _ _) hX3_nn)) (essSupOn_nonneg _ _)
    refine (essSupOn_le_of_ae_le hnn hrow4_ae).trans_eq ?_
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, X_u, F]
  have hdu_ae_Ω : ∀ᵐ ξ ∂volume.restrict Ω, |deriv u ξ| ≤ X_u 4 :=
    ae_abs_le_essSupOn_of_memLp (memLp_top_of_bound
      (measurable_deriv u).aestronglyMeasurable _
      (hrow4_ae.mono fun _ h ↦ by simpa only [Real.norm_eq_abs] using h))
  have hv_sub_ae : ∀ᵐ s ∂volume.restrict Ω, |v s - v (eq.h₁ s)| ≤ eq.τ₁ * X_u 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hs0 := ht₀.trans hs.1
    exact abs_delay_sub_le_of_integral hs (heq.h₁_le_self hs0) (heq.delay_h₁ hs0).2 hX2_nn
      (fun _ hr ↦ vel_apply_of_le _ _ hr) hv_int
      (hsol.locallyAC_vel.intervalIntegrable_deriv le_rfl ht₁) hdv_ae_Ω
  have hx_sub_ae : ∀ᵐ s ∂volume.restrict Ω, |x s - x (eq.h₂ s)| ≤ eq.τ₂ * X_u 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hs0 := ht₀.trans hs.1
    exact abs_delay_sub_le_of_integral hs (heq.h₂_le_self hs0) (heq.delay_h₂ hs0).2 hX1_nn
      (fun _ hr ↦ hsol.x_eq_initial hr) hx_int
      (hv_cont.intervalIntegrable t₀ t₁)
      ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun _ h ↦ hv_le _ h.2))
  have hu_sub_ae : ∀ᵐ s ∂volume.restrict Ω, |u s - u (eq.g₁ s)| ≤ eq.σ₁ * X_u 4 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hs0 := ht₀.trans hs.1
    exact abs_delay_sub_le_of_integral hs (heq.g₁_le_self hs0) (heq.delay_g₁ hs0).2 hX4_nn
      (fun _ hr ↦ hsol.u_eq_initial hr) hu_int
      (hsol.locallyAC_u.intervalIntegrable_deriv le_rfl ht₁) hdu_ae_Ω
  -- Row 1 (`3.2`): `‖x'‖_Ω ≤ ‖a₂/a₁‖‖x‖_Ω + τ₁‖x''‖_Ω + ‖a₃/a₁‖‖u‖_Ω + ‖f₃‖`.
  have hrow1 : X_u 1 ≤ (stabilityMatrix t₀ eq *ᵥ X_u + F) 1 := by
    let g_v : ℝ → ℝ := fun s ↦ (v s - v (eq.h₁ s)) - (eq.a₂ s / eq.a₁ s) * x (eq.h₂ s) -
      (eq.a₃ s / eq.a₁ s) * u (eq.h₃ s)
    let h_v : ℝ → ℝ := fun s ↦ eq.a₁ s * g_v s
    let M_v := eq.τ₁ * X_u 2 + essSupOn (Ici t₀) (eq.a₂ / eq.a₁) * X_u 0 +
      essSupOn (Ici t₀) (eq.a₃ / eq.a₁) * X_u 3
    have hMv_nn : 0 ≤ M_v := add_nonneg (add_nonneg (mul_nonneg heq.τ₁_nonneg hX2_nn)
      (mul_nonneg (essSupOn_nonneg _ _) hX0_nn)) (mul_nonneg (essSupOn_nonneg _ _) hX3_nn)
    have hgv_m : AEStronglyMeasurable g_v (volume.restrict Ω) :=
      ((hv_cont.aestronglyMeasurable.sub (hcomp hv_cont hh1_m)).sub
        ((ha2_m.div₀ ha1_m).mul (hcomp hx_cont hh2_m))).sub
        ((ha3_m.div₀ ha1_m).mul (hcomp hu_cont hh3_m))
    have hgv_ae : ∀ᵐ s ∂volume.restrict Ω, |g_v s| ≤ M_v := by
      filter_upwards [ae_restrict_mem measurableSet_Icc, hv_sub_ae, ha₂₁_ae_Ω, ha₃₁_ae_Ω]
        with s hs hvs h21 h31
      have hs0 := ht₀.trans hs.1
      have hx2 := hx_le (eq.h₂ s) ((heq.h₂_le_self hs0).trans hs.2)
      have hu3 := hu_le (eq.h₃ s) ((heq.h₃_le_self hs0).trans hs.2)
      have htri : |g_v s| ≤ |v s - v (eq.h₁ s)| + |eq.a₂ s / eq.a₁ s| * |x (eq.h₂ s)| +
          |eq.a₃ s / eq.a₁ s| * |u (eq.h₃ s)| := by
        dsimp only [g_v]
        have h1 := abs_sub (v s - v (eq.h₁ s) - eq.a₂ s / eq.a₁ s * x (eq.h₂ s))
          (eq.a₃ s / eq.a₁ s * u (eq.h₃ s))
        have h2 := abs_sub (v s - v (eq.h₁ s)) (eq.a₂ s / eq.a₁ s * x (eq.h₂ s))
        simp only [abs_mul] at h1 h2; linarith
      refine htri.trans ?_
      dsimp [M_v]; nlinarith [abs_nonneg (eq.a₂ s / eq.a₁ s), abs_nonneg (eq.a₃ s / eq.a₁ s),
        abs_nonneg (x (eq.h₂ s)), abs_nonneg (u (eq.h₃ s))]
    have hhv_ii : IntervalIntegrable h_v volume t₀ t₁ :=
      intervalIntegrable_of_aestronglyMeasurable_ae_bound ht₁ (ha1_m.mul hgv_m) (by
        filter_upwards [ha₁_ae_Ω, hgv_ae] with s ha1 hg
        rw [abs_mul]; exact mul_le_mul ha1 hg (abs_nonneg _) (essSupOn_nonneg _ _))
    have hf1_ii := memLp_top_intervalIntegrable_Icc hf.memLp_f₁ ⟨ht₁, le_rfl⟩
    have ha1_ii := memLp_top_intervalIntegrable_Icc (heq.memLp_a₁_Ici ht₀) ⟨ht₁, le_rfl⟩
    have ha1v_ii := ha1_ii.neg.mul_continuousOn (hv_cont.continuousOn)
    have hv_int_eq : ∀ t ∈ Ω, v t = 0 + ∫ s in t₀..t, ((-eq.a₁) s * v s + (h_v s + f₁ s)) :=
      fun t ht ↦ by
      have hcongr : ∀ᵐ s ∂volume.restrict (Icc t₀ t),
          deriv v s = (-eq.a₁) s * v s + (h_v s + f₁ s) := by
        filter_upwards [ae_restrict_mem measurableSet_Icc,
          hv_deriv_ae.filter_mono (ae_mono (Measure.restrict_mono
            (Icc_subset_Icc_right ht.2) le_rfl))] with s hs hdv
        have ha1_ne : eq.a₁ s ≠ 0 := (hb.α₁_pos.trans_le (hb.a₁_ge hs.1)).ne'
        rw [hdv.deriv]; dsimp only [Pi.neg_apply, h_v, g_v]; field_simp [ha1_ne]; ring
      have hftc := hsol.locallyAC_vel.integral_deriv_eq_sub le_rfl ht.1
      have hv0 : v t₀ = 0 := vel_apply_of_le _ _ le_rfl
      change ∫ s in t₀..t, deriv v s = v t - v t₀ at hftc
      rw [hv0, sub_zero] at hftc
      have hc : ∫ s in t₀..t, deriv v s = ∫ s in t₀..t, ((-eq.a₁) s * v s + (h_v s + f₁ s)) := by
        refine intervalIntegral.integral_congr_ae ?_
        rw [uIoc_of_le ht.1]
        filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hcongr] with s hs hmem
        exact hs (Ioc_subset_Icc_self hmem)
      rw [zero_add, ← hc, hftc]
    have hif := ODE.eq_forwardIntegratingFactor_of_integralEq ht₁ ha1_ii.neg (hhv_ii.add hf1_ii)
      ha1v_ii hv_int_eq
    have hpt : ∀ t ∈ Ω, |v t| ≤ M_v + F 1 := fun t ht ↦ by
      have hsub_t : Icc t₀ t ⊆ Ω := Icc_subset_Icc_right ht.2
      have hvt := hif t ht
      rw [ODE.forwardIntegratingFactor_apply, zero_mul, zero_add] at hvt
      have ha1_t := ha1_ii.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le ht₁]; exact hsub_t)
      have hhv_t := hhv_ii.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le ht₁]; exact hsub_t)
      have hf1_t := hf1_ii.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le ht₁]; exact hsub_t)
      have hE_cont : ContinuousOn (fun s ↦ Real.exp (-∫ ξ in s..t, eq.a₁ ξ)) (uIcc t₀ t) := by
        have hcont := intervalIntegral.continuousOn_primitive_interval_left (by
          rw [uIcc_of_le ht.1]; exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mp ha1_t)
        exact Real.continuous_exp.comp_continuousOn hcont.neg
      have hKg_ii : IntervalIntegrable
          (fun s ↦ (Real.exp (-∫ ξ in s..t, eq.a₁ ξ) * eq.a₁ s) * g_v s) volume t₀ t :=
        IntervalIntegrable.congr_ae (hhv_t.continuousOn_mul hE_cont)
          (Eventually.of_forall fun _ ↦ by dsimp only [h_v]; ring)
      have h_split : ∫ s in t₀..t, Real.exp (∫ ξ in s..t, (-eq.a₁) ξ) * (h_v s + f₁ s) =
          (∫ s in t₀..t, (Real.exp (-∫ ξ in s..t, eq.a₁ ξ) * eq.a₁ s) * g_v s) + f₃ t := by
        have hcongr : ∫ s in t₀..t, Real.exp (∫ ξ in s..t, (-eq.a₁) ξ) * (h_v s + f₁ s) =
            ∫ s in t₀..t, ((Real.exp (-∫ ξ in s..t, eq.a₁ ξ) * eq.a₁ s) * g_v s +
              Real.exp (-∫ ξ in s..t, eq.a₁ ξ) * f₁ s) := by
          refine intervalIntegral.integral_congr fun s _ ↦ ?_
          simp only [Pi.neg_apply, intervalIntegral.integral_neg, h_v]; ring
        rw [hcongr, intervalIntegral.integral_add hKg_ii (hf1_t.continuousOn_mul hE_cont)]
      rw [hvt, h_split]
      have hK_ii : IntervalIntegrable (fun s ↦ Real.exp (-∫ ξ in s..t, eq.a₁ ξ) * eq.a₁ s)
          volume t₀ t := ha1_t.continuousOn_mul hE_cont
      have hkern := abs_integral_mul_le_of_nonneg_kernel ht.1 hMv_nn
        (fun s hs ↦ mul_nonneg (Real.exp_pos _).le (hb.α₁_pos.le.trans (hb.a₁_ge hs.1)))
        (hgv_ae.filter_mono (ae_mono (Measure.restrict_mono hsub_t le_rfl)))
        hK_ii hKg_ii (integral_exp_neg_mul_le_one ha1_t ht.1)
      have h3 := hf3_le t ht.1
      exact (abs_add_le _ _).trans (add_le_add (hkern.trans_eq (mul_one M_v)) h3)
    refine (Real.sSup_le (by rintro _ ⟨t, ht, rfl⟩; exact hpt t ht)
      (add_nonneg hMv_nn (essSupOn_nonneg _ _))).trans_eq ?_
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, X_u, F, M_v]; ring
  -- Row 3 (`3.5`): `‖u‖_Ω ≤ ‖b₂/b₁‖‖x‖_Ω + σ₁‖u'‖_Ω + ‖f₅‖`.
  have hrow3 : X_u 3 ≤ (stabilityMatrix t₀ eq *ᵥ X_u + F) 3 := by
    let g_u : ℝ → ℝ := fun s ↦ (u s - u (eq.g₁ s)) - (eq.b₂ s / eq.b₁ s) * x (eq.g₂ s)
    let h_u : ℝ → ℝ := fun s ↦ eq.b₁ s * g_u s
    let M_u := essSupOn (Ici t₀) (eq.b₂ / eq.b₁) * X_u 0 + eq.σ₁ * X_u 4
    have hMu_nn : 0 ≤ M_u := add_nonneg (mul_nonneg (essSupOn_nonneg _ _) hX0_nn)
      (mul_nonneg heq.σ₁_nonneg hX4_nn)
    have hgu_m : AEStronglyMeasurable g_u (volume.restrict Ω) :=
      (hu_cont.aestronglyMeasurable.sub (hcomp hu_cont hg1_m)).sub
        ((hb2_m.div₀ hb1_m).mul (hcomp hx_cont hg2_m))
    have hgu_ae : ∀ᵐ s ∂volume.restrict Ω, |g_u s| ≤ M_u := by
      filter_upwards [ae_restrict_mem measurableSet_Icc, hu_sub_ae, hb₂₁_ae_Ω] with s hs hus hb21
      have hs0 := ht₀.trans hs.1
      have hx2 := hx_le (eq.g₂ s) ((heq.g₂_le_self hs0).trans hs.2)
      have htri : |g_u s| ≤ |u s - u (eq.g₁ s)| + |eq.b₂ s / eq.b₁ s| * |x (eq.g₂ s)| := by
        dsimp only [g_u]
        simpa only [abs_mul] using abs_sub (u s - u (eq.g₁ s)) (eq.b₂ s / eq.b₁ s * x (eq.g₂ s))
      refine htri.trans ?_
      dsimp [M_u]; nlinarith [abs_nonneg (eq.b₂ s / eq.b₁ s), abs_nonneg (x (eq.g₂ s))]
    have hhu_ii : IntervalIntegrable h_u volume t₀ t₁ :=
      intervalIntegrable_of_aestronglyMeasurable_ae_bound ht₁ (hb1_m.mul hgu_m) (by
        filter_upwards [hb₁_ae_Ω, hgu_ae] with s hb1 hg
        rw [abs_mul]; exact mul_le_mul hb1 hg (abs_nonneg _) (essSupOn_nonneg _ _))
    have hf2_ii := memLp_top_intervalIntegrable_Icc hf.memLp_f₂ ⟨ht₁, le_rfl⟩
    have hb1_ii := memLp_top_intervalIntegrable_Icc (heq.memLp_b₁_Ici ht₀) ⟨ht₁, le_rfl⟩
    have hb1u_ii := hb1_ii.neg.mul_continuousOn (hu_cont.continuousOn)
    have hu_int_eq : ∀ t ∈ Ω, u t = 0 + ∫ s in t₀..t, ((-eq.b₁) s * u s + (h_u s + f₂ s)) :=
      fun t ht ↦ by
      have hcongr : ∀ᵐ s ∂volume.restrict (Icc t₀ t),
          deriv u s = (-eq.b₁) s * u s + (h_u s + f₂ s) := by
        filter_upwards [ae_restrict_mem measurableSet_Icc,
          hu_deriv_ae.filter_mono (ae_mono (Measure.restrict_mono
            (Icc_subset_Icc_right ht.2) le_rfl))] with s hs hdu
        have hb1_ne : eq.b₁ s ≠ 0 := (hb.β₁_pos.trans_le (hb.b₁_ge hs.1)).ne'
        rw [hdu.deriv]; dsimp only [Pi.neg_apply, h_u, g_u]; field_simp [hb1_ne]; ring
      have hftc := hsol.locallyAC_u.integral_deriv_eq_sub le_rfl ht.1
      rw [hsol.u_t₀, Pi.zero_apply, sub_zero] at hftc
      have hc : ∫ s in t₀..t, deriv u s = ∫ s in t₀..t, ((-eq.b₁) s * u s + (h_u s + f₂ s)) := by
        refine intervalIntegral.integral_congr_ae ?_
        rw [uIoc_of_le ht.1]
        filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hcongr] with s hs hmem
        exact hs (Ioc_subset_Icc_self hmem)
      rw [zero_add, ← hc, hftc]
    have hif := ODE.eq_forwardIntegratingFactor_of_integralEq ht₁ hb1_ii.neg (hhu_ii.add hf2_ii)
      hb1u_ii hu_int_eq
    have hpt : ∀ t ∈ Ω, |u t| ≤ M_u + F 3 := fun t ht ↦ by
      have hsub_t : Icc t₀ t ⊆ Ω := Icc_subset_Icc_right ht.2
      have hut := hif t ht
      rw [ODE.forwardIntegratingFactor_apply, zero_mul, zero_add] at hut
      have hb1_t := hb1_ii.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le ht₁]; exact hsub_t)
      have hhu_t := hhu_ii.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le ht₁]; exact hsub_t)
      have hf2_t := hf2_ii.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le ht₁]; exact hsub_t)
      have hE_cont : ContinuousOn (fun s ↦ Real.exp (-∫ ξ in s..t, eq.b₁ ξ)) (uIcc t₀ t) := by
        have hcont := intervalIntegral.continuousOn_primitive_interval_left (by
          rw [uIcc_of_le ht.1]; exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mp hb1_t)
        exact Real.continuous_exp.comp_continuousOn hcont.neg
      have hKg_ii : IntervalIntegrable
          (fun s ↦ (Real.exp (-∫ ξ in s..t, eq.b₁ ξ) * eq.b₁ s) * g_u s) volume t₀ t :=
        IntervalIntegrable.congr_ae (hhu_t.continuousOn_mul hE_cont)
          (Eventually.of_forall fun _ ↦ by dsimp only [h_u]; ring)
      have h_split : ∫ s in t₀..t, Real.exp (∫ ξ in s..t, (-eq.b₁) ξ) * (h_u s + f₂ s) =
          (∫ s in t₀..t, (Real.exp (-∫ ξ in s..t, eq.b₁ ξ) * eq.b₁ s) * g_u s) + f₅ t := by
        have hcongr : ∫ s in t₀..t, Real.exp (∫ ξ in s..t, (-eq.b₁) ξ) * (h_u s + f₂ s) =
            ∫ s in t₀..t, ((Real.exp (-∫ ξ in s..t, eq.b₁ ξ) * eq.b₁ s) * g_u s +
              Real.exp (-∫ ξ in s..t, eq.b₁ ξ) * f₂ s) := by
          refine intervalIntegral.integral_congr fun s _ ↦ ?_
          simp only [Pi.neg_apply, intervalIntegral.integral_neg, h_u]; ring
        rw [hcongr, intervalIntegral.integral_add hKg_ii (hf2_t.continuousOn_mul hE_cont)]
      rw [hut, h_split]
      have hK_ii : IntervalIntegrable (fun s ↦ Real.exp (-∫ ξ in s..t, eq.b₁ ξ) * eq.b₁ s)
          volume t₀ t := hb1_t.continuousOn_mul hE_cont
      have hkern := abs_integral_mul_le_of_nonneg_kernel ht.1 hMu_nn
        (fun s hs ↦ mul_nonneg (Real.exp_pos _).le (hb.β₁_pos.le.trans (hb.b₁_ge hs.1)))
        (hgu_ae.filter_mono (ae_mono (Measure.restrict_mono hsub_t le_rfl)))
        hK_ii hKg_ii (integral_exp_neg_mul_le_one hb1_t ht.1)
      exact (abs_add_le _ _).trans (add_le_add (hkern.trans_eq (mul_one M_u)) (hf5_le t ht.1))
    refine (Real.sSup_le (by rintro _ ⟨t, ht, rfl⟩; exact hpt t ht)
      (add_nonneg hMu_nn (essSupOn_nonneg _ _))).trans_eq ?_
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, X_u, F, M_u]
  -- Row 0 (`3.3`): `‖x‖_Ω ≤ τ₂‖x'‖_Ω + τ₁‖a₁/a₂‖‖x''‖_Ω + ‖a₃/a₂‖‖u‖_Ω + ‖f₄‖`.
  have hrow0 : X_u 0 ≤ (stabilityMatrix t₀ eq *ᵥ X_u + F) 0 := by
    let g_x : ℝ → ℝ := fun s ↦ (eq.a₁ s / eq.a₂ s) * (v s - v (eq.h₁ s)) +
      (x s - x (eq.h₂ s)) - (eq.a₃ s / eq.a₂ s) * u (eq.h₃ s)
    let h_x : ℝ → ℝ := fun s ↦ eq.a₂ s * g_x s
    let M_x := eq.τ₂ * X_u 1 + eq.τ₁ * essSupOn (Ici t₀) (eq.a₁ / eq.a₂) * X_u 2 +
      essSupOn (Ici t₀) (eq.a₃ / eq.a₂) * X_u 3
    have hMx_nn : 0 ≤ M_x := add_nonneg (add_nonneg (mul_nonneg heq.τ₂_nonneg hX1_nn)
      (mul_nonneg (mul_nonneg heq.τ₁_nonneg (essSupOn_nonneg _ _)) hX2_nn))
      (mul_nonneg (essSupOn_nonneg _ _) hX3_nn)
    have hgx_m : AEStronglyMeasurable g_x (volume.restrict Ω) :=
      (((ha1_m.div₀ ha2_m).mul (hv_cont.aestronglyMeasurable.sub (hcomp hv_cont hh1_m))).add
        (hx_cont.aestronglyMeasurable.sub (hcomp hx_cont hh2_m))).sub
        ((ha3_m.div₀ ha2_m).mul (hcomp hu_cont hh3_m))
    have hgx_ae : ∀ᵐ s ∂volume.restrict Ω, |g_x s| ≤ M_x := by
      filter_upwards [ae_restrict_mem measurableSet_Icc, hv_sub_ae, hx_sub_ae,
        ha₁₂_ae_Ω, ha₃₂_ae_Ω] with s hs hvs hxs h12 h32
      have hs0 := ht₀.trans hs.1
      have hu3 := hu_le (eq.h₃ s) ((heq.h₃_le_self hs0).trans hs.2)
      have htri : |g_x s| ≤ |eq.a₁ s / eq.a₂ s| * |v s - v (eq.h₁ s)| + |x s - x (eq.h₂ s)| +
          |eq.a₃ s / eq.a₂ s| * |u (eq.h₃ s)| := by
        dsimp only [g_x]
        have h1 := abs_sub (eq.a₁ s / eq.a₂ s * (v s - v (eq.h₁ s)) + (x s - x (eq.h₂ s)))
          (eq.a₃ s / eq.a₂ s * u (eq.h₃ s))
        have h2 := abs_add_le (eq.a₁ s / eq.a₂ s * (v s - v (eq.h₁ s))) (x s - x (eq.h₂ s))
        simp only [abs_mul] at h1 h2; linarith
      refine htri.trans ?_
      dsimp [M_x]; nlinarith [abs_nonneg (eq.a₁ s / eq.a₂ s), abs_nonneg (eq.a₃ s / eq.a₂ s),
        abs_nonneg (v s - v (eq.h₁ s)), abs_nonneg (u (eq.h₃ s))]
    have hhx_ii : IntervalIntegrable h_x volume t₀ t₁ :=
      intervalIntegrable_of_aestronglyMeasurable_ae_bound ht₁ (ha2_m.mul hgx_m) (by
        filter_upwards [ha₂_ae_Ω, hgx_ae] with s ha2 hg
        rw [abs_mul]; exact mul_le_mul ha2 hg (abs_nonneg _) (essSupOn_nonneg _ _))
    have hf1_ii := memLp_top_intervalIntegrable_Icc hf.memLp_f₁ ⟨ht₁, le_rfl⟩
    have hhx_int : IntegrableOn (fun s ↦ h_x s + f₁ s) Ω volume :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht₁).mp (hhx_ii.add hf1_ii)
    have hode_ae : ∀ᵐ s ∂volume.restrict Ω,
        HasDerivAt v (-a₁Ext s * v s - a₂Ext s * x s + (h_x s + f₁ s)) s := by
      filter_upwards [ae_restrict_mem measurableSet_Icc, hv_deriv_ae] with s hs hdv
      have ha2_ne : eq.a₂ s ≠ 0 := (hb.α₂_pos.trans_le (hb.a₂_ge hs.1)).ne'
      refine hdv.congr_deriv ?_
      rw [show a₁Ext s = eq.a₁ s from ha₁Ext_eq s hs.1,
        show a₂Ext s = eq.a₂ s from ha₂Ext_eq s hs.1]
      dsimp only [h_x, g_x]; field_simp [ha2_ne]; ring
    have hvop := ODE.eq_intervalIntegral_secondOrderFundamentalFun ha₁Ext_loc ha₂Ext_loc ht₁
      (hsol.x_t₀) (vel_apply_of_le _ _ le_rfl)
      (fun t ht ↦ (hsol.hasDerivWithinAt_x ht.1).mono Icc_subset_Ici_self)
      (hsol.locallyAC_vel.absolutelyContinuousOnInterval le_rfl ht₁) hhx_int hode_ae
    have hpt : ∀ t ∈ Ω, |x t| ≤ M_x + F 0 := fun t ht ↦ by
      have hsub_t : Icc t₀ t ⊆ Ω := Icc_subset_Icc_right ht.2
      have hxt := hvop t ht
      have hhx_t := hhx_ii.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le ht₁]; exact hsub_t)
      have hf1_t := hf1_ii.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le ht₁]; exact hsub_t)
      have hX_cont : ContinuousOn (fun s ↦ ODE.secondOrderFundamentalFun a₁Ext a₂Ext t s)
          (uIcc t₀ t) :=
        (ODE.secondOrderFundamentalFun_continuous_snd ha₁Ext_loc ha₂Ext_loc t).continuousOn
      have hKg_ii : IntervalIntegrable
          (fun s ↦ (ODE.secondOrderFundamentalFun a₁Ext a₂Ext t s * eq.a₂ s) * g_x s)
          volume t₀ t :=
        IntervalIntegrable.congr_ae (hhx_t.continuousOn_mul hX_cont)
          (Eventually.of_forall fun _ ↦ by dsimp only [h_x]; ring)
      have h_split : ∫ s in t₀..t, ODE.secondOrderFundamentalFun a₁Ext a₂Ext t s * (h_x s + f₁ s) =
          (∫ s in t₀..t, (ODE.secondOrderFundamentalFun a₁Ext a₂Ext t s * eq.a₂ s) * g_x s) +
            f₄ t := by
        have hcongr : ∫ s in t₀..t, ODE.secondOrderFundamentalFun a₁Ext a₂Ext t s * (h_x s + f₁ s) =
            ∫ s in t₀..t, ((ODE.secondOrderFundamentalFun a₁Ext a₂Ext t s * eq.a₂ s) * g_x s +
              ODE.secondOrderFundamentalFun a₁Ext a₂Ext t s * f₁ s) := by
          refine intervalIntegral.integral_congr fun s _ ↦ ?_
          dsimp only [h_x]; ring
        rw [hcongr, intervalIntegral.integral_add hKg_ii (hf1_t.continuousOn_mul hX_cont)]
      have hK_ii :=
        (memLp_top_intervalIntegrable_Icc (heq.memLp_a₂_Ici ht₀) ht).continuousOn_mul hX_cont
      have hK_int_le :
          ∫ s in t₀..t, (ODE.secondOrderFundamentalFun a₁Ext a₂Ext t s * eq.a₂ s) ≤ 1 := by
        have hcongr : ∫ s in t₀..t, ODE.secondOrderFundamentalFun a₁Ext a₂Ext t s * eq.a₂ s =
            ∫ s in t₀..t, ODE.secondOrderFundamentalFun a₁Ext a₂Ext t s * a₂Ext s := by
          refine intervalIntegral.integral_congr fun s hs ↦ ?_
          rw [uIcc_of_le ht.1] at hs
          rw [show a₂Ext s = eq.a₂ s from ha₂Ext_eq s hs.1]
        rw [hcongr]
        exact ODE.integral_secondOrderFundamentalFun_mul_le_one ha₁Ext_loc ha₂Ext_loc hb.α₁_pos
          hb.four_mul_A₂_le (ha₁Ext_ae.mono fun _ h ↦ h.1) (ha₂Ext_ae.mono fun _ h ↦ h.2) ht.1
      have hkern := abs_integral_mul_le_of_nonneg_kernel ht.1 hMx_nn
        (fun s hs ↦ mul_nonneg (ODE.secondOrderFundamentalFun_nonneg ha₁Ext_loc ha₂Ext_loc hb.α₁_pos
          hb.four_mul_A₂_le (ha₁Ext_ae.mono fun _ h ↦ h.1) (ha₂Ext_ae.mono fun _ h ↦ h.2)
          hs.1 hs.2) (hb.α₂_pos.le.trans (hb.a₂_ge hs.1)))
        (hgx_ae.filter_mono (ae_mono (Measure.restrict_mono hsub_t le_rfl)))
        hK_ii hKg_ii hK_int_le
      rw [hxt, h_split]
      exact (abs_add_le _ _).trans (add_le_add (hkern.trans_eq (mul_one M_x)) (hf4_le t ht.1))
    refine (Real.sSup_le (by rintro _ ⟨t, ht, rfl⟩; exact hpt t ht)
      (add_nonneg hMx_nn (essSupOn_nonneg _ _))).trans_eq ?_
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, X_u, F, M_x]
  refine ⟨fun i ↦ ?_, ⟨max (essSupOn (Ici t₀) f₁ / α₁)
      (max (essSupOn (Ici t₀) f₁ / (μ₂ * (α₁ - 2 * μ₂))) (essSupOn (Ici t₀) f₂ / β₁)),
      fun t ht ↦ ⟨(hf3_bnd t ht).trans (le_max_left _ _),
        (hf4_bnd t ht).trans ((le_max_left _ _).trans (le_max_right _ _)),
        (hf5_bnd t ht).trans ((le_max_right _ _).trans (le_max_right _ _))⟩⟩,
    hf3_mem, hf4_mem, hf5_mem⟩
  fin_cases i
  · exact hrow0
  · exact hrow1
  · exact hrow2
  · exact hrow3
  · exact hrow4

/-- **Theorem 2.1** (`\label{theorem3.1}`, `main.tex:276–379`, spectral-radius form):
if there exists `t₀ ≥ 0` on `[t₀, ∞)` such that `0 < αᵢ ≤ aᵢ(t) ≤ Aᵢ` (`i = 1, 2`),
`|a₃(t)| ≤ A₃`, `0 < β₁ ≤ b₁(t) ≤ B₁`, `|b₂(t)| ≤ B₂`, `α₁² ≥ 4 A₂`, and the `5 × 5` stability
matrix `stabilityMatrix t₀ eq` has Perron root `< 1`, then system `(2.1)–(2.2)` is uniformly
exponentially stable. -/
theorem theorem31_uniformExpStable {eq : CoupledDelayEq} (heq : eq.IsAdmissible)
    {t₀ α₁ A₁ α₂ A₂ A₃ β₁ B₁ B₂ : ℝ} (ht₀ : 0 ≤ t₀)
    (hb : Theorem31Bounds eq t₀ α₁ A₁ α₂ A₂ A₃ β₁ B₁ B₂)
    (hroot : Matrix.perronRoot (stabilityMatrix t₀ eq) < 1) :
    IsUniformlyExpStable eq := by
  have hnn := heq.stabilityMatrix_isEntrywiseNonneg t₀
  have hM : ((1 : Matrix (Fin 5) (Fin 5) ℝ) - stabilityMatrix t₀ eq).IsNonsingularMMatrix := by
    have h := ((Matrix.tfae_perronRoot_lt hnn zero_lt_one).out 1 2).mp hroot
    simpa only [one_smul] using h
  have hmul_inv : ((1 : Matrix (Fin 5) (Fin 5) ℝ) - stabilityMatrix t₀ eq) *
      ((1 : Matrix (Fin 5) (Fin 5) ℝ) - stabilityMatrix t₀ eq)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hM.isUnit)
  refine bohlPerron_uniformExpStable heq ⟨t₀, ht₀, fun f₁ f₂ hf x u hsol ↦ ?_⟩
  let a₁Ext : ℝ → ℝ := fun s ↦ if t₀ ≤ s then eq.a₁ s else α₁
  let a₂Ext : ℝ → ℝ := fun s ↦ if t₀ ≤ s then eq.a₂ s else α₂
  let f₃ : ℝ → ℝ := fun t ↦ ∫ s in t₀..t, Real.exp (-∫ ξ in s..t, eq.a₁ ξ) * f₁ s
  let f₄ : ℝ → ℝ := fun t ↦ ∫ s in t₀..t, ODE.secondOrderFundamentalFun a₁Ext a₂Ext t s * f₁ s
  let f₅ : ℝ → ℝ := fun t ↦ ∫ s in t₀..t, Real.exp (-∫ ξ in s..t, eq.b₁ ξ) * f₂ s
  let F : Fin 5 → ℝ := ![essSupOn (Ici t₀) f₄, essSupOn (Ici t₀) f₃, essSupOn (Ici t₀) f₁,
    essSupOn (Ici t₀) f₅, essSupOn (Ici t₀) f₂]
  let B : Fin 5 → ℝ := ((1 : Matrix (Fin 5) (Fin 5) ℝ) - stabilityMatrix t₀ eq)⁻¹ *ᵥ F
  have hbound : ∀ t ≥ t₀, |x t| ≤ B 0 ∧ |u t| ≤ B 3 := fun t ht ↦ by
    obtain ⟨hrow, _, _, _, _⟩ :=
      theorem31_interval_matrix_bound heq ht₀ hb hf hsol (le_max_left t₀ t)
    let Ω := Icc t₀ (max t₀ t)
    let v := vel 0 t₀ x
    let X_u : Fin 5 → ℝ := ![sSup ((fun r ↦ |x r|) '' Ω), sSup ((fun r ↦ |v r|) '' Ω),
      essSupOn Ω (deriv v), sSup ((fun r ↦ |u r|) '' Ω), essSupOn Ω (deriv u)]
    have hMX : ((1 - stabilityMatrix t₀ eq) *ᵥ X_u) ≤ (1 - stabilityMatrix t₀ eq) *ᵥ B := by
      intro i
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
      have hB_eq : ((1 - stabilityMatrix t₀ eq) *ᵥ B) i = F i := by
        dsimp only [B]; rw [Matrix.mulVec_mulVec, hmul_inv, Matrix.one_mulVec]
      have hrow_i : X_u i ≤ (stabilityMatrix t₀ eq *ᵥ X_u + F) i := hrow i
      rw [Pi.add_apply] at hrow_i
      rw [hB_eq]; linarith [hrow_i]
    have hX_le_B : X_u ≤ B := Matrix.IsNonsingularMMatrix.le_of_mulVec_le hM hMX
    have hx_mem : |x t| ≤ X_u 0 := le_csSup
      (isCompact_Icc.bddAbove_image (hsol.continuousOn_x.mono Icc_subset_Ici_self).abs)
      ⟨t, ⟨ht, le_max_right _ _⟩, rfl⟩
    have hu_mem : |u t| ≤ X_u 3 := le_csSup
      (isCompact_Icc.bddAbove_image (hsol.continuousOn_u.mono Icc_subset_Ici_self).abs)
      ⟨t, ⟨ht, le_max_right _ _⟩, rfl⟩
    exact ⟨hx_mem.trans (hX_le_B 0), hu_mem.trans (hX_le_B 3)⟩
  exact ⟨⟨B 0, fun t ht ↦ (hbound t ht).1⟩, ⟨B 3, fun t ht ↦ (hbound t ht).2⟩⟩

/-- **Theorem 2.1** (`\label{theorem3.1}`, `main.tex:281`, M-matrix form):
equivalent reformulation assuming `(1 - stabilityMatrix t₀ eq).IsNonsingularMMatrix`. -/
theorem theorem31_uniformExpStable_of_isNonsingularMMatrix {eq : CoupledDelayEq}
    (heq : eq.IsAdmissible) {t₀ α₁ A₁ α₂ A₂ A₃ β₁ B₁ B₂ : ℝ} (ht₀ : 0 ≤ t₀)
    (hb : Theorem31Bounds eq t₀ α₁ A₁ α₂ A₂ A₃ β₁ B₁ B₂)
    (hM : ((1 : Matrix (Fin 5) (Fin 5) ℝ) - stabilityMatrix t₀ eq).IsNonsingularMMatrix) :
    IsUniformlyExpStable eq :=
  theorem31_uniformExpStable heq ht₀ hb <| by
    have h := ((Matrix.tfae_perronRoot_lt (heq.stabilityMatrix_isEntrywiseNonneg t₀)
      zero_lt_one).out 2 1).mp
    rw [one_smul] at h
    exact h hM

end Theorem31

end Papers.arxiv_2206_05792
