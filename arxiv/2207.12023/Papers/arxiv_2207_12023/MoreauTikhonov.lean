module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Ernö Csetnek, Mikhail A.
   Karapetyants, "A fast continuous time approach for non-smooth convex optimization with time
   scaling and Tikhonov regularization", arXiv:2207.12023, https://arxiv.org/abs/2207.12023.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_12023.Defs

import PaperLib.Analysis.ODE.QuasiFejer
import PaperLib.Analysis.Variational.DirectMethod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Moreau Envelope Calculus, Tikhonov Regularization, and Asymptotic Lemmas for `arxiv-2207.12023`

Preparatory analytical results for Csetnek–Karapetyants (`arXiv:2207.12023`): the Appendix
convergence lemmas (`L_1`, `L_2`, `L_3`), semigroup and proximal composition identities for
iterated Moreau envelopes (`L_0`), joint `(τ, x)` Lipschitz regularity and Fréchet
differentiability of the Moreau envelope (`\eqref{Moreau_lambda_deriv}`), and Tikhonov
regularization bounds and strong convergence (`\eqref{FOOC}`, `\eqref{T_0}`, `\eqref{T_1}`).

## Main declarations

* Appendix lemmas: `Papers.arxiv_2207_12023.exists_tendsto_of_ae_deriv_le_integrableOn`,
  `Papers.arxiv_2207_12023.tendsto_of_add_div_mul_deriv_tendsto`,
  `Papers.arxiv_2207_12023.tendsto_of_add_div_mul_deriv_tendsto_real`,
  `Papers.arxiv_2207_12023.tendsto_div_mul_integral_mul_zero`.
* Iterated Moreau envelopes (`L_0`): `Papers.arxiv_2207_12023.isProper_coe_moreauEnvelope`,
  `Papers.arxiv_2207_12023.convex_epigraph_coe_moreauEnvelope`,
  `Papers.arxiv_2207_12023.lowerSemicontinuous_coe_moreauEnvelope`,
  `Papers.arxiv_2207_12023.proximalMap_moreauEnvelope`,
  `Papers.arxiv_2207_12023.moreauEnvelope_moreauEnvelope`.
* Joint `(τ, x)` proximal/gradient regularity and envelope chain rule:
  `Papers.arxiv_2207_12023.proximalMap_param_shift`,
  `Papers.arxiv_2207_12023.norm_proximalMap_sub_le_div`,
  `Papers.arxiv_2207_12023.norm_proximalMap_sub_le`,
  `Papers.arxiv_2207_12023.norm_moreauGrad_sub_le`,
  `Papers.arxiv_2207_12023.continuousOn_proximalMap_uncurry`,
  `Papers.arxiv_2207_12023.continuousOn_moreauGrad_uncurry`,
  `Papers.arxiv_2207_12023.hasFDerivAt_moreauEnvelope_uncurry`,
  `Papers.arxiv_2207_12023.hasDerivAt_moreauEnvelope_param`,
  `Papers.arxiv_2207_12023.hasDerivAt_moreauEnvelope_comp`,
  `Papers.arxiv_2207_12023.absolutelyContinuousOnInterval_moreauEnvelope_comp`.
* Tikhonov regularization and asymptotic convergence:
  `Papers.arxiv_2207_12023.tikhonovMinimizer_eq_proximalMap_sum`,
  `Papers.arxiv_2207_12023.moreauGrad_tikhonovMinimizer_add_smul_eq_zero`,
  `Papers.arxiv_2207_12023.tikhonovPhi_sub_ge`,
  `Papers.arxiv_2207_12023.half_moreauEnvelope_add_tikhonov_sub_ge`,
  `Papers.arxiv_2207_12023.norm_tikhonovMinimizer_le`,
  `Papers.arxiv_2207_12023.tendsto_proximalMap_atTop`,
  `Papers.arxiv_2207_12023.tikhonovMinimizer_norm_le_and_tendsto`,
  `Papers.arxiv_2207_12023.tendsto_tikhonovMinimizer`.

## Source correspondence

* `arXiv:2207.12023`:
  * Section 1 (`\eqref{Moreau_lambda_deriv}`, lines 113–116):
    `hasDerivAt_moreauEnvelope_param`, `hasDerivAt_moreauEnvelope_comp`.
  * Section 2 (Lemma `L_0`, lines 193–204): `proximalMap_moreauEnvelope`,
    `moreauEnvelope_moreauEnvelope`.
  * Section 2 (`\eqref{FOOC}`, Lemma `A_0`, `\eqref{T_0}`, `\eqref{T_1}`, lines 206–249):
    `moreauGrad_tikhonovMinimizer_add_smul_eq_zero`, `norm_tikhonovMinimizer_le`,
    `tendsto_proximalMap_atTop`, `tikhonovMinimizer_norm_le_and_tendsto`,
    `tendsto_tikhonovMinimizer`.
  * Appendix (Lemmas `L_1`, `L_2`, `L_3`, lines 1501–1520):
    `exists_tendsto_of_ae_deriv_le_integrableOn`,
    `tendsto_of_add_div_mul_deriv_tendsto`, `tendsto_div_mul_integral_mul_zero`.

## Formalization Notes

* Appendix Lemma `L_3` (line 1515) assumes `δ > 0`, whereas the non-negative integral estimate
  holds for every real `δ : ℝ` (formalized without requiring `0 < δ`).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2207_12023

section AppendixLemmas

/-- Continuous-time integrable quasi-Fejér convergence: if `f : ℝ → ℝ` is locally absolutely
continuous and bounded below on `[t₀, ∞)` and `deriv f t ≤ g t` a.e. on `[t₀, ∞)` for some
`g ∈ L¹([t₀, ∞))`, then `f t` converges to a finite real limit as `t → +∞`. -/
theorem exists_tendsto_of_ae_deriv_le_integrableOn {f : ℝ → ℝ} {t₀ : ℝ}
    (hf : ∀ a b, t₀ ≤ a → a ≤ b → AbsolutelyContinuousOnInterval f a b)
    (hf_bdd : BddBelow (f '' Ici t₀))
    (hg : ∃ g : ℝ → ℝ, IntegrableOn g (Ici t₀) ∧
      ∀ᵐ t ∂volume.restrict (Ici t₀), deriv f t ≤ g t) :
    ∃ L : ℝ, Tendsto f atTop (𝓝 L) := by
  obtain ⟨g, hg_int, hg_le⟩ := hg
  exact ODE.exists_tendsto_of_ae_deriv_le_integrableOn hf hf_bdd hg_int hg_le

/-- Integrating-factor convergence lemma: if `x : [t₀, ∞) → H` (`t₀ > 0`, `α > 0`) in a
complete real normed space (in particular a real Hilbert space) has continuous derivative `dx`
on `[t₀, ∞)` and `x(t) + (t / α) x'(t) → L` as `t → +∞`, then `x(t) → L` as `t → +∞`. -/
theorem tendsto_of_add_div_mul_deriv_tendsto {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [CompleteSpace H] {t₀ α : ℝ} (ht₀ : 0 < t₀) (hα : 0 < α) {L : H} {x dx : ℝ → H}
    (hdx_cont : ContinuousOn dx (Ici t₀))
    (hderiv : ∀ t ≥ t₀, HasDerivWithinAt x (dx t) (Ici t₀) t)
    (hlim : Tendsto (fun t ↦ x t + (t / α) • dx t) atTop (𝓝 L)) :
    Tendsto x atTop (𝓝 L) := by
  have hx_cont : ContinuousOn x (Ici t₀) := fun t ht ↦ (hderiv t ht).continuousWithinAt
  have hx_deriv : ∀ t > t₀, HasDerivAt x (dx t) t :=
    fun t ht ↦ (hderiv t ht.le).hasDerivAt (Ici_mem_nhds ht)
  set F : ℝ → H := fun t ↦ t ^ α • (x t - L)
  set F' : ℝ → H := fun t ↦ (α * t ^ (α - 1)) • (x t + (t / α) • dx t - L)
  have hF_cont : ContinuousOn F (Ici t₀) :=
    (ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (ht₀.trans_le ht).ne').smul
      (hx_cont.sub continuousOn_const)
  have hF'_cont : ContinuousOn F' (Ici t₀) :=
    (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
      fun t ht ↦ Or.inl (ht₀.trans_le ht).ne')).smul
      ((hx_cont.add ((continuousOn_id.div_const α).smul hdx_cont)).sub continuousOn_const)
  have hF_deriv : ∀ t > t₀, HasDerivAt F (F' t) t := by
    intro t ht
    have ht_pos : 0 < t := ht₀.trans ht
    have hpow : HasDerivAt (fun s : ℝ ↦ s ^ α) (α * t ^ (α - 1)) t := by
      simpa only [mul_one, one_mul, id_eq] using
        (hasDerivAt_id t).rpow_const (p := α) (Or.inl ht_pos.ne')
    have hsub : HasDerivAt (fun s ↦ x s - L) (dx t) t := (hx_deriv t ht).sub_const L
    refine (hpow.smul hsub).congr_deriv ?_
    simp only [F', smul_sub, smul_add, smul_smul]
    have hcoeff : α * t ^ (α - 1) * (t / α) = t ^ α := by
      have hpow_add : t ^ (α - 1) * t = t ^ α := by
        calc t ^ (α - 1) * t = t ^ (α - 1) * t ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = t ^ (α - 1 + 1) := (Real.rpow_add ht_pos (α - 1) 1).symm
          _ = t ^ α := by ring_nf
      calc α * t ^ (α - 1) * (t / α) = (α / α) * (t ^ (α - 1) * t) := by ring
        _ = 1 * t ^ α := by rw [div_self hα.ne', hpow_add]
        _ = t ^ α := one_mul _
    rw [hcoeff]
    abel
  rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp hlim (ε / 2) (half_pos hε)
  set T : ℝ := max t₀ T₁
  have hT_ge : t₀ ≤ T := le_max_left _ _
  have hT_pos : 0 < T := ht₀.trans_le hT_ge
  have hdecay : Tendsto (fun t : ℝ ↦ ‖F T‖ * (t ^ α)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using
      (tendsto_const_nhds (x := ‖F T‖)).mul (tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop hα))
  obtain ⟨T₂, hT₂⟩ := Metric.tendsto_atTop.mp hdecay (ε / 2) (half_pos hε)
  refine ⟨max T T₂, fun t ht ↦ ?_⟩
  have hTt : T ≤ t := (le_max_left _ _).trans ht
  have ht_pos : 0 < t := hT_pos.trans_le hTt
  have hint_F' : IntervalIntegrable F' volume T t :=
    (hF'_cont.mono (uIcc_of_le hTt ▸
      Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hT_ge))).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hTt
    (hF_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hT_ge)))
    (fun s hs ↦ hF_deriv s (hT_ge.trans_lt hs.1)) hint_F'
  have hbound_s : ∀ s ∈ Icc T t, ‖F' s‖ ≤ (ε / 2) * (α * s ^ (α - 1)) := by
    intro s hs
    have hs_pos : 0 < s := hT_pos.trans_le hs.1
    have hcoeff_nn : 0 ≤ α * s ^ (α - 1) := mul_nonneg hα.le (Real.rpow_nonneg hs_pos.le _)
    have hdist := (hT₁ s ((le_max_right t₀ T₁).trans hs.1)).le
    rw [dist_eq_norm] at hdist
    simp only [F', norm_smul, Real.norm_of_nonneg hcoeff_nn]
    nlinarith
  have hscalar_deriv : ∀ s ∈ Ioo T t,
      HasDerivAt (fun r : ℝ ↦ (ε / 2) * r ^ α) ((ε / 2) * (α * s ^ (α - 1))) s := by
    intro s hs
    have hs_pos : 0 < s := hT_pos.trans hs.1
    simpa only [mul_one, one_mul, id_eq] using
      ((hasDerivAt_id s).rpow_const (p := α) (Or.inl hs_pos.ne')).const_mul (ε / 2)
  have hscalar_cont : ContinuousOn (fun r : ℝ ↦ (ε / 2) * r ^ α) (Icc T t) :=
    continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
      fun s hs ↦ Or.inl (hT_pos.trans_le hs.1).ne')
  have hint_scalar : IntervalIntegrable (fun s : ℝ ↦ (ε / 2) * (α * s ^ (α - 1))) volume T t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hTt]
    exact continuousOn_const.mul (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
      fun s hs ↦ Or.inl (hT_pos.trans_le hs.1).ne'))
  have hftc_scalar := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hTt
    hscalar_cont hscalar_deriv hint_scalar
  have hint_norm : ‖∫ s in T..t, F' s‖ ≤ (ε / 2) * t ^ α := by
    calc ‖∫ s in T..t, F' s‖ ≤ ∫ s in T..t, ‖F' s‖ :=
          intervalIntegral.norm_integral_le_integral_norm hTt
      _ ≤ ∫ s in T..t, (ε / 2) * (α * s ^ (α - 1)) :=
          intervalIntegral.integral_mono_on hTt hint_F'.norm hint_scalar hbound_s
      _ = (ε / 2) * t ^ α - (ε / 2) * T ^ α := hftc_scalar
      _ ≤ (ε / 2) * t ^ α :=
          sub_le_self _ (mul_nonneg (half_pos hε).le (Real.rpow_nonneg hT_pos.le _))
  have hFt : F t = F T + ∫ s in T..t, F' s := by
    rw [hftc, add_sub_cancel]
  have hFt_norm : ‖F t‖ ≤ ‖F T‖ + (ε / 2) * t ^ α := by
    rw [hFt]
    exact (norm_add_le _ _).trans (add_le_add le_rfl hint_norm)
  have ht_pow_pos : 0 < t ^ α := Real.rpow_pos_of_pos ht_pos α
  have hnorm_x : ‖x t - L‖ ≤ ‖F T‖ * (t ^ α)⁻¹ + ε / 2 := by
    have hmul : ‖F t‖ * (t ^ α)⁻¹ = ‖x t - L‖ := by
      simp only [F, norm_smul, Real.norm_of_nonneg ht_pow_pos.le]
      field_simp
    calc ‖x t - L‖ = ‖F t‖ * (t ^ α)⁻¹ := hmul.symm
      _ ≤ (‖F T‖ + (ε / 2) * t ^ α) * (t ^ α)⁻¹ :=
          mul_le_mul_of_nonneg_right hFt_norm (inv_nonneg.mpr ht_pow_pos.le)
      _ = ‖F T‖ * (t ^ α)⁻¹ + ε / 2 := by field_simp
  have hT₂_bound : ‖F T‖ * (t ^ α)⁻¹ < ε / 2 := by
    have hd := hT₂ t ((le_max_right T T₂).trans ht)
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (norm_nonneg _) (inv_nonneg.mpr ht_pow_pos.le))] at hd
    exact hd
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  linarith

/-- Scalar specialization of `tendsto_of_add_div_mul_deriv_tendsto` to `H = ℝ`. -/
theorem tendsto_of_add_div_mul_deriv_tendsto_real {t₀ α : ℝ} (ht₀ : 0 < t₀) (hα : 0 < α)
    {L : ℝ} {x dx : ℝ → ℝ}
    (hdx_cont : ContinuousOn dx (Ici t₀))
    (hderiv : ∀ t ≥ t₀, HasDerivWithinAt x (dx t) (Ici t₀) t)
    (hlim : Tendsto (fun t ↦ x t + (t / α) * dx t) atTop (𝓝 L)) :
    Tendsto x atTop (𝓝 L) :=
  tendsto_of_add_div_mul_deriv_tendsto ht₀ hα hdx_cont hderiv hlim

/-- Kronecker-type integral convergence lemma: if `f ∈ L¹((δ, ∞))` is nonnegative and continuous
on `[δ, ∞)` and `g : [δ, ∞) → [0, ∞)` is nondecreasing with `g(t) → +∞` as `t → +∞`, then
`(1 / g(t)) ∫_δ^t g(s) f(s) ds → 0` as `t → +∞`. -/
theorem tendsto_div_mul_integral_mul_zero {δ : ℝ} {f g : ℝ → ℝ}
    (hf_int : IntegrableOn f (Ioi δ))
    (hf_nonneg : ∀ t ≥ δ, 0 ≤ f t)
    (hf_cont : ContinuousOn f (Ici δ))
    (hg_nonneg : ∀ t ≥ δ, 0 ≤ g t)
    (hg_mono : MonotoneOn g (Ici δ))
    (hg_lim : Tendsto g atTop atTop) :
    Tendsto (fun t ↦ (1 / g t) * ∫ s in δ..t, g s * f s) atTop (𝓝 0) := by
  have hprod_int : ∀ a b, δ ≤ a → a ≤ b → IntervalIntegrable (fun s ↦ g s * f s) volume a b := by
    intro a b ha hab
    have hg_int : IntervalIntegrable g volume a b :=
      (hg_mono.mono (uIcc_of_le hab ▸ fun s hs ↦ ha.trans hs.1)).intervalIntegrable
    have hf_ab : IntervalIntegrable f volume a b :=
      (hf_cont.mono (uIcc_of_le hab ▸ fun s hs ↦ ha.trans hs.1)).intervalIntegrable
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab] at hf_ab ⊢
    refine hf_ab.bdd_mul (c := g b) hg_int.aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine Eventually.of_forall fun s hs ↦ ?_
    rw [Real.norm_of_nonneg (hg_nonneg s (ha.trans hs.1.le))]
    exact hg_mono (ha.trans hs.1.le) (ha.trans hab) hs.2
  have hf_int_ab : ∀ a b, δ ≤ a → a ≤ b → IntervalIntegrable f volume a b :=
    fun a b ha hab ↦ (hf_cont.mono (uIcc_of_le hab ▸ fun s hs ↦ ha.trans hs.1)).intervalIntegrable
  have htail : Tendsto (fun T ↦ ∫ s in δ..T, f s) atTop (𝓝 (∫ s in Ioi δ, f s)) :=
    intervalIntegral_tendsto_integral_Ioi δ hf_int tendsto_id
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp htail (ε / 4) (by positivity)
  set T : ℝ := max δ T₁
  have hδT : δ ≤ T := le_max_left _ _
  set C : ℝ := ∫ s in δ..T, g s * f s
  have hC_nn : 0 ≤ C := intervalIntegral.integral_nonneg hδT
    fun s hs ↦ mul_nonneg (hg_nonneg s hs.1) (hf_nonneg s hs.1)
  have hdecay : Tendsto (fun t ↦ (1 / g t) * C) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_const_nhds.div_atTop hg_lim).mul_const C
  obtain ⟨T₂, hT₂⟩ := Metric.tendsto_atTop.mp hdecay (ε / 2) (half_pos hε)
  obtain ⟨T₃, hT₃⟩ := eventually_atTop.mp (hg_lim.eventually_gt_atTop 0)
  refine ⟨max T (max T₂ T₃), fun t ht ↦ ?_⟩
  have hTt : T ≤ t := (le_max_left _ _).trans ht
  have ht_T₂ : T₂ ≤ t := (le_max_left _ _).trans ((le_max_right _ _).trans ht)
  have ht_T₃ : T₃ ≤ t := (le_max_right _ _).trans ((le_max_right _ _).trans ht)
  have hgt_pos : 0 < g t := hT₃ t ht_T₃
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hprod_int δ T le_rfl hδT) (hprod_int T t hδT hTt)
  have hsplit_f := intervalIntegral.integral_add_adjacent_intervals
    (hf_int_ab δ T le_rfl hδT) (hf_int_ab T t hδT hTt)
  have htail_bound : ∫ s in T..t, f s ≤ ε / 2 := by
    have hd_t := (hT₁ t ((le_max_right δ T₁).trans hTt)).le
    have hd_T := (hT₁ T (le_max_right δ T₁)).le
    rw [Real.dist_eq] at hd_t hd_T
    have heq : ∫ s in T..t, f s =
        ((∫ s in δ..t, f s) - ∫ s in Ioi δ, f s) - ((∫ s in δ..T, f s) - ∫ s in Ioi δ, f s) := by
      linarith [hsplit_f]
    calc ∫ s in T..t, f s ≤ |∫ s in T..t, f s| := le_abs_self _
      _ ≤ |(∫ s in δ..t, f s) - ∫ s in Ioi δ, f s| + |(∫ s in δ..T, f s) - ∫ s in Ioi δ, f s| := by
          rw [heq]; exact abs_sub _ _
      _ ≤ ε / 4 + ε / 4 := add_le_add hd_t hd_T
      _ = ε / 2 := by ring
  have hsec_bound : ∫ s in T..t, g s * f s ≤ g t * (ε / 2) := by
    calc ∫ s in T..t, g s * f s ≤ ∫ s in T..t, g t * f s :=
          intervalIntegral.integral_mono_on hTt (hprod_int T t hδT hTt)
            ((hf_int_ab T t hδT hTt).const_mul (g t))
            fun s hs ↦ mul_le_mul_of_nonneg_right
              (hg_mono (hδT.trans hs.1) (hδT.trans hTt) hs.2) (hf_nonneg s (hδT.trans hs.1))
      _ = g t * ∫ s in T..t, f s := intervalIntegral.integral_const_mul _ _
      _ ≤ g t * (ε / 2) := mul_le_mul_of_nonneg_left htail_bound hgt_pos.le
  have htot_nn : 0 ≤ (1 / g t) * ∫ s in δ..t, g s * f s :=
    mul_nonneg (one_div_nonneg.mpr hgt_pos.le)
      (intervalIntegral.integral_nonneg (hδT.trans hTt)
        fun s hs ↦ mul_nonneg (hg_nonneg s hs.1) (hf_nonneg s hs.1))
  have hC_decay : (1 / g t) * C < ε / 2 := by
    have hd := hT₂ t ht_T₂
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (one_div_nonneg.mpr hgt_pos.le) hC_nn)] at hd
    exact hd
  rw [Real.dist_eq, sub_zero, abs_of_nonneg htot_nn, ← hsplit, mul_add]
  have hsec_div : (1 / g t) * ∫ s in T..t, g s * f s ≤ ε / 2 := by
    calc (1 / g t) * ∫ s in T..t, g s * f s ≤ (1 / g t) * (g t * (ε / 2)) :=
          mul_le_mul_of_nonneg_left hsec_bound (one_div_nonneg.mpr hgt_pos.le)
      _ = ε / 2 := by field_simp
  linarith

end AppendixLemmas

section IteratedMoreau

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- Coercing the real-valued Moreau envelope `TauCeti.moreauEnvelope Φ lam.toNNReal` into `EReal`
yields a proper extended-real functional. -/
theorem isProper_coe_moreauEnvelope (Φ : H → EReal) (lam : ℝ) :
    TauCeti.IsProper (fun y : H ↦ (TauCeti.moreauEnvelope Φ lam.toNNReal y : EReal)) :=
  TauCeti.isProper_coe _

/-- For proper convex lower semicontinuous `Φ` and `lam > 0`, the coerced Moreau envelope
`y ↦ (TauCeti.moreauEnvelope Φ lam.toNNReal y : EReal)` has convex real epigraph. -/
theorem convex_epigraph_coe_moreauEnvelope {Φ : H → EReal} (hΦ : TauCeti.IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    {lam : ℝ} (hlam : 0 < lam) :
    Convex ℝ {p : H × ℝ | (TauCeti.moreauEnvelope Φ lam.toNNReal p.1 : EReal) ≤ p.2} := by
  have hcv := TauCeti.convexOn_moreauEnvelope hΦ hconv hlsc (Real.toNNReal_pos.mpr hlam)
  intro p hp q hq a b ha hb hab
  simp only [mem_ofPred_eq, EReal.coe_le_coe_iff, Prod.fst_add, Prod.snd_add] at hp hq ⊢
  have hlin : a * TauCeti.moreauEnvelope Φ lam.toNNReal p.1 +
      b * TauCeti.moreauEnvelope Φ lam.toNNReal q.1 ≤ a * p.2 + b * q.2 := by nlinarith
  exact (hcv.2 (mem_univ p.1) (mem_univ q.1) ha hb hab).trans hlin

/-- For proper convex lower semicontinuous `Φ` and `lam > 0`, the coerced Moreau envelope
`y ↦ (TauCeti.moreauEnvelope Φ lam.toNNReal y : EReal)` is lower semicontinuous. -/
theorem lowerSemicontinuous_coe_moreauEnvelope {Φ : H → EReal} (hΦ : TauCeti.IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    {lam : ℝ} (hlam : 0 < lam) :
    LowerSemicontinuous (fun y : H ↦ (TauCeti.moreauEnvelope Φ lam.toNNReal y : EReal)) :=
  (continuous_coe_real_ereal.comp
    (TauCeti.differentiable_moreauEnvelope hΦ hconv hlsc
      (Real.toNNReal_pos.mpr hlam)).continuous).lowerSemicontinuous

/-- Proximal composition identity for iterated Moreau envelopes: for `λ, μ > 0`,
`prox_{μ Φ_λ}(x) = (λ / (λ + μ)) x + (μ / (λ + μ)) prox_{(λ + μ) Φ}(x)`. -/
theorem proximalMap_moreauEnvelope {Φ : H → EReal} (hΦ : TauCeti.IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (x : H) :
    TauCeti.proximalMap (fun y ↦ (TauCeti.moreauEnvelope Φ lam.toNNReal y : EReal))
        mu.toNNReal x =
      (lam / (lam + mu)) • x +
        (mu / (lam + mu)) • TauCeti.proximalMap Φ (lam + mu).toNNReal x := by
  have hlam' : (0 : ℝ≥0) < lam.toNNReal := Real.toNNReal_pos.mpr hlam
  have hmu' : (0 : ℝ≥0) < mu.toNNReal := Real.toNNReal_pos.mpr hmu
  have hlm' : (0 : ℝ≥0) < (lam + mu).toNNReal := Real.toNNReal_pos.mpr (add_pos hlam hmu)
  have hΨ_prop := isProper_coe_moreauEnvelope Φ lam
  have hΨ_conv := convex_epigraph_coe_moreauEnvelope hΦ hconv hlsc hlam
  have hΨ_lsc := lowerSemicontinuous_coe_moreauEnvelope hΦ hconv hlsc hlam
  set z₀ := TauCeti.proximalMap Φ (lam + mu).toNNReal x
  set y₀ := (lam / (lam + mu)) • x + (mu / (lam + mu)) • z₀
  symm
  rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hΨ_prop hΨ_conv hΨ_lsc hmu',
    TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hΨ_prop hΨ_conv hmu',
    TauCeti.mem_subdifferential_coe_iff]
  intro y
  rw [innerₗ_apply_apply, Real.coe_toNNReal mu hmu.le]
  have hy₀_sub_z₀ : y₀ - z₀ = (lam / (lam + mu)) • (x - z₀) := by
    simp only [y₀]
    calc (lam / (lam + mu)) • x + (mu / (lam + mu)) • z₀ - z₀
        = (lam / (lam + mu)) • x - (1 - mu / (lam + mu)) • z₀ := by module
      _ = (lam / (lam + mu)) • x - (lam / (lam + mu)) • z₀ := by
          congr 1; congr 1; field_simp; ring
      _ = (lam / (lam + mu)) • (x - z₀) := (smul_sub _ _ _).symm
  have hx_sub_y₀ : x - y₀ = (mu / (lam + mu)) • (x - z₀) := by
    simp only [y₀]
    calc x - ((lam / (lam + mu)) • x + (mu / (lam + mu)) • z₀)
        = (1 - lam / (lam + mu)) • x - (mu / (lam + mu)) • z₀ := by module
      _ = (mu / (lam + mu)) • x - (mu / (lam + mu)) • z₀ := by
          congr 1; congr 1; field_simp; ring
      _ = (mu / (lam + mu)) • (x - z₀) := (smul_sub _ _ _).symm
  have hsub_z₀ := TauCeti.smul_sub_proximalMap_mem_subdifferential hΦ hconv hlsc hlm' x
  rw [Real.coe_toNNReal (lam + mu) (add_pos hlam hmu).le] at hsub_z₀
  have hgrad_eq : mu⁻¹ • (x - y₀) = (lam + mu)⁻¹ • (x - z₀) := by
    rw [hx_sub_y₀, smul_smul]; congr 1; field_simp
  have hgrad_lam : (lam.toNNReal : ℝ)⁻¹ • (y₀ - z₀) = (lam + mu)⁻¹ • (x - z₀) := by
    rw [Real.coe_toNNReal lam hlam.le, hy₀_sub_z₀, smul_smul]; congr 1; field_simp
  have hz₀_eq : z₀ = TauCeti.proximalMap Φ lam.toNNReal y₀ := by
    rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hΦ hconv hlsc hlam',
      TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hΦ hconv hlam', hgrad_lam]
    exact hsub_z₀
  have henv_y₀ : TauCeti.moreauEnvelope Φ lam.toNNReal y₀ =
      (Φ z₀).toReal + ‖y₀ - z₀‖ ^ 2 / (2 * lam) := by
    rw [TauCeti.moreauEnvelope_eq_toReal_add_div hΦ hconv hlsc hlam' y₀, ← hz₀_eq,
      Real.coe_toNNReal lam hlam.le]
  set z := TauCeti.proximalMap Φ lam.toNNReal y
  have henv_y : TauCeti.moreauEnvelope Φ lam.toNNReal y =
      (Φ z).toReal + ‖y - z‖ ^ 2 / (2 * lam) := by
    rw [TauCeti.moreauEnvelope_eq_toReal_add_div hΦ hconv hlsc hlam' y,
      Real.coe_toNNReal lam hlam.le]
  have hΦ_ineq := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hsub_z₀
    (TauCeti.apply_proximalMap_ne_top hΦ hconv hlsc hlam' y)
  rw [innerₗ_apply_apply] at hΦ_ineq
  change (Φ z₀).toReal + ⟪z - z₀, (lam + mu)⁻¹ • (x - z₀)⟫ ≤ (Φ z).toReal at hΦ_ineq
  have hsmul_u : (lam + mu)⁻¹ • (x - z₀) = lam⁻¹ • (y₀ - z₀) := by
    rw [← hgrad_lam, Real.coe_toNNReal lam hlam.le]
  have hquad : 0 ≤ ‖y - z‖ ^ 2 / (2 * lam) - ‖y₀ - z₀‖ ^ 2 / (2 * lam) +
      ⟪z - z₀, (lam + mu)⁻¹ • (x - z₀)⟫ - ⟪y - y₀, (lam + mu)⁻¹ • (x - z₀)⟫ := by
    have hdiff_vec : (z - z₀) - (y - y₀) = (y₀ - z₀) - (y - z) := by abel
    have hsq : 0 ≤ ‖(y₀ - z₀) - (y - z)‖ ^ 2 / (2 * lam) := by positivity
    have hinner_diff : ⟪z - z₀, (lam + mu)⁻¹ • (x - z₀)⟫ - ⟪y - y₀, (lam + mu)⁻¹ • (x - z₀)⟫ =
        lam⁻¹ * (‖y₀ - z₀‖ ^ 2 - ⟪y₀ - z₀, y - z⟫) := by
      rw [← inner_sub_left, hdiff_vec, hsmul_u, real_inner_smul_right,
        inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm (y - z) (y₀ - z₀)]
    have hnorm_sq : ‖(y₀ - z₀) - (y - z)‖ ^ 2 =
        ‖y₀ - z₀‖ ^ 2 - 2 * ⟪y₀ - z₀, y - z⟫ + ‖y - z‖ ^ 2 := norm_sub_sq_real _ _
    have hid : ‖(y₀ - z₀) - (y - z)‖ ^ 2 / (2 * lam) =
        ‖y - z‖ ^ 2 / (2 * lam) - ‖y₀ - z₀‖ ^ 2 / (2 * lam) +
          (⟪z - z₀, (lam + mu)⁻¹ • (x - z₀)⟫ - ⟪y - y₀, (lam + mu)⁻¹ • (x - z₀)⟫) := by
      rw [hnorm_sq, hinner_diff]
      field_simp; ring
    linarith
  rw [henv_y₀, henv_y, hgrad_eq]
  linarith [hΦ_ineq, hquad]

/-- Semigroup property of the Moreau envelope: for `λ, μ > 0`,
`(Φ_λ)_μ(x) = Φ_{λ + μ}(x)`. -/
theorem moreauEnvelope_moreauEnvelope {Φ : H → EReal} (hΦ : TauCeti.IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (x : H) :
    TauCeti.moreauEnvelope (fun y ↦ (TauCeti.moreauEnvelope Φ lam.toNNReal y : EReal))
        mu.toNNReal x =
      TauCeti.moreauEnvelope Φ (lam + mu).toNNReal x := by
  have hlam' : (0 : ℝ≥0) < lam.toNNReal := Real.toNNReal_pos.mpr hlam
  have hmu' : (0 : ℝ≥0) < mu.toNNReal := Real.toNNReal_pos.mpr hmu
  have hlm' : (0 : ℝ≥0) < (lam + mu).toNNReal := Real.toNNReal_pos.mpr (add_pos hlam hmu)
  have hΨ_prop := isProper_coe_moreauEnvelope Φ lam
  have hΨ_conv := convex_epigraph_coe_moreauEnvelope hΦ hconv hlsc hlam
  have hΨ_lsc := lowerSemicontinuous_coe_moreauEnvelope hΦ hconv hlsc hlam
  set z₀ := TauCeti.proximalMap Φ (lam + mu).toNNReal x
  set y₀ := (lam / (lam + mu)) • x + (mu / (lam + mu)) • z₀
  have hprox_Ψ : TauCeti.proximalMap (fun y ↦ (TauCeti.moreauEnvelope Φ lam.toNNReal y : EReal))
      mu.toNNReal x = y₀ := proximalMap_moreauEnvelope hΦ hconv hlsc hlam hmu x
  have hy₀_sub_z₀ : y₀ - z₀ = (lam / (lam + mu)) • (x - z₀) := by
    simp only [y₀]
    calc (lam / (lam + mu)) • x + (mu / (lam + mu)) • z₀ - z₀
        = (lam / (lam + mu)) • x - (1 - mu / (lam + mu)) • z₀ := by module
      _ = (lam / (lam + mu)) • x - (lam / (lam + mu)) • z₀ := by
          congr 1; congr 1; field_simp; ring
      _ = (lam / (lam + mu)) • (x - z₀) := (smul_sub _ _ _).symm
  have hx_sub_y₀ : x - y₀ = (mu / (lam + mu)) • (x - z₀) := by
    simp only [y₀]
    calc x - ((lam / (lam + mu)) • x + (mu / (lam + mu)) • z₀)
        = (1 - lam / (lam + mu)) • x - (mu / (lam + mu)) • z₀ := by module
      _ = (mu / (lam + mu)) • x - (mu / (lam + mu)) • z₀ := by
          congr 1; congr 1; field_simp; ring
      _ = (mu / (lam + mu)) • (x - z₀) := (smul_sub _ _ _).symm
  have hsub_z₀ := TauCeti.smul_sub_proximalMap_mem_subdifferential hΦ hconv hlsc hlm' x
  rw [Real.coe_toNNReal (lam + mu) (add_pos hlam hmu).le] at hsub_z₀
  have hgrad_lam : (lam.toNNReal : ℝ)⁻¹ • (y₀ - z₀) = (lam + mu)⁻¹ • (x - z₀) := by
    rw [Real.coe_toNNReal lam hlam.le, hy₀_sub_z₀, smul_smul]; congr 1; field_simp
  have hz₀_eq : z₀ = TauCeti.proximalMap Φ lam.toNNReal y₀ := by
    rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hΦ hconv hlsc hlam',
      TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hΦ hconv hlam', hgrad_lam]
    exact hsub_z₀
  have hnorm_sum : ‖y₀ - z₀‖ ^ 2 / (2 * lam) + ‖x - y₀‖ ^ 2 / (2 * mu) =
      ‖x - z₀‖ ^ 2 / (2 * (lam + mu)) := by
    rw [hy₀_sub_z₀, hx_sub_y₀, norm_smul, norm_smul,
      Real.norm_of_nonneg (div_nonneg hlam.le (add_pos hlam hmu).le),
      Real.norm_of_nonneg (div_nonneg hmu.le (add_pos hlam hmu).le)]
    field_simp
  rw [TauCeti.moreauEnvelope_eq_toReal_add_div hΨ_prop hΨ_conv hΨ_lsc hmu' x, hprox_Ψ,
    EReal.toReal_coe, Real.coe_toNNReal mu hmu.le,
    TauCeti.moreauEnvelope_eq_toReal_add_div hΦ hconv hlsc hlam' y₀, ← hz₀_eq,
    Real.coe_toNNReal lam hlam.le,
    TauCeti.moreauEnvelope_eq_toReal_add_div hΦ hconv hlsc hlm' x,
    Real.coe_toNNReal (lam + mu) (add_pos hlam hmu).le]
  linarith [hnorm_sum]

end IteratedMoreau

section JointRegularity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Exact parameter-shift identity for `proximalMap` and `moreauGrad`: if `p₁ = prox_{τ₁ Φ}(x)`
and `z = (τ₂ / τ₁) x + (1 - τ₂ / τ₁) p₁` with `τ₁, τ₂ > 0`, then `prox_{τ₂ Φ}(z) = p₁` and
`∇ Φ_{τ₂}(z) = ∇ Φ_{τ₁}(x)`. -/
theorem proximalMap_param_shift {Φ : H → EReal} (hΦ : TauCeti.IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    {τ₁ τ₂ : ℝ} (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (x : H) :
    let p₁ := TauCeti.proximalMap Φ τ₁.toNNReal x
    let z := (τ₂ / τ₁) • x + (1 - τ₂ / τ₁) • p₁
    TauCeti.proximalMap Φ τ₂.toNNReal z = p₁ ∧ moreauGrad Φ τ₂ z = moreauGrad Φ τ₁ x := by
  intro p₁ z
  have hτ₁' : (0 : ℝ≥0) < τ₁.toNNReal := Real.toNNReal_pos.mpr hτ₁
  have hτ₂' : (0 : ℝ≥0) < τ₂.toNNReal := Real.toNNReal_pos.mpr hτ₂
  have hz_sub : z - p₁ = (τ₂ / τ₁) • (x - p₁) := by
    simp only [z]
    calc (τ₂ / τ₁) • x + (1 - τ₂ / τ₁) • p₁ - p₁
        = (τ₂ / τ₁) • x - (τ₂ / τ₁) • p₁ := by module
      _ = (τ₂ / τ₁) • (x - p₁) := (smul_sub _ _ _).symm
  have hgrad_rel : τ₂⁻¹ • (z - p₁) = τ₁⁻¹ • (x - p₁) := by
    rw [hz_sub, smul_smul]; congr 1; field_simp
  have hsub₁ := TauCeti.smul_sub_proximalMap_mem_subdifferential hΦ hconv hlsc hτ₁' x
  rw [Real.coe_toNNReal τ₁ hτ₁.le] at hsub₁
  have hp₂ : TauCeti.proximalMap Φ τ₂.toNNReal z = p₁ := by
    symm
    rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hΦ hconv hlsc hτ₂',
      TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hΦ hconv hτ₂',
      Real.coe_toNNReal τ₂ hτ₂.le, hgrad_rel]
    exact hsub₁
  refine ⟨hp₂, ?_⟩
  rw [moreauGrad_eq_smul_sub_proximalMap hΦ hconv hlsc hτ₂ z, hp₂,
    moreauGrad_eq_smul_sub_proximalMap hΦ hconv hlsc hτ₁ x, hgrad_rel]

/-- Joint `(τ, x)` Lipschitz-type estimate for `proximalMap` in resolvent-residual form. -/
theorem norm_proximalMap_sub_le_div {Φ : H → EReal} (hΦ : TauCeti.IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    {τ₁ τ₂ : ℝ} (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (x₁ x₂ : H) :
    ‖TauCeti.proximalMap Φ τ₁.toNNReal x₁ - TauCeti.proximalMap Φ τ₂.toNNReal x₂‖ ≤
      ‖x₁ - x₂‖ + (|τ₂ - τ₁| / τ₁) * ‖x₁ - TauCeti.proximalMap Φ τ₁.toNNReal x₁‖ := by
  have hτ₂' : (0 : ℝ≥0) < τ₂.toNNReal := Real.toNNReal_pos.mpr hτ₂
  set p₁ := TauCeti.proximalMap Φ τ₁.toNNReal x₁
  set z := (τ₂ / τ₁) • x₁ + (1 - τ₂ / τ₁) • p₁
  have hpz := (proximalMap_param_shift hΦ hconv hlsc hτ₁ hτ₂ x₁).1
  have hpz' : TauCeti.proximalMap Φ τ₂.toNNReal z = p₁ := hpz
  have hlip := (TauCeti.lipschitzWith_proximalMap hΦ hconv hlsc hτ₂').dist_le_mul z x₂
  simp only [NNReal.coe_one, one_mul, dist_eq_norm] at hlip
  rw [hpz'] at hlip
  have hz_sub : z - x₂ = (x₁ - x₂) + ((τ₂ - τ₁) / τ₁) • (x₁ - p₁) := by
    simp only [z]
    have hcoeff : τ₂ / τ₁ - 1 = (τ₂ - τ₁) / τ₁ := by field_simp
    calc (τ₂ / τ₁) • x₁ + (1 - τ₂ / τ₁) • p₁ - x₂
        = (x₁ - x₂) + (τ₂ / τ₁ - 1) • (x₁ - p₁) := by module
      _ = (x₁ - x₂) + ((τ₂ - τ₁) / τ₁) • (x₁ - p₁) := by rw [hcoeff]
  refine hlip.trans ?_
  rw [hz_sub]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hτ₁]

/-- Joint `(τ, x)` Lipschitz-type estimate for `proximalMap` in terms of `moreauGrad`. -/
theorem norm_proximalMap_sub_le {Φ : H → EReal} (hΦ : TauCeti.IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    {τ₁ τ₂ : ℝ} (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (x₁ x₂ : H) :
    ‖TauCeti.proximalMap Φ τ₁.toNNReal x₁ - TauCeti.proximalMap Φ τ₂.toNNReal x₂‖ ≤
      ‖x₁ - x₂‖ + |τ₂ - τ₁| * ‖moreauGrad Φ τ₁ x₁‖ := by
  have h := norm_proximalMap_sub_le_div hΦ hconv hlsc hτ₁ hτ₂ x₁ x₂
  rw [moreauGrad_eq_smul_sub_proximalMap hΦ hconv hlsc hτ₁ x₁, norm_smul, Real.norm_eq_abs,
    abs_inv, abs_of_pos hτ₁]
  have heq : (|τ₂ - τ₁| / τ₁) * ‖x₁ - TauCeti.proximalMap Φ τ₁.toNNReal x₁‖ =
      |τ₂ - τ₁| * (τ₁⁻¹ * ‖x₁ - TauCeti.proximalMap Φ τ₁.toNNReal x₁‖) := by ring
  linarith [heq]

/-- Joint `(τ, x)` Lipschitz-type estimate for `moreauGrad`. -/
theorem norm_moreauGrad_sub_le {Φ : H → EReal} (hΦ : TauCeti.IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    {τ₁ τ₂ : ℝ} (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (x₁ x₂ : H) :
    ‖moreauGrad Φ τ₁ x₁ - moreauGrad Φ τ₂ x₂‖ ≤
      τ₂⁻¹ * ‖x₁ - x₂‖ + τ₂⁻¹ * |τ₂ - τ₁| * ‖moreauGrad Φ τ₁ x₁‖ := by
  have hτ₂' : (0 : ℝ≥0) < τ₂.toNNReal := Real.toNNReal_pos.mpr hτ₂
  set p₁ := TauCeti.proximalMap Φ τ₁.toNNReal x₁
  set z := (τ₂ / τ₁) • x₁ + (1 - τ₂ / τ₁) • p₁
  have hgz := (proximalMap_param_shift hΦ hconv hlsc hτ₁ hτ₂ x₁).2
  have hlip := (TauCeti.lipschitzWith_gradient_moreauEnvelope hΦ hconv hlsc hτ₂').dist_le_mul z x₂
  simp only [NNReal.coe_inv, Real.coe_toNNReal τ₂ hτ₂.le, dist_eq_norm,
    ← moreauGrad_apply] at hlip
  have hgz' : moreauGrad Φ τ₂ z = moreauGrad Φ τ₁ x₁ := hgz
  rw [hgz'] at hlip
  have hz_sub : z - x₂ = (x₁ - x₂) + (τ₂ - τ₁) • moreauGrad Φ τ₁ x₁ := by
    simp only [z, moreauGrad_eq_smul_sub_proximalMap hΦ hconv hlsc hτ₁ x₁, p₁]
    have hcoeff : τ₂ / τ₁ - 1 = (τ₂ - τ₁) * τ₁⁻¹ := by field_simp
    calc (τ₂ / τ₁) • x₁ + (1 - τ₂ / τ₁) • TauCeti.proximalMap Φ τ₁.toNNReal x₁ - x₂
        = (x₁ - x₂) + (τ₂ / τ₁ - 1) • (x₁ - TauCeti.proximalMap Φ τ₁.toNNReal x₁) := by module
      _ = (x₁ - x₂) + ((τ₂ - τ₁) * τ₁⁻¹) • (x₁ - TauCeti.proximalMap Φ τ₁.toNNReal x₁) := by
          rw [hcoeff]
      _ = (x₁ - x₂) + (τ₂ - τ₁) • (τ₁⁻¹ • (x₁ - TauCeti.proximalMap Φ τ₁.toNNReal x₁)) := by
          rw [smul_smul]
  refine hlip.trans ?_
  rw [hz_sub]
  have htri : ‖(x₁ - x₂) + (τ₂ - τ₁) • moreauGrad Φ τ₁ x₁‖ ≤
      ‖x₁ - x₂‖ + |τ₂ - τ₁| * ‖moreauGrad Φ τ₁ x₁‖ := by
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul, Real.norm_eq_abs]
  calc τ₂⁻¹ * ‖(x₁ - x₂) + (τ₂ - τ₁) • moreauGrad Φ τ₁ x₁‖
      ≤ τ₂⁻¹ * (‖x₁ - x₂‖ + |τ₂ - τ₁| * ‖moreauGrad Φ τ₁ x₁‖) :=
        mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr hτ₂.le)
    _ = τ₂⁻¹ * ‖x₁ - x₂‖ + τ₂⁻¹ * |τ₂ - τ₁| * ‖moreauGrad Φ τ₁ x₁‖ := by ring

/-- Joint continuity of `(τ, x) ↦ prox_{τ Φ}(x)` on `(0, ∞) × H`. -/
theorem continuousOn_proximalMap_uncurry {Φ : H → EReal} (hΦ : TauCeti.IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ) :
    ContinuousOn (fun p : ℝ × H ↦ TauCeti.proximalMap Φ p.1.toNNReal p.2)
      (Ioi (0 : ℝ) ×ˢ univ) := by
  intro p hp
  have hp1 : 0 < p.1 := hp.1
  refine (Metric.continuousAt_iff.mpr fun ε hε ↦ ?_).continuousWithinAt
  set M := ‖moreauGrad Φ p.1 p.2‖ + 1
  have hM : 0 < M := by positivity
  refine ⟨min p.1 (ε / (2 * M)), lt_min hp1 (by positivity), fun q hq ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at hq
  have hq1_pos : 0 < q.1 := by
    have habs : |q.1 - p.1| < p.1 := by
      simpa only [Real.dist_eq] using hq.1.trans_le (min_le_left _ _)
    linarith [(abs_lt.mp habs).1]
  have hbound := norm_proximalMap_sub_le hΦ hconv hlsc hp1 hq1_pos p.2 q.2
  have hq1_lt : |q.1 - p.1| < ε / (2 * M) := by
    simpa only [Real.dist_eq] using hq.1.trans_le (min_le_right _ _)
  have hq2_lt : ‖p.2 - q.2‖ < ε / 2 := by
    calc ‖p.2 - q.2‖ = dist q.2 p.2 := by rw [dist_eq_norm, norm_sub_rev]
      _ < ε / (2 * M) := hq.2.trans_le (min_le_right _ _)
      _ ≤ ε / 2 := by
          have hM1 : 1 ≤ M := by linarith [norm_nonneg (moreauGrad Φ p.1 p.2)]
          exact div_le_div_of_nonneg_left hε.le two_pos (by linarith)
  rw [dist_eq_norm, norm_sub_rev]
  have hmul : |q.1 - p.1| * ‖moreauGrad Φ p.1 p.2‖ ≤ |q.1 - p.1| * M :=
    mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  have hmul_lt : |q.1 - p.1| * M < ε / 2 := by
    calc |q.1 - p.1| * M < (ε / (2 * M)) * M := mul_lt_mul_of_pos_right hq1_lt hM
      _ = ε / 2 := by field_simp
  linarith

/-- Joint continuity of `(τ, x) ↦ ∇ Φ_τ(x)` on `(0, ∞) × H`. -/
theorem continuousOn_moreauGrad_uncurry {Φ : H → EReal} (hΦ : TauCeti.IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ) :
    ContinuousOn (fun p : ℝ × H ↦ moreauGrad Φ p.1 p.2) (Ioi (0 : ℝ) ×ˢ univ) := by
  intro p hp
  have hp1 : 0 < p.1 := hp.1
  refine (Metric.continuousAt_iff.mpr fun ε hε ↦ ?_).continuousWithinAt
  set M := ‖moreauGrad Φ p.1 p.2‖ + 1
  have hM : 0 < M := by positivity
  set δ := min (p.1 / 2) (ε * p.1 / (4 * M))
  refine ⟨δ, lt_min (half_pos hp1) (by positivity), fun q hq ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at hq
  have hq1_half : p.1 / 2 < q.1 := by
    have habs : |q.1 - p.1| < p.1 / 2 := by
      simpa only [Real.dist_eq] using hq.1.trans_le (min_le_left _ _)
    linarith [(abs_lt.mp habs).1]
  have hq1_pos : 0 < q.1 := by linarith [hp1]
  have hinv_le : q.1⁻¹ ≤ 2 / p.1 := by
    rw [inv_le_comm₀ hq1_pos (by positivity)]
    linarith [inv_div (2 : ℝ) p.1]
  have hbound := norm_moreauGrad_sub_le hΦ hconv hlsc hp1 hq1_pos p.2 q.2
  have hq1_lt : |q.1 - p.1| < ε * p.1 / (4 * M) := by
    simpa only [Real.dist_eq] using hq.1.trans_le (min_le_right _ _)
  have hq2_lt : ‖p.2 - q.2‖ < ε * p.1 / 4 := by
    calc ‖p.2 - q.2‖ = dist q.2 p.2 := by rw [dist_eq_norm, norm_sub_rev]
      _ < ε * p.1 / (4 * M) := hq.2.trans_le (min_le_right _ _)
      _ ≤ ε * p.1 / 4 := by
          have hM1 : 1 ≤ M := by linarith [norm_nonneg (moreauGrad Φ p.1 p.2)]
          exact div_le_div_of_nonneg_left (mul_nonneg hε.le hp1.le) (by positivity) (by linarith)
  rw [dist_eq_norm, norm_sub_rev]
  have h1 : q.1⁻¹ * ‖p.2 - q.2‖ < ε / 2 := by
    calc q.1⁻¹ * ‖p.2 - q.2‖ ≤ (2 / p.1) * ‖p.2 - q.2‖ :=
          mul_le_mul_of_nonneg_right hinv_le (norm_nonneg _)
      _ < (2 / p.1) * (ε * p.1 / 4) := mul_lt_mul_of_pos_left hq2_lt (by positivity)
      _ = ε / 2 := by field_simp; ring
  have h2 : q.1⁻¹ * |q.1 - p.1| * ‖moreauGrad Φ p.1 p.2‖ < ε / 2 := by
    calc q.1⁻¹ * |q.1 - p.1| * ‖moreauGrad Φ p.1 p.2‖
        ≤ (2 / p.1) * |q.1 - p.1| * M := by
          have h12 : q.1⁻¹ * |q.1 - p.1| ≤ (2 / p.1) * |q.1 - p.1| :=
            mul_le_mul_of_nonneg_right hinv_le (abs_nonneg _)
          have h3 : ‖moreauGrad Φ p.1 p.2‖ ≤ M := by linarith
          exact mul_le_mul h12 h3 (norm_nonneg _) (by positivity)
      _ < (2 / p.1) * (ε * p.1 / (4 * M)) * M := by
          gcongr
      _ = ε / 2 := by field_simp; ring
  linarith

private lemma moreauEnvelope_sub_linear_le {Φ : H → EReal} (hΦ : TauCeti.IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    {τ₁ τ₂ : ℝ} (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (x₁ x₂ : H) :
    TauCeti.moreauEnvelope Φ τ₂.toNNReal x₂ - TauCeti.moreauEnvelope Φ τ₁.toNNReal x₁ -
        (-(1 / 2) * ‖moreauGrad Φ τ₁ x₁‖ ^ 2 * (τ₂ - τ₁) +
          ⟪moreauGrad Φ τ₁ x₁, x₂ - x₁⟫) ≤
      ((τ₂ - τ₁) ^ 2 / (2 * τ₂)) * ‖moreauGrad Φ τ₁ x₁‖ ^ 2 +
        ((τ₁ - τ₂) / τ₂) * ⟪moreauGrad Φ τ₁ x₁, x₂ - x₁⟫ +
        ‖x₂ - x₁‖ ^ 2 / (2 * τ₂) := by
  have hτ₁' : (0 : ℝ≥0) < τ₁.toNNReal := Real.toNNReal_pos.mpr hτ₁
  have hτ₂' : (0 : ℝ≥0) < τ₂.toNNReal := Real.toNNReal_pos.mpr hτ₂
  set p₁ := TauCeti.proximalMap Φ τ₁.toNNReal x₁
  set g₁ := moreauGrad Φ τ₁ x₁
  have he₁ := TauCeti.moreauEnvelope_eq_toReal_add_div hΦ hconv hlsc hτ₁' x₁
  have he₂ := TauCeti.moreauEnvelope_le_toReal_add_div hΦ hconv hlsc hτ₂' x₂
    (TauCeti.apply_proximalMap_ne_top hΦ hconv hlsc hτ₁' x₁)
  rw [Real.coe_toNNReal τ₁ hτ₁.le] at he₁
  rw [Real.coe_toNNReal τ₂ hτ₂.le] at he₂
  have hx₁_sub : x₁ - p₁ = τ₁ • g₁ := by
    simp only [g₁, moreauGrad_eq_smul_sub_proximalMap hΦ hconv hlsc hτ₁ x₁, p₁,
      smul_smul, mul_inv_cancel₀ hτ₁.ne', one_smul]
  have hx₂_sub : x₂ - p₁ = τ₁ • g₁ + (x₂ - x₁) := by
    rw [← hx₁_sub]; abel
  have hnorm₁ : ‖x₁ - p₁‖ ^ 2 = τ₁ ^ 2 * ‖g₁‖ ^ 2 := by
    rw [hx₁_sub, norm_smul, Real.norm_of_nonneg hτ₁.le, mul_pow]
  have hnorm₂ : ‖x₂ - p₁‖ ^ 2 =
      τ₁ ^ 2 * ‖g₁‖ ^ 2 + 2 * τ₁ * ⟪g₁, x₂ - x₁⟫ + ‖x₂ - x₁‖ ^ 2 := by
    rw [hx₂_sub, norm_add_sq_real, norm_smul, Real.norm_of_nonneg hτ₁.le, mul_pow,
      real_inner_smul_left]
    ring
  have hquad_diff : ‖x₂ - p₁‖ ^ 2 / (2 * τ₂) - ‖x₁ - p₁‖ ^ 2 / (2 * τ₁) =
      -(1 / 2) * ‖g₁‖ ^ 2 * (τ₂ - τ₁) + ⟪g₁, x₂ - x₁⟫ +
        (((τ₂ - τ₁) ^ 2 / (2 * τ₂)) * ‖g₁‖ ^ 2 +
          ((τ₁ - τ₂) / τ₂) * ⟪g₁, x₂ - x₁⟫ + ‖x₂ - x₁‖ ^ 2 / (2 * τ₂)) := by
    rw [hnorm₁, hnorm₂]
    field_simp; ring
  linarith [he₁, he₂, hquad_diff]

/-- Joint Fréchet differentiability of `(τ, x) ↦ Φ_τ(x)` on `(0, ∞) × H`, with derivative
`(hτ, hx) ↦ -(1 / 2) ‖∇ Φ_{τ₀}(x₀)‖^2 hτ + ⟪∇ Φ_{τ₀}(x₀), hx⟫`. -/
theorem hasFDerivAt_moreauEnvelope_uncurry {Φ : H → EReal} (hΦ : TauCeti.IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    {τ₀ : ℝ} (hτ₀ : 0 < τ₀) (x₀ : H) :
    HasFDerivAt (fun p : ℝ × H ↦ TauCeti.moreauEnvelope Φ p.1.toNNReal p.2)
      (((-(1 / 2) * ‖moreauGrad Φ τ₀ x₀‖ ^ 2) • ContinuousLinearMap.fst ℝ ℝ H) +
        (innerSL ℝ (moreauGrad Φ τ₀ x₀)).comp (ContinuousLinearMap.snd ℝ ℝ H))
      (τ₀, x₀) := by
  set g₀ := moreauGrad Φ τ₀ x₀
  set L : ℝ × H →L[ℝ] ℝ :=
    (((-(1 / 2) * ‖g₀‖ ^ 2) • ContinuousLinearMap.fst ℝ ℝ H) +
      (innerSL ℝ g₀).comp (ContinuousLinearMap.snd ℝ ℝ H))
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  set M := ‖g₀‖ + 1
  have hM : 0 < M := by positivity
  have hg_cont : ContinuousAt (fun p : ℝ × H ↦ moreauGrad Φ p.1 p.2) (τ₀, x₀) :=
    (continuousOn_moreauGrad_uncurry hΦ hconv hlsc (τ₀, x₀) ⟨hτ₀, mem_univ _⟩).continuousAt
      (IsOpen.mem_nhds (isOpen_Ioi.prod isOpen_univ) ⟨hτ₀, mem_univ _⟩)
  have hg_norm_cont : ContinuousAt (fun p : ℝ × H ↦ ‖moreauGrad Φ p.1 p.2‖ ^ 2) (τ₀, x₀) :=
    (hg_cont.norm).pow 2
  have hg_inner_cont : ContinuousAt (fun p : ℝ × H ↦ (p.1 / τ₀) • moreauGrad Φ p.1 p.2 - g₀)
      (τ₀, x₀) := by
    have h1 : ContinuousAt (fun p : ℝ × H ↦ p.1 / τ₀) (τ₀, x₀) :=
      continuous_fst.continuousAt.div_const τ₀
    have h2 : ContinuousAt (fun p : ℝ × H ↦ (p.1 / τ₀) • moreauGrad Φ p.1 p.2 - g₀) (τ₀, x₀) :=
      (h1.smul hg_cont).sub continuousAt_const
    simpa [g₀, div_self hτ₀.ne'] using h2
  obtain ⟨δ₁, hδ₁, hB₁⟩ := Metric.tendsto_nhds_nhds.mp hg_norm_cont (c / 2) (half_pos hc)
  obtain ⟨δ₂, hδ₂, hB₂⟩ := Metric.tendsto_nhds_nhds.mp hg_inner_cont (c / 2) (half_pos hc)
  obtain ⟨δ₃, hδ₃, hB₃⟩ := Metric.tendsto_nhds_nhds.mp hg_cont 1 zero_lt_one
  refine Filter.mem_of_superset (Metric.ball_mem_nhds (0 : ℝ × H)
    (lt_min (half_pos hτ₀) (lt_min hδ₁ (lt_min hδ₂ (lt_min hδ₃
      (by positivity : 0 < c * τ₀ / (8 * (M ^ 2 + M + 1)))))))) fun h hh ↦ ?_
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hh1 : |h.1| ≤ ‖h‖ := by simpa only [Real.norm_eq_abs] using norm_fst_le h
  have hh2 : ‖h.2‖ ≤ ‖h‖ := norm_snd_le h
  have hτ_half : τ₀ / 2 < τ₀ + h.1 := by
    have : |h.1| < τ₀ / 2 := hh1.trans_lt (hh.trans_le (min_le_left _ _))
    linarith [(abs_lt.mp this).1]
  have hτ_pos : 0 < τ₀ + h.1 := by linarith [hτ₀]
  have h_dist_p : dist (τ₀ + h.1, x₀ + h.2) (τ₀, x₀) = ‖h‖ := by
    rw [Prod.dist_eq, Prod.norm_def, dist_self_add_left, dist_self_add_left]
  have hL_apply : L h = -(1 / 2) * ‖g₀‖ ^ 2 * h.1 + ⟪g₀, h.2⟫ := by
    simp [L, innerSL_apply_apply]
  have hup := moreauEnvelope_sub_linear_le hΦ hconv hlsc hτ₀ hτ_pos x₀ (x₀ + h.2)
  simp only [add_sub_cancel_left] at hup
  have hdown := moreauEnvelope_sub_linear_le hΦ hconv hlsc hτ_pos hτ₀ (x₀ + h.2) x₀
  have hsub_t : τ₀ - (τ₀ + h.1) = -h.1 := by ring
  have hsub_x : x₀ - (x₀ + h.2) = -h.2 := by abel
  rw [hsub_t, hsub_x] at hdown
  set g := moreauGrad Φ (τ₀ + h.1) (x₀ + h.2)
  have hh_small : ‖h‖ ≤ c * τ₀ / (8 * (M ^ 2 + M + 1)) :=
    (hh.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))))).le
  have hquad_bound (a : ℝ) (ha : 0 < a) (ha_le : a⁻¹ ≤ 2 / τ₀) (v : H) (hv : ‖v‖ ≤ M) :
      ((h.1) ^ 2 / (2 * a)) * ‖v‖ ^ 2 + (|h.1| / a) * |⟪v, h.2⟫| + ‖h.2‖ ^ 2 / (2 * a) ≤
        (c / 4) * ‖h‖ := by
    have hsq : (h.1) ^ 2 ≤ ‖h‖ ^ 2 := by nlinarith [abs_nonneg h.1, sq_abs h.1]
    have hv_sq : ‖v‖ ^ 2 ≤ M ^ 2 := by nlinarith [norm_nonneg v]
    have habs_in : |⟪v, h.2⟫| ≤ M * ‖h‖ :=
      (abs_real_inner_le_norm v h.2).trans (by nlinarith [norm_nonneg v, norm_nonneg h.2])
    have ht1 : (h.1) ^ 2 / (2 * a) * ‖v‖ ^ 2 ≤ (1 / τ₀) * M ^ 2 * ‖h‖ ^ 2 := by
      calc (h.1) ^ 2 / (2 * a) * ‖v‖ ^ 2 = (a⁻¹ / 2) * (h.1) ^ 2 * ‖v‖ ^ 2 := by ring
        _ ≤ ((2 / τ₀) / 2) * ‖h‖ ^ 2 * M ^ 2 := by gcongr
        _ = (1 / τ₀) * M ^ 2 * ‖h‖ ^ 2 := by ring
    have ht2 : (|h.1| / a) * |⟪v, h.2⟫| ≤ (2 / τ₀) * M * ‖h‖ ^ 2 := by
      calc (|h.1| / a) * |⟪v, h.2⟫| = a⁻¹ * |h.1| * |⟪v, h.2⟫| := by ring
        _ ≤ (2 / τ₀) * ‖h‖ * (M * ‖h‖) := by gcongr
        _ = (2 / τ₀) * M * ‖h‖ ^ 2 := by ring
    have ht3 : ‖h.2‖ ^ 2 / (2 * a) ≤ (1 / τ₀) * ‖h‖ ^ 2 := by
      calc ‖h.2‖ ^ 2 / (2 * a) = (a⁻¹ / 2) * ‖h.2‖ ^ 2 := by ring
        _ ≤ ((2 / τ₀) / 2) * ‖h‖ ^ 2 := by gcongr
        _ = (1 / τ₀) * ‖h‖ ^ 2 := by ring
    have hcoeff_small : ((1 / τ₀) * M ^ 2 + (2 / τ₀) * M + (1 / τ₀)) * ‖h‖ ≤ c / 4 := by
      have hle_c : (1 / τ₀) * M ^ 2 + (2 / τ₀) * M + (1 / τ₀) ≤ (2 / τ₀) * (M ^ 2 + M + 1) := by
        have hnn : 0 ≤ (1 / τ₀) * M ^ 2 + (1 / τ₀) := by positivity
        have hid_c : (2 / τ₀) * (M ^ 2 + M + 1) =
            (1 / τ₀) * M ^ 2 + (2 / τ₀) * M + (1 / τ₀) + ((1 / τ₀) * M ^ 2 + (1 / τ₀)) := by
          ring
        linarith
      calc ((1 / τ₀) * M ^ 2 + (2 / τ₀) * M + (1 / τ₀)) * ‖h‖
          ≤ ((2 / τ₀) * (M ^ 2 + M + 1)) * (c * τ₀ / (8 * (M ^ 2 + M + 1))) :=
            mul_le_mul hle_c hh_small (norm_nonneg h) (by positivity)
        _ = c / 4 := by field_simp; ring
    calc ((h.1) ^ 2 / (2 * a)) * ‖v‖ ^ 2 + (|h.1| / a) * |⟪v, h.2⟫| + ‖h.2‖ ^ 2 / (2 * a)
        ≤ ((1 / τ₀) * M ^ 2 + (2 / τ₀) * M + (1 / τ₀)) * ‖h‖ ^ 2 := by linarith
      _ = (((1 / τ₀) * M ^ 2 + (2 / τ₀) * M + (1 / τ₀)) * ‖h‖) * ‖h‖ := by ring
      _ ≤ (c / 4) * ‖h‖ := mul_le_mul_of_nonneg_right hcoeff_small (norm_nonneg h)
  have hinv_τ : (τ₀ + h.1)⁻¹ ≤ 2 / τ₀ := by
    rw [inv_le_comm₀ hτ_pos (by positivity)]
    linarith [inv_div (2 : ℝ) τ₀]
  have hinv_τ₀ : τ₀⁻¹ ≤ 2 / τ₀ := by
    rw [div_eq_mul_inv]
    linarith [inv_pos.mpr hτ₀]
  have hR_up : TauCeti.moreauEnvelope Φ (τ₀ + h.1).toNNReal (x₀ + h.2) -
      TauCeti.moreauEnvelope Φ τ₀.toNNReal x₀ - L h ≤ c * ‖h‖ := by
    have h2 : (-h.1) / (τ₀ + h.1) * ⟪g₀, h.2⟫ ≤ (|h.1| / (τ₀ + h.1)) * |⟪g₀, h.2⟫| := by
      calc (-h.1) / (τ₀ + h.1) * ⟪g₀, h.2⟫
          ≤ |(-h.1) / (τ₀ + h.1) * ⟪g₀, h.2⟫| := le_abs_self _
        _ = (|h.1| / (τ₀ + h.1)) * |⟪g₀, h.2⟫| := by
            rw [abs_mul, abs_div, abs_neg, abs_of_pos hτ_pos]
    have hqb := hquad_bound (τ₀ + h.1) hτ_pos hinv_τ g₀ (by linarith)
    have hc34 : 0 ≤ (c - c / 4) * ‖h‖ := mul_nonneg (by linarith) (norm_nonneg h)
    rw [hL_apply]
    rw [hsub_t] at hup
    change TauCeti.moreauEnvelope Φ (τ₀ + h.1).toNNReal (x₀ + h.2) -
        TauCeti.moreauEnvelope Φ τ₀.toNNReal x₀ -
        (-(1 / 2) * ‖g₀‖ ^ 2 * h.1 + ⟪g₀, h.2⟫) ≤
      h.1 ^ 2 / (2 * (τ₀ + h.1)) * ‖g₀‖ ^ 2 +
        (-h.1) / (τ₀ + h.1) * ⟪g₀, h.2⟫ + ‖h.2‖ ^ 2 / (2 * (τ₀ + h.1)) at hup
    linarith [hup, h2, hqb, hc34]
  have h1234 := (lt_min_iff.mp hh).2
  have h234 := (lt_min_iff.mp h1234).2
  have h34 := (lt_min_iff.mp h234).2
  have hg_norm_le : ‖g‖ ≤ M := by
    have hd := (hB₃ (by rw [h_dist_p]; exact (lt_min_iff.mp h34).1)).le
    rw [dist_eq_norm] at hd
    simp only [M]
    calc ‖g‖ = ‖g₀ + (g - g₀)‖ := by congr 1; abel
      _ ≤ ‖g₀‖ + ‖g - g₀‖ := norm_add_le _ _
      _ ≤ ‖g₀‖ + 1 := by linarith
  have hR_down : -(TauCeti.moreauEnvelope Φ (τ₀ + h.1).toNNReal (x₀ + h.2) -
      TauCeti.moreauEnvelope Φ τ₀.toNNReal x₀ - L h) ≤ c * ‖h‖ := by
    have hg_diff_norm : |‖g‖ ^ 2 - ‖g₀‖ ^ 2| ≤ c / 2 := by
      have := (hB₁ (by rw [h_dist_p]; exact (lt_min_iff.mp h1234).1)).le
      simpa only [Real.dist_eq, g, g₀] using this
    have hg_diff_in : ‖((τ₀ + h.1) / τ₀) • g - g₀‖ ≤ c / 2 := by
      have := (hB₂ (by rw [h_dist_p]; exact (lt_min_iff.mp h234).1)).le
      simpa only [dist_eq_norm, g, g₀, div_self hτ₀.ne', one_smul, sub_self, sub_zero] using this
    have ht1 : (1 / 2) * (‖g‖ ^ 2 - ‖g₀‖ ^ 2) * h.1 ≤ (c / 4) * ‖h‖ := by
      calc (1 / 2) * (‖g‖ ^ 2 - ‖g₀‖ ^ 2) * h.1
          ≤ |(1 / 2) * (‖g‖ ^ 2 - ‖g₀‖ ^ 2) * h.1| := le_abs_self _
        _ = (1 / 2) * |‖g‖ ^ 2 - ‖g₀‖ ^ 2| * |h.1| := by
            rw [abs_mul, abs_mul, abs_of_pos (by positivity)]
        _ ≤ (1 / 2) * (c / 2) * ‖h‖ := by gcongr
        _ = (c / 4) * ‖h‖ := by ring
    have ht2 : -⟪((τ₀ + h.1) / τ₀) • g - g₀, h.2⟫ ≤ (c / 2) * ‖h‖ := by
      calc -⟪((τ₀ + h.1) / τ₀) • g - g₀, h.2⟫
          ≤ |⟪((τ₀ + h.1) / τ₀) • g - g₀, h.2⟫| := neg_le_abs _
        _ ≤ ‖((τ₀ + h.1) / τ₀) • g - g₀‖ * ‖h.2‖ := abs_real_inner_le_norm _ _
        _ ≤ (c / 2) * ‖h‖ := by gcongr
    have hqb := hquad_bound τ₀ hτ₀ hinv_τ₀ g hg_norm_le
    have hsq_neg : (-h.1) ^ 2 = (h.1) ^ 2 := neg_sq h.1
    have hnorm_neg : ‖-h.2‖ ^ 2 = ‖h.2‖ ^ 2 := by rw [norm_neg]
    have hlin_id : ⟪g, -h.2⟫ = -⟪g, h.2⟫ := inner_neg_right g h.2
    have hinner_scaled : ((τ₀ + h.1) / τ₀) * ⟪g, h.2⟫ =
        ⟪((τ₀ + h.1) / τ₀) • g, h.2⟫ := (real_inner_smul_left _ _ _).symm
    have hdiff_id : -(TauCeti.moreauEnvelope Φ (τ₀ + h.1).toNNReal (x₀ + h.2) -
          TauCeti.moreauEnvelope Φ τ₀.toNNReal x₀ - L h) =
        (TauCeti.moreauEnvelope Φ τ₀.toNNReal x₀ -
          TauCeti.moreauEnvelope Φ (τ₀ + h.1).toNNReal (x₀ + h.2) -
          (-(1 / 2) * ‖g‖ ^ 2 * (-h.1) + ⟪g, -h.2⟫) -
          (h.1 / τ₀) * ⟪g, -h.2⟫) +
        ((1 / 2) * (‖g‖ ^ 2 - ‖g₀‖ ^ 2) * h.1) -
        ⟪((τ₀ + h.1) / τ₀) • g - g₀, h.2⟫ := by
      rw [hL_apply, hlin_id, inner_sub_left, ← hinner_scaled]
      field_simp
      ring
    rw [hsq_neg, hnorm_neg, add_sub_cancel_left] at hdown
    have hR1 : TauCeti.moreauEnvelope Φ τ₀.toNNReal x₀ -
          TauCeti.moreauEnvelope Φ (τ₀ + h.1).toNNReal (x₀ + h.2) -
          (-(1 / 2) * ‖g‖ ^ 2 * (-h.1) + ⟪g, -h.2⟫) -
        (h.1 / τ₀) * ⟪g, -h.2⟫ ≤
        h.1 ^ 2 / (2 * τ₀) * ‖g‖ ^ 2 + ‖h.2‖ ^ 2 / (2 * τ₀) := by linarith [hdown]
    have hR2 : h.1 ^ 2 / (2 * τ₀) * ‖g‖ ^ 2 + ‖h.2‖ ^ 2 / (2 * τ₀) ≤ (c / 4) * ‖h‖ := by
      have hmid : 0 ≤ (|h.1| / τ₀) * |⟪g, h.2⟫| := by positivity
      linarith [hqb, hmid]
    linarith [hdiff_id, hR1, hR2, ht1, ht2]
  change ‖TauCeti.moreauEnvelope Φ (τ₀ + h.1).toNNReal (x₀ + h.2) -
      TauCeti.moreauEnvelope Φ τ₀.toNNReal x₀ - L h‖ ≤ c * ‖h‖
  rw [Real.norm_eq_abs, abs_le]
  refine ⟨?_, hR_up⟩
  linarith [hR_down]

/-- Derivative of `τ ↦ Φ_τ(x)` with respect to the Moreau parameter `τ > 0`:
`d/dτ Φ_τ(x) = -(1 / 2) ‖∇ Φ_τ(x)‖^2`. -/
theorem hasDerivAt_moreauEnvelope_param {Φ : H → EReal} (hΦ : TauCeti.IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    {τ₀ : ℝ} (hτ₀ : 0 < τ₀) (x : H) :
    HasDerivAt (fun τ : ℝ ↦ TauCeti.moreauEnvelope Φ τ.toNNReal x)
      (-(1 / 2) * ‖moreauGrad Φ τ₀ x‖ ^ 2) τ₀ := by
  have hfd := hasFDerivAt_moreauEnvelope_uncurry hΦ hconv hlsc hτ₀ x
  have hcurve : HasDerivAt (fun τ : ℝ ↦ (τ, x)) ((1 : ℝ), (0 : H)) τ₀ :=
    (hasDerivAt_id τ₀).prodMk (hasDerivAt_const τ₀ x)
  refine (hfd.comp_hasDerivAt τ₀ hcurve).congr_deriv ?_
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    innerSL_apply_apply, smul_eq_mul]
  change -(1 / 2) * ‖moreauGrad Φ τ₀ x‖ ^ 2 * 1 + ⟪moreauGrad Φ τ₀ x, (0 : H)⟫ =
    -(1 / 2) * ‖moreauGrad Φ τ₀ x‖ ^ 2
  simp only [mul_one, inner_zero_right, add_zero]

/-- Chain-rule derivative of `t ↦ Φ_{λ(t)}(x(t))` when `λ(t) > 0` and `x(t)` are differentiable:
`d/dt Φ_{λ(t)}(x(t)) = ⟪∇ Φ_{λ(t)}(x(t)), x'(t)⟫ - (λ'(t) / 2) ‖∇ Φ_{λ(t)}(x(t))‖^2`. -/
theorem hasDerivAt_moreauEnvelope_comp {Φ : H → EReal} (hΦ : TauCeti.IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    {lam : ℝ → ℝ} {x : ℝ → H} {lam' t : ℝ} {dx : H}
    (hlam : HasDerivAt lam lam' t) (hlam_pos : 0 < lam t)
    (hx : HasDerivAt x dx t) :
    HasDerivAt (fun s ↦ TauCeti.moreauEnvelope Φ (lam s).toNNReal (x s))
      (⟪moreauGrad Φ (lam t) (x t), dx⟫ - (lam' / 2) * ‖moreauGrad Φ (lam t) (x t)‖ ^ 2) t := by
  have hfd := hasFDerivAt_moreauEnvelope_uncurry hΦ hconv hlsc hlam_pos (x t)
  have hcurve : HasDerivAt (fun s ↦ (lam s, x s)) (lam', dx) t := hlam.prodMk hx
  refine (hfd.comp_hasDerivAt t hcurve).congr_deriv ?_
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    innerSL_apply_apply, smul_eq_mul]
  change -(1 / 2) * ‖moreauGrad Φ (lam t) (x t)‖ ^ 2 * lam' +
      ⟪moreauGrad Φ (lam t) (x t), dx⟫ =
    ⟪moreauGrad Φ (lam t) (x t), dx⟫ - (lam' / 2) * ‖moreauGrad Φ (lam t) (x t)‖ ^ 2
  ring

private lemma moreauEnvelope_sub_le_lip {Φ : H → EReal} (hΦ : TauCeti.IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    {lam₀ Λ R M : ℝ} (hlam₀ : 0 < lam₀) (hΛ : 0 ≤ Λ) (hR : 0 ≤ R) (hM : 0 ≤ M)
    {τ₁ τ₂ : ℝ} {x₁ x₂ : H}
    (hτ₁_ge : lam₀ ≤ τ₁) (hτ₁_le : τ₁ ≤ Λ) (hx₁_le : ‖x₁‖ ≤ R) (hg₁_le : ‖moreauGrad Φ τ₁ x₁‖ ≤ M)
    (hτ₂_ge : lam₀ ≤ τ₂) (hτ₂_le : τ₂ ≤ Λ) (hx₂_le : ‖x₂‖ ≤ R) :
    TauCeti.moreauEnvelope Φ τ₂.toNNReal x₂ - TauCeti.moreauEnvelope Φ τ₁.toNNReal x₁ ≤
      ((1 / 2) * M ^ 2 + M + ((2 * Λ) / (2 * lam₀)) * M ^ 2 +
        ((2 * Λ) / lam₀) * M + (2 * R) / (2 * lam₀)) * dist (τ₁, x₁) (τ₂, x₂) := by
  have hτ₁_pos : 0 < τ₁ := hlam₀.trans_le hτ₁_ge
  have hτ₂_pos : 0 < τ₂ := hlam₀.trans_le hτ₂_ge
  have hsub := moreauEnvelope_sub_linear_le hΦ hconv hlsc hτ₁_pos hτ₂_pos x₁ x₂
  set d := dist (τ₁, x₁) (τ₂, x₂)
  have hd_nn : 0 ≤ d := dist_nonneg
  have hd1 : |τ₂ - τ₁| ≤ d := by
    rw [show d = dist (τ₂, x₂) (τ₁, x₁) from dist_comm _ _, Prod.dist_eq, Real.dist_eq]
    exact le_max_left _ _
  have hd2 : ‖x₂ - x₁‖ ≤ d := by
    rw [show d = dist (τ₂, x₂) (τ₁, x₁) from dist_comm _ _, Prod.dist_eq,
      Real.dist_eq, dist_eq_norm]
    exact le_max_right |τ₂ - τ₁| ‖x₂ - x₁‖
  have hτ_diff : |τ₂ - τ₁| ≤ 2 * Λ := by
    have h1 : |τ₁| ≤ Λ := abs_le.mpr ⟨by linarith, hτ₁_le⟩
    have h2 : |τ₂| ≤ Λ := abs_le.mpr ⟨by linarith, hτ₂_le⟩
    calc |τ₂ - τ₁| ≤ |τ₂| + |τ₁| := abs_sub _ _
      _ ≤ Λ + Λ := add_le_add h2 h1
      _ = 2 * Λ := by ring
  have hτ_diff' : |τ₁ - τ₂| ≤ 2 * Λ := by rw [abs_sub_comm]; exact hτ_diff
  have hx_diff : ‖x₂ - x₁‖ ≤ 2 * R :=
    (norm_sub_le x₂ x₁).trans (by linarith)
  have hinv2 : (2 * τ₂)⁻¹ ≤ (2 * lam₀)⁻¹ := inv_anti₀ (by positivity) (by linarith)
  have hinv1 : τ₂⁻¹ ≤ lam₀⁻¹ := inv_anti₀ hlam₀ hτ₂_ge
  have hg_sq : ‖moreauGrad Φ τ₁ x₁‖ ^ 2 ≤ M ^ 2 := by
    nlinarith [norm_nonneg (moreauGrad Φ τ₁ x₁)]
  have h1 : -(1 / 2) * ‖moreauGrad Φ τ₁ x₁‖ ^ 2 * (τ₂ - τ₁) ≤ (1 / 2) * M ^ 2 * d := by
    calc -(1 / 2) * ‖moreauGrad Φ τ₁ x₁‖ ^ 2 * (τ₂ - τ₁)
        ≤ |-(1 / 2) * ‖moreauGrad Φ τ₁ x₁‖ ^ 2 * (τ₂ - τ₁)| := le_abs_self _
      _ = (1 / 2) * ‖moreauGrad Φ τ₁ x₁‖ ^ 2 * |τ₂ - τ₁| := by
          rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity), abs_of_nonneg (sq_nonneg _)]
      _ ≤ (1 / 2) * M ^ 2 * d := by gcongr
  have h2 : ⟪moreauGrad Φ τ₁ x₁, x₂ - x₁⟫ ≤ M * d :=
    (real_inner_le_norm _ _).trans (by gcongr)
  have h3 : ((τ₂ - τ₁) ^ 2 / (2 * τ₂)) * ‖moreauGrad Φ τ₁ x₁‖ ^ 2 ≤
      ((2 * Λ) / (2 * lam₀)) * M ^ 2 * d := by
    have hsq : (τ₂ - τ₁) ^ 2 ≤ (2 * Λ) * d := by
      calc (τ₂ - τ₁) ^ 2 = |τ₂ - τ₁| * |τ₂ - τ₁| := (sq_abs (τ₂ - τ₁)).symm.trans (sq _)
        _ ≤ (2 * Λ) * d := mul_le_mul hτ_diff hd1 (abs_nonneg _) (by positivity)
    calc ((τ₂ - τ₁) ^ 2 / (2 * τ₂)) * ‖moreauGrad Φ τ₁ x₁‖ ^ 2
        = (2 * τ₂)⁻¹ * (τ₂ - τ₁) ^ 2 * ‖moreauGrad Φ τ₁ x₁‖ ^ 2 := by ring
      _ ≤ (2 * lam₀)⁻¹ * ((2 * Λ) * d) * M ^ 2 := by gcongr
      _ = ((2 * Λ) / (2 * lam₀)) * M ^ 2 * d := by ring
  have h4 : ((τ₁ - τ₂) / τ₂) * ⟪moreauGrad Φ τ₁ x₁, x₂ - x₁⟫ ≤ ((2 * Λ) / lam₀) * M * d := by
    have habs_in : |⟪moreauGrad Φ τ₁ x₁, x₂ - x₁⟫| ≤ M * d :=
      (abs_real_inner_le_norm _ _).trans (by gcongr)
    calc ((τ₁ - τ₂) / τ₂) * ⟪moreauGrad Φ τ₁ x₁, x₂ - x₁⟫
        ≤ |((τ₁ - τ₂) / τ₂) * ⟪moreauGrad Φ τ₁ x₁, x₂ - x₁⟫| := le_abs_self _
      _ = τ₂⁻¹ * |τ₁ - τ₂| * |⟪moreauGrad Φ τ₁ x₁, x₂ - x₁⟫| := by
          rw [abs_mul, abs_div, abs_of_pos hτ₂_pos]; ring
      _ ≤ lam₀⁻¹ * (2 * Λ) * (M * d) := by gcongr
      _ = ((2 * Λ) / lam₀) * M * d := by ring
  have h5 : ‖x₂ - x₁‖ ^ 2 / (2 * τ₂) ≤ ((2 * R) / (2 * lam₀)) * d := by
    have hsq : ‖x₂ - x₁‖ ^ 2 ≤ (2 * R) * d := by
      calc ‖x₂ - x₁‖ ^ 2 = ‖x₂ - x₁‖ * ‖x₂ - x₁‖ := sq _
        _ ≤ (2 * R) * d := mul_le_mul hx_diff hd2 (norm_nonneg _) (by positivity)
    calc ‖x₂ - x₁‖ ^ 2 / (2 * τ₂) = (2 * τ₂)⁻¹ * ‖x₂ - x₁‖ ^ 2 := by ring
      _ ≤ (2 * lam₀)⁻¹ * ((2 * R) * d) := by gcongr
      _ = ((2 * R) / (2 * lam₀)) * d := by ring
  calc TauCeti.moreauEnvelope Φ τ₂.toNNReal x₂ - TauCeti.moreauEnvelope Φ τ₁.toNNReal x₁
      ≤ (-(1 / 2) * ‖moreauGrad Φ τ₁ x₁‖ ^ 2 * (τ₂ - τ₁) +
          ⟪moreauGrad Φ τ₁ x₁, x₂ - x₁⟫) +
        (((τ₂ - τ₁) ^ 2 / (2 * τ₂)) * ‖moreauGrad Φ τ₁ x₁‖ ^ 2 +
          ((τ₁ - τ₂) / τ₂) * ⟪moreauGrad Φ τ₁ x₁, x₂ - x₁⟫ +
          ‖x₂ - x₁‖ ^ 2 / (2 * τ₂)) := by linarith [hsub]
    _ ≤ ((1 / 2) * M ^ 2 * d + M * d) +
          (((2 * Λ) / (2 * lam₀)) * M ^ 2 * d + ((2 * Λ) / lam₀) * M * d +
            ((2 * R) / (2 * lam₀)) * d) :=
        add_le_add (add_le_add h1 h2) (add_le_add (add_le_add h3 h4) h5)
    _ = ((1 / 2) * M ^ 2 + M + ((2 * Λ) / (2 * lam₀)) * M ^ 2 +
          ((2 * Λ) / lam₀) * M + (2 * R) / (2 * lam₀)) * d := by ring

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
private lemma pair_absolutelyContinuousOnInterval {lam : ℝ → ℝ} {x : ℝ → H} {a b : ℝ}
    (hlam_ac : AbsolutelyContinuousOnInterval lam a b)
    (hx_ac : AbsolutelyContinuousOnInterval x a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ (lam t, x t)) a b := by
  have h1 : Tendsto (fun E : ℕ × (ℕ → ℝ × ℝ) ↦
      ∑ i ∈ Finset.range E.1, dist (lam (E.2 i).1) (lam (E.2 i).2))
      (AbsolutelyContinuousOnInterval.totalLengthFilter ⊓
        𝓟 (AbsolutelyContinuousOnInterval.disjWithin a b)) (𝓝 0) := hlam_ac
  have h2 : Tendsto (fun E : ℕ × (ℕ → ℝ × ℝ) ↦
      ∑ i ∈ Finset.range E.1, dist (x (E.2 i).1) (x (E.2 i).2))
      (AbsolutelyContinuousOnInterval.totalLengthFilter ⊓
        𝓟 (AbsolutelyContinuousOnInterval.disjWithin a b)) (𝓝 0) := hx_ac
  have hsum_lim : Tendsto (fun E : ℕ × (ℕ → ℝ × ℝ) ↦
      ∑ i ∈ Finset.range E.1, dist (lam (E.2 i).1) (lam (E.2 i).2) +
        ∑ i ∈ Finset.range E.1, dist (x (E.2 i).1) (x (E.2 i).2))
      (AbsolutelyContinuousOnInterval.totalLengthFilter ⊓
        𝓟 (AbsolutelyContinuousOnInterval.disjWithin a b)) (𝓝 0) := by
    simpa only [add_zero] using h1.add h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_lim
    (fun E ↦ Finset.sum_nonneg fun _ _ ↦ dist_nonneg) fun E ↦ by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun _ _ ↦ by
        rw [Prod.dist_eq]
        exact max_le (le_add_of_nonneg_right dist_nonneg) (le_add_of_nonneg_left dist_nonneg)

private lemma lipschitzOnWith_moreauEnvelope_box {Φ : H → EReal} (hΦ : TauCeti.IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    {lam₀ Λ R M : ℝ} (hlam₀ : 0 < lam₀) (hΛ : 0 ≤ Λ) (hR : 0 ≤ R) (hM : 0 ≤ M) :
    ∃ K : ℝ≥0, LipschitzOnWith K
      (fun p : ℝ × H ↦ TauCeti.moreauEnvelope Φ p.1.toNNReal p.2)
      {p : ℝ × H | lam₀ ≤ p.1 ∧ p.1 ≤ Λ ∧ ‖p.2‖ ≤ R ∧ ‖moreauGrad Φ p.1 p.2‖ ≤ M} := by
  let K_val : ℝ :=
    (1 / 2) * M ^ 2 + M + ((2 * Λ) / (2 * lam₀)) * M ^ 2 +
      ((2 * Λ) / lam₀) * M + (2 * R) / (2 * lam₀)
  have hK_nn : 0 ≤ K_val := by positivity
  refine ⟨⟨K_val, hK_nn⟩, LipschitzOnWith.of_dist_le_mul fun p hp q hq ↦ ?_⟩
  have hpq : TauCeti.moreauEnvelope Φ p.1.toNNReal p.2 -
      TauCeti.moreauEnvelope Φ q.1.toNNReal q.2 ≤ K_val * dist p q := by
    simpa only [dist_comm] using
      moreauEnvelope_sub_le_lip hΦ hconv hlsc hlam₀ hΛ hR hM
        hq.1 hq.2.1 hq.2.2.1 hq.2.2.2 hp.1 hp.2.1 hp.2.2.1
  have hqp : TauCeti.moreauEnvelope Φ q.1.toNNReal q.2 -
      TauCeti.moreauEnvelope Φ p.1.toNNReal p.2 ≤ K_val * dist p q :=
    moreauEnvelope_sub_le_lip hΦ hconv hlsc hlam₀ hΛ hR hM
      hp.1 hp.2.1 hp.2.2.1 hp.2.2.2 hq.1 hq.2.1 hq.2.2.1
  rw [Real.dist_eq, abs_le]
  exact ⟨by change -(K_val * dist p q) ≤ _; linarith [hqp], hpq⟩

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
private lemma absolutelyContinuousOnInterval_of_dist_le_mul {f : ℝ → ℝ} {g : ℝ → ℝ × H}
    {a b K : ℝ} (hg : AbsolutelyContinuousOnInterval g a b)
    (hdist : ∀ s ∈ uIcc a b, ∀ t ∈ uIcc a b, dist (f s) (f t) ≤ K * dist (g s) (g t)) :
    AbsolutelyContinuousOnInterval f a b := by
  have hg_lim : Tendsto (fun E : ℕ × (ℕ → ℝ × ℝ) ↦
      ∑ i ∈ Finset.range E.1, dist (g (E.2 i).1) (g (E.2 i).2))
      (AbsolutelyContinuousOnInterval.totalLengthFilter ⊓
        𝓟 (AbsolutelyContinuousOnInterval.disjWithin a b)) (𝓝 0) := hg
  have hmul : Tendsto (fun E : ℕ × (ℕ → ℝ × ℝ) ↦
      K * ∑ i ∈ Finset.range E.1, dist (g (E.2 i).1) (g (E.2 i).2))
      (AbsolutelyContinuousOnInterval.totalLengthFilter ⊓
        𝓟 (AbsolutelyContinuousOnInterval.disjWithin a b)) (𝓝 0) := by
    simpa only [mul_zero] using hg_lim.const_mul K
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmul
    (Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ dist_nonneg) ?_
  filter_upwards [inf_le_right (b := 𝓟 (AbsolutelyContinuousOnInterval.disjWithin a b))
      (mem_principal_self _)] with E hE
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hmem := hE.1 i hi
  exact hdist _ hmem.1 _ hmem.2

/-- Local absolute continuity of `t ↦ Φ_{λ(t)}(x(t))` when `λ` and `x` are absolutely continuous
on `uIcc a b` and `λ` is bounded away from zero by `lam₀ > 0`. -/
theorem absolutelyContinuousOnInterval_moreauEnvelope_comp {Φ : H → EReal} (hΦ : TauCeti.IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    {lam : ℝ → ℝ} {x : ℝ → H} {a b lam₀ : ℝ}
    (hlam₀ : 0 < lam₀) (hlam_ge : ∀ t ∈ uIcc a b, lam₀ ≤ lam t)
    (hlam_ac : AbsolutelyContinuousOnInterval lam a b)
    (hx_ac : AbsolutelyContinuousOnInterval x a b) :
    AbsolutelyContinuousOnInterval
      (fun t ↦ TauCeti.moreauEnvelope Φ (lam t).toNNReal (x t)) a b := by
  obtain ⟨Λ, hΛ⟩ := hlam_ac.exists_bound
  obtain ⟨R, hR⟩ := hx_ac.exists_bound
  have hΛ_nn : 0 ≤ Λ := (norm_nonneg (lam a)).trans (hΛ a left_mem_uIcc)
  have hR_nn : 0 ≤ R := (norm_nonneg (x a)).trans (hR a left_mem_uIcc)
  have ha_pos : 0 < lam a := hlam₀.trans_le (hlam_ge a left_mem_uIcc)
  obtain ⟨M, hM_nn, hM_eq⟩ : ∃ M : ℝ, 0 ≤ M ∧
      M = ‖moreauGrad Φ (lam a) (x a)‖ + lam₀⁻¹ * (2 * R) +
        lam₀⁻¹ * (2 * Λ) * ‖moreauGrad Φ (lam a) (x a)‖ := ⟨_, by positivity, rfl⟩
  obtain ⟨K, hlip⟩ := lipschitzOnWith_moreauEnvelope_box hΦ hconv hlsc hlam₀ hΛ_nn hR_nn hM_nn
  have hmaps : MapsTo (fun t ↦ (lam t, x t)) (uIcc a b)
      {p : ℝ × H | lam₀ ≤ p.1 ∧ p.1 ≤ Λ ∧ ‖p.2‖ ≤ R ∧ ‖moreauGrad Φ p.1 p.2‖ ≤ M} := by
    intro t ht
    have ht_pos : 0 < lam t := hlam₀.trans_le (hlam_ge t ht)
    have hlt_le : lam t ≤ Λ :=
      (le_abs_self (lam t)).trans (by simpa only [Real.norm_eq_abs] using hΛ t ht)
    have hxt_le : ‖x t‖ ≤ R := hR t ht
    have hgm := norm_moreauGrad_sub_le hΦ hconv hlsc ha_pos ht_pos (x a) (x t)
    have hinv_le : (lam t)⁻¹ ≤ lam₀⁻¹ := inv_anti₀ hlam₀ (hlam_ge t ht)
    have hxdiff : ‖x a - x t‖ ≤ 2 * R :=
      (norm_sub_le (x a) (x t)).trans (by linarith [hR a left_mem_uIcc])
    have hldiff : |lam t - lam a| ≤ 2 * Λ := by
      have ha_abs : |lam a| ≤ Λ := by simpa only [Real.norm_eq_abs] using hΛ a left_mem_uIcc
      have ht_abs : |lam t| ≤ Λ := by simpa only [Real.norm_eq_abs] using hΛ t ht
      exact (abs_sub (lam t) (lam a)).trans (by linarith)
    have hg_norm : ‖moreauGrad Φ (lam t) (x t)‖ ≤ M := by
      have h1 : (lam t)⁻¹ * ‖x a - x t‖ ≤ lam₀⁻¹ * (2 * R) :=
        mul_le_mul hinv_le hxdiff (norm_nonneg _) (inv_nonneg.mpr hlam₀.le)
      have h2 : (lam t)⁻¹ * |lam t - lam a| * ‖moreauGrad Φ (lam a) (x a)‖ ≤
          lam₀⁻¹ * (2 * Λ) * ‖moreauGrad Φ (lam a) (x a)‖ := by
        have h12 : (lam t)⁻¹ * |lam t - lam a| ≤ lam₀⁻¹ * (2 * Λ) :=
          mul_le_mul hinv_le hldiff (abs_nonneg _) (inv_nonneg.mpr hlam₀.le)
        exact mul_le_mul_of_nonneg_right h12 (norm_nonneg _)
      have htri : ‖moreauGrad Φ (lam t) (x t)‖ ≤
          ‖moreauGrad Φ (lam a) (x a)‖ +
            ‖moreauGrad Φ (lam a) (x a) - moreauGrad Φ (lam t) (x t)‖ := by
        calc ‖moreauGrad Φ (lam t) (x t)‖
            = ‖moreauGrad Φ (lam a) (x a) +
                (moreauGrad Φ (lam t) (x t) - moreauGrad Φ (lam a) (x a))‖ := by
              congr 1; abel
          _ ≤ ‖moreauGrad Φ (lam a) (x a)‖ +
                ‖moreauGrad Φ (lam t) (x t) - moreauGrad Φ (lam a) (x a)‖ := norm_add_le _ _
          _ = ‖moreauGrad Φ (lam a) (x a)‖ +
                ‖moreauGrad Φ (lam a) (x a) - moreauGrad Φ (lam t) (x t)‖ := by
              rw [norm_sub_rev]
      rw [hM_eq]
      linarith
    exact ⟨hlam_ge t ht, hlt_le, hxt_le, hg_norm⟩
  exact absolutelyContinuousOnInterval_of_dist_le_mul (K := (K : ℝ))
    (pair_absolutelyContinuousOnInterval hlam_ac hx_ac)
    fun s hs t ht ↦ hlip.dist_le_mul (lam s, x s) (hmaps hs) (lam t, x t) (hmaps ht)

end JointRegularity

section Tikhonov

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Proximal representation of the Tikhonov-regularized minimizer `x_{ε,λ}` (`λ, ε > 0`):
`x_{ε,λ} = (1 / (λ ε + 1)) prox_{(λ + 1/ε) Φ}(0)`. -/
theorem tikhonovMinimizer_eq_proximalMap_sum {Φ : H → EReal} (hΦ : TauCeti.IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    {lam eps : ℝ} (hlam : 0 < lam) (heps : 0 < eps) :
    tikhonovMinimizer Φ lam eps =
      (1 / (lam * eps + 1)) • TauCeti.proximalMap Φ (lam + 1 / eps).toNNReal 0 := by
  have hmu : 0 < 1 / eps := one_div_pos.mpr heps
  rw [tikhonovMinimizer_def, proximalMap_moreauEnvelope hΦ hconv hlsc hlam hmu 0,
    smul_zero, zero_add]
  congr 1
  field_simp

/-- First-order optimality condition `\eqref{FOOC}` for the Tikhonov minimizer `x_{ε,λ}`:
`∇ Φ_λ(x_{ε,λ}) + ε x_{ε,λ} = 0`. -/
theorem moreauGrad_tikhonovMinimizer_add_smul_eq_zero {Φ : H → EReal} (hΦ : TauCeti.IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    {lam eps : ℝ} (hlam : 0 < lam) (heps : 0 < eps) :
    moreauGrad Φ lam (tikhonovMinimizer Φ lam eps) + eps • tikhonovMinimizer Φ lam eps = 0 := by
  have hlam' : (0 : ℝ≥0) < lam.toNNReal := Real.toNNReal_pos.mpr hlam
  have hmu : 0 < 1 / eps := one_div_pos.mpr heps
  have hmu' : (0 : ℝ≥0) < (1 / eps).toNNReal := Real.toNNReal_pos.mpr hmu
  have hΨ_prop := isProper_coe_moreauEnvelope Φ lam
  have hΨ_conv := convex_epigraph_coe_moreauEnvelope hΦ hconv hlsc hlam
  have hΨ_lsc := lowerSemicontinuous_coe_moreauEnvelope hΦ hconv hlsc hlam
  set x_tk := tikhonovMinimizer Φ lam eps
  have hsub := TauCeti.smul_sub_proximalMap_mem_subdifferential hΨ_prop hΨ_conv hΨ_lsc hmu' 0
  rw [← tikhonovMinimizer_def, Real.coe_toNNReal (1 / eps) hmu.le, one_div, inv_inv, zero_sub,
    smul_neg, TauCeti.mem_subdifferential_coe_iff] at hsub
  set v := moreauGrad Φ lam x_tk + eps • x_tk
  by_contra hv
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  set t := min (1 : ℝ) lam
  have ht_pos : 0 < t := lt_min zero_lt_one hlam
  have ht_le : t ≤ lam := min_le_right _ _
  have hsand := (TauCeti.moreauEnvelope_sub_sandwich hΦ hconv hlsc hlam' x_tk (-(t • v))).2.2
  rw [Real.coe_toNNReal lam hlam.le, ← moreauGrad_eq_smul_sub_proximalMap hΦ hconv hlsc hlam x_tk,
    inner_neg_right, norm_neg] at hsand
  have h2t := hsub (x_tk + -(t • v))
  have hsub_id : x_tk + -(t • v) - x_tk = -(t • v) := by abel
  rw [hsub_id, innerₗ_apply_apply, inner_neg_right, inner_neg_left, neg_neg] at h2t
  change TauCeti.moreauEnvelope Φ lam.toNNReal x_tk + ⟪t • v, eps • x_tk⟫ ≤
    TauCeti.moreauEnvelope Φ lam.toNNReal (x_tk + -(t • v)) at h2t
  rw [← sub_eq_add_neg] at h2t
  have hin : ⟪v, t • v⟫ = t * ‖v‖ ^ 2 := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hnorm_t : ‖t • v‖ ^ 2 = t ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow]
  have hin_expand : ⟪v, t • v⟫ =
      ⟪moreauGrad Φ lam x_tk, t • v⟫ + ⟪t • v, eps • x_tk⟫ := by
    simp only [v]
    rw [inner_add_left, real_inner_comm (t • v) (eps • x_tk)]
  rw [hnorm_t, ← sub_eq_add_neg, sub_neg_eq_add] at hsand
  have hle : t * ‖v‖ ^ 2 ≤ t ^ 2 * ‖v‖ ^ 2 / (2 * lam) := by
    calc t * ‖v‖ ^ 2 = ⟪v, t • v⟫ := hin.symm
      _ = ⟪moreauGrad Φ lam x_tk, t • v⟫ + ⟪t • v, eps • x_tk⟫ := hin_expand
      _ ≤ (TauCeti.moreauEnvelope Φ lam.toNNReal x_tk -
            TauCeti.moreauEnvelope Φ lam.toNNReal (x_tk - t • v) +
            t ^ 2 * ‖v‖ ^ 2 / (2 * lam)) +
          (TauCeti.moreauEnvelope Φ lam.toNNReal (x_tk - t • v) -
            TauCeti.moreauEnvelope Φ lam.toNNReal x_tk) := by
          have h1 : ⟪moreauGrad Φ lam x_tk, t • v⟫ ≤
              TauCeti.moreauEnvelope Φ lam.toNNReal x_tk -
                TauCeti.moreauEnvelope Φ lam.toNNReal (x_tk - t • v) +
                t ^ 2 * ‖v‖ ^ 2 / (2 * lam) := by linarith [hsand]
          have h2 : ⟪t • v, eps • x_tk⟫ ≤
              TauCeti.moreauEnvelope Φ lam.toNNReal (x_tk - t • v) -
                TauCeti.moreauEnvelope Φ lam.toNNReal x_tk := by linarith [h2t]
          linarith [h1, h2]
      _ = t ^ 2 * ‖v‖ ^ 2 / (2 * lam) := by ring
  have hmul_le : 2 * lam * (t * ‖v‖ ^ 2) ≤ t ^ 2 * ‖v‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 2 * lam)
    have hrhs : 2 * lam * (t ^ 2 * ‖v‖ ^ 2 / (2 * lam)) = t ^ 2 * ‖v‖ ^ 2 := by field_simp
    linarith
  have hpos_rhs : 0 < t * ‖v‖ ^ 2 := mul_pos ht_pos (sq_pos_of_pos hv_pos)
  have hstrict : t ^ 2 * ‖v‖ ^ 2 < 2 * lam * (t * ‖v‖ ^ 2) := by
    calc t ^ 2 * ‖v‖ ^ 2 = t * (t * ‖v‖ ^ 2) := by ring
      _ ≤ lam * (t * ‖v‖ ^ 2) := mul_le_mul_of_nonneg_right ht_le hpos_rhs.le
      _ < (2 * lam) * (t * ‖v‖ ^ 2) :=
          mul_lt_mul_of_pos_right (by linarith [hlam]) hpos_rhs
  linarith

/-- Strong convexity quadratic growth of `tikhonovPhi Φ lam eps` around
`tikhonovMinimizer Φ lam eps`: `(ε / 2) ‖x - x_{ε,λ}‖^2 ≤ φ_{ε,λ}(x) - φ_{ε,λ}(x_{ε,λ})`. -/
theorem tikhonovPhi_sub_ge {Φ : H → EReal} (hΦ : TauCeti.IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    {lam eps : ℝ} (hlam : 0 < lam) (heps : 0 < eps) (x : H) :
    (eps / 2) * ‖x - tikhonovMinimizer Φ lam eps‖ ^ 2 ≤
      tikhonovPhi Φ lam eps x - tikhonovPhi Φ lam eps (tikhonovMinimizer Φ lam eps) := by
  have hlam' : (0 : ℝ≥0) < lam.toNNReal := Real.toNNReal_pos.mpr hlam
  set x_tk := tikhonovMinimizer Φ lam eps
  have hsand := (TauCeti.moreauEnvelope_sub_sandwich hΦ hconv hlsc hlam' x_tk (x - x_tk)).1.trans
    (TauCeti.moreauEnvelope_sub_sandwich hΦ hconv hlsc hlam' x_tk (x - x_tk)).2.1
  rw [add_sub_cancel, Real.coe_toNNReal lam hlam.le,
    ← moreauGrad_eq_smul_sub_proximalMap hΦ hconv hlsc hlam x_tk] at hsand
  have hfooc := moreauGrad_tikhonovMinimizer_add_smul_eq_zero hΦ hconv hlsc hlam heps
  have hgrad_eq : moreauGrad Φ lam x_tk = -(eps • x_tk) := eq_neg_of_add_eq_zero_left hfooc
  rw [hgrad_eq, inner_neg_left, real_inner_smul_left] at hsand
  have hnorm_id : ‖x‖ ^ 2 - ‖x_tk‖ ^ 2 - 2 * ⟪x_tk, x - x_tk⟫ = ‖x - x_tk‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm x_tk x]
    ring
  simp only [tikhonovPhi_apply]
  have hmul : (eps / 2) * (‖x‖ ^ 2 - ‖x_tk‖ ^ 2 - 2 * ⟪x_tk, x - x_tk⟫) =
      (eps / 2) * ‖x - x_tk‖ ^ 2 := by rw [hnorm_id]
  linarith [hsand, hmul]

/-- Scaled quadratic growth around `tikhonovMinimizer Φ lam (2 * eps)`:
`(ε / 2) ‖x - x_{2ε,λ}‖^2 ≤
  ((1/2) Φ_λ(x) + (ε/2) ‖x‖^2) - ((1/2) Φ_λ(x_{2ε,λ}) + (ε/2) ‖x_{2ε,λ}‖^2)`. -/
theorem half_moreauEnvelope_add_tikhonov_sub_ge {Φ : H → EReal} (hΦ : TauCeti.IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    {lam eps : ℝ} (hlam : 0 < lam) (heps : 0 < eps) (x : H) :
    (eps / 2) * ‖x - tikhonovMinimizer Φ lam (2 * eps)‖ ^ 2 ≤
      ((1 / 2) * TauCeti.moreauEnvelope Φ lam.toNNReal x + (eps / 2) * ‖x‖ ^ 2) -
        ((1 / 2) * TauCeti.moreauEnvelope Φ lam.toNNReal (tikhonovMinimizer Φ lam (2 * eps)) +
          (eps / 2) * ‖tikhonovMinimizer Φ lam (2 * eps)‖ ^ 2) := by
  have h := tikhonovPhi_sub_ge hΦ hconv hlsc hlam (by positivity : 0 < 2 * eps) x
  simp only [tikhonovPhi_apply] at h
  linarith

/-- Uniform norm bound `\eqref{T_0}` for the Tikhonov minimizer:
`‖x_{ε,λ}‖ ≤ ‖x^*‖` for all `λ, ε > 0`, where `x^* = proj_{argmin Φ}(0)`. -/
theorem norm_tikhonovMinimizer_le {Φ : H → EReal} (hΦ : TauCeti.IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    (hne : (argminSet Φ).Nonempty) {lam eps : ℝ} (hlam : 0 < lam) (heps : 0 < eps) :
    ‖tikhonovMinimizer Φ lam eps‖ ≤ ‖minNormMinimizer hconv hlsc hne‖ := by
  set x_tk := tikhonovMinimizer Φ lam eps
  set xStar := minNormMinimizer hconv hlsc hne
  have hmono := inner_moreauGrad_argmin_nonneg hΦ hconv hlsc hlam x_tk
    (minNormMinimizer_mem_argminSet hconv hlsc hne)
  have hfooc := moreauGrad_tikhonovMinimizer_add_smul_eq_zero hΦ hconv hlsc hlam heps
  have hgrad_eq : moreauGrad Φ lam x_tk = -(eps • x_tk) := eq_neg_of_add_eq_zero_left hfooc
  rw [hgrad_eq, inner_neg_left, real_inner_smul_left, inner_sub_right,
    real_inner_self_eq_norm_sq] at hmono
  have hinner_le : ‖x_tk‖ ^ 2 ≤ ⟪x_tk, xStar⟫ := by
    have hnonneg : 0 ≤ -(eps * (‖x_tk‖ ^ 2 - ⟪x_tk, xStar⟫)) := hmono
    have hle : eps * (‖x_tk‖ ^ 2 - ⟪x_tk, xStar⟫) ≤ 0 := by linarith
    have hsub_le : ‖x_tk‖ ^ 2 - ⟪x_tk, xStar⟫ ≤ 0 :=
      nonpos_of_mul_nonpos_right hle heps
    linarith
  have hcs : ‖x_tk‖ ^ 2 ≤ ‖x_tk‖ * ‖xStar‖ :=
    hinner_le.trans (real_inner_le_norm x_tk xStar)
  by_cases hzero : x_tk = 0
  · simp [hzero]
  · have hpos : 0 < ‖x_tk‖ := norm_pos_iff.mpr hzero
    nlinarith

/-- Strong convergence of the proximal resolvent `prox_{γ Φ}(u) → proj_{argmin Φ}(u)` as
`γ → +∞` in any real Hilbert space (Bauschke–Combettes Theorem 23.44). -/
theorem tendsto_proximalMap_atTop {Φ : H → EReal} (hΦ : TauCeti.IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    (hne : (argminSet Φ).Nonempty) (u : H) :
    Tendsto (fun γ : ℝ ↦ TauCeti.proximalMap Φ γ.toNNReal u) atTop
      (𝓝 (NormedSpace.chebyshevProj (isChebyshev_argminSet hconv hlsc hne) u)) := by
  set p : ℝ → H := fun γ ↦ TauCeti.proximalMap Φ γ.toNNReal u
  set pStar : H := NormedSpace.chebyshevProj (isChebyshev_argminSet hconv hlsc hne) u
  have hpStar_mem : pStar ∈ argminSet Φ :=
    NormedSpace.chebyshevProj_mem (isChebyshev_argminSet hconv hlsc hne) u
  have h_orth : ∀ {γ : ℝ}, 0 < γ → ‖p γ - u‖ ^ 2 + ‖p γ - pStar‖ ^ 2 ≤ ‖u - pStar‖ ^ 2 := by
    intro γ hγ
    have hγ' : (0 : ℝ≥0) < γ.toNNReal := Real.toNNReal_pos.mpr hγ
    have hfix : TauCeti.proximalMap Φ γ.toNNReal pStar = pStar :=
      (TauCeti.proximalMap_eq_self_iff_forall_le hΦ hconv hlsc hγ' pStar).mpr
        (mem_argminSet_iff.mp hpStar_mem)
    have hfirm := TauCeti.norm_proximalMap_sub_sq_add_norm_sub_sq_le hΦ hconv hlsc hγ' u pStar
    rw [hfix, sub_self, sub_zero] at hfirm
    simp only [p]
    rw [norm_sub_rev (TauCeti.proximalMap Φ γ.toNNReal u) u]
    linarith
  have h_inner_bound : ∀ {γ : ℝ}, 0 < γ → ‖p γ - pStar‖ ^ 2 ≤ ⟪p γ - pStar, u - pStar⟫ := by
    intro γ hγ
    have ho := h_orth hγ
    have hid : ‖p γ - u‖ ^ 2 =
        ‖p γ - pStar‖ ^ 2 - 2 * ⟪p γ - pStar, u - pStar⟫ + ‖u - pStar‖ ^ 2 := by
      have hv : p γ - u = (p γ - pStar) - (u - pStar) := by abel
      rw [hv, norm_sub_sq_real]
    linarith
  have h_val_le : ∀ {γ : ℝ}, 0 < γ →
      Φ (p γ) ≤ (Φ pStar) + ((‖u - pStar‖ ^ 2 / (2 * γ) : ℝ) : EReal) := by
    intro γ hγ
    have hγ' : (0 : ℝ≥0) < γ.toNNReal := Real.toNNReal_pos.mpr hγ
    have hmin := TauCeti.apply_proximalMap_add_add_le_apply_add hΦ hconv hlsc hγ' u pStar
    rw [Real.coe_toNNReal γ hγ.le] at hmin
    have hnonneg : (0 : EReal) ≤ ((‖p γ - u‖ ^ 2 / (2 * γ) : ℝ) : EReal) +
        ((‖pStar - p γ‖ ^ 2 / (2 * γ) : ℝ) : EReal) :=
      add_nonneg (EReal.coe_nonneg.mpr (by positivity)) (EReal.coe_nonneg.mpr (by positivity))
    calc Φ (p γ) = Φ (p γ) + 0 := (add_zero _).symm
      _ ≤ Φ (p γ) + (((‖p γ - u‖ ^ 2 / (2 * γ) : ℝ) : EReal) +
            ((‖pStar - p γ‖ ^ 2 / (2 * γ) : ℝ) : EReal)) := add_le_add le_rfl hnonneg
      _ = Φ (p γ) + ((‖u - p γ‖ ^ 2 / (2 * γ) : ℝ) : EReal) +
            ((‖pStar - p γ‖ ^ 2 / (2 * γ) : ℝ) : EReal) := by
          rw [norm_sub_rev (p γ) u, add_assoc]
      _ ≤ Φ pStar + ((‖u - pStar‖ ^ 2 / (2 * γ) : ℝ) : EReal) := hmin
  rw [Metric.tendsto_atTop]
  by_contra hnot
  push Not at hnot
  obtain ⟨δ, hδ, hfreq⟩ := hnot
  choose γ hγ_ge hγ_dist using fun n : ℕ ↦ hfreq (max ((n : ℝ) + 1) 1)
  have hγ_pos : ∀ n : ℕ, 0 < γ n := fun n ↦
    lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans (hγ_ge n))
  have hγ_lim : Tendsto γ atTop atTop :=
    tendsto_atTop_mono (fun n ↦ (le_max_left _ _).trans (hγ_ge n))
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hmem_ball : ∀ n : ℕ, p (γ n) ∈ Metric.closedBall u ‖u - pStar‖ := by
    intro n
    rw [Metric.mem_closedBall, dist_eq_norm]
    have ho := h_orth (hγ_pos n)
    nlinarith [norm_nonneg (p (γ n) - u), norm_nonneg (u - pStar), sq_nonneg ‖p (γ n) - pStar‖]
  have hcomp := TauCeti.isCompact_closure_toWeakSpace_of_isBounded
    TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace
    (Metric.isBounded_closedBall (x := u) (r := ‖u - pStar‖))
  obtain ⟨w, σ, hσ_mono, hw_lim⟩ :=
    TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp hmem_ball
  have hw_ball : w ∈ Metric.closedBall u ‖u - pStar‖ :=
    TauCeti.isWeakSeqClosed_iff.mp
      (Metric.isClosed_closedBall.isWeakSeqClosed_of_convex (convex_closedBall u ‖u - pStar‖))
      (fun n ↦ hmem_ball (σ n)) hw_lim
  have hw_lsc := TauCeti.isWeakSeqLowerSemicontinuous_iff.mp
    (hlsc.isWeakSeqLowerSemicontinuous_of_convex_epigraph hconv) hw_lim
  have hpStar_ne_bot : Φ pStar ≠ ⊥ := hΦ.ne_bot pStar
  have hpStar_ne_top : Φ pStar ≠ ⊤ := by
    obtain ⟨x₀, hx₀⟩ := hΦ.exists_ne_top
    exact ne_top_of_le_ne_top hx₀ (mem_argminSet_iff.mp hpStar_mem x₀)
  have hpen_lim : Tendsto (fun n : ℕ ↦ Φ pStar + ((‖u - pStar‖ ^ 2 / (2 * γ (σ n)) : ℝ) : EReal))
      atTop (𝓝 (Φ pStar)) := by
    have hzero : Tendsto (fun n : ℕ ↦ ‖u - pStar‖ ^ 2 / (2 * γ (σ n))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.Tendsto.const_mul_atTop two_pos (hγ_lim.comp hσ_mono.tendsto_atTop))
    have hreal : Tendsto (fun n : ℕ ↦ (Φ pStar).toReal + ‖u - pStar‖ ^ 2 / (2 * γ (σ n)))
        atTop (𝓝 (Φ pStar).toReal) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := (Φ pStar).toReal)).add hzero
    have hereal := continuous_coe_real_ereal.continuousAt.tendsto.comp hreal
    rw [EReal.coe_toReal hpStar_ne_top hpStar_ne_bot] at hereal
    refine hereal.congr fun n ↦ ?_
    dsimp only [Function.comp_apply]
    rw [EReal.coe_add, EReal.coe_toReal hpStar_ne_top hpStar_ne_bot]
  have hliminf_le : liminf (fun n : ℕ ↦ Φ (p (γ (σ n)))) atTop ≤ Φ pStar :=
    (Filter.liminf_le_liminf (Eventually.of_forall fun n ↦ h_val_le (hγ_pos (σ n)))).trans_eq
      hpen_lim.liminf_eq
  have hw_min : w ∈ argminSet Φ :=
    mem_argminSet_iff.mpr fun z ↦
      (hw_lsc.trans hliminf_le).trans (mem_argminSet_iff.mp hpStar_mem z)
  have hw_eq : w = pStar := by
    refine (NormedSpace.eq_chebyshevProj_iff_forall_dist_le
      (isChebyshev_argminSet hconv hlsc hne)).mpr ⟨hw_min, fun z hz ↦ ?_⟩
    have hw_dist : dist u w ≤ dist u pStar := by
      rw [Metric.mem_closedBall, dist_eq_norm] at hw_ball
      rw [dist_eq_norm, dist_eq_norm, norm_sub_rev u w]
      exact hw_ball
    exact hw_dist.trans
      (NormedSpace.dist_chebyshevProj_le (isChebyshev_argminSet hconv hlsc hne) u hz)
  have h_inner_zero : Tendsto (fun n : ℕ ↦ ⟪p (γ (σ n)) - pStar, u - pStar⟫) atTop (𝓝 0) := by
    have heval := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw_lim)
      (innerSL ℝ (u - pStar))
    simp only [innerSL_apply_apply, hw_eq] at heval
    have hsub_lim : Tendsto (fun n : ℕ ↦ ⟪u - pStar, p (γ (σ n))⟫ - ⟪u - pStar, pStar⟫)
        atTop (𝓝 0) := by
      simpa only [sub_self] using heval.sub (tendsto_const_nhds (x := ⟪u - pStar, pStar⟫))
    refine hsub_lim.congr fun n ↦ ?_
    rw [← inner_sub_right, real_inner_comm]
  have hnorm_zero : Tendsto (fun n : ℕ ↦ ‖p (γ (σ n)) - pStar‖ ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_inner_zero
      (fun n ↦ sq_nonneg _) (fun n ↦ h_inner_bound (hγ_pos (σ n)))
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hnorm_zero (δ ^ 2) (sq_pos_of_pos hδ)
  have hN_lt := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hN_lt
  have hN_ge : δ ≤ ‖p (γ (σ N)) - pStar‖ := by
    simpa only [dist_eq_norm, p, pStar] using hγ_dist (σ N)
  nlinarith [sq_nonneg ‖p (γ (σ N)) - pStar‖]

/-- Lemma `A_0` (`\eqref{T_0}` and `\eqref{T_1}`): under `λ(t) ε(t) → 0` with `λ(t), ε(t) > 0`
and `ε(t) → 0`, the Tikhonov minimizer trajectory `x_{ε(t),λ(t)}` satisfies
`‖x_{ε(t),λ(t)}‖ ≤ ‖x^*‖` for all `t ≥ t₀` and `‖x_{ε(t),λ(t)} - x^*‖ → 0` as `t → +∞`. -/
theorem tikhonovMinimizer_norm_le_and_tendsto {Φ : H → EReal} (hΦ : TauCeti.IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    (hne : (argminSet Φ).Nonempty) {t₀ : ℝ} {lam eps : ℝ → ℝ}
    (hlam_pos : ∀ t ≥ t₀, 0 < lam t) (heps_pos : ∀ t ≥ t₀, 0 < eps t)
    (heps_lim : Tendsto eps atTop (𝓝 0)) (hA0 : condA0 lam eps) :
    (∀ t ≥ t₀, ‖tikhonovMinimizer Φ (lam t) (eps t)‖ ≤ ‖minNormMinimizer hconv hlsc hne‖) ∧
      Tendsto (fun t ↦ ‖tikhonovMinimizer Φ (lam t) (eps t) - minNormMinimizer hconv hlsc hne‖)
        atTop (𝓝 0) := by
  refine ⟨fun t ht ↦ norm_tikhonovMinimizer_le hΦ hconv hlsc hne (hlam_pos t ht) (heps_pos t ht),
    ?_⟩
  set xStar := minNormMinimizer hconv hlsc hne
  have hprox_lim := tendsto_proximalMap_atTop hΦ hconv hlsc hne (0 : H)
  change Tendsto (fun γ : ℝ ↦ TauCeti.proximalMap Φ γ.toNNReal 0) atTop (𝓝 xStar) at hprox_lim
  have hγ_lim : Tendsto (fun t ↦ lam t + 1 / eps t) atTop atTop := by
    have hinv_lim : Tendsto (fun t ↦ 1 / eps t) atTop atTop := by
      have hev_pos : ∀ᶠ t in atTop, 0 < eps t :=
        (eventually_ge_atTop t₀).mono fun t ht ↦ heps_pos t ht
      have h_nhds : Tendsto eps atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within eps heps_lim hev_pos
      exact (tendsto_inv_nhdsGT_zero.comp h_nhds).congr fun t ↦ (one_div (eps t)).symm
    refine Filter.tendsto_atTop_mono' atTop ?_ hinv_lim
    exact (eventually_ge_atTop t₀).mono fun t ht ↦ le_add_of_nonneg_left (hlam_pos t ht).le
  have hp_comp : Tendsto (fun t ↦ TauCeti.proximalMap Φ (lam t + 1 / eps t).toNNReal 0)
      atTop (𝓝 xStar) := hprox_lim.comp hγ_lim
  have hc_lim : Tendsto (fun t ↦ (1 : ℝ) / (lam t * eps t + 1)) atTop (𝓝 1) := by
    have hden : Tendsto (fun t ↦ lam t * eps t + 1) atTop (𝓝 1) := by
      simpa only [zero_add] using (condA0_iff.mp hA0).add tendsto_const_nhds
    have hdiv := (tendsto_const_nhds (x := (1 : ℝ))).div hden one_ne_zero
    rw [div_one] at hdiv
    exact hdiv
  have htk_lim : Tendsto (fun t ↦ tikhonovMinimizer Φ (lam t) (eps t)) atTop (𝓝 xStar) := by
    have hev_eq : ∀ᶠ t in atTop,
        tikhonovMinimizer Φ (lam t) (eps t) =
          (1 / (lam t * eps t + 1)) • TauCeti.proximalMap Φ (lam t + 1 / eps t).toNNReal 0 :=
      (eventually_ge_atTop t₀).mono fun t ht ↦
        tikhonovMinimizer_eq_proximalMap_sum hΦ hconv hlsc (hlam_pos t ht) (heps_pos t ht)
    simpa only [one_smul] using (hc_lim.smul hp_comp).congr' (EventuallyEq.symm hev_eq)
  exact tendsto_iff_norm_sub_tendsto_zero.mp htk_lim

/-- Strong convergence `x_{ε(t),λ(t)} → x^*` in `H` under the hypotheses of Lemma `A_0`. -/
theorem tendsto_tikhonovMinimizer {Φ : H → EReal} (hΦ : TauCeti.IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    (hne : (argminSet Φ).Nonempty) {t₀ : ℝ} {lam eps : ℝ → ℝ}
    (hlam_pos : ∀ t ≥ t₀, 0 < lam t) (heps_pos : ∀ t ≥ t₀, 0 < eps t)
    (heps_lim : Tendsto eps atTop (𝓝 0)) (hA0 : condA0 lam eps) :
    Tendsto (fun t ↦ tikhonovMinimizer Φ (lam t) (eps t)) atTop
      (𝓝 (minNormMinimizer hconv hlsc hne)) :=
  tendsto_iff_norm_sub_tendsto_zero.mpr
    (tikhonovMinimizer_norm_le_and_tendsto hΦ hconv hlsc hne hlam_pos heps_pos heps_lim hA0).2

end Tikhonov

end Papers.arxiv_2207_12023
