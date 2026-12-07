module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Shi, Haichuan Ding, Shaodan Ma,
   Kam-Weng Tam, Su Pan, "Inverse Moment Matching Based Analysis of Cooperative HARQ-IR over
   Time-Correlated Nakagami Fading Channels", arXiv:2209.10946 (v2),
   https://arxiv.org/abs/2209.10946. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_10946.ChannelModel

import Mathlib.Analysis.Complex.Exponential
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Moments and MGF Divergence for Products of Shifted SNRs

Proves finiteness of all positive integer moments and nonexistence of positive-argument
moment-generating functions (MGFs) for products of correlated shifted signal-to-noise ratios
across multiple HARQ-IR rounds (`arXiv:2209.10946v2`).

## Main declarations

* `Papers.«arxiv-2209.10946».integrable_pow_shiftedSNRProd`,
  `Papers.«arxiv-2209.10946».rawMoment`, `Papers.«arxiv-2209.10946».rawMoment_ge`: existence and
  Gamma-ratio lower bounds for positive integer raw moments.
* `Papers.«arxiv-2209.10946».mgfLowerTerm`, `Papers.«arxiv-2209.10946».mgfLowerTerm_succ_div`,
  `Papers.«arxiv-2209.10946».tendsto_mgfLowerTerm_ratio_atTop`: ratio divergence of series terms.
* `Papers.«arxiv-2209.10946».not_summable_rawMoment_series`,
  `Papers.«arxiv-2209.10946».not_integrable_exp_mul_shiftedSNRProd`,
  `Papers.«arxiv-2209.10946».integrable_exp_mul_shiftedSNRProd_of_nonpos`,
  `Papers.«arxiv-2209.10946».not_integrable_exp_mul_relayShiftedSNRProd`,
  `Papers.«arxiv-2209.10946».not_integrable_exp_mul_coopShiftedSNRProd`: divergence of MGFs for
  $s > 0$ when $K > 1$ (and finiteness for $s \le 0$).

## Source correspondence

* `TVT_round2.tex` (`arXiv:2209.10946v2`):
  - Appendix A (`\label{app:proof_resu_1}`), `\label{eqn:mome_ge_fun}`–`\label{eqn:inftu_conv_ser}`:
    `integrable_pow_shiftedSNRProd`, `rawMoment`, `rawMoment_eq_mixture_integral`, `rawMoment_ge`,
    `mgfLowerTerm`, `mgfLowerTerm_succ_div`, `tendsto_mgfLowerTerm_ratio_atTop`,
    `not_summable_rawMoment_series`, `not_integrable_exp_mul_shiftedSNRProd`,
    `not_integrable_exp_mul_relayShiftedSNRProd`, `not_integrable_exp_mul_coopShiftedSNRProd`.

## Formalization notes

* In Appendix A (`\label{eqn:series_conve}` and line 758 of `TVT_round2.tex`, `arXiv:2209.10946v2`),
  $\beta_n s^n / n! \ge a_n$ holds for $0 \le s$ (`mgfLowerTerm_le`), ratio divergence and MGF
  non-integrability hold for $0 < s$ when $1 < K$ (`not_integrable_exp_mul_shiftedSNRProd`), the
  formal power series diverges for $s \ne 0$ (`not_summable_rawMoment_series`), whereas for
  $s \le 0$ the expectation is finite (`integrable_exp_mul_shiftedSNRProd_of_nonpos`).
-/

public section
noncomputable section
namespace Papers.arxiv_2209_10946

open Filter Function MeasureTheory ProbabilityTheory Real
open scoped ENNReal BigOperators Topology

private def finFilterLt (M K : ℕ) : Finset (Fin M) :=
  Finset.univ.filter fun l : Fin M ↦ (l : ℕ) < K
private def finFilterIco (M r K : ℕ) : Finset (Fin M) :=
  Finset.univ.filter fun l : Fin M ↦ r ≤ (l : ℕ) ∧ (l : ℕ) < K
private lemma one_sub_sq_pos_of_abs_lt_one {lam : ℝ} (hlam : |lam| < 1) : 0 < 1 - lam ^ 2 := by
  nlinarith [sq_abs lam, abs_nonneg lam]
private lemma prod_le_prod_of_subset_real {ι : Type*} {s₁ s₂ : Finset ι}
    (hsub : s₁ ⊆ s₂) {f : ι → ℝ} (hf : ∀ i ∈ s₂, 1 ≤ f i) :
    ∏ i ∈ s₁, f i ≤ ∏ i ∈ s₂, f i :=
  Finset.prod_le_prod_of_subset_of_one_le₀ hsub (fun i hi ↦ zero_le_one.trans (hf i (hsub hi)))
    fun i hi _ ↦ hf i hi
private lemma coopShiftedSNRProd_pos {M : ℕ} (K r : ℕ) {γ₁ γ₂ : Fin M → ℝ}
    (h₁ : ∀ l, 0 < γ₁ l) (h₂ : ∀ l, 0 < γ₂ l) : 0 < coopShiftedSNRProd K r γ₁ γ₂ :=
  mul_pos (Finset.prod_pos fun l _ ↦ by linarith [h₁ l])
    (Finset.prod_pos fun l _ ↦ by linarith [h₂ l])
private lemma ae_pos_prod_bealieuGamma {M : ℕ} (m : ℝ) (Ω₁ lam₁ Ω₂ lam₂ : Fin M → ℝ) :
    ∀ᵐ p ∂((bealieuGammaMeasure m Ω₁ lam₁).prod (bealieuGammaMeasure m Ω₂ lam₂)),
      (∀ l, 0 < p.1 l) ∧ (∀ l, 0 < p.2 l) := by
  rw [ae_iff]; refine measure_mono_null (t := ({γ | ¬ ∀ l, 0 < γ l} ×ˢ Set.univ) ∪
      (Set.univ ×ˢ {γ | ¬ ∀ l, 0 < γ l})) (fun p hp ↦ (not_and_or.mp hp).imp (⟨·, trivial⟩)
        (⟨trivial, ·⟩)) (measure_union_null ?_ ?_)
  · rw [Measure.prod_prod, ae_iff.mp (bealieuGammaMeasure_ae_pos m Ω₁ lam₁), zero_mul]
  · rw [Measure.prod_prod, ae_iff.mp (bealieuGammaMeasure_ae_pos m Ω₂ lam₂), mul_zero]

private lemma integrable_pow_add_of_nonneg {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hfm : AEStronglyMeasurable f μ) (hgm : AEStronglyMeasurable g μ)
    (hf0 : ∀ᵐ ω ∂μ, 0 ≤ f ω) (hg0 : ∀ᵐ ω ∂μ, 0 ≤ g ω)
    (hf : ∀ n : ℕ, Integrable (fun ω ↦ f ω ^ n) μ)
    (hg : ∀ n : ℕ, Integrable (fun ω ↦ g ω ^ n) μ) (n : ℕ) :
    Integrable (fun ω ↦ (f ω + g ω) ^ n) μ := by
  refine Integrable.mono' (((hf n).add (hg n)).const_mul ((2 : ℝ) ^ n)) ((hfm.add hgm).pow n) ?_
  filter_upwards [hf0, hg0] with ω h1 h2
  rw [Real.norm_of_nonneg (pow_nonneg (add_nonneg h1 h2) n)]
  refine (pow_le_pow_left₀ (by positivity) (show f ω + g ω ≤ 2 * max (f ω) (g ω) by
    linarith [le_max_left (f ω) (g ω), le_max_right (f ω) (g ω)]) n).trans ?_
  rw [mul_pow]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rcases le_total (f ω) (g ω) with h | h <;> [rw [max_eq_right h]; rw [max_eq_left h]]
  · exact le_add_of_nonneg_of_le (pow_nonneg h1 n) le_rfl
  · exact le_add_of_le_of_nonneg le_rfl (pow_nonneg h2 n)
private lemma integrable_pow_sum_eval_bealieuGamma {M : ℕ} {m : ℝ} {Ω lam : Fin M → ℝ}
    (hm : 0 < m) (hΩ : ∀ l, 0 < Ω l) (hlam : ∀ l, |lam l| < 1) (s : Finset (Fin M)) (n : ℕ) :
    Integrable (fun γ : Fin M → ℝ ↦ (1 + ∑ l ∈ s, γ l) ^ n) (bealieuGammaMeasure m Ω lam) := by
  have _ := isProbabilityMeasure_bealieuGammaMeasure hm hΩ hlam
  induction s using Finset.cons_induction generalizing n with
  | empty => simp only [Finset.sum_empty, add_zero, one_pow]; exact integrable_const 1
  | cons a s has ih =>
      rw [show (fun γ : Fin M → ℝ ↦ (1 + ∑ l ∈ Finset.cons a s has, γ l) ^ n) =
        fun γ ↦ ((1 + ∑ l ∈ s, γ l) + γ a) ^ n by ext γ; rw [Finset.sum_cons]; ring]
      exact integrable_pow_add_of_nonneg (measurable_const.add (Finset.measurable_sum s fun l _ ↦
        measurable_pi_apply l)).aestronglyMeasurable (measurable_pi_apply a).aestronglyMeasurable
        ((bealieuGammaMeasure_ae_pos m Ω lam).mono fun _ hp ↦ add_nonneg zero_le_one
          (Finset.sum_nonneg fun l _ ↦ (hp l).le))
        ((bealieuGammaMeasure_ae_pos m Ω lam).mono fun _ hp ↦ (hp a).le) ih
        (fun k ↦ (HasLaw.mk (measurable_pi_apply a).aemeasurable
          (bealieuGammaMeasure_map_eval hm hΩ hlam a)).integrable_comp
          (TauCeti.Probability.integrable_pow_gammaMeasure hm (div_pos hm (hΩ a)) k)) n
/-- All positive integer moments of `shiftedSNRProd K` are finite under `bealieuGammaMeasure`. -/
theorem integrable_pow_shiftedSNRProd {M : ℕ} {m : ℝ} {Ω lam : Fin M → ℝ}
    (hm : 0 < m) (hΩ : ∀ l, 0 < Ω l) (hlam : ∀ l, |lam l| < 1) (K n : ℕ) :
    Integrable (fun γ : Fin M → ℝ ↦ (shiftedSNRProd K γ) ^ n) (bealieuGammaMeasure m Ω lam) := by
  refine Integrable.mono' (integrable_pow_sum_eval_bealieuGamma hm hΩ hlam Finset.univ (M * n))
    ((measurable_shiftedSNRProd K).pow_const n).aestronglyMeasurable ?_
  filter_upwards [bealieuGammaMeasure_ae_pos m Ω lam] with γ hpos
  have hnn : 0 ≤ shiftedSNRProd K γ := Finset.prod_nonneg fun l _ ↦ by linarith [hpos l]
  rw [Real.norm_of_nonneg (pow_nonneg hnn n), pow_mul, shiftedSNRProd_def]
  exact pow_le_pow_left₀ hnn ((Finset.prod_le_prod₀ (fun l _ ↦ by linarith [hpos l]) fun l _ ↦
    add_le_add_right (Finset.single_le_sum (fun j _ ↦ (hpos j).le) (Finset.mem_univ l)) 1).trans
      ((Finset.prod_const _).trans_le (pow_le_pow_right₀ (le_add_of_nonneg_right
        (Finset.sum_nonneg fun j _ ↦ (hpos j).le)) ((Finset.card_le_univ _).trans_eq
          (Fintype.card_fin M))))) n
/-- All positive integer moments of `relayShiftedSNRProd r` are finite. -/
theorem integrable_pow_relayShiftedSNRProd {M : ℕ} {m : ℝ} {Ω_SR lam_SR : Fin M → ℝ}
    (hm : 0 < m) (hΩ : ∀ l, 0 < Ω_SR l) (hlam : ∀ l, |lam_SR l| < 1) (r n : ℕ) :
    Integrable (fun γ : Fin M → ℝ ↦ (relayShiftedSNRProd r γ) ^ n)
      (bealieuGammaMeasure m Ω_SR lam_SR) := by
  have _ := isProbabilityMeasure_bealieuGammaMeasure hm hΩ hlam
  cases r with
  | zero => simp only [relayShiftedSNRProd_zero]; exact integrable_const _
  | succ k =>
      simp only [relayShiftedSNRProd_succ]; exact integrable_pow_shiftedSNRProd hm hΩ hlam _ n
/-- All positive integer moments of `coopShiftedSNRProd K r` are finite under product measure. -/
theorem integrable_pow_coopShiftedSNRProd {M : ℕ} {m : ℝ} {Ω_SD lam_SD Ω_RD lam_RD : Fin M → ℝ}
    (hm : 0 < m) (hΩ_SD : ∀ l, 0 < Ω_SD l) (hlam_SD : ∀ l, |lam_SD l| < 1)
    (hΩ_RD : ∀ l, 0 < Ω_RD l) (hlam_RD : ∀ l, |lam_RD l| < 1) (K r n : ℕ) :
    Integrable (fun p : (Fin M → ℝ) × (Fin M → ℝ) ↦ (coopShiftedSNRProd K r p.1 p.2) ^ n)
      ((bealieuGammaMeasure m Ω_SD lam_SD).prod (bealieuGammaMeasure m Ω_RD lam_RD)) := by
  let g : (Fin M → ℝ) → ℝ := fun γ ↦ (∏ l ∈ finFilterIco M r K, (1 + γ l)) ^ n
  have hfm : Measurable (fun γ : Fin M → ℝ ↦ shiftedSNRProd r γ ^ n) :=
    (measurable_shiftedSNRProd (M := M) r).pow_const n
  have hgm : Measurable g := (Finset.measurable_prod (finFilterIco M r K) fun l _ ↦
    measurable_const.add (measurable_pi_apply (X := fun _ : Fin M ↦ ℝ) l)).pow_const n
  have hg : Integrable g (bealieuGammaMeasure m Ω_RD lam_RD) := by
    refine Integrable.mono' (integrable_pow_shiftedSNRProd hm hΩ_RD hlam_RD K n)
      hgm.aestronglyMeasurable ((bealieuGammaMeasure_ae_pos m Ω_RD lam_RD).mono fun γ hpos ↦ ?_)
    have hnn : 0 ≤ ∏ l ∈ finFilterIco M r K, (1 + γ l) :=
      Finset.prod_nonneg fun l _ ↦ by linarith [hpos l]
    rw [Real.norm_of_nonneg (pow_nonneg hnn n), shiftedSNRProd_def]
    exact pow_le_pow_left₀ hnn (prod_le_prod_of_subset_real (fun l hl ↦ by
      simp only [finFilterIco, Finset.mem_filter] at hl ⊢; exact ⟨hl.1, hl.2.2⟩)
      fun l _ ↦ by linarith [hpos l]) n
  rw [show (fun p : (Fin M → ℝ) × (Fin M → ℝ) ↦ (coopShiftedSNRProd K r p.1 p.2) ^ n) =
      fun p ↦ shiftedSNRProd r p.1 ^ n * g p.2 by ext p; exact mul_pow _ _ _]
  refine ⟨((hfm.comp measurable_fst).mul (hgm.comp measurable_snd)).aestronglyMeasurable, ?_⟩
  change ∫⁻ p : (Fin M → ℝ) × (Fin M → ℝ), ‖shiftedSNRProd r p.1 ^ n * g p.2‖ₑ ∂_ < ⊤
  simp_rw [eNorm_mul]; rw [lintegral_prod_mul hfm.eNorm.aemeasurable hgm.eNorm.aemeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm (integrable_pow_shiftedSNRProd hm hΩ_SD hlam_SD r n),
    ← ofReal_integral_norm_eq_lintegral_eNorm hg,
    ← ENNReal.ofReal_mul (integral_nonneg fun _ ↦ norm_nonneg _)]; exact ENNReal.ofReal_lt_top
/-- The `n`-th order raw moment `β_n = E[(Y_K^D)^n]` of `shiftedSNRProd K`. -/
def rawMoment {M : ℕ} (m : ℝ) (Ω lam : Fin M → ℝ) (K n : ℕ) : ℝ :=
  ∫ γ, (shiftedSNRProd K γ) ^ n ∂bealieuGammaMeasure m Ω lam
/-- Unfolding formula for `rawMoment`. -/
theorem rawMoment_def {M : ℕ} (m : ℝ) (Ω lam : Fin M → ℝ) (K n : ℕ) :
    rawMoment m Ω lam K n = ∫ γ, (shiftedSNRProd K γ) ^ n ∂bealieuGammaMeasure m Ω lam := (rfl)
/-- `rawMoment` is nonnegative everywhere. -/
theorem rawMoment_nonneg {M : ℕ} (m : ℝ) (Ω lam : Fin M → ℝ) (K n : ℕ) :
    0 ≤ rawMoment m Ω lam K n :=
  integral_nonneg_of_ae ((bealieuGammaMeasure_ae_pos m Ω lam).mono fun _ hp ↦
    pow_nonneg (Finset.prod_nonneg fun l _ ↦ by linarith [hp l]) n)
@[simp] theorem rawMoment_zero {M : ℕ} {m : ℝ} {Ω lam : Fin M → ℝ}
    (hm : 0 < m) (hΩ : ∀ l, 0 < Ω l) (hlam : ∀ l, |lam l| < 1) (K : ℕ) :
    rawMoment m Ω lam K 0 = 1 := by
  have _ := isProbabilityMeasure_bealieuGammaMeasure hm hΩ hlam; rw [rawMoment_def]; simp
private lemma filter_lt_eq_map_castLE {M K : ℕ} (hKM : K ≤ M) :
    Finset.univ.filter (fun l : Fin M ↦ (l : ℕ) < K) = Finset.univ.map (Fin.castLEEmb hKM) := by
  ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
    Fin.castLEEmb_apply]; exact ⟨fun h ↦ ⟨⟨l.1, h⟩, Fin.ext rfl⟩, fun ⟨i, hi⟩ ↦ hi ▸ i.2⟩
/-- Hierarchical latent-mixture factorization of `rawMoment m Ω lam K n` for `K ≤ M`. -/
theorem rawMoment_eq_mixture_integral {M : ℕ} {m : ℝ} {Ω lam : Fin M → ℝ} {K : ℕ} (hKM : K ≤ M)
    (hm : 0 < m) (hΩ : ∀ l, 0 < Ω l) (hlam : ∀ l, |lam l| < 1) (n : ℕ) :
    rawMoment m Ω lam K n = ∫ t : ℝ, (∏ i : Fin K, ∫ x : ℝ, (1 + x) ^ n
      ∂bealieuGammaMixMeasure m (Ω (Fin.castLE hKM i)) (lam (Fin.castLE hKM i)) t)
      ∂gammaMeasure m 1 := by
  let Ω' : Fin K → ℝ := fun i ↦ Ω (Fin.castLE hKM i)
  let lam' : Fin K → ℝ := fun i ↦ lam (Fin.castLE hKM i)
  have hintK := integrable_pow_shiftedSNRProd hm (fun _ ↦ hΩ _) (fun _ ↦ hlam _) K n (Ω := Ω')
    (lam := lam')
  rw [rawMoment_def, show (fun γ : Fin M → ℝ ↦ (shiftedSNRProd K γ) ^ n) =
      (fun u : Fin K → ℝ ↦ (shiftedSNRProd K u) ^ n) ∘ (fun γ i ↦ γ (Fin.castLE hKM i)) by
      ext γ; simp [shiftedSNRProd_def, filter_lt_eq_map_castLE hKM],
    HasLaw.integral_comp ⟨(measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _).aemeasurable,
      bealieuGammaMeasure_map_castLE hKM hm hΩ hlam⟩ hintK.aestronglyMeasurable,
    bealieuGammaMeasure_eq_bind hm (fun _ ↦ hΩ _) (fun _ ↦ hlam _),
    Measure.integral_bind (measurable_pi_bealieuGammaMixMeasure m Ω' lam').aemeasurable
      (by rwa [bealieuGammaMeasure_eq_bind hm (fun _ ↦ hΩ _) (fun _ ↦ hlam _)] at hintK)]
  refine integral_congr_ae ((TauCeti.Probability.ae_pos_gammaMeasure m 1).mono fun t _ ↦ ?_)
  simp_rw [show ∀ u : Fin K → ℝ, (shiftedSNRProd K u) ^ n = ∏ i : Fin K, (1 + u i) ^ n from
    fun u ↦ by simp [shiftedSNRProd_def, Finset.prod_pow]]
  exact integral_fintype_prod_eq_prod fun i x ↦ (1 + x) ^ n
private lemma ascPochhammer_eval_pos {m : ℝ} (hm : 0 < m) :
    ∀ k : ℕ, 0 < (ascPochhammer ℝ k).eval m
  | 0 => by simp
  | j + 1 => by
      rw [ascPochhammer_succ_eval]; exact mul_pos (ascPochhammer_eval_pos hm j) (by positivity)
private lemma integral_one_add_pow_bealieuGammaMixMeasure_ge {m Ω₀ lam₀ t : ℝ}
    (hm : 0 < m) (hΩ₀ : 0 < Ω₀) (hlam₀ : |lam₀| < 1) (ht : 0 ≤ t) (n : ℕ) :
    Real.exp (-(lam₀ ^ 2 / (1 - lam₀ ^ 2) * t)) *
        (Real.Gamma (m + n) / Real.Gamma m) * (Ω₀ * (1 - lam₀ ^ 2) / m) ^ n ≤
      ∫ x : ℝ, (1 + x) ^ n ∂bealieuGammaMixMeasure m Ω₀ lam₀ t := by
  have h1 := one_sub_sq_pos_of_abs_lt_one hlam₀
  set a := Ω₀ * (1 - lam₀ ^ 2) / m; set r₀ := m / (Ω₀ * (1 - lam₀ ^ 2))
  have ha : 0 < a := div_pos (mul_pos hΩ₀ h1) hm; have hr₀ : 0 < r₀ := div_pos hm (mul_pos hΩ₀ h1)
  have _ := isProbabilityMeasure_bealieuGammaMixMeasure hm hΩ₀ hlam₀ ht
  have hint_vol : Integrable (fun x : ℝ ↦ bealieuGammaMixPDFReal m Ω₀ lam₀ t x * (1 + x) ^ n)
      volume := by
    have h1x := integrable_pow_add_of_nonneg measurable_const.aestronglyMeasurable
      measurable_id.aestronglyMeasurable (.of_forall fun _ ↦ zero_le_one)
      ((ae_pos_bealieuGammaMixMeasure m Ω₀ lam₀ t).mono fun _ hx ↦ hx.le)
      (fun _ ↦ integrable_const _) (integrable_pow_bealieuGammaMixMeasure hm hΩ₀ hlam₀ ht) n
    rwa [bealieuGammaMixMeasure_def, TauCeti.Probability.integrable_withDensity_ofReal_iff
      (measurable_bealieuGammaMixPDFReal m Ω₀ lam₀ t).aemeasurable
      (.of_forall (bealieuGammaMixPDFReal_nonneg m Ω₀ lam₀ t))] at h1x
  have hint_gam : Integrable (fun x : ℝ ↦ gammaPDFReal m r₀ x * x ^ n) volume := by
    simpa only [smul_eq_mul] using (TauCeti.Probability.integrable_gammaMeasure_iff hm hr₀).mp
      (TauCeti.Probability.integrable_pow_gammaMeasure hm hr₀ n)
  rw [bealieuGammaMixMeasure_def, TauCeti.Probability.integral_withDensity_ofReal
    (measurable_bealieuGammaMixPDFReal m Ω₀ lam₀ t).aemeasurable
    (.of_forall (bealieuGammaMixPDFReal_nonneg m Ω₀ lam₀ t))]
  simp only [smul_eq_mul]; refine le_trans (b := ∫ x, Real.exp (-(lam₀ ^ 2 / (1 - lam₀ ^ 2) * t)) *
      (gammaPDFReal m r₀ x * x ^ n)) ?_ (integral_mono_ae (hint_gam.const_mul _) hint_vol ?_)
  · rw [integral_const_mul, ← smul_eq_mul]
    change _ ≤ Real.exp (-(lam₀ ^ 2 / (1 - lam₀ ^ 2) * t)) * ∫ x, gammaPDFReal m r₀ x • x ^ n
    rw [← TauCeti.Probability.integral_gammaMeasure_eq hm hr₀ (fun x : ℝ ↦ x ^ n),
      TauCeti.Probability.integral_pow_gammaMeasure hm hr₀ n, smul_eq_mul, div_mul_eq_div_div,
      div_eq_mul_inv _ (r₀ ^ n), ← inv_pow, show r₀⁻¹ = a by simp [a, r₀], mul_assoc]
  · filter_upwards [(volume : Measure ℝ).ae_ne 0] with x hx0
    rcases lt_or_gt_of_ne hx0 with hneg | hx
    · simp [bealieuGammaMixPDFReal_of_neg hneg, show gammaPDFReal m r₀ x = 0 by
        simp [gammaPDFReal, not_le.mpr hneg]]
    · have hsum := Complex.hasSum_hypergeometric0F1_ofReal (fun _ ↦ by positivity)
        (x * lam₀ ^ 2 * t / (a * (1 - lam₀ ^ 2)))
      have h0F1 : 1 ≤ (Complex.hypergeometric0F1 (m : ℂ)
          ((x * lam₀ ^ 2 * t / (a * (1 - lam₀ ^ 2)) : ℝ) : ℂ)).re := by
        rw [← hsum.tsum_eq]; simpa using hsum.summable.le_tsum 0 fun k _ ↦ by
          have := ascPochhammer_eval_pos hm k; positivity
      have hpdf : Real.exp (-(lam₀ ^ 2 / (1 - lam₀ ^ 2) * t)) * gammaPDFReal m r₀ x ≤
          bealieuGammaMixPDFReal m Ω₀ lam₀ t x := by
        rw [bealieuGammaMixPDFReal_of_pos hm hΩ₀ hlam₀ ht hx.le,
          TauCeti.Probability.gammaPDFReal_of_nonneg hx.le]; dsimp only
        have := Real.Gamma_pos_of_pos hm
        refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_left h0F1 (by positivity))
        rw [show r₀ = a⁻¹ by simp [a, r₀], Real.inv_rpow ha.le,
          show a = Ω₀ * (1 - lam₀ ^ 2) / m from rfl]; field_simp [ha.ne', h1.ne']
      exact (le_of_eq (by ring)).trans (mul_le_mul hpdf (pow_le_pow_left₀ hx.le (by linarith) n)
        (pow_nonneg hx.le n) (bealieuGammaMixPDFReal_nonneg _ _ _ _ _))
/-- Lower bound on the `n`-th order raw moment `rawMoment m Ω lam K n` (`K ≤ M`). -/
theorem rawMoment_ge {M : ℕ} {m : ℝ} {Ω lam : Fin M → ℝ} {K : ℕ} (hKM : K ≤ M)
    (hm : 0 < m) (hΩ : ∀ l, 0 < Ω l) (hlam : ∀ l, |lam l| < 1) (n : ℕ) :
    (1 + ∑ l ∈ Finset.univ.filter (fun l : Fin M ↦ (l : ℕ) < K),
        lam l ^ 2 / (1 - lam l ^ 2)) ^ (-m) * (Real.Gamma (m + n) / Real.Gamma m) ^ K *
      (∏ l ∈ Finset.univ.filter (fun l : Fin M ↦ (l : ℕ) < K), Ω l * (1 - lam l ^ 2) / m) ^ n ≤
      rawMoment m Ω lam K n := by
  let Ω' : Fin K → ℝ := fun i ↦ Ω (Fin.castLE hKM i)
  let lam' : Fin K → ℝ := fun i ↦ lam (Fin.castLE hKM i)
  have hΩ' : ∀ i, 0 < Ω' i := fun _ ↦ hΩ _; have hlam' : ∀ i, |lam' i| < 1 := fun _ ↦ hlam _
  let α : ℝ := ∑ i : Fin K, lam' i ^ 2 / (1 - lam' i ^ 2)
  let C : ℝ := (Real.Gamma (m + n) / Real.Gamma m) ^ K *
    (∏ i : Fin K, Ω' i * (1 - lam' i ^ 2) / m) ^ n
  have hα_nn : 0 ≤ α := Finset.sum_nonneg fun i _ ↦
    div_nonneg (sq_nonneg _) (one_sub_sq_pos_of_abs_lt_one (hlam' i)).le
  rw [filter_lt_eq_map_castLE hKM, Finset.sum_map, Finset.prod_map,
    rawMoment_eq_mixture_integral hKM hm hΩ hlam n]
  have hintK := integrable_pow_shiftedSNRProd hm hΩ' hlam' K n
  rw [bealieuGammaMeasure_eq_bind hm hΩ' hlam'] at hintK
  have houter : Integrable (fun t : ℝ ↦ ∏ i : Fin K, ∫ x, (1 + x) ^ n ∂bealieuGammaMixMeasure
      m (Ω' i) (lam' i) t) (gammaMeasure m 1) := by
    refine ((Measure.integrable_bind_iff (measurable_pi_bealieuGammaMixMeasure m Ω' lam')
      ((measurable_shiftedSNRProd K).pow_const n).aestronglyMeasurable).mp hintK).2.congr ?_
    filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure m 1] with t ht
    have _ (i : Fin K) := isProbabilityMeasure_bealieuGammaMixMeasure hm (hΩ' i) (hlam' i) ht.le
    rw [← integral_fintype_prod_eq_prod fun i x ↦ (1 + x) ^ n]; refine integral_congr_ae ?_
    filter_upwards [ae_all_iff.mpr fun i ↦ ae_of_ae_map (measurable_pi_apply i).aemeasurable
      (by rw [Measure.pi_map_eval, Finset.prod_eq_one (fun _ _ ↦ measure_univ), one_smul]
          exact ae_pos_bealieuGammaMixMeasure _ _ _ _)] with u hu
    rw [shiftedSNRProd_def, Real.norm_of_nonneg (pow_nonneg (Finset.prod_nonneg fun i _ ↦
      by linarith [hu i]) n), show Finset.univ.filter
        (fun i : Fin K ↦ (i : ℕ) < K) = Finset.univ by ext i; simp, Finset.prod_pow]
  have hint_le : C * ∫ t, Real.exp (-α * t) ∂gammaMeasure m 1 ≤ ∫ t, ∏ i : Fin K,
      ∫ x, (1 + x) ^ n ∂bealieuGammaMixMeasure m (Ω' i) (lam' i) t ∂gammaMeasure m 1 := by
    rw [← integral_const_mul]; refine integral_mono_ae
      ((TauCeti.Probability.integrable_exp_mul_id_gammaMeasure hm one_pos
        (t := -α) (by linarith)).const_mul C) houter ?_
    filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure m 1] with t ht
    refine (?_ : C * Real.exp (-α * t) ≤ _).trans (Finset.prod_le_prod₀ (s := Finset.univ)
      (fun i _ ↦ mul_nonneg (mul_nonneg (Real.exp_pos _).le (div_pos
        (Real.Gamma_pos_of_pos (by positivity)) (Real.Gamma_pos_of_pos hm)).le)
        (pow_nonneg (div_pos (mul_pos (hΩ' i) (one_sub_sq_pos_of_abs_lt_one (hlam' i))) hm).le n))
      fun i _ ↦ integral_one_add_pow_bealieuGammaMixMeasure_ge hm (hΩ' i) (hlam' i) ht.le n)
    dsimp only [C]; rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_fin, ← Real.exp_sum, Finset.prod_pow, show ∑ i : Fin K,
        -(lam' i ^ 2 / (1 - lam' i ^ 2) * t) = -α * t by
        rw [Finset.sum_neg_distrib, ← Finset.sum_mul]; dsimp only [α]; ring]
    exact le_of_eq (by ring)
  have hmgf := TauCeti.Probability.mgf_id_gammaMeasure hm one_pos (t := -α) (by linarith)
  rw [mgf] at hmgf; simp only [id_eq, div_one, sub_neg_eq_add] at hmgf; rw [hmgf] at hint_le
  simp only [Fin.castLEEmb_apply]
  linarith [show (1 + α) ^ (-m) * (Real.Gamma (m + n) / Real.Gamma m) ^ K *
    (∏ i : Fin K, Ω' i * (1 - lam' i ^ 2) / m) ^ n = C * (1 + α) ^ (-m) by dsimp only [C]; ring]
private def snrMomentPrefactor {M : ℕ} (m : ℝ) (lam : Fin M → ℝ) (K : ℕ) : ℝ :=
  (1 + ∑ l ∈ finFilterLt M K, lam l ^ 2 / (1 - lam l ^ 2)) ^ (-m)
private lemma snrMomentPrefactor_pos {M : ℕ} (m : ℝ) {lam : Fin M → ℝ}
    (hlam : ∀ l, |lam l| < 1) (K : ℕ) : 0 < snrMomentPrefactor m lam K :=
  Real.rpow_pos_of_pos (add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun l _ ↦
    div_nonneg (sq_nonneg _) (one_sub_sq_pos_of_abs_lt_one (hlam l)).le)) (-m)
private def snrMomentBase {M : ℕ} (m : ℝ) (Ω lam : Fin M → ℝ) (K : ℕ) : ℝ :=
  ∏ l ∈ finFilterLt M K, Ω l * (1 - lam l ^ 2) / m
private lemma snrMomentBase_pos {M : ℕ} {m : ℝ} {Ω lam : Fin M → ℝ}
    (hm : 0 < m) (hΩ : ∀ l, 0 < Ω l) (hlam : ∀ l, |lam l| < 1) (K : ℕ) :
    0 < snrMomentBase m Ω lam K :=
  Finset.prod_pos fun l _ ↦ div_pos (mul_pos (hΩ l) (one_sub_sq_pos_of_abs_lt_one (hlam l))) hm
private lemma gamma_ratio_pow_mul_pow_div_factorial_succ_div {m c : ℝ} (hm : 0 < m) (hc : c ≠ 0)
    (K n : ℕ) : ((Real.Gamma (m + (n + 1 : ℕ)) / Real.Gamma m) ^ K * c ^ (n + 1) /
      ((n + 1).factorial : ℝ)) / ((Real.Gamma (m + n) / Real.Gamma m) ^ K * c ^ n /
      (n.factorial : ℝ)) = (m + n) ^ K / ((n : ℝ) + 1) * c := by
  have := (Real.Gamma_pos_of_pos hm).ne'
  have := (Real.Gamma_pos_of_pos (by positivity : 0 < m + n)).ne'
  have := (Nat.cast_ne_zero.mpr n.factorial_ne_zero : (n.factorial : ℝ) ≠ 0)
  rw [show Real.Gamma (m + (n + 1 : ℕ)) = (m + n) * Real.Gamma (m + n) by
      rw [Nat.cast_add, Nat.cast_one, ← add_assoc, Real.Gamma_add_one (by positivity)],
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ, mul_div_assoc,
    div_pow, mul_pow, div_pow]
  field_simp [pow_ne_zero K, pow_ne_zero n hc, (by positivity : (n : ℝ) + 1 ≠ 0)]
private lemma tendsto_pow_div_succ_mul_atTop {m c : ℝ} {K : ℕ}
    (hm : 0 < m) (hc : 0 < c) (hK : 1 < K) :
    Tendsto (fun n : ℕ ↦ (m + (n : ℝ)) ^ K / ((n : ℝ) + 1) * c) atTop atTop := by
  rw [tendsto_atTop_atTop]; intro B; refine ⟨max 1 (Nat.ceil (2 * max 0 B / c)), fun n hn ↦ ?_⟩
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (le_of_max_le_left hn)
  have hnB : 2 * max 0 B / c ≤ n := (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_of_max_le_right hn))
  have hmn : m + (n : ℝ) ≠ 0 := by positivity
  have hdiv : (n : ℝ) / 2 ≤ (m + (n : ℝ)) ^ K / ((n : ℝ) + 1) :=
    (show (n : ℝ) / 2 ≤ (m + n) / 2 by linarith).trans
      ((show (m + n) / 2 = (m + n) ^ 2 / (2 * (m + n)) by field_simp [hmn]).trans_le
        (div_le_div₀ (by positivity) (pow_le_pow_right₀ (by linarith) hK) (by positivity)
          (by linarith)))
  exact (le_max_right 0 B).trans ((le_of_eq (by field_simp [hc.ne'])).trans
    ((mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hnB two_pos.le) hc.le).trans
      (mul_le_mul_of_nonneg_right hdiv hc.le)))
private lemma tendsto_gamma_ratio_pow_mul_pow_div_factorial_atTop {m c : ℝ} {K : ℕ}
    (hm : 0 < m) (hc : 0 < c) (hK : 1 < K) : Tendsto (fun n : ℕ ↦
      (Real.Gamma (m + n) / Real.Gamma m) ^ K * c ^ n / (n.factorial : ℝ)) atTop atTop := by
  let u : ℕ → ℝ := fun n ↦ (Real.Gamma (m + n) / Real.Gamma m) ^ K * c ^ n / (n.factorial : ℝ)
  have hu (n : ℕ) : 0 < u n := by
    have := Real.Gamma_pos_of_pos hm; have := Real.Gamma_pos_of_pos (by positivity : 0 < m + n)
    have := Nat.factorial_pos n; positivity
  obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp (tendsto_pow_div_succ_mul_atTop hm hc hK) 2
  have hstep : ∀ k : ℕ, ((k : ℝ) + 1) * u N ≤ u (N + k) := fun k ↦ by
    induction k with
    | zero => simp
    | succ j ih =>
        have hrat : 2 ≤ u (N + j + 1) / u (N + j) := by
          simpa only [u, gamma_ratio_pow_mul_pow_div_factorial_succ_div hm hc.ne' K (N + j)] using
            hN (N + j) (Nat.le_add_right N j)
        rw [show N + (j + 1) = N + j + 1 by omega, Nat.cast_add, Nat.cast_one]
        nlinarith [hu N, (le_div_iff₀ (hu (N + j))).mp hrat]
  rw [tendsto_atTop_atTop]; intro B; refine ⟨N + Nat.ceil (max 0 (B / u N)), fun n hn ↦ ?_⟩
  have hceil := (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega : Nat.ceil (max 0 (B / u N)) ≤
    n - N))
  have hu_ge := hstep (n - N); rw [Nat.add_sub_of_le (by omega)] at hu_ge
  nlinarith [div_mul_cancel₀ B (hu N).ne', le_max_right (0 : ℝ) (B / u N), hu N]
/-- Explicit series lower-bound term `a_n` for `rawMoment m Ω lam K n * s ^ n / n!`. -/
def mgfLowerTerm {M : ℕ} (m : ℝ) (Ω lam : Fin M → ℝ) (K : ℕ) (s : ℝ) (n : ℕ) : ℝ :=
  (1 + ∑ l ∈ Finset.univ.filter (fun l : Fin M ↦ (l : ℕ) < K), lam l ^ 2 / (1 - lam l ^ 2)) ^ (-m) *
    ((Real.Gamma (m + n) / Real.Gamma m) ^ K / (n.factorial : ℝ)) *
    (s * ∏ l ∈ Finset.univ.filter (fun l : Fin M ↦ (l : ℕ) < K), Ω l * (1 - lam l ^ 2) / m) ^ n
/-- Unfolding formula for `mgfLowerTerm`. -/
theorem mgfLowerTerm_def {M : ℕ} (m : ℝ) (Ω lam : Fin M → ℝ) (K : ℕ) (s : ℝ) (n : ℕ) :
    mgfLowerTerm m Ω lam K s n = (1 + ∑ l ∈ Finset.univ.filter (fun l : Fin M ↦ (l : ℕ) < K),
        lam l ^ 2 / (1 - lam l ^ 2)) ^ (-m) *
      ((Real.Gamma (m + n) / Real.Gamma m) ^ K / (n.factorial : ℝ)) * (s * ∏ l ∈
        Finset.univ.filter (fun l : Fin M ↦ (l : ℕ) < K), Ω l * (1 - lam l ^ 2) / m) ^ n := (rfl)
@[simp, grind =] theorem mgfLowerTerm_zero {M : ℕ} {m : ℝ} (hm : 0 < m)
    (Ω lam : Fin M → ℝ) (K : ℕ) (s : ℝ) : mgfLowerTerm m Ω lam K s 0 =
      (1 + ∑ l ∈ Finset.univ.filter (fun l : Fin M ↦ (l : ℕ) < K),
        lam l ^ 2 / (1 - lam l ^ 2)) ^ (-m) := by
  rw [mgfLowerTerm_def]; simp [div_self (Real.Gamma_pos_of_pos hm).ne']
/-- Positivity of `mgfLowerTerm` when `0 < m`, parameters are valid, and `0 < s`. -/
theorem mgfLowerTerm_pos {M : ℕ} {m : ℝ} {Ω lam : Fin M → ℝ}
    (hm : 0 < m) (hΩ : ∀ l, 0 < Ω l) (hlam : ∀ l, |lam l| < 1)
    (K : ℕ) {s : ℝ} (hs : 0 < s) (n : ℕ) : 0 < mgfLowerTerm m Ω lam K s n := by
  change 0 < snrMomentPrefactor m lam K *
    ((Real.Gamma (m + n) / Real.Gamma m) ^ K / (n.factorial : ℝ)) *
    (s * snrMomentBase m Ω lam K) ^ n
  have := snrMomentPrefactor_pos m hlam K; have := snrMomentBase_pos hm hΩ hlam K
  have := Real.Gamma_pos_of_pos hm; have := Real.Gamma_pos_of_pos (by positivity : 0 < m + n)
  have := Nat.factorial_pos n; positivity
/-- Lower bound `mgfLowerTerm m Ω lam K s n ≤ rawMoment m Ω lam K n * s ^ n / n!`. -/
theorem mgfLowerTerm_le {M : ℕ} {m : ℝ} {Ω lam : Fin M → ℝ} {K : ℕ} (hKM : K ≤ M)
    (hm : 0 < m) (hΩ : ∀ l, 0 < Ω l) (hlam : ∀ l, |lam l| < 1) {s : ℝ} (hs : 0 ≤ s) (n : ℕ) :
    mgfLowerTerm m Ω lam K s n ≤ rawMoment m Ω lam K n * s ^ n / (n.factorial : ℝ) := by
  have hge := mul_le_mul_of_nonneg_right (rawMoment_ge hKM hm hΩ hlam n)
    (show 0 ≤ s ^ n / (n.factorial : ℝ) by positivity)
  simp only [← mul_div_assoc] at hge; refine le_trans ?_ hge
  rw [mgfLowerTerm_def, mul_pow]; exact le_of_eq (by ring)
/-- Exact consecutive-term ratio identity for `mgfLowerTerm`. -/
theorem mgfLowerTerm_succ_div {M : ℕ} {m : ℝ} {Ω lam : Fin M → ℝ}
    (hm : 0 < m) (hΩ : ∀ l, 0 < Ω l) (hlam : ∀ l, |lam l| < 1)
    (K : ℕ) {s : ℝ} (hs : s ≠ 0) (n : ℕ) :
    mgfLowerTerm m Ω lam K s (n + 1) / mgfLowerTerm m Ω lam K s n =
      (m + n) ^ K / ((n : ℝ) + 1) * (s * ∏ l ∈ Finset.univ.filter
        (fun l : Fin M ↦ (l : ℕ) < K), Ω l * (1 - lam l ^ 2) / m) := by
  have heq (k : ℕ) : mgfLowerTerm m Ω lam K s k = snrMomentPrefactor m lam K *
      ((Real.Gamma (m + k) / Real.Gamma m) ^ K * (s * snrMomentBase m Ω lam K) ^ k /
        (k.factorial : ℝ)) := by
    dsimp only [mgfLowerTerm, snrMomentPrefactor, snrMomentBase, finFilterLt]; ring
  rw [heq (n + 1), heq n, mul_div_mul_left _ _ (snrMomentPrefactor_pos m hlam K).ne']
  exact gamma_ratio_pow_mul_pow_div_factorial_succ_div hm
    (mul_ne_zero hs (snrMomentBase_pos hm hΩ hlam K).ne') K n
/-- For `1 < K` and `0 < s`, `mgfLowerTerm ... (n + 1) / mgfLowerTerm ... n → +∞`. -/
theorem tendsto_mgfLowerTerm_ratio_atTop {M : ℕ} {m : ℝ} {Ω lam : Fin M → ℝ}
    {K : ℕ} (hK : 1 < K) (hm : 0 < m) (hΩ : ∀ l, 0 < Ω l) (hlam : ∀ l, |lam l| < 1)
    {s : ℝ} (hs : 0 < s) : Tendsto (fun n : ℕ ↦
      mgfLowerTerm m Ω lam K s (n + 1) / mgfLowerTerm m Ω lam K s n) atTop atTop := by
  simp_rw [mgfLowerTerm_succ_div hm hΩ hlam K hs.ne']
  exact tendsto_pow_div_succ_mul_atTop hm (mul_pos hs (snrMomentBase_pos hm hΩ hlam K)) hK
/-- For `1 < K` and `0 < s`, `mgfLowerTerm m Ω lam K s n` diverges to `+∞` as `n → ∞`. -/
theorem tendsto_mgfLowerTerm_atTop {M : ℕ} {m : ℝ} {Ω lam : Fin M → ℝ}
    {K : ℕ} (hK : 1 < K) (hm : 0 < m) (hΩ : ∀ l, 0 < Ω l) (hlam : ∀ l, |lam l| < 1)
    {s : ℝ} (hs : 0 < s) : Tendsto (mgfLowerTerm m Ω lam K s) atTop atTop := by
  rw [show mgfLowerTerm m Ω lam K s = fun n : ℕ ↦
      ((Real.Gamma (m + n) / Real.Gamma m) ^ K * (s * snrMomentBase m Ω lam K) ^ n /
        (n.factorial : ℝ)) * snrMomentPrefactor m lam K by
    ext n; dsimp only [mgfLowerTerm, snrMomentPrefactor, snrMomentBase, finFilterLt]; ring]
  exact (tendsto_gamma_ratio_pow_mul_pow_div_factorial_atTop hm
    (mul_pos hs (snrMomentBase_pos hm hΩ hlam K)) hK).atTop_mul_const
    (snrMomentPrefactor_pos m hlam K)
/-- For `1 < K ≤ M` and `0 < s`, `rawMoment m Ω lam K n * s ^ n / n!` diverges to `+∞`. -/
theorem tendsto_rawMoment_term_atTop {M : ℕ} {m : ℝ} {Ω lam : Fin M → ℝ}
    {K : ℕ} (hK : 1 < K) (hKM : K ≤ M) (hm : 0 < m) (hΩ : ∀ l, 0 < Ω l)
    (hlam : ∀ l, |lam l| < 1) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun n : ℕ ↦ rawMoment m Ω lam K n * s ^ n / (n.factorial : ℝ)) atTop atTop :=
  tendsto_atTop_mono (mgfLowerTerm_le hKM hm hΩ hlam hs.le)
    (tendsto_mgfLowerTerm_atTop hK hm hΩ hlam hs)
/-- For `1 < K ≤ M` and `s ≠ 0`, the formal MGF power series of `shiftedSNRProd K` diverges. -/
theorem not_summable_rawMoment_series {M : ℕ} {m : ℝ} {Ω lam : Fin M → ℝ}
    {K : ℕ} (hK : 1 < K) (hKM : K ≤ M)
    (hm : 0 < m) (hΩ : ∀ l, 0 < Ω l) (hlam : ∀ l, |lam l| < 1) {s : ℝ} (hs : s ≠ 0) :
    ¬ Summable (fun n : ℕ ↦ rawMoment m Ω lam K n * s ^ n / (n.factorial : ℝ)) := fun hsum ↦ by
  have hzero := hsum.norm.tendsto_atTop_zero
  rw [show (fun n : ℕ ↦ ‖rawMoment m Ω lam K n * s ^ n / (n.factorial : ℝ)‖) =
      fun n : ℕ ↦ rawMoment m Ω lam K n * |s| ^ n / (n.factorial : ℝ) by
    ext n; rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (rawMoment_nonneg m Ω lam K n),
      abs_pow, show |(n.factorial : ℝ)| = n.factorial from abs_of_nonneg (Nat.cast_nonneg _)]]
    at hzero
  exact not_tendsto_nhds_of_tendsto_atTop
    (tendsto_rawMoment_term_atTop hK hKM hm hΩ hlam (abs_pos.mpr hs)) 0 hzero
private lemma not_integrable_exp_mul_of_tendsto {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {Y : α → ℝ} (hY0 : ∀ᵐ ω ∂μ, 0 ≤ Y ω) (hYi : ∀ n : ℕ, Integrable (fun ω ↦ Y ω ^ n) μ)
    {s : ℝ} (hs : 0 < s)
    (ht : Tendsto (fun n : ℕ ↦ (∫ ω, Y ω ^ n ∂μ) * s ^ n / (n.factorial : ℝ)) atTop atTop) :
    ¬ Integrable (fun ω ↦ Real.exp (s * Y ω)) μ := fun hInt ↦ by
  let I : ℝ := ∫ ω, Real.exp (s * Y ω) ∂μ
  have hle (n : ℕ) : (∫ ω, Y ω ^ n ∂μ) * s ^ n / (n.factorial : ℝ) ≤ I := by
    have hm_le := integral_mono_ae ((hYi n).mul_const (s ^ n / (n.factorial : ℝ))) hInt
      (hY0.mono fun ω hy ↦ (show Y ω ^ n * (s ^ n / (n.factorial : ℝ)) =
        (s * Y ω) ^ n / (n.factorial : ℝ) by rw [mul_pow]; ring).trans_le
        (Real.pow_div_factorial_le_exp _ (mul_nonneg hs.le hy) n))
    rwa [integral_mul_const, ← mul_div_assoc] at hm_le
  obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp ht (I + 1); linarith [hle N, hN N le_rfl]
/-- **Nonexistence of the MGF of `Y_K^D`**: `exp (s * shiftedSNRProd K γ)` is not integrable for
`1 < K ≤ M` and `0 < s`. -/
theorem not_integrable_exp_mul_shiftedSNRProd {M : ℕ} {m : ℝ} {Ω lam : Fin M → ℝ}
    {K : ℕ} (hK : 1 < K) (hKM : K ≤ M)
    (hm : 0 < m) (hΩ : ∀ l, 0 < Ω l) (hlam : ∀ l, |lam l| < 1) {s : ℝ} (hs : 0 < s) :
    ¬ Integrable (fun γ : Fin M → ℝ ↦ Real.exp (s * shiftedSNRProd K γ))
      (bealieuGammaMeasure m Ω lam) :=
  not_integrable_exp_mul_of_tendsto ((bealieuGammaMeasure_ae_pos m Ω lam).mono fun _ hp ↦
    Finset.prod_nonneg fun l _ ↦ by linarith [hp l])
    (integrable_pow_shiftedSNRProd hm hΩ hlam K) hs
    (tendsto_rawMoment_term_atTop hK hKM hm hΩ hlam hs)
/-- For `s ≤ 0`, `exp (s * shiftedSNRProd K γ)` is integrable under `bealieuGammaMeasure`. -/
theorem integrable_exp_mul_shiftedSNRProd_of_nonpos {M : ℕ} (m : ℝ) (Ω lam : Fin M → ℝ)
    (K : ℕ) {s : ℝ} (hs : s ≤ 0) :
    Integrable (fun γ : Fin M → ℝ ↦ Real.exp (s * shiftedSNRProd K γ))
      (bealieuGammaMeasure m Ω lam) := by
  refine Integrable.of_bound ((measurable_const.mul (measurable_shiftedSNRProd K)).exp
    |>.aestronglyMeasurable) 1 ((bealieuGammaMeasure_ae_pos m Ω lam).mono fun γ hpos ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg hs (Finset.prod_nonneg fun l _ ↦ by linarith [hpos l])
/-- **Nonexistence of the MGF of `Y_r^R`**: `exp (s * relayShiftedSNRProd r γ)` is not integrable
for `1 < r ≤ M` and `0 < s`. -/
theorem not_integrable_exp_mul_relayShiftedSNRProd {M : ℕ} {m : ℝ} {Ω_SR lam_SR : Fin M → ℝ}
    {r : ℕ} (hr : 1 < r) (hrM : r ≤ M)
    (hm : 0 < m) (hΩ_SR : ∀ l, 0 < Ω_SR l) (hlam_SR : ∀ l, |lam_SR l| < 1) {s : ℝ} (hs : 0 < s) :
    ¬ Integrable (fun γ : Fin M → ℝ ↦ Real.exp (s * relayShiftedSNRProd r γ))
      (bealieuGammaMeasure m Ω_SR lam_SR) := by
  rw [show (fun γ : Fin M → ℝ ↦ Real.exp (s * relayShiftedSNRProd r γ)) =
    fun γ ↦ Real.exp (s * shiftedSNRProd r γ) by ext γ; rw [relayShiftedSNRProd_of_pos (by omega)]]
  exact not_integrable_exp_mul_shiftedSNRProd hr hrM hm hΩ_SR hlam_SR hs
/-- **Nonexistence of the MGF of `Y_{K,r}^D`**: `exp (s * coopShiftedSNRProd K r p.1 p.2)` is not
integrable for `1 < K ≤ M`, `r ≤ K`, and `0 < s`. -/
theorem not_integrable_exp_mul_coopShiftedSNRProd {M : ℕ} {m : ℝ}
    {Ω_SD lam_SD Ω_RD lam_RD : Fin M → ℝ} {K r : ℕ} (hK : 1 < K) (hKM : K ≤ M) (hrK : r ≤ K)
    (hm : 0 < m) (hΩ_SD : ∀ l, 0 < Ω_SD l) (hlam_SD : ∀ l, |lam_SD l| < 1)
    (hΩ_RD : ∀ l, 0 < Ω_RD l) (hlam_RD : ∀ l, |lam_RD l| < 1) {s : ℝ} (hs : 0 < s) :
    ¬ Integrable (fun p : (Fin M → ℝ) × (Fin M → ℝ) ↦ Real.exp (s * coopShiftedSNRProd K r p.1 p.2))
      ((bealieuGammaMeasure m Ω_SD lam_SD).prod (bealieuGammaMeasure m Ω_RD lam_RD)) := by
  let e : Fin (K - r) ↪ Fin M :=
    ⟨fun i ↦ ⟨r + i.1, by omega⟩, fun _ _ h ↦ Fin.ext (by have := Fin.mk.inj h; omega)⟩
  have hprod_rd (γ : Fin M → ℝ) :
      (∏ l ∈ finFilterIco M r K, (1 + γ l)) = shiftedSNRProd (K - r) (γ ∘ e) := by
    rw [shiftedSNRProd_def]
    refine (Finset.prod_bij (fun (i : Fin (K - r)) _ ↦ e i) (fun i _ ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, show r ≤ r + i.1 ∧ r + i.1 < K by omega⟩) (fun _ _ _ _ h ↦ e.injective h)
      (fun l hl ↦ ?_) (fun _ _ ↦ rfl)).symm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
    exact ⟨⟨l.1 - r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
      Fin.ext (by change r + (l.1 - r) = l.1; omega)⟩
  refine not_integrable_exp_mul_of_tendsto (Y := fun p ↦ coopShiftedSNRProd K r p.1 p.2)
    ((ae_pos_prod_bealieuGamma m Ω_SD lam_SD Ω_RD lam_RD).mono fun _ ⟨h1, h2⟩ ↦
      (coopShiftedSNRProd_pos K r h1 h2).le)
    (integrable_pow_coopShiftedSNRProd hm hΩ_SD hlam_SD hΩ_RD hlam_RD K r) hs ?_
  have hA₁ := snrMomentPrefactor_pos m hlam_SD r; have hd₁ := snrMomentBase_pos hm hΩ_SD hlam_SD r
  have hA₂ := snrMomentPrefactor_pos m (fun i ↦ hlam_RD (e i)) (K - r)
  have hd₂ := snrMomentBase_pos hm (fun i ↦ hΩ_RD (e i)) (fun i ↦ hlam_RD (e i)) (K - r)
  refine tendsto_atTop_mono (fun n ↦ ?_) ((tendsto_gamma_ratio_pow_mul_pow_div_factorial_atTop hm
    (mul_pos (mul_pos hs hd₁) hd₂) hK).atTop_mul_const (mul_pos hA₁ hA₂))
  have hmom : ∫ p, (coopShiftedSNRProd K r p.1 p.2) ^ n ∂((bealieuGammaMeasure m Ω_SD lam_SD).prod
      (bealieuGammaMeasure m Ω_RD lam_RD)) =
      rawMoment m Ω_SD lam_SD r n * rawMoment m (Ω_RD ∘ e) (lam_RD ∘ e) (K - r) n := by
    rw [show (fun p : (Fin M → ℝ) × (Fin M → ℝ) ↦ (coopShiftedSNRProd K r p.1 p.2) ^ n) =
        fun p ↦ (shiftedSNRProd r p.1 ^ n) * ((shiftedSNRProd (K - r) (p.2 ∘ e)) ^ n) by
      ext p; change (shiftedSNRProd r p.1 * ∏ l ∈ finFilterIco M r K, (1 + p.2 l)) ^ n = _
      rw [hprod_rd, mul_pow], MeasureTheory.integral_prod_mul (f := fun u ↦ shiftedSNRProd r u ^ n)
        (g := fun v ↦ shiftedSNRProd (K - r) (v ∘ e) ^ n), ← rawMoment_def]
    exact congrArg _ (HasLaw.integral_comp ⟨(measurable_pi_iff.mpr fun i ↦
      measurable_pi_apply (e i)).aemeasurable, bealieuGammaMeasure_map_precomp hm hΩ_RD hlam_RD e⟩
      (integrable_pow_shiftedSNRProd hm (fun _ ↦ hΩ_RD _) (fun _ ↦ hlam_RD _) (K - r) n
        |>.aestronglyMeasurable))
  have hGamma : 0 ≤ Real.Gamma (m + n) / Real.Gamma m :=
    (div_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.Gamma_pos_of_pos hm)).le
  have hmul := mul_le_mul (rawMoment_ge (hrK.trans hKM) hm hΩ_SD hlam_SD n)
    (rawMoment_ge le_rfl hm (fun _ ↦ hΩ_RD _) (fun _ ↦ hlam_RD _) n)
    (mul_nonneg (mul_nonneg hA₂.le (pow_nonneg hGamma _)) (pow_nonneg hd₂.le n))
    (rawMoment_nonneg _ _ _ _ _)
  dsimp only [Function.comp_def] at hmom; rw [← hmom] at hmul
  have hmul' := mul_le_mul_of_nonneg_right hmul (show 0 ≤ s ^ n / (n.factorial : ℝ) by positivity)
  simp only [← mul_div_assoc] at hmul'; refine le_trans (le_of_eq ?_) hmul'
  rw [show (Real.Gamma (m + n) / Real.Gamma m) ^ K = (Real.Gamma (m + n) / Real.Gamma m) ^ r *
      (Real.Gamma (m + n) / Real.Gamma m) ^ (K - r) by rw [← pow_add, Nat.add_sub_of_le hrK]]
  dsimp only [snrMomentPrefactor, snrMomentBase, finFilterLt, Function.comp_def]
  rw [mul_pow, mul_pow]; ring
end Papers.arxiv_2209_10946
end
