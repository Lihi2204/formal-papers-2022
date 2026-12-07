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
public import Papers.arxiv_2209_10946.OutageRepresentation
public import Papers.arxiv_2209_10946.LauricellaPsi2
public import PaperLib.Probability.Moments.InverseMoment

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Inverse Moment Matching, Uniqueness, and Recursive Orthogonal Approximation

Formalizes inverse moments of shifted-SNR products, their latent-variable integral and Lauricella
$\Psi_2^{(K)}$ quadrature formulas, Property 1, Lemma 1, Theorem 1 uniqueness, Theorem 2, moment
matching, and Remark 1 (`arXiv:2209.10946v2`), under standard Lean axioms.

## Source correspondence (`TVT_round2.tex`, `arXiv:2209.10946v2`)
* §III-A `\label{eqn_inv_mom_def}`, App. B `\label{eqn_def_moments}`–`\label{eqn_use_int}`:
  `invMoment`, `invMoment_eq_mixture_integral`, `varpi`, `invMomentQuadApprox`,
  `invMomentQuadApprox_eq_integral`.
* Property 1 (`\label{inverse_moment}`), `\label{eqn:Z_inver_mom}`: `invMoment_pos`,
  `invMoment_le_one`, `invMoment_strictAnti`, `invMoment_tendsto_zero`,
  `summable_abs_invMoment_mul_pow_div_factorial`, `invMoment_coopShiftedSNRProd_eq_mul`.
* Lemma 1 (`\label{lem:serie_con_unique}`), Theorem 1 (`\label{the:inverse_mom_based1}`), App. C:
  `cdf_eq_of_eq_invMoment`, `shiftedSNRProd_law_unique_of_invMoment`,
  `coopShiftedSNRProd_law_unique_of_invMoment`, `invMoment_eq_reciprocal_moment`,
  `inverseMoment_series_unique_law`.
* Theorem 2 (`\label{theorem:recur_coeff}`), App. D, Remark 1 (`\label{rem:orth}`), App. E:
  `invPowVec`, `hankelInvMomentMatrix`, `directMatchCoeff`, `orthoCoord`, `approxPDF`,
  `posDef_hankelInvMomentMatrix`, `inv_hankelInvMomentMatrix_succ`, `directMatchCoeff_succ_sub_pad`,
  `approxPDF_eq_sum_ortho`, `integral_inv_pow_approxPDF_eq`, `orthonormal_invPoly`.

## Formalization notes
* App. B (`\label{eqn_use_int}`, line 788) & §III-A (`\label{eqn_inv_mom_def}`, line 264):
  $\int_0^\infty t^{m-1} e^{-t} \prod_{l=1}^K {}_0F_1(; m; \varpi_l \zeta_{p_l} t)\,dt =
  \Gamma(m)\Psi_2^{(K)}$ (not $\Gamma^K(m)\Psi_2^{(K)}$;
  `integral_rpow_exp_prod_hypergeometric0F1_ne_gamma_pow`), leaving $\Gamma^K(m)$ in
  `invMomentQuadApprox`.
* Theorem 1 (`\label{the:inverse_mom_based1}`): uniqueness holds; literal series-existence for
  arbitrary/lognormal $f_b$ fails since $Y_K^D \ge 1$ a.s.
-/
public section
noncomputable section
namespace Papers.arxiv_2209_10946
open Filter Function MeasureTheory ProbabilityTheory Real
open scoped ENNReal BigOperators Matrix Topology
/-! ### Private Helpers -/

private def finFilterLt (M K : ℕ) : Finset (Fin M) := Finset.univ.filter fun l : Fin M ↦ (l : ℕ) < K
private def finFilterIco (M r K : ℕ) : Finset (Fin M) :=
  Finset.univ.filter fun l : Fin M ↦ r ≤ (l : ℕ) ∧ (l : ℕ) < K
private lemma one_sub_sq_pos {lam : ℝ} (h : |lam| < 1) : 0 < 1 - lam ^ 2 := by
  nlinarith [sq_abs lam, abs_nonneg lam]
private lemma one_le_prod_real {ι : Type*} (s : Finset ι) {f : ι → ℝ} (hf : ∀ i ∈ s, 1 ≤ f i) :
    1 ≤ ∏ i ∈ s, f i := by simpa using Finset.prod_le_prod₀ (s := s) (fun _ _ ↦ zero_le_one) hf
private lemma filter_lt_eq_map_castLE {M K : ℕ} (hKM : K ≤ M) :
    Finset.univ.filter (fun l : Fin M ↦ (l : ℕ) < K) = Finset.univ.map (Fin.castLEEmb hKM) := by
  ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
    Fin.castLEEmb_apply]; exact ⟨fun h ↦ ⟨⟨l.1, h⟩, Fin.ext rfl⟩, fun ⟨i, hi⟩ ↦ hi ▸ i.2⟩
private lemma one_le_shiftedSNRProd_of_pos {M : ℕ} (K : ℕ) {γ : Fin M → ℝ} (hγ : ∀ l, 0 < γ l) :
    1 ≤ shiftedSNRProd K γ := by
      rw [shiftedSNRProd_def]; exact one_le_prod_real _ fun l _ ↦ by linarith [hγ l]
private lemma one_lt_shiftedSNRProd_of_pos {M K : ℕ} (hK : 1 ≤ K) (hKM : K ≤ M)
    {γ : Fin M → ℝ} (hγ : ∀ l, 0 < γ l) : 1 < shiftedSNRProd K γ := by
  let i₀ : Fin M := ⟨0, by omega⟩
  rw [shiftedSNRProd_def]; change 1 < ∏ l ∈ finFilterLt M K, (1 + γ l)
  rw [← Finset.mul_prod_erase _ _ (by simp [finFilterLt, i₀]; omega : i₀ ∈ finFilterLt M K)]
  nlinarith [hγ i₀, one_le_prod_real ((finFilterLt M K).erase i₀) (f := fun l ↦ 1 + γ l) fun l _ ↦
    by linarith [hγ l]]
private lemma integral_pos_of_ae_pos {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hfi : Integrable f μ) (hfp : ∀ᵐ x ∂μ, 0 < f x) :
    0 < ∫ x, f x ∂μ := by
  rw [integral_pos_iff_support_of_nonneg_ae (hfp.mono fun _ h ↦ h.le) hfi,
    measure_congr (hfp.mono fun _ h ↦ ⟨fun _ ↦ trivial, fun _ ↦ h.ne'⟩ :
      Function.support f =ᵐ[μ] Set.univ), measure_univ]; exact zero_lt_one
private lemma integral_eq_setIntegral_Ioi_of_neg_zero {f : ℝ → ℝ} (hn : ∀ x < 0, f x = 0) :
    ∫ x : ℝ, f x = ∫ x in Set.Ioi (0 : ℝ), f x := by
  rw [← setIntegral_univ, ← integral_indicator MeasurableSet.univ,
    ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae ((volume : Measure ℝ).ae_ne 0 |>.mono fun x hx0 ↦ ?_)
  rcases lt_or_gt_of_ne hx0 with hx | hx
  · simp [Set.indicator_of_notMem (Set.notMem_Ioi.mpr hx.le), hn x hx]
  · simp [Set.indicator_of_mem (Set.mem_Ioi.mpr hx)]
private lemma ae_pos_prod_bealieuGamma {M : ℕ} (m : ℝ) (Ω₁ lam₁ Ω₂ lam₂ : Fin M → ℝ) :
    ∀ᵐ p ∂((bealieuGammaMeasure m Ω₁ lam₁).prod (bealieuGammaMeasure m Ω₂ lam₂)),
      (∀ l, 0 < p.1 l) ∧ (∀ l, 0 < p.2 l) := by
  rw [ae_iff]; refine measure_mono_null (t := ({γ | ¬ ∀ l, 0 < γ l} ×ˢ Set.univ) ∪
      (Set.univ ×ˢ {γ | ¬ ∀ l, 0 < γ l})) (fun p hp ↦ (not_and_or.mp hp).imp (⟨·, trivial⟩)
        (⟨trivial, ·⟩)) (measure_union_null ?_ ?_)
  · rw [Measure.prod_prod, ae_iff.mp (bealieuGammaMeasure_ae_pos m Ω₁ lam₁), zero_mul]
  · rw [Measure.prod_prod, ae_iff.mp (bealieuGammaMeasure_ae_pos m Ω₂ lam₂), mul_zero]
private lemma ascPochhammer_ge_min {m : ℝ} (hm : 0 < m) :
    ∀ k : ℕ, (min 1 m) ^ k * (k.factorial : ℝ) ≤ (ascPochhammer ℝ k).eval m
  | 0 => by simp
  | j + 1 => by
      have ih := ascPochhammer_ge_min hm j; have hc := lt_min zero_lt_one hm
      have hpos : 0 < (ascPochhammer ℝ j).eval m := lt_of_lt_of_le (by positivity) ih
      have hstep : min 1 m * ((j : ℝ) + 1) ≤ m + (j : ℝ) := by
        rcases le_total m 1 with h | h <;> [rw [min_eq_right h]; rw [min_eq_left h]] <;> nlinarith
      rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, ascPochhammer_succ_eval]
      nlinarith [mul_le_mul ih hstep (by positivity) hpos.le]
private lemma abs_0F1_re_le_exp {m w ε u : ℝ} (hm : 0 < m) (hε : 0 < ε) (hu : 0 ≤ u) :
    |(Complex.hypergeometric0F1 (m : ℂ) (((w * u : ℝ) : ℂ))).re| ≤
      Real.exp (|w| / (min 1 m * ε)) * Real.exp (ε * u) := by
  have hc : 0 < min 1 m := lt_min zero_lt_one hm
  have hsum := Complex.hasSum_hypergeometric0F1_ofReal (fun _ ↦ by positivity) (w * u)
  have hmaj := (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (ε * u)).mul_left
    (Real.exp (|w| / (min 1 m * ε))); rw [← Real.exp_eq_exp_ℝ] at hmaj
  have hterm (k : ℕ) : ‖(w * u) ^ k / ((ascPochhammer ℝ k).eval m * (k.factorial : ℝ))‖ ≤
      Real.exp (|w| / (min 1 m * ε)) * ((ε * u) ^ k / (k.factorial : ℝ)) := by
    have hpoch := ascPochhammer_ge_min hm k; have hkf : 0 < (k.factorial : ℝ) := by positivity
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_mul,
      abs_of_pos (lt_of_lt_of_le (by positivity) hpoch), abs_of_pos hkf, abs_of_nonneg hu]
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_right hpoch hkf.le)).trans ?_
    rw [show (|w| * u) ^ k / ((min 1 m) ^ k * (k.factorial : ℝ) * (k.factorial : ℝ)) =
      ((|w| / (min 1 m * ε)) ^ k / (k.factorial : ℝ)) * ((ε * u) ^ k / (k.factorial : ℝ)) by
      rw [mul_pow, mul_pow, div_pow, mul_pow]; field_simp [hc.ne', hε.ne', hkf.ne']]
    exact mul_le_mul_of_nonneg_right (Real.pow_div_factorial_le_exp _ (by positivity) k)
      (by positivity)
  have hns := hmaj.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
  rw [← hsum.tsum_eq, ← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hns).trans ((hns.tsum_le_tsum hterm hmaj.summable).trans_eq
    hmaj.tsum_eq)
private lemma integrableOn_rpow_exp_prod_0F1 {K : ℕ} {m : ℝ} (hm : 0 < m) (w : Fin K → ℝ) :
    IntegrableOn (fun u : ℝ ↦ u ^ (m - 1) * Real.exp (-u) *
      ∏ l : Fin K, (Complex.hypergeometric0F1 (m : ℂ) (((w l * u : ℝ) : ℂ))).re) (Set.Ioi 0) := by
  let ε : ℝ := (2 * ((K : ℝ) + 1))⁻¹; have hε : 0 < ε := by positivity
  let C : ℝ := ∏ l : Fin K, Real.exp (|w l| / (min 1 m * ε))
  have hker : IntegrableOn (fun u : ℝ ↦ u ^ (m - 1) * Real.exp (-(1 / 2 * u))) (Set.Ioi 0) := by
    simpa only [Real.rpow_one, neg_mul] using integrableOn_rpow_mul_exp_neg_mul_rpow
      (p := (1 : ℝ)) (s := m - 1) (b := 1 / 2) (by linarith) one_pos (by norm_num)
  have hhg : Continuous (Complex.hypergeometric0F1 (m : ℂ)) :=
    (Complex.analyticOnNhd_hypergeometric0F1 (fun _ ↦ by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_add, Complex.ofReal_ne_zero]; positivity
      )).continuousOn.comp_continuous continuous_id fun _ ↦ Set.mem_univ _
  refine Integrable.mono' (hker.const_mul C) (((measurable_id.pow_const (m - 1)).mul
    (Real.measurable_exp.comp measurable_id.neg)).mul (Finset.measurable_prod _ fun l _ ↦
      Complex.continuous_re.measurable.comp (hhg.measurable.comp
        (Complex.continuous_ofReal.measurable.comp
          (measurable_const.mul measurable_id))))).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hu _),
    abs_of_pos (Real.exp_pos _), Finset.abs_prod]
  have hprod := (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
    (fun l _ ↦ abs_0F1_re_le_exp (w := w l) hm hε hu.le)).trans_eq (by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, ← Real.exp_nat_mul])
  have hKe : (K : ℝ) * ε ≤ 1 / 2 := by
    rw [show (K : ℝ) * ε = (K : ℝ) / (2 * ((K : ℝ) + 1)) by simp only [ε]; ring,
      div_le_div_iff₀ (by positivity) two_pos]; linarith
  exact (mul_le_mul_of_nonneg_left hprod (by positivity)).trans (by
    rw [show u ^ (m - 1) * Real.exp (-u) * (C * Real.exp ((K : ℝ) * (ε * u))) =
      C * (u ^ (m - 1) * Real.exp (-u + (K : ℝ) * ε * u)) by rw [Real.exp_add]; ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith))
      (Real.rpow_nonneg hu.le _)) (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le))

private lemma norm_inv_pow_le_one {x : ℝ} (h : 1 ≤ x) (n : ℕ) : ‖x⁻¹ ^ n‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr (zero_le_one.trans h)) n)]
  exact pow_le_one₀ (inv_nonneg.mpr (zero_le_one.trans h)) (inv_le_one_of_one_le₀ h)
/-! ### Section 1: Inverse Moments, Latent-Variable Integral, and Quadrature Representation -/
/-- The `n`-th inverse moment `α_n = E[(Y_K^D)^{-n}]` of `shiftedSNRProd K`. -/
def invMoment {M : ℕ} (m : ℝ) (Ω lam : Fin M → ℝ) (K n : ℕ) : ℝ :=
  ∫ γ, (shiftedSNRProd K γ)⁻¹ ^ n ∂bealieuGammaMeasure m Ω lam
/-- Unfolding formula for `invMoment`. -/
theorem invMoment_def {M : ℕ} (m : ℝ) (Ω lam : Fin M → ℝ) (K n : ℕ) :
    invMoment m Ω lam K n = ∫ γ, (shiftedSNRProd K γ)⁻¹ ^ n ∂bealieuGammaMeasure m Ω lam := (rfl)
/-- Every inverse power `(shiftedSNRProd K γ)⁻¹ ^ n` is integrable under `bealieuGammaMeasure`. -/
theorem integrable_inv_pow_shiftedSNRProd {M : ℕ} (m : ℝ) (Ω lam : Fin M → ℝ) (K n : ℕ) :
    Integrable (fun γ : Fin M → ℝ ↦ (shiftedSNRProd K γ)⁻¹ ^ n) (bealieuGammaMeasure m Ω lam) :=
  Integrable.mono' (integrable_const (1 : ℝ))
    (((measurable_shiftedSNRProd K).inv).pow_const n).aestronglyMeasurable
    ((bealieuGammaMeasure_ae_pos m Ω lam).mono fun _ h ↦
      norm_inv_pow_le_one (one_le_shiftedSNRProd_of_pos K h) n)
/-- Normalization `α_0 = 1` under valid channel parameters. -/
@[simp] theorem invMoment_zero {M : ℕ} {m : ℝ} {Ω lam : Fin M → ℝ}
    (hm : 0 < m) (hΩ : ∀ l, 0 < Ω l) (hlam : ∀ l, |lam l| < 1) (K : ℕ) :
    invMoment m Ω lam K 0 = 1 := by
  have _ := isProbabilityMeasure_bealieuGammaMeasure hm hΩ hlam; rw [invMoment_def]; simp
private lemma integral_inv_pow_mix_eq {m Ω₀ lam₀ t : ℝ} (hm : 0 < m) (hΩ₀ : 0 < Ω₀)
    (hlam₀ : |lam₀| < 1) (ht : 0 ≤ t) (n : ℕ) :
    ∫ x : ℝ, (1 + x)⁻¹ ^ n ∂bealieuGammaMixMeasure m Ω₀ lam₀ t =
      (Real.Gamma m)⁻¹ * Real.exp (-(lam₀ ^ 2 * t / (1 - lam₀ ^ 2))) *
        ∫ z in Set.Ioi (0 : ℝ), z ^ (m - 1) * Real.exp (-z) *
          (1 + Ω₀ * (1 - lam₀ ^ 2) * z / m)⁻¹ ^ n *
          (Complex.hypergeometric0F1 (m : ℂ) (((lam₀ ^ 2 * t / (1 -
            lam₀ ^ 2) * z : ℝ) : ℂ))).re := by
  have h1 := one_sub_sq_pos hlam₀; set a : ℝ := Ω₀ * (1 - lam₀ ^ 2) / m
  have ha : 0 < a := div_pos (mul_pos hΩ₀ h1) hm
  rw [bealieuGammaMixMeasure_def, TauCeti.Probability.integral_withDensity_ofReal
    (measurable_bealieuGammaMixPDFReal m Ω₀ lam₀ t).aemeasurable
    (.of_forall (bealieuGammaMixPDFReal_nonneg m Ω₀ lam₀ t))]
  simp only [smul_eq_mul]
  rw [integral_eq_setIntegral_Ioi_of_neg_zero fun x hx ↦ by rw [bealieuGammaMixPDFReal_of_neg hx,
    zero_mul], show ∫ x in Set.Ioi (0 : ℝ), bealieuGammaMixPDFReal m Ω₀ lam₀ t x * (1 + x)⁻¹ ^ n =
      a * ∫ z in Set.Ioi (0 : ℝ), bealieuGammaMixPDFReal m Ω₀ lam₀ t (a * z) * (1 + a * z)⁻¹ ^ n
      by have h := MeasureTheory.integral_comp_mul_left_Ioi
          (fun x : ℝ ↦ bealieuGammaMixPDFReal m Ω₀ lam₀ t x * (1 + x)⁻¹ ^ n) 0 ha
         rw [mul_zero, smul_eq_mul] at h; rw [h, mul_inv_cancel_left₀ ha.ne'],
    ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun z (hz : 0 < z) ↦ ?_
  rw [bealieuGammaMixPDFReal_of_pos hm hΩ₀ hlam₀ ht (mul_pos ha hz).le]; dsimp only
  have ham : a * a ^ (m - 1) = a ^ m := by simpa using (Real.rpow_add ha 1 (m - 1)).symm
  rw [Real.mul_rpow ha.le hz.le,
    show a * z * lam₀ ^ 2 * t / (Ω₀ * (1 - lam₀ ^ 2) / m * (1 - lam₀ ^ 2)) =
      lam₀ ^ 2 * t / (1 - lam₀ ^ 2) * z by change a * z * lam₀ ^ 2 * t / (a * (1 - lam₀ ^ 2)) = _
                                           field_simp [ha.ne', h1.ne'],
    show a * z / (Ω₀ * (1 - lam₀ ^ 2) / m) = z by change a * z / a = z; field_simp [ha.ne'],
    show a * z = Ω₀ * (1 - lam₀ ^ 2) * z / m by simp only [a]; ring]
  set R := (1 + Ω₀ * (1 - lam₀ ^ 2) * z / m)⁻¹ ^ n
  set H := (Complex.hypergeometric0F1 (m : ℂ) (((lam₀ ^ 2 * t / (1 - lam₀ ^ 2) * z : ℝ) : ℂ))).re
  change a * (a ^ (m - 1) * z ^ (m - 1) / (Real.Gamma m * a ^ m) * Real.exp (-z) *
    Real.exp (-(lam₀ ^ 2 * t / (1 - lam₀ ^ 2))) * H * R) = _
  rw [show a * (a ^ (m - 1) * z ^ (m - 1) / (Real.Gamma m * a ^ m) * Real.exp (-z) *
      Real.exp (-(lam₀ ^ 2 * t / (1 - lam₀ ^ 2))) * H * R) = (a * a ^ (m - 1) / a ^ m) *
      ((Real.Gamma m)⁻¹ * Real.exp (-(lam₀ ^ 2 * t / (1 - lam₀ ^ 2))) *
      (z ^ (m - 1) * Real.exp (-z) * R * H)) by
    field_simp [(Real.Gamma_pos_of_pos hm).ne', (Real.rpow_pos_of_pos ha m).ne'],
    ham, div_self (Real.rpow_pos_of_pos ha m).ne', one_mul]
/-- **Latent-variable integral representation of `α_n`** (App. B). -/
theorem invMoment_eq_mixture_integral {M : ℕ} {m : ℝ} {Ω lam : Fin M → ℝ} {K : ℕ} (hKM : K ≤ M)
    (hm : 0 < m) (hΩ : ∀ l, 0 < Ω l) (hlam : ∀ l, |lam l| < 1) (n : ℕ) :
    invMoment m Ω lam K n = ∫ t in Set.Ioi (0 : ℝ), t ^ (m - 1) / Real.Gamma m ^ (K + 1) *
        Real.exp (-(1 + ∑ l : Fin K,
          lam (Fin.castLE hKM l) ^ 2 / (1 - lam (Fin.castLE hKM l) ^ 2)) * t) *
        ∏ l : Fin K, ∫ z in Set.Ioi (0 : ℝ), z ^ (m - 1) * Real.exp (-z) *
          (1 + Ω (Fin.castLE hKM l) * (1 - lam (Fin.castLE hKM l) ^ 2) * z / m)⁻¹ ^ n *
          (Complex.hypergeometric0F1 (m : ℂ) (((lam (Fin.castLE hKM l) ^ 2 * t /
            (1 - lam (Fin.castLE hKM l) ^ 2) * z : ℝ) : ℂ))).re := by
  let Ω' : Fin K → ℝ := fun i ↦ Ω (Fin.castLE hKM i)
  let lam' : Fin K → ℝ := fun i ↦ lam (Fin.castLE hKM i)
  have hintK := integrable_inv_pow_shiftedSNRProd m Ω' lam' K n
  rw [invMoment_def, show (fun γ : Fin M → ℝ ↦ (shiftedSNRProd K γ)⁻¹ ^ n) =
      (fun u : Fin K → ℝ ↦ (shiftedSNRProd K u)⁻¹ ^ n) ∘ (fun γ i ↦ γ (Fin.castLE hKM i)) by
      ext γ; simp [shiftedSNRProd_def, filter_lt_eq_map_castLE hKM],
    HasLaw.integral_comp ⟨(measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _).aemeasurable,
      bealieuGammaMeasure_map_castLE hKM hm hΩ hlam⟩ hintK.aestronglyMeasurable,
    bealieuGammaMeasure_eq_bind hm (fun _ ↦ hΩ _) (fun _ ↦ hlam _),
    Measure.integral_bind (measurable_pi_bealieuGammaMixMeasure m Ω' lam').aemeasurable
      (by rwa [bealieuGammaMeasure_eq_bind hm (fun _ ↦ hΩ _) (fun _ ↦ hlam _)] at hintK),
    integral_congr_ae ((TauCeti.Probability.ae_pos_gammaMeasure m 1).mono fun t _ ↦ by
      simp_rw [show ∀ u : Fin K → ℝ, (shiftedSNRProd K u)⁻¹ ^ n = ∏ l : Fin K, (1 + u l)⁻¹ ^ n from
        fun u ↦ by simp [shiftedSNRProd_def, Finset.prod_inv_distrib, Finset.prod_pow]]
      exact integral_fintype_prod_eq_prod fun l x ↦ (1 + x)⁻¹ ^ n),
    TauCeti.Probability.integral_gammaMeasure_eq hm one_pos,
    integral_eq_setIntegral_Ioi_of_neg_zero fun t ht ↦ by
      simp [gammaPDFReal, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht)]]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  rw [smul_eq_mul, TauCeti.Probability.gammaPDFReal_of_nonneg ht.le, Real.one_rpow, one_mul,
    Finset.prod_congr rfl fun l _ ↦ integral_inv_pow_mix_eq hm (hΩ _) (hlam _) ht.le n,
    Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin,
    ← Real.exp_sum, inv_pow]
  have hexp : Real.exp (-t) * Real.exp (∑ l : Fin K, -(lam' l ^ 2 * t / (1 - lam' l ^ 2))) =
      Real.exp (-(1 + ∑ l : Fin K, lam' l ^ 2 / (1 - lam' l ^ 2)) * t) := by
    rw [← Real.exp_add]; congr 1; simp_rw [Finset.sum_neg_distrib, mul_div_right_comm,
      ← Finset.sum_mul]; ring
  set P := ∏ l : Fin K, ∫ z in Set.Ioi (0 : ℝ), z ^ (m - 1) * Real.exp (-z) *
    (1 + Ω' l * (1 - lam' l ^ 2) * z / m)⁻¹ ^ n *
    (Complex.hypergeometric0F1 (m : ℂ) (((lam' l ^ 2 * t / (1 - lam' l ^ 2) * z : ℝ) : ℂ))).re
  rw [pow_succ, show 1 / Real.Gamma m * t ^ (m - 1) * Real.exp (-t) *
      ((Real.Gamma m ^ K)⁻¹ * Real.exp (∑ l : Fin K, -(lam' l ^ 2 * t / (1 - lam' l ^ 2))) * P) =
    t ^ (m - 1) / (Real.Gamma m ^ K * Real.Gamma m) *
      (Real.exp (-t) * Real.exp (∑ l : Fin K, -(lam' l ^ 2 * t / (1 - lam' l ^ 2)))) * P by
    field_simp [(Real.Gamma_pos_of_pos hm).ne'], hexp]
/-- Normalized correlation weight `ϖ_l` for the Lauricella `Ψ₂^(K)` arguments. -/
def varpi {K : ℕ} (lam : Fin K → ℝ) (l : Fin K) : ℝ :=
  (1 + ∑ k : Fin K, lam k ^ 2 / (1 - lam k ^ 2))⁻¹ * (lam l ^ 2 / (1 - lam l ^ 2))
/-- Unfolding formula for `varpi`. -/
theorem varpi_def {K : ℕ} (lam : Fin K → ℝ) : varpi lam = fun l ↦
    (1 + ∑ k : Fin K, lam k ^ 2 / (1 - lam k ^ 2))⁻¹ * (lam l ^ 2 / (1 - lam l ^ 2)) := (rfl)
@[simp, grind =] theorem varpi_apply {K : ℕ} (lam : Fin K → ℝ) (l : Fin K) : varpi lam l =
    (1 + ∑ k : Fin K, lam k ^ 2 / (1 - lam k ^ 2))⁻¹ * (lam l ^ 2 / (1 - lam l ^ 2)) := (rfl)
/-- Lauricella `Ψ₂^(K)` generalized Gaussian quadrature approximation to `α_n` (with repaired
denominator `Γ(m)^K` matching `integral_rpow_exp_prod_hypergeometric0F1`). -/
def invMomentQuadApprox {K N_Q : ℕ} (m : ℝ) (Ω lam : Fin K → ℝ) (w ζ : Fin N_Q → ℝ) (n : ℕ) : ℝ :=
  ∑ p : Fin K → Fin N_Q, (∏ l : Fin K, w (p l) * (1 + Ω l * (1 - lam l ^ 2) * ζ (p l) / m)⁻¹ ^ n) /
    (Real.Gamma m ^ K * (1 + ∑ l : Fin K, lam l ^ 2 / (1 - lam l ^ 2)) ^ m) *
    lauricellaPsi2 m (fun _ : Fin K ↦ m) (fun l ↦ varpi lam l * ζ (p l))
/-- Unfolding formula for `invMomentQuadApprox`. -/
theorem invMomentQuadApprox_def {K N_Q : ℕ} (m : ℝ) (Ω lam : Fin K → ℝ) (w ζ : Fin N_Q → ℝ)
    (n : ℕ) : invMomentQuadApprox m Ω lam w ζ n = ∑ p : Fin K → Fin N_Q,
      (∏ l : Fin K, w (p l) * (1 + Ω l * (1 - lam l ^ 2) * ζ (p l) / m)⁻¹ ^ n) /
        (Real.Gamma m ^ K * (1 + ∑ l : Fin K, lam l ^ 2 / (1 - lam l ^ 2)) ^ m) *
      lauricellaPsi2 m (fun _ : Fin K ↦ m) (fun l ↦ varpi lam l * ζ (p l)) := (rfl)
/-- **Quadrature mixture integral equals `invMomentQuadApprox`**. -/
theorem invMomentQuadApprox_eq_integral {K N_Q : ℕ} {m : ℝ} {Ω lam : Fin K → ℝ}
    (hm : 0 < m) (hlam : ∀ l, |lam l| < 1) (w ζ : Fin N_Q → ℝ) (n : ℕ) :
    ∫ t in Set.Ioi (0 : ℝ), t ^ (m - 1) / Real.Gamma m ^ (K + 1) *
        Real.exp (-(1 + ∑ k : Fin K, lam k ^ 2 / (1 - lam k ^ 2)) * t) *
        ∏ l : Fin K, ∑ p : Fin N_Q, w p * (1 + Ω l * (1 - lam l ^ 2) * ζ p / m)⁻¹ ^ n *
          (Complex.hypergeometric0F1 (m : ℂ)
            (((lam l ^ 2 / (1 - lam l ^ 2) * ζ p * t : ℝ) : ℂ))).re =
      invMomentQuadApprox m Ω lam w ζ n := by
  set S : ℝ := 1 + ∑ k : Fin K, lam k ^ 2 / (1 - lam k ^ 2)
  have hS : 0 < S := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun k _ ↦
    div_nonneg (sq_nonneg _) (one_sub_sq_pos (hlam k)).le)
  have hSm : S ^ (m - 1) * S = S ^ m := by
    simpa [sub_add_cancel] using (Real.rpow_add hS (m - 1) 1).symm
  let C (p : Fin K → Fin N_Q) := (∏ l : Fin K, w (p l) *
    (1 + Ω l * (1 - lam l ^ 2) * ζ (p l) / m)⁻¹ ^ n) / (Real.Gamma m ^ (K + 1) * S ^ m)
  let G (u : ℝ) := ∑ p : Fin K → Fin N_Q, C p * (u ^ (m - 1) * Real.exp (-u) *
    ∏ l : Fin K, (Complex.hypergeometric0F1 (m : ℂ) (((varpi lam l * ζ (p l) * u : ℝ) : ℂ))).re)
  have hsub : ∫ t in Set.Ioi (0 : ℝ), t ^ (m - 1) / Real.Gamma m ^ (K + 1) * Real.exp (-S * t) *
      ∏ l : Fin K, ∑ p : Fin N_Q, w p * (1 + Ω l * (1 - lam l ^ 2) * ζ p / m)⁻¹ ^ n *
        (Complex.hypergeometric0F1 (m : ℂ)
          (((lam l ^ 2 / (1 - lam l ^ 2) * ζ p * t : ℝ) : ℂ))).re =
      S * ∫ t in Set.Ioi (0 : ℝ), G (S * t) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    rw [Fintype.prod_sum, Finset.mul_sum]; dsimp only [G]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hprod (l : Fin K) : varpi lam l * ζ (p l) * (S * t) =
        lam l ^ 2 / (1 - lam l ^ 2) * ζ (p l) * t := by
      rw [varpi_apply]; change S⁻¹ * _ * _ * _ = _; field_simp [hS.ne']
    simp only [C, Finset.prod_mul_distrib, Real.mul_rpow hS.le ht.le, neg_mul, hprod]
    set A := ∏ l : Fin K, w (p l) * (1 + Ω l * (1 - lam l ^ 2) * ζ (p l) / m)⁻¹ ^ n
    set H := ∏ l : Fin K, (Complex.hypergeometric0F1 (m : ℂ)
      (((lam l ^ 2 / (1 - lam l ^ 2) * ζ (p l) * t : ℝ) : ℂ))).re
    rw [← hSm]; field_simp [(Real.Gamma_pos_of_pos hm).ne', hS.ne',
      (Real.rpow_pos_of_pos hS (m - 1)).ne']
  have hcomp := MeasureTheory.integral_comp_mul_left_Ioi G 0 hS; rw [mul_zero, smul_eq_mul] at hcomp
  rw [hsub, hcomp, mul_inv_cancel_left₀ hS.ne', invMomentQuadApprox_def]
  change ∫ u in Set.Ioi (0 : ℝ), ∑ p : Fin K → Fin N_Q, _ = _
  rw [integral_finsetSum _ fun p _ ↦ (integrableOn_rpow_exp_prod_0F1 hm _).const_mul (C p)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [integral_const_mul, show (∫ u in Set.Ioi (0 : ℝ), u ^ (m - 1) * Real.exp (-u) * ∏ l : Fin K,
      (Complex.hypergeometric0F1 (m : ℂ) (((varpi lam l * ζ (p l) * u : ℝ) : ℂ))).re) =
      ∫ u in Set.Ioi (0 : ℝ), u ^ (m - 1) * Real.exp (-u) * ∏ l : Fin K,
        (Complex.hypergeometric0F1 (m : ℂ) (((varpi lam l * ζ (p l) : ℝ) : ℂ) * (u : ℂ))).re from
    setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by simp only [Complex.ofReal_mul],
    integral_rpow_exp_prod_hypergeometric0F1 hm (fun _ k ↦ by positivity)]
  simp only [C, pow_succ]
  set A := ∏ l : Fin K, w (p l) * (1 + Ω l * (1 - lam l ^ 2) * ζ (p l) / m)⁻¹ ^ n
  set Ψ := lauricellaPsi2 m (fun _ : Fin K ↦ m) (fun l ↦ varpi lam l * ζ (p l))
  change A / (Real.Gamma m ^ K * Real.Gamma m * S ^ m) * (Real.Gamma m * Ψ) =
    A / (Real.Gamma m ^ K * S ^ m) * Ψ
  field_simp [(Real.Gamma_pos_of_pos hm).ne', (Real.rpow_pos_of_pos hS m).ne']
/-- Counterexample refuting the `Γ(m)^K` prefactor in the source Appendix B integral identity. -/
theorem integral_rpow_exp_prod_hypergeometric0F1_ne_gamma_pow :
    ∫ t in Set.Ioi (0 : ℝ), t ^ ((3 : ℝ) - 1) * Real.exp (-t) *
        ∏ _i : Fin 2, (Complex.hypergeometric0F1 (3 : ℂ) ((0 : ℂ) * (t : ℂ))).re ≠
      Real.Gamma 3 ^ 2 * lauricellaPsi2 3 (fun _ : Fin 2 ↦ 3) (fun _ ↦ 0) := by
  have hev := integral_rpow_exp_prod_hypergeometric0F1 (n := 2) (a := (3 : ℝ))
    (by norm_num) (c := fun _ ↦ (3 : ℝ)) (fun _ k ↦ by positivity) (fun _ ↦ (0 : ℝ))
  simp only [Complex.ofReal_ofNat, Complex.ofReal_zero] at hev
  rw [hev, show (fun _ : Fin 2 ↦ (0 : ℝ)) = 0 from rfl, lauricellaPsi2_zero,
    mul_one, mul_one, show (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
  norm_num
/-! ### Section 2: Property 1 and Cooperative Inverse-Moment Factorization -/
/-- `invMoment` is strictly positive under valid channel parameters. -/
theorem invMoment_pos {M : ℕ} {m : ℝ} {Ω lam : Fin M → ℝ}
    (hm : 0 < m) (hΩ : ∀ l, 0 < Ω l) (hlam : ∀ l, |lam l| < 1) (K n : ℕ) :
    0 < invMoment m Ω lam K n := by
  have _ := isProbabilityMeasure_bealieuGammaMeasure hm hΩ hlam
  exact integral_pos_of_ae_pos (integrable_inv_pow_shiftedSNRProd m Ω lam K n)
    ((bealieuGammaMeasure_ae_pos m Ω lam).mono fun _ h ↦
      pow_pos (inv_pos.mpr (lt_of_lt_of_le zero_lt_one (one_le_shiftedSNRProd_of_pos K h))) n)
/-- `invMoment` is nonnegative everywhere. -/
theorem invMoment_nonneg {M : ℕ} (m : ℝ) (Ω lam : Fin M → ℝ) (K n : ℕ) :
    0 ≤ invMoment m Ω lam K n :=
  integral_nonneg_of_ae ((bealieuGammaMeasure_ae_pos m Ω lam).mono fun _ h ↦
    pow_nonneg (inv_nonneg.mpr (zero_le_one.trans (one_le_shiftedSNRProd_of_pos K h))) n)
/-- `invMoment` is bounded above by `1`. -/
theorem invMoment_le_one {M : ℕ} {m : ℝ} {Ω lam : Fin M → ℝ}
    (hm : 0 < m) (hΩ : ∀ l, 0 < Ω l) (hlam : ∀ l, |lam l| < 1) (K n : ℕ) :
    invMoment m Ω lam K n ≤ 1 := by
  have _ := isProbabilityMeasure_bealieuGammaMeasure hm hΩ hlam
  rw [invMoment_def, ← show ∫ _ : Fin M → ℝ, (1 : ℝ) ∂bealieuGammaMeasure m Ω lam = 1 by simp]
  exact integral_mono_ae (integrable_inv_pow_shiftedSNRProd m Ω lam K n) (integrable_const 1)
    ((bealieuGammaMeasure_ae_pos m Ω lam).mono fun _ h ↦
      (le_abs_self _).trans (norm_inv_pow_le_one (one_le_shiftedSNRProd_of_pos K h) n))
/-- **Property 1 (strict monotonicity)**: for `1 ≤ K ≤ M`, `n ↦ α_n` is strictly decreasing. -/
theorem invMoment_strictAnti {M : ℕ} {m : ℝ} {Ω lam : Fin M → ℝ} {K : ℕ}
    (hK : 1 ≤ K) (hKM : K ≤ M) (hm : 0 < m) (hΩ : ∀ l, 0 < Ω l) (hlam : ∀ l, |lam l| < 1) :
    StrictAnti (invMoment m Ω lam K) := by
  have _ := isProbabilityMeasure_bealieuGammaMeasure hm hΩ hlam
  refine strictAnti_nat_of_succ_lt fun n ↦ ?_
  rw [invMoment_def, invMoment_def, ← sub_pos, ← integral_sub
    (integrable_inv_pow_shiftedSNRProd m Ω lam K n)
    (integrable_inv_pow_shiftedSNRProd m Ω lam K (n + 1))]
  refine integral_pos_of_ae_pos ((integrable_inv_pow_shiftedSNRProd m Ω lam K n).sub
    (integrable_inv_pow_shiftedSNRProd m Ω lam K (n + 1)))
    ((bealieuGammaMeasure_ae_pos m Ω lam).mono fun γ h ↦ ?_)
  have hgt := one_lt_shiftedSNRProd_of_pos hK hKM h
  have hinv_lt : (shiftedSNRProd K γ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt
  rw [pow_succ]; nlinarith [pow_pos (inv_pos.mpr (zero_lt_one.trans hgt)) n]
/-- **Property 1 (vanishing at infinity)**: for `1 ≤ K ≤ M`, `α_n → 0` as `n → ∞`. -/
theorem invMoment_tendsto_zero {M : ℕ} (m : ℝ) (Ω lam : Fin M → ℝ) {K : ℕ}
    (hK : 1 ≤ K) (hKM : K ≤ M) : Tendsto (invMoment m Ω lam K) atTop (𝓝 0) := by
  rw [← show ∫ _ : Fin M → ℝ, (0 : ℝ) ∂bealieuGammaMeasure m Ω lam = 0 from integral_zero _ _]
  exact tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (fun n ↦ (((measurable_shiftedSNRProd K).inv).pow_const n).aestronglyMeasurable)
    (integrable_const 1) (fun n ↦ (bealieuGammaMeasure_ae_pos m Ω lam).mono fun _ h ↦
      norm_inv_pow_le_one (one_le_shiftedSNRProd_of_pos K h) n)
    ((bealieuGammaMeasure_ae_pos m Ω lam).mono fun _ h ↦
      have hgt := one_lt_shiftedSNRProd_of_pos hK hKM h
      tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (zero_le_one.trans hgt.le))
        (inv_lt_one_of_one_lt₀ hgt))
private lemma abs_invMoment_term_le {a s : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (n : ℕ) :
    |a * s ^ n / (n.factorial : ℝ)| ≤ |s| ^ n / (n.factorial : ℝ) := by
  rw [abs_div, abs_mul, abs_pow, abs_of_nonneg ha0, abs_of_nonneg (a := (n.factorial : ℝ))
    (Nat.cast_nonneg _)]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (pow_nonneg (abs_nonneg s) n) ha1)
    (Nat.cast_nonneg _)
/-- **Property 1 (absolute exponential-series convergence)**: `∑ |α_n s^n / n!|` converges. -/
theorem summable_abs_invMoment_mul_pow_div_factorial {M : ℕ} {m : ℝ} {Ω lam : Fin M → ℝ}
    (hm : 0 < m) (hΩ : ∀ l, 0 < Ω l) (hlam : ∀ l, |lam l| < 1) (K : ℕ) (s : ℝ) :
    Summable fun n : ℕ ↦ |invMoment m Ω lam K n * s ^ n / (n.factorial : ℝ)| :=
  (Real.summable_pow_div_factorial |s|).of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun n ↦
    abs_invMoment_term_le (invMoment_nonneg m Ω lam K n) (invMoment_le_one hm hΩ hlam K n) n
/-- **Property 1 (exponential upper bound)**: `∑' n, |α_n s^n / n!| ≤ exp |s|`. -/
theorem tsum_abs_invMoment_mul_pow_div_factorial_le {M : ℕ} {m : ℝ} {Ω lam : Fin M → ℝ}
    (hm : 0 < m) (hΩ : ∀ l, 0 < Ω l) (hlam : ∀ l, |lam l| < 1) (K : ℕ) (s : ℝ) :
    ∑' n : ℕ, |invMoment m Ω lam K n * s ^ n / (n.factorial : ℝ)| ≤ Real.exp |s| := by
  have hexp := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) |s|
  rw [← Real.exp_eq_exp_ℝ] at hexp; rw [← hexp.tsum_eq]
  exact (summable_abs_invMoment_mul_pow_div_factorial hm hΩ hlam K s).tsum_le_tsum (fun n ↦
    abs_invMoment_term_le (invMoment_nonneg m Ω lam K n) (invMoment_le_one hm hΩ hlam K n) n)
    hexp.summable
/-- Index embedding shifting `Fin (K - r)` into `{r, …, K - 1} ⊆ Fin M`. -/
def shiftEmb {M K r : ℕ} (hrK : r ≤ K) (hKM : K ≤ M) : Fin (K - r) ↪ Fin M :=
  ⟨fun i ↦ ⟨r + i.1, by omega⟩, fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
/-- Unfolding formula for `shiftEmb`. -/
theorem shiftEmb_def {M K r : ℕ} (hrK : r ≤ K) (hKM : K ≤ M) :
    (shiftEmb hrK hKM : Fin (K - r) → Fin M) = fun i ↦ ⟨r + i.1, by omega⟩ := (rfl)
@[simp, grind =] theorem shiftEmb_apply {M K r : ℕ} (hrK : r ≤ K) (hKM : K ≤ M)
    (i : Fin (K - r)) : (shiftEmb hrK hKM i : ℕ) = r + i.1 := (rfl)
private lemma filter_Ico_eq_map_shiftEmb {M K r : ℕ} (hrK : r ≤ K) (hKM : K ≤ M) :
    Finset.univ.filter (fun l : Fin M ↦ r ≤ (l : ℕ) ∧ (l : ℕ) < K) =
      Finset.univ.map (shiftEmb hrK hKM) := by
  ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨l.1 - r, by omega⟩, Fin.ext (by simp; omega)⟩,
    fun ⟨i, hi⟩ ↦ by subst hi; simp; omega⟩
/-- Every inverse power of `coopShiftedSNRProd K r` is integrable under the product measure. -/
theorem integrable_inv_pow_coopShiftedSNRProd {M : ℕ} (m : ℝ)
    (Ω_SD lam_SD Ω_RD lam_RD : Fin M → ℝ) (K r n : ℕ) :
    Integrable (fun p : (Fin M → ℝ) × (Fin M → ℝ) ↦ (coopShiftedSNRProd K r p.1 p.2)⁻¹ ^ n)
      ((bealieuGammaMeasure m Ω_SD lam_SD).prod (bealieuGammaMeasure m Ω_RD lam_RD)) :=
  Integrable.mono' (integrable_const (1 : ℝ))
    (((measurable_coopShiftedSNRProd K r).inv).pow_const n).aestronglyMeasurable
    ((ae_pos_prod_bealieuGamma m Ω_SD lam_SD Ω_RD lam_RD).mono fun _ ⟨h1, h2⟩ ↦
      norm_inv_pow_le_one (by
        rw [coopShiftedSNRProd_def]
        exact one_le_mul_of_one_le_of_one_le (one_le_prod_real _ fun l _ ↦ by linarith [h1 l])
          (one_le_prod_real _ fun l _ ↦ by linarith [h2 l])) n)
/-- **Cooperative inverse-moment factorization** for `Y_{K,r}^D`. -/
theorem invMoment_coopShiftedSNRProd_eq_mul {M : ℕ} {m : ℝ}
    {Ω_SD lam_SD Ω_RD lam_RD : Fin M → ℝ} {K r : ℕ} (hrK : r ≤ K) (hKM : K ≤ M)
    (hm : 0 < m) (hΩ_RD : ∀ l, 0 < Ω_RD l) (hlam_RD : ∀ l, |lam_RD l| < 1) (n : ℕ) :
    ∫ p : (Fin M → ℝ) × (Fin M → ℝ), (coopShiftedSNRProd K r p.1 p.2)⁻¹ ^ n
        ∂((bealieuGammaMeasure m Ω_SD lam_SD).prod (bealieuGammaMeasure m Ω_RD lam_RD)) =
      invMoment m Ω_SD lam_SD r n *
        invMoment m (Ω_RD ∘ shiftEmb hrK hKM) (lam_RD ∘ shiftEmb hrK hKM) (K - r) n := by
  let f : (Fin M → ℝ) → ℝ := fun γ_SD ↦ (shiftedSNRProd r γ_SD)⁻¹ ^ n
  let g : (Fin M → ℝ) → ℝ := fun γ_RD ↦ (∏ l ∈ finFilterIco M r K, (1 + γ_RD l))⁻¹ ^ n
  rw [show (fun p : (Fin M → ℝ) × (Fin M → ℝ) ↦ (coopShiftedSNRProd K r p.1 p.2)⁻¹ ^ n) =
      fun p ↦ f p.1 * g p.2 by
      ext p; simp only [coopShiftedSNRProd_eq_mul_prod, f, g, finFilterIco, mul_inv, mul_pow],
    MeasureTheory.integral_prod_mul f g, invMoment_def, invMoment_def]; congr 1
  rw [show g = (fun u : Fin (K - r) → ℝ ↦ (shiftedSNRProd (K - r) u)⁻¹ ^ n) ∘
      (fun γ_RD : Fin M → ℝ ↦ γ_RD ∘ shiftEmb hrK hKM) by
    ext γ_RD; simp [g, finFilterIco, shiftedSNRProd_def, filter_Ico_eq_map_shiftEmb hrK hKM]]
  exact HasLaw.integral_comp ⟨(measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _).aemeasurable,
    bealieuGammaMeasure_map_precomp hm hΩ_RD hlam_RD (shiftEmb hrK hKM)⟩
    (((measurable_shiftedSNRProd (K - r)).inv).pow_const n).aestronglyMeasurable
/-- Boundedness and absolute exponential-series summability for `coopShiftedSNRProd K r`. -/
theorem invMoment_coopShiftedSNRProd_bounds_and_summable {M : ℕ} {m : ℝ}
    {Ω_SD lam_SD Ω_RD lam_RD : Fin M → ℝ} {K r : ℕ} (hrK : r ≤ K) (hKM : K ≤ M)
    (hm : 0 < m) (hΩ_SD : ∀ l, 0 < Ω_SD l) (hlam_SD : ∀ l, |lam_SD l| < 1)
    (hΩ_RD : ∀ l, 0 < Ω_RD l) (hlam_RD : ∀ l, |lam_RD l| < 1) (s : ℝ) :
    (∀ n : ℕ, 0 < ∫ p, (coopShiftedSNRProd K r p.1 p.2)⁻¹ ^ n
        ∂((bealieuGammaMeasure m Ω_SD lam_SD).prod (bealieuGammaMeasure m Ω_RD lam_RD))) ∧
      (∀ n : ℕ, ∫ p, (coopShiftedSNRProd K r p.1 p.2)⁻¹ ^ n
        ∂((bealieuGammaMeasure m Ω_SD lam_SD).prod (bealieuGammaMeasure m Ω_RD lam_RD)) ≤ 1) ∧
      Summable (fun n : ℕ ↦ |(∫ p, (coopShiftedSNRProd K r p.1 p.2)⁻¹ ^ n
        ∂((bealieuGammaMeasure m Ω_SD lam_SD).prod (bealieuGammaMeasure m Ω_RD lam_RD))) *
          s ^ n / (n.factorial : ℝ)|) := by
  have hfac (n : ℕ) := invMoment_coopShiftedSNRProd_eq_mul (Ω_SD := Ω_SD) (lam_SD := lam_SD)
    hrK hKM hm hΩ_RD hlam_RD n
  have hpos (n : ℕ) : 0 < ∫ p, (coopShiftedSNRProd K r p.1 p.2)⁻¹ ^ n
      ∂((bealieuGammaMeasure m Ω_SD lam_SD).prod (bealieuGammaMeasure m Ω_RD lam_RD)) :=
    (hfac n).symm ▸ mul_pos (invMoment_pos hm hΩ_SD hlam_SD r n)
      (invMoment_pos hm (fun _ ↦ hΩ_RD _) (fun _ ↦ hlam_RD _) (K - r) n)
  have hle (n : ℕ) : ∫ p, (coopShiftedSNRProd K r p.1 p.2)⁻¹ ^ n
      ∂((bealieuGammaMeasure m Ω_SD lam_SD).prod (bealieuGammaMeasure m Ω_RD lam_RD)) ≤ 1 :=
    (hfac n).symm ▸ (mul_le_of_le_one_left (invMoment_nonneg m _ _ (K - r) n)
      (invMoment_le_one hm hΩ_SD hlam_SD r n)).trans
        (invMoment_le_one hm (fun _ ↦ hΩ_RD _) (fun _ ↦ hlam_RD _) (K - r) n)
  exact ⟨hpos, hle, (Real.summable_pow_div_factorial |s|).of_nonneg_of_le (fun _ ↦ abs_nonneg _)
    fun n ↦ abs_invMoment_term_le (hpos n).le (hle n) n⟩
/-- For `1 ≤ r`, inverse moments of `relayShiftedSNRProd r` equal `invMoment` and are summable. -/
theorem invMoment_relayShiftedSNRProd_eq_and_summable {M : ℕ} {m : ℝ} {Ω_SR lam_SR : Fin M → ℝ}
    {r : ℕ} (hr : 1 ≤ r) (hm : 0 < m) (hΩ_SR : ∀ l, 0 < Ω_SR l) (hlam_SR : ∀ l, |lam_SR l| < 1)
    (s : ℝ) : (∀ n : ℕ, ∫ γ, (relayShiftedSNRProd r γ)⁻¹ ^ n ∂bealieuGammaMeasure m Ω_SR lam_SR =
        invMoment m Ω_SR lam_SR r n) ∧
      (∀ n : ℕ, 0 < invMoment m Ω_SR lam_SR r n ∧ invMoment m Ω_SR lam_SR r n ≤ 1) ∧
      Summable (fun n : ℕ ↦ |(∫ γ, (relayShiftedSNRProd r γ)⁻¹ ^ n
        ∂bealieuGammaMeasure m Ω_SR lam_SR) * s ^ n / (n.factorial : ℝ)|) := by
  have heq (n : ℕ) : ∫ γ, (relayShiftedSNRProd r γ)⁻¹ ^ n ∂bealieuGammaMeasure m Ω_SR lam_SR =
      invMoment m Ω_SR lam_SR r n :=
    integral_congr_ae (.of_forall fun γ ↦ by dsimp only; rw [relayShiftedSNRProd_of_pos (by omega)])
  exact ⟨heq, fun n ↦ ⟨invMoment_pos hm hΩ_SR hlam_SR r n, invMoment_le_one hm hΩ_SR hlam_SR r n⟩,
    by simp_rw [heq]; exact summable_abs_invMoment_mul_pow_div_factorial hm hΩ_SR hlam_SR r s⟩

/-! ### Section 3: Lemma 1 (Govindarajulu Inverse-Moment Uniqueness) -/
/-- **Lemma 1 (measure form)**: Govindarajulu uniqueness on `(0, ∞)` from inverse moments. -/
theorem measure_eq_of_eq_invMoment {μ ν : Measure ℝ} (hμ : ∀ᵐ x ∂μ, 0 < x) (hν : ∀ᵐ x ∂ν, 0 < x)
    {s : ℝ} (hs : 0 < s) (hiμ : ∀ n : ℕ, Integrable (fun x : ℝ ↦ x⁻¹ ^ n) μ)
    (hiν : ∀ n : ℕ, Integrable (fun x : ℝ ↦ x⁻¹ ^ n) ν)
    (hsum : Summable fun n : ℕ ↦ (∫ x : ℝ, x⁻¹ ^ n ∂μ) * s ^ n / (n.factorial : ℝ))
    (hmom : ∀ n : ℕ, ∫ x : ℝ, x⁻¹ ^ n ∂μ = ∫ x : ℝ, x⁻¹ ^ n ∂ν) : μ = ν :=
  ProbabilityTheory.eq_of_forall_integral_inv_pow_eq_of_summable hμ hν hs hiμ hiν hsum hmom
/-- **Lemma 1 (CDF form)**: Govindarajulu CDF uniqueness on `(0, ∞)` from inverse moments. -/
theorem cdf_eq_of_eq_invMoment {μ ν : Measure ℝ} (hμ : ∀ᵐ x ∂μ, 0 < x) (hν : ∀ᵐ x ∂ν, 0 < x)
    {s : ℝ} (hs : 0 < s) (hiμ : ∀ n : ℕ, Integrable (fun x : ℝ ↦ x⁻¹ ^ n) μ)
    (hiν : ∀ n : ℕ, Integrable (fun x : ℝ ↦ x⁻¹ ^ n) ν)
    (hsum : Summable fun n : ℕ ↦ (∫ x : ℝ, x⁻¹ ^ n ∂μ) * s ^ n / (n.factorial : ℝ))
    (hmom : ∀ n : ℕ, ∫ x : ℝ, x⁻¹ ^ n ∂μ = ∫ x : ℝ, x⁻¹ ^ n ∂ν) :
    ProbabilityTheory.cdf μ = ProbabilityTheory.cdf ν :=
  ProbabilityTheory.cdf_eq_of_forall_integral_inv_pow_eq_of_summable hμ hν hs hiμ hiν hsum hmom
private lemma map_law_unique_of_invMoment {α : Type*} [MeasurableSpace α] {P : Measure α}
    {Y : α → ℝ} (hYm : Measurable Y) (hYp : ∀ᵐ a ∂P, 0 < Y a)
    (hYi : ∀ n : ℕ, Integrable (fun a ↦ (Y a)⁻¹ ^ n) P)
    (hYs : Summable fun n : ℕ ↦ (∫ a, (Y a)⁻¹ ^ n ∂P) * (1 : ℝ) ^ n / (n.factorial : ℝ))
    {μ : Measure ℝ} (hμp : ∀ᵐ y ∂μ, 0 < y) (hμi : ∀ n : ℕ, Integrable (fun y : ℝ ↦ y⁻¹ ^ n) μ)
    (hmom : ∀ n : ℕ, ∫ y : ℝ, y⁻¹ ^ n ∂μ = ∫ a, (Y a)⁻¹ ^ n ∂P) :
    μ = P.map Y ∧ ProbabilityTheory.cdf μ = ProbabilityTheory.cdf (P.map Y) := by
  have heq : μ = P.map Y := measure_eq_of_eq_invMoment hμp
    ((ae_map_iff hYm.aemeasurable (measurableSet_lt measurable_const measurable_id)).mpr hYp)
    zero_lt_one hμi (fun n ↦ (integrable_map_measure
      (measurable_id.inv.pow_const n).aestronglyMeasurable hYm.aemeasurable).mpr (hYi n))
    (hYs.congr fun n ↦ by rw [hmom n]) (fun n ↦ (hmom n).trans (integral_map hYm.aemeasurable
      (measurable_id.inv.pow_const n).aestronglyMeasurable).symm)
  exact ⟨heq, congrArg ProbabilityTheory.cdf heq⟩
/-- **Uniqueness of the `shiftedSNRProd K` law and CDF from inverse moments**. -/
theorem shiftedSNRProd_law_unique_of_invMoment {M : ℕ} {m : ℝ} {Ω lam : Fin M → ℝ}
    (hm : 0 < m) (hΩ : ∀ l, 0 < Ω l) (hlam : ∀ l, |lam l| < 1) (K : ℕ) {μ : Measure ℝ}
    (hμ_pos : ∀ᵐ y ∂μ, 0 < y) (hint_μ : ∀ n : ℕ, Integrable (fun y : ℝ ↦ y⁻¹ ^ n) μ)
    (hmom : ∀ n : ℕ, ∫ y : ℝ, y⁻¹ ^ n ∂μ = invMoment m Ω lam K n) :
    μ = (bealieuGammaMeasure m Ω lam).map (shiftedSNRProd K) ∧ ProbabilityTheory.cdf μ =
      ProbabilityTheory.cdf ((bealieuGammaMeasure m Ω lam).map (shiftedSNRProd K)) :=
  map_law_unique_of_invMoment (measurable_shiftedSNRProd K)
    ((bealieuGammaMeasure_ae_pos m Ω lam).mono fun _ h ↦
      lt_of_lt_of_le zero_lt_one (one_le_shiftedSNRProd_of_pos K h))
    (integrable_inv_pow_shiftedSNRProd m Ω lam K)
    ((summable_abs_invMoment_mul_pow_div_factorial hm hΩ hlam K 1).congr fun n ↦ by
      rw [abs_of_nonneg (div_nonneg (mul_nonneg (invMoment_nonneg m Ω lam K n) (by positivity))
        (Nat.cast_nonneg _)), invMoment_def]) hμ_pos hint_μ hmom
/-- **Uniqueness of the `coopShiftedSNRProd K r` law and CDF from inverse moments**. -/
theorem coopShiftedSNRProd_law_unique_of_invMoment {M : ℕ} {m : ℝ}
    {Ω_SD lam_SD Ω_RD lam_RD : Fin M → ℝ} {K r : ℕ} (hrK : r ≤ K) (hKM : K ≤ M)
    (hm : 0 < m) (hΩ_SD : ∀ l, 0 < Ω_SD l) (hlam_SD : ∀ l, |lam_SD l| < 1)
    (hΩ_RD : ∀ l, 0 < Ω_RD l) (hlam_RD : ∀ l, |lam_RD l| < 1) {μ : Measure ℝ}
    (hμ_pos : ∀ᵐ y ∂μ, 0 < y) (hint_μ : ∀ n : ℕ, Integrable (fun y : ℝ ↦ y⁻¹ ^ n) μ)
    (hmom : ∀ n : ℕ, ∫ y : ℝ, y⁻¹ ^ n ∂μ = ∫ p, (coopShiftedSNRProd K r p.1 p.2)⁻¹ ^ n
      ∂((bealieuGammaMeasure m Ω_SD lam_SD).prod (bealieuGammaMeasure m Ω_RD lam_RD))) :
    μ = ((bealieuGammaMeasure m Ω_SD lam_SD).prod (bealieuGammaMeasure m Ω_RD lam_RD)).map
        (fun p ↦ coopShiftedSNRProd K r p.1 p.2) ∧
      ProbabilityTheory.cdf μ = ProbabilityTheory.cdf (((bealieuGammaMeasure m Ω_SD lam_SD).prod
        (bealieuGammaMeasure m Ω_RD lam_RD)).map (fun p ↦ coopShiftedSNRProd K r p.1 p.2)) :=
  have hb := invMoment_coopShiftedSNRProd_bounds_and_summable hrK hKM hm hΩ_SD hlam_SD
    hΩ_RD hlam_RD 1
  map_law_unique_of_invMoment (measurable_coopShiftedSNRProd K r)
    ((ae_pos_prod_bealieuGamma m Ω_SD lam_SD Ω_RD lam_RD).mono fun _ ⟨h1, h2⟩ ↦
      mul_pos (Finset.prod_pos fun l _ ↦ by linarith [h1 l])
        (Finset.prod_pos fun l _ ↦ by linarith [h2 l]))
    (integrable_inv_pow_coopShiftedSNRProd m Ω_SD lam_SD Ω_RD lam_RD K r)
    (hb.2.2.congr fun n ↦ abs_of_nonneg (div_nonneg (mul_nonneg (hb.1 n).le (by positivity))
      (Nat.cast_nonneg _))) hμ_pos hint_μ hmom

/-! ### Section 4: Theorem 1 (Reciprocal Moment Identity & Series Uniqueness) -/
/-- **Reciprocal moment identity** (App. C): `∫ y⁻¹ ^ n dμ = ∫ z ^ n d(μ.map (·⁻¹))`. -/
theorem invMoment_eq_reciprocal_moment (μ : Measure ℝ) (n : ℕ) :
    ∫ y : ℝ, y⁻¹ ^ n ∂μ = ∫ z : ℝ, z ^ n ∂(μ.map (·⁻¹)) :=
  (integral_map measurable_id.inv.aemeasurable (continuous_pow n).aestronglyMeasurable).symm
/-- **Theorem 1 (uniqueness direction)**: any nonnegative density `f y = fb y * ∑' l, ξ l * y⁻¹ ^ l`
on `(0, ∞)` matching all inverse moments `invMoment m Ω lam K n` recovers the law and CDF. -/
theorem inverseMoment_series_unique_law {M : ℕ} {m : ℝ} {Ω lam : Fin M → ℝ}
    (hm : 0 < m) (hΩ : ∀ l, 0 < Ω l) (hlam : ∀ l, |lam l| < 1) (K : ℕ)
    {fb : ℝ → ℝ} (hfb_meas : Measurable fb) (ξ : ℕ → ℝ)
    (hf_nn : ∀ y, 0 < y → 0 ≤ fb y * ∑' l : ℕ, ξ l * y⁻¹ ^ l)
    (hf_int : ∀ n : ℕ, IntegrableOn (fun y : ℝ ↦ y⁻¹ ^ n * (fb y * ∑' l : ℕ, ξ l * y⁻¹ ^ l))
      (Set.Ioi 0))
    (hmatch : ∀ n : ℕ, ∫ y in Set.Ioi (0 : ℝ), y⁻¹ ^ n * (fb y * ∑' l : ℕ, ξ l * y⁻¹ ^ l) =
      ∑' l : ℕ, ξ l * ∫ y in Set.Ioi (0 : ℝ), y⁻¹ ^ (n + l) * fb y)
    (hsum_eq : ∀ n : ℕ, ∑' l : ℕ, ξ l * ∫ y in Set.Ioi (0 : ℝ), y⁻¹ ^ (n + l) * fb y =
      invMoment m Ω lam K n) :
    volume.withDensity (fun y : ℝ ↦ ENNReal.ofReal (if 0 < y then fb y * ∑' l : ℕ,
        ξ l * y⁻¹ ^ l else 0)) = (bealieuGammaMeasure m Ω lam).map (shiftedSNRProd K) ∧
      ProbabilityTheory.cdf (volume.withDensity (fun y : ℝ ↦ ENNReal.ofReal (if 0 < y then
        fb y * ∑' l : ℕ, ξ l * y⁻¹ ^ l else 0))) =
      ProbabilityTheory.cdf ((bealieuGammaMeasure m Ω lam).map (shiftedSNRProd K)) := by
  let f : ℝ → ℝ := fun y ↦ fb y * ∑' l : ℕ, ξ l * y⁻¹ ^ l
  let g : ℝ → ℝ := fun y ↦ if 0 < y then f y else 0
  have hgm : Measurable g := Measurable.ite (measurableSet_lt measurable_const measurable_id)
    (hfb_meas.mul (Measurable.tsum fun l ↦ measurable_const.mul (measurable_id.inv.pow_const l)))
    measurable_const
  have hgnn (y : ℝ) : 0 ≤ g y := by
    dsimp only [g]; split_ifs with hy; exacts [hf_nn y hy, le_rfl]
  have hind (n : ℕ) : (fun y : ℝ ↦ g y * y⁻¹ ^ n) =
      Set.indicator (Set.Ioi 0) (fun y : ℝ ↦ y⁻¹ ^ n * f y) := by
    ext y; dsimp only [g, Set.indicator]; by_cases hy : 0 < y <;> simp [hy, mul_comm]
  exact shiftedSNRProd_law_unique_of_invMoment hm hΩ hlam K
    (μ := volume.withDensity fun y ↦ ENNReal.ofReal (g y))
    (by rw [ae_withDensity_iff hgm.ennreal_ofReal]; filter_upwards with y hy; by_contra hle
        exact hy (by simp only [g, ite_eq_right_iff.mpr (absurd · hle), ENNReal.ofReal_zero]))
    (fun n ↦ by
      rw [TauCeti.Probability.integrable_withDensity_ofReal_iff hgm.aemeasurable (.of_forall hgnn)]
      simpa only [smul_eq_mul, hind n] using (integrable_indicator_iff measurableSet_Ioi).mpr
        (hf_int n))
    (fun n ↦ by
      rw [TauCeti.Probability.integral_withDensity_ofReal hgm.aemeasurable (.of_forall hgnn),
        show (fun y : ℝ ↦ g y • y⁻¹ ^ n) = _ from hind n, integral_indicator measurableSet_Ioi]
      exact (hmatch n).trans (hsum_eq n))

/-! ### Section 5: Truncated Approximation, Theorem 2, Moment Matching, and Remark 1 -/
/-- Monomial vector of inverse powers `y_N = [1, y⁻¹, …, y⁻ᴺ]ᵀ`. -/
def invPowVec (N : ℕ) (y : ℝ) : Fin (N + 1) → ℝ := fun i ↦ y⁻¹ ^ (i : ℕ)
/-- Unfolding formula for `invPowVec`. -/
theorem invPowVec_def (N : ℕ) (y : ℝ) : invPowVec N y = fun i : Fin (N + 1) ↦ y⁻¹ ^ (i : ℕ) := (rfl)
@[simp, grind =] theorem invPowVec_apply (N : ℕ) (y : ℝ) (i : Fin (N + 1)) :
    invPowVec N y i = y⁻¹ ^ (i : ℕ) := (rfl)
/-- The `(N + 1) × (N + 1)` Hankel matrix `A_N = [ν_{i + j}]_{0 ≤ i, j ≤ N}`. -/
def hankelInvMomentMatrix (ν : ℕ → ℝ) (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  hankelMatrix ν (N + 1)
/-- Unfolding formula for `hankelInvMomentMatrix`. -/
theorem hankelInvMomentMatrix_def (ν : ℕ → ℝ) (N : ℕ) :
    hankelInvMomentMatrix ν N = hankelMatrix ν (N + 1) := (rfl)
@[simp, grind =] theorem hankelInvMomentMatrix_apply (ν : ℕ → ℝ) (N : ℕ) (i j : Fin (N + 1)) :
    hankelInvMomentMatrix ν N i j = ν ((i : ℕ) + (j : ℕ)) := (rfl)
/-- Direct inverse-moment matching coefficient vector `ξ_N = A_N⁻¹ α_N`. -/
def directMatchCoeff (ν α : ℕ → ℝ) (N : ℕ) : Fin (N + 1) → ℝ :=
  (hankelMatrix ν (N + 1))⁻¹ *ᵥ (fun i : Fin (N + 1) ↦ α i)
/-- Unfolding formula for `directMatchCoeff`. -/
theorem directMatchCoeff_def (ν α : ℕ → ℝ) (N : ℕ) :
    directMatchCoeff ν α N = (hankelMatrix ν (N + 1))⁻¹ *ᵥ (fun i : Fin (N + 1) ↦ α i) := (rfl)
/-- Orthonormal coordinate `η_l = c_lᵀ α_l` in the Gram–Schmidt inverse-moment basis. -/
def orthoCoord (ν α : ℕ → ℝ) (l : ℕ) : ℝ := hankelOrthoVec ν l ⬝ᵥ (fun i : Fin (l + 1) ↦ α i)
/-- Unfolding formula for `orthoCoord`. -/
theorem orthoCoord_def (ν α : ℕ → ℝ) (l : ℕ) :
    orthoCoord ν α l = hankelOrthoVec ν l ⬝ᵥ (fun i : Fin (l + 1) ↦ α i) := (rfl)
/-- Degree-`N` truncated inverse-moment matching PDF approximation `f̃_N(y) = f_b(y) ξ_Nᵀ y_N`. -/
def approxPDF (fb : ℝ → ℝ) (ν α : ℕ → ℝ) (N : ℕ) (y : ℝ) : ℝ :=
  fb y * (directMatchCoeff ν α N ⬝ᵥ invPowVec N y)
/-- Unfolding formula for `approxPDF`. -/
theorem approxPDF_def (fb : ℝ → ℝ) (ν α : ℕ → ℝ) (N : ℕ) (y : ℝ) :
    approxPDF fb ν α N y = fb y * (directMatchCoeff ν α N ⬝ᵥ invPowVec N y) := (rfl)
/-- Positive definiteness of `hankelInvMomentMatrix` for a measure `μ` with `y⁻¹ ^ i ∈ L^2(μ)`. -/
theorem posDef_hankelInvMomentMatrix {μ : Measure ℝ} {N : ℕ}
    (hmem : ∀ i : Fin (N + 1), MemLp (fun y : ℝ ↦ y⁻¹ ^ (i : ℕ)) 2 μ)
    (hsupp : ∀ S : Finset ℝ, S.card < N + 1 → ¬ (∀ᵐ y ∂μ, y⁻¹ ∈ S)) :
    (hankelInvMomentMatrix (fun k ↦ ∫ y : ℝ, y⁻¹ ^ k ∂μ) N).PosDef :=
  MeasureTheory.posDef_hankelMatrix_of_memLp (g := fun y : ℝ ↦ y⁻¹) hmem hsupp
/-- Linear system `A_N *ᵥ ξ_N = α_N` for `directMatchCoeff`. -/
theorem hankelInvMomentMatrix_mulVec_directMatchCoeff {ν α : ℕ → ℝ} {N : ℕ}
    (hpos : (hankelInvMomentMatrix ν N).PosDef) :
    hankelInvMomentMatrix ν N *ᵥ directMatchCoeff ν α N = fun i : Fin (N + 1) ↦ α i := by
  have hdet : IsUnit (hankelMatrix ν (N + 1)).det := (Matrix.isUnit_iff_isUnit_det _).mp hpos.isUnit
  rw [hankelInvMomentMatrix_def, directMatchCoeff_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
/-- Recursive inverse block update `A_{l+1}⁻¹ = pad(A_l⁻¹) + c_{l+1} c_{l+1}ᵀ`. -/
theorem inv_hankelInvMomentMatrix_succ {ν : ℕ → ℝ} {l : ℕ}
    (hpos : (hankelInvMomentMatrix ν (l + 1)).PosDef) : (hankelInvMomentMatrix ν (l + 1))⁻¹ =
      (Matrix.fromBlocks (hankelInvMomentMatrix ν l)⁻¹ (0 : Matrix (Fin (l + 1)) Unit ℝ)
        (0 : Matrix Unit (Fin (l + 1)) ℝ) (0 : Matrix Unit Unit ℝ)).submatrix
          (TauCeti.finSumUnitEquiv (l + 1)).symm (TauCeti.finSumUnitEquiv (l + 1)).symm +
        Matrix.vecMulVec (hankelOrthoVec ν (l + 1)) (hankelOrthoVec ν (l + 1)) :=
  MeasureTheory.inv_hankelMatrix_succ hpos
/-- Orthonormal sum expansion `ξ_N = ∑_{l=0}^N η_l • pad(c_l)` (App. D). -/
theorem directMatchCoeff_eq_sum_ortho {ν α : ℕ → ℝ} {N : ℕ}
    (hpos : (hankelInvMomentMatrix ν N).PosDef) : directMatchCoeff ν α N =
      ∑ l : Fin (N + 1), orthoCoord ν α l.1 • hankelPadVec (n := N + 1) (hankelOrthoVec ν l.1) := by
  rw [directMatchCoeff_def, MeasureTheory.inv_hankelMatrix_mulVec_eq_sum_hankelOrthoVec hpos]; rfl
/-- Incremental update `e_{N+1} = ξ_{N+1} - pad(ξ_N) = η_{N+1} • c_{N+1}` (App. D). -/
theorem directMatchCoeff_succ_sub_pad {ν α : ℕ → ℝ} {N : ℕ}
    (hpos : (hankelInvMomentMatrix ν (N + 1)).PosDef) :
    directMatchCoeff ν α (N + 1) - hankelPadVec (n := N + 2) (directMatchCoeff ν α N) =
      orthoCoord ν α (N + 1) • hankelOrthoVec ν (N + 1) := by
  have hpos_N := MeasureTheory.posDef_hankelMatrix_of_le (m := N + 1) (by omega) hpos
  rw [directMatchCoeff_eq_sum_ortho hpos, Fin.sum_univ_castSucc, Fin.val_last,
    hankelPadVec_self, directMatchCoeff_eq_sum_ortho hpos_N]
  have hpad : hankelPadVec (n := N + 2) (∑ l : Fin (N + 1), orthoCoord ν α l.1 •
      hankelPadVec (n := N + 1) (hankelOrthoVec ν l.1)) =
      ∑ l : Fin (N + 1), orthoCoord ν α l.1 • hankelPadVec (n := N + 2) (hankelOrthoVec ν l.1) := by
    ext i; by_cases hi : (i : ℕ) < N + 1
    · rw [hankelPadVec_apply_of_lt _ hi, Finset.sum_apply, Finset.sum_apply]
      refine Finset.sum_congr rfl fun l _ ↦ ?_; simp only [Pi.smul_apply, smul_eq_mul]; congr 1
      by_cases hli : (i : ℕ) < l.1 + 1; · simp [hankelPadVec_apply_of_lt, hli]
      · simp [hankelPadVec_apply_of_le, Nat.le_of_not_lt hli]
    · rw [hankelPadVec_apply_of_le _ (Nat.le_of_not_lt hi), Finset.sum_apply]
      exact (Finset.sum_eq_zero fun l _ ↦ by simp only [Pi.smul_apply, smul_eq_mul,
        hankelPadVec_apply_of_le _ (by omega : l.1 + 1 ≤ (i : ℕ)), mul_zero]).symm
  rw [hpad]; simp [Fin.val_castSucc]
private lemma hankelPadVec_dotProduct_invPowVec {l N : ℕ} (hlN : l ≤ N) (u : Fin (l + 1) → ℝ)
    (y : ℝ) : (hankelPadVec (n := N + 1) u) ⬝ᵥ invPowVec N y = u ⬝ᵥ invPowVec l y := by
  simp only [dotProduct, invPowVec_apply]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image
      (Fin.castLE (by omega : l + 1 ≤ N + 1)))) fun i _ hi ↦ by
      rw [hankelPadVec_apply_of_le _ (Nat.le_of_not_lt fun h ↦
        hi (Finset.mem_image.mpr ⟨⟨i.1, h⟩, Finset.mem_univ _, Fin.ext rfl⟩)), zero_mul],
    Finset.sum_image fun _ _ _ _ h ↦ Fin.castLE_injective _ h]; simp [hankelPadVec_castLE]
/-- **Theorem 2**: recursive orthonormal reformulation `f̃_N(y) = f_b(y) ∑ η_l (c_lᵀ y_l)`. -/
theorem approxPDF_eq_sum_ortho (fb : ℝ → ℝ) {ν α : ℕ → ℝ} {N : ℕ}
    (hpos : (hankelInvMomentMatrix ν N).PosDef) (y : ℝ) : approxPDF fb ν α N y =
      fb y * ∑ l : Fin (N + 1), orthoCoord ν α l.1 * (hankelOrthoVec ν l.1 ⬝ᵥ invPowVec l.1 y) := by
  rw [approxPDF_def, directMatchCoeff_eq_sum_ortho hpos, sum_dotProduct]; congr 1
  exact Finset.sum_congr rfl fun l _ ↦ by
    rw [smul_dotProduct, smul_eq_mul, hankelPadVec_dotProduct_invPowVec (Nat.lt_succ_iff.mp l.2)]
/-- **Finite inverse-moment matching**: integrating `y⁻¹ ^ n * (ξ_Nᵀ y_N)` against a base measure
`μ` with inverse moments `ν k = ∫ y⁻¹ ^ k dμ` reproduces `α n` for all `n ≤ N`. -/
theorem integral_inv_pow_approxPDF_eq {μ : Measure ℝ} {α : ℕ → ℝ} {N : ℕ}
    (hint : ∀ k ≤ 2 * N, Integrable (fun y : ℝ ↦ y⁻¹ ^ k) μ)
    (hpos : (hankelInvMomentMatrix (fun k ↦ ∫ y : ℝ, y⁻¹ ^ k ∂μ) N).PosDef)
    {n : ℕ} (hn : n ≤ N) : ∫ y : ℝ, y⁻¹ ^ n *
      (directMatchCoeff (fun k ↦ ∫ y : ℝ, y⁻¹ ^ k ∂μ) α N ⬝ᵥ invPowVec N y) ∂μ = α n := by
  set ν : ℕ → ℝ := fun k ↦ ∫ y : ℝ, y⁻¹ ^ k ∂μ; set ξ := directMatchCoeff ν α N
  have hexp y : y⁻¹ ^ n * (ξ ⬝ᵥ invPowVec N y) = ∑ j : Fin (N + 1), y⁻¹ ^ (n + j.1) * ξ j := by
    simp only [dotProduct, invPowVec_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_add]; ring
  simp_rw [hexp]; rw [integral_finsetSum _ fun j _ ↦ (hint (n + j.1) (by omega)).mul_const (ξ j)]
  simpa only [integral_mul_const, Matrix.mulVec, dotProduct, hankelInvMomentMatrix_apply] using
    congrFun (hankelInvMomentMatrix_mulVec_directMatchCoeff (α := α) hpos) ⟨n, Nat.lt_succ_of_le hn⟩
/-- Identification of the `l`-th Hankel orthogonal polynomial on `y ↦ y⁻¹` with `c_lᵀ y_l`. -/
theorem hankelOrthoFun_inv_eq_dotProduct (ν : ℕ → ℝ) (l : ℕ) (y : ℝ) :
    hankelOrthoFun ν (fun x : ℝ ↦ x⁻¹) l y = hankelOrthoVec ν l ⬝ᵥ invPowVec l y := by
  rw [hankelOrthoFun_apply, dotProduct]; rfl
/-- **Remark 1**: `y ↦ c_lᵀ y_l` (`0 ≤ l ≤ N`) form an orthonormal system in `L^2(μ)`. -/
theorem orthonormal_invPoly {μ : Measure ℝ} {N : ℕ}
    (hmem : ∀ i : Fin (N + 1), MemLp (fun y : ℝ ↦ y⁻¹ ^ (i : ℕ)) 2 μ)
    (hpos : (hankelInvMomentMatrix (fun k ↦ ∫ y : ℝ, y⁻¹ ^ k ∂μ) N).PosDef) :
    Orthonormal ℝ fun l : Fin (N + 1) ↦ hankelOrthoLp (g := fun y : ℝ ↦ y⁻¹)
      (fun k ↦ ∫ y : ℝ, y⁻¹ ^ k ∂μ) l.1 (fun i ↦ hmem (Fin.castLE (by omega) i)) :=
  MeasureTheory.orthonormal_hankelOrthoFun hmem hpos
end Papers.arxiv_2209_10946
end
