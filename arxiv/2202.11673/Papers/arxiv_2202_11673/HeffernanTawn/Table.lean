module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stan Tendijck, Jonathan Tawn, Philip
   Jonathan, "Extremal Characteristics of Conditional Models", arXiv:2202.11673 (v1),
   https://arxiv.org/abs/2202.11673, DOI: https://doi.org/10.1007/s10687-022-00453-7. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_11673.HeffernanTawn.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Heffernan--Tawn Model: Table 1 Classification ($\alpha \in (0, 1)$) and Qualitative Properties

This module formalizes the characteristic equation `(\ref{c0})` for $c_0 \in (0, 1/\alpha)$ and
$c = \max\{1, c_0\}$, Rows 1--4 of Table 1, and the qualitative
monotonicity and negative-association findings from Section 4 of
Tendijck, Tawn, and Jonathan (`arXiv:2202.11673v1`), under standard Lean axioms. (The boundary
$\alpha = 0$ regimes of Rows 5--7 are formalized in
`Papers.arxiv_2202_11673.HeffernanTawn.TableBoundary`.)

## Main declarations

- `Papers.arxiv_2202_11673.htC0EquationLHS`: left-hand side
  $\gamma(1 - \alpha t)^{\delta - 1}(\delta - 1 + \alpha t)$ of equation `(\ref{c0})`.
- `Papers.arxiv_2202_11673.existsUnique_htC0`: existence and uniqueness of $c_0 \in (0, 1/\alpha)$
  solving `(\ref{c0})` when $\alpha \in (0, 1)$, $\gamma > 0$, and $\delta > 1$.
- `Papers.arxiv_2202_11673.htC0`, `Papers.arxiv_2202_11673.htC0_mem_Ioo`,
  `Papers.arxiv_2202_11673.htC0_eq`, `Papers.arxiv_2202_11673.htC0_le_one_iff`: unique root
  $c_0$ and criterion for $c_0 \le 1$.
- `Papers.arxiv_2202_11673.htC`, `Papers.arxiv_2202_11673.one_le_htC`,
  `Papers.arxiv_2202_11673.htC_lt_inv_alpha`: threshold parameter $c = \max\{1, c_0\} \in
  [1, 1/\alpha)$.
- `Papers.arxiv_2202_11673.table1_row1` through `Papers.arxiv_2202_11673.table1_row4`:
  Rows 1--4 of Table 1.
- `Papers.arxiv_2202_11673.htTable1Eta`, `Papers.arxiv_2202_11673.ht_table1_eta_mono_alpha`,
  `Papers.arxiv_2202_11673.ht_table1_eta_mono_beta`,
  `Papers.arxiv_2202_11673.ht_exists_pos_alpha_beta_eta_lt_half`: monotonicity of $\eta$ in
  $\alpha$ and $\beta$, and witness with $\alpha, \beta > 0$ and $\eta < 1/2$.

## Source correspondence

Cited from `paper3_extremes.tex` (`arXiv:2202.11673v1`):
- Section 4 (, Eq. `(\ref{c0})`): `htC0EquationLHS`,
  `existsUnique_htC0`, `htC0`, `htC0_mem_Ioo`, `htC0_eq`, `htC0_le_one_iff`, `htC`,
  `one_le_htC`, `htC_lt_inv_alpha`.
- Section 4 (, Table `\ref{table_HT_prm}`, rows 1--4): `table1_row1`,
  `table1_row2`, `table1_row3`, `table1_row4`.
- Section 4 (, qualitative findings): `htTable1Eta`,
  `ht_table1_eta_mono_alpha`, `ht_table1_eta_mono_beta`, `ht_exists_pos_alpha_beta_eta_lt_half`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology TauCeti.Probability
open scoped ENNReal

namespace Papers.arxiv_2202_11673

/-! ### 1. Asymptotic logarithmic envelope and integral helpers -/

private lemma tendsto_log_linear_div_self {A B : ℝ} (hA : 0 ≤ A) (hB : 0 < B) :
    Tendsto (fun u : ℝ ↦ Real.log (A * u + B) / u) atTop (𝓝 0) := by
  have hlim_lo : Tendsto (fun u : ℝ ↦ Real.log B / u) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hlim_hi : Tendsto (fun u : ℝ ↦ Real.log ((A + B) * u) / u) atTop (𝓝 0) := by
    have hlog_u : Tendsto (fun u : ℝ ↦ Real.log u / u) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have hsum := ((tendsto_const_nhds (x := Real.log (A + B))).div_atTop tendsto_id).add hlog_u
    rw [zero_add] at hsum
    refine hsum.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun u hu ↦ ?_)
    dsimp only [id_eq]
    rw [Real.log_mul (by positivity) hu.ne', add_div]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_lo hlim_hi ?_ ?_
  · refine (eventually_ge_atTop (1 : ℝ)).mono fun u hu ↦ div_le_div_of_nonneg_right
      (Real.log_le_log hB (le_add_of_nonneg_left (mul_nonneg hA (by linarith)))) (by linarith)
  · refine (eventually_ge_atTop (1 : ℝ)).mono fun u hu ↦ div_le_div_of_nonneg_right
      (Real.log_le_log (by positivity) (by nlinarith)) (by linarith)

private lemma tendsto_neg_div_log_of_envelope {s : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hub : ∀ ε > 0, ∃ A ≥ 0, ∃ B > 0, ∀ᶠ u in atTop,
      s u ≤ (A * u + B) * Real.exp (-(c - ε) * u))
    (hlb : ∀ ε > 0, ∃ η₀ > 0, ∀ᶠ u in atTop,
      (η₀ * u) * Real.exp (-(c + ε) * u) ≤ s u) :
    Tendsto (fun u : ℝ ↦ (-u) / Real.log (s u)) atTop (𝓝 c⁻¹) := by
  have hden_lim : Tendsto (fun u : ℝ ↦ (-Real.log (s u)) / u) atTop (𝓝 c) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    set ε : ℝ := min (c / 2) (δ / 3)
    have hε : 0 < ε := by positivity
    obtain ⟨A, hA, B, hB, hev_ub⟩ := hub ε hε
    obtain ⟨η₀, hη₀, hev_lb⟩ := hlb ε hε
    have hlog_η : Tendsto (fun u : ℝ ↦ Real.log (η₀ * u) / u) atTop (𝓝 0) := by
      have hlog_u : Tendsto (fun u : ℝ ↦ Real.log u / u) atTop (𝓝 0) := by
        simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      have hsum := ((tendsto_const_nhds (x := Real.log η₀)).div_atTop tendsto_id).add hlog_u
      rw [zero_add] at hsum
      refine hsum.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun u hu ↦ ?_)
      dsimp only [id_eq]
      rw [Real.log_mul hη₀.ne' hu.ne', add_div]
    have hev_all := (eventually_gt_atTop (0 : ℝ)).and (hev_ub.and (hev_lb.and
      (((tendsto_log_linear_div_self hA hB).eventually (Iio_mem_nhds hε)).and
        (hlog_η.eventually (Ioi_mem_nhds (neg_lt_zero.mpr hε))))))
    rw [eventually_atTop] at hev_all
    obtain ⟨U, hU⟩ := hev_all
    refine ⟨U, fun u hu ↦ ?_⟩
    obtain ⟨hu_pos, hub_u, hlb_u, hlogAB_lt, hlogη_gt⟩ := hU u hu
    have hAB_pos : 0 < A * u + B := by positivity
    have hηu_pos : 0 < η₀ * u := mul_pos hη₀ hu_pos
    have hs_pos : 0 < s u := lt_of_lt_of_le (mul_pos hηu_pos (Real.exp_pos _)) hlb_u
    have h1 := Real.log_le_log (mul_pos hηu_pos (Real.exp_pos _)) hlb_u
    rw [Real.log_mul hηu_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at h1
    have h2 := Real.log_le_log hs_pos hub_u
    rw [Real.log_mul hAB_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at h2
    have hlo : (c - ε) - Real.log (A * u + B) / u ≤ (-Real.log (s u)) / u := by
      rw [sub_div' hu_pos.ne']
      exact div_le_div_of_nonneg_right (by linarith) hu_pos.le
    have hhi : (-Real.log (s u)) / u ≤ (c + ε) - Real.log (η₀ * u) / u := by
      rw [sub_div' hu_pos.ne']
      exact div_le_div_of_nonneg_right (by linarith) hu_pos.le
    rw [Real.dist_eq, abs_lt]
    have hε_δ : 2 * ε < δ := by
      have : ε ≤ δ / 3 := min_le_right _ _
      linarith
    exact ⟨by linarith, by linarith⟩
  refine (hden_lim.inv₀ hc.ne').congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), hden_lim.eventually (lt_mem_nhds hc)] with
    u hu_pos hpos
  have hlog_ne : Real.log (s u) ≠ 0 := fun h0 ↦ by
    rw [h0, neg_zero, zero_div] at hpos
    exact lt_irrefl 0 hpos
  field_simp [hu_pos.ne', hlog_ne]

private lemma integrableOn_htIntegrand {γ δ u α β : ℝ} (hγ : 0 ≤ γ) :
    IntegrableOn
      (fun x ↦ weibullTailSurvival γ δ ((u - α * x) / x ^ β) * laplacePDFReal 0 1 x)
      (Set.Ioi u) :=
  (integrableOn_laplacePDFReal_Ioi).bdd_mul
    ((measurable_weibullTailSurvival γ δ).comp (by fun_prop)).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (weibullTailSurvival_nonneg _ _ _)]
      exact weibullTailSurvival_le_one hγ _)

private lemma integral_Ioi_laplacePDFReal_std {a : ℝ} (ha : 0 ≤ a) :
    ∫ x in Set.Ioi a, laplacePDFReal 0 1 x = Real.exp (-a) / 2 := by
  rw [integral_laplacePDFReal_Ioi zero_lt_one ha]
  simp

private lemma integral_Ioi_weibull_le_exp {γ δ u α β a : ℝ} (hγ0 : 0 ≤ γ)
    (hua : u ≤ a) (ha : 0 ≤ a) :
    ∫ x in Set.Ioi a,
        weibullTailSurvival γ δ ((u - α * x) / x ^ β) * laplacePDFReal 0 1 x ≤
      Real.exp (-a) / 2 := by
  calc
    ∫ x in Set.Ioi a,
        weibullTailSurvival γ δ ((u - α * x) / x ^ β) * laplacePDFReal 0 1 x
        ≤ ∫ x in Set.Ioi a, laplacePDFReal 0 1 x :=
          setIntegral_mono_on ((integrableOn_htIntegrand hγ0).mono_set (Set.Ioi_subset_Ioi hua))
            integrableOn_laplacePDFReal_Ioi measurableSet_Ioi fun x _ ↦
            mul_le_of_le_one_left (laplacePDFReal_nonneg 0 1 x) (weibullTailSurvival_le_one hγ0 _)
    _ = Real.exp (-a) / 2 := integral_Ioi_laplacePDFReal_std ha

private lemma ht_surv_eventually_eq {π : Measure (ℝ × ℝ)} {α β γ δ u₀ : ℝ}
    (h : IsExactHTModel π α β γ δ u₀) :
    ∀ᶠ u : ℝ in atTop,
      π.real (Set.Ioi u ×ˢ Set.Ioi u) =
        ∫ x in Set.Ioi u,
          weibullTailSurvival γ δ ((u - α * x) / x ^ β) * laplacePDFReal 0 1 x :=
  (eventually_ge_atTop u₀).mono fun u hu ↦ isExactHTModel_real_Ioi_prod_Ioi h hu u

private lemma split_integral_Ioi_at {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ioi a)) :
    ∫ x in Set.Ioi a, f x = (∫ x in Set.Ioc a b, f x) + (∫ x in Set.Ioi b, f x) := by
  rw [← Set.Ioc_union_Ioi_eq_Ioi hab, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hf.mono_set Set.Ioc_subset_Ioi_self) (hf.mono_set (Set.Ioi_subset_Ioi hab))]

private lemma integral_Ioc_const_le {a b C : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf_int : IntegrableOn f (Set.Ioc a b)) (hf_le : ∀ x ∈ Set.Ioc a b, f x ≤ C) :
    ∫ x in Set.Ioc a b, f x ≤ C * (b - a) := by
  have hvol_lt : volume (Set.Ioc a b) < ⊤ := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
  calc
    ∫ x in Set.Ioc a b, f x ≤ ∫ _ in Set.Ioc a b, C :=
      setIntegral_mono_on hf_int (integrableOn_const (hs := hvol_lt.ne)) measurableSet_Ioc hf_le
    _ = C * (b - a) := by
      rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hab), mul_comm]

private lemma le_integral_Ioo_const {a b C : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf_int : IntegrableOn f (Set.Ioo a b)) (hf_ge : ∀ x ∈ Set.Ioo a b, C ≤ f x) :
    C * (b - a) ≤ ∫ x in Set.Ioo a b, f x := by
  have hvol_lt : volume (Set.Ioo a b) < ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top
  calc
    C * (b - a) = ∫ _ in Set.Ioo a b, C := by
      rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hab), mul_comm]
    _ ≤ ∫ x in Set.Ioo a b, f x :=
      setIntegral_mono_on (integrableOn_const (hs := hvol_lt.ne)) hf_int measurableSet_Ioo hf_ge

private lemma integral_Ioo_le_integral_Ioi {a b c : ℝ} (hac : a ≤ c) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ioi a)) (hf_nonneg : ∀ x : ℝ, 0 ≤ f x) :
    ∫ x in Set.Ioo c b, f x ≤ ∫ x in Set.Ioi a, f x :=
  setIntegral_mono_set hf (Eventually.of_forall hf_nonneg)
    (Eventually.of_forall fun _ hx ↦ lt_of_le_of_lt hac hx.1)

/-! ### 2. Characteristic equation `(\ref{c0})` and threshold `c = max {1, c₀}` -/

/-- Left-hand side $\gamma(1 - \alpha t)^{\delta - 1}(\delta - 1 + \alpha t)$ of equation
`(\ref{c0})` for the mode parameter $c_0 \in (0, 1/\alpha)$. -/
noncomputable def htC0EquationLHS (α γ δ t : ℝ) : ℝ :=
  γ * (1 - α * t) ^ (δ - 1) * (δ - 1 + α * t)

/-- Definitional expansion of `htC0EquationLHS`. -/
theorem htC0EquationLHS_def (α γ δ t : ℝ) :
    htC0EquationLHS α γ δ t = γ * (1 - α * t) ^ (δ - 1) * (δ - 1 + α * t) := by
  rfl

private noncomputable def htC0Ratio (α γ δ t : ℝ) : ℝ :=
  γ * (t⁻¹ - α) ^ (δ - 1) * ((δ - 1) * t⁻¹ + α)

private lemma htC0EquationLHS_eq_rpow_mul_ratio {α γ δ t : ℝ} (hα0 : 0 < α) (ht0 : 0 < t)
    (ht1 : t < α⁻¹) :
    htC0EquationLHS α γ δ t = t ^ δ * htC0Ratio α γ δ t := by
  rw [htC0EquationLHS_def]
  dsimp only [htC0Ratio]
  have hα_lt_tinv : α < t⁻¹ := (lt_inv_comm₀ ht0 hα0).mp ht1
  have hsub_pos : 0 < t⁻¹ - α := sub_pos.mpr hα_lt_tinv
  have h1 : 1 - α * t = t * (t⁻¹ - α) := by
    field_simp [ht0.ne']
  have h2 : δ - 1 + α * t = t * ((δ - 1) * t⁻¹ + α) := by
    field_simp [ht0.ne']
  have hpow : t ^ δ = t ^ (δ - 1) * t := by
    have hadd : t ^ (δ - 1) * t ^ (1 : ℝ) = t ^ (δ - 1 + 1) :=
      (Real.rpow_add ht0 (δ - 1) 1).symm
    simpa [Real.rpow_one, sub_add_cancel] using hadd.symm
  rw [h1, h2, Real.mul_rpow ht0.le hsub_pos.le, hpow]
  ring

private lemma strictAntiOn_htC0Ratio {α γ δ : ℝ} (hα0 : 0 < α) (hγ : 0 < γ) (hδ : 1 < δ) :
    StrictAntiOn (htC0Ratio α γ δ) (Set.Ioo (0 : ℝ) α⁻¹) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  dsimp only [htC0Ratio]
  have hinv_lt : t₂⁻¹ < t₁⁻¹ := inv_strictAnti₀ ht₁.1 hlt
  have hα_lt_t₂ : α < t₂⁻¹ := (lt_inv_comm₀ ht₂.1 hα0).mp ht₂.2
  have hsub2_pos : 0 < t₂⁻¹ - α := sub_pos.mpr hα_lt_t₂
  have hsub1_pos : 0 < t₁⁻¹ - α := by linarith
  have hpow_lt : (t₂⁻¹ - α) ^ (δ - 1) < (t₁⁻¹ - α) ^ (δ - 1) :=
    Real.rpow_lt_rpow hsub2_pos.le (sub_lt_sub_right hinv_lt α) (sub_pos.mpr hδ)
  have hlin2_pos : 0 < (δ - 1) * t₂⁻¹ + α := by
    have : 0 < (δ - 1) * t₂⁻¹ := mul_pos (sub_pos.mpr hδ) (inv_pos.mpr ht₂.1)
    linarith
  have hlin_lt : (δ - 1) * t₂⁻¹ + α < (δ - 1) * t₁⁻¹ + α := by
    nlinarith [sub_pos.mpr hδ]
  exact mul_lt_mul' (mul_le_mul_of_nonneg_left hpow_lt.le hγ.le) hlin_lt hlin2_pos.le
    (mul_pos hγ (Real.rpow_pos_of_pos hsub1_pos _))

private lemma continuousOn_htC0Ratio {α γ δ : ℝ} (hδ : 1 < δ) :
    ContinuousOn (htC0Ratio α γ δ) (Set.Ioo (0 : ℝ) α⁻¹) := by
  refine (continuousOn_const.mul ?_).mul ?_
  · refine ContinuousOn.rpow_const ?_ fun _ _ ↦ Or.inr (sub_pos.mpr hδ).le
    exact (continuousOn_id.inv₀ fun (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) α⁻¹) ↦ ht.1.ne').sub
      continuousOn_const
  · exact (continuousOn_const.mul
      (continuousOn_id.inv₀ fun (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) α⁻¹) ↦ ht.1.ne')).add
      continuousOn_const

/-- Existence and uniqueness of the root $c_0 \in (0, 1/\alpha)$ of equation `(\ref{c0})`:
$\gamma(1 - \alpha c_0)^{\delta - 1}(\delta - 1 + \alpha c_0) = c_0^\delta$. -/
theorem existsUnique_htC0 {α γ δ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) (hδ : 1 < δ) :
    ∃! c₀ ∈ Set.Ioo (0 : ℝ) α⁻¹, htC0EquationLHS α γ δ c₀ = c₀ ^ δ := by
  have hδ1_pos : 0 < δ - 1 := sub_pos.mpr hδ
  have hratio_iff : ∀ t ∈ Set.Ioo (0 : ℝ) α⁻¹,
      htC0EquationLHS α γ δ t = t ^ δ ↔ htC0Ratio α γ δ t = 1 := by
    intro t ht
    rw [htC0EquationLHS_eq_rpow_mul_ratio hα0 ht.1 ht.2]
    refine ⟨fun heq ↦ mul_left_cancel₀ (Real.rpow_pos_of_pos ht.1 δ).ne' (by simpa using heq),
      fun heq ↦ by rw [heq, mul_one]⟩
  set M : ℝ := γ * ((2 * δ - 1) * α)
  have hM_pos : 0 < M := mul_pos hγ (mul_pos (by linarith) hα0)
  set ε : ℝ := min (α / 2) ((1 / M) ^ (1 / (δ - 1)))
  have hε_pos : 0 < ε := by positivity
  have hε_lt_α : ε < α := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hα0)
  set b : ℝ := (α + ε)⁻¹
  have hb_pos : 0 < b := inv_pos.mpr (by linarith)
  have hb_lt_αinv : b < α⁻¹ := inv_strictAnti₀ hα0 (by linarith)
  have hb_ratio_le : htC0Ratio α γ δ b ≤ 1 := by
    dsimp only [htC0Ratio, b]
    rw [inv_inv, add_sub_cancel_left]
    have hpow_le : ε ^ (δ - 1) ≤ 1 / M := by
      calc ε ^ (δ - 1)
          ≤ ((1 / M) ^ (1 / (δ - 1))) ^ (δ - 1) :=
            Real.rpow_le_rpow hε_pos.le (min_le_right _ _) hδ1_pos.le
        _ = 1 / M := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hδ1_pos.ne', Real.rpow_one]
    have hlin_le : (δ - 1) * (α + ε) + α ≤ (2 * δ - 1) * α := by nlinarith
    calc γ * ε ^ (δ - 1) * ((δ - 1) * (α + ε) + α)
        ≤ γ * (1 / M) * ((2 * δ - 1) * α) := by gcongr
      _ = M * (1 / M) := by dsimp only [M]; ring
      _ = 1 := mul_one_div_cancel hM_pos.ne'
  set K : ℝ := γ * α ^ (δ - 1) * (δ - 1)
  have hK_pos : 0 < K := by positivity
  set a : ℝ := min b (min (2 * α)⁻¹ K)
  have ha_pos : 0 < a := by positivity
  have hab : a ≤ b := min_le_left _ _
  have h2α_le_ainv : 2 * α ≤ a⁻¹ :=
    (le_inv_comm₀ ha_pos (by positivity)).mp (le_trans (min_le_right _ _) (min_le_left _ _))
  have hKinv_le_ainv : K⁻¹ ≤ a⁻¹ :=
    inv_anti₀ ha_pos (le_trans (min_le_right _ _) (min_le_right _ _))
  have ha_ratio_ge : 1 ≤ htC0Ratio α γ δ a := by
    dsimp only [htC0Ratio]
    have hpow_ge : α ^ (δ - 1) ≤ (a⁻¹ - α) ^ (δ - 1) :=
      Real.rpow_le_rpow hα0.le (by linarith) hδ1_pos.le
    have hlin_ge : (δ - 1) * K⁻¹ ≤ (δ - 1) * a⁻¹ + α := by
      nlinarith [mul_le_mul_of_nonneg_left hKinv_le_ainv hδ1_pos.le]
    calc (1 : ℝ)
        = K * K⁻¹ := (mul_inv_cancel₀ hK_pos.ne').symm
      _ = γ * α ^ (δ - 1) * ((δ - 1) * K⁻¹) := by dsimp only [K]; ring
      _ ≤ γ * (a⁻¹ - α) ^ (δ - 1) * ((δ - 1) * a⁻¹ + α) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpow_ge hγ.le) hlin_ge (by positivity)
            (mul_nonneg hγ.le (Real.rpow_nonneg (by linarith) _))
  have hIcc_sub : Set.Icc a b ⊆ Set.Ioo (0 : ℝ) α⁻¹ := fun _ ht ↦
    ⟨lt_of_lt_of_le ha_pos ht.1, lt_of_le_of_lt ht.2 hb_lt_αinv⟩
  obtain ⟨c₀, hc₀_mem, hc₀_ratio⟩ := intermediate_value_Icc' hab
    ((continuousOn_htC0Ratio hδ).mono hIcc_sub) ⟨hb_ratio_le, ha_ratio_ge⟩
  have hc₀_ioo := hIcc_sub hc₀_mem
  refine ⟨c₀, ⟨hc₀_ioo, (hratio_iff c₀ hc₀_ioo).mpr hc₀_ratio⟩, fun c₁ ⟨hc₁_ioo, hc₁_eq⟩ ↦ ?_⟩
  exact (strictAntiOn_htC0Ratio hα0 hγ hδ).injOn hc₁_ioo hc₀_ioo
    (((hratio_iff c₁ hc₁_ioo).mp hc₁_eq).trans hc₀_ratio.symm)

/-- The unique root $c_0 \in (0, 1/\alpha)$ of equation `(\ref{c0})`. -/
noncomputable def htC0 (α γ δ : ℝ) : ℝ :=
  Classical.epsilon (fun c₀ ↦ c₀ ∈ Set.Ioo (0 : ℝ) α⁻¹ ∧ htC0EquationLHS α γ δ c₀ = c₀ ^ δ)

private lemma htC0_spec {α γ δ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) (hδ : 1 < δ) :
    htC0 α γ δ ∈ Set.Ioo (0 : ℝ) α⁻¹ ∧
      htC0EquationLHS α γ δ (htC0 α γ δ) = (htC0 α γ δ) ^ δ :=
  Classical.epsilon_spec (existsUnique_htC0 hα0 hα1 hγ hδ).exists

/-- For $\alpha \in (0, 1)$, $\gamma > 0$, and $\delta > 1$, `htC0 α γ δ` lies in `(0, α⁻¹)`. -/
theorem htC0_mem_Ioo {α γ δ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) (hδ : 1 < δ) :
    htC0 α γ δ ∈ Set.Ioo (0 : ℝ) α⁻¹ :=
  (htC0_spec hα0 hα1 hγ hδ).1

/-- For $\alpha \in (0, 1)$, $\gamma > 0$, and $\delta > 1$, `htC0 α γ δ` solves equation
`(\ref{c0})`. -/
theorem htC0_eq {α γ δ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) (hδ : 1 < δ) :
    htC0EquationLHS α γ δ (htC0 α γ δ) = (htC0 α γ δ) ^ δ :=
  (htC0_spec hα0 hα1 hγ hδ).2

private lemma htC0Ratio_htC0 {α γ δ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hγ : 0 < γ) (hδ : 1 < δ) :
    htC0Ratio α γ δ (htC0 α γ δ) = 1 := by
  have hc₀_ioo := htC0_mem_Ioo hα0 hα1 hγ hδ
  have hc₀_eq := htC0_eq hα0 hα1 hγ hδ
  rw [htC0EquationLHS_eq_rpow_mul_ratio hα0 hc₀_ioo.1 hc₀_ioo.2] at hc₀_eq
  exact mul_left_cancel₀ (Real.rpow_pos_of_pos hc₀_ioo.1 δ).ne' (by simpa using hc₀_eq)

/-- Criterion for $c_0 \le 1$: `htC0 α γ δ ≤ 1` if and only if
$\gamma(1 - \alpha)^{\delta - 1}(\delta - 1 + \alpha) \le 1$. -/
theorem htC0_le_one_iff {α γ δ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) (hδ : 1 < δ) :
    htC0 α γ δ ≤ 1 ↔ γ * (1 - α) ^ (δ - 1) * (δ - 1 + α) ≤ 1 := by
  have hc₀_ioo := htC0_mem_Ioo hα0 hα1 hγ hδ
  have h1_ioo : (1 : ℝ) ∈ Set.Ioo (0 : ℝ) α⁻¹ := ⟨zero_lt_one, one_lt_inv₀ hα0 |>.mpr hα1⟩
  have hratio_1 : htC0Ratio α γ δ 1 = γ * (1 - α) ^ (δ - 1) * (δ - 1 + α) := by
    have h1eq := htC0EquationLHS_eq_rpow_mul_ratio (γ := γ) (δ := δ) hα0 h1_ioo.1 h1_ioo.2
    rw [htC0EquationLHS_def, Real.one_rpow, one_mul, mul_one] at h1eq
    exact h1eq.symm
  have hiff := ((strictAntiOn_htC0Ratio hα0 hγ hδ).le_iff_ge h1_ioo hc₀_ioo).symm
  rwa [htC0Ratio_htC0 hα0 hα1 hγ hδ, hratio_1] at hiff

/-- Threshold parameter $c = \max\{1, c_0\} \in [1, 1/\alpha)$ from Section 4 of
`arXiv:2202.11673v1`. -/
noncomputable def htC (α γ δ : ℝ) : ℝ :=
  max 1 (htC0 α γ δ)

/-- Definitional expansion of `htC`. -/
theorem htC_def (α γ δ : ℝ) : htC α γ δ = max 1 (htC0 α γ δ) := by
  rfl

/-- Lower bound $1 \le c$. -/
theorem one_le_htC (α γ δ : ℝ) : 1 ≤ htC α γ δ :=
  le_max_left 1 (htC0 α γ δ)

/-- Upper bound $c < 1/\alpha$ for $\alpha \in (0, 1)$, $\gamma > 0$, and $\delta > 1$. -/
theorem htC_lt_inv_alpha {α γ δ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) (hδ : 1 < δ) :
    htC α γ δ < α⁻¹ :=
  max_lt (one_lt_inv₀ hα0 |>.mpr hα1) (htC0_mem_Ioo hα0 hα1 hγ hδ).2

/-! ### 3. Objective function $\varphi(s)$ for Row 2 and its minimum at $c = \max\{1, c_0\}$ -/

private lemma mul_le_one_of_le_inv {α s : ℝ} (hα0 : 0 < α) (hs1 : s ≤ α⁻¹) :
    α * s ≤ 1 := by
  have h1 : s ≤ 1 / α := by simpa only [one_div] using hs1
  have h2 : s * α ≤ 1 := (le_div_iff₀ hα0).mp h1
  linarith

private lemma mul_lt_one_of_lt_inv {α s : ℝ} (hα0 : 0 < α) (hs1 : s < α⁻¹) :
    α * s < 1 := by
  have h1 : s < 1 / α := by simpa only [one_div] using hs1
  have h2 : s * α < 1 := (lt_div_iff₀ hα0).mp h1
  linarith

private lemma laplacePDFReal_std_of_pos {x : ℝ} (hx : 0 < x) :
    laplacePDFReal 0 1 x = (1 / 2) * Real.exp (-x) := by
  rw [laplacePDFReal_of_pos zero_lt_one]
  simp [abs_of_pos hx, one_div]

private lemma tendsto_self_mul_exp_neg_mul {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun u : ℝ ↦ u * Real.exp (-ε * u)) atTop (𝓝 0) := by
  have hcomp :=
    ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (tendsto_id.const_mul_atTop hε)).const_mul ε⁻¹
  rw [mul_zero] at hcomp
  refine hcomp.congr fun u ↦ ?_
  dsimp only [Function.comp_apply, id_eq]
  rw [pow_one]
  have h1 : ε⁻¹ * (ε * u * Real.exp (-(ε * u))) = (ε⁻¹ * ε) * (u * Real.exp (-ε * u)) := by
    ring_nf
  rw [h1, inv_mul_cancel₀ hε.ne', one_mul]

private noncomputable def htRow2Obj (α γ δ s : ℝ) : ℝ :=
  γ * (1 - α * s) ^ δ / s ^ (δ - 1) + s

private lemma htRow2Obj_pos {α γ δ s : ℝ} (hα0 : 0 < α) (hγ : 0 < γ) (hs0 : 0 < s)
    (hs1 : s ≤ α⁻¹) : 0 < htRow2Obj α γ δ s := by
  dsimp only [htRow2Obj]
  have h1αs : 0 ≤ 1 - α * s := sub_nonneg.mpr (mul_le_one_of_le_inv hα0 hs1)
  have hnum : 0 ≤ γ * (1 - α * s) ^ δ / s ^ (δ - 1) :=
    div_nonneg (mul_nonneg hγ.le (Real.rpow_nonneg h1αs _)) (Real.rpow_nonneg hs0.le _)
  linarith

private lemma htRow2Obj_inv_alpha {α γ δ : ℝ} (hα0 : 0 < α) (hδ : 1 < δ) :
    htRow2Obj α γ δ α⁻¹ = α⁻¹ := by
  dsimp only [htRow2Obj]
  rw [mul_inv_cancel₀ hα0.ne', sub_self, Real.zero_rpow (by linarith : δ ≠ 0), mul_zero,
    zero_div, zero_add]

private lemma htRow2Obj_eq_of_mem {α β γ δ u s : ℝ} (hα0 : 0 < α)
    (hβ1 : β < 1) (hδ : δ = (1 - β)⁻¹) (hu : 0 < u) (hs1 : 1 ≤ s) (hsα : s < α⁻¹) :
    weibullTailSurvival γ δ ((u - α * (s * u)) / (s * u) ^ β) * laplacePDFReal 0 1 (s * u) =
      (1 / 2) * Real.exp (-u * htRow2Obj α γ δ s) := by
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs1
  have hsu_pos : 0 < s * u := mul_pos hs_pos hu
  have h1mβ_pos : 0 < 1 - β := sub_pos.mpr hβ1
  have h1αs_pos : 0 < 1 - α * s := sub_pos.mpr (mul_lt_one_of_lt_inv hα0 hsα)
  have harg_pos : 0 < (u - α * (s * u)) / (s * u) ^ β :=
    div_pos (by nlinarith) (Real.rpow_pos_of_pos hsu_pos β)
  have harg_eq : (u - α * (s * u)) / (s * u) ^ β =
      u ^ (1 - β) * ((1 - α * s) / s ^ β) := by
    rw [Real.mul_rpow hs_pos.le hu.le]
    have hu_split : u / u ^ β = u ^ (1 - β) := by
      have hsub : u ^ (1 : ℝ) / u ^ β = u ^ (1 - β) := (Real.rpow_sub hu 1 β).symm
      simpa [Real.rpow_one] using hsub
    calc (u - α * (s * u)) / (s ^ β * u ^ β)
        = (u / u ^ β) * ((1 - α * s) / s ^ β) := by ring
      _ = u ^ (1 - β) * ((1 - α * s) / s ^ β) := by rw [hu_split]
  have hpow_eq : ((u - α * (s * u)) / (s * u) ^ β) ^ δ =
      u * ((1 - α * s) ^ δ / s ^ (δ - 1)) := by
    rw [harg_eq, Real.mul_rpow (Real.rpow_nonneg hu.le _)
      (div_nonneg h1αs_pos.le (Real.rpow_nonneg hs_pos.le β)),
      ← Real.rpow_mul hu.le,
      Real.div_rpow h1αs_pos.le (Real.rpow_nonneg hs_pos.le β),
      ← Real.rpow_mul hs_pos.le]
    have h1 : (1 - β) * δ = 1 := by
      rw [hδ, mul_inv_cancel₀ h1mβ_pos.ne']
    have h2 : β * δ = δ - 1 := by
      rw [hδ]
      field_simp [h1mβ_pos.ne']
      ring
    rw [h1, Real.rpow_one, h2]
  rw [weibullTailSurvival_of_pos harg_pos, hpow_eq, laplacePDFReal_std_of_pos hsu_pos]
  dsimp only [htRow2Obj]
  rw [mul_left_comm, ← Real.exp_add]
  congr 2
  ring

private lemma deriv_htRow2Obj {α γ δ s : ℝ} (hα0 : 0 < α)
    (hs : s ∈ Set.Ioo (0 : ℝ) α⁻¹) :
    deriv (htRow2Obj α γ δ) s = 1 - htC0Ratio α γ δ s := by
  have hs0 : 0 < s := hs.1
  have h1αs_pos : 0 < 1 - α * s := sub_pos.mpr (mul_lt_one_of_lt_inv hα0 hs.2)
  let f : ℝ → ℝ := fun t ↦ γ * ((1 - α * t) ^ δ * t ^ (1 - δ)) + t
  have hev : htRow2Obj α γ δ =ᶠ[𝓝 s] f := by
    filter_upwards [Ioi_mem_nhds hs0] with t ht
    dsimp only [htRow2Obj, f]
    have hneg : t ^ (1 - δ) = (t ^ (δ - 1))⁻¹ := by
      rw [← Real.rpow_neg (Set.mem_Ioi.mp ht).le]
      congr 1
      ring
    rw [hneg, div_eq_mul_inv, mul_assoc]
  rw [hev.deriv_eq]
  have hd_lin : HasDerivAt (fun t : ℝ ↦ 1 - α * t) (-α) s := by
    convert (hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_id' s).const_mul α) using 1
    ring
  have hd_pow1 : HasDerivAt (fun t : ℝ ↦ (1 - α * t) ^ δ)
      (-α * δ * (1 - α * s) ^ (δ - 1)) s :=
    hd_lin.rpow_const (p := δ) (Or.inl h1αs_pos.ne')
  have hd_pow2 : HasDerivAt (fun t : ℝ ↦ t ^ (1 - δ)) (1 * (1 - δ) * s ^ (1 - δ - 1)) s :=
    (hasDerivAt_id' s).rpow_const (p := 1 - δ) (Or.inl hs0.ne')
  have hd_f : HasDerivAt f
      (γ * ((-α * δ * (1 - α * s) ^ (δ - 1)) * s ^ (1 - δ) +
        (1 - α * s) ^ δ * (1 * (1 - δ) * s ^ (1 - δ - 1))) + 1) s :=
    ((hd_pow1.mul hd_pow2).const_mul γ).add (hasDerivAt_id' s)
  rw [hd_f.deriv]
  have hpow_1αs : (1 - α * s) ^ δ = (1 - α * s) ^ (δ - 1) * (1 - α * s) := by
    have hadd : (1 - α * s) ^ (δ - 1) * (1 - α * s) ^ (1 : ℝ) =
        (1 - α * s) ^ (δ - 1 + 1) := (Real.rpow_add h1αs_pos (δ - 1) 1).symm
    simpa [Real.rpow_one, sub_add_cancel] using hadd.symm
  have hpow_s : s ^ (1 - δ) = s ^ (-δ) * s := by
    have hadd : s ^ (-δ) * s ^ (1 : ℝ) = s ^ (-δ + 1) := (Real.rpow_add hs0 (-δ) 1).symm
    simpa [Real.rpow_one, neg_add_eq_sub] using hadd.symm
  have hexp_s : 1 - δ - 1 = -δ := by ring
  have hs_neg : s ^ (-δ) = (s ^ δ)⁻¹ := Real.rpow_neg hs0.le δ
  have hLHS_rel : htC0Ratio α γ δ s = htC0EquationLHS α γ δ s * (s ^ δ)⁻¹ := by
    rw [htC0EquationLHS_eq_rpow_mul_ratio hα0 hs0 hs.2, mul_comm (s ^ δ), mul_assoc,
      mul_inv_cancel₀ (Real.rpow_pos_of_pos hs0 δ).ne', mul_one]
  rw [hLHS_rel, htC0EquationLHS_def, hpow_1αs, hexp_s, hpow_s, hs_neg]
  ring

private lemma continuousOn_htRow2Obj {α γ δ : ℝ} (hδ : 1 < δ) :
    ContinuousOn (htRow2Obj α γ δ) (Set.Icc (1 : ℝ) α⁻¹) := by
  refine (ContinuousOn.div ?_ ?_ fun (s : ℝ) (hs : s ∈ Set.Icc (1 : ℝ) α⁻¹) ↦
    (Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one hs.1) _).ne').add continuousOn_id
  · refine continuousOn_const.mul (ContinuousOn.rpow_const ?_ fun _ _ ↦ Or.inr (by linarith))
    exact continuousOn_const.sub (continuousOn_const.mul continuousOn_id)
  · exact continuousOn_id.rpow_const fun (s : ℝ) (hs : s ∈ Set.Icc (1 : ℝ) α⁻¹) ↦
      Or.inl (lt_of_lt_of_le zero_lt_one hs.1).ne'

private lemma strictMonoOn_htRow2Obj_Icc_htC {α γ δ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hγ : 0 < γ) (hδ : 1 < δ) :
    StrictMonoOn (htRow2Obj α γ δ) (Set.Icc (htC α γ δ) α⁻¹) := by
  set c := htC α γ δ
  have hc_ge1 : 1 ≤ c := one_le_htC α γ δ
  have hc₀_ioo := htC0_mem_Ioo hα0 hα1 hγ hδ
  have hratio_c₀ := htC0Ratio_htC0 hα0 hα1 hγ hδ
  refine strictMonoOn_of_deriv_pos (convex_Icc c α⁻¹)
    ((continuousOn_htRow2Obj hδ).mono (Set.Icc_subset_Icc_left hc_ge1)) fun s hs ↦ ?_
  rw [interior_Icc] at hs
  have hs_ioo : s ∈ Set.Ioo (0 : ℝ) α⁻¹ := ⟨lt_of_lt_of_le (by linarith) hs.1.le, hs.2⟩
  have hratio_lt : htC0Ratio α γ δ s < 1 :=
    hratio_c₀ ▸ strictAntiOn_htC0Ratio hα0 hγ hδ hc₀_ioo hs_ioo
      (lt_of_le_of_lt (le_max_right 1 _) hs.1)
  rw [deriv_htRow2Obj hα0 hs_ioo]
  linarith

private lemma antitoneOn_htRow2Obj_Icc_htC {α γ δ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hγ : 0 < γ) (hδ : 1 < δ) :
    AntitoneOn (htRow2Obj α γ δ) (Set.Icc (1 : ℝ) (htC α γ δ)) := by
  set c := htC α γ δ
  have hc_lt : c < α⁻¹ := htC_lt_inv_alpha hα0 hα1 hγ hδ
  rcases eq_or_lt_of_le (one_le_htC α γ δ) with hc_eq1 | hc_gt1
  · intro x hx y hy _
    rw [le_antisymm (hc_eq1 ▸ hx.2) hx.1, le_antisymm (hc_eq1 ▸ hy.2) hy.1]
  · have hc0_gt1 : 1 < htC0 α γ δ := (lt_max_iff.mp hc_gt1).resolve_left (lt_irrefl 1)
    have hc_eq_c₀ : c = htC0 α γ δ := max_eq_right_of_lt hc0_gt1
    have hc₀_ioo := htC0_mem_Ioo hα0 hα1 hγ hδ
    have hratio_c₀ := htC0Ratio_htC0 hα0 hα1 hγ hδ
    refine (strictAntiOn_of_deriv_neg (convex_Icc (1 : ℝ) c)
      ((continuousOn_htRow2Obj hδ).mono (Set.Icc_subset_Icc_right hc_lt.le))
      fun t ht ↦ ?_).antitoneOn
    rw [interior_Icc] at ht
    have ht_ioo : t ∈ Set.Ioo (0 : ℝ) α⁻¹ := ⟨lt_trans zero_lt_one ht.1, lt_trans ht.2 hc_lt⟩
    have hratio_gt : 1 < htC0Ratio α γ δ t :=
      hratio_c₀ ▸ strictAntiOn_htC0Ratio hα0 hγ hδ ht_ioo hc₀_ioo (hc_eq_c₀ ▸ ht.2)
    rw [deriv_htRow2Obj hα0 ht_ioo]
    linarith

private lemma htRow2Obj_min_at_htC {α γ δ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hγ : 0 < γ) (hδ : 1 < δ) :
    ∀ s ∈ Set.Icc (1 : ℝ) α⁻¹, htRow2Obj α γ δ (htC α γ δ) ≤ htRow2Obj α γ δ s := by
  have hmono := (strictMonoOn_htRow2Obj_Icc_htC hα0 hα1 hγ hδ).monotoneOn
  have hanti := antitoneOn_htRow2Obj_Icc_htC hα0 hα1 hγ hδ
  intro s hs
  rcases le_total (htC α γ δ) s with hcs | hsc
  · exact hmono ⟨le_rfl, (htC_lt_inv_alpha hα0 hα1 hγ hδ).le⟩ ⟨hcs, hs.2⟩ hcs
  · exact hanti ⟨hs.1, hsc⟩ ⟨one_le_htC α γ δ, le_rfl⟩ hsc

private lemma eventually_exp_sub_le_of_eventually_ge {s : ℝ → ℝ} {r : ℝ}
    (hlb : ∀ᶠ u : ℝ in atTop, (1 / 2) * Real.exp (-r * u) ≤ s u)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ η₀ > 0, ∀ᶠ u : ℝ in atTop, (η₀ * u) * Real.exp (-(r + ε) * u) ≤ s u := by
  refine ⟨1, zero_lt_one, ?_⟩
  filter_upwards [hlb,
    (tendsto_self_mul_exp_neg_mul hε).eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    eventually_gt_atTop (0 : ℝ)] with u hlb_u hsmall hu_pos
  have hexp_split : Real.exp (-(r + ε) * u) = Real.exp (-r * u) * Real.exp (-ε * u) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc (1 * u) * Real.exp (-(r + ε) * u)
      = (u * Real.exp (-ε * u)) * Real.exp (-r * u) := by rw [hexp_split]; ring
    _ ≤ (1 / 2) * Real.exp (-r * u) := mul_le_mul_of_nonneg_right hsmall (Real.exp_pos _).le
    _ ≤ s u := hlb_u

private lemma asympIndepCoeff_eq_inv_of_linear_upper {π : Measure (ℝ × ℝ)}
    (hfst : π.fst = laplaceMeasure 0 1) (hsnd : π.snd = laplaceMeasure 0 1)
    {m A B : ℝ} (hm : 0 < m) (hA : 0 ≤ A) (hB : 0 < B)
    (hub : ∀ᶠ u : ℝ in atTop, π.real (Set.Ioi u ×ˢ Set.Ioi u) ≤ (A * u + B) * Real.exp (-m * u))
    (hlb : ∀ ε > 0, ∃ η₀ > 0, ∀ᶠ u : ℝ in atTop,
      (η₀ * u) * Real.exp (-(m + ε) * u) ≤ π.real (Set.Ioi u ×ˢ Set.Ioi u)) :
    ProbabilityTheory.asympIndepCoeff π = m⁻¹ :=
  ProbabilityTheory.asympIndepCoeff_of_stdLaplace_margins hfst hsnd
    (tendsto_neg_div_log_of_envelope hm
      (fun _ hε ↦ ⟨A, hA, B, hB, by
        filter_upwards [hub, eventually_gt_atTop (0 : ℝ)] with u hub_u hu_pos
        exact hub_u.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith))
          (by positivity))⟩)
      hlb)

private lemma htRow2Obj_htC_lt_inv_alpha {α γ δ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hγ : 0 < γ) (hδ : 1 < δ) :
    htRow2Obj α γ δ (htC α γ δ) < α⁻¹ := by
  have hc_lt : htC α γ δ < α⁻¹ := htC_lt_inv_alpha hα0 hα1 hγ hδ
  have hlt := strictMonoOn_htRow2Obj_Icc_htC hα0 hα1 hγ hδ ⟨le_rfl, hc_lt.le⟩
    ⟨hc_lt.le, le_rfl⟩ hc_lt
  rwa [htRow2Obj_inv_alpha hα0 hδ] at hlt

/-! ### 4. Table 1: Rows 1–4 ($\alpha \in (0, 1)$) -/

/-- **Table 1, Row 1 (, Section 4):**
for $\alpha \in (0, 1)$, $\beta \in [0, 1)$, $\gamma > 0$, and $\delta > (1 - \beta)^{-1}$,
the Ledford--Tawn coefficient of tail dependence equals $\alpha$. -/
theorem table1_row1 {π : Measure (ℝ × ℝ)} {α β γ δ u₀ : ℝ}
    (h : IsExactHTModel π α β γ δ u₀)
    (hα0 : 0 < α) (hα1 : α < 1) (hδ : (1 - β)⁻¹ < δ) :
    ProbabilityTheory.asympIndepCoeff π = α := by
  obtain ⟨_, hfst, hsnd, _, _, hβ0, hβ1, hγ0, hδ0, _, _⟩ := (isExactHTModel_def π α β γ δ u₀).mp h
  have h1mβ : 0 < 1 - β := sub_pos.mpr hβ1
  have hδ_mul : 1 < δ * (1 - β) := by rw [inv_eq_one_div, div_lt_iff₀ h1mβ] at hδ; linarith
  have hαinv_pos : 0 < α⁻¹ := inv_pos.mpr hα0
  have hαinv_gt1 : 1 < α⁻¹ := (one_lt_inv₀ hα0).mpr hα1
  set s : ℝ → ℝ := fun u ↦ π.real (Set.Ioi u ×ˢ Set.Ioi u)
  have hs_repr := ht_surv_eventually_eq h
  set θ : ℝ := (β + 1 / δ + 1) / 2
  have hinvδ : 1 / δ < 1 - β := (div_lt_iff₀ hδ0).mpr (by linarith)
  have hθ_lt_one : θ < 1 := by dsimp only [θ]; linarith
  have hθ_sub_β_pos : 0 < θ - β := by dsimp only [θ]; linarith [div_pos zero_lt_one hδ0]
  have hδ_exp_gt : 1 < δ * (θ - β) := by
    have hgt : 1 / δ < θ - β := by dsimp only [θ]; linarith
    linarith [(div_lt_iff₀ hδ0).mp hgt]
  have hlb_base : ∀ᶠ u : ℝ in atTop, (1 / 2) * Real.exp (-α⁻¹ * u) ≤ s u := by
    filter_upwards [eventually_ge_atTop (max u₀ 1), hs_repr] with u hu hrep
    have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hu)
    have hu_lt_uα : u < u / α := (lt_div_iff₀ hα0).mpr (mul_lt_of_lt_one_right hu_pos hα1)
    have hcongr : ∫ x in Set.Ioi (u / α),
        weibullTailSurvival γ δ ((u - α * x) / x ^ β) * laplacePDFReal 0 1 x =
        ∫ x in Set.Ioi (u / α), laplacePDFReal 0 1 x := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      have hx_pos : 0 < x := lt_trans hu_pos (lt_trans hu_lt_uα hx)
      have hxα : u < x * α := (div_lt_iff₀ hα0).mp hx
      rw [weibullTailSurvival_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (Real.rpow_nonneg hx_pos.le β)), one_mul]
    dsimp only [s]; rw [hrep]
    calc (1 / 2) * Real.exp (-α⁻¹ * u)
        = ∫ x in Set.Ioi (u / α), laplacePDFReal 0 1 x := by
          rw [integral_Ioi_laplacePDFReal_std (div_nonneg hu_pos.le hα0.le), div_eq_mul_inv u α,
            show -(u * α⁻¹) = -α⁻¹ * u by ring]
          ring
      _ = ∫ x in Set.Ioi (u / α),
            weibullTailSurvival γ δ ((u - α * x) / x ^ β) * laplacePDFReal 0 1 x := hcongr.symm
      _ ≤ ∫ x in Set.Ioi u,
            weibullTailSurvival γ δ ((u - α * x) / x ^ β) * laplacePDFReal 0 1 x :=
          setIntegral_mono_set (integrableOn_htIntegrand hγ0.le) (Eventually.of_forall fun x ↦
            mul_nonneg (weibullTailSurvival_nonneg _ _ _) (laplacePDFReal_nonneg 0 1 x))
            (Eventually.of_forall (Set.Ioi_subset_Ioi hu_lt_uα.le))
  set C_coef : ℝ := γ * (α ^ (1 + β)) ^ δ
  have hC_pos : 0 < C_coef := by positivity
  have hlim_θ_div : Tendsto (fun u : ℝ ↦ u ^ (θ - 1)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (sub_pos.mpr hθ_lt_one)).congr fun u ↦ by congr 1; ring
  have hlim_big : Tendsto (fun u : ℝ ↦ C_coef * u ^ (δ * (θ - β) - 1)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hδ_exp_gt)).const_mul_atTop hC_pos
  have hexp0 : Tendsto (fun u : ℝ ↦ Real.exp (-α⁻¹ * u)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((Filter.tendsto_neg_atTop_atBot.comp
      (tendsto_id.const_mul_atTop hαinv_pos)).congr fun u ↦ by
        dsimp only [Function.comp_apply, id_eq]; ring)
  have hev_split : ∀ᶠ u : ℝ in atTop, u ^ (θ - 1) < (α⁻¹ - 1) / 2 ∧
      2 * α⁻¹ ≤ C_coef * u ^ (δ * (θ - β) - 1) ∧ Real.exp (-α⁻¹ * u) ≤ 1 / 2 :=
    (hlim_θ_div.eventually (gt_mem_nhds (by linarith))).and
      ((hlim_big.eventually_ge_atTop (2 * α⁻¹)).and (hexp0.eventually (ge_mem_nhds (by norm_num))))
  have hub_base : ∀ ε > 0, ∀ᶠ u : ℝ in atTop, s u ≤ Real.exp (-(α⁻¹ - ε) * u) := by
    intro ε hε
    filter_upwards [eventually_ge_atTop (max u₀ 1), hs_repr, hev_split,
      hlim_θ_div.eventually (ge_mem_nhds hε)] with u hu hrep ⟨hθ_small, hbig_u, hexp_half⟩ hθ_eps
    have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hu)
    have hu_θ_eq : u ^ θ = u ^ (θ - 1) * u := by
      have h1 := (Real.rpow_add hu_pos (θ - 1) 1).symm
      simpa [Real.rpow_one, sub_add_cancel] using h1.symm
    set x₀ : ℝ := u / α - u ^ θ
    have hu_lt_x₀ : u < x₀ := by
      dsimp only [x₀]; rw [div_eq_mul_inv, mul_comm u α⁻¹, hu_θ_eq]; nlinarith
    have hx₀_lt_uα : x₀ < u / α := by
      dsimp only [x₀]; linarith [Real.rpow_pos_of_pos hu_pos θ]
    have hx₀_pos : 0 < x₀ := lt_trans hu_pos hu_lt_x₀
    dsimp only [s]; rw [hrep, split_integral_Ioi_at hu_lt_x₀.le (integrableOn_htIntegrand hγ0.le)]
    have hpiece1 :
        ∫ x in Set.Ioc u x₀,
            weibullTailSurvival γ δ ((u - α * x) / x ^ β) * laplacePDFReal 0 1 x ≤
          Real.exp (-α⁻¹ * u) / 2 := by
      have hpt1 : ∀ x ∈ Set.Ioc u x₀,
          weibullTailSurvival γ δ ((u - α * x) / x ^ β) * laplacePDFReal 0 1 x ≤
            Real.exp (-(2 * α⁻¹ * u)) * laplacePDFReal 0 1 x := by
        intro x hx
        have hx_pos : 0 < x := lt_trans hu_pos hx.1
        have hnum_ge : α * u ^ θ ≤ u - α * x := by
          have h1 : α * x ≤ α * x₀ := mul_le_mul_of_nonneg_left hx.2 hα0.le
          have h2 : α * (u / α - u ^ θ) = u - α * u ^ θ := by field_simp [hα0.ne']
          linarith
        have harg_ge : α ^ (1 + β) * u ^ (θ - β) ≤ (u - α * x) / x ^ β := by
          have h1 : (α * u ^ θ) / (u / α) ^ β ≤ (u - α * x) / x ^ β :=
            div_le_div₀ ((mul_nonneg hα0.le (Real.rpow_nonneg hu_pos.le _)).trans hnum_ge) hnum_ge
              (Real.rpow_pos_of_pos hx_pos β)
              (Real.rpow_le_rpow hx_pos.le (le_trans hx.2 hx₀_lt_uα.le) hβ0)
          have h2 : (α * u ^ θ) / (u / α) ^ β = α ^ (1 + β) * u ^ (θ - β) := by
            rw [Real.div_rpow hu_pos.le hα0.le, Real.rpow_add hα0 1 β, Real.rpow_one,
              Real.rpow_sub hu_pos θ β]
            field_simp [(Real.rpow_pos_of_pos hα0 β).ne', (Real.rpow_pos_of_pos hu_pos β).ne']
          linarith
        have harg_pos : 0 < (u - α * x) / x ^ β :=
          lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos hα0 _) (Real.rpow_pos_of_pos hu_pos _))
            harg_ge
        have hpow_ge : (α ^ (1 + β)) ^ δ * u ^ (δ * (θ - β)) ≤ ((u - α * x) / x ^ β) ^ δ := by
          rw [mul_comm δ (θ - β), Real.rpow_mul hu_pos.le,
            ← Real.mul_rpow (Real.rpow_nonneg hα0.le _) (Real.rpow_nonneg hu_pos.le _)]
          exact Real.rpow_le_rpow
            (mul_nonneg (Real.rpow_nonneg hα0.le _) (Real.rpow_nonneg hu_pos.le _)) harg_ge hδ0.le
        have hbig_exp : 2 * α⁻¹ * u ≤ γ * ((u - α * x) / x ^ β) ^ δ := by
          have hu_split : u ^ (δ * (θ - β)) = u ^ (δ * (θ - β) - 1) * u := by
            have h1 := (Real.rpow_add hu_pos (δ * (θ - β) - 1) 1).symm
            simpa [Real.rpow_one, sub_add_cancel] using h1.symm
          have h1 : (2 * α⁻¹) * u ≤ (C_coef * u ^ (δ * (θ - β) - 1)) * u :=
            mul_le_mul_of_nonneg_right hbig_u hu_pos.le
          have h2 : (C_coef * u ^ (δ * (θ - β) - 1)) * u =
              γ * ((α ^ (1 + β)) ^ δ * u ^ (δ * (θ - β))) := by
            dsimp only [C_coef]; rw [hu_split]; ring
          nlinarith
        rw [weibullTailSurvival_of_pos harg_pos]
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith))
          (laplacePDFReal_nonneg 0 1 x)
      calc
        ∫ x in Set.Ioc u x₀,
            weibullTailSurvival γ δ ((u - α * x) / x ^ β) * laplacePDFReal 0 1 x
            ≤ ∫ x in Set.Ioc u x₀, Real.exp (-(2 * α⁻¹ * u)) * laplacePDFReal 0 1 x :=
              setIntegral_mono_on
                ((integrableOn_htIntegrand hγ0.le).mono_set Set.Ioc_subset_Ioi_self)
                ((integrable_laplacePDFReal (b := 1) 0).const_mul _).integrableOn
                measurableSet_Ioc hpt1
        _ = Real.exp (-(2 * α⁻¹ * u)) * ∫ x in Set.Ioc u x₀, laplacePDFReal 0 1 x :=
              integral_const_mul _ _
        _ ≤ Real.exp (-(2 * α⁻¹ * u)) * 1 := mul_le_mul_of_nonneg_left
              ((setIntegral_le_integral (integrable_laplacePDFReal (b := 1) 0)
                (Eventually.of_forall fun x ↦ laplacePDFReal_nonneg 0 1 x)).trans_eq
                (integral_laplacePDFReal zero_lt_one 0))
              (Real.exp_pos _).le
        _ = Real.exp (-α⁻¹ * u) * Real.exp (-α⁻¹ * u) := by
              rw [← Real.exp_add, show -(2 * α⁻¹ * u) = -α⁻¹ * u + -α⁻¹ * u by ring, mul_one]
        _ ≤ Real.exp (-α⁻¹ * u) * (1 / 2) := mul_le_mul_of_nonneg_left hexp_half (Real.exp_pos _).le
        _ = Real.exp (-α⁻¹ * u) / 2 := by ring
    have hpiece2 := integral_Ioi_weibull_le_exp (γ := γ) (δ := δ) (α := α) (β := β) hγ0.le
      hu_lt_x₀.le hx₀_pos.le
    have h_x₀_le : Real.exp (-α⁻¹ * u) ≤ Real.exp (-x₀) := by
      rw [Real.exp_le_exp]; dsimp only [x₀]; rw [div_eq_mul_inv, mul_comm u α⁻¹]
      linarith [Real.rpow_pos_of_pos hu_pos θ]
    have h_x₀_eps : Real.exp (-x₀) ≤ Real.exp (-(α⁻¹ - ε) * u) := by
      rw [Real.exp_le_exp]; dsimp only [x₀]; rw [div_eq_mul_inv, mul_comm u α⁻¹, hu_θ_eq]; nlinarith
    linarith
  have hlim_inv := tendsto_neg_div_log_of_envelope (s := s) hαinv_pos
    (fun ε hε ↦ ⟨0, le_rfl, 1, zero_lt_one, (hub_base ε hε).mono fun _ hu ↦ by simpa using hu⟩)
    (eventually_exp_sub_le_of_eventually_ge hlb_base)
  exact (ProbabilityTheory.asympIndepCoeff_of_stdLaplace_margins hfst hsnd hlim_inv).trans
    (inv_inv α)

/-- **Table 1, Row 2 (, Section 4):**
for $\alpha \in (0, 1)$, $\beta \in (0, 1)$, $\gamma > 0$, and $\delta = (1 - \beta)^{-1}$,
the Ledford--Tawn coefficient of tail dependence equals
$\left(\frac{\gamma(1 - \alpha c)^\delta}{c^{\delta - 1}} + c\right)^{-1}$
where $c = \max\{1, c_0\}$. -/
theorem table1_row2 {π : Measure (ℝ × ℝ)} {α β γ δ u₀ : ℝ}
    (h : IsExactHTModel π α β γ δ u₀)
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hδ : δ = (1 - β)⁻¹) :
    ProbabilityTheory.asympIndepCoeff π =
      (γ * (1 - α * htC α γ δ) ^ δ / (htC α γ δ) ^ (δ - 1) + htC α γ δ)⁻¹ := by
  obtain ⟨_, hfst, hsnd, _, _, _, _, hγ0, _, _, _⟩ := (isExactHTModel_def π α β γ δ u₀).mp h
  have hδ_gt1 : 1 < δ := hδ ▸ (one_lt_inv₀ (sub_pos.mpr hβ1)).mpr (by linarith)
  have hαinv_gt1 : 1 < α⁻¹ := (one_lt_inv₀ hα0).mpr hα1
  set c_star := htC α γ δ
  have hc_ge1 : 1 ≤ c_star := one_le_htC α γ δ
  have hc_lt : c_star < α⁻¹ := htC_lt_inv_alpha hα0 hα1 hγ0 hδ_gt1
  set m := htRow2Obj α γ δ c_star
  have hm_pos : 0 < m := htRow2Obj_pos hα0 hγ0 (lt_of_lt_of_le zero_lt_one hc_ge1) hc_lt.le
  have hm_lt_αinv : m < α⁻¹ := htRow2Obj_htC_lt_inv_alpha hα0 hα1 hγ0 hδ_gt1
  have hs_repr := ht_surv_eventually_eq h
  have hub_base : ∀ᶠ u : ℝ in atTop,
      π.real (Set.Ioi u ×ˢ Set.Ioi u) ≤ ((1 / 2) * (α⁻¹ - 1) * u + 1 / 2) * Real.exp (-m * u) := by
    filter_upwards [eventually_ge_atTop (max u₀ 1), hs_repr] with u hu hrep
    have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hu)
    have hu_lt_uα : u < u / α := (lt_div_iff₀ hα0).mpr (mul_lt_of_lt_one_right hu_pos hα1)
    rw [hrep, split_integral_Ioi_at hu_lt_uα.le (integrableOn_htIntegrand hγ0.le)]
    have hpiece1 :
        ∫ x in Set.Ioc u (u / α),
            weibullTailSurvival γ δ ((u - α * x) / x ^ β) * laplacePDFReal 0 1 x ≤
          ((1 / 2) * Real.exp (-m * u)) * (u / α - u) := by
      refine integral_Ioc_const_le hu_lt_uα.le
        ((integrableOn_htIntegrand hγ0.le).mono_set Set.Ioc_subset_Ioi_self) fun x hx ↦ ?_
      set t : ℝ := x / u
      have ht_ge1 : 1 ≤ t := (one_le_div hu_pos).mpr hx.1.le
      have ht_le : t ≤ α⁻¹ :=
        (div_le_iff₀ hu_pos).mpr (by simpa only [div_eq_mul_inv, mul_comm u] using hx.2)
      rcases eq_or_lt_of_le ht_le with ht_eq | ht_lt
      · have hx_eq : x = u / α := by
          rw [← div_mul_cancel₀ x hu_pos.ne']
          change t * u = u / α
          rw [ht_eq, div_eq_mul_inv, mul_comm]
        rw [hx_eq, mul_div_cancel₀ u hα0.ne', sub_self, zero_div,
          weibullTailSurvival_of_nonpos le_rfl, one_mul,
          laplacePDFReal_std_of_pos (div_pos hu_pos hα0)]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
        rw [div_eq_mul_inv, mul_comm u α⁻¹]
        nlinarith [hm_lt_αinv]
      · rw [← div_mul_cancel₀ x hu_pos.ne', htRow2Obj_eq_of_mem hα0 hβ1 hδ hu_pos ht_ge1 ht_lt]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
        nlinarith [htRow2Obj_min_at_htC hα0 hα1 hγ0 hδ_gt1 t ⟨ht_ge1, ht_le⟩]
    have hpiece2 :
        ∫ x in Set.Ioi (u / α),
            weibullTailSurvival γ δ ((u - α * x) / x ^ β) * laplacePDFReal 0 1 x ≤
          (1 / 2) * Real.exp (-m * u) :=
      (integral_Ioi_weibull_le_exp (γ := γ) (δ := δ) (α := α) (β := β) hγ0.le
        hu_lt_uα.le (div_nonneg hu_pos.le hα0.le)).trans (by
          rw [div_eq_mul_inv (Real.exp _), mul_comm (Real.exp _), ← one_div]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
          rw [div_eq_mul_inv, mul_comm u α⁻¹]; nlinarith [hm_lt_αinv])
    have hlen : u / α - u = (α⁻¹ - 1) * u := by rw [div_eq_mul_inv]; ring
    rw [hlen] at hpiece1
    linarith
  have hlb_base : ∀ ε > 0, ∃ η₀ > 0, ∀ᶠ u in atTop,
      (η₀ * u) * Real.exp (-(m + ε) * u) ≤ π.real (Set.Ioi u ×ˢ Set.Ioi u) := by
    intro ε hε
    obtain ⟨δ₁, hδ₁_pos, hδ₁_spec⟩ := Metric.continuousWithinAt_iff.mp
      (continuousOn_htRow2Obj hδ_gt1 c_star ⟨hc_ge1, hc_lt.le⟩) ε hε
    set η₁ : ℝ := min (δ₁ / 2) ((α⁻¹ - c_star) / 2)
    have hη₁_pos : 0 < η₁ := by positivity
    have hη₁_lt_δ₁ : η₁ < δ₁ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₁_pos)
    have hc_add_lt : c_star + η₁ < α⁻¹ := by linarith [min_le_right (δ₁ / 2) ((α⁻¹ - c_star) / 2)]
    refine ⟨(1 / 2) * η₁, by positivity, ?_⟩
    filter_upwards [eventually_ge_atTop (max u₀ 1), hs_repr] with u hu hrep
    have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hu)
    have hu_le_cu : u ≤ c_star * u := le_mul_of_one_le_left hu_pos.le hc_ge1
    have hcu_lt : c_star * u < (c_star + η₁) * u := by nlinarith
    rw [hrep]
    calc ((1 / 2) * η₁ * u) * Real.exp (-(m + ε) * u)
        = ((1 / 2) * Real.exp (-(m + ε) * u)) * ((c_star + η₁) * u - c_star * u) := by ring
      _ ≤ ∫ x in Set.Ioo (c_star * u) ((c_star + η₁) * u),
            weibullTailSurvival γ δ ((u - α * x) / x ^ β) * laplacePDFReal 0 1 x := by
          refine le_integral_Ioo_const hcu_lt.le
            ((integrableOn_htIntegrand hγ0.le).mono_set fun _ hx ↦ lt_of_le_of_lt hu_le_cu hx.1)
            fun x hx ↦ ?_
          set t : ℝ := x / u
          have ht_gt_c : c_star < t := (lt_div_iff₀ hu_pos).mpr (by simpa [mul_comm] using hx.1)
          have ht_lt_add : t < c_star + η₁ :=
            (div_lt_iff₀ hu_pos).mpr (by simpa [mul_comm] using hx.2)
          have ht_ge1 : 1 ≤ t := le_trans hc_ge1 ht_gt_c.le
          have ht_lt_αinv : t < α⁻¹ := lt_trans ht_lt_add hc_add_lt
          have hdist : dist t c_star < δ₁ := by
            rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht_gt_c)]; linarith
          have hd := hδ₁_spec ⟨ht_ge1, ht_lt_αinv.le⟩ hdist
          rw [Real.dist_eq, abs_lt] at hd
          rw [← div_mul_cancel₀ x hu_pos.ne',
            htRow2Obj_eq_of_mem hα0 hβ1 hδ hu_pos ht_ge1 ht_lt_αinv]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
          nlinarith [hd.1, hd.2]
      _ ≤ ∫ x in Set.Ioi u,
            weibullTailSurvival γ δ ((u - α * x) / x ^ β) * laplacePDFReal 0 1 x :=
          integral_Ioo_le_integral_Ioi hu_le_cu (integrableOn_htIntegrand hγ0.le) fun x ↦
            mul_nonneg (weibullTailSurvival_nonneg _ _ _) (laplacePDFReal_nonneg 0 1 x)
  exact asympIndepCoeff_eq_inv_of_linear_upper hfst hsnd hm_pos (by positivity)
    (by norm_num) hub_base hlb_base

private lemma beta0_delta1_upper_bound {π : Measure (ℝ × ℝ)} {α γ u₀ r : ℝ}
    (h : IsExactHTModel π α 0 γ 1 u₀) (hα0 : 0 < α) (hα1 : α < 1) (hγ0 : 0 < γ)
    (hr_α : r ≤ α⁻¹) (hr_lin : r ≤ γ + 1 - γ * α) :
    ∀ᶠ u : ℝ in atTop,
      π.real (Set.Ioi u ×ˢ Set.Ioi u) ≤
        ((1 / 2) * (α⁻¹ - 1) * u + 1 / 2) * Real.exp (-r * u) := by
  filter_upwards [eventually_ge_atTop (max u₀ 1), ht_surv_eventually_eq h] with u hu hrep
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hu)
  have hu_lt_uα : u < u / α := (lt_div_iff₀ hα0).mpr (mul_lt_of_lt_one_right hu_pos hα1)
  rw [hrep, split_integral_Ioi_at hu_lt_uα.le (integrableOn_htIntegrand hγ0.le)]
  have hpiece1 :
      ∫ x in Set.Ioc u (u / α),
          weibullTailSurvival γ 1 ((u - α * x) / x ^ (0 : ℝ)) * laplacePDFReal 0 1 x ≤
        ((1 / 2) * Real.exp (-r * u)) * (u / α - u) := by
    refine integral_Ioc_const_le hu_lt_uα.le
      ((integrableOn_htIntegrand hγ0.le).mono_set Set.Ioc_subset_Ioi_self) fun x hx ↦ ?_
    have hx_pos : 0 < x := lt_trans hu_pos hx.1
    simp only [Real.rpow_zero, div_one]
    rcases eq_or_lt_of_le hx.2 with hx_eq | hx_lt
    · rw [hx_eq, mul_div_cancel₀ u hα0.ne', sub_self, weibullTailSurvival_of_nonpos le_rfl,
        one_mul, laplacePDFReal_std_of_pos (div_pos hu_pos hα0)]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
      rw [div_eq_mul_inv, mul_comm u α⁻¹]; nlinarith
    · have harg_pos : 0 < u - α * x := by linarith [(lt_div_iff₀ hα0).mp hx_lt]
      rw [weibullTailSurvival_of_pos harg_pos, Real.rpow_one, laplacePDFReal_std_of_pos hx_pos,
        mul_left_comm, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
      rcases le_or_gt (γ * α - 1) 0 with hslope | hslope
      · have := mul_le_mul_of_nonpos_left hx.1.le hslope
        nlinarith
      · have h1 := mul_le_mul_of_nonneg_left hx.2 hslope.le
        have h2 : (γ * α - 1) * (u / α) = γ * u - α⁻¹ * u := by field_simp [hα0.ne']
        nlinarith
  have hpiece2 :
      ∫ x in Set.Ioi (u / α),
          weibullTailSurvival γ 1 ((u - α * x) / x ^ (0 : ℝ)) * laplacePDFReal 0 1 x ≤
        (1 / 2) * Real.exp (-r * u) :=
    (integral_Ioi_weibull_le_exp (γ := γ) (δ := 1) (α := α) (β := 0) hγ0.le
      hu_lt_uα.le (div_nonneg hu_pos.le hα0.le)).trans (by
        rw [div_eq_mul_inv (Real.exp _), mul_comm (Real.exp _), ← one_div]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
        rw [div_eq_mul_inv, mul_comm u α⁻¹]; nlinarith)
  have hlen : u / α - u = (α⁻¹ - 1) * u := by rw [div_eq_mul_inv]; ring
  rw [hlen] at hpiece1
  linarith

/-- **Table 1, Row 3 (, Section 4):**
for $\alpha \in (0, 1)$, $\beta = 0$, $\gamma > 1/\alpha$, and $\delta = 1$,
the Ledford--Tawn coefficient of tail dependence equals $\alpha$. -/
theorem table1_row3 {π : Measure (ℝ × ℝ)} {α γ u₀ : ℝ}
    (h : IsExactHTModel π α 0 γ 1 u₀)
    (hα0 : 0 < α) (hα1 : α < 1) (hγ : α⁻¹ < γ) :
    ProbabilityTheory.asympIndepCoeff π = α := by
  obtain ⟨_, hfst, hsnd, _, _, _, _, hγ0, _, _, _⟩ := (isExactHTModel_def π α 0 γ 1 u₀).mp h
  have hr_lin : α⁻¹ ≤ γ + 1 - γ * α := by
    have h1 := mul_le_mul_of_nonneg_right hγ.le (sub_nonneg.mpr hα1.le)
    have h2 : α⁻¹ * (1 - α) = α⁻¹ - 1 := by field_simp [hα0.ne']
    linarith
  have hlb_base : ∀ᶠ u : ℝ in atTop,
      (1 / 2) * Real.exp (-α⁻¹ * u) ≤ π.real (Set.Ioi u ×ˢ Set.Ioi u) := by
    filter_upwards [eventually_ge_atTop (max u₀ 1), ht_surv_eventually_eq h] with u hu hrep
    have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hu)
    have hu_lt_uα : u < u / α := (lt_div_iff₀ hα0).mpr (mul_lt_of_lt_one_right hu_pos hα1)
    have hcongr : ∫ x in Set.Ioi (u / α),
        weibullTailSurvival γ 1 ((u - α * x) / x ^ (0 : ℝ)) * laplacePDFReal 0 1 x =
        ∫ x in Set.Ioi (u / α), laplacePDFReal 0 1 x := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      have hxα : u < x * α := (div_lt_iff₀ hα0).mp hx
      simp only [Real.rpow_zero, div_one]
      rw [weibullTailSurvival_of_nonpos (by linarith), one_mul]
    rw [hrep]
    calc (1 / 2) * Real.exp (-α⁻¹ * u)
        = ∫ x in Set.Ioi (u / α), laplacePDFReal 0 1 x := by
          rw [integral_Ioi_laplacePDFReal_std (div_nonneg hu_pos.le hα0.le), div_eq_mul_inv u α,
            show -(u * α⁻¹) = -α⁻¹ * u by ring]
          ring
      _ = ∫ x in Set.Ioi (u / α),
            weibullTailSurvival γ 1 ((u - α * x) / x ^ (0 : ℝ)) * laplacePDFReal 0 1 x :=
          hcongr.symm
      _ ≤ ∫ x in Set.Ioi u,
            weibullTailSurvival γ 1 ((u - α * x) / x ^ (0 : ℝ)) * laplacePDFReal 0 1 x :=
          setIntegral_mono_set (integrableOn_htIntegrand hγ0.le) (Eventually.of_forall fun x ↦
            mul_nonneg (weibullTailSurvival_nonneg _ _ _) (laplacePDFReal_nonneg 0 1 x))
            (Eventually.of_forall (Set.Ioi_subset_Ioi hu_lt_uα.le))
  have hA_nn : 0 ≤ (1 / 2 : ℝ) * (α⁻¹ - 1) :=
    mul_nonneg (by norm_num) (sub_nonneg.mpr ((one_lt_inv₀ hα0).mpr hα1).le)
  have hlim_inv := asympIndepCoeff_eq_inv_of_linear_upper hfst hsnd (inv_pos.mpr hα0) hA_nn
    (by norm_num) (beta0_delta1_upper_bound h hα0 hα1 hγ0 le_rfl hr_lin)
    (eventually_exp_sub_le_of_eventually_ge hlb_base)
  rwa [inv_inv] at hlim_inv

/-- **Table 1, Row 4 (, Section 4):**
for $\alpha \in (0, 1)$, $\beta = 0$, $\gamma \in (0, 1/\alpha]$, and $\delta = 1$,
the Ledford--Tawn coefficient of tail dependence equals $(\gamma + 1 - \gamma\alpha)^{-1}$. -/
theorem table1_row4 {π : Measure (ℝ × ℝ)} {α γ u₀ : ℝ}
    (h : IsExactHTModel π α 0 γ 1 u₀)
    (hα0 : 0 < α) (hα1 : α < 1) (hγ0 : 0 < γ) (hγ1 : γ ≤ α⁻¹) :
    ProbabilityTheory.asympIndepCoeff π = (γ + 1 - γ * α)⁻¹ := by
  obtain ⟨_, hfst, hsnd, _, _, _, _, _, _, _, _⟩ := (isExactHTModel_def π α 0 γ 1 u₀).mp h
  have hγα_le1 : γ * α ≤ 1 := by linarith [mul_le_one_of_le_inv hα0 hγ1]
  set c_rate : ℝ := γ + 1 - γ * α
  have hc_pos : 0 < c_rate := by dsimp only [c_rate]; nlinarith
  have hc_le_αinv : c_rate ≤ α⁻¹ := by
    have h1 := mul_le_mul_of_nonneg_right hγ1 (sub_nonneg.mpr hα1.le)
    have h2 : α⁻¹ * (1 - α) = α⁻¹ - 1 := by field_simp [hα0.ne']
    dsimp only [c_rate]; linarith
  have hlb_base : ∀ ε > 0, ∃ η₀ > 0, ∀ᶠ u in atTop,
      (η₀ * u) * Real.exp (-(c_rate + ε) * u) ≤ π.real (Set.Ioi u ×ˢ Set.Ioi u) := by
    intro ε hε
    set η₁ : ℝ := min ((α⁻¹ - 1) / 2) (ε / (1 - γ * α + 1))
    have hη₁_pos : 0 < η₁ := lt_min
      (half_pos (sub_pos.mpr ((one_lt_inv₀ hα0).mpr hα1))) (div_pos hε (by linarith))
    have h1_add_lt : 1 + η₁ < α⁻¹ := by
      linarith [(one_lt_inv₀ hα0).mpr hα1, min_le_left ((α⁻¹ - 1) / 2) (ε / (1 - γ * α + 1))]
    have hη₁_eps : (1 - γ * α) * η₁ ≤ ε := by
      nlinarith
        [(le_div_iff₀ (by linarith)).mp (min_le_right ((α⁻¹ - 1) / 2) (ε / (1 - γ * α + 1)))]
    refine ⟨(1 / 2) * η₁, by positivity, ?_⟩
    filter_upwards [eventually_ge_atTop (max u₀ 1), ht_surv_eventually_eq h] with u hu hrep
    have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hu)
    have hu_lt : u < (1 + η₁) * u := by nlinarith
    rw [hrep]
    calc ((1 / 2) * η₁ * u) * Real.exp (-(c_rate + ε) * u)
        = ((1 / 2) * Real.exp (-(c_rate + ε) * u)) * ((1 + η₁) * u - u) := by ring
      _ ≤ ∫ x in Set.Ioo u ((1 + η₁) * u),
            weibullTailSurvival γ 1 ((u - α * x) / x ^ (0 : ℝ)) * laplacePDFReal 0 1 x := by
          refine le_integral_Ioo_const hu_lt.le
            ((integrableOn_htIntegrand hγ0.le).mono_set Set.Ioo_subset_Ioi_self) fun x hx ↦ ?_
          have hx_pos : 0 < x := lt_trans hu_pos hx.1
          have hx_lt_uα : x < u / α := by rw [div_eq_mul_inv, mul_comm u α⁻¹]; nlinarith [hx.2]
          have harg_pos : 0 < u - α * x := by linarith [(lt_div_iff₀ hα0).mp hx_lt_uα]
          simp only [Real.rpow_zero, div_one]
          rw [weibullTailSurvival_of_pos harg_pos, Real.rpow_one, laplacePDFReal_std_of_pos hx_pos,
            mul_left_comm, ← Real.exp_add]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
          have h1 : -γ * (u - α * x) + -x = -c_rate * u - (1 - γ * α) * (x - u) := by
            dsimp only [c_rate]; ring
          have h2 : (1 - γ * α) * (x - u) ≤ ((1 - γ * α) * η₁) * u := by nlinarith [hx.2]
          nlinarith [mul_le_mul_of_nonneg_right hη₁_eps hu_pos.le]
      _ ≤ ∫ x in Set.Ioi u,
            weibullTailSurvival γ 1 ((u - α * x) / x ^ (0 : ℝ)) * laplacePDFReal 0 1 x :=
          integral_Ioo_le_integral_Ioi le_rfl (integrableOn_htIntegrand hγ0.le) fun x ↦
            mul_nonneg (weibullTailSurvival_nonneg _ _ _) (laplacePDFReal_nonneg 0 1 x)
  have hA_nn : 0 ≤ (1 / 2 : ℝ) * (α⁻¹ - 1) :=
    mul_nonneg (by norm_num) (sub_nonneg.mpr ((one_lt_inv₀ hα0).mpr hα1).le)
  exact asympIndepCoeff_eq_inv_of_linear_upper hfst hsnd hc_pos hA_nn
    (by norm_num) (beta0_delta1_upper_bound h hα0 hα1 hγ0 hc_le_αinv le_rfl) hlb_base

/-! ### 5. Qualitative monotonicity and negative-association findings -/

/-- The Table 1 Row 2 coefficient of tail dependence formula
$\eta(\alpha, \beta, \gamma) =
\left(\frac{\gamma(1 - \alpha c)^\delta}{c^{\delta - 1}} + c\right)^{-1}$
where $\delta = (1 - \beta)^{-1}$ and $c = \max\{1, c_0(\alpha, \gamma, \delta)\}$. -/
noncomputable def htTable1Eta (α β γ : ℝ) : ℝ :=
  let δ := (1 - β)⁻¹
  (γ * (1 - α * htC α γ δ) ^ δ / (htC α γ δ) ^ (δ - 1) + htC α γ δ)⁻¹

/-- Definitional expansion of `htTable1Eta`. -/
theorem htTable1Eta_def (α β γ : ℝ) :
    htTable1Eta α β γ =
      (γ * (1 - α * htC α γ (1 - β)⁻¹) ^ (1 - β)⁻¹ /
        (htC α γ (1 - β)⁻¹) ^ ((1 - β)⁻¹ - 1) + htC α γ (1 - β)⁻¹)⁻¹ := by
  rfl

/-- **Section 4 qualitative property (`paper3_extremes.tex`, line 554):**
for fixed $\beta \in (0, 1)$ and $\gamma > 0$, the Table 1 Row 2 coefficient
$\eta(\alpha, \beta, \gamma)$ is monotonically nondecreasing in $\alpha \in (0, 1)$. -/
theorem ht_table1_eta_mono_alpha {α₁ α₂ β γ : ℝ}
    (hα₁ : 0 < α₁) (hα₁₂ : α₁ ≤ α₂) (hα₂ : α₂ < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hγ : 0 < γ) :
    htTable1Eta α₁ β γ ≤ htTable1Eta α₂ β γ := by
  set δ : ℝ := (1 - β)⁻¹
  have hδ_gt1 : 1 < δ := (one_lt_inv₀ (sub_pos.mpr hβ1)).mpr (by linarith)
  have hδ_pos : 0 < δ := lt_trans zero_lt_one hδ_gt1
  set g : ℝ → ℝ := fun x ↦ htRow2Obj x γ δ (htC x γ δ)
  set S : Set ℝ := {x ∈ Set.Icc α₁ α₂ | g x ≤ g α₁}
  have hS_ne : S.Nonempty := ⟨α₁, ⟨le_rfl, hα₁₂⟩, le_rfl⟩
  have hS_bdd : BddAbove S := ⟨α₂, fun _ hx ↦ hx.1.2⟩
  set b : ℝ := sSup S
  have hb_ge : α₁ ≤ b := le_csSup hS_bdd ⟨⟨le_rfl, hα₁₂⟩, le_rfl⟩
  have hb_le : b ≤ α₂ := csSup_le hS_ne fun _ hx ↦ hx.1.2
  have hb0 : 0 < b := lt_of_lt_of_le hα₁ hb_ge
  have hb1 : b < 1 := lt_of_le_of_lt hb_le hα₂
  set cb : ℝ := htC b γ δ
  have hcb_ge1 : 1 ≤ cb := one_le_htC b γ δ
  have hcb_lt : cb < b⁻¹ := htC_lt_inv_alpha hb0 hb1 hγ hδ_gt1
  have hb_in_S : b ∈ S := by
    refine ⟨⟨hb_ge, hb_le⟩, ?_⟩
    rcases eq_or_lt_of_le hb_ge with hba | hb_gt
    · rw [← hba]
    · set t₀ : ℝ := (cb + b⁻¹) / 2
      have hcb_lt_t₀ : cb < t₀ := by dsimp only [t₀]; linarith
      have ht₀_lt_binv : t₀ < b⁻¹ := by dsimp only [t₀]; linarith
      have ht₀_pos : 0 < t₀ := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one hcb_ge1) hcb_lt_t₀.le
      have hc₀_le_cb : htC0 b γ δ ≤ cb := le_max_right 1 (htC0 b γ δ)
      have hc₀_lt_t₀ : htC0 b γ δ < t₀ := lt_of_le_of_lt hc₀_le_cb hcb_lt_t₀
      have hratio_lt1 : htC0Ratio b γ δ t₀ < 1 := by
        rw [← htC0Ratio_htC0 hb0 hb1 hγ hδ_gt1]
        exact strictAntiOn_htC0Ratio hb0 hγ hδ_gt1
          (htC0_mem_Ioo hb0 hb1 hγ hδ_gt1) ⟨ht₀_pos, ht₀_lt_binv⟩ hc₀_lt_t₀
      have hb_lt_t₀inv : b < t₀⁻¹ := (lt_inv_comm₀ ht₀_pos hb0).mp ht₀_lt_binv
      have hcont : ContinuousAt (fun x : ℝ ↦ htC0Ratio x γ δ t₀) b := by
        dsimp only [htC0Ratio]
        exact (continuousAt_const.mul ((continuousAt_const.sub continuousAt_id).rpow_const
          (Or.inl (sub_pos.mpr hb_lt_t₀inv).ne'))).mul (continuousAt_const.add continuousAt_id)
      obtain ⟨δ₀, hδ₀, hspec⟩ :=
        Metric.continuousAt_iff.mp hcont (1 - htC0Ratio b γ δ t₀) (sub_pos.mpr hratio_lt1)
      obtain ⟨x, hxS, hx_gt⟩ := (lt_csSup_iff hS_bdd hS_ne).mp
        (sub_lt_self b (lt_min hδ₀ (sub_pos.mpr hb_gt)))
      have hx_le_b : x ≤ b := le_csSup hS_bdd hxS
      have hx0 : 0 < x := lt_of_lt_of_le hα₁ hxS.1.1
      have hx1 : x < 1 := lt_of_le_of_lt hxS.1.2 hα₂
      have hdist : dist x b < δ₀ := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hx_le_b)]
        linarith [min_le_left δ₀ (b - α₁)]
      have hratio_x_lt1 : htC0Ratio x γ δ t₀ < 1 := by
        have hd := (Real.dist_eq _ _ ▸ hspec hdist)
        linarith [(abs_lt.mp hd).2]
      have ht₀_lt_xinv : t₀ < x⁻¹ := lt_of_lt_of_le ht₀_lt_binv (inv_anti₀ hx0 hx_le_b)
      have hc₀x_lt_t₀ : htC0 x γ δ < t₀ := by
        by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with heq | hlt
        · rw [heq, htC0Ratio_htC0 hx0 hx1 hγ hδ_gt1] at hratio_x_lt1; exact lt_irrefl 1 hratio_x_lt1
        · have := strictAntiOn_htC0Ratio hx0 hγ hδ_gt1 ⟨ht₀_pos, ht₀_lt_xinv⟩
            (htC0_mem_Ioo hx0 hx1 hγ hδ_gt1) hlt
          rw [htC0Ratio_htC0 hx0 hx1 hγ hδ_gt1] at this
          linarith
      set cx : ℝ := htC x γ δ
      have hcx_ge1 : 1 ≤ cx := one_le_htC x γ δ
      have hcx_lt_binv : cx < b⁻¹ :=
        lt_trans (max_lt (lt_of_le_of_lt hcb_ge1 hcb_lt_t₀) hc₀x_lt_t₀) ht₀_lt_binv
      have hmin_b := htRow2Obj_min_at_htC hb0 hb1 hγ hδ_gt1 cx ⟨hcx_ge1, hcx_lt_binv.le⟩
      have hmono_bx : htRow2Obj b γ δ cx ≤ htRow2Obj x γ δ cx := by
        dsimp only [htRow2Obj]
        have hbase0 : 0 ≤ 1 - b * cx := sub_nonneg.mpr (mul_le_one_of_le_inv hb0 hcx_lt_binv.le)
        have hbase_le : 1 - b * cx ≤ 1 - x * cx := by
          nlinarith [lt_of_lt_of_le zero_lt_one hcx_ge1]
        have hpow := Real.rpow_le_rpow hbase0 hbase_le hδ_pos.le
        gcongr
      exact le_trans hmin_b (le_trans hmono_bx hxS.2)
  have hb_eq : b = α₂ := by
    by_contra hne
    have hcb_inv : b < cb⁻¹ := (lt_inv_comm₀ (lt_of_lt_of_le zero_lt_one hcb_ge1) hb0).mp hcb_lt
    set b' : ℝ := min α₂ ((b + cb⁻¹) / 2)
    have hb_lt_b' : b < b' := lt_min (lt_of_le_of_ne hb_le hne) (by linarith)
    have hb'_pos : 0 < b' := lt_trans hb0 hb_lt_b'
    have hcb_lt_b' : cb < b'⁻¹ := (lt_inv_comm₀ hb'_pos
      (lt_of_lt_of_le zero_lt_one hcb_ge1)).mp (lt_of_le_of_lt (min_le_right _ _) (by linarith))
    have hmin_b' := htRow2Obj_min_at_htC hb'_pos (lt_of_le_of_lt (min_le_left _ _) hα₂)
      hγ hδ_gt1 cb ⟨hcb_ge1, hcb_lt_b'.le⟩
    have hmono_b' : htRow2Obj b' γ δ cb ≤ htRow2Obj b γ δ cb := by
      dsimp only [htRow2Obj]
      have hbase0 : 0 ≤ 1 - b' * cb := sub_nonneg.mpr (mul_le_one_of_le_inv hb'_pos hcb_lt_b'.le)
      have hbase_le : 1 - b' * cb ≤ 1 - b * cb := by nlinarith [lt_of_lt_of_le zero_lt_one hcb_ge1]
      have hpow := Real.rpow_le_rpow hbase0 hbase_le hδ_pos.le
      gcongr
    exact not_lt_of_ge (le_csSup hS_bdd (⟨⟨le_trans hb_ge hb_lt_b'.le, min_le_left _ _⟩,
      le_trans hmin_b' (le_trans hmono_b' hb_in_S.2)⟩ : b' ∈ S)) hb_lt_b'
  have hpos₂ := htRow2Obj_pos (δ := δ) (lt_of_lt_of_le hα₁ hα₁₂) hγ
    (lt_of_lt_of_le zero_lt_one (one_le_htC α₂ γ δ))
    (htC_lt_inv_alpha (lt_of_lt_of_le hα₁ hα₁₂) hα₂ hγ hδ_gt1).le
  rw [htTable1Eta_def, htTable1Eta_def]
  exact inv_anti₀ hpos₂ (hb_eq ▸ hb_in_S.2)

/-- **Section 4 qualitative property (`paper3_extremes.tex`, line 554):**
for fixed $\alpha \in (0, 1)$ and $\gamma > 0$, the Table 1 Row 2 coefficient
$\eta(\alpha, \beta, \gamma)$ is monotonically nondecreasing in $\beta \in (0, 1)$. -/
theorem ht_table1_eta_mono_beta {α β₁ β₂ γ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1)
    (hβ₁ : 0 < β₁) (hβ₁₂ : β₁ ≤ β₂) (hβ₂ : β₂ < 1) (hγ : 0 < γ) :
    htTable1Eta α β₁ γ ≤ htTable1Eta α β₂ γ := by
  set δ₁ : ℝ := (1 - β₁)⁻¹
  set δ₂ : ℝ := (1 - β₂)⁻¹
  have h1mβ₂ : 0 < 1 - β₂ := sub_pos.mpr hβ₂
  have hδ₁_gt1 : 1 < δ₁ := (one_lt_inv₀ (sub_pos.mpr (lt_of_le_of_lt hβ₁₂ hβ₂))).mpr (by linarith)
  have hδ₁₂ : δ₁ ≤ δ₂ := inv_anti₀ h1mβ₂ (by linarith)
  have hδ₂_gt1 : 1 < δ₂ := lt_of_lt_of_le hδ₁_gt1 hδ₁₂
  set c₁ := htC α γ δ₁
  set c₂ := htC α γ δ₂
  have hc₁_ge1 : 1 ≤ c₁ := one_le_htC α γ δ₁
  have hc₁_lt : c₁ < α⁻¹ := htC_lt_inv_alpha hα0 hα1 hγ hδ₁_gt1
  have hc₁_pos : 0 < c₁ := lt_of_lt_of_le zero_lt_one hc₁_ge1
  have hpos₂ := htRow2Obj_pos (δ := δ₂) hα0 hγ (lt_of_lt_of_le zero_lt_one (one_le_htC α γ δ₂))
    (htC_lt_inv_alpha hα0 hα1 hγ hδ₂_gt1).le
  have hstep1 := htRow2Obj_min_at_htC hα0 hα1 hγ hδ₂_gt1 c₁ ⟨hc₁_ge1, hc₁_lt.le⟩
  have hstep2 : htRow2Obj α γ δ₂ c₁ ≤ htRow2Obj α γ δ₁ c₁ := by
    have hq_pos : 0 < (1 - α * c₁) / c₁ :=
      div_pos (sub_pos.mpr (mul_lt_one_of_lt_inv hα0 hc₁_lt)) hc₁_pos
    have hq_le1 : (1 - α * c₁) / c₁ ≤ 1 := (div_le_one hc₁_pos).mpr (by nlinarith)
    have hrew : ∀ d : ℝ, htRow2Obj α γ d c₁ = γ * c₁ * ((1 - α * c₁) / c₁) ^ d + c₁ := fun d ↦ by
      dsimp only [htRow2Obj]
      rw [Real.div_rpow (sub_nonneg.mpr (mul_le_one_of_le_inv hα0 hc₁_lt.le)) hc₁_pos.le,
        Real.rpow_sub hc₁_pos d 1, Real.rpow_one]
      field_simp [hc₁_pos.ne']
    rw [hrew δ₂, hrew δ₁]
    have hpow := Real.rpow_le_rpow_of_exponent_ge hq_pos hq_le1 hδ₁₂
    gcongr
  rw [htTable1Eta_def, htTable1Eta_def]
  exact inv_anti₀ hpos₂ (le_trans hstep1 hstep2)

/-- **Section 4 qualitative property (`paper3_extremes.tex`, line 554):**
positive dependence parameters $\alpha > 0$ and $\beta > 0$ in the Heffernan--Tawn model can
still yield $\eta < 1/2$ (negative extremal association). For instance,
$(\alpha, \beta, \gamma) = (1/10, 1/2, 100)$ gives $\eta < 1/2$. -/
theorem ht_exists_pos_alpha_beta_eta_lt_half :
    ∃ α β γ : ℝ, 0 < α ∧ α < 1 ∧ 0 < β ∧ β < 1 ∧ 0 < γ ∧ htTable1Eta α β γ < 1 / 2 := by
  refine ⟨1 / 10, 1 / 2, 100, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  have hδ : (1 - (1 / 2 : ℝ))⁻¹ = 2 := by norm_num
  have hα0 : (0 : ℝ) < 1 / 10 := by norm_num
  have hα1 : (1 / 10 : ℝ) < 1 := by norm_num
  have hγ : (0 : ℝ) < 100 := by norm_num
  have hδ_gt1 : (1 : ℝ) < 2 := by norm_num
  have hc₀_ioo := htC0_mem_Ioo hα0 hα1 hγ hδ_gt1
  have h7_ioo : (7 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 10 : ℝ)⁻¹ := by norm_num
  have hratio_c₀ := htC0Ratio_htC0 hα0 hα1 hγ hδ_gt1
  have hratio_7 : 1 < htC0Ratio (1 / 10) 100 2 7 := by
    have h7eq := htC0EquationLHS_eq_rpow_mul_ratio (γ := 100) (δ := 2) hα0 h7_ioo.1 h7_ioo.2
    rw [htC0EquationLHS_def] at h7eq; norm_num at h7eq; linarith
  have h7_lt_c₀ : 7 < htC0 (1 / 10) 100 2 := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [← heq, hratio_c₀] at hratio_7; exact lt_irrefl 1 hratio_7
    · have := strictAntiOn_htC0Ratio hα0 hγ hδ_gt1 hc₀_ioo h7_ioo hlt; linarith
  have h7_lt_c : 7 < htC (1 / 10) 100 2 := lt_of_lt_of_le h7_lt_c₀ (le_max_right 1 _)
  have hc_lt := htC_lt_inv_alpha hα0 hα1 hγ hδ_gt1
  set c := htC (1 / 10) 100 2
  have hnum_nonneg : 0 ≤ 100 * (1 - (1 / 10) * c) ^ (2 : ℝ) / c ^ ((2 : ℝ) - 1) := by
    have : 0 ≤ 1 - (1 / 10 : ℝ) * c := by nlinarith [show (1 / 10 : ℝ)⁻¹ = 10 by norm_num]
    positivity
  have hden_gt2 : 2 < 100 * (1 - (1 / 10) * c) ^ (2 : ℝ) / c ^ ((2 : ℝ) - 1) + c := by linarith
  rw [htTable1Eta_def, hδ]
  have hinv := inv_strictAnti₀ (by norm_num : (0 : ℝ) < 2) hden_gt2
  rwa [show (2 : ℝ)⁻¹ = 1 / 2 from (one_div 2).symm] at hinv

end Papers.arxiv_2202_11673
