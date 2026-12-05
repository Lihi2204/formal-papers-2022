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

/-!
# Heffernan--Tawn Model: Table 1 Boundary Classification ($\alpha = 0$)

This module formalizes Rows 5--7 of Table 1, covering the boundary
regime $\alpha = 0$ and $\beta \in (0, 1)$ in Section 4 of
Tendijck, Tawn, and Jonathan (`arXiv:2202.11673v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2202_11673.table1_row5`: Row 5 ($\alpha = 0$, $\beta \in (0, 1)$, $\gamma > 0$,
  $\delta > (1 - \beta)^{-1}$), establishing $\eta(p) \to 0$ as $p \uparrow 1$ (so $\eta = 0$).
- `Papers.arxiv_2202_11673.table1_row6`: Row 6 ($\alpha = 0$, $\beta \in (0, 1)$,
  $\gamma \in (0, (1 - \beta)/\beta]$, $\delta = (1 - \beta)^{-1}$), establishing
  $\eta = (\gamma + 1)^{-1}$.
- `Papers.arxiv_2202_11673.table1_row7`: Row 7 ($\alpha = 0$, $\beta \in (0, 1)$,
  $\gamma \ge (1 - \beta)/\beta$, $\delta = (1 - \beta)^{-1}$), establishing
  $\eta = \gamma^{-1/\delta}(\delta - 1)^{1 - 1/\delta} / \delta$.

## Source correspondence

Cited from `paper3_extremes.tex` (`arXiv:2202.11673v1`):
- Section 4 (, Table `\ref{table_HT_prm}`, rows 5--7):
  `table1_row5`, `table1_row6`, `table1_row7`.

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

private lemma laplacePDFReal_std_of_pos {x : ℝ} (hx : 0 < x) :
    laplacePDFReal 0 1 x = (1 / 2) * Real.exp (-x) := by
  rw [laplacePDFReal_of_pos zero_lt_one]
  simp [abs_of_pos hx, one_div]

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

/-! ### 2. Table 1: Rows 5–7 ($\alpha = 0$) -/

/-- **Table 1, Row 5 (, Section 4):**
for $\alpha = 0$, $\beta \in (0, 1)$, $\gamma > 0$, and $\delta > (1 - \beta)^{-1}$,
the quantile-level residual tail dependence function $\eta(p)$ converges to $0$ as $p \uparrow 1$
(so $\eta = 0$). -/
theorem table1_row5 {π : Measure (ℝ × ℝ)} {β γ δ u₀ : ℝ}
    (h : IsExactHTModel π 0 β γ δ u₀)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hδ : (1 - β)⁻¹ < δ) :
    Tendsto (ProbabilityTheory.asympIndepLevel π) (𝓝[<] 1) (𝓝 0) := by
  have hdef := (isExactHTModel_def π 0 β γ δ u₀).mp h
  obtain ⟨_, hfst, hsnd, _, _, _, _, hγ0, hδ0, _, _⟩ := hdef
  have h1mβ : 0 < 1 - β := sub_pos.mpr hβ1
  have hδ_mul : 1 < δ * (1 - β) := by
    rw [inv_eq_one_div, div_lt_iff₀ h1mβ] at hδ
    linarith
  set p : ℝ := δ / (β * δ + 1)
  have hp_gt1 : 1 < p := (one_lt_div (by positivity)).mpr (by linarith)
  have hp_id : (1 - β * p) * δ = p := by
    dsimp only [p]
    field_simp [(by positivity : β * δ + 1 ≠ 0)]
    ring
  set c : ℝ := min γ 1
  have hc_pos : 0 < c := by positivity
  set s : ℝ → ℝ := fun w ↦ π.real (Set.Ioi w ×ˢ Set.Ioi w)
  have hs_repr : ∀ᶠ w : ℝ in atTop,
      s w = ∫ x in Set.Ioi w,
        weibullTailSurvival γ δ ((w - 0 * x) / x ^ β) * laplacePDFReal 0 1 x :=
    (eventually_ge_atTop u₀).mono fun w hw ↦ isExactHTModel_real_Ioi_prod_Ioi h hw w
  have hs_bounds : ∀ᶠ w : ℝ in atTop, 0 < s w ∧ s w ≤ 2 * Real.exp (-c * w ^ p) := by
    filter_upwards [eventually_ge_atTop (max u₀ 1), hs_repr] with w hw hrep
    have hw1 : 1 ≤ w := le_trans (le_max_right _ _) hw
    have hw_pos : 0 < w := lt_of_lt_of_le zero_lt_one hw1
    have hw_le_wp : w ≤ w ^ p := Real.self_le_rpow_of_one_le hw1 hp_gt1.le
    rw [hrep]
    refine ⟨?_, ?_⟩
    · set L : ℝ := (1 / 2) * Real.exp (-γ * (w / w ^ β) ^ δ) * Real.exp (-(w + 1))
      have hL_pos : 0 < L := by positivity
      calc 0 < L * ((w + 1) - w) := by nlinarith
        _ ≤ ∫ x in Set.Ioo w (w + 1),
              weibullTailSurvival γ δ ((w - 0 * x) / x ^ β) * laplacePDFReal 0 1 x := by
            refine le_integral_Ioo_const (by linarith)
              ((integrableOn_htIntegrand hγ0.le).mono_set Set.Ioo_subset_Ioi_self) fun x hx ↦ ?_
            have hx_pos : 0 < x := lt_trans hw_pos hx.1
            have harg_pos : 0 < (w - 0 * x) / x ^ β := by
              simp only [zero_mul, sub_zero]
              exact div_pos hw_pos (Real.rpow_pos_of_pos hx_pos β)
            have harg_le : (w - 0 * x) / x ^ β ≤ w / w ^ β := by
              simp only [zero_mul, sub_zero]
              exact div_le_div_of_nonneg_left hw_pos.le (Real.rpow_pos_of_pos hw_pos β)
                (Real.rpow_le_rpow hw_pos.le hx.1.le hβ0.le)
            rw [weibullTailSurvival_of_pos harg_pos, laplacePDFReal_std_of_pos hx_pos]
            dsimp only [L]
            have hexp1 := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
              (Real.rpow_le_rpow harg_pos.le harg_le hδ0.le) (neg_nonpos.mpr hγ0.le))
            have hexp2 := Real.exp_le_exp.mpr (by linarith [hx.2] : -(w + 1) ≤ -x)
            calc (1 / 2) * Real.exp (-γ * (w / w ^ β) ^ δ) * Real.exp (-(w + 1))
                = Real.exp (-γ * (w / w ^ β) ^ δ) * ((1 / 2) * Real.exp (-(w + 1))) := by ring
              _ ≤ Real.exp (-γ * ((w - 0 * x) / x ^ β) ^ δ) * ((1 / 2) * Real.exp (-x)) :=
                  mul_le_mul hexp1 (mul_le_mul_of_nonneg_left hexp2 (by norm_num))
                    (by positivity) (Real.exp_pos _).le
        _ ≤ ∫ x in Set.Ioi w,
              weibullTailSurvival γ δ ((w - 0 * x) / x ^ β) * laplacePDFReal 0 1 x :=
            integral_Ioo_le_integral_Ioi le_rfl (integrableOn_htIntegrand hγ0.le) fun x ↦
              mul_nonneg (weibullTailSurvival_nonneg _ _ _) (laplacePDFReal_nonneg 0 1 x)
    · rw [split_integral_Ioi_at hw_le_wp (integrableOn_htIntegrand hγ0.le)]
      have hpiece1 :
          ∫ x in Set.Ioc w (w ^ p),
              weibullTailSurvival γ δ ((w - 0 * x) / x ^ β) * laplacePDFReal 0 1 x ≤
            Real.exp (-c * w ^ p) := by
        have hpt1 : ∀ x ∈ Set.Ioc w (w ^ p),
            weibullTailSurvival γ δ ((w - 0 * x) / x ^ β) * laplacePDFReal 0 1 x ≤
              Real.exp (-c * w ^ p) * laplacePDFReal 0 1 x := by
          intro x hx
          have hx_pos : 0 < x := lt_trans hw_pos hx.1
          have harg_pos : 0 < (w - 0 * x) / x ^ β := by
            simp only [zero_mul, sub_zero]; exact div_pos hw_pos (Real.rpow_pos_of_pos hx_pos β)
          have harg_ge : w ^ (1 - β * p) ≤ (w - 0 * x) / x ^ β := by
            simp only [zero_mul, sub_zero]
            have h1 := div_le_div_of_nonneg_left hw_pos.le (Real.rpow_pos_of_pos hx_pos β)
              (Real.rpow_le_rpow hx_pos.le hx.2 hβ0.le)
            have h2 : w / (w ^ p) ^ β = w ^ (1 - β * p) := by
              rw [← Real.rpow_mul hw_pos.le, mul_comm p β]
              simpa [Real.rpow_one] using (Real.rpow_sub hw_pos 1 (β * p)).symm
            linarith
          have hpow_ge : w ^ p ≤ ((w - 0 * x) / x ^ β) ^ δ := by
            calc w ^ p = (w ^ (1 - β * p)) ^ δ := by rw [← Real.rpow_mul hw_pos.le, hp_id]
              _ ≤ ((w - 0 * x) / x ^ β) ^ δ :=
                  Real.rpow_le_rpow (Real.rpow_nonneg hw_pos.le _) harg_ge hδ0.le
          rw [weibullTailSurvival_of_pos harg_pos]
          refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (laplacePDFReal_nonneg 0 1 x)
          nlinarith [min_le_left γ 1, Real.rpow_pos_of_pos hw_pos p]
        calc
          ∫ x in Set.Ioc w (w ^ p),
              weibullTailSurvival γ δ ((w - 0 * x) / x ^ β) * laplacePDFReal 0 1 x
              ≤ ∫ x in Set.Ioc w (w ^ p), Real.exp (-c * w ^ p) * laplacePDFReal 0 1 x :=
                setIntegral_mono_on
                  ((integrableOn_htIntegrand hγ0.le).mono_set Set.Ioc_subset_Ioi_self)
                  ((integrable_laplacePDFReal (b := 1) 0).const_mul _).integrableOn
                  measurableSet_Ioc hpt1
          _ = Real.exp (-c * w ^ p) * ∫ x in Set.Ioc w (w ^ p), laplacePDFReal 0 1 x :=
                integral_const_mul _ _
          _ ≤ Real.exp (-c * w ^ p) * 1 := mul_le_mul_of_nonneg_left
                ((setIntegral_le_integral (integrable_laplacePDFReal (b := 1) 0)
                  (Eventually.of_forall fun x ↦ laplacePDFReal_nonneg 0 1 x)).trans_eq
                  (integral_laplacePDFReal zero_lt_one 0))
                (Real.exp_pos _).le
          _ = Real.exp (-c * w ^ p) := mul_one _
      have hpiece2 :
          ∫ x in Set.Ioi (w ^ p),
              weibullTailSurvival γ δ ((w - 0 * x) / x ^ β) * laplacePDFReal 0 1 x ≤
            Real.exp (-c * w ^ p) := by
        refine (integral_Ioi_weibull_le_exp (γ := γ) (δ := δ) (α := 0) (β := β) hγ0.le hw_le_wp
          (Real.rpow_nonneg hw_pos.le p)).trans ?_
        have hexp_le : Real.exp (-(w ^ p)) ≤ Real.exp (-c * w ^ p) :=
          Real.exp_le_exp.mpr (by nlinarith [min_le_right γ 1, Real.rpow_pos_of_pos hw_pos p])
        linarith [Real.exp_pos (-(w ^ p))]
      linarith
  rw [ProbabilityTheory.tendsto_asympIndepLevel_iff_tendsto_expScale π 0]
  have hshift_bounds : ∀ᶠ u : ℝ in atTop,
      0 < s (u - Real.log 2) ∧ s (u - Real.log 2) ≤ 2 * Real.exp (-c * (u - Real.log 2) ^ p) :=
    ((tendsto_atTop_add_const_right atTop (-Real.log 2) tendsto_id).eventually
      hs_bounds).mono fun u hu ↦ by
        simpa only [Function.comp_apply, id_eq, ← sub_eq_add_neg] using hu
  have hden_lim :
      Tendsto (fun u : ℝ ↦ (c * (u - Real.log 2) ^ p - Real.log 2) / u) atTop atTop := by
    have h1 : Tendsto (fun u : ℝ ↦ (u - Real.log 2) / u) atTop (𝓝 1) := by
      have hlim := (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := Real.log 2)).div_atTop tendsto_id)
      rw [sub_zero] at hlim
      exact hlim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun u hu ↦ by
        dsimp only [id_eq]; field_simp [hu.ne'])
    have h2 : Tendsto (fun u : ℝ ↦ (u - Real.log 2) ^ (p - 1)) atTop atTop :=
      (tendsto_rpow_atTop (sub_pos.mpr hp_gt1)).comp
        (tendsto_atTop_add_const_right atTop (-Real.log 2) tendsto_id)
    have hprod : Tendsto (fun u : ℝ ↦ (u - Real.log 2) ^ p / u) atTop atTop := by
      refine (h1.pos_mul_atTop zero_lt_one h2).congr'
        ((eventually_gt_atTop (Real.log 2)).mono fun u hu ↦ ?_)
      have hpow : (u - Real.log 2) ^ p = (u - Real.log 2) * (u - Real.log 2) ^ (p - 1) := by
        have hadd := (Real.rpow_add (sub_pos.mpr hu) 1 (p - 1)).symm
        simpa [Real.rpow_one, add_sub_cancel] using hadd.symm
      dsimp only; rw [hpow]; ring
    exact ((hprod.const_mul_atTop hc_pos).atTop_add
      ((tendsto_const_nhds (x := -Real.log 2)).div_atTop tendsto_id)).congr
      fun u ↦ by dsimp only [id_eq]; ring
  have hmaj : Tendsto (fun u : ℝ ↦ u / (c * (u - Real.log 2) ^ p - Real.log 2)) atTop (𝓝 0) := by
    refine (tendsto_inv_atTop_zero.comp hden_lim).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), hden_lim.eventually_gt_atTop 0] with u hu hpos
    dsimp only [Function.comp_apply]
    have hne : c * (u - Real.log 2) ^ p - Real.log 2 ≠ 0 := fun h0 ↦ by
      rw [h0, zero_div] at hpos; exact lt_irrefl 0 hpos
    field_simp [hu.ne', hne]
  have hev_surv : ∀ᶠ u : ℝ in atTop,
      ProbabilityTheory.expScaleJointSurvival π u = s (u - Real.log 2) :=
    (eventually_gt_atTop (Real.log 2)).mono fun u hu ↦ by
      rw [ProbabilityTheory.expScaleJointSurvival_def, hfst, hsnd,
        ProbabilityTheory.quantile_stdLaplace_one_sub_exp hu]
  refine squeeze_zero' ?_ ?_ hmaj
  · filter_upwards [eventually_gt_atTop (Real.log 2), hshift_bounds, hev_surv] with
      u hu ⟨hs_pos, _⟩ hsurv
    rw [hsurv, ← neg_div_neg_eq, neg_neg]
    have hs_le : s (u - Real.log 2) ≤ Real.exp (-u) :=
      hsurv ▸ ProbabilityTheory.expScaleJointSurvival_le_exp_neg π u
    have hlog_neg : Real.log (s (u - Real.log 2)) < 0 :=
      lt_of_le_of_lt (Real.log_le_log hs_pos hs_le)
        (by rw [Real.log_exp]; linarith [Real.log_pos one_lt_two])
    exact div_nonneg (lt_trans (Real.log_pos one_lt_two) hu).le (neg_nonneg.mpr hlog_neg.le)
  · filter_upwards [eventually_gt_atTop (Real.log 2), hshift_bounds, hev_surv,
      hden_lim.eventually_gt_atTop 0] with u hu ⟨hs_pos, hs_ub⟩ hsurv hden_pos
    rw [hsurv, ← neg_div_neg_eq, neg_neg]
    have hlog_le : Real.log (s (u - Real.log 2)) ≤ Real.log 2 - c * (u - Real.log 2) ^ p := by
      calc Real.log (s (u - Real.log 2))
          ≤ Real.log (2 * Real.exp (-c * (u - Real.log 2) ^ p)) := Real.log_le_log hs_pos hs_ub
        _ = Real.log 2 - c * (u - Real.log 2) ^ p := by
            rw [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp]; ring
    have hden_gt : 0 < c * (u - Real.log 2) ^ p - Real.log 2 :=
      (div_pos_iff.mp hden_pos).resolve_right
        (fun hneg ↦ by linarith [Real.log_pos one_lt_two]) |>.1
    exact div_le_div_of_nonneg_left (lt_trans (Real.log_pos one_lt_two) hu).le hden_gt (by linarith)

private noncomputable def htRow67Obj (γ δ s : ℝ) : ℝ :=
  γ * s ^ (-(δ - 1)) + s

private lemma htRow67Obj_eq_of_mem {β γ δ u s : ℝ} (hβ1 : β < 1) (hδ : δ = (1 - β)⁻¹)
    (hu : 0 < u) (hs : 1 ≤ s) :
    weibullTailSurvival γ δ ((u - 0 * (s * u)) / (s * u) ^ β) * laplacePDFReal 0 1 (s * u) =
      (1 / 2) * Real.exp (-u * htRow67Obj γ δ s) := by
  have hs0 : 0 < s := lt_of_lt_of_le zero_lt_one hs
  have hsu0 : 0 < s * u := mul_pos hs0 hu
  have h1mβ : 0 < 1 - β := sub_pos.mpr hβ1
  have harg_pos : 0 < (u - 0 * (s * u)) / (s * u) ^ β := by
    simp only [zero_mul, sub_zero]; exact div_pos hu (Real.rpow_pos_of_pos hsu0 β)
  have hpow_eq : ((u - 0 * (s * u)) / (s * u) ^ β) ^ δ = u * s ^ (-(δ - 1)) := by
    simp only [zero_mul, sub_zero]
    rw [Real.div_rpow hu.le (Real.rpow_nonneg hsu0.le β), Real.mul_rpow hs0.le hu.le,
      Real.mul_rpow (Real.rpow_nonneg hs0.le _) (Real.rpow_nonneg hu.le _),
      ← Real.rpow_mul hs0.le, ← Real.rpow_mul hu.le]
    have h1 : δ - β * δ = 1 := by
      have : (1 - β) * δ = 1 := by rw [hδ, mul_inv_cancel₀ h1mβ.ne']
      linarith
    have h2 : β * δ = δ - 1 := by linarith
    calc u ^ δ / (s ^ (β * δ) * u ^ (β * δ))
        = (u ^ δ / u ^ (β * δ)) * (s ^ (β * δ))⁻¹ := by ring
      _ = u * s ^ (-(δ - 1)) := by
          rw [← Real.rpow_sub hu, h1, Real.rpow_one, ← Real.rpow_neg hs0.le, h2]
  rw [weibullTailSurvival_of_pos harg_pos, hpow_eq, laplacePDFReal_std_of_pos hsu0]
  dsimp only [htRow67Obj]
  rw [mul_left_comm, ← Real.exp_add]
  congr 2; ring

private lemma deriv_htRow67Obj {γ δ s : ℝ} (hs0 : 0 < s) :
    deriv (htRow67Obj γ δ) s = 1 - γ * (δ - 1) * s ^ (-δ) := by
  have hd_pow : HasDerivAt (fun t : ℝ ↦ t ^ (-(δ - 1))) (1 * (-(δ - 1)) * s ^ (-(δ - 1) - 1)) s :=
    (hasDerivAt_id' s).rpow_const (p := -(δ - 1)) (Or.inl hs0.ne')
  have hd : HasDerivAt (htRow67Obj γ δ) (γ * (1 * (-(δ - 1)) * s ^ (-(δ - 1) - 1)) + 1) s :=
    (hd_pow.const_mul γ).add (hasDerivAt_id' s)
  rw [hd.deriv]
  have hexp : -(δ - 1) - 1 = -δ := by ring
  rw [hexp]; ring

private lemma asympIndepCoeff_row67_of_min {π : Measure (ℝ × ℝ)} {β γ δ u₀ s_star : ℝ}
    (h : IsExactHTModel π 0 β γ δ u₀) (hβ1 : β < 1) (hγ0 : 0 < γ)
    (hδ : δ = (1 - β)⁻¹) (hs_ge1 : 1 ≤ s_star)
    (hmin : ∀ s ≥ 1, htRow67Obj γ δ s_star ≤ htRow67Obj γ δ s) :
    ProbabilityTheory.asympIndepCoeff π = (htRow67Obj γ δ s_star)⁻¹ := by
  obtain ⟨_, hfst, hsnd, _, _, _, _, _, _, _, _⟩ := (isExactHTModel_def π 0 β γ δ u₀).mp h
  set m := htRow67Obj γ δ s_star
  have hm_pos : 0 < m := by dsimp only [m, htRow67Obj]; positivity
  set B : ℝ := max (s_star + 1) (2 * m)
  have hm_lt_B : m < B := lt_of_lt_of_le (lt_two_mul_self hm_pos) (le_max_right _ _)
  have hB_gt1 : 1 < B := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hs_repr := ht_surv_eventually_eq h
  have hub_base : ∀ᶠ u : ℝ in atTop,
      π.real (Set.Ioi u ×ˢ Set.Ioi u) ≤ ((1 / 2) * (B - 1) * u + 1 / 2) * Real.exp (-m * u) := by
    filter_upwards [eventually_ge_atTop (max u₀ 1), hs_repr] with u hu hrep
    have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hu)
    have hu_lt_Bu : u < B * u := by nlinarith
    rw [hrep, split_integral_Ioi_at hu_lt_Bu.le (integrableOn_htIntegrand hγ0.le)]
    have hpiece1 :
        ∫ x in Set.Ioc u (B * u),
            weibullTailSurvival γ δ ((u - 0 * x) / x ^ β) * laplacePDFReal 0 1 x ≤
          ((1 / 2) * Real.exp (-m * u)) * (B * u - u) := by
      refine integral_Ioc_const_le hu_lt_Bu.le
        ((integrableOn_htIntegrand hγ0.le).mono_set Set.Ioc_subset_Ioi_self) fun x hx ↦ ?_
      have ht_ge1 : 1 ≤ x / u := (one_le_div hu_pos).mpr hx.1.le
      rw [← div_mul_cancel₀ x hu_pos.ne', htRow67Obj_eq_of_mem hβ1 hδ hu_pos ht_ge1]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
      nlinarith [hmin (x / u) ht_ge1]
    have hpiece2 :
        ∫ x in Set.Ioi (B * u),
            weibullTailSurvival γ δ ((u - 0 * x) / x ^ β) * laplacePDFReal 0 1 x ≤
          (1 / 2) * Real.exp (-m * u) :=
      (integral_Ioi_weibull_le_exp (γ := γ) (δ := δ) (α := 0) (β := β) hγ0.le
        hu_lt_Bu.le (by positivity)).trans (by
          rw [div_eq_mul_inv (Real.exp _), mul_comm (Real.exp _), ← one_div]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by norm_num))
    have hlen : B * u - u = (B - 1) * u := by ring
    rw [hlen] at hpiece1
    linarith
  have hcont : ContinuousOn (htRow67Obj γ δ) (Set.Ici (1 : ℝ)) :=
    (continuousOn_const.mul (continuousOn_id.rpow_const fun _ ht ↦
      Or.inl (lt_of_lt_of_le zero_lt_one ht).ne')).add continuousOn_id
  have hlb_base : ∀ ε > 0, ∃ η₀ > 0, ∀ᶠ u in atTop,
      (η₀ * u) * Real.exp (-(m + ε) * u) ≤ π.real (Set.Ioi u ×ˢ Set.Ioi u) := by
    intro ε hε
    obtain ⟨δ₁, hδ₁_pos, hδ₁_spec⟩ := Metric.continuousWithinAt_iff.mp (hcont s_star hs_ge1) ε hε
    set η₁ : ℝ := δ₁ / 2
    have hη₁_pos : 0 < η₁ := half_pos hδ₁_pos
    refine ⟨(1 / 2) * η₁, by positivity, ?_⟩
    filter_upwards [eventually_ge_atTop (max u₀ 1), hs_repr] with u hu hrep
    have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hu)
    have hu_le_su : u ≤ s_star * u := le_mul_of_one_le_left hu_pos.le hs_ge1
    have hsu_lt : s_star * u < (s_star + η₁) * u := by nlinarith
    rw [hrep]
    calc ((1 / 2) * η₁ * u) * Real.exp (-(m + ε) * u)
        = ((1 / 2) * Real.exp (-(m + ε) * u)) * ((s_star + η₁) * u - s_star * u) := by ring
      _ ≤ ∫ x in Set.Ioo (s_star * u) ((s_star + η₁) * u),
            weibullTailSurvival γ δ ((u - 0 * x) / x ^ β) * laplacePDFReal 0 1 x := by
          refine le_integral_Ioo_const hsu_lt.le
            ((integrableOn_htIntegrand hγ0.le).mono_set fun _ hx ↦ lt_of_le_of_lt hu_le_su hx.1)
            fun x hx ↦ ?_
          set t : ℝ := x / u
          have ht_gt : s_star < t := (lt_div_iff₀ hu_pos).mpr (by simpa [mul_comm] using hx.1)
          have ht_lt : t < s_star + η₁ := (div_lt_iff₀ hu_pos).mpr (by simpa [mul_comm] using hx.2)
          have hdist : dist t s_star < δ₁ := by
            rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht_gt)]; dsimp only [η₁] at ht_lt; linarith
          have hd := hδ₁_spec (le_trans hs_ge1 ht_gt.le) hdist
          rw [Real.dist_eq, abs_lt] at hd
          rw [← div_mul_cancel₀ x hu_pos.ne',
            htRow67Obj_eq_of_mem hβ1 hδ hu_pos (le_trans hs_ge1 ht_gt.le)]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
          nlinarith [hd.1, hd.2]
      _ ≤ ∫ x in Set.Ioi u,
            weibullTailSurvival γ δ ((u - 0 * x) / x ^ β) * laplacePDFReal 0 1 x :=
          integral_Ioo_le_integral_Ioi hu_le_su (integrableOn_htIntegrand hγ0.le) fun x ↦
            mul_nonneg (weibullTailSurvival_nonneg _ _ _) (laplacePDFReal_nonneg 0 1 x)
  exact asympIndepCoeff_eq_inv_of_linear_upper hfst hsnd hm_pos (by positivity)
    (by norm_num) hub_base hlb_base

/-- **Table 1, Row 6 (, Section 4):**
for $\alpha = 0$, $\beta \in (0, 1)$, $\gamma \in (0, (1 - \beta)/\beta]$, and
$\delta = (1 - \beta)^{-1}$, the Ledford--Tawn coefficient of tail dependence equals
$(\gamma + 1)^{-1}$. -/
theorem table1_row6 {π : Measure (ℝ × ℝ)} {β γ δ u₀ : ℝ}
    (h : IsExactHTModel π 0 β γ δ u₀)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hγ0 : 0 < γ) (hγ1 : γ ≤ (1 - β) / β)
    (hδ : δ = (1 - β)⁻¹) :
    ProbabilityTheory.asympIndepCoeff π = (γ + 1)⁻¹ := by
  have h1mβ : 0 < 1 - β := sub_pos.mpr hβ1
  have hδ_gt1 : 1 < δ := hδ ▸ (one_lt_inv₀ h1mβ).mpr (by linarith)
  have hγ_δ1 : γ * (δ - 1) ≤ 1 := by
    have h1 : γ * β ≤ 1 - β := (le_div_iff₀ hβ0).mp hγ1
    have h2 : δ - 1 = β / (1 - β) := by rw [hδ]; field_simp [h1mβ.ne']; ring
    rw [h2, ← mul_div_assoc, div_le_one h1mβ]; linarith
  have hmono : MonotoneOn (htRow67Obj γ δ) (Set.Ici (1 : ℝ)) := by
    refine (strictMonoOn_of_deriv_pos (convex_Ici (1 : ℝ))
      ((continuousOn_const.mul (continuousOn_id.rpow_const fun _ ht ↦
        Or.inl (lt_of_lt_of_le zero_lt_one ht).ne')).add continuousOn_id)
      fun t ht ↦ ?_).monotoneOn
    rw [interior_Ici] at ht
    have ht0 : 0 < t := lt_trans zero_lt_one ht
    change 0 < deriv (htRow67Obj γ δ) t
    rw [deriv_htRow67Obj ht0, Real.rpow_neg ht0.le δ]
    have hpow_lt : (t ^ δ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (Real.one_lt_rpow ht (by linarith))
    nlinarith [mul_pos hγ0 (sub_pos.mpr hδ_gt1)]
  simpa [htRow67Obj] using asympIndepCoeff_row67_of_min h hβ1 hγ0 hδ le_rfl
    fun s hs ↦ hmono le_rfl hs hs

/-- **Table 1, Row 7 (, Section 4):**
for $\alpha = 0$, $\beta \in (0, 1)$, $\gamma \ge (1 - \beta)/\beta$, and
$\delta = (1 - \beta)^{-1}$, the Ledford--Tawn coefficient of tail dependence equals
$\gamma^{-1/\delta}(\delta - 1)^{1 - 1/\delta} / \delta$. -/
theorem table1_row7 {π : Measure (ℝ × ℝ)} {β γ δ u₀ : ℝ}
    (h : IsExactHTModel π 0 β γ δ u₀)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hγ : (1 - β) / β ≤ γ) (hδ : δ = (1 - β)⁻¹) :
    ProbabilityTheory.asympIndepCoeff π = γ ^ (-(1 / δ)) * (δ - 1) ^ (1 - 1 / δ) / δ := by
  have h1mβ : 0 < 1 - β := sub_pos.mpr hβ1
  have hδ_gt1 : 1 < δ := hδ ▸ (one_lt_inv₀ h1mβ).mpr (by linarith)
  have hδ_pos : 0 < δ := lt_trans zero_lt_one hδ_gt1
  have hδ1_pos : 0 < δ - 1 := sub_pos.mpr hδ_gt1
  have h1_le_γδ1 : 1 ≤ γ * (δ - 1) := by
    have h1 : 1 - β ≤ γ * β := (div_le_iff₀ hβ0).mp hγ
    have h2 : δ - 1 = β / (1 - β) := by rw [hδ]; field_simp [h1mβ.ne']; ring
    rw [h2, ← mul_div_assoc, one_le_div h1mβ]; linarith
  have hγ0 : 0 < γ := pos_of_mul_pos_left (lt_of_lt_of_le zero_lt_one h1_le_γδ1) hδ1_pos.le
  set s_star : ℝ := (γ * (δ - 1)) ^ (1 / δ)
  have hs_ge1 : 1 ≤ s_star := Real.one_le_rpow h1_le_γδ1 (by positivity)
  have hs_pow : s_star ^ δ = γ * (δ - 1) := by
    dsimp only [s_star]
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hδ_pos.ne', Real.rpow_one]
  have hcont : ContinuousOn (htRow67Obj γ δ) (Set.Ici (1 : ℝ)) :=
    (continuousOn_const.mul (continuousOn_id.rpow_const fun _ ht ↦
      Or.inl (lt_of_lt_of_le zero_lt_one ht).ne')).add continuousOn_id
  have hanti : AntitoneOn (htRow67Obj γ δ) (Set.Icc (1 : ℝ) s_star) := by
    refine (strictAntiOn_of_deriv_neg (convex_Icc (1 : ℝ) s_star)
      (hcont.mono (Set.Icc_subset_Ici_self)) fun t ht ↦ ?_).antitoneOn
    rw [interior_Icc] at ht
    have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht.1.le
    change deriv (htRow67Obj γ δ) t < 0
    rw [deriv_htRow67Obj ht0, Real.rpow_neg ht0.le δ, ← div_eq_mul_inv]
    have ht_pow := hs_pow ▸ Real.rpow_lt_rpow ht0.le ht.2 hδ_pos
    linarith [(one_lt_div (Real.rpow_pos_of_pos ht0 δ)).mpr ht_pow]
  have hmono : MonotoneOn (htRow67Obj γ δ) (Set.Ici s_star) := by
    refine (strictMonoOn_of_deriv_pos (convex_Ici s_star)
      (hcont.mono (Set.Ici_subset_Ici.mpr hs_ge1)) fun t ht ↦ ?_).monotoneOn
    rw [interior_Ici] at ht
    have ht0 : 0 < t := lt_trans (lt_of_lt_of_le zero_lt_one hs_ge1) ht
    change 0 < deriv (htRow67Obj γ δ) t
    rw [deriv_htRow67Obj ht0, Real.rpow_neg ht0.le δ, ← div_eq_mul_inv]
    have ht_pow := hs_pow ▸ Real.rpow_lt_rpow (by positivity) ht hδ_pos
    linarith [(div_lt_one (Real.rpow_pos_of_pos ht0 δ)).mpr ht_pow]
  have heq := asympIndepCoeff_row67_of_min h hβ1 hγ0 hδ hs_ge1 fun s hs ↦ by
    rcases le_total s_star s with hss | hss
    · exact hmono le_rfl hss hss
    · exact hanti ⟨hs, hss⟩ ⟨hs_ge1, le_rfl⟩ hss
  rw [heq]
  have hs0 : 0 < s_star := lt_of_lt_of_le zero_lt_one hs_ge1
  have hval : htRow67Obj γ δ s_star = γ ^ (1 / δ) * δ * (δ - 1) ^ (-(1 - 1 / δ)) := by
    have hneg : s_star ^ (-(δ - 1)) = (s_star ^ δ)⁻¹ * s_star := by
      have h1 := (Real.rpow_add hs0 (-δ) 1).symm
      rw [Real.rpow_one, Real.rpow_neg hs0.le δ] at h1
      convert h1.symm using 2; ring
    have hd1_neg : (δ - 1) ^ (-(1 - 1 / δ)) = (δ - 1)⁻¹ * (δ - 1) ^ (1 / δ) := by
      have h1 := (Real.rpow_add hδ1_pos (-1) (1 / δ)).symm
      rw [Real.rpow_neg_one] at h1
      convert h1.symm using 2; ring
    dsimp only [htRow67Obj]
    rw [hneg, hs_pow, show s_star = γ ^ (1 / δ) * (δ - 1) ^ (1 / δ) from
      Real.mul_rpow hγ0.le hδ1_pos.le, hd1_neg]
    field_simp [hγ0.ne', hδ1_pos.ne']; ring
  rw [hval, mul_inv, mul_inv, Real.rpow_neg hγ0.le, Real.rpow_neg hδ1_pos.le, inv_inv]
  ring

end Papers.arxiv_2202_11673
