module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Kon'kov, "On blow-up conditions for
   solutions of differential inequalities with $\varphi$-Laplacian", arXiv:2212.13493v1,
   https://arxiv.org/abs/2212.13493v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_13493.Example2Inv

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Example 2: Repaired Logarithmic-Power Blow-up Theorem (`ν < -p`, `s > -p`)

Formalization of the blow-up theorem of Section 2, Example 2 (`main.tex:729-824`, `\label{e2.2.1}`–
`\label{e2.2.3}`) using Theorem 2.2 (`theorem_2_2`) in the repaired regime $\nu < -p$ and
$s > -p$, both for arbitrary profiles satisfying the repaired `(e2.2.2)` asymptotics
(`example_2_of_asymp`) and for the explicit repaired profile `example2PhiRepaired p ν`
(`example_2`).

## Main declarations

* `Papers.«arxiv-2212.13493».integrableOn_targetIntegrand22_of_asymp`,
  `Papers.«arxiv-2212.13493».integrableOn_targetIntegrand21_of_asymp`,
  `Papers.«arxiv-2212.13493».not_integrableOn_thm22SourceIntegrand_of_asymp`:
  verification of Theorem 2.2 integral hypotheses `(t2.2.1)`, `(t2.1.1)`, and `(t2.2.2)`.
* `Papers.«arxiv-2212.13493».example_2_of_asymp`, `Papers.«arxiv-2212.13493».example_2`:
  nonexistence of nontrivial nonnegative weak solutions of $\mathcal{L}_\varphi u \ge c(x)|u|^{p-1}$
  in $\mathbb{R}^n$ for $\nu < -p$ and $s > -p$.

## Source correspondence

Read against `main.tex` (`arXiv:2212.13493`):

* Section 2, Example 2 (`main.tex:729-824`, `\label{e2.2.1}`–`\label{e2.2.3}`):
  `example_2_of_asymp`, `example_2`.

## Formalization notes

1. In `(e2.2.2)` (`main.tex:752-758`), the small-$t$ exponent $-\nu$ breaks `(1.7)` when
   $\nu < 0$; repairing it to $\nu$ restores `(1.7)` (`Example2Inv.lean`).
2. In `(e2.2.3)` (`main.tex:820`), $s \ge -p$ fails at $s = -p$ for every $n \ge 2$ (`Examples` /
   `Example2Sharpness.lean` gives explicit positive weak solutions); the sharp range is $s > -p$.
See `README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped NNReal Topology

namespace Papers.arxiv_2212_13493

/-! ### 1. Improper integral criteria for `(t2.2.1)`, `(t2.1.1)`, and `(t2.2.2)` -/

section Example2Integrals

private lemma etaInv_pos_local {n : ℕ} {φ : ℝ → ℝ} (hφ : IsPhiProfile n φ) {y : ℝ} (hy : 0 < y) :
    0 < etaInv φ y :=
  Subadditive.conjScaleInv_pos (bijOn_phiInv hφ) (strictMonoOn_phiInv hφ) hy

private lemma etaInv_le_of_le_etaTransform {n : ℕ} {φ : ℝ → ℝ} (hφ : IsPhiProfile n φ)
    {y z : ℝ} (hy : 0 < y) (hz : 0 < z) (hle : y ≤ etaTransform φ z) :
    etaInv φ y ≤ z := by
  have hmono := (Subadditive.strictMonoOn_conjScaleInv (bijOn_phiInv hφ)
    (strictMonoOn_phiInv hφ)).monotoneOn hy
    (Subadditive.conjScaleTransform_pos (bijOn_phiInv hφ).mapsTo hz) hle
  rwa [Subadditive.conjScaleInv_conjScaleTransform
    (bijOn_phiInv hφ) (strictMonoOn_phiInv hφ) hz] at hmono

private lemma etaTransform_pos_local {n : ℕ} {φ : ℝ → ℝ} (hφ : IsPhiProfile n φ)
    {t : ℝ} (ht : 0 < t) : 0 < etaTransform φ t :=
  Subadditive.conjScaleTransform_pos (bijOn_phiInv hφ).mapsTo ht

private lemma monotoneOn_etaInv_local {n : ℕ} {φ : ℝ → ℝ} (hφ : IsPhiProfile n φ) :
    MonotoneOn (etaInv φ) (Ioi 0) :=
  (Subadditive.strictMonoOn_conjScaleInv (bijOn_phiInv hφ) (strictMonoOn_phiInv hφ)).monotoneOn

/-- Integrability of $t \mapsto (\log t)^\alpha / t$ on $(R, \infty)$ for $\alpha < -1$ and
$R > 1$. -/
theorem integrableOn_log_rpow_div_self_of_lt {α R : ℝ} (hα : α < -1) (hR : 1 < R) :
    IntegrableOn (fun t : ℝ ↦ (Real.log t) ^ α * t⁻¹) (Ioi R) volume := by
  have hα1_neg : α + 1 < 0 := by linarith
  have hα1_ne : α + 1 ≠ 0 := hα1_neg.ne
  let F : ℝ → ℝ := fun t ↦ (Real.log t) ^ (α + 1) / (α + 1)
  have hderiv : ∀ t ∈ Ici R, HasDerivAt F ((Real.log t) ^ α * t⁻¹) t := by
    intro t ht
    have ht_gt1 : 1 < t := hR.trans_le (mem_Ici.mp ht)
    have ht_pos : 0 < t := zero_lt_one.trans ht_gt1
    have hlog_pos : 0 < Real.log t := Real.log_pos ht_gt1
    have h0 : HasDerivAt (fun s : ℝ ↦ (Real.log s) ^ (α + 1))
        ((α + 1) * (Real.log t) ^ (α + 1 - 1) * t⁻¹) t := by
      convert (Real.hasDerivAt_log ht_pos.ne').rpow_const (Or.inl hlog_pos.ne') using 1
      ring
    convert h0.div_const (α + 1) using 1
    have hexp : (α + 1 - 1) = α := by ring
    rw [hexp]
    field_simp [hα1_ne]
  have hnn : ∀ t ∈ Ioi R, 0 ≤ (Real.log t) ^ α * t⁻¹ := by
    intro t ht
    have ht_gt1 : 1 < t := hR.trans (mem_Ioi.mp ht)
    exact mul_nonneg (Real.rpow_nonneg (Real.log_pos ht_gt1).le α)
      (inv_nonneg.mpr (zero_lt_one.trans ht_gt1).le)
  have htend : Tendsto F atTop (𝓝 0) := by
    have hpos_neg : 0 < -(α + 1) := neg_pos.mpr hα1_neg
    have h1 : Tendsto (fun u : ℝ ↦ (u ^ (-(α + 1)))⁻¹) atTop (𝓝 0) :=
      (tendsto_rpow_atTop hpos_neg).inv_tendsto_atTop
    have h2 : Tendsto (fun t : ℝ ↦ (Real.log t) ^ (α + 1)) atTop (𝓝 0) := by
      refine (h1.comp Real.tendsto_log_atTop).congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
      dsimp only [Function.comp_apply]
      rw [← Real.rpow_neg (Real.log_pos ht).le, neg_neg]
    simpa [F, zero_div] using h2.div_const (α + 1)
  exact integrableOn_Ioi_deriv_of_nonneg' hderiv hnn htend

/-- Verification of `(t2.2.1)`: $\int_1^\infty dt / \varphi^{-1}(t^{p-1}) < \infty$ when
$\nu < -p$. -/
theorem integrableOn_targetIntegrand22_of_asymp {n : ℕ} {p ν : ℝ} (hp : 1 < p) (hν : ν < -p)
    {φ : ℝ → ℝ} (hφ : IsPhiProfile n φ)
    (h_top : ∃ a₁ a₂ T₀ : ℝ, 0 < a₁ ∧ 0 < a₂ ∧ 1 < T₀ ∧
      ∀ t ≥ T₀, a₁ * t ^ (p - 1) * (Real.log t) ^ ν ≤ φ t ∧
        φ t ≤ a₂ * t ^ (p - 1) * (Real.log t) ^ ν) :
    IntegrableOn (targetIntegrand22 φ (fun t ↦ if 0 < t then t ^ (p - 1) else 0))
      (Ioi 1) volume := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hν_nonpos : ν ≤ 0 := by linarith
  obtain ⟨c₁, _, Y₀, hc₁, _, hY₀_gt1, hinv_top⟩ := phiInv_asymp_top_of_asymp hp hν_nonpos hφ h_top
  let g : ℝ → ℝ := fun t ↦ if 0 < t then t ^ (p - 1) else 0
  have hg_meas : Measurable g :=
    Measurable.ite measurableSet_Ioi (measurable_id.pow_const _) measurable_const
  have hmeas : AEStronglyMeasurable (targetIntegrand22 φ g) (volume.restrict (Ioi 1)) := by
    have hm : Measurable (targetIntegrand22 φ g) := by
      change Measurable (fun t ↦ 1 / phiInv φ (g t))
      exact measurable_const.div ((continuous_phiInv hφ).measurable.comp hg_meas)
    exact hm.aestronglyMeasurable
  set T₀ : ℝ := max (Y₀ ^ (1 / (p - 1))) 2
  have hT₀_gt1 : 1 < T₀ := lt_of_lt_of_le one_lt_two (le_max_right _ _)
  have hα_lt : ν / (p - 1) < -1 := by rw [div_lt_iff₀ hp1]; linarith
  set C₀ : ℝ := (c₁ * (p - 1) ^ (-ν / (p - 1)))⁻¹
  have hC₀_pos : 0 < C₀ := by dsimp [C₀]; positivity
  have hint_Ioi : IntegrableOn (targetIntegrand22 φ g) (Ioi T₀) volume := by
    have hdom := (integrableOn_log_rpow_div_self_of_lt hα_lt hT₀_gt1).const_mul C₀
    refine hdom.mono' (hmeas.mono_measure (Measure.restrict_mono (Ioi_subset_Ioi hT₀_gt1.le)
      le_rfl)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_ge_T₀ : T₀ ≤ t := (mem_Ioi.mp ht).le
    have ht_gt1 : 1 < t := hT₀_gt1.trans_le ht_ge_T₀
    have ht_pos : 0 < t := zero_lt_one.trans ht_gt1
    have hlog_pos : 0 < Real.log t := Real.log_pos ht_gt1
    have hy_ge : Y₀ ≤ t ^ (p - 1) := by
      have h1 : Y₀ ^ (1 / (p - 1)) ≤ t := (le_max_left _ _).trans ht_ge_T₀
      have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (zero_lt_one.trans hY₀_gt1).le _) h1 hp1.le
      rwa [← Real.rpow_mul (zero_lt_one.trans hY₀_gt1).le, one_div_mul_cancel hp1.ne',
        Real.rpow_one] at h2
    have hphi_gt : c₁ * (p - 1) ^ (-ν / (p - 1)) * t * (Real.log t) ^ (-ν / (p - 1)) ≤
        phiInv φ (t ^ (p - 1)) := by
      have h1 := (hinv_top (t ^ (p - 1)) hy_ge).1
      have hrpow_t : (t ^ (p - 1)) ^ (1 / (p - 1)) = t := by
        rw [← Real.rpow_mul ht_pos.le, mul_one_div_cancel hp1.ne', Real.rpow_one]
      have hlog_eq : Real.log (t ^ (p - 1)) ^ (-ν / (p - 1)) =
          (p - 1) ^ (-ν / (p - 1)) * (Real.log t) ^ (-ν / (p - 1)) := by
        rw [Real.log_rpow ht_pos, Real.mul_rpow hp1.le hlog_pos.le]
      rw [hrpow_t, hlog_eq] at h1
      linarith
    have hden_pos : 0 < c₁ * (p - 1) ^ (-ν / (p - 1)) * t * (Real.log t) ^ (-ν / (p - 1)) := by
      positivity
    have hphi_pos : 0 < phiInv φ (t ^ (p - 1)) := hden_pos.trans_le hphi_gt
    have hg_eq : g t = t ^ (p - 1) := by
      dsimp only [g]; exact ite_eq_left_iff.mpr fun h ↦ absurd ht_pos h
    rw [targetIntegrand22_def, hg_eq, Real.norm_of_nonneg (div_nonneg zero_le_one hphi_pos.le)]
    calc 1 / phiInv φ (t ^ (p - 1))
        ≤ 1 / (c₁ * (p - 1) ^ (-ν / (p - 1)) * t * (Real.log t) ^ (-ν / (p - 1))) :=
          one_div_le_one_div_of_le hden_pos hphi_gt
      _ = C₀ * ((Real.log t) ^ (ν / (p - 1)) * t⁻¹) := by
          have hlog_inv : ((Real.log t) ^ (-ν / (p - 1)))⁻¹ = (Real.log t) ^ (ν / (p - 1)) := by
            rw [← Real.rpow_neg hlog_pos.le, neg_div, neg_neg]
          dsimp only [C₀]
          rw [one_div, mul_inv, mul_inv, mul_inv, hlog_inv]
          ring
  have hint_Ioc : IntegrableOn (targetIntegrand22 φ g) (Ioc 1 T₀) volume := by
    have hφ1_pos : 0 < phiInv φ 1 := phiInv_pos hφ zero_lt_one
    have hdom : IntegrableOn (fun _ : ℝ ↦ 1 / phiInv φ 1) (Ioc 1 T₀) volume :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne)
    refine hdom.mono' (hmeas.mono_measure (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht_gt1 : 1 < t := ht.1
    have ht_pos : 0 < t := zero_lt_one.trans ht_gt1
    have hy_ge1 : 1 ≤ t ^ (p - 1) := Real.one_le_rpow ht_gt1.le hp1.le
    have hg_eq : g t = t ^ (p - 1) := by
      dsimp only [g]; exact ite_eq_left_iff.mpr fun h ↦ absurd ht_pos h
    have hphi_ge : phiInv φ 1 ≤ phiInv φ (t ^ (p - 1)) :=
      (monotoneOn_phiInv hφ) (mem_Ici.mpr zero_le_one) (mem_Ici.mpr (zero_le_one.trans hy_ge1))
        hy_ge1
    rw [targetIntegrand22_def, hg_eq,
      Real.norm_of_nonneg (div_nonneg zero_le_one (hφ1_pos.trans_le hphi_ge).le)]
    exact one_div_le_one_div_of_le hφ1_pos hphi_ge
  rw [← Ioc_union_Ioi_eq_Ioi hT₀_gt1.le]
  exact hint_Ioc.union hint_Ioi

/-- Verification of `(t2.1.1)`:
$\int_1^\infty \eta^{-1}(t / \varphi^{-1}(t^{p-1})) \, dt / t < \infty$ when $\nu < -p$. -/
theorem integrableOn_targetIntegrand21_of_asymp {n : ℕ} {p ν : ℝ} (hp : 1 < p) (hν : ν < -p)
    {φ : ℝ → ℝ} (hφ : IsPhiProfile n φ)
    (h_top : ∃ a₁ a₂ T₀ : ℝ, 0 < a₁ ∧ 0 < a₂ ∧ 1 < T₀ ∧
      ∀ t ≥ T₀, a₁ * t ^ (p - 1) * (Real.log t) ^ ν ≤ φ t ∧
        φ t ≤ a₂ * t ^ (p - 1) * (Real.log t) ^ ν) :
    IntegrableOn (targetIntegrand21 φ (fun t ↦ if 0 < t then t ^ (p - 1) else 0))
      (Ioi 1) volume := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hν_nonpos : ν ≤ 0 := by linarith
  obtain ⟨c₁, c₂, Y₀, hc₁, hc₂, hY₀_gt1, hinv_top⟩ :=
    phiInv_asymp_top_of_asymp hp hν_nonpos hφ h_top
  let g : ℝ → ℝ := fun t ↦ if 0 < t then t ^ (p - 1) else 0
  have hg_meas : Measurable g :=
    Measurable.ite measurableSet_Ioi (measurable_id.pow_const _) measurable_const
  have hηInv_mono : Monotone (etaInv φ) := by
    intro a b hab
    rcases le_or_gt b 0 with hb0 | hb_pos
    · rw [etaInv_def, Subadditive.conjScaleInv_of_nonpos _ (hab.trans hb0),
        etaInv_def, Subadditive.conjScaleInv_of_nonpos _ hb0]
    · rcases le_or_gt a 0 with ha0 | ha_pos
      · rw [etaInv_def, Subadditive.conjScaleInv_of_nonpos _ ha0]
        exact (etaInv_pos_local hφ hb_pos).le
      · exact monotoneOn_etaInv_local hφ ha_pos hb_pos hab
  have hηInv_meas : Measurable (etaInv φ) := hηInv_mono.measurable
  have hmeas : AEStronglyMeasurable (targetIntegrand21 φ g) (volume.restrict (Ioi 1)) := by
    have hm : Measurable (targetIntegrand21 φ g) := by
      change Measurable (fun t ↦ etaInv φ (t / phiInv φ (g t)) / t)
      exact (hηInv_meas.comp (measurable_id.div
        ((continuous_phiInv hφ).measurable.comp hg_meas))).div measurable_id
    exact hm.aestronglyMeasurable
  set γ : ℝ := (ν / p - 1) / 2
  have hν_div_p : ν / p < -1 := (div_lt_iff₀ hp_pos).mpr (by linarith)
  have hγ_lt : γ < -1 := by dsimp [γ]; linarith
  have hγ_gt : ν / p < γ := by dsimp [γ]; linarith
  have hnegγ_gt1 : 1 < -γ := by linarith
  set β : ℝ := -ν / (p - 1)
  have hβ_pos : 0 < β := div_pos (by linarith) hp1
  set ε : ℝ := (γ * p - ν) / (p - 1)
  have hε_pos : 0 < ε := by
    have hgp : ν < γ * p := by
      calc ν = (ν / p) * p := (div_mul_cancel₀ ν hp_pos.ne').symm
        _ < γ * p := mul_lt_mul_of_pos_right hγ_gt hp_pos
    exact div_pos (sub_pos.mpr hgp) hp1
  obtain ⟨C_l, hC_l_pos, hC_l⟩ := log_rpow_le_const_mul_rpow (α := β) hβ_pos.le (half_pos hε_pos)
  set C_rhs : ℝ := (c₁ * (p - 1) ^ β)⁻¹
  have hC_rhs_pos : 0 < C_rhs := by dsimp [C_rhs]; positivity
  set c_eta : ℝ := (c₂ * (-γ) ^ β * C_l)⁻¹
  have hc_eta_pos : 0 < c_eta := by dsimp [c_eta]; positivity
  set L₀ : ℝ := max (max (Real.exp 1) (Y₀ ^ (1 / (-γ)))) ((C_rhs / c_eta) ^ (2 / ε))
  have hL₀_ge_exp1 : Real.exp 1 ≤ L₀ := (le_max_left _ _).trans (le_max_left _ _)
  have hL₀_pos : 0 < L₀ := (Real.exp_pos 1).trans_le hL₀_ge_exp1
  set T₁ : ℝ := max (max (Y₀ ^ (1 / (p - 1))) (Real.exp L₀)) 2
  have hT₁_gt1 : 1 < T₁ := lt_of_lt_of_le one_lt_two (le_max_right _ _)
  have hint_Ioi : IntegrableOn (targetIntegrand21 φ g) (Ioi T₁) volume := by
    refine (integrableOn_log_rpow_div_self_of_lt hγ_lt hT₁_gt1).mono'
      (hmeas.mono_measure (Measure.restrict_mono (Ioi_subset_Ioi hT₁_gt1.le) le_rfl)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_ge_T₁ : T₁ ≤ t := (mem_Ioi.mp ht).le
    have ht_gt1 : 1 < t := hT₁_gt1.trans_le ht_ge_T₁
    have ht_pos : 0 < t := zero_lt_one.trans ht_gt1
    have hlog_ge_L₀ : L₀ ≤ Real.log t := by
      have h1 : Real.exp L₀ ≤ t := (le_max_right _ _).trans ((le_max_left _ _).trans ht_ge_T₁)
      exact (Real.log_exp L₀).symm.trans_le (Real.log_le_log (Real.exp_pos _) h1)
    have hlog_ge_exp1 : Real.exp 1 ≤ Real.log t := hL₀_ge_exp1.trans hlog_ge_L₀
    have hlog_gt1 : 1 < Real.log t := (Real.one_lt_exp_iff.mpr zero_lt_one).trans_le hlog_ge_exp1
    have hlog_pos : 0 < Real.log t := zero_lt_one.trans hlog_gt1
    have hloglog_ge1 : 1 ≤ Real.log (Real.log t) := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) hlog_ge_exp1
    have hy_ge : Y₀ ≤ t ^ (p - 1) := by
      have h1 : Y₀ ^ (1 / (p - 1)) ≤ t :=
        (le_max_left _ _).trans ((le_max_left _ _).trans ht_ge_T₁)
      have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (zero_lt_one.trans hY₀_gt1).le _) h1 hp1.le
      rwa [← Real.rpow_mul (zero_lt_one.trans hY₀_gt1).le, one_div_mul_cancel hp1.ne',
        Real.rpow_one] at h2
    have hphi_gt : c₁ * (p - 1) ^ β * t * (Real.log t) ^ β ≤ phiInv φ (t ^ (p - 1)) := by
      have h1 := (hinv_top (t ^ (p - 1)) hy_ge).1
      have hrpow_t : (t ^ (p - 1)) ^ (1 / (p - 1)) = t := by
        rw [← Real.rpow_mul ht_pos.le, mul_one_div_cancel hp1.ne', Real.rpow_one]
      have hlog_eq : Real.log (t ^ (p - 1)) ^ β = (p - 1) ^ β * (Real.log t) ^ β := by
        rw [Real.log_rpow ht_pos, Real.mul_rpow hp1.le hlog_pos.le]
      rw [hrpow_t, hlog_eq] at h1
      linarith
    have hphi_pos : 0 < phiInv φ (t ^ (p - 1)) :=
      lt_of_lt_of_le (by positivity) hphi_gt
    have hrhs_le : t / phiInv φ (t ^ (p - 1)) ≤ C_rhs * (Real.log t) ^ (-β) := by
      have h1 : 1 / phiInv φ (t ^ (p - 1)) ≤
          1 / (c₁ * (p - 1) ^ β * t * (Real.log t) ^ β) :=
        one_div_le_one_div_of_le (by positivity) hphi_gt
      have h2 := mul_le_mul_of_nonneg_left h1 ht_pos.le
      rw [mul_one_div] at h2
      refine h2.trans_eq ?_
      have hlog_neg : ((Real.log t) ^ β)⁻¹ = (Real.log t) ^ (-β) :=
        (Real.rpow_neg hlog_pos.le β).symm
      dsimp only [C_rhs]
      rw [one_div, mul_inv, mul_inv, mul_inv, hlog_neg]
      field_simp [ht_pos.ne']
    set z : ℝ := (Real.log t) ^ γ
    have hz_pos : 0 < z := Real.rpow_pos_of_pos hlog_pos _
    have hz_inv_ge : Y₀ ≤ z⁻¹ := by
      have h1 : Y₀ ^ (1 / (-γ)) ≤ Real.log t :=
        ((le_max_right _ _).trans (le_max_left _ _)).trans hlog_ge_L₀
      have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (zero_lt_one.trans hY₀_gt1).le _) h1
        (zero_lt_one.trans hnegγ_gt1).le
      rw [← Real.rpow_mul (zero_lt_one.trans hY₀_gt1).le,
        one_div_mul_cancel (zero_lt_one.trans hnegγ_gt1).ne', Real.rpow_one] at h2
      simpa [z, Real.rpow_neg hlog_pos.le] using h2
    have hlog_zinv_pos : 0 < Real.log z⁻¹ :=
      Real.log_pos (hY₀_gt1.trans_le hz_inv_ge)
    have hlog_zinv_le : (Real.log z⁻¹) ^ β ≤ (-γ) ^ β * C_l * (Real.log t) ^ (ε / 2) := by
      have h1 : Real.log z⁻¹ = (-γ) * Real.log (Real.log t) := by
        dsimp only [z]; rw [← Real.rpow_neg hlog_pos.le, Real.log_rpow hlog_pos]
      rw [h1, Real.mul_rpow (by linarith) (zero_le_one.trans hloglog_ge1)]
      exact mul_le_mul_of_nonneg_left (hC_l (Real.log t) hlog_gt1.le) (by positivity) |>.trans_eq
        (by ring)
    have hphi_zinv_le : phiInv φ (1 / z) ≤
        c₂ * (-γ) ^ β * C_l * (Real.log t) ^ (-γ / (p - 1) + ε / 2) := by
      rw [one_div]
      have h1 := (hinv_top z⁻¹ hz_inv_ge).2
      have hpow_zinv : (z⁻¹) ^ (1 / (p - 1)) = (Real.log t) ^ (-γ / (p - 1)) := by
        dsimp only [z]
        rw [← Real.rpow_neg hlog_pos.le, ← Real.rpow_mul hlog_pos.le, mul_one_div]
      rw [hpow_zinv] at h1
      calc phiInv φ z⁻¹
          ≤ c₂ * (Real.log t) ^ (-γ / (p - 1)) * (Real.log z⁻¹) ^ β := h1
        _ ≤ c₂ * (Real.log t) ^ (-γ / (p - 1)) *
              ((-γ) ^ β * C_l * (Real.log t) ^ (ε / 2)) :=
            mul_le_mul_of_nonneg_left hlog_zinv_le
              (mul_nonneg hc₂.le (Real.rpow_nonneg hlog_pos.le _))
        _ = c₂ * (-γ) ^ β * C_l *
              ((Real.log t) ^ (-γ / (p - 1)) * (Real.log t) ^ (ε / 2)) := by ring
        _ = c₂ * (-γ) ^ β * C_l * (Real.log t) ^ (-γ / (p - 1) + ε / 2) := by
            rw [← Real.rpow_add hlog_pos]
    have hη_ge : c_eta * (Real.log t) ^ (-β + ε / 2) ≤ etaTransform φ z := by
      rw [etaTransform_def, Subadditive.conjScaleTransform_def]
      have h1 : z / (c₂ * (-γ) ^ β * C_l * (Real.log t) ^ (-γ / (p - 1) + ε / 2)) ≤
          z / phiInv φ (1 / z) :=
        div_le_div_of_nonneg_left hz_pos.le (phiInv_pos hφ (one_div_pos.mpr hz_pos)) hphi_zinv_le
      refine le_trans (le_of_eq ?_) h1
      have hexp_eq : γ - (-γ / (p - 1) + ε / 2) = -β + ε / 2 := by
        dsimp only [β, ε]
        field_simp [hp1.ne']
        ring
      have hpow_div : (Real.log t) ^ γ / (Real.log t) ^ (-γ / (p - 1) + ε / 2) =
          (Real.log t) ^ (-β + ε / 2) := by
        rw [← Real.rpow_sub hlog_pos, hexp_eq]
      dsimp only [z, c_eta]
      calc (c₂ * (-γ) ^ β * C_l)⁻¹ * (Real.log t) ^ (-β + ε / 2)
          = (c₂ * (-γ) ^ β * C_l)⁻¹ *
              ((Real.log t) ^ γ / (Real.log t) ^ (-γ / (p - 1) + ε / 2)) := by rw [hpow_div]
        _ = (Real.log t) ^ γ / (c₂ * (-γ) ^ β * C_l * (Real.log t) ^ (-γ / (p - 1) + ε / 2)) := by
            ring
    have hlog_eps : C_rhs ≤ c_eta * (Real.log t) ^ (ε / 2) := by
      have h1 : (C_rhs / c_eta) ^ (2 / ε) ≤ Real.log t := (le_max_right _ _).trans hlog_ge_L₀
      have h2 := Real.rpow_le_rpow (by positivity) h1 (half_pos hε_pos).le
      rw [← Real.rpow_mul (div_pos hC_rhs_pos hc_eta_pos).le,
        show (2 / ε) * (ε / 2) = 1 by field_simp [hε_pos.ne'], Real.rpow_one] at h2
      exact (div_le_iff₀' hc_eta_pos).mp h2
    have hrhs_le_eta : t / phiInv φ (t ^ (p - 1)) ≤ etaTransform φ z := by
      have hpow_split : (Real.log t) ^ (-β + ε / 2) =
          (Real.log t) ^ (-β) * (Real.log t) ^ (ε / 2) :=
        Real.rpow_add hlog_pos _ _
      calc t / phiInv φ (t ^ (p - 1)) ≤ C_rhs * (Real.log t) ^ (-β) := hrhs_le
        _ ≤ (c_eta * (Real.log t) ^ (ε / 2)) * (Real.log t) ^ (-β) :=
            mul_le_mul_of_nonneg_right hlog_eps (Real.rpow_nonneg hlog_pos.le _)
        _ = c_eta * (Real.log t) ^ (-β + ε / 2) := by rw [hpow_split]; ring
        _ ≤ etaTransform φ z := hη_ge
    have hg_eq : g t = t ^ (p - 1) := by
      dsimp only [g]; exact ite_eq_left_iff.mpr fun h ↦ absurd ht_pos h
    have hη_bound := etaInv_le_of_le_etaTransform hφ (div_pos ht_pos hphi_pos) hz_pos hrhs_le_eta
    have harg_pos : 0 < t / phiInv φ (g t) := by rw [hg_eq]; exact div_pos ht_pos hphi_pos
    rw [targetIntegrand21_def,
      Real.norm_of_nonneg (div_nonneg (etaInv_pos_local hφ harg_pos).le ht_pos.le), hg_eq]
    exact div_le_div_of_nonneg_right hη_bound ht_pos.le |>.trans_eq (div_eq_mul_inv _ _)
  have hint_Ioc : IntegrableOn (targetIntegrand21 φ g) (Ioc 1 T₁) volume := by
    have hφ1_pos : 0 < phiInv φ 1 := phiInv_pos hφ zero_lt_one
    have hdom : IntegrableOn (fun _ : ℝ ↦ etaInv φ (T₁ / phiInv φ 1)) (Ioc 1 T₁) volume :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne)
    refine hdom.mono' (hmeas.mono_measure (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht_gt1 : 1 < t := ht.1
    have ht_pos : 0 < t := zero_lt_one.trans ht_gt1
    have hy_ge1 : 1 ≤ t ^ (p - 1) := Real.one_le_rpow ht_gt1.le hp1.le
    have hg_eq : g t = t ^ (p - 1) := by
      dsimp only [g]; exact ite_eq_left_iff.mpr fun h ↦ absurd ht_pos h
    have hphi_ge : phiInv φ 1 ≤ phiInv φ (t ^ (p - 1)) :=
      (monotoneOn_phiInv hφ) (mem_Ici.mpr zero_le_one) (mem_Ici.mpr (zero_le_one.trans hy_ge1))
        hy_ge1
    have hphi_pos : 0 < phiInv φ (t ^ (p - 1)) := hφ1_pos.trans_le hphi_ge
    have hdiv_le : t / phiInv φ (t ^ (p - 1)) ≤ T₁ / phiInv φ 1 :=
      div_le_div₀ (zero_lt_one.trans hT₁_gt1).le ht.2 hφ1_pos hphi_ge
    have hη_le : etaInv φ (t / phiInv φ (t ^ (p - 1))) ≤ etaInv φ (T₁ / phiInv φ 1) :=
      monotoneOn_etaInv_local hφ (div_pos ht_pos hphi_pos)
        (div_pos (zero_lt_one.trans hT₁_gt1) hφ1_pos) hdiv_le
    rw [targetIntegrand21_def, hg_eq,
      Real.norm_of_nonneg (div_nonneg (etaInv_pos_local hφ (div_pos ht_pos hphi_pos)).le
        ht_pos.le)]
    exact (div_le_self (etaInv_pos_local hφ (div_pos ht_pos hphi_pos)).le ht_gt1.le).trans hη_le
  rw [← Ioc_union_Ioi_eq_Ioi hT₁_gt1.le]
  exact hint_Ioc.union hint_Ioi

/-- Verification of `(t2.2.2)`: for `ν ≤ 0` and `-p < s' < 0`, the source integrand for
$f(r) = c_{\mathrm{scale}} r^{s'}$ fails to be integrable on $(r_0', \infty)$. -/
theorem not_integrableOn_thm22SourceIntegrand_of_asymp {n : ℕ} {p ν s' c_scale r₀' : ℝ}
    (hp : 1 < p) (hν : ν ≤ 0) (hs_neg : s' < 0) (hs_gt : -p < s')
    (hc_scale : 0 < c_scale) {φ : ℝ → ℝ} (hφ : IsPhiProfile n φ)
    (h_top : ∃ a₁ a₂ T₀ : ℝ, 0 < a₁ ∧ 0 < a₂ ∧ 1 < T₀ ∧
      ∀ t ≥ T₀, a₁ * t ^ (p - 1) * (Real.log t) ^ ν ≤ φ t ∧
        φ t ≤ a₂ * t ^ (p - 1) * (Real.log t) ^ ν)
    (h_zero : ∃ b₁ b₂ δ₀ : ℝ, 0 < b₁ ∧ 0 < b₂ ∧ 0 < δ₀ ∧ δ₀ < 1 ∧
      ∀ t : ℝ, 0 < t → t ≤ δ₀ →
        b₁ * t ^ (p - 1) * (Real.log t⁻¹) ^ ν ≤ φ t ∧
          φ t ≤ b₂ * t ^ (p - 1) * (Real.log t⁻¹) ^ ν) :
    ¬ IntegrableOn (thm22SourceIntegrand φ (fun r ↦ c_scale * r ^ s')) (Ioi r₀') volume := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  obtain ⟨_, c₂, Y₀, _, hc₂, hY₀_gt1, hinv_top⟩ := phiInv_asymp_top_of_asymp hp hν hφ h_top
  obtain ⟨_, d₂, η₀, _, hd₂, hη₀_pos, _, hinv_zero⟩ := phiInv_asymp_zero_of_asymp hp hν hφ h_zero
  set β : ℝ := -ν / (p - 1)
  have hβ : 0 ≤ β := div_nonneg (neg_nonneg.mpr hν) hp1.le
  set δ₁ : ℝ := (1 + s') / (p - 1) + 1
  have hδ₁ : 0 < δ₁ := by
    have h1 : -1 < (1 + s') / (p - 1) := by rw [lt_div_iff₀ hp1]; linarith
    dsimp [δ₁]; linarith
  set δ₂ : ℝ := (p + s') / (p - 1)
  have hδ₂ : 0 < δ₂ := div_pos (by linarith) hp1
  obtain ⟨C_l1, hC_l1_pos, hC_l1⟩ :=
    log_rpow_le_const_mul_rpow (α := 2 * β) (by positivity) (half_pos hδ₁)
  obtain ⟨C_l2, hC_l2_pos, hC_l2⟩ :=
    log_rpow_le_const_mul_rpow (α := 2 * β) (by positivity) (half_pos hδ₂)
  set C_f : ℝ := c₂ * c_scale ^ (-(1 / (p - 1))) * (-s' + 1) ^ β
  have hsp1 : 0 < -s' + 1 := by linarith
  have hC_f_pos : 0 < C_f := by dsimp [C_f]; positivity
  set R_big : ℝ := max (max r₀' (max η₀⁻¹ 2))
    (max (max (c_scale⁻¹) ((Y₀ * c_scale) ^ (1 / (-s'))))
      (max ((d₂ * C_f * C_l1) ^ (2 / δ₁)) ((d₂ * C_f * C_l2) ^ (2 / δ₂))))
  have hR_ge_r₀' : r₀' ≤ R_big := (le_max_left _ _).trans (le_max_left _ _)
  have hR_ge_2 : 2 ≤ R_big := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hR_pos : 0 < R_big := lt_of_lt_of_le zero_lt_two hR_ge_2
  intro hint
  have hint_big : IntegrableOn (thm22SourceIntegrand φ (fun r ↦ c_scale * r ^ s'))
      (Ioi R_big) volume :=
    hint.mono_set (Ioi_subset_Ioi hR_ge_r₀')
  have hdom : IntegrableOn (fun r : ℝ ↦ r ^ (-1 : ℝ)) (Ioi R_big) volume := by
    refine hint_big.mono' ((continuousOn_id.rpow_const fun r hr ↦
      Or.inl (hR_pos.trans hr).ne').aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr_ge : R_big ≤ r := (mem_Ioi.mp hr).le
    have hr_ge_2 : 2 ≤ r := hR_ge_2.trans hr_ge
    have hr_gt1 : 1 < r := lt_of_lt_of_le one_lt_two hr_ge_2
    have hr_pos : 0 < r := zero_lt_one.trans hr_gt1
    have hlog_pos : 0 < Real.log r := Real.log_pos hr_gt1
    set fr : ℝ := c_scale * r ^ s'
    have hfr_pos : 0 < fr := mul_pos hc_scale (Real.rpow_pos_of_pos hr_pos _)
    have hr_inv_le_η₀ : r⁻¹ ≤ η₀ := by
      have h1 : η₀⁻¹ ≤ r :=
        ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hr_ge
      exact (inv_le_comm₀ hr_pos hη₀_pos).mpr h1
    have hphi_r_inv : phiInv φ (1 / r) ≤ d₂ * r ^ (-(1 / (p - 1))) * (Real.log r) ^ β := by
      rw [one_div]
      have h1 := (hinv_zero r⁻¹ (inv_pos.mpr hr_pos) hr_inv_le_η₀).2
      simpa [Real.inv_rpow hr_pos.le, ← Real.rpow_neg hr_pos.le, inv_inv] using h1
    have hfr_inv_ge : Y₀ ≤ 1 / fr := by
      have h1 : (Y₀ * c_scale) ^ (1 / (-s')) ≤ r :=
        ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hr_ge
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by linarith : 0 ≤ -s')
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith), Real.rpow_one] at h2
      have h3 : Y₀ * c_scale ≤ r ^ (-s') := h2
      have h4 : Y₀ ≤ c_scale⁻¹ * r ^ (-s') := by
        rw [← div_eq_inv_mul, le_div_iff₀ hc_scale]; exact h3
      simpa [fr, one_div, mul_inv, mul_comm, Real.rpow_neg hr_pos.le] using h4
    have hfr_inv_le_pow : 1 / fr ≤ r ^ (-s' + 1) := by
      have h1 : c_scale⁻¹ ≤ r :=
        ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hr_ge
      have h2 : c_scale⁻¹ * r ^ (-s') ≤ r * r ^ (-s') :=
        mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hr_pos.le _)
      have h3 : r * r ^ (-s') = r ^ (-s' + 1) := by
        nth_rw 1 [← Real.rpow_one r]; rw [← Real.rpow_add hr_pos]; congr 1; ring
      have h4 : 1 / fr = c_scale⁻¹ * r ^ (-s') := by
        dsimp only [fr]
        rw [one_div, mul_inv, Real.rpow_neg hr_pos.le]
      linarith
    have hphi_fr_inv : phiInv φ (1 / fr) ≤ C_f * r ^ (-s' / (p - 1)) * (Real.log r) ^ β := by
      have h1 := (hinv_top (1 / fr) hfr_inv_ge).2
      have hpow_fr : (1 / fr) ^ (1 / (p - 1)) =
          c_scale ^ (-(1 / (p - 1))) * r ^ (-s' / (p - 1)) := by
        have heq : 1 / fr = c_scale⁻¹ * r ^ (-s') := by
          dsimp only [fr]
          rw [one_div, mul_inv, Real.rpow_neg hr_pos.le]
        rw [heq, Real.mul_rpow (inv_nonneg.mpr hc_scale.le) (Real.rpow_nonneg hr_pos.le _),
          Real.inv_rpow hc_scale.le, ← Real.rpow_neg hc_scale.le,
          ← Real.rpow_mul hr_pos.le, mul_one_div]
      have hlog_fr : Real.log (1 / fr) ^ β ≤ (-s' + 1) ^ β * (Real.log r) ^ β := by
        have hlog1 : 0 < Real.log (1 / fr) := Real.log_pos (hY₀_gt1.trans_le hfr_inv_ge)
        have hlog_le : Real.log (1 / fr) ≤ (-s' + 1) * Real.log r := by
          calc Real.log (1 / fr) ≤ Real.log (r ^ (-s' + 1)) :=
                Real.log_le_log (one_div_pos.mpr hfr_pos) hfr_inv_le_pow
            _ = (-s' + 1) * Real.log r := Real.log_rpow hr_pos _
        calc Real.log (1 / fr) ^ β ≤ ((-s' + 1) * Real.log r) ^ β :=
              Real.rpow_le_rpow hlog1.le hlog_le hβ
          _ = (-s' + 1) ^ β * (Real.log r) ^ β :=
              Real.mul_rpow (by linarith) hlog_pos.le
      calc phiInv φ (1 / fr)
          ≤ c₂ * (1 / fr) ^ (1 / (p - 1)) * Real.log (1 / fr) ^ β := h1
        _ ≤ c₂ * (c_scale ^ (-(1 / (p - 1))) * r ^ (-s' / (p - 1))) *
              ((-s' + 1) ^ β * (Real.log r) ^ β) :=
            mul_le_mul (by rw [hpow_fr]) hlog_fr (Real.rpow_nonneg
              (Real.log_pos (hY₀_gt1.trans_le hfr_inv_ge)).le _) (by positivity)
        _ = C_f * r ^ (-s' / (p - 1)) * (Real.log r) ^ β := by dsimp only [C_f]; ring
    have hlog2β : (Real.log r) ^ β * (Real.log r) ^ β = (Real.log r) ^ (2 * β) := by
      rw [← Real.rpow_add hlog_pos, two_mul]
    have hbranch1 : r⁻¹ ≤ etaTransform φ r / (r * phiInv φ (1 / fr)) := by
      have h_eq : etaTransform φ r / (r * phiInv φ (1 / fr)) =
          1 / (phiInv φ (1 / r) * phiInv φ (1 / fr)) := by
        rw [etaTransform_def, Subadditive.conjScaleTransform_def]
        field_simp [hr_pos.ne']
      rw [h_eq]
      have hprod_le : phiInv φ (1 / r) * phiInv φ (1 / fr) ≤
          d₂ * C_f * C_l1 * r ^ (-(1 + s') / (p - 1) + δ₁ / 2) := by
        have hpow_r : r ^ (-(1 / (p - 1))) * r ^ (-s' / (p - 1)) = r ^ (-(1 + s') / (p - 1)) := by
          rw [← Real.rpow_add hr_pos]; congr 1; ring
        have hlog_b : (Real.log r) ^ (2 * β) ≤ C_l1 * r ^ (δ₁ / 2) := hC_l1 r hr_gt1.le
        have hpow_r2 : r ^ (-(1 + s') / (p - 1)) * r ^ (δ₁ / 2) =
            r ^ (-(1 + s') / (p - 1) + δ₁ / 2) :=
          (Real.rpow_add hr_pos _ _).symm
        calc phiInv φ (1 / r) * phiInv φ (1 / fr)
            ≤ (d₂ * r ^ (-(1 / (p - 1))) * (Real.log r) ^ β) *
                (C_f * r ^ (-s' / (p - 1)) * (Real.log r) ^ β) :=
              mul_le_mul hphi_r_inv hphi_fr_inv (phiInv_nonneg hφ _) (by positivity)
          _ = d₂ * C_f * (r ^ (-(1 / (p - 1))) * r ^ (-s' / (p - 1))) *
                ((Real.log r) ^ β * (Real.log r) ^ β) := by ring
          _ = d₂ * C_f * r ^ (-(1 + s') / (p - 1)) * (Real.log r) ^ (2 * β) := by
              rw [hpow_r, hlog2β]
          _ ≤ d₂ * C_f * r ^ (-(1 + s') / (p - 1)) * (C_l1 * r ^ (δ₁ / 2)) :=
              mul_le_mul_of_nonneg_left hlog_b (by positivity)
          _ = d₂ * C_f * C_l1 * r ^ (-(1 + s') / (p - 1) + δ₁ / 2) := by
              rw [← hpow_r2]; ring
      have hcoeff_r : d₂ * C_f * C_l1 ≤ r ^ (δ₁ / 2) := by
        have h1 : (d₂ * C_f * C_l1) ^ (2 / δ₁) ≤ r :=
          ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hr_ge
        have h2 := Real.rpow_le_rpow (by positivity) h1 (half_pos hδ₁).le
        rwa [← Real.rpow_mul (by positivity), show (2 / δ₁) * (δ₁ / 2) = 1 by field_simp [hδ₁.ne'],
          Real.rpow_one] at h2
      have hden_le_r : phiInv φ (1 / r) * phiInv φ (1 / fr) ≤ r := by
        have hexp1 : -(1 + s') / (p - 1) + δ₁ / 2 + δ₁ / 2 = 1 := by
          dsimp only [δ₁]; field_simp [hp1.ne']; ring
        calc phiInv φ (1 / r) * phiInv φ (1 / fr)
            ≤ d₂ * C_f * C_l1 * r ^ (-(1 + s') / (p - 1) + δ₁ / 2) := hprod_le
          _ ≤ r ^ (δ₁ / 2) * r ^ (-(1 + s') / (p - 1) + δ₁ / 2) :=
              mul_le_mul_of_nonneg_right hcoeff_r (Real.rpow_nonneg hr_pos.le _)
          _ = r ^ (-(1 + s') / (p - 1) + δ₁ / 2 + δ₁ / 2) := by
              rw [← Real.rpow_add hr_pos]; congr 1; ring
          _ = r := by rw [hexp1, Real.rpow_one]
      have hden_pos : 0 < phiInv φ (1 / r) * phiInv φ (1 / fr) :=
        mul_pos (phiInv_pos hφ (one_div_pos.mpr hr_pos)) (phiInv_pos hφ (one_div_pos.mpr hfr_pos))
      simpa only [one_div] using one_div_le_one_div_of_le hden_pos hden_le_r
    have hbranch2 : r⁻¹ ≤ 1 / etaInv φ (phiInv φ (1 / fr)) := by
      have hη_r_ge :
          (d₂⁻¹) * r ^ (p / (p - 1)) * (Real.log r) ^ (-β) ≤ etaTransform φ r := by
        rw [etaTransform_def, Subadditive.conjScaleTransform_def]
        have h1 : r / (d₂ * r ^ (-(1 / (p - 1))) * (Real.log r) ^ β) ≤ r / phiInv φ (1 / r) :=
          div_le_div_of_nonneg_left hr_pos.le (phiInv_pos hφ (one_div_pos.mpr hr_pos)) hphi_r_inv
        refine le_trans (le_of_eq ?_) h1
        have hexp : 1 - (-(1 / (p - 1))) = p / (p - 1) := by field_simp [hp1.ne']; ring
        have hpow_div : r / r ^ (-(1 / (p - 1))) = r ^ (p / (p - 1)) := by
          nth_rw 1 [← Real.rpow_one r]; rw [← Real.rpow_sub hr_pos, hexp]
        have hlog_inv : ((Real.log r) ^ β)⁻¹ = (Real.log r) ^ (-β) :=
          (Real.rpow_neg hlog_pos.le β).symm
        calc d₂⁻¹ * r ^ (p / (p - 1)) * (Real.log r) ^ (-β)
            = d₂⁻¹ * (r / r ^ (-(1 / (p - 1)))) * ((Real.log r) ^ β)⁻¹ := by
              rw [hpow_div, hlog_inv]
          _ = r / (d₂ * r ^ (-(1 / (p - 1))) * (Real.log r) ^ β) := by ring
      have hcoeff_r2 : d₂ * C_f * C_l2 ≤ r ^ (δ₂ / 2) := by
        have h1 : (d₂ * C_f * C_l2) ^ (2 / δ₂) ≤ r :=
          ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hr_ge
        have h2 := Real.rpow_le_rpow (by positivity) h1 (half_pos hδ₂).le
        rwa [← Real.rpow_mul (by positivity), show (2 / δ₂) * (δ₂ / 2) = 1 by field_simp [hδ₂.ne'],
          Real.rpow_one] at h2
      have hcmp_eta : phiInv φ (1 / fr) ≤ etaTransform φ r := by
        have hlog_b2 : (Real.log r) ^ (2 * β) ≤ C_l2 * r ^ (δ₂ / 2) := hC_l2 r hr_gt1.le
        have hlog_ratio : (Real.log r) ^ β ≤ (C_l2 * r ^ (δ₂ / 2)) * (Real.log r) ^ (-β) := by
          have hlog_mul : (Real.log r) ^ (2 * β) * (Real.log r) ^ (-β) = (Real.log r) ^ β := by
            rw [← Real.rpow_add hlog_pos]; congr 1; ring
          calc (Real.log r) ^ β = (Real.log r) ^ (2 * β) * (Real.log r) ^ (-β) := hlog_mul.symm
            _ ≤ (C_l2 * r ^ (δ₂ / 2)) * (Real.log r) ^ (-β) :=
                mul_le_mul_of_nonneg_right hlog_b2 (Real.rpow_nonneg hlog_pos.le _)
        have hpow_cmp : C_f * C_l2 * r ^ (-s' / (p - 1) + δ₂ / 2) ≤
            d₂⁻¹ * r ^ (p / (p - 1)) := by
          have hexp2 : -s' / (p - 1) + δ₂ / 2 + δ₂ / 2 = p / (p - 1) := by
            dsimp only [δ₂]; field_simp [hp1.ne']; ring
          have h1 : d₂ * C_f * C_l2 * r ^ (-s' / (p - 1) + δ₂ / 2) ≤
              r ^ (δ₂ / 2) * r ^ (-s' / (p - 1) + δ₂ / 2) :=
            mul_le_mul_of_nonneg_right hcoeff_r2 (Real.rpow_nonneg hr_pos.le _)
          have h2 : r ^ (δ₂ / 2) * r ^ (-s' / (p - 1) + δ₂ / 2) = r ^ (p / (p - 1)) := by
            rw [← Real.rpow_add hr_pos]; congr 1; linarith
          rw [h2] at h1
          have h3 : d₂⁻¹ * (d₂ * C_f * C_l2 * r ^ (-s' / (p - 1) + δ₂ / 2)) ≤
              d₂⁻¹ * r ^ (p / (p - 1)) :=
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hd₂.le)
          simpa [mul_assoc, hd₂.ne'] using h3
        calc phiInv φ (1 / fr) ≤ C_f * r ^ (-s' / (p - 1)) * (Real.log r) ^ β := hphi_fr_inv
          _ ≤ C_f * r ^ (-s' / (p - 1)) * ((C_l2 * r ^ (δ₂ / 2)) * (Real.log r) ^ (-β)) :=
              mul_le_mul_of_nonneg_left hlog_ratio (mul_nonneg hC_f_pos.le
                (Real.rpow_nonneg hr_pos.le _))
          _ = (C_f * C_l2 * (r ^ (-s' / (p - 1)) * r ^ (δ₂ / 2))) * (Real.log r) ^ (-β) := by
              ring
          _ = (C_f * C_l2 * r ^ (-s' / (p - 1) + δ₂ / 2)) * (Real.log r) ^ (-β) := by
              rw [← Real.rpow_add hr_pos]
          _ ≤ (d₂⁻¹ * r ^ (p / (p - 1))) * (Real.log r) ^ (-β) :=
              mul_le_mul_of_nonneg_right hpow_cmp (Real.rpow_nonneg hlog_pos.le _)
          _ = d₂⁻¹ * r ^ (p / (p - 1)) * (Real.log r) ^ (-β) := by ring
          _ ≤ etaTransform φ r := hη_r_ge
      have hη_bound := etaInv_le_of_le_etaTransform hφ
        (phiInv_pos hφ (one_div_pos.mpr hfr_pos)) hr_pos hcmp_eta
      have hη_pos := etaInv_pos_local hφ (phiInv_pos hφ (one_div_pos.mpr hfr_pos))
      simpa only [one_div] using one_div_le_one_div_of_le hη_pos hη_bound
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hr_pos.le _), Real.rpow_neg_one,
      thm22SourceIntegrand_of_ne_zero φ (fun r ↦ c_scale * r ^ s') hfr_pos.ne']
    exact le_min hbranch1 hbranch2
  exact not_integrableOn_Ioi_rpow_of_neg_one_le le_rfl hdom

end Example2Integrals

/-! ### 2. Repaired Example 2 Blow-up Theorem (`\label{e2.2.1}`–`\label{e2.2.3}`) -/

section Example2BlowUp

/-- **Example 2** (general asymptotic version, `main.tex:729-824`, `\label{e2.2.1}`–
`\label{e2.2.3}`): for any profile `φ` (`IsPhiProfile n φ`) satisfying the repaired logarithmic
asymptotics $\varphi(t) \sim t^{p-1}\log^\nu t$ ($t \to \infty$) and
$\varphi(t) \sim t^{p-1}\log^\nu(1/t)$ ($t \to +0$) with $p > 1$, $\nu < -p$, and $s > -p$,
every nonnegative weak solution $u$ of $\mathcal{L}_\varphi u \ge c(x) |u|^{p-1}$ in $\mathbb{R}^n$
with $c(x) \ge c_1 |x|^s$ for $|x| > r_0$ (note $c \in L_{\infty,\mathrm{loc}}$ is omitted since
`IsWeakPhiSuperSol` already ensures local integrability of $c(x)|u|^{p-1}$) vanishes identically
a.e. -/
theorem example_2_of_asymp {n : ℕ} [NeZero n] {p ν s r₀ c₁ : ℝ}
    (hp : 1 < p) (hν : ν < -p) (hs : -p < s) (hr₀ : 0 < r₀) (hc₁ : 0 < c₁)
    {φ : ℝ → ℝ} (hφ : IsPhiProfile n φ)
    (h_top : ∃ a₁ a₂ T₀ : ℝ, 0 < a₁ ∧ 0 < a₂ ∧ 1 < T₀ ∧
      ∀ t ≥ T₀, a₁ * t ^ (p - 1) * (Real.log t) ^ ν ≤ φ t ∧
        φ t ≤ a₂ * t ^ (p - 1) * (Real.log t) ^ ν)
    (h_zero : ∃ b₁ b₂ δ₀ : ℝ, 0 < b₁ ∧ 0 < b₂ ∧ 0 < δ₀ ∧ δ₀ < 1 ∧
      ∀ t : ℝ, 0 < t → t ≤ δ₀ →
        b₁ * t ^ (p - 1) * (Real.log t⁻¹) ^ ν ≤ φ t ∧
          φ t ≤ b₂ * t ^ (p - 1) * (Real.log t⁻¹) ^ ν)
    {c : EuclideanSpace ℝ (Fin n) → ℝ}
    (hc_nn : ∀ x : EuclideanSpace ℝ (Fin n), 0 ≤ c x)
    (hc_lower : ∀ x : EuclideanSpace ℝ (Fin n), r₀ < ‖x‖ → c₁ * ‖x‖ ^ s ≤ c x)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hsol : IsWeakPhiSuperSol (⊤ : Opens (EuclideanSpace ℝ (Fin n)))
      φ (fun x t ↦ c x * |t| ^ (p - 1)) u gradU)
    (hu_nn : ∀ᵐ x ∂volume.restrict (⊤ : Opens (EuclideanSpace ℝ (Fin n))), 0 ≤ u x) :
    u =ᵐ[volume.restrict (⊤ : Opens (EuclideanSpace ℝ (Fin n)))] 0 := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hν_nonpos : ν ≤ 0 := by linarith
  set s' : ℝ := min s (-p / 2)
  have hs'_le_s : s' ≤ s := min_le_left _ _
  have hs'_neg : s' < 0 := (min_le_right _ _).trans_lt (by linarith)
  have hs'_gt : -p < s' := lt_min hs (by linarith)
  set c_scale : ℝ := c₁ * (2 : ℝ) ^ s'
  have hc_scale : 0 < c_scale := mul_pos hc₁ (Real.rpow_pos_of_pos zero_lt_two _)
  let f : ℝ → ℝ := fun r ↦ c_scale * r ^ s'
  let g : ℝ → ℝ := fun t ↦ if 0 < t then t ^ (p - 1) else 0
  have hφ_asm : Subadditive.IsAlmostSemiMultiplicative (phiInv φ) :=
    isAlmostSemiMultiplicative_phiInv_of_asymp hp hν_nonpos hφ h_top h_zero
  have hg_asm : Subadditive.IsAlmostSemiMultiplicative g := by
    refine ⟨1, zero_lt_one, ⟨fun t ht ↦ ?_, fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩⟩
    · dsimp only [g]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h]
      exact Real.rpow_pos_of_pos ht _
    · dsimp only [g]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (mul_pos ht₁ ht₂) h,
        ite_eq_left_iff.mpr fun h ↦ absurd ht₁ h,
        ite_eq_left_iff.mpr fun h ↦ absurd ht₂ h,
        Real.mul_rpow ht₁.le ht₂.le, one_mul]
  set r₀' := max (2 * r₀) 2
  have hr₀' : 0 < r₀' := lt_max_of_lt_left (mul_pos zero_lt_two hr₀)
  have hsys : IsKonkovSystem n ⊤ φ (fun x t ↦ c x * |t| ^ (p - 1)) r₀' 2 f g := by
    refine ⟨isUnboundedOpen_top, hφ, hφ_asm, ?_, hr₀', ?_, one_lt_two,
      ?_, ?_, ?_, ?_, hg_asm, ?_, ?_⟩
    · intro x _ t _
      exact mul_nonneg (hc_nn x) (Real.rpow_nonneg (abs_nonneg t) _)
    · intro r hr
      let i0 : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
      refine ⟨r • EuclideanSpace.single i0 1, Set.mem_univ _, ?_⟩
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, PiLp.norm_single, norm_one, mul_one,
        Real.norm_of_nonneg (hr₀'.le.trans hr)]
    · intro r hr t ht x hx
      rw [mem_omegaAnnulus_iff] at hx
      have hr_ge_2r₀ : 2 * r₀ ≤ r := (le_max_left _ _).trans hr
      have hr_ge_2 : 2 ≤ r := (le_max_right _ _).trans hr
      have hr_pos : 0 < r := zero_lt_two.trans_le hr_ge_2
      have hx_gt : r₀ < ‖x‖ := by linarith [hx.2.2]
      have hx_ge_1 : 1 ≤ ‖x‖ := by linarith [hx.2.2]
      have hx_pos : 0 < ‖x‖ := zero_lt_one.trans_le hx_ge_1
      have hfr_le : f r ≤ c₁ * ‖x‖ ^ s := by
        dsimp only [f, c_scale]
        calc c₁ * (2 : ℝ) ^ s' * r ^ s'
            = c₁ * ((2 : ℝ) ^ s' * r ^ s') := by ring
          _ = c₁ * (2 * r) ^ s' := by rw [Real.mul_rpow zero_le_two hr_pos.le]
          _ ≤ c₁ * ‖x‖ ^ s' :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_nonpos hx_pos hx.2.1.le hs'_neg.le) hc₁.le
          _ ≤ c₁ * ‖x‖ ^ s :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le hx_ge_1 hs'_le_s) hc₁.le
      dsimp only [g]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h, abs_of_pos ht]
      exact mul_le_mul_of_nonneg_right (hfr_le.trans (hc_lower x hx_gt))
        (Real.rpow_nonneg ht.le _)
    · intro r hr
      exact mul_nonneg hc_scale.le (Real.rpow_nonneg (hr₀'.le.trans hr) _)
    · exact ((continuousOn_const.mul (continuousOn_id.rpow_const fun r hr ↦
        Or.inl (hr₀'.trans hr).ne')).aestronglyMeasurable measurableSet_Ioi)
    · intro R _
      refine ⟨c_scale * r₀' ^ s', ?_⟩
      filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hr₀' (mem_Icc.mp hr).1 hs'_neg.le) hc_scale.le
    · exact Measurable.ite measurableSet_Ioi (measurable_id.pow_const _) measurable_const
    · intro a b ha _
      refine ⟨a ^ (p - 1), b ^ (p - 1), Real.rpow_pos_of_pos ha _, fun t ht ↦ ?_⟩
      dsimp only [g]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (ha.trans_le ht.1) h]
      exact ⟨Real.rpow_le_rpow ha.le ht.1 hp1.le,
        Real.rpow_le_rpow (ha.trans_le ht.1).le ht.2 hp1.le⟩
  exact theorem_2_2 hsys
    (integrableOn_targetIntegrand21_of_asymp hp hν hφ h_top)
    (integrableOn_targetIntegrand22_of_asymp hp hν hφ h_top)
    (not_integrableOn_thm22SourceIntegrand_of_asymp hp hν_nonpos hs'_neg hs'_gt hc_scale hφ
      h_top h_zero)
    hsol (vanishesOnBoundary_top hsol.1) hu_nn

/-- **Example 2** (`\label{e2.2.1}`–`\label{e2.2.3}`, `main.tex:729-824`) instantiated on the
explicit repaired logarithmic profile `example2PhiRepaired p ν`: for $p > 1$, $\nu < -p$, and
$s > -p$, every nonnegative weak solution of $\mathcal{L}_\varphi u \ge c(x)|u|^{p-1}$ in
$\mathbb{R}^n$ with $c(x) \ge c_1 |x|^s$ for $|x| > r_0 > 0$ vanishes identically a.e. -/
theorem example_2 {n : ℕ} [NeZero n] {p ν s r₀ c₁ : ℝ}
    (hp : 1 < p) (hν : ν < -p) (hs : -p < s) (hr₀ : 0 < r₀) (hc₁ : 0 < c₁)
    {c : EuclideanSpace ℝ (Fin n) → ℝ}
    (hc_nn : ∀ x : EuclideanSpace ℝ (Fin n), 0 ≤ c x)
    (hc_lower : ∀ x : EuclideanSpace ℝ (Fin n), r₀ < ‖x‖ → c₁ * ‖x‖ ^ s ≤ c x)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hsol : IsWeakPhiSuperSol (⊤ : Opens (EuclideanSpace ℝ (Fin n)))
      (example2PhiRepaired p ν) (fun x t ↦ c x * |t| ^ (p - 1)) u gradU)
    (hu_nn : ∀ᵐ x ∂volume.restrict (⊤ : Opens (EuclideanSpace ℝ (Fin n))), 0 ≤ u x) :
    u =ᵐ[volume.restrict (⊤ : Opens (EuclideanSpace ℝ (Fin n)))] 0 :=
  example_2_of_asymp hp hν hs hr₀ hc₁ (isPhiProfile_example2PhiRepaired hp ν)
    (example2PhiRepaired_asymp_top p ν) (example2PhiRepaired_asymp_zero p ν)
    hc_nn hc_lower hsol hu_nn

end Example2BlowUp

section NonVacuityTheorem22

/-- Joint non-vacuity witness for `theorem_2_2`: every hypothesis of Theorem 2.2
(`IsKonkovSystem`, `(t2.1.1)`, `(t2.2.1)`, `(t2.2.2)`, `IsWeakPhiSuperSol`, `VanishesOnBoundary`,
and $u \ge 0$) is simultaneously inhabited on the proper exterior domain
$\Omega = \{x \in \mathbb{R}^2 : |x| > 1\}$ with the repaired logarithmic profile
`example2PhiRepaired 2 (-3)`. -/
theorem theorem_2_2_nonvacuous :
    ∃ (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (φ : ℝ → ℝ)
      (F : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) (r₀ σ : ℝ) (f g : ℝ → ℝ)
      (u : EuclideanSpace ℝ (Fin 2) → ℝ)
      (gradU : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      IsKonkovSystem 2 Ω φ F r₀ σ f g ∧
      IntegrableOn (targetIntegrand21 φ g) (Ioi 1) volume ∧
      IntegrableOn (targetIntegrand22 φ g) (Ioi 1) volume ∧
      ¬ IntegrableOn (thm22SourceIntegrand φ f) (Ioi r₀) volume ∧
      IsWeakPhiSuperSol Ω φ F u gradU ∧
      VanishesOnBoundary Ω u ∧
      (∀ᵐ x ∂volume.restrict Ω, 0 ≤ u x) := by
  let Ω : Opens (EuclideanSpace ℝ (Fin 2)) :=
    ⟨{x : EuclideanSpace ℝ (Fin 2) | 1 < ‖x‖}, isOpen_lt continuous_const continuous_norm⟩
  let φ : ℝ → ℝ := example2PhiRepaired 2 (-3)
  let F : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun x t ↦ ‖x‖ ^ (-1 : ℝ) * |t| ^ ((2 : ℝ) - 1)
  let f : ℝ → ℝ := fun r ↦ 2⁻¹ * r ^ (-1 : ℝ)
  let g : ℝ → ℝ := fun t ↦ if 0 < t then t ^ ((2 : ℝ) - 1) else 0
  have hp : (1 : ℝ) < 2 := by norm_num
  have hν : (-3 : ℝ) < -2 := by norm_num
  have hprof : IsPhiProfile 2 φ := isPhiProfile_example2PhiRepaired hp (-3)
  have hφ_asm : Subadditive.IsAlmostSemiMultiplicative (phiInv φ) :=
    isAlmostSemiMultiplicative_phiInv_example2PhiRepaired (n := 2) hp (by norm_num)
  have hg_asm : Subadditive.IsAlmostSemiMultiplicative g := by
    refine ⟨1, zero_lt_one, ⟨fun t ht ↦ ?_, fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩⟩
    · dsimp only [g]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h]
      exact Real.rpow_pos_of_pos ht _
    · dsimp only [g]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (mul_pos ht₁ ht₂) h,
        ite_eq_left_iff.mpr fun h ↦ absurd ht₁ h,
        ite_eq_left_iff.mpr fun h ↦ absurd ht₂ h,
        Real.mul_rpow ht₁.le ht₂.le, one_mul]
  have hΩ_unb : IsUnboundedOpen Ω := by
    refine ⟨⟨(2 : ℝ) • EuclideanSpace.single 0 1, ?_⟩, fun R ↦ ?_⟩
    · change 1 < ‖(2 : ℝ) • EuclideanSpace.single (0 : Fin 2) 1‖
      rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_of_nonneg zero_le_two]
      norm_num
    · refine ⟨(max R 1 + 1) • EuclideanSpace.single 0 1, ?_, ?_⟩
      · change 1 < ‖(max R 1 + 1) • EuclideanSpace.single (0 : Fin 2) 1‖
        rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_of_nonneg (by positivity)]
        linarith [le_max_right R 1]
      · rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_of_nonneg (by positivity)]
        linarith [le_max_left R 1]
  have hsys : IsKonkovSystem 2 Ω φ F 2 2 f g := by
    refine ⟨hΩ_unb, hprof, hφ_asm, fun x _ t _ ↦ by positivity, zero_lt_two, fun r hr ↦ ?_,
      one_lt_two, fun r hr t ht x hx ↦ ?_, fun r hr ↦ by positivity, ?_, fun R _ ↦ ?_,
      hg_asm, ?_, fun a b ha _ ↦ ?_⟩
    · refine ⟨r • EuclideanSpace.single 0 1, ?_, ?_⟩
      · change 1 < ‖r • EuclideanSpace.single (0 : Fin 2) 1‖
        rw [norm_smul, PiLp.norm_single, norm_one, mul_one,
          Real.norm_of_nonneg (zero_le_two.trans hr)]
        linarith
      · rw [Metric.mem_sphere, dist_zero_right, norm_smul, PiLp.norm_single, norm_one, mul_one,
          Real.norm_of_nonneg (zero_le_two.trans hr)]
    · rw [mem_omegaAnnulus_iff] at hx
      have hr_pos : 0 < r := zero_lt_two.trans_le hr
      have hx_pos : 0 < ‖x‖ := zero_lt_one.trans (by linarith [hx.2.2])
      have hfr_le : f r ≤ ‖x‖ ^ (-1 : ℝ) := by
        dsimp only [f]
        have h1 : 2⁻¹ * r ^ (-1 : ℝ) = (2 * r) ^ (-1 : ℝ) := by
          rw [Real.mul_rpow zero_le_two hr_pos.le,
            show (2 : ℝ) ^ (-1 : ℝ) = 2⁻¹ from Real.rpow_neg_one 2]
        rw [h1]
        exact Real.rpow_le_rpow_of_nonpos hx_pos hx.2.1.le (by norm_num)
      dsimp only [F, g]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h, abs_of_pos ht]
      exact mul_le_mul_of_nonneg_right hfr_le (Real.rpow_nonneg ht.le _)
    · exact ((continuousOn_const.mul (continuousOn_id.rpow_const fun r hr ↦
        Or.inl (zero_lt_two.trans hr).ne')).aestronglyMeasurable measurableSet_Ioi)
    · refine ⟨2⁻¹ * (2 : ℝ) ^ (-1 : ℝ), ?_⟩
      filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos zero_lt_two (mem_Icc.mp hr).1 (by norm_num)) (by norm_num)
    · exact Measurable.ite measurableSet_Ioi (measurable_id.pow_const _) measurable_const
    · refine ⟨a ^ ((2 : ℝ) - 1), b ^ ((2 : ℝ) - 1), Real.rpow_pos_of_pos ha _, fun t ht ↦ ?_⟩
      dsimp only [g]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (ha.trans_le ht.1) h]
      exact ⟨Real.rpow_le_rpow ha.le ht.1 (by norm_num),
        Real.rpow_le_rpow (ha.trans_le ht.1).le ht.2 (by norm_num)⟩
  have ht211 := integrableOn_targetIntegrand21_of_asymp hp hν hprof
    (example2PhiRepaired_asymp_top 2 (-3))
  have ht221 := integrableOn_targetIntegrand22_of_asymp hp hν hprof
    (example2PhiRepaired_asymp_top 2 (-3))
  have ht222 := not_integrableOn_thm22SourceIntegrand_of_asymp (ν := -3) (s' := -1)
    (c_scale := 2⁻¹) (r₀' := 2) hp (by norm_num) (by norm_num) (by norm_num) (by norm_num) hprof
    (example2PhiRepaired_asymp_top 2 (-3)) (example2PhiRepaired_asymp_zero 2 (-3))
  have hzero_sol : IsWeakPhiSuperSol Ω φ F 0 0 := by
    refine ⟨fun r _ ↦ ⟨0,
      by rw [← TauCeti.W1p.valueL_apply, map_zero]; exact Lp.coeFn_zero _ _ _,
      by rw [← TauCeti.W1p.gradientL_apply, map_zero]; exact Lp.coeFn_zero _ _ _⟩,
      fun r _ ↦ MemLp.zero, fun r _ ↦ ?_, fun r _ ↦ ?_, fun ψ _ _ ↦ ?_⟩
    · simp only [F, Pi.zero_apply, abs_zero, Real.zero_rpow (by norm_num : (2 : ℝ) - 1 ≠ 0),
        mul_zero]
      exact MemLp.zero
    · simp only [φ, Pi.zero_apply, norm_zero, example2PhiRepaired_zero, zero_mul]
      exact MemLp.zero
    · simp only [F, Pi.zero_apply, abs_zero, Real.zero_rpow (by norm_num : (2 : ℝ) - 1 ≠ 0),
        mul_zero, zero_mul, integral_zero, phiLaplaceVec_zero, inner_zero_left, neg_zero, le_refl]
  have hbdry : VanishesOnBoundary Ω 0 := fun γ _ _ ↦
    ⟨0, by
      rw [ZeroMemClass.coe_zero, ← TauCeti.W1p.valueL_apply, map_zero]
      exact (Lp.coeFn_zero ℝ 1 _).trans (.of_forall fun _ ↦ by simp)⟩
  exact ⟨Ω, φ, F, 2, 2, f, g, 0, 0, hsys, ht211, ht221, ht222, hzero_sol, hbdry,
    .of_forall fun _ ↦ le_rfl⟩

end NonVacuityTheorem22

end Papers.arxiv_2212_13493
