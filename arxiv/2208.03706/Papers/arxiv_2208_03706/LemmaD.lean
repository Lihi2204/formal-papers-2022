module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guanlong Bao, Fangqin Ye, "A Carleson type
   measure and a family of M\"obius invariant function spaces", arXiv:2208.03706v2,
   https://arxiv.org/abs/2208.03706. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_03706.ForelliRudin

import PaperLib.Analysis.InnerFunctionRegularity.Sharpness
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Complex.Conformal.Area

/-!
# Comparability of Inner-Function Defect and Derivative Integrals

Proves Hardy-type comparability at $p^* = 0$ (`innerDefectIntegral_le_mul_innerDerivIntegral_zero`,
`innerDefectIntegral_comparable_zero`) under standard Lean axioms for Guanlong Bao and Fangqin Ye,
*"A Carleson type measure and a family of Möbius invariant function spaces"* (`arXiv:2208.03706v2`).
The $p^* > 0$ counterexample `not_innerDefectIntegral_comparable_of_pStar_pos` lives in
`LemmaDCounterexample.lean`.

## Main declarations
- `Papers.«arxiv-2208.03706».innerDefectIntegral_le_mul_innerDerivIntegral_zero`
- `Papers.«arxiv-2208.03706».innerDefectIntegral_comparable_zero`

## Source correspondence
`main.tex` (`arXiv:2208.03706v2`), Section 3, Lemma D
(`\label{2F-Inner}`, lines 409–415).

## Formalization notes
In `arXiv:2208.03706v2`, Lemma D (`main.tex` lines 409–415) states two-sided
comparability between `innerDefectIntegral` and `innerDerivIntegral` for all $p^* \ge 0$ and all
$f \in H(\mathbb{D})$. While `innerDerivIntegral ≤ innerDefectIntegral` holds for all $p^* \in
\mathbb{R}$ and two-sided comparability holds at $p^* = 0$ (the sole case invoked in Equation (3.8)
of Lemma 3.2), at $p^* > 0$ an unbounded factor $f \in H(\mathbb{D})$ can cancel the non-tangential
decay of $S'$ near a singular boundary point while leaving $1 - \|S\|^2$ bounded away from $0$ on a
tangential cusp (`LemmaDCounterexample.not_innerDefectIntegral_comparable_of_pStar_pos`). See
`README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2208_03706

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal Real

noncomputable section

private lemma diskArea_ae_mem_ball : ∀ᵐ z ∂Complex.diskArea, z ∈ ball (0 : ℂ) 1 := by
  rw [ae_iff, Complex.diskArea_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.restrict_apply' measurableSet_ball,
    show {z : ℂ | z ∉ ball (0 : ℂ) 1} ∩ ball (0 : ℂ) 1 = ∅ from
      Set.eq_empty_iff_forall_notMem.mpr fun _ h ↦ h.1 h.2, measure_empty, mul_zero]

private lemma one_sub_norm_sq_pos {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 0 < 1 - ‖z‖ ^ 2 :=
  TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp hz)

section LemmaDComparability
private lemma hardy_lintegral_Ioo_one_le {q₀ : ℝ} (hq₀ : q₀ < 0) {H : ℝ → ℝ≥0∞}
    (hH : Measurable H) :
    ∫⁻ r in Set.Ioo (0 : ℝ) 1, (∫⁻ ρ in Set.Ioo r 1, H ρ) * ENNReal.ofReal ((1 - r) ^ (q₀ - 1)) ≤
      ENNReal.ofReal (1 / (-q₀)) *
        ∫⁻ ρ in Set.Ioo (0 : ℝ) 1, H ρ * ENNReal.ofReal ((1 - ρ) ^ q₀) := by
  have hneg_q₀ : 0 < -q₀ := neg_pos.mpr hq₀
  let K : ℝ → ℝ → ℝ≥0∞ := fun r ρ ↦
    if r < ρ then H ρ * ENNReal.ofReal ((1 - r) ^ (q₀ - 1)) else 0
  have hK_meas : Measurable (Function.uncurry K) :=
    Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
      ((hH.comp measurable_snd).mul ((measurable_const.sub measurable_fst).pow_const
        (q₀ - 1)).ennreal_ofReal) measurable_const
  have hl : ∫⁻ r in Set.Ioo (0 : ℝ) 1,
        (∫⁻ ρ in Set.Ioo r 1, H ρ) * ENNReal.ofReal ((1 - r) ^ (q₀ - 1)) =
      ∫⁻ r in Set.Ioo (0 : ℝ) 1, ∫⁻ ρ in Set.Ioo (0 : ℝ) 1, K r ρ :=
    setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ by
      rw [← lintegral_mul_const _ hH, ← lintegral_indicator measurableSet_Ioo,
        ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun ρ ↦ ?_
      by_cases hρ1 : ρ < 1
      · by_cases hrρ : r < ρ
        · have h1 : ρ ∈ Set.Ioo r 1 := ⟨hrρ, hρ1⟩
          have h2 : ρ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr.1.trans hrρ, hρ1⟩
          simp [K, h1, h2, hrρ]
        · have h1 : ρ ∉ Set.Ioo r 1 := fun h ↦ hrρ h.1
          by_cases h0 : 0 < ρ <;> simp [K, h1, h0, hρ1, hrρ]
      · have h1 : ρ ∉ Set.Ioo r 1 := fun h ↦ hρ1 h.2
        have h2 : ρ ∉ Set.Ioo (0 : ℝ) 1 := fun h ↦ hρ1 h.2
        simp [h1, h2]
  have hr_eq : ∫⁻ ρ in Set.Ioo (0 : ℝ) 1, H ρ *
        ∫⁻ r in Set.Ioo (0 : ℝ) ρ, ENNReal.ofReal ((1 - r) ^ (q₀ - 1)) =
      ∫⁻ ρ in Set.Ioo (0 : ℝ) 1, ∫⁻ r in Set.Ioo (0 : ℝ) 1, K r ρ :=
    setLIntegral_congr_fun measurableSet_Ioo fun ρ hρ ↦ by
      rw [← lintegral_const_mul _ (by fun_prop), ← lintegral_indicator measurableSet_Ioo,
        ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun r ↦ ?_
      by_cases hr0 : 0 < r
      · by_cases hrρ : r < ρ
        · have h1 : r ∈ Set.Ioo (0 : ℝ) ρ := ⟨hr0, hrρ⟩
          have h2 : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr0, hrρ.trans hρ.2⟩
          simp [K, h1, h2, hrρ]
        · have h1 : r ∉ Set.Ioo (0 : ℝ) ρ := fun h ↦ hrρ h.2
          by_cases hr1 : r < 1 <;> simp [K, h1, hr0, hr1, hrρ]
      · have h1 : r ∉ Set.Ioo (0 : ℝ) ρ := fun h ↦ hr0 h.1
        have h2 : r ∉ Set.Ioo (0 : ℝ) 1 := fun h ↦ hr0 h.1
        simp [h1, h2]
  have hswap : ∫⁻ r in Set.Ioo (0 : ℝ) 1, ∫⁻ ρ in Set.Ioo (0 : ℝ) 1, K r ρ =
      ∫⁻ ρ in Set.Ioo (0 : ℝ) 1, ∫⁻ r in Set.Ioo (0 : ℝ) 1, K r ρ :=
    lintegral_lintegral_swap hK_meas.aemeasurable
  rw [hl, hswap, ← hr_eq, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Ioo fun ρ hρ ↦ ?_
  have hcont : ContinuousOn (fun r : ℝ ↦ (1 - r) ^ (q₀ - 1)) (Set.Icc 0 ρ) :=
    ContinuousOn.rpow_const (continuous_const.sub continuous_id).continuousOn fun r hr ↦
      Or.inl (sub_ne_zero.mpr (hr.2.trans_lt hρ.2).ne')
  have hint : IntegrableOn (fun r : ℝ ↦ (1 - r) ^ (q₀ - 1)) (Set.Ioo 0 ρ) volume :=
    hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hval : ∫⁻ r in Set.Ioo (0 : ℝ) ρ, ENNReal.ofReal ((1 - r) ^ (q₀ - 1)) ≤
      ENNReal.ofReal ((1 / (-q₀)) * (1 - ρ) ^ q₀) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦
        Real.rpow_nonneg (by linarith [hr.2, hρ.2]) _),
      Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hρ.1.le,
      intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (q₀ - 1)) 1, sub_zero,
      integral_rpow (Or.inr ⟨by linarith, Set.notMem_uIcc_of_lt (sub_pos.mpr hρ.2) one_pos⟩)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [show q₀ - 1 + 1 = q₀ by ring, Real.one_rpow,
      show (1 - (1 - ρ) ^ q₀) / q₀ = ((1 - ρ) ^ q₀ - 1) / (-q₀) by ring,
      div_eq_inv_mul, one_div]
    exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hneg_q₀.le)
  calc H ρ * ∫⁻ r in Set.Ioo (0 : ℝ) ρ, ENNReal.ofReal ((1 - r) ^ (q₀ - 1))
      ≤ H ρ * ENNReal.ofReal ((1 / (-q₀)) * (1 - ρ) ^ q₀) := mul_le_mul_right hval (H ρ)
    _ = ENNReal.ofReal (1 / (-q₀)) * (H ρ * ENNReal.ofReal ((1 - ρ) ^ q₀)) := by
        rw [ENNReal.ofReal_mul (by positivity)]; ring

private lemma hardy_lintegral_Ioo_le {p q' : ℝ} (hp : 1 ≤ p) (hq' : q' < p - 1) :
    ∃ CH > 0, ∀ {G : ℝ → ℝ≥0∞}, Measurable G → ∫⁻ r in Set.Ioo (0 : ℝ) 1,
      (∫⁻ ρ in Set.Ioo r 1, G ρ) ^ p * ENNReal.ofReal ((1 - r) ^ (q' - p)) ≤
        ENNReal.ofReal CH * ∫⁻ ρ in Set.Ioo (0 : ℝ) 1, G ρ ^ p * ENNReal.ofReal ((1 - ρ) ^ q') := by
  rcases eq_or_lt_of_le hp with rfl | hp1
  · refine ⟨1 / (-q'), div_pos one_pos (by linarith), fun hG ↦ ?_⟩
    simpa only [ENNReal.rpow_one] using hardy_lintegral_Ioo_one_le (by linarith) hG
  · let p' : ℝ := Real.conjExponent p
    have hconj : p.HolderConjugate p' := .conjExponent hp1
    have hp'_pos : 0 < p' := hconj.right_pos
    have hp'_eq : p' = p / (p - 1) := by
      have h1 := hconj.inv_add_inv_eq_one
      have hp0 : p ≠ 0 := by linarith
      have hp'0 : p' ≠ 0 := hp'_pos.ne'
      field_simp at h1
      rw [eq_div_iff (by linarith : p - 1 ≠ 0)]; linarith
    let β : ℝ := (q' + p - 1) / (2 * p)
    have h1βp' : 1 - β * p' = (p - 1 - q') / (2 * (p - 1)) := by
      dsimp only [β]; rw [hp'_eq]
      field_simp [(by linarith : p ≠ 0), (by linarith : p - 1 ≠ 0)]; ring
    have h1βp'_pos : 0 < 1 - β * p' := by rw [h1βp']; positivity
    let CH : ℝ := (1 - β * p') ^ (-(p - 1)) * (2 / (p - 1 - q'))
    refine ⟨CH, by positivity, fun {G} hG ↦ ?_⟩
    have hhold_r : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
        (∫⁻ ρ in Set.Ioo r 1, G ρ) ^ p ≤
          ENNReal.ofReal ((1 - β * p') ^ (-(p - 1)) * (1 - r) ^ ((p - 1 - q') / 2)) *
            ∫⁻ ρ in Set.Ioo r 1, G ρ ^ p * ENNReal.ofReal ((1 - ρ) ^ (β * p)) := fun r hr ↦ by
      have hsplit_ρ : ∀ ρ ∈ Set.Ioo r 1, G ρ =
          (G ρ * ENNReal.ofReal ((1 - ρ) ^ β)) * ENNReal.ofReal ((1 - ρ) ^ (-β)) := fun ρ hρ ↦ by
        have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ.2
        rw [mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg h1ρ.le β),
          ← Real.rpow_add h1ρ, add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one, mul_one]
      have hmeas_a : Measurable (fun ρ : ℝ ↦ G ρ * ENNReal.ofReal ((1 - ρ) ^ β)) :=
        hG.mul ((measurable_const.sub measurable_id).pow_const β).ennreal_ofReal
      have hmeas_b : Measurable (fun ρ : ℝ ↦ ENNReal.ofReal ((1 - ρ) ^ (-β))) :=
        ((measurable_const.sub measurable_id).pow_const (-β)).ennreal_ofReal
      have hle_mul := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Set.Ioo r 1)) hconj
        hmeas_a.aemeasurable hmeas_b.aemeasurable
      have hlhs_eq : ∫⁻ ρ in Set.Ioo r 1, G ρ = ∫⁻ ρ in Set.Ioo r 1,
          (G ρ * ENNReal.ofReal ((1 - ρ) ^ β)) * ENNReal.ofReal ((1 - ρ) ^ (-β)) :=
        setLIntegral_congr_fun measurableSet_Ioo hsplit_ρ
      have hp_pow := ENNReal.rpow_le_rpow (hlhs_eq ▸ hle_mul) (by linarith : 0 ≤ p)
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith), ← ENNReal.rpow_mul,
        one_div_mul_cancel (by linarith : p ≠ 0), ENNReal.rpow_one, ← ENNReal.rpow_mul] at hp_pow
      have hp_div : (1 / p') * p = p - 1 := by
        rw [hp'_eq]; field_simp [(by linarith : p ≠ 0), (by linarith : p - 1 ≠ 0)]
      rw [hp_div] at hp_pow
      have hterm1 : ∫⁻ ρ in Set.Ioo r 1, (G ρ * ENNReal.ofReal ((1 - ρ) ^ β)) ^ p =
          ∫⁻ ρ in Set.Ioo r 1, G ρ ^ p * ENNReal.ofReal ((1 - ρ) ^ (β * p)) :=
        setLIntegral_congr_fun measurableSet_Ioo fun ρ hρ ↦ by
          have h1ρ : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ.2.le
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith),
            ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg h1ρ β) (by linarith),
            ← Real.rpow_mul h1ρ]
      have hterm2 : (∫⁻ ρ in Set.Ioo r 1, ENNReal.ofReal ((1 - ρ) ^ (-β)) ^ p') ^ (p - 1) =
          ENNReal.ofReal ((1 - β * p') ^ (-(p - 1)) * (1 - r) ^ ((p - 1 - q') / 2)) := by
        have hcongr : ∫⁻ ρ in Set.Ioo r 1, ENNReal.ofReal ((1 - ρ) ^ (-β)) ^ p' =
            ∫⁻ ρ in Set.Ioo r 1, ENNReal.ofReal ((1 - ρ) ^ (-β * p')) :=
          setLIntegral_congr_fun measurableSet_Ioo fun ρ hρ ↦ by
            have h1ρ : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ.2.le
            rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg h1ρ (-β)) hp'_pos.le,
              ← Real.rpow_mul h1ρ]
        have hexp : -1 < -β * p' := by linarith [h1βp'_pos]
        have hint_on : IntegrableOn (fun ρ : ℝ ↦ (1 - ρ) ^ (-β * p')) (Set.Ioo r 1) volume :=
          intervalIntegrable_one_sub_rpow hexp hr.2.le
        have h1r : 0 < 1 - r := sub_pos.mpr hr.2
        rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hint_on
          (ae_restrict_of_forall_mem measurableSet_Ioo fun ρ hρ ↦
            Real.rpow_nonneg (sub_nonneg.mpr hρ.2.le) _),
          Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hr.2.le,
          intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (-β * p')) 1, sub_self,
          integral_rpow (Or.inl hexp), show -β * p' + 1 = 1 - β * p' by ring,
          Real.zero_rpow h1βp'_pos.ne', sub_zero]
        have hbase_nn : 0 ≤ (1 - r) ^ (1 - β * p') / (1 - β * p') :=
          div_nonneg (Real.rpow_nonneg h1r.le _) h1βp'_pos.le
        have hrpow : ENNReal.ofReal ((1 - r) ^ (1 - β * p') / (1 - β * p')) ^ (p - 1) =
            ENNReal.ofReal (((1 - r) ^ (1 - β * p') / (1 - β * p')) ^ (p - 1)) :=
          ENNReal.ofReal_rpow_of_nonneg hbase_nn (by linarith : 0 ≤ p - 1)
        rw [hrpow]
        congr 1
        rw [div_eq_mul_inv, Real.mul_rpow (Real.rpow_nonneg h1r.le _) (inv_nonneg.mpr h1βp'_pos.le),
          ← Real.rpow_mul h1r.le, Real.inv_rpow h1βp'_pos.le, ← Real.rpow_neg h1βp'_pos.le,
          mul_comm]
        congr 2; rw [h1βp']
        field_simp [(by linarith : p - 1 ≠ 0)]
      rw [hterm1, hterm2, mul_comm] at hp_pow
      exact hp_pow
    let H : ℝ → ℝ≥0∞ := fun ρ ↦ G ρ ^ p * ENNReal.ofReal ((1 - ρ) ^ (β * p))
    have hH_meas : Measurable H := (hG.pow_const p).mul (by fun_prop)
    let q₀ : ℝ := (q' - p + 1) / 2
    have hq₀ : q₀ < 0 := by dsimp only [q₀]; linarith
    have hstep1 : ∫⁻ r in Set.Ioo (0 : ℝ) 1,
          (∫⁻ ρ in Set.Ioo r 1, G ρ) ^ p * ENNReal.ofReal ((1 - r) ^ (q' - p)) ≤
        ENNReal.ofReal ((1 - β * p') ^ (-(p - 1))) * ∫⁻ r in Set.Ioo (0 : ℝ) 1,
          (∫⁻ ρ in Set.Ioo r 1, H ρ) * ENNReal.ofReal ((1 - r) ^ (q₀ - 1)) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' measurableSet_Ioo fun r hr ↦ ?_
      have h1r : 0 < 1 - r := sub_pos.mpr hr.2
      calc (∫⁻ ρ in Set.Ioo r 1, G ρ) ^ p * ENNReal.ofReal ((1 - r) ^ (q' - p))
          ≤ (ENNReal.ofReal ((1 - β * p') ^ (-(p - 1)) * (1 - r) ^ ((p - 1 - q') / 2)) *
              ∫⁻ ρ in Set.Ioo r 1, H ρ) * ENNReal.ofReal ((1 - r) ^ (q' - p)) :=
            mul_le_mul_left (hhold_r r hr) _
        _ = ENNReal.ofReal ((1 - β * p') ^ (-(p - 1))) *
              ((∫⁻ ρ in Set.Ioo r 1, H ρ) * ENNReal.ofReal ((1 - r) ^ (q₀ - 1))) := by
            rw [ENNReal.ofReal_mul (by positivity), mul_assoc (ENNReal.ofReal _),
              mul_assoc (ENNReal.ofReal _),
              mul_comm (ENNReal.ofReal ((1 - r) ^ ((p - 1 - q') / 2))),
              mul_assoc (∫⁻ ρ in Set.Ioo r 1, H ρ),
              ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add h1r,
              show (p - 1 - q') / 2 + (q' - p) = q₀ - 1 by dsimp only [q₀]; ring]
    refine hstep1.trans ((mul_le_mul_right (hardy_lintegral_Ioo_one_le hq₀ hH_meas) _).trans_eq ?_)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    · dsimp only [CH]; congr 1
      dsimp only [q₀]
      rw [show (-( (q' - p + 1) / 2)) = (p - 1 - q') / 2 by ring, one_div_div]
    · refine setLIntegral_congr_fun measurableSet_Ioo fun ρ hρ ↦ ?_
      have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ.2
      dsimp only [H]
      rw [mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add h1ρ]
      congr 3; dsimp only [β, q₀]
      have hp0 : p ≠ 0 := by linarith
      field_simp [hp0]; ring

private lemma measurable_indicator_of_continuousOn {X Y : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [TopologicalSpace Y] [Zero Y]
    [MeasurableSpace Y] [BorelSpace Y] {U : Set X} (hU : IsOpen U) {g : X → Y}
    (hg : ContinuousOn g U) : Measurable (U.indicator g) := by
  rw [BorelSpace.measurable_eq (α := Y)]
  refine measurable_generateFrom fun V hV ↦ ?_
  have hopen : IsOpen (U ∩ g ⁻¹' V) := hg.isOpen_inter_preimage hU hV
  by_cases h0 : (0 : Y) ∈ V
  · convert hopen.measurableSet.union hU.measurableSet.compl using 1
    ext x; by_cases hx : x ∈ U <;> simp [hx, h0]
  · convert hopen.measurableSet using 1
    ext x; by_cases hx : x ∈ U <;> simp [hx, h0]

private lemma norm_rpow_le_annulus_diskArea {p : ℝ} (hp : 1 ≤ p) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (ball (0 : ℂ) 1)) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) (1 / 4)) :
    ENNReal.ofReal (‖F z‖ ^ p) ≤ ENNReal.ofReal ((16 : ℝ) ^ p) *
      ∫⁻ ζ in {ζ : ℂ | 1 / 4 ≤ ‖ζ‖ ∧ ‖ζ‖ < 3 / 4},
        ENNReal.ofReal (‖F ζ‖ ^ p) ∂Complex.diskArea := by
  have hF_cont_half : ContinuousOn F (closedBall (0 : ℂ) (1 / 2)) :=
    hF.continuousOn.mono (closedBall_subset_ball (by norm_num))
  obtain ⟨x, hx_mem, hx_max⟩ := isCompact_closedBall (0 : ℂ) (1 / 2) |>.exists_isMaxOn
    (nonempty_closedBall.mpr (by norm_num)) hF_cont_half.norm
  have hex_w0 : ∃ w₀ : ℂ, ‖w₀‖ = 1 / 2 ∧ ‖F z‖ ≤ ‖F w₀‖ := by
    have hzx : ‖F z‖ ≤ ‖F x‖ := hx_max (closedBall_subset_closedBall (by norm_num) hz)
    rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp hx_mem) with hlt | heq
    · have hconst := Complex.eq_const_of_exists_max (hF.mono (ball_subset_ball (by norm_num :
          (1 / 2 : ℝ) ≤ 1))) (mem_ball_zero_iff.mpr hlt)
        (fun w hw ↦ hx_max (ball_subset_closedBall hw))
      have hw0_lim : Tendsto (fun n : ℕ ↦ ((1 / 2 - 1 / ((n : ℝ) + 4) : ℝ) : ℂ)) atTop
          (𝓝 ((1 / 2 : ℝ) : ℂ)) := by
        have h1 : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) - 1 / ((n : ℝ) + 4)) atTop
            (𝓝 ((1 / 2 : ℝ))) := by
          have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 4)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa using tendsto_const_nhds.sub hinv
        exact Complex.continuous_ofReal.continuousAt.tendsto.comp h1
      have hw0_val : ‖F ((1 / 2 : ℝ) : ℂ)‖ = ‖F x‖ := by
        refine tendsto_nhds_unique ((hF_cont_half.norm.continuousWithinAt
          (by rw [mem_closedBall_zero_iff, Complex.norm_of_nonneg (by norm_num)])).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hw0_lim
            (Eventually.of_forall fun n ↦ by
              have hnn : 0 ≤ (1 / 2 : ℝ) - 1 / ((n : ℝ) + 4) := by
                have hn : (4 : ℝ) ≤ (n : ℝ) + 4 := by linarith [Nat.cast_nonneg (α := ℝ) n]
                have hinv : 1 / ((n : ℝ) + 4) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hn
                linarith
              rw [mem_closedBall_zero_iff, Complex.norm_of_nonneg hnn]
              linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 4) by positivity]))) ?_
        refine tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ ?_)
        have hmem_b : ((1 / 2 - 1 / ((n : ℝ) + 4) : ℝ) : ℂ) ∈ ball (0 : ℂ) (1 / 2) := by
          have hnn : 0 ≤ (1 / 2 : ℝ) - 1 / ((n : ℝ) + 4) := by
            have hn : (4 : ℝ) ≤ (n : ℝ) + 4 := by linarith [Nat.cast_nonneg (α := ℝ) n]
            have hinv : 1 / ((n : ℝ) + 4) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hn
            linarith
          rw [mem_ball_zero_iff, Complex.norm_of_nonneg hnn]
          linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 4) by positivity]
        exact congrArg norm (hconst hmem_b).symm
      exact ⟨((1 / 2 : ℝ) : ℂ), by rw [Complex.norm_of_nonneg (by norm_num)],
        hzx.trans_eq hw0_val.symm⟩
    · exact ⟨x, heq, hzx⟩
  obtain ⟨w₀, hw₀_norm, hFz_le⟩ := hex_w0
  let A : Set ℂ := {ζ : ℂ | 1 / 4 ≤ ‖ζ‖ ∧ ‖ζ‖ < 3 / 4}
  have hA_meas : MeasurableSet A :=
    (measurableSet_le measurable_const measurable_norm).inter
      (measurableSet_lt measurable_norm measurable_const)
  have hsub_ann : ball w₀ (1 / 4) ⊆ A := fun ζ hζ ↦ by
    have hd : ‖ζ - w₀‖ < 1 / 4 := by simpa [mem_ball, dist_eq_norm] using hζ
    have h1 := norm_sub_norm_le w₀ (w₀ - ζ)
    have h2 := norm_add_le w₀ (ζ - w₀)
    rw [sub_sub_cancel, norm_sub_rev, hw₀_norm] at h1
    rw [add_sub_cancel, hw₀_norm] at h2
    exact ⟨by linarith, by linarith⟩
  have hball_sub_one : ball w₀ (1 / 4) ⊆ ball (0 : ℂ) 1 := fun ζ hζ ↦
    mem_ball_zero_iff.mpr ((hsub_ann hζ).2.trans (by norm_num))
  let F₀ : ℂ → ℂ := (ball (0 : ℂ) 1).indicator F
  have hF₀_meas : Measurable F₀ :=
    measurable_indicator_of_continuousOn isOpen_ball hF.continuousOn
  have hcauchy : ∀ r ∈ Set.Ioo (0 : ℝ) (1 / 4),
      ENNReal.ofReal (2 * Real.pi * r * ‖F w₀‖) ≤
        ENNReal.ofReal r * ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
          ENNReal.ofReal ‖F₀ (w₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ := fun r hr ↦ by
    have hcl_sub : closedBall w₀ r ⊆ ball (0 : ℂ) 1 := fun ζ hζ ↦ by
      rw [mem_ball_zero_iff]
      have hd : ‖ζ - w₀‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hζ
      have h2 := norm_add_le w₀ (ζ - w₀)
      rw [add_sub_cancel, hw₀_norm] at h2; linarith [hr.2]
    have hd : DiffContOnCl ℂ F (ball w₀ r) :=
      ⟨hF.mono (ball_subset_closedBall.trans hcl_sub),
        hF.continuousOn.mono (closure_ball_subset_closedBall.trans hcl_sub)⟩
    have hci := hd.circleIntegral_sub_inv_smul (mem_ball_self hr.1)
    have hnorm_ci : 2 * Real.pi * ‖F w₀‖ ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖F (w₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ := by
      have hlhs : ‖(2 * Real.pi * Complex.I : ℂ) • F w₀‖ = 2 * Real.pi * ‖F w₀‖ := by
        rw [smul_eq_mul, norm_mul, norm_mul,
          show (2 : ℂ) * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_of_nonneg Real.two_pi_pos.le, Complex.norm_I, mul_one]
      rw [← hlhs, ← hci, circleIntegral]
      refine (intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le).trans_eq
        (intervalIntegral.integral_congr fun θ _ ↦ ?_)
      have hrexp_ne : (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.1.ne') (Complex.exp_ne_zero _)
      simp only [deriv_circleMap, circleMap, zero_add, add_sub_cancel_left, smul_eq_mul]
      have hsimpl : (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * Complex.I *
          (((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ *
            F (w₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) =
          Complex.I * F (w₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
        calc (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * Complex.I *
              (((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ *
                F (w₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
            = Complex.I * (((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
                ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹) *
                F (w₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by ring
          _ = Complex.I * F (w₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
              rw [mul_inv_cancel₀ hrexp_ne, mul_one]
      rw [hsimpl, norm_mul, Complex.norm_I, one_mul]
    have hpt_mem : ∀ θ : ℝ, w₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ closedBall w₀ r :=
      fun θ ↦ by
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul,
          Complex.norm_of_nonneg hr.1.le, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hcont_θ : Continuous (fun θ : ℝ ↦
        ‖F (w₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖) :=
      (hF.continuousOn.comp_continuous (continuous_const.add (continuous_const.mul
        (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))))
        fun θ ↦ hcl_sub (hpt_mem θ)).norm
    rw [show 2 * Real.pi * r * ‖F w₀‖ = r * (2 * Real.pi * ‖F w₀‖) by ring,
      ENNReal.ofReal_mul hr.1.le]
    refine mul_le_mul_right ?_ _
    have hF₀_eq : ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
          ENNReal.ofReal ‖F₀ (w₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ =
        ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
          ENNReal.ofReal ‖F (w₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ :=
      setLIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ by
        simp [F₀, indicator_of_mem (hcl_sub (hpt_mem θ))]
    rw [hF₀_eq, ← ofReal_integral_eq_lintegral_ofReal hcont_θ.integrableOn_Ioc
      (ae_restrict_of_forall_mem measurableSet_Ioc fun _ _ ↦ norm_nonneg _),
      ← intervalIntegral.integral_of_le Real.two_pi_pos.le]
    exact ENNReal.ofReal_le_ofReal hnorm_ci
  have hmean1 : ENNReal.ofReal ‖F w₀‖ ≤
      ENNReal.ofReal 16 * ∫⁻ ζ in ball w₀ (1 / 4), ENNReal.ofReal ‖F₀ ζ‖ ∂Complex.diskArea := by
    have hpol := lintegral_ball_polar (R := 1 / 4) (by norm_num)
      (g := fun u ↦ ENNReal.ofReal ‖F₀ (w₀ + u)‖)
      ((hF₀_meas.comp (measurable_const.add measurable_id)).norm.ennreal_ofReal)
    have hlhs_r : ∫⁻ r in Set.Ioo (0 : ℝ) (1 / 4), ENNReal.ofReal (2 * Real.pi * r * ‖F w₀‖) =
        ENNReal.ofReal ((Real.pi / 16) * ‖F w₀‖) := by
      have hint_r : IntegrableOn (fun r : ℝ ↦ 2 * Real.pi * r * ‖F w₀‖)
          (Set.Ioo 0 (1 / 4)) volume :=
        ((continuous_const.mul continuous_id).mul continuous_const).integrableOn_Icc.mono_set
          Set.Ioo_subset_Icc_self
      rw [← ofReal_integral_eq_lintegral_ofReal hint_r
        (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦ by positivity [hr.1]),
        Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
      have hprim : ∀ r : ℝ, HasDerivAt (fun t : ℝ ↦ Real.pi * ‖F w₀‖ * t ^ 2)
          (2 * Real.pi * r * ‖F w₀‖) r := fun r ↦ by
        convert ((hasDerivAt_pow 2 r).const_mul (Real.pi * ‖F w₀‖)) using 1; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hprim r)
        (((continuous_const.mul continuous_id).mul continuous_const).intervalIntegrable _ _)]
      congr 1; ring
    have himg_ball : (fun u : ℂ ↦ w₀ + u) '' ball (0 : ℂ) (1 / 4) = ball w₀ (1 / 4) := by
      ext ζ; simp only [Set.mem_image, mem_ball, dist_eq_norm]
      exact ⟨fun ⟨u, hu, hu_eq⟩ ↦ by simpa [← hu_eq] using hu,
        fun hζ ↦ ⟨ζ - w₀, by simpa using hζ, add_sub_cancel _ _⟩⟩
    have hshift_ball : ∫⁻ u in ball (0 : ℂ) (1 / 4), ENNReal.ofReal ‖F₀ (w₀ + u)‖ =
        ∫⁻ ζ in ball w₀ (1 / 4), ENNReal.ofReal ‖F₀ ζ‖ := by
      rw [← himg_ball, ← (measurePreserving_add_left volume w₀).setLIntegral_comp_emb
        (MeasurableEquiv.addLeft w₀).measurableEmbedding (fun ζ ↦ ENNReal.ofReal ‖F₀ ζ‖)]
    have hle_vol : ENNReal.ofReal ((Real.pi / 16) * ‖F w₀‖) ≤
        ∫⁻ ζ in ball w₀ (1 / 4), ENNReal.ofReal ‖F₀ ζ‖ :=
      hlhs_r ▸ (setLIntegral_mono' measurableSet_Ioo hcauchy).trans_eq (hpol.symm.trans hshift_ball)
    have hdisk_eq : ∫⁻ ζ in ball w₀ (1 / 4), ENNReal.ofReal ‖F₀ ζ‖ ∂Complex.diskArea =
        ENNReal.ofReal Real.pi⁻¹ * ∫⁻ ζ in ball w₀ (1 / 4), ENNReal.ofReal ‖F₀ ζ‖ := by
      rw [Complex.diskArea_def, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul,
        Measure.restrict_restrict measurableSet_ball, Set.inter_eq_left.mpr hball_sub_one]
    have h16 : ENNReal.ofReal ‖F w₀‖ =
        ENNReal.ofReal (16 * Real.pi⁻¹) * ENNReal.ofReal ((Real.pi / 16) * ‖F w₀‖) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1; field_simp [Real.pi_pos.ne']
    rw [hdisk_eq, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num), h16]
    exact mul_le_mul_right hle_vol _
  have hF₀_congr : ∫⁻ ζ in A, ENNReal.ofReal (‖F₀ ζ‖ ^ p) ∂Complex.diskArea =
      ∫⁻ ζ in A, ENNReal.ofReal (‖F ζ‖ ^ p) ∂Complex.diskArea :=
    setLIntegral_congr_fun hA_meas fun ζ hζ ↦ by
      have hζ1 : ζ ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hζ.2.trans (by norm_num))
      simp [F₀, indicator_of_mem hζ1]
  rw [← hF₀_congr]
  have hp0 : 0 < p := by linarith
  have hFz_pow : ENNReal.ofReal (‖F z‖ ^ p) ≤ ENNReal.ofReal (‖F w₀‖ ^ p) :=
    ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) hFz_le hp0.le)
  refine hFz_pow.trans ?_
  rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
  have hpow_le := (ENNReal.rpow_le_rpow hmean1 hp0.le).trans_eq
    (by rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
      ENNReal.ofReal_rpow_of_nonneg (by norm_num) hp0.le])
  refine hpow_le.trans (mul_le_mul_right ?_ _)
  rcases eq_or_lt_of_le hp with rfl | hp1
  · simp only [ENNReal.rpow_one, Real.rpow_one]
    exact lintegral_mono_set hsub_ann
  · let p' : ℝ := Real.conjExponent p
    have hconj : p.HolderConjugate p' := .conjExponent hp1
    let μ := Complex.diskArea.restrict (ball w₀ (1 / 4))
    have hμ_le_one : μ Set.univ ≤ 1 := by
      have h1 : Complex.diskArea (ball w₀ (1 / 4)) ≤ 1 := by
        rw [Complex.diskArea_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
          Measure.restrict_apply measurableSet_ball, Set.inter_eq_left.mpr hball_sub_one,
          Complex.volume_ball]
        have hpi : (NNReal.pi : ℝ≥0∞) = ENNReal.ofReal Real.pi := by
          rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
        rw [hpi, ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_pos.le),
          ← mul_assoc, mul_comm Real.pi⁻¹, mul_assoc, inv_mul_cancel₀ Real.pi_pos.ne', mul_one]
        exact ENNReal.ofReal_le_one.mpr (by norm_num)
      simpa [μ] using h1
    have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hconj (g := fun _ ↦ (1 : ℝ≥0∞))
      hF₀_meas.norm.ennreal_ofReal.aemeasurable aemeasurable_const
    simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, one_mul] at hhold
    have h1_pow : (μ Set.univ) ^ (1 / p') ≤ 1 :=
      ENNReal.rpow_le_one hμ_le_one (div_nonneg zero_le_one hconj.right_pos.le)
    have hhold' : ∫⁻ ζ, ENNReal.ofReal ‖F₀ ζ‖ ∂μ ≤
        (∫⁻ ζ, (ENNReal.ofReal ‖F₀ ζ‖) ^ p ∂μ) ^ (1 / p) :=
      hhold.trans (mul_le_of_le_one_right zero_le h1_pow)
    have hp_cancel := (ENNReal.rpow_le_rpow hhold' hp0.le).trans_eq
      (by rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one])
    refine hp_cancel.trans ?_
    have hcongr_p : ∫⁻ ζ, (ENNReal.ofReal ‖F₀ ζ‖) ^ p ∂μ =
        ∫⁻ ζ in ball w₀ (1 / 4), ENNReal.ofReal (‖F₀ ζ‖ ^ p) ∂Complex.diskArea :=
      setLIntegral_congr_fun measurableSet_ball fun ζ _ ↦
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le
    exact hcongr_p.trans_le (lintegral_mono_set hsub_ann)

/-- **Upper bound for weighted inner-function integrals at $p^* = 0$**: for $1 \le p$, $-2 < q$,
$0 \le s$, $0 < q + s + 1$, and $q + s + 1 < p$, there exists $C > 0$ depending only on $(p, q, s)$
such that for every $f : \mathbb{C} \to \mathbb{C}$, inner function $S$ on $\mathbb{D}$, and
$a \in \mathbb{D}$,
`innerDefectIntegral p q s 0 f S a ≤ ENNReal.ofReal C * innerDerivIntegral p q s 0 f S a`. -/
theorem innerDefectIntegral_le_mul_innerDerivIntegral_zero {p q s : ℝ}
    (hp : 1 ≤ p) (_hq : -2 < q) (hs : 0 ≤ s) (hqs_pos : 0 < q + s + 1) (hqs_lt : q + s + 1 < p) :
    ∃ C > 0, ∀ (f : ℂ → ℂ) {S : ℂ → ℂ}, Complex.IsDiskInnerFunction S →
      ∀ {a : ℂ}, a ∈ ball (0 : ℂ) 1 →
        innerDefectIntegral p q s 0 f S a ≤
          ENNReal.ofReal C * innerDerivIntegral p q s 0 f S a := by
  have hp_pos : 0 < p := by linarith
  let q' : ℝ := q + s
  have hq'_lt : q' < p - 1 := by dsimp only [q']; linarith
  have hq'_gt : -1 < q' := by dsimp only [q']; linarith
  obtain ⟨CH, hCH_pos, hHardy⟩ := hardy_lintegral_Ioo_le hp hq'_lt
  let K₁ : ℝ := (2 : ℝ) ^ p * (2 : ℝ) ^ (2 * s) * CH
  let K₂ : ℝ := 4 * max 1 ((2 : ℝ) ^ (-q')) * Real.pi
  let K₃ : ℝ := (Real.pi / 2) * (4 : ℝ) ^ (2 * s) * max 1 ((3 / 4 : ℝ) ^ q') * (16 : ℝ) ^ p *
    ((2 : ℝ) ^ (2 * s) * max 1 ((7 / 16 : ℝ) ^ (-q')))
  let C : ℝ := Real.pi⁻¹ * K₁ * (K₂ + K₃)
  have hC_pos : 0 < C := by
    have : 0 < K₁ := by positivity
    have : 0 < K₂ := by positivity
    have : 0 ≤ K₃ := by positivity
    dsimp only [C]; positivity
  refine ⟨C, hC_pos, fun f {S} hS {a} ha ↦ ?_⟩
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have h1a2 : 0 < 1 - ‖a‖ ^ 2 := one_sub_norm_sq_pos ha
  have hdef_fac : innerDefectIntegral p q s 0 f S a =
      ENNReal.ofReal ((1 - ‖a‖ ^ 2) ^ s) * ∫⁻ z, ENNReal.ofReal
        ((1 - ‖S z‖ ^ 2) ^ p * (1 - ‖z‖ ^ 2) ^ (q' - p) * ‖1 - star a * z‖ ^ (-2 * s))
        ∂Complex.diskArea := by
    rw [innerDefectIntegral_def, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae ?_
    filter_upwards [diskArea_ae_mem_ball] with z hz
    have hz_pos : 0 < 1 - ‖z‖ ^ 2 := one_sub_norm_sq_pos hz
    have hd_pos : 0 < ‖1 - star a * z‖ :=
      norm_pos_iff.mpr (Complex.one_sub_star_mul_ne_zero ha1 (mem_ball_zero_iff.mp hz).le)
    rw [Real.rpow_zero, one_mul, one_sub_norm_mobiusInvolution_sq ha hz,
      Real.div_rpow (mul_nonneg h1a2.le hz_pos.le) (sq_nonneg _),
      Real.mul_rpow h1a2.le hz_pos.le, ← Real.rpow_natCast (‖1 - star a * z‖),
      ← Real.rpow_mul hd_pos.le, div_eq_mul_inv, ← Real.rpow_neg hd_pos.le,
      ← ENNReal.ofReal_mul (by positivity),
      show -(((2 : ℕ) : ℝ) * s) = -2 * s by norm_num]
    congr 1
    calc (1 - ‖S z‖ ^ 2) ^ p * (1 - ‖z‖ ^ 2) ^ (q - p) *
          ((1 - ‖a‖ ^ 2) ^ s * (1 - ‖z‖ ^ 2) ^ s * ‖1 - star a * z‖ ^ (-2 * s))
        = (1 - ‖a‖ ^ 2) ^ s * ((1 - ‖S z‖ ^ 2) ^ p *
            ((1 - ‖z‖ ^ 2) ^ (q - p) * (1 - ‖z‖ ^ 2) ^ s) * ‖1 - star a * z‖ ^ (-2 * s)) := by
          ring
      _ = (1 - ‖a‖ ^ 2) ^ s * ((1 - ‖S z‖ ^ 2) ^ p *
            (1 - ‖z‖ ^ 2) ^ (q' - p) * ‖1 - star a * z‖ ^ (-2 * s)) := by
          rw [← Real.rpow_add hz_pos, show q - p + s = q' - p by dsimp only [q']; ring]
  have hder_fac : innerDerivIntegral p q s 0 f S a =
      ENNReal.ofReal ((1 - ‖a‖ ^ 2) ^ s) * ∫⁻ z, ENNReal.ofReal
        (‖deriv S z‖ ^ p * (1 - ‖z‖ ^ 2) ^ q' * ‖1 - star a * z‖ ^ (-2 * s))
        ∂Complex.diskArea := by
    rw [innerDerivIntegral_def, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae ?_
    filter_upwards [diskArea_ae_mem_ball] with z hz
    have hz_pos : 0 < 1 - ‖z‖ ^ 2 := one_sub_norm_sq_pos hz
    have hd_pos : 0 < ‖1 - star a * z‖ :=
      norm_pos_iff.mpr (Complex.one_sub_star_mul_ne_zero ha1 (mem_ball_zero_iff.mp hz).le)
    rw [Real.rpow_zero, one_mul, one_sub_norm_mobiusInvolution_sq ha hz,
      Real.div_rpow (mul_nonneg h1a2.le hz_pos.le) (sq_nonneg _),
      Real.mul_rpow h1a2.le hz_pos.le, ← Real.rpow_natCast (‖1 - star a * z‖),
      ← Real.rpow_mul hd_pos.le, div_eq_mul_inv, ← Real.rpow_neg hd_pos.le,
      ← ENNReal.ofReal_mul (by positivity),
      show -(((2 : ℕ) : ℝ) * s) = -2 * s by norm_num]
    congr 1
    calc ‖deriv S z‖ ^ p * (1 - ‖z‖ ^ 2) ^ q *
          ((1 - ‖a‖ ^ 2) ^ s * (1 - ‖z‖ ^ 2) ^ s * ‖1 - star a * z‖ ^ (-2 * s))
        = (1 - ‖a‖ ^ 2) ^ s * (‖deriv S z‖ ^ p *
            ((1 - ‖z‖ ^ 2) ^ q * (1 - ‖z‖ ^ 2) ^ s) * ‖1 - star a * z‖ ^ (-2 * s)) := by
          ring
      _ = (1 - ‖a‖ ^ 2) ^ s * (‖deriv S z‖ ^ p *
            (1 - ‖z‖ ^ 2) ^ q' * ‖1 - star a * z‖ ^ (-2 * s)) := by
          rw [← Real.rpow_add hz_pos]
  rw [hdef_fac, hder_fac, mul_left_comm (ENNReal.ofReal C)]
  refine mul_le_mul_right ?_ _
  let S₀ : ℂ → ℂ := (ball (0 : ℂ) 1).indicator S
  have hS₀_meas : Measurable S₀ :=
    measurable_indicator_of_continuousOn isOpen_ball hS.differentiableOn.continuousOn
  let D : ℂ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal
    (‖deriv S z‖ ^ p * (1 - ‖z‖ ^ 2) ^ q' * ‖1 - star a * z‖ ^ (-2 * s))
  have hD_meas : Measurable D :=
    ((((measurable_deriv S).norm.pow_const p).mul
      ((measurable_const.sub (measurable_norm.pow_const 2)).pow_const q')).mul
      ((measurable_const.sub (measurable_const.mul measurable_id)).norm.pow_const
        (-2 * s))).ennreal_ofReal
  let L₀ : ℂ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal
    ((1 - ‖S₀ z‖ ^ 2) ^ p * (1 - ‖z‖ ^ 2) ^ (q' - p) * ‖1 - star a * z‖ ^ (-2 * s))
  have hL₀_meas : Measurable L₀ :=
    ((((measurable_const.sub (hS₀_meas.norm.pow_const 2)).pow_const p).mul
      ((measurable_const.sub (measurable_norm.pow_const 2)).pow_const (q' - p))).mul
      ((measurable_const.sub (measurable_const.mul measurable_id)).norm.pow_const
        (-2 * s))).ennreal_ofReal
  have hL_eq : ∫⁻ z, ENNReal.ofReal
        ((1 - ‖S z‖ ^ 2) ^ p * (1 - ‖z‖ ^ 2) ^ (q' - p) * ‖1 - star a * z‖ ^ (-2 * s))
        ∂Complex.diskArea = ∫⁻ z, L₀ z ∂Complex.diskArea := by
    refine lintegral_congr_ae ?_
    filter_upwards [diskArea_ae_mem_ball] with z hz
    simp [L₀, S₀, indicator_of_mem hz]
  rw [hL_eq, lintegral_diskArea_polar hL₀_meas]
  let gθ : ℝ → ℝ → ℝ≥0∞ := fun θ ρ ↦ ENNReal.ofReal
    (‖deriv S ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ *
      ‖1 - star a * ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ (-2 * s / p))
  have hgθ_meas : ∀ θ : ℝ, Measurable (gθ θ) := fun θ ↦
    (((measurable_deriv S).comp
        (Complex.continuous_ofReal.measurable.mul measurable_const)).norm.mul
      (((measurable_const.sub (measurable_const.mul
        (Complex.continuous_ofReal.measurable.mul measurable_const))).norm).pow_const
          (-2 * s / p))).ennreal_ofReal
  have hrad_ftc : ∀ᵐ θ : ℝ ∂MeasureTheory.volume.restrict (Set.Ioc 0 (2 * Real.pi)),
      ∀ r ∈ Set.Ioo (0 : ℝ) 1,
        L₀ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ≤
          ENNReal.ofReal ((2 : ℝ) ^ p * (2 : ℝ) ^ (2 * s)) *
            (∫⁻ ρ in Set.Ioo r 1, gθ θ ρ) ^ p *
              ENNReal.ofReal ((1 - r) ^ (q' - p)) := by
    filter_upwards [Complex.IsDiskInnerFunction.ae_tendsto_norm_one hS] with θ hθ_lim r hr
    let ζ : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    have hζ_norm : ‖ζ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
    have hrζ_mem : (r : ℂ) * ζ ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr.1.le, hζ_norm, mul_one]; exact hr.2
    have hftc_R : ∀ R ∈ Set.Ioo r 1,
        ENNReal.ofReal (‖S ((R : ℂ) * ζ)‖ - ‖S ((r : ℂ) * ζ)‖) ≤
          ∫⁻ ρ in Set.Ioo r 1,
            ENNReal.ofReal ‖deriv S ((ρ : ℂ) * ζ)‖ := fun R hR ↦ by
      have hderiv_γ : ∀ ρ ∈ Set.uIcc r R,
          HasDerivAt (fun t : ℝ ↦ S ((t : ℂ) * ζ)) (deriv S ((ρ : ℂ) * ζ) * ζ) ρ := fun ρ hρ ↦ by
        rw [Set.uIcc_of_le hR.1.le] at hρ
        have hρ_mem : (ρ : ℂ) * ζ ∈ ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg (hr.1.trans_le hρ.1).le,
            hζ_norm, mul_one]
          exact hρ.2.trans_lt hR.2
        have hdS := (hS.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hρ_mem)).hasDerivAt
        have hlin : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * ζ) ζ ρ := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := ρ)).mul_const ζ
        exact hdS.comp ρ hlin
      have hcont_d : ContinuousOn (fun ρ : ℝ ↦ deriv S ((ρ : ℂ) * ζ) * ζ) (Set.uIcc r R) := by
        rw [Set.uIcc_of_le hR.1.le]
        exact ((hS.differentiableOn.analyticOnNhd isOpen_ball).deriv.continuousOn.comp
          ((Complex.continuous_ofReal.mul continuous_const).continuousOn :
            ContinuousOn (fun t : ℝ ↦ (t : ℂ) * ζ) (Set.Icc r R)) fun ρ hρ ↦ by
            change (ρ : ℂ) * ζ ∈ ball (0 : ℂ) 1
            rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg (hr.1.trans_le hρ.1).le,
              hζ_norm, mul_one]
            exact hρ.2.trans_lt hR.2).mul continuousOn_const
      have hint_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_γ
        (hcont_d.intervalIntegrable)
      have hnorm_sub : ‖S ((R : ℂ) * ζ)‖ - ‖S ((r : ℂ) * ζ)‖ ≤
          ∫ ρ in r..R, ‖deriv S ((ρ : ℂ) * ζ)‖ := by
        calc ‖S ((R : ℂ) * ζ)‖ - ‖S ((r : ℂ) * ζ)‖
            ≤ ‖S ((R : ℂ) * ζ) - S ((r : ℂ) * ζ)‖ := norm_sub_norm_le _ _
          _ = ‖∫ ρ in r..R, deriv S ((ρ : ℂ) * ζ) * ζ‖ := by rw [hint_eq]
          _ ≤ ∫ ρ in r..R, ‖deriv S ((ρ : ℂ) * ζ) * ζ‖ :=
              intervalIntegral.norm_integral_le_integral_norm hR.1.le
          _ = ∫ ρ in r..R, ‖deriv S ((ρ : ℂ) * ζ)‖ :=
              intervalIntegral.integral_congr fun ρ _ ↦ by rw [norm_mul, hζ_norm, mul_one]
      have hcont_norm : ContinuousOn (fun ρ : ℝ ↦ ‖deriv S ((ρ : ℂ) * ζ)‖) (Set.Icc r R) := by
        have h := hcont_d.norm
        rw [Set.uIcc_of_le hR.1.le] at h
        exact h.congr fun ρ _ ↦ by dsimp only; rw [norm_mul, hζ_norm, mul_one]
      rw [intervalIntegral.integral_of_le hR.1.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        at hnorm_sub
      calc ENNReal.ofReal (‖S ((R : ℂ) * ζ)‖ - ‖S ((r : ℂ) * ζ)‖)
          ≤ ENNReal.ofReal (∫ ρ in Set.Ioo r R, ‖deriv S ((ρ : ℂ) * ζ)‖) :=
            ENNReal.ofReal_le_ofReal hnorm_sub
        _ = ∫⁻ ρ in Set.Ioo r R, ENNReal.ofReal ‖deriv S ((ρ : ℂ) * ζ)‖ :=
            ofReal_integral_eq_lintegral_ofReal
              (hcont_norm.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
              (ae_restrict_of_forall_mem measurableSet_Ioo fun _ _ ↦ norm_nonneg _)
        _ ≤ ∫⁻ ρ in Set.Ioo r 1, ENNReal.ofReal ‖deriv S ((ρ : ℂ) * ζ)‖ :=
            lintegral_mono_set (Set.Ioo_subset_Ioo_right hR.2.le)
    have h1_sub_le : ENNReal.ofReal (1 - ‖S ((r : ℂ) * ζ)‖) ≤
        ∫⁻ ρ in Set.Ioo r 1, ENNReal.ofReal ‖deriv S ((ρ : ℂ) * ζ)‖ := by
      have htend : Tendsto (fun R : ℝ ↦ ENNReal.ofReal (‖S ((R : ℂ) * ζ)‖ - ‖S ((r : ℂ) * ζ)‖))
          (𝓝[<] 1) (𝓝 (ENNReal.ofReal (1 - ‖S ((r : ℂ) * ζ)‖))) :=
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          ((by simpa [ζ] using hθ_lim :
            Tendsto (fun R : ℝ ↦ ‖S ((R : ℂ) * ζ)‖) (𝓝[<] 1) (𝓝 1)).sub tendsto_const_nhds)
      exact le_of_tendsto htend (Filter.eventually_of_mem (Ioo_mem_nhdsLT hr.2) hftc_R)
    have hdefect_le : ENNReal.ofReal (1 - ‖S ((r : ℂ) * ζ)‖ ^ 2) ≤
        ENNReal.ofReal 2 * ∫⁻ ρ in Set.Ioo r 1, ENNReal.ofReal ‖deriv S ((ρ : ℂ) * ζ)‖ := by
      have hSr_le : ‖S ((r : ℂ) * ζ)‖ ≤ 1 := hS.norm_le_one hrζ_mem
      calc ENNReal.ofReal (1 - ‖S ((r : ℂ) * ζ)‖ ^ 2)
          ≤ ENNReal.ofReal (2 * (1 - ‖S ((r : ℂ) * ζ)‖)) :=
            ENNReal.ofReal_le_ofReal (by nlinarith [norm_nonneg (S ((r : ℂ) * ζ))])
        _ = ENNReal.ofReal 2 * ENNReal.ofReal (1 - ‖S ((r : ℂ) * ζ)‖) :=
            ENNReal.ofReal_mul zero_le_two
        _ ≤ ENNReal.ofReal 2 * ∫⁻ ρ in Set.Ioo r 1, ENNReal.ofReal ‖deriv S ((ρ : ℂ) * ζ)‖ :=
            mul_le_mul_right h1_sub_le _
    have hkern_move : ∀ ρ ∈ Set.Ioo r 1,
        ENNReal.ofReal (‖1 - star a * ((r : ℂ) * ζ)‖ ^ (-2 * s / p)) *
          ENNReal.ofReal ‖deriv S ((ρ : ℂ) * ζ)‖ ≤
        ENNReal.ofReal ((2 : ℝ) ^ (2 * s / p)) * gθ θ ρ := fun ρ hρ ↦ by
      have hρζ_mem : (ρ : ℂ) * ζ ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg (hr.1.trans hρ.1).le,
          hζ_norm, mul_one]
        exact hρ.2
      have hdr_pos : 0 < ‖1 - star a * ((r : ℂ) * ζ)‖ :=
        norm_pos_iff.mpr (Complex.one_sub_star_mul_ne_zero ha1 (mem_ball_zero_iff.mp hrζ_mem).le)
      have hdρ_pos : 0 < ‖1 - star a * ((ρ : ℂ) * ζ)‖ :=
        norm_pos_iff.mpr (Complex.one_sub_star_mul_ne_zero ha1 (mem_ball_zero_iff.mp hρζ_mem).le)
      have hdr_ge : 1 - r ≤ ‖1 - star a * ((r : ℂ) * ζ)‖ := by
        have h1 := norm_sub_norm_le (1 : ℂ) (star a * ((r : ℂ) * ζ))
        rw [norm_one, norm_mul, norm_star, norm_mul, Complex.norm_of_nonneg hr.1.le, hζ_norm,
          mul_one] at h1
        nlinarith [ha1, hr.1]
      have hdρ_le : ‖1 - star a * ((ρ : ℂ) * ζ)‖ ≤ 2 * ‖1 - star a * ((r : ℂ) * ζ)‖ := by
        have hdiff : 1 - star a * ((ρ : ℂ) * ζ) =
            (1 - star a * ((r : ℂ) * ζ)) - star a * (((ρ - r : ℝ) : ℂ) * ζ) := by
          push_cast; ring
        have htri := norm_sub_le (1 - star a * ((r : ℂ) * ζ)) (star a * (((ρ - r : ℝ) : ℂ) * ζ))
        rw [← hdiff, norm_mul, norm_star, norm_mul,
          Complex.norm_of_nonneg (sub_nonneg.mpr hρ.1.le), hζ_norm, mul_one] at htri
        nlinarith [ha1, hρ.1, hρ.2, hdr_ge]
      have hpow_le : ‖1 - star a * ((r : ℂ) * ζ)‖ ^ (-2 * s / p) ≤
          (2 : ℝ) ^ (2 * s / p) * ‖1 - star a * ((ρ : ℂ) * ζ)‖ ^ (-2 * s / p) := by
        have hexp_le : -2 * s / p ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hp_pos.le
        calc ‖1 - star a * ((r : ℂ) * ζ)‖ ^ (-2 * s / p)
            ≤ (‖1 - star a * ((ρ : ℂ) * ζ)‖ / 2) ^ (-2 * s / p) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) hexp_le
          _ = (2 : ℝ) ^ (2 * s / p) * ‖1 - star a * ((ρ : ℂ) * ζ)‖ ^ (-2 * s / p) := by
              rw [div_eq_mul_inv, Real.mul_rpow hdρ_pos.le (by norm_num),
                Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two,
                show -(-2 * s / p) = 2 * s / p by ring, mul_comm]
      dsimp only [gθ]
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      change ‖1 - star a * ((r : ℂ) * ζ)‖ ^ (-2 * s / p) * ‖deriv S ((ρ : ℂ) * ζ)‖ ≤
        (2 : ℝ) ^ (2 * s / p) *
          (‖deriv S ((ρ : ℂ) * ζ)‖ * ‖1 - star a * ((ρ : ℂ) * ζ)‖ ^ (-2 * s / p))
      calc ‖1 - star a * ((r : ℂ) * ζ)‖ ^ (-2 * s / p) * ‖deriv S ((ρ : ℂ) * ζ)‖
          ≤ ((2 : ℝ) ^ (2 * s / p) * ‖1 - star a * ((ρ : ℂ) * ζ)‖ ^ (-2 * s / p)) *
              ‖deriv S ((ρ : ℂ) * ζ)‖ :=
            mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _)
        _ = (2 : ℝ) ^ (2 * s / p) *
              (‖deriv S ((ρ : ℂ) * ζ)‖ * ‖1 - star a * ((ρ : ℂ) * ζ)‖ ^ (-2 * s / p)) := by ring
    have hp_bound : ENNReal.ofReal ((1 - ‖S ((r : ℂ) * ζ)‖ ^ 2) ^ p *
          ‖1 - star a * ((r : ℂ) * ζ)‖ ^ (-2 * s)) ≤
        ENNReal.ofReal ((2 : ℝ) ^ p * (2 : ℝ) ^ (2 * s)) * (∫⁻ ρ in Set.Ioo r 1, gθ θ ρ) ^ p := by
      have hdr_pos : 0 < ‖1 - star a * ((r : ℂ) * ζ)‖ :=
        norm_pos_iff.mpr (Complex.one_sub_star_mul_ne_zero ha1 (mem_ball_zero_iff.mp hrζ_mem).le)
      have hSr_nn : 0 ≤ 1 - ‖S ((r : ℂ) * ζ)‖ ^ 2 := by
        nlinarith [hS.norm_le_one hrζ_mem, norm_nonneg (S ((r : ℂ) * ζ))]
      have hmul_int : ENNReal.ofReal (‖1 - star a * ((r : ℂ) * ζ)‖ ^ (-2 * s / p)) *
            (ENNReal.ofReal 2 * ∫⁻ ρ in Set.Ioo r 1, ENNReal.ofReal ‖deriv S ((ρ : ℂ) * ζ)‖) ≤
          ENNReal.ofReal (2 * (2 : ℝ) ^ (2 * s / p)) * ∫⁻ ρ in Set.Ioo r 1, gθ θ ρ := by
        calc ENNReal.ofReal (‖1 - star a * ((r : ℂ) * ζ)‖ ^ (-2 * s / p)) *
              (ENNReal.ofReal 2 * ∫⁻ ρ in Set.Ioo r 1, ENNReal.ofReal ‖deriv S ((ρ : ℂ) * ζ)‖)
            = ENNReal.ofReal 2 *
                (ENNReal.ofReal (‖1 - star a * ((r : ℂ) * ζ)‖ ^ (-2 * s / p)) *
                  ∫⁻ ρ in Set.Ioo r 1, ENNReal.ofReal ‖deriv S ((ρ : ℂ) * ζ)‖) := by ring
          _ = ENNReal.ofReal 2 * ∫⁻ ρ in Set.Ioo r 1,
                ENNReal.ofReal (‖1 - star a * ((r : ℂ) * ζ)‖ ^ (-2 * s / p)) *
                  ENNReal.ofReal ‖deriv S ((ρ : ℂ) * ζ)‖ := by
                rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          _ ≤ ENNReal.ofReal 2 * ∫⁻ ρ in Set.Ioo r 1,
                ENNReal.ofReal ((2 : ℝ) ^ (2 * s / p)) * gθ θ ρ :=
              mul_le_mul_right (setLIntegral_mono' measurableSet_Ioo hkern_move) _
          _ = ENNReal.ofReal (2 * (2 : ℝ) ^ (2 * s / p)) * ∫⁻ ρ in Set.Ioo r 1, gθ θ ρ := by
              rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
                ← ENNReal.ofReal_mul zero_le_two]
      have hlhs_rw : ENNReal.ofReal ((1 - ‖S ((r : ℂ) * ζ)‖ ^ 2) ^ p *
            ‖1 - star a * ((r : ℂ) * ζ)‖ ^ (-2 * s)) =
          (ENNReal.ofReal (‖1 - star a * ((r : ℂ) * ζ)‖ ^ (-2 * s / p)) *
            ENNReal.ofReal (1 - ‖S ((r : ℂ) * ζ)‖ ^ 2)) ^ p := by
        rw [← ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_rpow_of_nonneg (by positivity) hp_pos.le,
          Real.mul_rpow (by positivity) hSr_nn, ← Real.rpow_mul hdr_pos.le,
          div_mul_cancel₀ _ hp_pos.ne', mul_comm]
      rw [hlhs_rw]
      refine (ENNReal.rpow_le_rpow (mul_le_mul_right hdefect_le _) hp_pos.le).trans ?_
      refine (ENNReal.rpow_le_rpow hmul_int hp_pos.le).trans_eq ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le,
        ENNReal.ofReal_rpow_of_nonneg (by positivity) hp_pos.le,
        Real.mul_rpow zero_le_two (by positivity), ← Real.rpow_mul zero_le_two,
        div_mul_cancel₀ _ hp_pos.ne']
    have hr2_le : (1 - r ^ 2) ^ (q' - p) ≤ (1 - r) ^ (q' - p) :=
      Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hr.2) (by nlinarith [hr.1, hr.2]) (by linarith)
    dsimp only [L₀]
    have hS0_eq : S₀ ((r : ℂ) * ζ) = S ((r : ℂ) * ζ) := Set.indicator_of_mem hrζ_mem S
    rw [hS0_eq,
      norm_mul, Complex.norm_of_nonneg hr.1.le, hζ_norm, mul_one,
      show (1 - ‖S ((r : ℂ) * ζ)‖ ^ 2) ^ p * (1 - r ^ 2) ^ (q' - p) *
          ‖1 - star a * ((r : ℂ) * ζ)‖ ^ (-2 * s) =
        ((1 - ‖S ((r : ℂ) * ζ)‖ ^ 2) ^ p * ‖1 - star a * ((r : ℂ) * ζ)‖ ^ (-2 * s)) *
          (1 - r ^ 2) ^ (q' - p) by ring,
      ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg
        (by nlinarith [hS.norm_le_one hrζ_mem, norm_nonneg (S ((r : ℂ) * ζ))]) p)
        (Real.rpow_nonneg (norm_nonneg _) _))]
    exact mul_le_mul hp_bound (ENNReal.ofReal_le_ofReal hr2_le) zero_le zero_le
  have hswap_lhs : ∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal r *
        ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
          L₀ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ≤
      ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
        ∫⁻ r in Set.Ioo (0 : ℝ) 1, L₀ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
    have hle1 : ∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal r *
          ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
            L₀ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ≤
        ∫⁻ r in Set.Ioo (0 : ℝ) 1,
          ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
            L₀ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :=
      setLIntegral_mono' measurableSet_Ioo fun r hr ↦
        (mul_le_mul_left (ENNReal.ofReal_le_one.mpr hr.2.le) _).trans_eq (one_mul _)
    exact hle1.trans_eq (lintegral_lintegral_swap
      (hL₀_meas.comp ((Complex.continuous_ofReal.measurable.comp measurable_fst).mul
        (Complex.continuous_exp.measurable.comp
          ((Complex.continuous_ofReal.measurable.comp measurable_snd).mul
            measurable_const)))).aemeasurable)
  have hhardy_θ : ∀ᵐ θ : ℝ ∂MeasureTheory.volume.restrict (Set.Ioc 0 (2 * Real.pi)),
      ∫⁻ r in Set.Ioo (0 : ℝ) 1, L₀ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ≤
        ENNReal.ofReal K₁ * ∫⁻ ρ in Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal (‖deriv S ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p *
            ‖1 - star a * ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ (-2 * s) *
            (1 - ρ) ^ q') := by
    filter_upwards [hrad_ftc] with θ hθ
    have h1 : ∫⁻ r in Set.Ioo (0 : ℝ) 1, L₀ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ≤
        ENNReal.ofReal ((2 : ℝ) ^ p * (2 : ℝ) ^ (2 * s)) *
          ∫⁻ r in Set.Ioo (0 : ℝ) 1,
            (∫⁻ ρ in Set.Ioo r 1, gθ θ ρ) ^ p * ENNReal.ofReal ((1 - r) ^ (q' - p)) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' measurableSet_Ioo fun r hr ↦ ?_
      simpa [mul_assoc] using hθ r hr
    refine h1.trans ((mul_le_mul_right (hHardy (hgθ_meas θ)) _).trans_eq ?_)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    refine setLIntegral_congr_fun measurableSet_Ioo fun ρ hρ ↦ ?_
    let ζ : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    have hζ_norm : ‖ζ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
    have hρζ_mem : (ρ : ℂ) * ζ ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hρ.1.le, hζ_norm, mul_one]
      exact hρ.2
    have hdρ_pos : 0 < ‖1 - star a * ((ρ : ℂ) * ζ)‖ :=
      norm_pos_iff.mpr (Complex.one_sub_star_mul_ne_zero ha1 (mem_ball_zero_iff.mp hρζ_mem).le)
    dsimp only [gθ]
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp_pos.le,
      Real.mul_rpow (norm_nonneg _) (by positivity), ← Real.rpow_mul hdρ_pos.le,
      div_mul_cancel₀ _ hp_pos.ne', ← ENNReal.ofReal_mul (by positivity)]
  let J : ℝ → ℝ → ℝ≥0∞ := fun θ ρ ↦ ENNReal.ofReal
    (‖deriv S ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p *
      ‖1 - star a * ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ (-2 * s) * (1 - ρ) ^ q')
  have hJ_meas : Measurable (Function.uncurry J) :=
    (((((measurable_deriv S).comp
      ((Complex.continuous_ofReal.measurable.comp measurable_snd).mul
        (Complex.continuous_exp.measurable.comp
          ((Complex.continuous_ofReal.measurable.comp measurable_fst).mul
            measurable_const)))).norm.pow_const p).mul
      (((measurable_const.sub (measurable_const.mul
        ((Complex.continuous_ofReal.measurable.comp measurable_snd).mul
          (Complex.continuous_exp.measurable.comp
            ((Complex.continuous_ofReal.measurable.comp measurable_fst).mul
              measurable_const))))).norm).pow_const (-2 * s))).mul
      ((measurable_const.sub measurable_snd).pow_const q')).ennreal_ofReal
  have hsplit_J : ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ∫⁻ ρ in Set.Ioo (0 : ℝ) 1, J θ ρ ≤
      ENNReal.ofReal (K₂ + K₃) * ∫⁻ z, D z ∂Complex.diskArea := by
    have hswap_J : ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ∫⁻ ρ in Set.Ioo (0 : ℝ) 1, J θ ρ =
        ∫⁻ ρ in Set.Ioo (0 : ℝ) 1, ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), J θ ρ :=
      lintegral_lintegral_swap hJ_meas.aemeasurable
    have hcov : Set.Ioo (0 : ℝ) 1 ⊆ Set.Ioo 0 (1 / 4) ∪ Set.Ico (1 / 4) 1 := fun ρ hρ ↦
      (lt_or_ge ρ (1 / 4)).imp (⟨hρ.1, ·⟩) (⟨·, hρ.2⟩)
    have hunion : ∫⁻ ρ in Set.Ioo (0 : ℝ) 1, ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), J θ ρ ≤
        (∫⁻ ρ in Set.Ico (1 / 4 : ℝ) 1, ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), J θ ρ) +
        (∫⁻ ρ in Set.Ioo (0 : ℝ) (1 / 4), ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), J θ ρ) := by
      rw [add_comm]; exact (lintegral_mono_set hcov).trans (lintegral_union_le _ _ _)
    have houter : ∫⁻ ρ in Set.Ico (1 / 4 : ℝ) 1, ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), J θ ρ ≤
        ENNReal.ofReal K₂ * ∫⁻ z, D z ∂Complex.diskArea := by
      rw [lintegral_diskArea_polar hD_meas, ← mul_assoc,
        show ENNReal.ofReal K₂ * ENNReal.ofReal Real.pi⁻¹ =
          ENNReal.ofReal (4 * max 1 ((2 : ℝ) ^ (-q'))) by
          dsimp only [K₂]
          rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, mul_inv_cancel₀ Real.pi_pos.ne',
            mul_one],
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← setLIntegral_congr Ioo_ae_eq_Ico]
      have hsub_14 : ∫⁻ ρ in Set.Ioo (1 / 4 : ℝ) 1,
            ENNReal.ofReal (4 * max 1 ((2 : ℝ) ^ (-q'))) *
              (ENNReal.ofReal ρ * ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
                D ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) ≤
          ∫⁻ ρ in Set.Ioo (0 : ℝ) 1,
            ENNReal.ofReal (4 * max 1 ((2 : ℝ) ^ (-q'))) *
              (ENNReal.ofReal ρ * ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
                D ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) :=
        lintegral_mono_set (Set.Ioo_subset_Ioo_left (by norm_num : (0 : ℝ) ≤ 1 / 4))
      refine le_trans ?_ hsub_14
      refine setLIntegral_mono' measurableSet_Ioo fun ρ hρ ↦ ?_
      have hρ_pos : 0 < ρ := lt_of_lt_of_le (by norm_num) hρ.1.le
      have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ.2
      have h1ρ2 : 0 < 1 - ρ ^ 2 := by nlinarith [hρ_pos, hρ.2]
      have hpow_le : (1 - ρ) ^ q' ≤ 4 * max 1 ((2 : ℝ) ^ (-q')) * ρ * (1 - ρ ^ 2) ^ q' := by
        have h1_4ρ : 1 ≤ 4 * ρ := by linarith [hρ.1]
        have hq'_fac : (1 - ρ) ^ q' ≤ max 1 ((2 : ℝ) ^ (-q')) * (1 - ρ ^ 2) ^ q' := by
          rcases le_or_gt 0 q' with hq0 | hq0
          · exact (Real.rpow_le_rpow h1ρ.le (by nlinarith [hρ_pos, hρ.2] : 1 - ρ ≤ 1 - ρ ^ 2)
              hq0).trans (le_mul_of_one_le_left (Real.rpow_nonneg h1ρ2.le q') (le_max_left _ _))
          · calc (1 - ρ) ^ q' = (2 : ℝ) ^ (-q') * (2 * (1 - ρ)) ^ q' := by
                  rw [Real.mul_rpow zero_le_two h1ρ.le, ← mul_assoc, ← Real.rpow_add two_pos,
                    neg_add_cancel, Real.rpow_zero, one_mul]
              _ ≤ (2 : ℝ) ^ (-q') * (1 - ρ ^ 2) ^ q' :=
                  mul_le_mul_of_nonneg_left
                    (Real.rpow_le_rpow_of_nonpos h1ρ2 (by nlinarith [hρ.2]) hq0.le) (by positivity)
              _ ≤ max 1 ((2 : ℝ) ^ (-q')) * (1 - ρ ^ 2) ^ q' :=
                  mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
        calc (1 - ρ) ^ q' ≤ max 1 ((2 : ℝ) ^ (-q')) * (1 - ρ ^ 2) ^ q' := hq'_fac
          _ ≤ (4 * ρ) * (max 1 ((2 : ℝ) ^ (-q')) * (1 - ρ ^ 2) ^ q') :=
              le_mul_of_one_le_left (by positivity) h1_4ρ
          _ = 4 * max 1 ((2 : ℝ) ^ (-q')) * ρ * (1 - ρ ^ 2) ^ q' := by ring
      have hlhs_mul : ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), J θ ρ ≤
          ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
            ENNReal.ofReal (4 * max 1 ((2 : ℝ) ^ (-q')) * ρ) *
              D ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
        refine setLIntegral_mono' measurableSet_Ioc fun θ _ ↦ ?_
        dsimp only [J, D]
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hnorm_eq : ‖(ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = ρ := by
          rw [norm_mul, Complex.norm_of_nonneg hρ_pos.le, Complex.norm_exp_ofReal_mul_I, mul_one]
        rw [hnorm_eq]
        calc ‖deriv S ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p *
              ‖1 - star a * ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ (-2 * s) *
              (1 - ρ) ^ q'
            ≤ ‖deriv S ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p *
                ‖1 - star a * ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ (-2 * s) *
                (4 * max 1 ((2 : ℝ) ^ (-q')) * ρ * (1 - ρ ^ 2) ^ q') :=
              mul_le_mul_of_nonneg_left hpow_le (by positivity)
          _ = 4 * max 1 ((2 : ℝ) ^ (-q')) * ρ *
                (‖deriv S ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p *
                  (1 - ρ ^ 2) ^ q' *
                  ‖1 - star a * ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ (-2 * s)) := by
              ring
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ENNReal.ofReal_mul (by positivity), mul_assoc (ENNReal.ofReal _)] at hlhs_mul
      exact hlhs_mul
    have hinner : ∫⁻ ρ in Set.Ioo (0 : ℝ) (1 / 4), ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), J θ ρ ≤
        ENNReal.ofReal K₃ * ∫⁻ z, D z ∂Complex.diskArea := by
      let A : Set ℂ := {ζ : ℂ | 1 / 4 ≤ ‖ζ‖ ∧ ‖ζ‖ < 3 / 4}
      have hA_meas : MeasurableSet A :=
        (measurableSet_le measurable_const measurable_norm).inter
          (measurableSet_lt measurable_norm measurable_const)
      have hD_ann : ∫⁻ ζ in A, ENNReal.ofReal (‖deriv S ζ‖ ^ p) ∂Complex.diskArea ≤
          ENNReal.ofReal ((2 : ℝ) ^ (2 * s) * max 1 ((7 / 16 : ℝ) ^ (-q'))) *
            ∫⁻ z, D z ∂Complex.diskArea := by
        have hsub : ENNReal.ofReal ((2 : ℝ) ^ (2 * s) * max 1 ((7 / 16 : ℝ) ^ (-q'))) *
              ∫⁻ ζ in A, D ζ ∂Complex.diskArea ≤
            ENNReal.ofReal ((2 : ℝ) ^ (2 * s) * max 1 ((7 / 16 : ℝ) ^ (-q'))) *
              ∫⁻ z, D z ∂Complex.diskArea :=
          mul_le_mul_right (setLIntegral_le_lintegral A D) _
        refine le_trans ?_ hsub
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_mono' hA_meas fun ζ hζ ↦ ?_
        have hζ1 : ‖ζ‖ < 1 := hζ.2.trans (by norm_num)
        have h1ζ2_pos : 0 < 1 - ‖ζ‖ ^ 2 := by nlinarith [hζ1, norm_nonneg ζ]
        have h1ζ2_ge : (7 / 16 : ℝ) ≤ 1 - ‖ζ‖ ^ 2 := by
          have hsq : ‖ζ‖ ^ 2 ≤ (3 / 4 : ℝ) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg ζ) hζ.2.le 2
          linarith
        have hq'_bound : (1 : ℝ) ≤ max 1 ((7 / 16 : ℝ) ^ (-q')) * (1 - ‖ζ‖ ^ 2) ^ q' := by
          rcases le_or_gt 0 q' with hq0 | hq0
          · calc (1 : ℝ) = (7 / 16 : ℝ) ^ (-q') * (7 / 16 : ℝ) ^ q' := by
                  rw [← Real.rpow_add (by norm_num), neg_add_cancel, Real.rpow_zero]
              _ ≤ (7 / 16 : ℝ) ^ (-q') * (1 - ‖ζ‖ ^ 2) ^ q' :=
                  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by norm_num) h1ζ2_ge hq0)
                    (by positivity)
              _ ≤ max 1 ((7 / 16 : ℝ) ^ (-q')) * (1 - ‖ζ‖ ^ 2) ^ q' :=
                  mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
          · calc (1 : ℝ) ≤ (1 - ‖ζ‖ ^ 2) ^ q' :=
                  Real.one_le_rpow_of_pos_of_le_one_of_nonpos h1ζ2_pos
                    (by nlinarith [norm_nonneg ζ]) hq0.le
              _ ≤ max 1 ((7 / 16 : ℝ) ^ (-q')) * (1 - ‖ζ‖ ^ 2) ^ q' :=
                  le_mul_of_one_le_left (by positivity) (le_max_left _ _)
        have hd_le2 : ‖1 - star a * ζ‖ ≤ 2 :=
          (norm_sub_le 1 _).trans (by
            rw [norm_one, norm_mul, norm_star]
            nlinarith [ha1, hζ1, norm_nonneg a, norm_nonneg ζ])
        have hd_pos : 0 < ‖1 - star a * ζ‖ :=
          norm_pos_iff.mpr (Complex.one_sub_star_mul_ne_zero ha1 hζ1.le)
        have hd_bound : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * s) * ‖1 - star a * ζ‖ ^ (-2 * s) := by
          have h2eq : (1 : ℝ) = (2 : ℝ) ^ (2 * s) * (2 : ℝ) ^ (-(2 * s)) := by
            rw [← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero]
          have h2 : (2 : ℝ) ^ (-(2 * s)) ≤ ‖1 - star a * ζ‖ ^ (-2 * s) := by
            rw [show (-2 * s : ℝ) = -(2 * s) by ring]
            exact Real.rpow_le_rpow_of_nonpos hd_pos hd_le2 (by linarith)
          calc (1 : ℝ) = (2 : ℝ) ^ (2 * s) * (2 : ℝ) ^ (-(2 * s)) := h2eq
            _ ≤ (2 : ℝ) ^ (2 * s) * ‖1 - star a * ζ‖ ^ (-2 * s) :=
                mul_le_mul_of_nonneg_left h2 (by positivity)
        dsimp only [D]
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        calc ‖deriv S ζ‖ ^ p = ‖deriv S ζ‖ ^ p * 1 * 1 := by ring
          _ ≤ ‖deriv S ζ‖ ^ p * (max 1 ((7 / 16 : ℝ) ^ (-q')) * (1 - ‖ζ‖ ^ 2) ^ q') *
                ((2 : ℝ) ^ (2 * s) * ‖1 - star a * ζ‖ ^ (-2 * s)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hq'_bound (by positivity)) hd_bound zero_le_one
                (by positivity)
          _ = (2 : ℝ) ^ (2 * s) * max 1 ((7 / 16 : ℝ) ^ (-q')) *
                (‖deriv S ζ‖ ^ p * (1 - ‖ζ‖ ^ 2) ^ q' * ‖1 - star a * ζ‖ ^ (-2 * s)) := by ring
      have hderiv_diff : DifferentiableOn ℂ (deriv S) (ball (0 : ℂ) 1) :=
        (hS.differentiableOn.analyticOnNhd isOpen_ball).deriv.differentiableOn
      have hpt_J : ∀ ρ ∈ Set.Ioo (0 : ℝ) (1 / 4), ∀ θ ∈ Set.Ioc (0 : ℝ) (2 * Real.pi),
          J θ ρ ≤ ENNReal.ofReal ((4 : ℝ) ^ (2 * s) * max 1 ((3 / 4 : ℝ) ^ q') * (16 : ℝ) ^ p *
            ((2 : ℝ) ^ (2 * s) * max 1 ((7 / 16 : ℝ) ^ (-q')))) * ∫⁻ z, D z ∂Complex.diskArea :=
        fun ρ hρ θ _ ↦ by
          let z : ℂ := (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
          have hz_cb : z ∈ closedBall (0 : ℂ) (1 / 4) := by
            rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_of_nonneg hρ.1.le,
              Complex.norm_exp_ofReal_mul_I, mul_one]
            exact hρ.2.le
          have hz_norm : ‖z‖ < 1 / 4 := by
            rw [norm_mul, Complex.norm_of_nonneg hρ.1.le, Complex.norm_exp_ofReal_mul_I, mul_one]
            exact hρ.2
          have hd_ge : (1 / 4 : ℝ) ≤ ‖1 - star a * z‖ := by
            have h1 := norm_sub_norm_le (1 : ℂ) (star a * z)
            rw [norm_one, norm_mul, norm_star] at h1
            nlinarith [ha1, hz_norm, norm_nonneg a, norm_nonneg z]
          have hd_pow : ‖1 - star a * z‖ ^ (-2 * s) ≤ (4 : ℝ) ^ (2 * s) := by
            have h14 : (1 / 4 : ℝ) ^ (-2 * s) = (4 : ℝ) ^ (2 * s) := by
              rw [show (-2 * s : ℝ) = -(2 * s) by ring, one_div, Real.inv_rpow (by norm_num),
                Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), inv_inv]
            exact (Real.rpow_le_rpow_of_nonpos (by norm_num) hd_ge (by linarith)).trans_eq h14
          have h1ρ_le : (1 - ρ) ^ q' ≤ max 1 ((3 / 4 : ℝ) ^ q') := by
            rcases le_or_gt 0 q' with hq0 | hq0
            · exact (Real.rpow_le_one (sub_pos.mpr (hρ.2.trans (by norm_num))).le
                (by linarith [hρ.1]) hq0).trans (le_max_left _ _)
            · exact (Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith [hρ.2]) hq0.le).trans
                (le_max_right _ _)
          have hmax_pos : 0 ≤ max 1 ((3 / 4 : ℝ) ^ q') := zero_le_one.trans (le_max_left _ _)
          have hann := norm_rpow_le_annulus_diskArea hp hderiv_diff hz_cb
          dsimp only [J]
          calc ENNReal.ofReal (‖deriv S z‖ ^ p * ‖1 - star a * z‖ ^ (-2 * s) * (1 - ρ) ^ q')
              ≤ ENNReal.ofReal ((4 : ℝ) ^ (2 * s) * max 1 ((3 / 4 : ℝ) ^ q')) *
                  ENNReal.ofReal (‖deriv S z‖ ^ p) := by
                rw [← ENNReal.ofReal_mul (mul_nonneg (by positivity) hmax_pos)]
                refine ENNReal.ofReal_le_ofReal ?_
                calc ‖deriv S z‖ ^ p * ‖1 - star a * z‖ ^ (-2 * s) * (1 - ρ) ^ q'
                    ≤ ‖deriv S z‖ ^ p * (4 : ℝ) ^ (2 * s) * max 1 ((3 / 4 : ℝ) ^ q') :=
                      mul_le_mul (mul_le_mul_of_nonneg_left hd_pow (by positivity)) h1ρ_le
                        (Real.rpow_nonneg (sub_pos.mpr (hρ.2.trans (by norm_num))).le q')
                        (by positivity)
                  _ = (4 : ℝ) ^ (2 * s) * max 1 ((3 / 4 : ℝ) ^ q') * ‖deriv S z‖ ^ p := by ring
            _ ≤ ENNReal.ofReal ((4 : ℝ) ^ (2 * s) * max 1 ((3 / 4 : ℝ) ^ q')) *
                  (ENNReal.ofReal ((16 : ℝ) ^ p) *
                    ∫⁻ ζ in A, ENNReal.ofReal (‖deriv S ζ‖ ^ p) ∂Complex.diskArea) :=
                mul_le_mul_right hann _
            _ ≤ ENNReal.ofReal ((4 : ℝ) ^ (2 * s) * max 1 ((3 / 4 : ℝ) ^ q')) *
                  (ENNReal.ofReal ((16 : ℝ) ^ p) *
                    (ENNReal.ofReal ((2 : ℝ) ^ (2 * s) * max 1 ((7 / 16 : ℝ) ^ (-q'))) *
                      ∫⁻ z, D z ∂Complex.diskArea)) :=
                mul_le_mul_right (mul_le_mul_right hD_ann _) _
            _ = ENNReal.ofReal ((4 : ℝ) ^ (2 * s) * max 1 ((3 / 4 : ℝ) ^ q') * (16 : ℝ) ^ p *
                  ((2 : ℝ) ^ (2 * s) * max 1 ((7 / 16 : ℝ) ^ (-q')))) *
                  ∫⁻ z, D z ∂Complex.diskArea := by
                have h16pos : 0 ≤ (4 : ℝ) ^ (2 * s) * max 1 ((3 / 4 : ℝ) ^ q') * (16 : ℝ) ^ p :=
                  mul_nonneg (mul_nonneg (by positivity) hmax_pos) (by positivity)
                rw [← mul_assoc, ← mul_assoc,
                  ← ENNReal.ofReal_mul (mul_nonneg (by positivity) hmax_pos),
                  ← ENNReal.ofReal_mul h16pos]
      have hconst_int : ∀ ρ ∈ Set.Ioo (0 : ℝ) (1 / 4),
          ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), J θ ρ ≤
            ENNReal.ofReal (2 * Real.pi * ((4 : ℝ) ^ (2 * s) * max 1 ((3 / 4 : ℝ) ^ q') *
              (16 : ℝ) ^ p * ((2 : ℝ) ^ (2 * s) * max 1 ((7 / 16 : ℝ) ^ (-q'))))) *
              ∫⁻ z, D z ∂Complex.diskArea := fun ρ hρ ↦ by
        refine (setLIntegral_mono' measurableSet_Ioc fun θ hθ ↦ hpt_J ρ hρ θ hθ).trans_eq ?_
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero,
          mul_comm (ENNReal.ofReal _ * ∫⁻ z, D z ∂Complex.diskArea), ← mul_assoc,
          ← ENNReal.ofReal_mul Real.two_pi_pos.le]
      refine (setLIntegral_mono' measurableSet_Ioo hconst_int).trans_eq ?_
      rw [setLIntegral_const, Real.volume_Ioo, sub_zero,
        mul_comm (ENNReal.ofReal _ * ∫⁻ z, D z ∂Complex.diskArea), ← mul_assoc,
        ← ENNReal.ofReal_mul (by norm_num)]
      dsimp only [K₃]; congr 2; ring
    rw [hswap_J]
    refine hunion.trans ((add_le_add houter hinner).trans_eq ?_)
    rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have hchain : ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
        ∫⁻ r in Set.Ioo (0 : ℝ) 1, L₀ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ≤
      ENNReal.ofReal K₁ * ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
        ∫⁻ ρ in Set.Ioo (0 : ℝ) 1, J θ ρ := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact setLIntegral_mono_ae' measurableSet_Ioc
      ((ae_restrict_iff' measurableSet_Ioc).mp hhardy_θ)
  calc ENNReal.ofReal Real.pi⁻¹ * ∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal r *
          ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
            L₀ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
      ≤ ENNReal.ofReal Real.pi⁻¹ * ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
          ∫⁻ r in Set.Ioo (0 : ℝ) 1,
            L₀ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :=
        mul_le_mul_right hswap_lhs _
    _ ≤ ENNReal.ofReal Real.pi⁻¹ * (ENNReal.ofReal K₁ *
          ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ∫⁻ ρ in Set.Ioo (0 : ℝ) 1, J θ ρ) :=
        mul_le_mul_right hchain _
    _ ≤ ENNReal.ofReal Real.pi⁻¹ * (ENNReal.ofReal K₁ *
          (ENNReal.ofReal (K₂ + K₃) * ∫⁻ z, D z ∂Complex.diskArea)) :=
        mul_le_mul_right (mul_le_mul_right hsplit_J _) _
    _ = ENNReal.ofReal C * ∫⁻ z, D z ∂Complex.diskArea := by
        rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_pos.le),
          ← ENNReal.ofReal_mul (by positivity)]

/-- **Two-sided comparability at $p^* = 0$**: for $1 \le p$, $-2 < q$, $0 \le s$, $0 < q + s + 1$,
and $q + s + 1 < p$, there exists $C > 0$ such that
`innerDerivIntegral p q s 0 f S a ≤ innerDefectIntegral p q s 0 f S a` and
`innerDefectIntegral p q s 0 f S a ≤ ENNReal.ofReal C * innerDerivIntegral p q s 0 f S a`
for every $f : \mathbb{C} \to \mathbb{C}$, inner function $S$ on $\mathbb{D}$, and
$a \in \mathbb{D}$. -/
theorem innerDefectIntegral_comparable_zero {p q s : ℝ}
    (hp : 1 ≤ p) (hq : -2 < q) (hs : 0 ≤ s) (hqs_pos : 0 < q + s + 1) (hqs_lt : q + s + 1 < p) :
    ∃ C > 0, ∀ (f : ℂ → ℂ) {S : ℂ → ℂ}, Complex.IsDiskInnerFunction S →
      ∀ {a : ℂ}, a ∈ ball (0 : ℂ) 1 →
        innerDerivIntegral p q s 0 f S a ≤ innerDefectIntegral p q s 0 f S a ∧
          innerDefectIntegral p q s 0 f S a ≤
            ENNReal.ofReal C * innerDerivIntegral p q s 0 f S a := by
  obtain ⟨C, hC, hup⟩ := innerDefectIntegral_le_mul_innerDerivIntegral_zero hp hq hs hqs_pos hqs_lt
  exact ⟨C, hC, fun f {S} hS {a} ha ↦
    ⟨innerDerivIntegral_le_innerDefectIntegral (by linarith) q s 0 f hS ha, hup f hS ha⟩⟩

end LemmaDComparability

end

end Papers.arxiv_2208_03706
