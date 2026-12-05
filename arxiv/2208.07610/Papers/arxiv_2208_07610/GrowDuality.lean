module

/- Source paper attribution (adapted work):
Muriel Felipe Pérez-Ortiz, Tyron Lardy, Rianne de Heide, Peter D. Grünwald,
"E-statistics, group invariance and anytime valid testing",
arXiv:2208.07610 (https://arxiv.org/abs/2208.07610, DOI: https://doi.org/10.1214/24-aos2394).
Copyright © 2022–2024 the authors. Licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/,
legalcode: https://creativecommons.org/licenses/by/4.0/legalcode).
Provided without warranty (CC BY 4.0 Section 5). Adapted as an AI-generated Lean 4 formalization;
no endorsement by the authors is implied. -/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.MeasureTheory.Measure.Count
public import Papers.arxiv_2208_07610.EStatistics

import Mathlib.Analysis.PSeries
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference
import TauCeti.InformationTheory.KullbackLeibler.Convex

/-!
# Strong KL–GROW Duality, Counterexample, and Group-Invariant Witnesses

Building on `Papers.«arxiv-2208.07610».EStatistics`, this module proves strong KL–GROW minimax
duality (`ghk_theo1` with a `σ`-finite dominating measure, `ghk_theo1_rnDeriv` via direct
Radon–Nikodym derivatives, and the simple-after-reduction specialization
`ghk_theo1_simple_marginal`) via first-order convex perturbations and Fatou's lemma, together with
a sharpness counterexample on `ℕ` (`ghk_theo1_missing_klDiv_finiteness_counterexample`) and a
composite group-invariant GROW/REGROW witness on `G × G` for `G = Multiplicative (ZMod 2)`
(`exists_nontrivial_grow_and_relGrow_witness`).

## Main declarations

- `Papers.«arxiv-2208.07610».ghk_theo1`, `Papers.«arxiv-2208.07610».ghk_theo1_rnDeriv`,
  `Papers.«arxiv-2208.07610».ghk_theo1_simple_marginal`.
- `Papers.«arxiv-2208.07610».ghk_theo1_missing_klDiv_finiteness_counterexample`.
- `Papers.«arxiv-2208.07610».exists_nontrivial_grow_and_relGrow_witness`.

## Source correspondence

From `HaarPaper.tex` (`arXiv:2208.07610`):

- `\label{theo:ghk_theo1}`, `\label{eq:whattominimize}`, `\label{eq:whattominimizeb}`,
  `\label{eq:duality_kl_grow}`: `ghk_theo1`, `ghk_theo1_rnDeriv`, `ghk_theo1_simple_marginal`,
  `ghk_theo1_missing_klDiv_finiteness_counterexample`.
- Non-vacuity witness for `\label{theo:ghk_theo1}` and `\label{prop:relgrow_is_grow}`:
  `exists_nontrivial_grow_and_relGrow_witness`.

## Formalization notes

- In `\label{theo:ghk_theo1}` (`arXiv:2208.07610`), the composite-after-reduction statement omits
  the componentwise finiteness condition
  `∀ θ₁, klDiv ((κ₁ θ₁).map V) ((mixtureMeasure κ₀ π₀*).map V) ≠ ⊤` (present in Section 4.3 of
  Grünwald, de Heide, and Koolen). Without this hypothesis, an alternative component `Q₁ ≪ P*`
  with `klDiv Q₁ P* = ⊤` (on `ℕ`: `P₀(n) = 2^{-(n+1)}`, `Q₀ = δ₀`, `Q₁(n) ∝ n⁻²` for `n ≥ 1`)
  forces every mixture placing positive mass on `Q₁` to have infinite KL against `P₀`, so `π₁* = δ₀`
  uniquely achieves the finite minimum `log 2` while `q* / p* = 2 · 1_{n=0}` vanishes `Q₁`-a.e. and
  fails to be GROW (`ghk_theo1_missing_klDiv_finiteness_counterexample`). Both `ghk_theo1` and
  `ghk_theo1_rnDeriv` include this condition explicitly; in `ghk_theo1_simple_marginal` it follows
  automatically from `klDiv Q_V P_V ≠ ⊤`.
-/

@[expose] public section
noncomputable section

open Filter Function Set MeasureTheory InformationTheory ProbabilityTheory
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2208_07610

private lemma isProbabilityMeasure_convex_comb {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {ε : ℝ≥0} (hε : ε ≤ 1) :
    IsProbabilityMeasure ((1 - ε) • μ + ε • ν) := ⟨by
  simp only [add_apply, smul_apply, measure_univ, ENNReal.smul_def, smul_eq_mul, mul_one]
  rw [← ENNReal.coe_add, tsub_add_cancel_of_le hε, ENNReal.coe_one]⟩
private abbrev pertStep (n : ℕ) : ℝ≥0 := ((n : ℝ≥0) + 2)⁻¹
private lemma pertStep_pos (n : ℕ) : (0 : ℝ≥0) < pertStep n := inv_pos.2 (by positivity)
private lemma pertStep_le_half (n : ℕ) : pertStep n ≤ 2⁻¹ := inv_anti₀ (by norm_num) (by simp)
private lemma pertStep_lt_one (n : ℕ) : pertStep n < 1 :=
  lt_of_le_of_lt (pertStep_le_half n) (by norm_num)
private lemma tendsto_pertStep_nhdsWithin :
    Tendsto (fun n : ℕ ↦ (pertStep n : ℝ)) atTop (nhdsWithin 0 {0}ᶜ) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, Eventually.of_forall fun n ↦ (NNReal.coe_pos.2 (pertStep_pos n)).ne'⟩
  rw [show (fun n : ℕ ↦ (pertStep n : ℝ)) = fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹ by ext n; simp [pertStep]]
  exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
private lemma map_mixtureMeasure_eq_of_forall {Θ Ω 𝒱 : Type*} [MeasurableSpace Θ]
    [MeasurableSpace Ω] [MeasurableSpace 𝒱] {κ : Kernel Θ Ω} {V : Ω → 𝒱} (hV : Measurable V)
    {ν : Measure 𝒱} (h : ∀ θ, (κ θ).map V = ν) (π : Measure Θ) [IsProbabilityMeasure π] :
    (mixtureMeasure κ π).map V = ν := by
  ext s hs; rw [mixtureMeasure_map κ π hV, mixtureMeasure_apply _ _ hs]
  have hc : ∀ θ, (κ.map V) θ s = ν s := fun θ ↦ by rw [Kernel.map_apply _ hV, h θ]
  simp [hc]
private lemma toReal_rnDeriv_convex_comb {α : Type*} [MeasurableSpace α]
    (μ ν ρ : Measure α) [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite ρ] {ε : ℝ≥0} (hε : ε ≤ 1) :
    (fun x ↦ (((1 - ε) • μ + ε • ν).rnDeriv ρ x).toReal) =ᵐ[ρ]
      fun x ↦ (1 - (ε : ℝ)) * (μ.rnDeriv ρ x).toReal + (ε : ℝ) * (ν.rnDeriv ρ x).toReal := by
  filter_upwards [Measure.rnDeriv_add' ((1 - ε) • μ) (ε • ν) ρ,
    Measure.rnDeriv_smul_left' μ ρ (1 - ε), Measure.rnDeriv_smul_left' ν ρ ε,
    Measure.rnDeriv_lt_top μ ρ, Measure.rnDeriv_lt_top ν ρ] with x hadd hs1 hs2 hlt1 hlt2
  simp only [Pi.add_apply, Pi.smul_apply, ENNReal.smul_def, smul_eq_mul] at hadd hs1 hs2
  simp only [Measure.coe_nnreal_smul] at hadd hs1 hs2
  rw [hadd, hs1, hs2, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top hlt1.ne)
    (ENNReal.mul_ne_top ENNReal.coe_ne_top hlt2.ne), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.coe_toReal, ENNReal.coe_toReal, NNReal.coe_sub hε, NNReal.coe_one]

section GHKTheorem1
variable {Θ₀ Θ₁ Ω 𝒱 : Type*}
  [MeasurableSpace Θ₀] [MeasurableSpace Θ₁] [MeasurableSpace Ω] [MeasurableSpace 𝒱]

private lemma lintegral_rnDeriv_le_one_of_klDiv_right_min
    {Ps Qs P₀ : Measure 𝒱} [IsProbabilityMeasure Ps] [IsProbabilityMeasure Qs]
    [IsProbabilityMeasure P₀] (hfin : klDiv Qs Ps ≠ ⊤)
    (hmin : ∀ ε : ℝ≥0, ε < 1 → klDiv Qs Ps ≤ klDiv Qs ((1 - ε) • Ps + ε • P₀)) :
    ∫⁻ v, P₀.rnDeriv Ps v ∂Qs ≤ 1 := by
  obtain ⟨hQP, hllr_int⟩ := klDiv_ne_top_iff.1 hfin
  set r₀ : 𝒱 → ℝ := fun v ↦ (P₀.rnDeriv Ps v).toReal
  have hr₀_meas : Measurable r₀ := (Measure.measurable_rnDeriv P₀ Ps).ennreal_toReal
  have hr₀_nn : ∀ v, 0 ≤ r₀ v := fun _ ↦ ENNReal.toReal_nonneg
  have hstep : ∀ ε : ℝ≥0, 0 < ε → ε ≤ 2⁻¹ →
      Integrable (fun v ↦ Real.log ((1 - (ε : ℝ)) + (ε : ℝ) * r₀ v)) Qs ∧
        ∫ v, Real.log ((1 - (ε : ℝ)) + (ε : ℝ) * r₀ v) ∂Qs ≤ 0 := fun ε _ hε_half ↦ by
    have hε_lt : ε < 1 := lt_of_le_of_lt hε_half (by norm_num)
    have h1m_pos : (0 : ℝ≥0) < 1 - ε := tsub_pos_of_lt hε_lt
    have h1m_rpos : (0 : ℝ) < 1 - (ε : ℝ) := sub_pos.2 (NNReal.coe_lt_coe.2 hε_lt)
    set Pε : Measure 𝒱 := (1 - ε) • Ps + ε • P₀
    have := isProbabilityMeasure_convex_comb (μ := Ps) (ν := P₀) hε_lt.le
    have hQPε : Qs ≪ Pε := hQP.trans <|
      (Measure.absolutelyContinuous_smul (by exact_mod_cast h1m_pos.ne')).trans
        (Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl))
    have hdens : (fun v ↦ (Pε.rnDeriv Ps v).toReal) =ᵐ[Ps]
        fun v ↦ (1 - (ε : ℝ)) + (ε : ℝ) * r₀ v := by
      filter_upwards [toReal_rnDeriv_convex_comb Ps P₀ Ps hε_lt.le,
        Measure.rnDeriv_self Ps] with v hv hself; simp [Pε, hv, hself, r₀]
    have hllr_eq : llr Qs Pε =ᵐ[Qs]
        fun v ↦ llr Qs Ps v - Real.log ((1 - (ε : ℝ)) + (ε : ℝ) * r₀ v) := by
      filter_upwards [TauCeti.llr_add_llr hQPε hQP, hdens.filter_mono hQP.ae_le] with v hadd hv
      rw [Pi.add_apply, congrFun (llr_def Pε Ps) v, hv] at hadd; linarith
    have hllr_Pε_int : Integrable (llr Qs Pε) Qs := by
      have hpos_int : Integrable (fun v ↦ max (llr Qs Pε v) 0) Qs := by
        refine ((hllr_int.sub (integrable_const (Real.log (1 - (ε : ℝ))))).pos_part).mono'
          ((measurable_llr Qs Pε).max measurable_const).aestronglyMeasurable ?_
        filter_upwards [hllr_eq] with v hv
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]; simp only [Pi.sub_apply]
        have hle_log := Real.log_le_log h1m_rpos (show 1 - (ε : ℝ) ≤ (1 - (ε : ℝ)) + (ε : ℝ) * r₀ v
          by linarith [mul_nonneg ε.coe_nonneg (hr₀_nn v)])
        exact max_le_max_right 0 (by linarith)
      have hneg_int : Integrable (fun v ↦ max (-llr Qs Pε v) 0) Qs := by
        rw [← integrable_toReal_rnDeriv_mul_iff hQPε]
        refine (integrable_const (1 : ℝ)).mono'
          (((Measure.measurable_rnDeriv Qs Pε).ennreal_toReal.mul
            ((measurable_llr Qs Pε).neg.max measurable_const)).aestronglyMeasurable) ?_
        filter_upwards [Measure.rnDeriv_lt_top Qs Pε] with v _; set x := (Qs.rnDeriv Pε v).toReal
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg (le_max_right _ _))]
        rcases ENNReal.toReal_nonneg (a := Qs.rnDeriv Pε v).eq_or_lt with hx0 | hx_pos
        · simp [← hx0]
        · rcases le_total (-Real.log x) 0 with hle | hle
          · simp [llr_def, x, max_eq_right hle]
          · rw [llr_def, max_eq_left hle]
            have hkl := klFun_nonneg (x := x) ENNReal.toReal_nonneg
            rw [klFun_apply] at hkl; linarith [hx_pos]
      exact (hpos_int.sub hneg_int).congr (ae_of_all _ fun v ↦ by
        rcases le_total (llr Qs Pε v) 0 with h | h <;> simp [h])
    have hlog_int : Integrable (fun v ↦ Real.log ((1 - (ε : ℝ)) + (ε : ℝ) * r₀ v)) Qs :=
      (hllr_int.sub hllr_Pε_int).congr
        (hllr_eq.mono fun _ hv ↦ by simp only [Pi.sub_apply]; linarith)
    have hkl_le := ENNReal.toReal_mono (klDiv_ne_top hQPε hllr_Pε_int) (hmin ε hε_lt)
    rw [toReal_klDiv_of_measure_eq hQP (by simp), toReal_klDiv_of_measure_eq hQPε (by simp),
      integral_congr_ae hllr_eq, integral_sub hllr_int hlog_int] at hkl_le
    exact ⟨hlog_int, by linarith⟩
  let g : ℕ → 𝒱 → ℝ := fun n v ↦
    Real.log ((1 - (pertStep n : ℝ)) + (pertStep n : ℝ) * r₀ v) / (pertStep n : ℝ) + 2
  have hg_nn : ∀ n v, 0 ≤ g n v := fun n v ↦ by
    dsimp only [g]; have he : (0 : ℝ) < (pertStep n : ℝ) := pertStep_pos n
    have he_half : (pertStep n : ℝ) ≤ 1 / 2 := by
      simpa using NNReal.coe_le_coe.2 (pertStep_le_half n)
    have h1m_pos : 0 < 1 - (pertStep n : ℝ) := by linarith
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.2 h1m_pos); rw [Real.log_inv] at h1
    have h2 : (1 - (pertStep n : ℝ))⁻¹ - 1 ≤ 2 * (pertStep n : ℝ) := by
      rw [inv_eq_one_div, div_sub_one h1m_pos.ne', div_le_iff₀ h1m_pos]; nlinarith
    have h3 := Real.log_le_log h1m_pos (show 1 - (pertStep n : ℝ) ≤
      (1 - (pertStep n : ℝ)) + (pertStep n : ℝ) * r₀ v by linarith [mul_nonneg he.le (hr₀_nn v)])
    have hdiv := div_le_div_of_nonneg_right (show -2 * (pertStep n : ℝ) ≤
      Real.log ((1 - (pertStep n : ℝ)) + (pertStep n : ℝ) * r₀ v) by linarith) he.le
    rw [mul_div_cancel_right₀ _ he.ne'] at hdiv; linarith
  have hg_lim : ∀ v, Tendsto (fun n ↦ ENNReal.ofReal (g n v)) atTop
      (nhds (ENNReal.ofReal (r₀ v + 1))) := fun v ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t * (r₀ v - 1)) (r₀ v - 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (r₀ v - 1)).const_add 1
    have hderiv : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t * (r₀ v - 1))) (r₀ v - 1) 0 := by
      simpa using h1.log (by norm_num)
    have hslope := (hasDerivAt_iff_tendsto_slope.1 hderiv).comp tendsto_pertStep_nhdsWithin
    dsimp only [Function.comp_def] at hslope
    have hg_eq : (fun n : ℕ ↦ g n v) = fun n : ℕ ↦
        slope (fun t : ℝ ↦ Real.log (1 + t * (r₀ v - 1))) 0 (pertStep n : ℝ) + 2 := by
      ext n; simp only [g, slope_def_field, zero_mul, add_zero, Real.log_one, sub_zero]
      congr 1; congr 1; congr 1; ring
    have hlim_real : Tendsto (fun n ↦ g n v) atTop (nhds (r₀ v - 1 + 2)) := by
      rw [hg_eq]; exact hslope.add tendsto_const_nhds
    rw [show r₀ v - 1 + 2 = r₀ v + 1 by ring] at hlim_real
    exact (ENNReal.continuous_ofReal.tendsto _).comp hlim_real
  have hlint_le : ∀ n, ∫⁻ v, ENNReal.ofReal (g n v) ∂Qs ≤ 2 := fun n ↦ by
    obtain ⟨hlog_int, hle⟩ := hstep (pertStep n) (pertStep_pos n) (pertStep_le_half n)
    have he : (0 : ℝ) < (pertStep n : ℝ) := pertStep_pos n
    have hg_int : Integrable (g n) Qs := (hlog_int.div_const _).add (integrable_const 2)
    rw [← ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ (hg_nn n)),
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    refine ENNReal.ofReal_le_ofReal ?_; dsimp only [g]
    rw [integral_add (hlog_int.div_const _) (integrable_const 2), integral_div, integral_const]
    simp only [probReal_univ, smul_eq_mul, one_mul]
    linarith [div_nonpos_of_nonpos_of_nonneg hle he.le]
  have hg_meas : ∀ n, Measurable (fun v ↦ ENNReal.ofReal (g n v)) := fun n ↦
    ((((hr₀_meas.const_mul (pertStep n : ℝ)).const_add (1 - (pertStep n : ℝ))).log.div_const
      (pertStep n : ℝ)).add_const 2).ennreal_ofReal
  have hfatou : ∫⁻ v, liminf (fun n ↦ ENNReal.ofReal (g n v)) atTop ∂Qs ≤
      liminf (fun n ↦ ∫⁻ v, ENNReal.ofReal (g n v) ∂Qs) atTop := lintegral_liminf_le hg_meas
  rw [show (fun v ↦ liminf (fun n ↦ ENNReal.ofReal (g n v)) atTop) =
      fun v ↦ ENNReal.ofReal (r₀ v + 1) by ext v; exact (hg_lim v).liminf_eq] at hfatou
  have hsplit : (fun v ↦ ENNReal.ofReal (r₀ v + 1)) = fun v ↦ ENNReal.ofReal (r₀ v) + 1 := by
    ext v; rw [ENNReal.ofReal_add (hr₀_nn v) zero_le_one, ENNReal.ofReal_one]
  rw [hsplit, lintegral_add_right _ measurable_const, lintegral_const, measure_univ,
    one_mul] at hfatou
  have h1 : ∫⁻ v, ENNReal.ofReal (r₀ v) ∂Qs ≤ 1 :=
    (ENNReal.add_le_add_iff_right ENNReal.one_ne_top).1
      ((hfatou.trans (liminf_le_of_frequently_le' (Frequently.of_forall hlint_le))).trans
        (by norm_num))
  rwa [lintegral_congr_ae (((Measure.rnDeriv_lt_top P₀ Ps).filter_mono hQP.ae_le).mono
    fun v hv ↦ (ENNReal.ofReal_toReal hv.ne).symm)]

private lemma ae_pos_and_integral_log_ge_of_klDiv_left_min
    {Ps Qs Q₁ : Measure 𝒱} [IsProbabilityMeasure Ps] [IsProbabilityMeasure Qs]
    [IsProbabilityMeasure Q₁] (hfin : klDiv Qs Ps ≠ ⊤) (hfin₁ : klDiv Q₁ Ps ≠ ⊤)
    (hmin : ∀ ε : ℝ≥0, ε ≤ 1 → klDiv Qs Ps ≤ klDiv ((1 - ε) • Qs + ε • Q₁) Ps) :
    (∀ᵐ v ∂Q₁, 0 < (Qs.rnDeriv Ps v).toReal) ∧
      Integrable (fun v ↦ Real.log (Qs.rnDeriv Ps v).toReal) Q₁ ∧
      (klDiv Qs Ps).toReal ≤ ∫ v, Real.log (Qs.rnDeriv Ps v).toReal ∂Q₁ := by
  obtain ⟨hQP, hllr⟩ := klDiv_ne_top_iff.1 hfin; obtain ⟨hQ₁P, hllr₁⟩ := klDiv_ne_top_iff.1 hfin₁
  have hkl_int := (integrable_klFun_rnDeriv_iff hQP).2 hllr
  have hkl₁_int := (integrable_klFun_rnDeriv_iff hQ₁P).2 hllr₁
  set qs : 𝒱 → ℝ := fun v ↦ (Qs.rnDeriv Ps v).toReal
  set q₁ : 𝒱 → ℝ := fun v ↦ (Q₁.rnDeriv Ps v).toReal
  have hqs_meas : Measurable qs := (Measure.measurable_rnDeriv Qs Ps).ennreal_toReal
  have hq₁_meas : Measurable q₁ := (Measure.measurable_rnDeriv Q₁ Ps).ennreal_toReal
  let Δ₁ : 𝒱 → ℝ := fun v ↦ klFun (q₁ v) - klFun (qs v)
  let Δ : ℕ → 𝒱 → ℝ := fun n v ↦
    (klFun ((1 - (pertStep n : ℝ)) * qs v + (pertStep n : ℝ) * q₁ v) - klFun (qs v)) /
      (pertStep n : ℝ)
  let h : ℕ → 𝒱 → ℝ := fun n v ↦ Δ₁ v - Δ n v
  have hh_nn : ∀ n v, 0 ≤ h n v := fun n v ↦ by
    dsimp only [h, Δ₁, Δ]; have he : (0 : ℝ) < (pertStep n : ℝ) := pertStep_pos n
    have h1m : 0 ≤ 1 - (pertStep n : ℝ) := sub_nonneg.2 (NNReal.coe_le_coe.2 (pertStep_lt_one n).le)
    have hcvx := convexOn_klFun.2 (ENNReal.toReal_nonneg (a := Qs.rnDeriv Ps v))
      (ENNReal.toReal_nonneg (a := Q₁.rnDeriv Ps v)) h1m he.le (by ring)
    simp only [smul_eq_mul] at hcvx
    have hdiv : (klFun ((1 - (pertStep n : ℝ)) * qs v + (pertStep n : ℝ) * q₁ v) - klFun (qs v)) /
        (pertStep n : ℝ) ≤ klFun (q₁ v) - klFun (qs v) := by rw [div_le_iff₀ he]; linarith
    linarith
  have hh_meas : ∀ n, Measurable (h n) := fun n ↦
    ((measurable_klFun.comp hq₁_meas).sub (measurable_klFun.comp hqs_meas)).sub
      (((measurable_klFun.comp ((measurable_const.mul hqs_meas).add
        (measurable_const.mul hq₁_meas))).sub (measurable_klFun.comp hqs_meas)).div_const _)
  have hΔ₁_int : Integrable Δ₁ Ps := hkl₁_int.sub hkl_int
  have hΔ₁_nn : 0 ≤ ∫ v, Δ₁ v ∂Ps := by
    rw [integral_sub hkl₁_int hkl_int, ← toReal_klDiv_eq_integral_klFun hQ₁P,
      ← toReal_klDiv_eq_integral_klFun hQP, sub_nonneg]
    have hle := hmin 1 le_rfl; simp only [tsub_self, zero_smul, zero_add, one_smul] at hle
    exact ENNReal.toReal_mono hfin₁ hle
  have hlint_le : ∀ n, ∫⁻ v, ENNReal.ofReal (h n v) ∂Ps ≤ ENNReal.ofReal (∫ v, Δ₁ v ∂Ps) := by
    intro n; set ε := pertStep n; have hε_le : ε ≤ 1 := (pertStep_lt_one n).le
    set Qε : Measure 𝒱 := (1 - ε) • Qs + ε • Q₁
    have hQε_fin : klDiv Qε Ps ≠ ⊤ := ne_top_of_le_ne_top
      (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top hfin,
        ENNReal.mul_ne_top ENNReal.coe_ne_top hfin₁⟩)
      (TauCeti.klDiv_smul_add_smul_le (tsub_add_cancel_of_le hε_le))
    obtain ⟨hQεP, hllrε⟩ := klDiv_ne_top_iff.1 hQε_fin
    have hklε_int := (integrable_klFun_rnDeriv_iff hQεP).2 hllrε
    have hdens_ε : (fun v ↦ klFun (Qε.rnDeriv Ps v).toReal) =ᵐ[Ps]
        fun v ↦ klFun ((1 - (ε : ℝ)) * qs v + (ε : ℝ) * q₁ v) :=
      (toReal_rnDeriv_convex_comb Qs Q₁ Ps hε_le).mono fun v hv ↦ by simp [Qε, hv, qs, q₁]
    have hΔ_int : Integrable (Δ n) Ps := ((hklε_int.congr hdens_ε).sub hkl_int).div_const (ε : ℝ)
    have hΔ_nn : 0 ≤ ∫ v, Δ n v ∂Ps := by
      dsimp only [Δ]; rw [integral_div, integral_sub (hklε_int.congr hdens_ε) hkl_int,
        ← integral_congr_ae hdens_ε, ← toReal_klDiv_eq_integral_klFun hQεP,
        ← toReal_klDiv_eq_integral_klFun hQP]
      exact div_nonneg (sub_nonneg.2 (ENNReal.toReal_mono hQε_fin (hmin ε hε_le)))
        (NNReal.coe_pos.2 (pertStep_pos n)).le
    change ∫⁻ v, ENNReal.ofReal ((Δ₁ - Δ n) v) ∂Ps ≤ _
    rw [← ofReal_integral_eq_lintegral_ofReal (hΔ₁_int.sub hΔ_int) (ae_of_all _ (hh_nn n))]
    refine ENNReal.ofReal_le_ofReal ?_
    change ∫ v, (Δ₁ v - Δ n v) ∂Ps ≤ _; rw [integral_sub hΔ₁_int hΔ_int]; linarith
  have hfatou : ∫⁻ v, liminf (fun n ↦ ENNReal.ofReal (h n v)) atTop ∂Ps ≤
      ENNReal.ofReal (∫ v, Δ₁ v ∂Ps) :=
    (lintegral_liminf_le (μ := Ps) fun n ↦ ENNReal.measurable_ofReal.comp (hh_meas n)).trans
      (liminf_le_of_frequently_le' (Frequently.of_forall hlint_le))
  have hlim_lt_top : ∀ᵐ v ∂Ps, liminf (fun n ↦ ENNReal.ofReal (h n v)) atTop < ⊤ :=
    ae_lt_top (Measurable.liminf fun n ↦ ENNReal.measurable_ofReal.comp (hh_meas n))
      (hfatou.trans_lt ENNReal.ofReal_lt_top).ne
  have hbad_zero : ∀ᵐ v ∂Ps, qs v = 0 → q₁ v = 0 := by
    filter_upwards [hlim_lt_top] with v hv hq0
    rcases (ENNReal.toReal_nonneg (a := Q₁.rnDeriv Ps v)).eq_or_lt with h0 | hq1
    · exact h0.symm
    · exfalso
      have heq : (fun n ↦ Δ n v) = fun n ↦ q₁ v * Real.log ((pertStep n : ℝ) * q₁ v) - q₁ v := by
        ext n; have he : (0 : ℝ) < (pertStep n : ℝ) := pertStep_pos n
        dsimp only [Δ]; rw [hq0, mul_zero, zero_add, klFun_zero, klFun_apply]; field_simp [he.ne']
        ring
      have ht0 : Tendsto (fun n : ℕ ↦ (pertStep n : ℝ) * q₁ v) atTop (nhdsWithin 0 (Ioi 0)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Eventually.of_forall fun n ↦ mul_pos (NNReal.coe_pos.2 (pertStep_pos n)) hq1⟩
        simpa only [zero_mul] using
          (tendsto_nhdsWithin_iff.1 tendsto_pertStep_nhdsWithin).1.mul_const (q₁ v)
      have hΔ_bot : Tendsto (fun n ↦ Δ n v) atTop atBot := by
        rw [heq]; exact (Tendsto.const_mul_atBot hq1
          (Real.tendsto_log_nhdsGT_zero.comp ht0)).atBot_add tendsto_const_nhds
      have hh_top : Tendsto (fun n ↦ ENNReal.ofReal (h n v)) atTop (nhds ⊤) :=
        ENNReal.tendsto_ofReal_atTop.comp <| by
          rw [show (fun n ↦ h n v) = fun n ↦ Δ₁ v + (-Δ n v) by ext n; simp [h, sub_eq_add_neg]]
          exact tendsto_const_nhds.add_atTop (tendsto_neg_atBot_atTop.comp hΔ_bot)
      exact hv.ne hh_top.liminf_eq
  have hpos_Q₁ : ∀ᵐ v ∂Q₁, 0 < qs v := by
    rw [← Measure.withDensity_rnDeriv_eq Q₁ Ps hQ₁P,
      ae_withDensity_iff (Measure.measurable_rnDeriv Q₁ Ps)]
    filter_upwards [hbad_zero, Measure.rnDeriv_lt_top Q₁ Ps] with v hv hlt hne
    rcases (ENNReal.toReal_nonneg (a := Qs.rnDeriv Ps v)).eq_or_lt with h0 | hpos
    · exact absurd ((ENNReal.toReal_eq_zero_iff _).1 (hv h0.symm) |>.resolve_right hlt.ne) hne
    · exact hpos
  let rem : 𝒱 → ℝ := fun v ↦ Δ₁ v - (q₁ v - qs v) * Real.log (qs v)
  have hlim_ae : (fun v ↦ liminf (fun n ↦ ENNReal.ofReal (h n v)) atTop) =ᵐ[Ps]
      fun v ↦ ENNReal.ofReal (rem v) := by
    filter_upwards [hbad_zero] with v hv
    rcases (ENNReal.toReal_nonneg (a := Qs.rnDeriv Ps v)).eq_or_lt with h0 | hpos
    · have hq0 : qs v = 0 := h0.symm; have hq1 : q₁ v = 0 := hv hq0
      rw [show (fun n ↦ ENNReal.ofReal (h n v)) = fun _ ↦ ENNReal.ofReal (Δ₁ v) by
        ext n; simp [h, Δ, hq0, hq1], liminf_const]; simp [rem, hq0, hq1]
    · have h1 : HasDerivAt (fun t : ℝ ↦ qs v + t * (q₁ v - qs v)) (q₁ v - qs v) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (q₁ v - qs v)).const_add (qs v)
      have hkl : HasDerivAt klFun (Real.log (qs v)) (qs v + (0 : ℝ) * (q₁ v - qs v)) := by
        simpa using hasDerivAt_klFun (show qs v ≠ 0 from hpos.ne')
      have hderiv : HasDerivAt (fun t : ℝ ↦ klFun (qs v + t * (q₁ v - qs v)))
          ((q₁ v - qs v) * Real.log (qs v)) 0 := by
        simpa only [Function.comp_def, mul_comm] using hkl.comp (0 : ℝ) h1
      have hslope := (hasDerivAt_iff_tendsto_slope.1 hderiv).comp tendsto_pertStep_nhdsWithin
      dsimp only [Function.comp_def] at hslope
      have hh_eq : (fun n : ℕ ↦ h n v) = fun n : ℕ ↦ Δ₁ v -
          slope (fun t : ℝ ↦ klFun (qs v + t * (q₁ v - qs v))) 0 (pertStep n : ℝ) := by
        ext n; simp only [h, Δ, slope_def_field, zero_mul, add_zero, sub_zero]
        congr 1; congr 1; congr 1; congr 1; ring
      have hh_tend : Tendsto (fun n ↦ h n v) atTop (nhds (rem v)) := by
        dsimp only [rem]; rw [hh_eq]; exact tendsto_const_nhds.sub hslope
      exact ((ENNReal.continuous_ofReal.tendsto _).comp hh_tend).liminf_eq
  have hlim_nn : ∀ᵐ v ∂Ps, 0 ≤ rem v := by
    filter_upwards [hbad_zero] with v hv
    rcases (ENNReal.toReal_nonneg (a := Qs.rnDeriv Ps v)).eq_or_lt with h0 | hpos
    · have hq0 : qs v = 0 := h0.symm; simp [rem, Δ₁, hq0, hv hq0]
    · dsimp only [rem, Δ₁]; rw [klFun_apply, klFun_apply]
      rcases (ENNReal.toReal_nonneg (a := Q₁.rnDeriv Ps v)).eq_or_lt with h10 | h1pos
      · have hq1 : q₁ v = 0 := h10.symm
        simp only [hq1, zero_mul, sub_zero, zero_sub, neg_mul]; linarith [hpos]
      · have hlog := Real.log_le_sub_one_of_pos (div_pos hpos h1pos)
        rw [Real.log_div hpos.ne' h1pos.ne'] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog h1pos.le
        have hne : q₁ v ≠ 0 := h1pos.ne'
        have hdiv_eq : q₁ v * (qs v / q₁ v - 1) = qs v - q₁ v := by field_simp [hne]
        change q₁ v * (Real.log (qs v) - Real.log (q₁ v)) ≤ q₁ v * (qs v / q₁ v - 1) at hmul
        rw [hdiv_eq] at hmul; linarith
  have hrem_lint : ∫⁻ v, ENNReal.ofReal (rem v) ∂Ps ≤ ENNReal.ofReal (∫ v, Δ₁ v ∂Ps) := by
    rwa [← lintegral_congr_ae hlim_ae]
  have hrem_int : Integrable rem Ps :=
    ⟨(((measurable_klFun.comp hq₁_meas).sub (measurable_klFun.comp hqs_meas)).sub
      ((hq₁_meas.sub hqs_meas).mul hqs_meas.log)).aestronglyMeasurable, by
      rw [HasFiniteIntegral, lintegral_congr_ae (hlim_nn.mono fun _ hv ↦ Real.eNorm_eq_ofReal hv)]
      exact hrem_lint.trans_lt ENNReal.ofReal_lt_top⟩
  have hrem_le : ∫ v, rem v ∂Ps ≤ ∫ v, Δ₁ v ∂Ps := (ENNReal.ofReal_le_ofReal_iff hΔ₁_nn).1
    ((ofReal_integral_eq_lintegral_ofReal hrem_int hlim_nn) ▸ hrem_lint)
  have hdiff_int : Integrable (fun v ↦ (q₁ v - qs v) * Real.log (qs v)) Ps :=
    (hΔ₁_int.sub hrem_int).congr (ae_of_all _ fun v ↦ by simp only [Pi.sub_apply, rem]; ring)
  have hqs_log_int : Integrable (fun v ↦ qs v * Real.log (qs v)) Ps :=
    (integrable_toReal_rnDeriv_mul_iff hQP).2 hllr
  have hq₁_log_int : Integrable (fun v ↦ q₁ v * Real.log (qs v)) Ps :=
    (hdiff_int.add hqs_log_int).congr (ae_of_all _ fun v ↦ by simp only [Pi.add_apply]; ring)
  have hdiff_nn : 0 ≤ ∫ v, (q₁ v - qs v) * Real.log (qs v) ∂Ps := by
    have := integral_sub hΔ₁_int hdiff_int; dsimp only [rem] at hrem_le; linarith
  have hsub_eq : ∫ v, (q₁ v - qs v) * Real.log (qs v) ∂Ps =
      (∫ v, Real.log (qs v) ∂Q₁) - (klDiv Qs Ps).toReal := by
    rw [show (fun v ↦ (q₁ v - qs v) * Real.log (qs v)) =
        fun v ↦ q₁ v * Real.log (qs v) - qs v * Real.log (qs v) by ext v; ring,
      integral_sub hq₁_log_int hqs_log_int, integral_toReal_rnDeriv_mul hQ₁P,
      integral_toReal_rnDeriv_mul hQP, toReal_klDiv_of_measure_eq hQP (by simp)]; rfl
  exact ⟨hpos_Q₁, (integrable_toReal_rnDeriv_mul_iff hQ₁P).1 hq₁_log_int, by linarith⟩

private lemma variational_bounds_of_prior_min
    {κ₀ : Kernel Θ₀ Ω} [IsMarkovKernel κ₀] {κ₁ : Kernel Θ₁ Ω} [IsMarkovKernel κ₁]
    {V : Ω → 𝒱} (hV : Measurable V)
    {π₀s : Measure Θ₀} [IsProbabilityMeasure π₀s] {π₁s : Measure Θ₁} [IsProbabilityMeasure π₁s]
    (hfin : klDiv ((mixtureMeasure κ₁ π₁s).map V) ((mixtureMeasure κ₀ π₀s).map V) ≠ ⊤)
    (hfin₁ : ∀ θ₁, klDiv ((κ₁ θ₁).map V) ((mixtureMeasure κ₀ π₀s).map V) ≠ ⊤)
    (hmin : ∀ (π₀ : Measure Θ₀) (π₁ : Measure Θ₁),
      IsProbabilityMeasure π₀ → IsProbabilityMeasure π₁ →
      klDiv ((mixtureMeasure κ₁ π₁s).map V) ((mixtureMeasure κ₀ π₀s).map V) ≤
        klDiv ((mixtureMeasure κ₁ π₁).map V) ((mixtureMeasure κ₀ π₀).map V)) :
    let PsV := (mixtureMeasure κ₀ π₀s).map V; let QsV := (mixtureMeasure κ₁ π₁s).map V
    (∀ θ₀, ∫⁻ v, ((κ₀ θ₀).map V).rnDeriv PsV v ∂QsV ≤ 1) ∧
    (∀ θ₁, (∀ᵐ v ∂((κ₁ θ₁).map V), 0 < (QsV.rnDeriv PsV v).toReal) ∧
      Integrable (fun v ↦ Real.log (QsV.rnDeriv PsV v).toReal) ((κ₁ θ₁).map V) ∧
      (klDiv QsV PsV).toReal ≤ ∫ v, Real.log (QsV.rnDeriv PsV v).toReal ∂((κ₁ θ₁).map V)) := by
  intro PsV QsV
  refine ⟨fun θ₀ ↦ lintegral_rnDeriv_le_one_of_klDiv_right_min hfin fun ε hε ↦ ?_,
    fun θ₁ ↦ ae_pos_and_integral_log_ge_of_klDiv_left_min hfin (hfin₁ θ₁) fun ε hε ↦ ?_⟩
  · have hprob := isProbabilityMeasure_convex_comb (μ := π₀s) (ν := Measure.dirac θ₀) hε.le
    have hmap : (mixtureMeasure κ₀ ((1 - ε) • π₀s + ε • Measure.dirac θ₀)).map V =
        (1 - ε) • PsV + ε • (κ₀ θ₀).map V := by
      rw [mixtureMeasure_map _ _ hV, mixtureMeasure_add, mixtureMeasure_nnreal_smul,
        mixtureMeasure_nnreal_smul, mixtureMeasure_dirac, ← mixtureMeasure_map _ _ hV,
        Kernel.map_apply _ hV]
    simpa only [hmap] using hmin _ π₁s hprob inferInstance
  · have hprob := isProbabilityMeasure_convex_comb (μ := π₁s) (ν := Measure.dirac θ₁) hε
    have hmap : (mixtureMeasure κ₁ ((1 - ε) • π₁s + ε • Measure.dirac θ₁)).map V =
        (1 - ε) • QsV + ε • (κ₁ θ₁).map V := by
      rw [mixtureMeasure_map _ _ hV, mixtureMeasure_add, mixtureMeasure_nnreal_smul,
        mixtureMeasure_nnreal_smul, mixtureMeasure_dirac, ← mixtureMeasure_map _ _ hV,
        Kernel.map_apply _ hV]
    simpa only [hmap] using hmin π₀s _ inferInstance hprob

/-- **GHK KL–GROW duality (dominated composite-after-reduction form)**: let `κ₀, κ₁` be Markov
kernels, `V : Ω → 𝒱` measurable, and `μ_V` a `σ`-finite measure dominating all null marginals
`(κ₀ θ₀).map V`. Suppose probability priors `(π₀s, π₁s)` achieve the finite minimum of
`klDiv ((mixtureMeasure κ₁ π₁).map V) ((mixtureMeasure κ₀ π₀).map V)`, which equals
`⨅ π₀ π₁, klDiv (mixtureMeasure κ₁ π₁) (mixtureMeasure κ₀ π₀)`, and
`klDiv ((κ₁ θ₁).map V) ((mixtureMeasure κ₀ π₀s).map V) ≠ ⊤` for every `θ₁`. Then
`T*(x) = (QsV.rnDeriv μ_V (V x)).toReal / (PsV.rnDeriv μ_V (V x)).toReal`
is a GROW e-statistic achieving the KL–GROW minimax duality identity. -/
theorem ghk_theo1 (κ₀ : Kernel Θ₀ Ω) [IsMarkovKernel κ₀] (κ₁ : Kernel Θ₁ Ω) [IsMarkovKernel κ₁]
    (V : Ω → 𝒱) (hV : Measurable V) (μ_V : Measure 𝒱) [SigmaFinite μ_V]
    (hdom₀ : ∀ θ₀, (κ₀ θ₀).map V ≪ μ_V)
    (π₀s : Measure Θ₀) [IsProbabilityMeasure π₀s] (π₁s : Measure Θ₁) [IsProbabilityMeasure π₁s]
    (hfin : klDiv ((mixtureMeasure κ₁ π₁s).map V) ((mixtureMeasure κ₀ π₀s).map V) ≠ ⊤)
    (hfin₁ : ∀ θ₁, klDiv ((κ₁ θ₁).map V) ((mixtureMeasure κ₀ π₀s).map V) ≠ ⊤)
    (hmin : ∀ (π₀ : Measure Θ₀) (π₁ : Measure Θ₁),
      IsProbabilityMeasure π₀ → IsProbabilityMeasure π₁ →
      klDiv ((mixtureMeasure κ₁ π₁s).map V) ((mixtureMeasure κ₀ π₀s).map V) ≤
        klDiv ((mixtureMeasure κ₁ π₁).map V) ((mixtureMeasure κ₀ π₀).map V))
    (hinf : (⨅ (π₀ : Measure Θ₀) (_ : IsProbabilityMeasure π₀) (π₁ : Measure Θ₁)
        (_ : IsProbabilityMeasure π₁), klDiv (mixtureMeasure κ₁ π₁) (mixtureMeasure κ₀ π₀)) =
      klDiv ((mixtureMeasure κ₁ π₁s).map V) ((mixtureMeasure κ₀ π₀s).map V)) :
    let PsV := (mixtureMeasure κ₀ π₀s).map V; let QsV := (mixtureMeasure κ₁ π₁s).map V
    let Tstar : Ω → ℝ := fun x ↦ (QsV.rnDeriv μ_V (V x)).toReal / (PsV.rnDeriv μ_V (V x)).toReal
    IsGrowEStatistic κ₀ κ₁ Tstar ∧ growObjective κ₁ Tstar = (klDiv QsV PsV).toReal ∧
      (⨆ (T : Ω → ℝ) (_ : Measurable T) (_ : IsCompositeEStatistic κ₀ T)
          (_ : ∀ θ₁, HasLogGrowth (κ₁ θ₁) T),
        ⨅ θ₁, ((∫ x, Real.log (T x) ∂(κ₁ θ₁) : ℝ) : EReal)) = ((klDiv QsV PsV).toReal : EReal) := by
  intro PsV QsV Tstar
  have hPs_ac : PsV ≪ μ_V := Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ by
    rw [show PsV = mixtureMeasure (κ₀.map V) π₀s from mixtureMeasure_map κ₀ π₀s hV,
      mixtureMeasure_apply _ _ hs]
    have h0 : ∀ θ₀, (κ₀.map V) θ₀ s = 0 := fun θ₀ ↦ by
      rw [Kernel.map_apply _ hV]; exact hdom₀ θ₀ hs0
    simp [h0]
  obtain ⟨hQP, _⟩ := klDiv_ne_top_iff.1 hfin
  obtain ⟨hpert_r, hpert_l⟩ := variational_bounds_of_prior_min hV hfin hfin₁ hmin
  let f : 𝒱 → ℝ := fun v ↦ (QsV.rnDeriv μ_V v).toReal / (PsV.rnDeriv μ_V v).toReal
  have hf_meas : Measurable f := (Measure.measurable_rnDeriv QsV μ_V).ennreal_toReal.div
    (Measure.measurable_rnDeriv PsV μ_V).ennreal_toReal
  have hf_eq_Ps : f =ᵐ[PsV] fun v ↦ (QsV.rnDeriv PsV v).toReal := by
    filter_upwards [(Measure.rnDeriv_mul_rnDeriv (ν := PsV) (κ := μ_V) hQP).filter_mono
        hPs_ac.ae_le, Measure.rnDeriv_pos hPs_ac,
      (Measure.rnDeriv_lt_top PsV μ_V).filter_mono hPs_ac.ae_le] with v hmul hp hlt
    have hp_pos : 0 < (PsV.rnDeriv μ_V v).toReal := ENNReal.toReal_pos hp.ne' hlt.ne
    dsimp only [f]
    rw [← hmul, Pi.mul_apply, ENNReal.toReal_mul, mul_div_cancel_right₀ _ hp_pos.ne']
  have hT_e : IsCompositeEStatistic κ₀ Tstar := isCompositeEStatistic_iff.2 fun θ₀ ↦ by
    set P₀ := (κ₀ θ₀).map V
    have hsing_zero : ∫⁻ v, ENNReal.ofReal (f v) ∂(P₀.singularPart PsV) = 0 := by
      obtain ⟨S, hS_meas, hS_sing, hS_Ps⟩ := Measure.mutuallySingular_singularPart P₀ PsV
      have hPs_dens0 : ∀ᵐ v ∂(μ_V.restrict Sᶜ), PsV.rnDeriv μ_V v = 0 := by
        rw [← Measure.withDensity_rnDeriv_eq PsV μ_V hPs_ac,
          withDensity_apply _ hS_meas.compl] at hS_Ps
        exact (lintegral_eq_zero_iff (Measure.measurable_rnDeriv PsV μ_V)).1 hS_Ps
      have hsing_ac : P₀.singularPart PsV ≪ μ_V.restrict Sᶜ :=
        Measure.AbsolutelyContinuous.mk fun A hA hA0 ↦ by
          rw [Measure.restrict_apply hA] at hA0
          have h1 : P₀.singularPart PsV (A ∩ S) = 0 := measure_mono_null inter_subset_right hS_sing
          have h2 : P₀.singularPart PsV (A \ S) = 0 := by
            rw [Set.sdiff_eq]
            exact Measure.absolutelyContinuous_of_le (Measure.singularPart_le P₀ PsV) (hdom₀ θ₀ hA0)
          rw [← measure_inter_add_sdiff A hS_meas, h1, h2, add_zero]
      rw [lintegral_congr_ae (g := fun _ ↦ 0)
        ((hPs_dens0.filter_mono hsing_ac.ae_le).mono fun v hv ↦ by simp [f, hv]), lintegral_zero]
    have hlint_P₀ : ∫⁻ v, ENNReal.ofReal (f v) ∂P₀ ≤ 1 := by
      conv_lhs => rw [Measure.haveLebesgueDecomposition_add P₀ PsV]
      rw [lintegral_add_measure, hsing_zero, zero_add,
        lintegral_withDensity_eq_lintegral_mul₀ (Measure.measurable_rnDeriv P₀ PsV).aemeasurable
          hf_meas.ennreal_ofReal.aemeasurable]
      have hmul_eq : (P₀.rnDeriv PsV * fun v ↦ ENNReal.ofReal (f v)) =ᵐ[PsV]
          (QsV.rnDeriv PsV * P₀.rnDeriv PsV) := by
        filter_upwards [hf_eq_Ps, Measure.rnDeriv_lt_top QsV PsV] with v hv hlt
        simp only [Pi.mul_apply]; rw [hv, ENNReal.ofReal_toReal hlt.ne, mul_comm]
      rw [lintegral_congr_ae hmul_eq, ← lintegral_withDensity_eq_lintegral_mul₀
        (Measure.measurable_rnDeriv QsV PsV).aemeasurable
        (Measure.measurable_rnDeriv P₀ PsV).aemeasurable,
        Measure.withDensity_rnDeriv_eq QsV PsV hQP]
      exact hpert_r θ₀
    refine isEVariable_of_lintegral_ofReal_le_one (hf_meas.comp hV).aestronglyMeasurable
      (ae_of_all _ fun _ ↦ div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) ?_
    change ∫⁻ x, ENNReal.ofReal (f (V x)) ∂(κ₀ θ₀) ≤ 1
    rwa [← lintegral_map hf_meas.ennreal_ofReal hV]
  have hT_alt : ∀ θ₁, HasLogGrowth (κ₁ θ₁) Tstar ∧
      (klDiv QsV PsV).toReal ≤ ∫ x, Real.log (Tstar x) ∂(κ₁ θ₁) := fun θ₁ ↦ by
    obtain ⟨hpos_Q₁, hlog_Q₁, hge_Q₁⟩ := hpert_l θ₁
    have hf_eq_Q₁ := hf_eq_Ps.filter_mono (klDiv_ne_top_iff.1 (hfin₁ θ₁)).1.ae_le
    have hpos_f : ∀ᵐ v ∂((κ₁ θ₁).map V), 0 < f v :=
      hpos_Q₁.mp (hf_eq_Q₁.mono fun _ heq hp ↦ by rwa [heq])
    refine ⟨hasLogGrowth_iff.2 ⟨ae_of_ae_map (p := fun v ↦ 0 < f v) hV.aemeasurable hpos_f,
      (integrable_map_measure hf_meas.log.aestronglyMeasurable hV.aemeasurable).1
        (hlog_Q₁.congr (hf_eq_Q₁.mono fun _ hv ↦ congrArg Real.log hv.symm))⟩, ?_⟩
    change (klDiv QsV PsV).toReal ≤ ∫ x, Real.log (f (V x)) ∂(κ₁ θ₁)
    rw [← integral_map hV.aemeasurable hf_meas.log.aestronglyMeasurable,
      integral_congr_ae (hf_eq_Q₁.mono fun _ hv ↦ congrArg Real.log hv)]; exact hge_Q₁
  obtain ⟨hgrow, hobj, hdual⟩ := ghk_duality_of_witness hfin hinf (hf_meas.comp hV) hT_e
    (fun θ₁ ↦ (hT_alt θ₁).1) (fun θ₁ ↦ (hT_alt θ₁).2)
  exact ⟨hgrow, hobj (nonempty_of_isProbabilityMeasure π₁s), hdual⟩

/-- **GHK KL–GROW duality (dominating-measure-free Radon–Nikodym form)**: when every null marginal
`(κ₀ θ₀).map V` is absolutely continuous with respect to `PsV = (mixtureMeasure κ₀ π₀s).map V` and
every alternative marginal has finite KL divergence against `PsV`,
`T*(x) = (QsV.rnDeriv PsV (V x)).toReal` is a GROW e-statistic achieving KL–GROW minimax duality. -/
theorem ghk_theo1_rnDeriv (κ₀ : Kernel Θ₀ Ω) [IsMarkovKernel κ₀]
    (κ₁ : Kernel Θ₁ Ω) [IsMarkovKernel κ₁] (V : Ω → 𝒱) (hV : Measurable V)
    (π₀s : Measure Θ₀) [IsProbabilityMeasure π₀s] (π₁s : Measure Θ₁) [IsProbabilityMeasure π₁s]
    (hfin : klDiv ((mixtureMeasure κ₁ π₁s).map V) ((mixtureMeasure κ₀ π₀s).map V) ≠ ⊤)
    (hac₀ : ∀ θ₀, (κ₀ θ₀).map V ≪ (mixtureMeasure κ₀ π₀s).map V)
    (hfin₁ : ∀ θ₁, klDiv ((κ₁ θ₁).map V) ((mixtureMeasure κ₀ π₀s).map V) ≠ ⊤)
    (hmin : ∀ (π₀ : Measure Θ₀) (π₁ : Measure Θ₁),
      IsProbabilityMeasure π₀ → IsProbabilityMeasure π₁ →
      klDiv ((mixtureMeasure κ₁ π₁s).map V) ((mixtureMeasure κ₀ π₀s).map V) ≤
        klDiv ((mixtureMeasure κ₁ π₁).map V) ((mixtureMeasure κ₀ π₀).map V))
    (hinf : (⨅ (π₀ : Measure Θ₀) (_ : IsProbabilityMeasure π₀) (π₁ : Measure Θ₁)
        (_ : IsProbabilityMeasure π₁), klDiv (mixtureMeasure κ₁ π₁) (mixtureMeasure κ₀ π₀)) =
      klDiv ((mixtureMeasure κ₁ π₁s).map V) ((mixtureMeasure κ₀ π₀s).map V)) :
    let PsV := (mixtureMeasure κ₀ π₀s).map V; let QsV := (mixtureMeasure κ₁ π₁s).map V
    let Tstar : Ω → ℝ := fun x ↦ (QsV.rnDeriv PsV (V x)).toReal
    IsGrowEStatistic κ₀ κ₁ Tstar ∧ growObjective κ₁ Tstar = (klDiv QsV PsV).toReal ∧
      (⨆ (T : Ω → ℝ) (_ : Measurable T) (_ : IsCompositeEStatistic κ₀ T)
          (_ : ∀ θ₁, HasLogGrowth (κ₁ θ₁) T),
        ⨅ θ₁, ((∫ x, Real.log (T x) ∂(κ₁ θ₁) : ℝ) : EReal)) = ((klDiv QsV PsV).toReal : EReal) := by
  intro PsV QsV Tstar
  obtain ⟨hgrow_d, hobj_d, hdual⟩ := ghk_theo1 κ₀ κ₁ V hV PsV hac₀ π₀s π₁s hfin hfin₁ hmin hinf
  obtain ⟨_, hTe_d, hTl_d, hopt_d⟩ := isGrowEStatistic_iff.1 hgrow_d
  have heq_Ps : (fun v ↦ (QsV.rnDeriv PsV v).toReal / (PsV.rnDeriv PsV v).toReal) =ᵐ[PsV]
      fun v ↦ (QsV.rnDeriv PsV v).toReal := (Measure.rnDeriv_self PsV).mono fun _ hv ↦ by simp [hv]
  have heq_Q₁ : ∀ θ₁, (fun x ↦ (QsV.rnDeriv PsV (V x)).toReal / (PsV.rnDeriv PsV (V x)).toReal)
      =ᵐ[κ₁ θ₁] Tstar := fun θ₁ ↦
    ae_of_ae_map hV.aemeasurable (heq_Ps.filter_mono (klDiv_ne_top_iff.1 (hfin₁ θ₁)).1.ae_le)
  have hint_eq : ∀ θ₁, ∫ x, Real.log (Tstar x) ∂(κ₁ θ₁) =
      ∫ x, Real.log ((QsV.rnDeriv PsV (V x)).toReal / (PsV.rnDeriv PsV (V x)).toReal) ∂(κ₁ θ₁) :=
    fun θ₁ ↦ integral_congr_ae ((heq_Q₁ θ₁).symm.mono fun _ h ↦ congrArg Real.log h)
  refine ⟨isGrowEStatistic_iff.2 ⟨((Measure.measurable_rnDeriv QsV PsV).ennreal_toReal).comp hV,
    isCompositeEStatistic_iff.2 fun θ₀ ↦ ((isCompositeEStatistic_iff.1 hTe_d) θ₀).congr
      (ae_of_ae_map hV.aemeasurable (heq_Ps.filter_mono (hac₀ θ₀).ae_le)),
    fun θ₁ ↦ by
      obtain ⟨hp, hi⟩ := hasLogGrowth_iff.1 (hTl_d θ₁)
      exact hasLogGrowth_iff.2 ⟨hp.mp ((heq_Q₁ θ₁).mono fun _ h hp' ↦ h ▸ hp'),
        hi.congr ((heq_Q₁ θ₁).mono fun _ h ↦ congrArg Real.log h)⟩,
    fun T' hTm hTe hTl ↦ by simp_rw [hint_eq]; exact hopt_d T' hTm hTe hTl⟩,
    by rw [growObjective_def]; simp_rw [hint_eq, ← growObjective_def]; exact hobj_d, hdual⟩

/-- **GHK KL–GROW duality (simple-after-reduction specialization)**: when `(κ₀ θ₀).map V = P_V` and
`(κ₁ θ₁).map V = Q_V` are constant in `θ₀, θ₁`, `klDiv Q_V P_V ≠ ⊤`, and the mixture KL infimum
equals `klDiv Q_V P_V`, the marginal likelihood ratio `T*(x) = (Q_V.rnDeriv P_V (V x)).toReal` is a
GROW e-statistic achieving `growObjective κ₁ T* = (klDiv Q_V P_V).toReal` and KL–GROW duality. -/
theorem ghk_theo1_simple_marginal [Nonempty Θ₀] [Nonempty Θ₁]
    (κ₀ : Kernel Θ₀ Ω) [IsMarkovKernel κ₀] (κ₁ : Kernel Θ₁ Ω) [IsMarkovKernel κ₁]
    (V : Ω → 𝒱) (hV : Measurable V) (P_V Q_V : Measure 𝒱)
    (hP_V : ∀ θ₀, (κ₀ θ₀).map V = P_V) (hQ_V : ∀ θ₁, (κ₁ θ₁).map V = Q_V) (hfin : klDiv Q_V P_V ≠ ⊤)
    (hinf : (⨅ (π₀ : Measure Θ₀) (_ : IsProbabilityMeasure π₀) (π₁ : Measure Θ₁)
        (_ : IsProbabilityMeasure π₁), klDiv (mixtureMeasure κ₁ π₁) (mixtureMeasure κ₀ π₀)) =
      klDiv Q_V P_V) :
    let Tstar : Ω → ℝ := fun x ↦ (Q_V.rnDeriv P_V (V x)).toReal
    IsGrowEStatistic κ₀ κ₁ Tstar ∧ growObjective κ₁ Tstar = (klDiv Q_V P_V).toReal ∧
      (⨆ (T : Ω → ℝ) (_ : Measurable T) (_ : IsCompositeEStatistic κ₀ T)
          (_ : ∀ θ₁, HasLogGrowth (κ₁ θ₁) T),
        ⨅ θ₁, ((∫ x, Real.log (T x) ∂(κ₁ θ₁) : ℝ) : EReal)) = ((klDiv Q_V P_V).toReal : EReal) := by
  obtain ⟨θ₀₀⟩ := ‹Nonempty Θ₀›; obtain ⟨θ₁₀⟩ := ‹Nonempty Θ₁›
  have hmap₀ := fun π₀ [IsProbabilityMeasure π₀] ↦ map_mixtureMeasure_eq_of_forall hV hP_V π₀
  have hmap₁ := fun π₁ [IsProbabilityMeasure π₁] ↦ map_mixtureMeasure_eq_of_forall hV hQ_V π₁
  have hres := ghk_theo1_rnDeriv κ₀ κ₁ V hV (Measure.dirac θ₀₀) (Measure.dirac θ₁₀)
    (by simpa only [hmap₀, hmap₁] using hfin) (fun θ₀ ↦ by rw [hP_V θ₀, hmap₀])
    (fun θ₁ ↦ by simpa only [hQ_V θ₁, hmap₀] using hfin)
    (fun π₀ π₁ hπ₀ hπ₁ ↦ by rw [hmap₀, hmap₁, @hmap₀ π₀ hπ₀, @hmap₁ π₁ hπ₁])
    (by simpa only [hmap₀, hmap₁] using hinf)
  simpa only [hmap₀, hmap₁] using hres

end GHKTheorem1

private def geomWeight (n : ℕ) : ℝ := (2⁻¹ : ℝ) ^ (n + 1)
private lemma geomWeight_pos (n : ℕ) : 0 < geomWeight n := by rw [geomWeight]; positivity
private lemma summable_inv_succ_sq : Summable (fun k : ℕ ↦ 1 / ((k + 1 : ℝ) ^ 2)) := by
  simpa only [Nat.cast_add, Nat.cast_one] using
    (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow (p := 2).2 one_lt_two)
private def invSqNorm : ℝ := ∑' k : ℕ, (1 / ((k + 1 : ℝ) ^ 2))
private lemma invSqNorm_pos : 0 < invSqNorm :=
  summable_inv_succ_sq.tsum_pos (fun _ ↦ by positivity) 0 (by norm_num)
private def invSqWeight : ℕ → ℝ
  | 0 => 0
  | k + 1 => invSqNorm⁻¹ / ((k + 1 : ℝ) ^ 2)
private lemma invSqWeight_nonneg (n : ℕ) : 0 ≤ invSqWeight n := by
  cases n with
  | zero => simp [invSqWeight]
  | succ k => exact div_nonneg (inv_nonneg.2 invSqNorm_pos.le) (sq_nonneg _)
private lemma withDensity_count_singleton (f : ℕ → ℝ≥0∞) (n : ℕ) :
    (Measure.count.withDensity f) {n} = f n := by
  rw [withDensity_apply _ (measurableSet_singleton n), lintegral_singleton,
    Measure.count_singleton, mul_one]
private def ceP₀ : Measure ℕ := Measure.count.withDensity (fun n ↦ ENNReal.ofReal (geomWeight n))
private def ceQ₁ : Measure ℕ := Measure.count.withDensity (fun n ↦ ENNReal.ofReal (invSqWeight n))
private lemma ceP₀_ne_zero (n : ℕ) : ceP₀ {n} ≠ 0 := by
  rw [ceP₀, withDensity_count_singleton]; exact (ENNReal.ofReal_pos.2 (geomWeight_pos n)).ne'

private instance isProbabilityMeasure_ceP₀ : IsProbabilityMeasure ceP₀ := ⟨by
  have hs : Summable geomWeight :=
    ((summable_geometric_of_lt_one (r := (2⁻¹ : ℝ)) (by norm_num) (by norm_num)).mul_left
      (2⁻¹ : ℝ)).congr fun n ↦ by simp [geomWeight, pow_succ']
  have ht : ∑' n : ℕ, geomWeight n = 1 := by
    rw [show geomWeight = fun n : ℕ ↦ (2⁻¹ : ℝ) * (2⁻¹ : ℝ) ^ n by
      ext n; simp [geomWeight, pow_succ'], tsum_mul_left,
      tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  rw [ceP₀, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_count,
    ← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ (geomWeight_pos n).le) hs, ht, ENNReal.ofReal_one]⟩

private instance isProbabilityMeasure_ceQ₁ : IsProbabilityMeasure ceQ₁ := ⟨by
  have hs : Summable invSqWeight :=
    (summable_nat_add_iff 1).1 <| (summable_inv_succ_sq.mul_left invSqNorm⁻¹).congr fun k ↦ by
      simp [invSqWeight, div_eq_mul_inv]
  have ht : ∑' n : ℕ, invSqWeight n = 1 := by
    rw [hs.tsum_eq_zero_add, show invSqWeight 0 = 0 from rfl, zero_add,
      show (fun k : ℕ ↦ invSqWeight (k + 1)) =
        fun k : ℕ ↦ invSqNorm⁻¹ * (1 / ((k + 1 : ℝ) ^ 2)) by
          ext k; simp [invSqWeight, div_eq_mul_inv], tsum_mul_left]
    exact inv_mul_cancel₀ invSqNorm_pos.ne'
  rw [ceQ₁, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_count,
    ← ENNReal.ofReal_tsum_of_nonneg invSqWeight_nonneg hs, ht, ENNReal.ofReal_one]⟩

private lemma ac_count_nat (μ : Measure ℕ) : μ ≪ Measure.count :=
  Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by
    rw [Measure.count_eq_zero_iff.1 hs, measure_empty]
private lemma ac_ceP₀ (μ : Measure ℕ) : μ ≪ ceP₀ :=
  Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by
    rw [eq_empty_iff_forall_notMem.2 fun k hk ↦
      ceP₀_ne_zero k (measure_mono_null (singleton_subset_iff.2 hk) hs), measure_empty]
private lemma rnDeriv_count_nat_apply (μ : Measure ℕ) (n : ℕ) :
    μ.rnDeriv Measure.count n = μ {n} := by
  conv_rhs => rw [← Measure.withDensity_rnDeriv_eq μ Measure.count (ac_count_nat μ),
    withDensity_count_singleton]
private lemma rnDeriv_ceP₀_apply (μ : Measure ℕ) (n : ℕ) :
    (μ.rnDeriv ceP₀ n).toReal = μ.real {n} / ceP₀.real {n} := by
  conv_rhs => rw [measureReal_def, ← Measure.withDensity_rnDeriv_eq μ ceP₀ (ac_ceP₀ μ),
    withDensity_apply _ (measurableSet_singleton n), lintegral_singleton, ENNReal.toReal_mul,
    measureReal_def, mul_div_cancel_right₀ _
      (ENNReal.toReal_pos (ceP₀_ne_zero n) (measure_ne_top ceP₀ {n})).ne']

private lemma klDiv_mix_ceP₀_eq_top {a b : ℝ≥0∞} (hb0 : b ≠ 0) (hb_top : b ≠ ⊤) :
    klDiv (a • Measure.dirac 0 + b • ceQ₁) ceP₀ = ⊤ := by
  set Qm : Measure ℕ := a • Measure.dirac 0 + b • ceQ₁
  refine klDiv_of_not_integrable fun hint ↦ ?_
  have hint_Q₁ : Integrable (llr Qm ceP₀) ceQ₁ :=
    (integrable_smul_measure hb0 hb_top).1 (hint.mono_measure (Measure.le_add_left le_rfl))
  have hb_pos : 0 < b.toReal := ENNReal.toReal_pos hb0 hb_top
  set α : ℝ := Real.log 2 / 4; have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hα : 0 < α := by dsimp only [α]; positivity
  set C : ℝ := Real.log (b.toReal * invSqNorm⁻¹) + Real.log 2 + 2 + 2 * Real.log α
  have hQ₁_zero : ∀ᵐ n ∂ceQ₁, n ≠ 0 := by
    rw [ae_iff, show {n : ℕ | ¬ n ≠ 0} = {0} by ext n; simp, ceQ₁, withDensity_count_singleton]
    simp [invSqWeight]
  have hlin_int : Integrable (fun n : ℕ ↦ (Real.log 2 / 2) * (n : ℝ)) ceQ₁ := by
    refine (hint_Q₁.sub (integrable_const C)).mono'
      (measurable_of_countable _).aestronglyMeasurable ?_
    filter_upwards [hQ₁_zero] with n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    set y : ℝ := (k : ℝ) + 1; have hy : 0 < y := by dsimp only [y]; positivity
    have hQm_succ : Qm.real {k + 1} = b.toReal * invSqWeight (k + 1) := by
      simp [Qm, ceQ₁, measureReal_def, ENNReal.toReal_ofReal (invSqWeight_nonneg (k + 1))]
    have hllr_succ : llr Qm ceP₀ (k + 1) =
        Real.log (b.toReal * invSqNorm⁻¹) - 2 * Real.log y + (y + 1) * Real.log 2 := by
      rw [congrFun (llr_def Qm ceP₀) (k + 1), rnDeriv_ceP₀_apply Qm (k + 1), hQm_succ,
        measureReal_def, ceP₀, withDensity_count_singleton,
        ENNReal.toReal_ofReal (geomWeight_pos (k + 1)).le,
        show b.toReal * invSqWeight (k + 1) = b.toReal * invSqNorm⁻¹ / y ^ 2 by
          simp only [invSqWeight, y, mul_div_assoc],
        show geomWeight (k + 1) = (2⁻¹ : ℝ) ^ (k + 2) from rfl,
        Real.log_div (div_pos (mul_pos hb_pos (inv_pos.2 invSqNorm_pos))
          (sq_pos_of_pos hy)).ne' (by positivity),
        Real.log_div (mul_pos hb_pos (inv_pos.2 invSqNorm_pos)).ne' (sq_pos_of_pos hy).ne',
        Real.log_pow, Real.log_pow, Real.log_inv]; push_cast; dsimp only [y]; ring
    have h1 := Real.log_le_sub_one_of_pos (mul_pos hα hy); rw [Real.log_mul hα.ne' hy.ne'] at h1
    have hle : (Real.log 2 / 2) * ((k + 1 : ℕ) : ℝ) ≤ llr Qm ceP₀ (k + 1) - C := by
      rw [show ((k + 1 : ℕ) : ℝ) = y by simp [y], hllr_succ]; dsimp only [C, α] at h1 ⊢; linarith
    rw [Real.norm_of_nonneg (by positivity)]; exact hle
  rw [ceQ₁, integrable_withDensity_iff (measurable_of_countable _)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hlin_int
  have hcount_int : Integrable (fun n : ℕ ↦ ((Real.log 2 / 2) * (n : ℝ)) * invSqWeight n)
      Measure.count := hlin_int.congr (ae_of_all _ fun n ↦ by
    dsimp only; rw [ENNReal.toReal_ofReal (invSqWeight_nonneg n)])
  have hsumm := (summable_nat_add_iff 1).2 ((integrable_count_iff.1 hcount_int).congr
    fun n ↦ Real.norm_of_nonneg (mul_nonneg (by positivity) (invSqWeight_nonneg n)))
  have hc_ne : invSqNorm⁻¹ * (Real.log 2 / 2) ≠ 0 :=
    (mul_pos (inv_pos.2 invSqNorm_pos) (by positivity)).ne'
  have hharm_shift : Summable (fun k : ℕ ↦ ((k + 1 : ℝ))⁻¹) :=
    (hsumm.mul_left (invSqNorm⁻¹ * (Real.log 2 / 2))⁻¹).congr fun k ↦ by
      have hk_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
      simp only [invSqWeight, Nat.cast_add, Nat.cast_one]
      field_simp [hk_ne, hc_ne]; exact div_self invSqNorm_pos.ne'
  exact Real.not_summable_natCast_inv
    ((summable_nat_add_iff 1).1 (hharm_shift.congr fun k ↦ by simp))

/-- **Sharpness counterexample (`theo:ghk_theo1`)**: on `ℕ` with `Θ₀ = Unit`, `Θ₁ = Fin 2`,
`V = id`, geometric null `P₀(n) = 2^{-(n+1)}`, and alternative components `Q₀ = δ₀` and
`Q₁(n) ∝ n⁻²` on `{n ≥ 1}`, both families are dominated by `Measure.count` and satisfy
`Q_{θ₁} ≪ P*` for every `θ₁`, and `(π₀*, π₁*) = (δ_{()}, δ₀)` achieves the finite mixture KL
minimum `log 2`. However, `klDiv Q₁ P* = ⊤`, the candidate `q* / p*` (both wrt `Measure.count` and
as `dQ* / dP*`) vanishes `Q₁`-a.e. and fails `HasLogGrowth` and `IsGrowEStatistic`, whereas
`T' = (1/2) * T* + (1/2) * 1` is a valid composite-null e-statistic with finite log-growth under
every `Q_{θ₁}` and strictly positive growth at `Q₀`, and no valid e-statistic achieves `log 2`. -/
theorem ghk_theo1_missing_klDiv_finiteness_counterexample :
    ∃ (κ₀ : Kernel Unit ℕ) (_ : IsMarkovKernel κ₀) (κ₁ : Kernel (Fin 2) ℕ) (_ : IsMarkovKernel κ₁)
      (V : ℕ → ℕ) (π₀s : Measure Unit) (_ : IsProbabilityMeasure π₀s)
      (π₁s : Measure (Fin 2)) (_ : IsProbabilityMeasure π₁s),
      Measurable V ∧ (∀ θ₀, (κ₀ θ₀).map V ≪ Measure.count) ∧
      (∀ θ₁, (κ₁ θ₁).map V ≪ Measure.count) ∧
      (∀ θ₀, (κ₀ θ₀).map V ≪ (mixtureMeasure κ₀ π₀s).map V) ∧
      (∀ θ₁, (κ₁ θ₁).map V ≪ (mixtureMeasure κ₀ π₀s).map V) ∧
      klDiv ((mixtureMeasure κ₁ π₁s).map V) ((mixtureMeasure κ₀ π₀s).map V) =
        ENNReal.ofReal (Real.log 2) ∧
      klDiv ((κ₁ 1).map V) ((mixtureMeasure κ₀ π₀s).map V) = ⊤ ∧
      (∀ (π₀ : Measure Unit) (π₁ : Measure (Fin 2)),
        IsProbabilityMeasure π₀ → IsProbabilityMeasure π₁ →
        klDiv ((mixtureMeasure κ₁ π₁s).map V) ((mixtureMeasure κ₀ π₀s).map V) ≤
          klDiv ((mixtureMeasure κ₁ π₁).map V) ((mixtureMeasure κ₀ π₀).map V)) ∧
      ((⨅ (π₀ : Measure Unit) (_ : IsProbabilityMeasure π₀)
          (π₁ : Measure (Fin 2)) (_ : IsProbabilityMeasure π₁),
        klDiv (mixtureMeasure κ₁ π₁) (mixtureMeasure κ₀ π₀)) =
        klDiv ((mixtureMeasure κ₁ π₁s).map V) ((mixtureMeasure κ₀ π₀s).map V)) ∧
      (let PsV := (mixtureMeasure κ₀ π₀s).map V; let QsV := (mixtureMeasure κ₁ π₁s).map V
       let TstarDom : ℕ → ℝ := fun x ↦
         (QsV.rnDeriv Measure.count (V x)).toReal / (PsV.rnDeriv Measure.count (V x)).toReal
       let TstarRN : ℕ → ℝ := fun x ↦ (QsV.rnDeriv PsV (V x)).toReal
       ¬ HasLogGrowth (κ₁ 1) TstarDom ∧ ¬ IsGrowEStatistic κ₀ κ₁ TstarDom ∧
       ¬ HasLogGrowth (κ₁ 1) TstarRN ∧ ¬ IsGrowEStatistic κ₀ κ₁ TstarRN ∧
       (∃ T' : ℕ → ℝ, Measurable T' ∧ IsCompositeEStatistic κ₀ T' ∧
         (∀ θ₁, HasLogGrowth (κ₁ θ₁) T') ∧ 0 < ∫ x, Real.log (T' x) ∂(κ₁ 0)) ∧
       (∀ T : ℕ → ℝ, Measurable T → IsCompositeEStatistic κ₀ T → (∀ θ₁, HasLogGrowth (κ₁ θ₁) T) →
         (⨅ θ₁, ((∫ x, Real.log (T x) ∂(κ₁ θ₁) : ℝ) : EReal)) <
           ((klDiv QsV PsV).toReal : EReal))) := by
  let κ₀ : Kernel Unit ℕ := Kernel.const Unit ceP₀
  let κ₁ : Kernel (Fin 2) ℕ :=
    { toFun := fun i ↦ if i = 0 then Measure.dirac 0 else ceQ₁
      measurable' := measurable_of_countable _ }
  have hκ₀_u : κ₀ () = ceP₀ := rfl
  have hκ₁_0 : κ₁ 0 = Measure.dirac 0 := rfl; have hκ₁_1 : κ₁ 1 = ceQ₁ := rfl
  have hκ₁_markov : IsMarkovKernel κ₁ := ⟨fun i ↦ by
    fin_cases i <;> [exact (inferInstance : IsProbabilityMeasure (Measure.dirac 0));
      exact (inferInstance : IsProbabilityMeasure ceQ₁)]⟩
  have hmix₀ : ∀ (π₀ : Measure Unit), IsProbabilityMeasure π₀ → mixtureMeasure κ₀ π₀ = ceP₀ := by
    intro π₀ _; ext s hs; rw [mixtureMeasure_apply _ _ hs]; simp [κ₀]
  have hmix₁_decomp : ∀ (π₁ : Measure (Fin 2)),
      mixtureMeasure κ₁ π₁ = π₁ {0} • Measure.dirac 0 + π₁ {1} • ceQ₁ := fun π₁ ↦ by
    ext s hs; rw [mixtureMeasure_apply _ _ hs, lintegral_fintype, Fin.sum_univ_two]
    simp only [add_apply, smul_apply, smul_eq_mul, hκ₁_0, hκ₁_1, mul_comm]
  have hkl_Q₀ : klDiv (Measure.dirac 0) ceP₀ = ENNReal.ofReal (Real.log 2) := by
    have hllr0 : llr (Measure.dirac 0) ceP₀ 0 = Real.log 2 := by
      rw [congrFun (llr_def (Measure.dirac 0) ceP₀) 0, rnDeriv_ceP₀_apply (Measure.dirac 0) 0]
      simp only [measureReal_def, Measure.dirac_apply' _ (measurableSet_singleton 0),
        mem_singleton_iff, indicator_of_mem, Pi.one_apply, ENNReal.toReal_one, ceP₀,
        withDensity_count_singleton, geomWeight, zero_add, pow_one]
      norm_num [ENNReal.toReal_ofReal]
    rw [klDiv_of_ac_of_integrable (ac_ceP₀ _) (integrable_dirac (by simp)), integral_dirac, hllr0]
    simp
  have hkl_mix_top : ∀ (π₁ : Measure (Fin 2)), IsProbabilityMeasure π₁ → π₁ {1} ≠ 0 →
      klDiv (mixtureMeasure κ₁ π₁) ceP₀ = ⊤ := fun π₁ _ hb0 ↦ by
    have : IsProbabilityMeasure (π₁ {0} • Measure.dirac 0 + π₁ {1} • ceQ₁) := by
      rw [← hmix₁_decomp π₁]; infer_instance
    rw [hmix₁_decomp π₁, klDiv_mix_ceP₀_eq_top hb0 (measure_ne_top π₁ {1})]
  have hkl_Q₁ : klDiv ceQ₁ ceP₀ = ⊤ := by
    simpa only [mixtureMeasure_dirac, hκ₁_1] using
      hkl_mix_top (Measure.dirac 1) inferInstance (by simp)
  have hmin : ∀ (π₀ : Measure Unit) (π₁ : Measure (Fin 2)),
      IsProbabilityMeasure π₀ → IsProbabilityMeasure π₁ →
      klDiv (Measure.dirac 0) ceP₀ ≤ klDiv (mixtureMeasure κ₁ π₁) (mixtureMeasure κ₀ π₀) := by
    intro π₀ π₁ hπ₀ hπ₁; rw [hmix₀ π₀ hπ₀]
    rcases eq_or_ne (π₁ {1}) 0 with hb0 | hb0
    · have huniv : π₁ {0} + π₁ {1} = 1 := by
        have h := measure_univ (μ := π₁)
        rwa [show (univ : Set (Fin 2)) = {0} ∪ {1} by ext i; fin_cases i <;> simp,
          measure_union (by simp) (measurableSet_singleton 1)] at h
      rw [hb0, add_zero] at huniv; rw [hmix₁_decomp π₁, huniv, hb0, one_smul, zero_smul, add_zero]
    · rw [hkl_mix_top π₁ hπ₁ hb0]; exact le_top
  have hinf : (⨅ (π₀ : Measure Unit) (_ : IsProbabilityMeasure π₀)
      (π₁ : Measure (Fin 2)) (_ : IsProbabilityMeasure π₁),
      klDiv (mixtureMeasure κ₁ π₁) (mixtureMeasure κ₀ π₀)) = klDiv (Measure.dirac 0) ceP₀ :=
    le_antisymm ((iInf₂_le_of_le (Measure.dirac ())
      (inferInstance : IsProbabilityMeasure (Measure.dirac ()))
      (iInf₂_le (Measure.dirac (0 : Fin 2))
        (inferInstance : IsProbabilityMeasure (Measure.dirac (0 : Fin 2))))).trans
      (by simp [hκ₀_u, hκ₁_0]))
      (le_iInf₂ fun π₀ hπ₀ ↦ le_iInf₂ fun π₁ hπ₁ ↦ hmin π₀ π₁ hπ₀ hπ₁)
  refine ⟨κ₀, inferInstance, κ₁, hκ₁_markov, id, Measure.dirac (), inferInstance,
    Measure.dirac 0, inferInstance, measurable_id, fun _ ↦ ac_count_nat _, fun _ ↦ ac_count_nat _,
    fun _ ↦ by simpa [hκ₀_u] using ac_ceP₀ _, fun _ ↦ by simpa [hκ₀_u] using ac_ceP₀ _,
    by simpa [hκ₀_u, hκ₁_0] using hkl_Q₀, by simpa [hκ₀_u, hκ₁_1] using hkl_Q₁,
    fun π₀ π₁ hπ₀ hπ₁ ↦ by simpa [hκ₀_u, hκ₁_0] using hmin π₀ π₁ hπ₀ hπ₁,
    by simpa [hκ₀_u, hκ₁_0] using hinf, ?_⟩
  simp only [Measure.map_id, mixtureMeasure_dirac, hκ₀_u, hκ₁_0, id_eq]
  have hDom_eq_RN : (fun x ↦ ((Measure.dirac 0).rnDeriv Measure.count x).toReal /
      (ceP₀.rnDeriv Measure.count x).toReal) =
      fun x ↦ ((Measure.dirac 0).rnDeriv ceP₀ x).toReal := by
    ext n; rw [rnDeriv_ceP₀_apply, rnDeriv_count_nat_apply, rnDeriv_count_nat_apply]
    simp only [measureReal_def]
  have hQ₁_one_ne : ceQ₁ {1} ≠ 0 := by
    rw [ceQ₁, withDensity_count_singleton, invSqWeight]
    exact (ENNReal.ofReal_pos.2 (div_pos (inv_pos.2 invSqNorm_pos) (by norm_num))).ne'
  have hnot_log_RN : ¬ HasLogGrowth (κ₁ 1) (fun x ↦ ((Measure.dirac 0).rnDeriv ceP₀ x).toReal) := by
    rw [hasLogGrowth_iff, hκ₁_1]; rintro ⟨hpos, -⟩; rw [ae_iff] at hpos
    refine hQ₁_one_ne (measure_mono_null (singleton_subset_iff.2 ?_) hpos)
    simp [rnDeriv_ceP₀_apply, measureReal_def]
  have hnot_grow_RN : ¬ IsGrowEStatistic κ₀ κ₁
      (fun x ↦ ((Measure.dirac 0).rnDeriv ceP₀ x).toReal) :=
    fun hg ↦ hnot_log_RN ((isGrowEStatistic_iff.1 hg).2.2.1 1)
  have hP0_0 : ceP₀.real {0} = 1 / 2 := by
    rw [measureReal_def, ceP₀, withDensity_count_singleton,
      ENNReal.toReal_ofReal (geomWeight_pos 0).le]; norm_num [geomWeight]
  have hP0_1 : ceP₀.real {1} = 1 / 4 := by
    rw [measureReal_def, ceP₀, withDensity_count_singleton,
      ENNReal.toReal_ofReal (geomWeight_pos 1).le]; norm_num [geomWeight]
  let T' : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) + ({0} : Set ℕ).indicator (fun _ ↦ (1 : ℝ)) n
  have hT'_e : IsCompositeEStatistic κ₀ T' := isCompositeEStatistic_iff.2 fun _ ↦
    ⟨(integrable_const (1 / 2)).add ((integrable_const (1 : ℝ)).indicator
      (measurableSet_singleton 0)),
      ae_of_all _ fun n ↦ add_nonneg (by norm_num) (indicator_nonneg (fun _ _ ↦ zero_le_one) n), by
        dsimp only [T']
        rw [Kernel.const_apply, integral_add (integrable_const _)
          ((integrable_const (1 : ℝ)).indicator (measurableSet_singleton 0)), integral_const,
          integral_indicator (measurableSet_singleton 0), integral_const, probReal_univ]
        simp only [measureReal_def, Measure.restrict_apply_univ, smul_eq_mul, mul_one, one_mul]
        rw [← measureReal_def, hP0_0]; norm_num⟩
  have hT'_log : ∀ θ₁, HasLogGrowth (κ₁ θ₁) T' := fun θ₁ ↦ hasLogGrowth_iff.2
    ⟨ae_of_all _ fun n ↦ add_pos_of_pos_of_nonneg (by norm_num)
      (indicator_nonneg (fun _ _ ↦ zero_le_one) n),
      ((integrable_const (Real.log (1 / 2))).add
        ((integrable_const (Real.log (3 / 2) - Real.log (1 / 2))).indicator
          (measurableSet_singleton 0))).congr (ae_of_all _ fun n ↦ by
            by_cases hn : n = 0
            · subst hn; simp only [T', Pi.add_apply, mem_singleton_iff, indicator_of_mem]
              rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num]; ring
            · simp [T', hn])⟩
  have hT'_pos : 0 < ∫ x, Real.log (T' x) ∂(κ₁ 0) := by
    rw [hκ₁_0, integral_dirac]; exact Real.log_pos (by simp [T'])
  refine ⟨by rwa [hDom_eq_RN], by rwa [hDom_eq_RN], hnot_log_RN, hnot_grow_RN,
    ⟨T', measurable_of_countable _, hT'_e, hT'_log, hT'_pos⟩, fun T _ hTe hTl ↦ ?_⟩
  have hT_e₀ : IsEVariable T ceP₀ := (isCompositeEStatistic_iff.1 hTe) ()
  obtain ⟨hpos0, -⟩ := hasLogGrowth_iff.1 (hTl 0); obtain ⟨hpos1, -⟩ := hasLogGrowth_iff.1 (hTl 1)
  have hT0_pos : 0 < T 0 := by
    rw [hκ₁_0] at hpos0
    exact (ae_dirac_iff (measurableSet_lt measurable_const (measurable_of_countable _))).1 hpos0
  have hT1_pos : 0 < T 1 := by
    rw [hκ₁_1, ae_iff] at hpos1; by_contra hle
    exact hQ₁_one_ne (measure_mono_null (singleton_subset_iff.2 hle) hpos1)
  have hsum01 : ceP₀.real {0} * T 0 + ceP₀.real {1} * T 1 ≤ 1 := by
    have hfinset := setIntegral_le_integral (s := (({0, 1} : Finset ℕ) : Set ℕ))
      hT_e₀.integrable hT_e₀.ae_nonneg
    rw [setIntegral_finset ({0, 1} : Finset ℕ) hT_e₀.integrable.integrableOn,
      Finset.sum_pair zero_ne_one] at hfinset
    simp only [smul_eq_mul] at hfinset; exact hfinset.trans hT_e₀.integral_le_one
  rw [hP0_0, hP0_1] at hsum01
  have hlog_lt : Real.log (T 0) < (klDiv (Measure.dirac 0) ceP₀).toReal := by
    rw [hkl_Q₀, ENNReal.toReal_ofReal (Real.log_pos one_lt_two).le]
    exact Real.log_lt_log hT0_pos (by linarith)
  calc (⨅ θ₁, ((∫ x, Real.log (T x) ∂(κ₁ θ₁) : ℝ) : EReal))
      ≤ ((∫ x, Real.log (T x) ∂(κ₁ 0) : ℝ) : EReal) := iInf_le _ 0
    _ = ((Real.log (T 0) : ℝ) : EReal) := by rw [hκ₁_0, integral_dirac]
    _ < (((klDiv (Measure.dirac 0) ceP₀).toReal : ℝ) : EReal) := EReal.coe_lt_coe_iff.2 hlog_lt

/-- Concrete nontrivial witness for composite-null e-statistics, GHK KL–GROW duality, group
invariance of KL, and equivalence of GROW and REGROW on `G = Multiplicative (ZMod 2)` acting
diagonally on `G × G` with maximal invariant `V(x, y) = x⁻¹ * y`. -/
theorem exists_nontrivial_grow_and_relGrow_witness :
    let _ : MeasurableSpace (Multiplicative (ZMod 2)) := ⊤
    ∃ (κ₀ κ₁ : Kernel (Multiplicative (ZMod 2))
        (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)))
      (_ : IsMarkovKernel κ₀) (_ : IsMarkovKernel κ₁)
      (Tstar : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) → ℝ),
      IsGroupInvariantKernel κ₀ ∧ IsGroupInvariantKernel κ₁ ∧
      (∃ g₁ g₂, κ₀ g₁ ≠ κ₀ g₂) ∧ (∃ g₁ g₂, κ₁ g₁ ≠ κ₁ g₂) ∧
      IsGrowEStatistic κ₀ κ₁ Tstar ∧ IsRelGrowEStatistic κ₀ κ₁ Tstar ∧
      0 < growObjective κ₁ Tstar ∧
      (∀ g h, oracleBestGrowth κ₀ (κ₁ g) = oracleBestGrowth κ₀ (κ₁ h)) ∧
      ¬ IsGrowEStatistic κ₀ κ₁ 1 ∧ ¬ IsCompositeEStatistic κ₀ (fun _ ↦ 2) := by
  let G := Multiplicative (ZMod 2); let _ : MeasurableSpace G := ⊤
  have _ : DiscreteMeasurableSpace G := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableMul₂ G := ⟨measurable_of_countable _⟩
  have _ : MeasurableConstSMul G (G × G) := ⟨fun _ ↦ measurable_of_countable _⟩
  let g0 : G := Multiplicative.ofAdd (0 : ZMod 2); let g1 : G := Multiplicative.ofAdd (1 : ZMod 2)
  have hg01 : g0 ≠ g1 := by decide
  let P_V : Measure G := (1 / 2 : ℝ≥0∞) • Measure.dirac g0 + (1 / 2 : ℝ≥0∞) • Measure.dirac g1
  let Q_V : Measure G := Measure.dirac g0
  have hP_V_prob : IsProbabilityMeasure P_V := ⟨by
    simp only [P_V, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.add_div, one_add_one_eq_two, ENNReal.div_self (by norm_num) (by norm_num)]⟩
  let φ : G × G → G × G := fun p ↦ (p.1, p.1 * p.2); let V : G × G → G := fun p ↦ p.1⁻¹ * p.2
  have hφ_meas : Measurable φ := measurable_of_countable _
  have hV_meas : Measurable V := measurable_of_countable _
  let κ₀ : Kernel G (G × G) :=
    { toFun := fun g ↦ ((Measure.dirac g).prod P_V).map φ
      measurable' := measurable_of_countable _ }
  let κ₁ : Kernel G (G × G) :=
    { toFun := fun g ↦ ((Measure.dirac g).prod Q_V).map φ
      measurable' := measurable_of_countable _ }
  have hκ₀_markov : IsMarkovKernel κ₀ := ⟨fun g ↦
    (inferInstance : IsProbabilityMeasure (((Measure.dirac g).prod P_V).map φ))⟩
  have hκ₁_markov : IsMarkovKernel κ₁ := ⟨fun g ↦
    (inferInstance : IsProbabilityMeasure (((Measure.dirac g).prod Q_V).map φ))⟩
  have hinv_aux : ∀ (ν : Measure G) [IsProbabilityMeasure ν] (g h : G),
      (((Measure.dirac h).prod ν).map φ).map (g • ·) =
        ((Measure.dirac (g * h)).prod ν).map φ := fun ν _ g h ↦ by
    rw [Measure.map_map (measurable_const_smul g) hφ_meas,
      show ((g • ·) ∘ φ) = φ ∘ Prod.map (g * ·) id by
        ext p <;> simp [φ, Prod.smul_mk, smul_eq_mul, mul_assoc],
      ← Measure.map_map hφ_meas (measurable_of_countable _),
      ← Measure.map_prod_map (Measure.dirac h) ν (measurable_const_mul g) measurable_id,
      Measure.map_dirac' (measurable_const_mul g) h, Measure.map_id]
  have hκ₀_inv := (isGroupInvariantKernel_iff (κ := κ₀)).2 fun g h ↦ hinv_aux P_V g h
  have hκ₁_inv := (isGroupInvariantKernel_iff (κ := κ₁)).2 fun g h ↦ hinv_aux Q_V g h
  have hfst_ne : ∀ (ν : Measure G) [IsProbabilityMeasure ν],
      ((Measure.dirac g0).prod ν).map φ ≠ ((Measure.dirac g1).prod ν).map φ := fun ν _ heq ↦ by
    have hfst : ∀ g, (((Measure.dirac g).prod ν).map φ).map Prod.fst = Measure.dirac g := fun g ↦ by
      rw [Measure.map_map measurable_fst hφ_meas]; simp [φ, Function.comp_def]
    have h1 := congrArg (fun m ↦ (m.map Prod.fst) {g0}) heq
    rw [hfst g0, hfst g1] at h1; simp [hg01.symm] at h1
  have hmarg_aux : ∀ (ν : Measure G) [IsProbabilityMeasure ν] (g : G),
      (((Measure.dirac g).prod ν).map φ).map V = ν := fun ν _ g ↦ by
    rw [Measure.map_map hV_meas hφ_meas, show V ∘ φ = Prod.snd by ext p; simp [V, φ],
      Measure.map_snd_prod, measure_univ, one_smul]
  have hP_V_marg : ∀ g, (κ₀ g).map V = P_V := fun g ↦ hmarg_aux P_V g
  have hQ_V_marg : ∀ g, (κ₁ g).map V = Q_V := fun g ↦ hmarg_aux Q_V g
  have hQP_ac : Q_V ≪ P_V := Measure.AbsolutelyContinuous.mk fun s _ hs0 ↦ by
    have h0 : g0 ∉ s := fun hm ↦
      (by simp [P_V] : P_V {g0} ≠ 0) (measure_mono_null (singleton_subset_iff.2 hm) hs0)
    simp [Q_V, h0]
  have hkl_fin : klDiv Q_V P_V ≠ ⊤ := klDiv_ne_top hQP_ac Integrable.of_finite
  have hkl_pos : 0 < (klDiv Q_V P_V).toReal := ENNReal.toReal_pos (fun h0 ↦ by
    have hval := congrArg (fun m : Measure G ↦ m {g1}) ((klDiv_eq_zero_iff (μ := Q_V)).1 h0)
    simp only [Q_V, P_V, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_singleton g1), indicator_of_mem (mem_singleton g1),
      indicator_of_notMem (show g0 ∉ ({g1} : Set G) from hg01),
      Pi.one_apply, mul_zero, zero_add, mul_one] at hval
    have hreal := congrArg ENNReal.toReal hval; norm_num at hreal) hkl_fin
  let eφ : (G × G) ≃ᵐ (G × G) :=
    { toFun := φ, invFun := fun p ↦ (p.1, p.1⁻¹ * p.2), left_inv := fun p ↦ by simp [φ]
      right_inv := fun p ↦ by simp [φ], measurable_toFun := hφ_meas
      measurable_invFun := measurable_of_countable _ }
  have hkl_dirac : klDiv (mixtureMeasure κ₁ (Measure.dirac g0))
      (mixtureMeasure κ₀ (Measure.dirac g0)) = klDiv Q_V P_V := by
    rw [mixtureMeasure_dirac, mixtureMeasure_dirac]
    change klDiv (((Measure.dirac g0).prod Q_V).map eφ) (((Measure.dirac g0).prod P_V).map eφ) = _
    rw [klDiv_map_measurableEquiv, Measure.klDiv_prod_right, measure_univ, one_mul]
  have hinf_eq : (⨅ (π₀ : Measure G) (_ : IsProbabilityMeasure π₀)
      (π₁ : Measure G) (_ : IsProbabilityMeasure π₁),
      klDiv (mixtureMeasure κ₁ π₁) (mixtureMeasure κ₀ π₀)) = klDiv Q_V P_V := by
    refine le_antisymm
      ((iInf₂_le_of_le (Measure.dirac g0) (inferInstance : IsProbabilityMeasure (Measure.dirac g0))
        (iInf₂_le (Measure.dirac g0)
          (inferInstance : IsProbabilityMeasure (Measure.dirac g0)))).trans hkl_dirac.le)
      (le_iInf₂ fun π₀ hπ₀ ↦ le_iInf₂ fun π₁ hπ₁ ↦ ?_)
    rw [← @map_mixtureMeasure_eq_of_forall _ _ _ _ _ _ κ₁ V hV_meas Q_V hQ_V_marg π₁ hπ₁,
      ← @map_mixtureMeasure_eq_of_forall _ _ _ _ _ _ κ₀ V hV_meas P_V hP_V_marg π₀ hπ₀]
    exact klDiv_map_le _ _ hV_meas
  obtain ⟨hgrow, hobj, _⟩ := ghk_theo1_simple_marginal κ₀ κ₁ V hV_meas
    P_V Q_V hP_V_marg hQ_V_marg hkl_fin hinf_eq
  let Tstar : G × G → ℝ := fun p ↦ (Q_V.rnDeriv P_V (V p)).toReal
  have hgrow_def := isGrowEStatistic_iff.1 hgrow
  have hnot_one : ¬ IsGrowEStatistic κ₀ κ₁ 1 := fun h1 ↦ by
    have hle := h1.growObjective_le hgrow_def.1 hgrow_def.2.1 hgrow_def.2.2.1
      ⟨0, by rintro _ ⟨_, rfl⟩; simp⟩ (Set.finite_range _).bddBelow
    have h1obj : growObjective κ₁ 1 = 0 := by simp [growObjective_def]
    linarith
  have hnot_two : ¬ IsCompositeEStatistic κ₀ (fun _ ↦ 2) := fun h2 ↦ by
    have hle := ((isCompositeEStatistic_iff.1 h2) g0).integral_le_one
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hle; norm_num at hle
  exact ⟨κ₀, κ₁, hκ₀_markov, hκ₁_markov, Tstar, hκ₀_inv, hκ₁_inv,
    ⟨g0, g1, hfst_ne P_V⟩, ⟨g0, g1, hfst_ne Q_V⟩,
    hgrow, (isRelGrowEStatistic_iff_isGrowEStatistic hκ₀_inv hκ₁_inv Tstar).2 hgrow,
    hobj.symm ▸ hkl_pos,
    fun g h ↦ oracleBestGrowth_eq_of_isGroupInvariantKernel hκ₀_inv hκ₁_inv g h,
    hnot_one, hnot_two⟩

end Papers.arxiv_2208_07610
