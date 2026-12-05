module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyang Song, Zheng Shi, Qingping Dou,
   Guanghua Yang, Yunfei Li, Shaodan Ma, "Outage Probability Analysis of HARQ-Aided Terahertz
   Communications", arXiv:2209.13638 (v1), https://arxiv.org/abs/2209.13638. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_13638.ChannelModel
public import Papers.arxiv_2209_13638.EnvelopeDistribution
public import Papers.arxiv_2209_13638.ChaseCombiningAlgebra

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# High-SNR Asymptotic Outage and Diversity Order for HARQ-CC

This module formalizes the high-SNR asymptotic outage probability (`\eqref{eqn:asy cc}`) and
diversity order (`\eqref{eqn:div_2}`) for HARQ with Chase combining (HARQ-CC) from
Section III-B.2 and Appendix B of `arXiv:2209.13638v1`
(`thz-harq_202107042109.tex`):

1. **Dirichlet simplex integral and squared-envelope density**:
   - `simplexSet`, `measurableSet_simplexSet`, and the exact Dirichlet simplex integral
     `integral_simplexSet_prod_rpow`.
   - `alphaMuPointingSqPdf` and `map_sq_alphaMuPointingMeasure` identifying the pushforward law
     of `|h_{pf,k}|^2` under `alphaMuPointingMeasure`.
2. **Rigorous high-SNR asymptotic outage probability
   (`tendsto_chaseCombiningOutageProb_div_asymptotic`)**:
   - Small-argument asymptotics of `alphaMuPointingSqPdf` in both regimes (`0 < α * μ - ϕ` and
     `α * μ - ϕ < 0`), combined with the `M`-fold product integral over the simplex to establish
     `\eqref{eqn:asy cc}`.
3. **Diversity order equality (`\eqref{eqn:div_2}`)**:
   - `hasDiversityOrder_chaseCombiningOutageProb` and `diversityOrder_chaseCombiningOutageProb`
     showing `d^{CC} = d^{Type-I}`.

## Main declarations

* `Papers.«arxiv-2209.13638».simplexSet`,
  `Papers.«arxiv-2209.13638».integral_simplexSet_prod_rpow`
* `Papers.«arxiv-2209.13638».alphaMuPointingSqPdf`,
  `Papers.«arxiv-2209.13638».map_sq_alphaMuPointingMeasure`
* `Papers.«arxiv-2209.13638».tendsto_chaseCombiningOutageProb_div_asymptotic`
* `Papers.«arxiv-2209.13638».hasDiversityOrder_chaseCombiningOutageProb`,
  `Papers.«arxiv-2209.13638».diversityOrder_chaseCombiningOutageProb`

## Source correspondence

* `thz-harq_202107042109.tex`:
  - `\eqref{eqn:asy cc}` (L236–238): `tendsto_chaseCombiningOutageProb_div_asymptotic`.
  - `\eqref{eqn:div_2}` (L253–258): `hasDiversityOrder_chaseCombiningOutageProb`,
    `diversityOrder_chaseCombiningOutageProb`.
  - `\eqref{eqn:cc_1}`–`\eqref{eqn:cc_int}` (L381–432): `simplexSet`,
    `integral_simplexSet_prod_rpow`, `alphaMuPointingSqPdf`, `map_sq_alphaMuPointingMeasure`,
    `tendsto_chaseCombiningOutageProb_div_asymptotic`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology Interval ENNReal Nat

namespace Papers.arxiv_2209_13638

/-! ### 1. Dirichlet Simplex Integral, Squared-Envelope Density, and High-SNR Asymptotic Outage -/

/-- Open `M`-dimensional simplex `{y : Fin M → ℝ | (∀ k, 0 < y k) ∧ ∑ k, y k < ε}`. -/
def simplexSet (M : ℕ) (ε : ℝ) : Set (Fin M → ℝ) :=
  {y : Fin M → ℝ | (∀ k : Fin M, 0 < y k) ∧ ∑ k : Fin M, y k < ε}

/-- Unfolding lemma for `simplexSet`. -/
theorem simplexSet_def (M : ℕ) (ε : ℝ) :
    simplexSet M ε = {y : Fin M → ℝ | (∀ k : Fin M, 0 < y k) ∧ ∑ k : Fin M, y k < ε} := by
  rfl

/-- Borel measurability of `simplexSet M ε`. -/
theorem measurableSet_simplexSet (M : ℕ) (ε : ℝ) : MeasurableSet (simplexSet M ε) := by
  rw [simplexSet_def, ofPred_and]
  refine MeasurableSet.inter ?_ ?_
  · rw [ofPred_forall]
    exact MeasurableSet.iInter fun k ↦ measurableSet_lt measurable_const (measurable_pi_apply k)
  · exact measurableSet_lt
      (Finset.measurable_sum Finset.univ fun k _ ↦ measurable_pi_apply k) measurable_const

private lemma lintegral_Ioo_rpow_mul_sub_rpow {p q s : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hs : 0 < s) :
    ∫⁻ t in Ioo (0 : ℝ) s, ENNReal.ofReal (t ^ (p - 1) * (s - t) ^ (q - 1)) =
      ENNReal.ofReal (s ^ (p + q - 1) * (Real.Gamma p * Real.Gamma q / Real.Gamma (p + q))) := by
  have hpC : (0 : ℝ) < (p : ℂ).re := by simpa using hp
  have hqC : (0 : ℝ) < (q : ℂ).re := by simpa using hq
  have hbeta := Complex.betaIntegral_scaled (p : ℂ) (q : ℂ) hs
  rw [Complex.betaIntegral_eq_Gamma_mul_div (p : ℂ) (q : ℂ) hpC hqC,
    intervalIntegral.integral_of_le hs.le, integral_Ioc_eq_integral_Ioo] at hbeta
  have hcongr :
      ∫ t in Ioo (0 : ℝ) s, (t : ℂ) ^ ((p : ℂ) - 1) * ((s : ℂ) - (t : ℂ)) ^ ((q : ℂ) - 1) =
        ∫ t in Ioo (0 : ℝ) s, ((t ^ (p - 1) * (s - t) ^ (q - 1) : ℝ) : ℂ) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have ht0 : 0 < t := ht.1
    have hst0 : 0 < s - t := sub_pos.2 ht.2
    simp only [Complex.ofReal_mul, Complex.ofReal_cpow ht0.le, Complex.ofReal_cpow hst0.le,
      Complex.ofReal_sub, Complex.ofReal_one]
  rw [hcongr] at hbeta
  change ∫ t in Ioo (0 : ℝ) s, (RCLike.ofReal (t ^ (p - 1) * (s - t) ^ (q - 1)) : ℂ) = _ at hbeta
  rw [integral_ofReal] at hbeta
  have hrhs :
      (s : ℂ) ^ ((p : ℂ) + (q : ℂ) - 1) *
          (Complex.Gamma (p : ℂ) * Complex.Gamma (q : ℂ) / Complex.Gamma ((p : ℂ) + (q : ℂ))) =
        ((s ^ (p + q - 1) * (Real.Gamma p * Real.Gamma q / Real.Gamma (p + q)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_cpow hs.le, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_one,
      Complex.Gamma_ofReal, Complex.Gamma_ofReal, ← Complex.ofReal_add, Complex.Gamma_ofReal]
  rw [hrhs] at hbeta
  have hreal : ∫ t in Ioo (0 : ℝ) s, t ^ (p - 1) * (s - t) ^ (q - 1) =
      s ^ (p + q - 1) * (Real.Gamma p * Real.Gamma q / Real.Gamma (p + q)) :=
    Complex.ofReal_inj.1 hbeta
  have hval_pos :
      0 < s ^ (p + q - 1) * (Real.Gamma p * Real.Gamma q / Real.Gamma (p + q)) := by
    have hGp : 0 < Real.Gamma p := Real.Gamma_pos_of_pos hp
    have hGq : 0 < Real.Gamma q := Real.Gamma_pos_of_pos hq
    have hGpq : 0 < Real.Gamma (p + q) := Real.Gamma_pos_of_pos (add_pos hp hq)
    positivity
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ (p - 1) * (s - t) ^ (q - 1)) (Ioo 0 s) :=
    Integrable.of_integral_ne_zero (by rw [hreal]; exact hval_pos.ne')
  rw [← hreal, ofReal_integral_eq_lintegral_ofReal hint]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (sub_pos.2 ht.2).le _)

private lemma lintegral_simplexSet_prod_rpow_mul_sub (M : ℕ) {p q ε : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hε : 0 < ε) :
    ∫⁻ y in simplexSet M ε,
        ENNReal.ofReal ((∏ k : Fin M, y k ^ (p - 1)) * (ε - ∑ k : Fin M, y k) ^ (q - 1)) =
      ENNReal.ofReal
        (Real.Gamma p ^ M * Real.Gamma q / Real.Gamma (p * (M : ℝ) + q) *
          ε ^ (p * (M : ℝ) + q - 1)) := by
  induction M generalizing q with
  | zero =>
    have huniv : simplexSet 0 ε = univ := by
      ext y
      simp [simplexSet_def, hε]
    rw [huniv, setLIntegral_univ]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, Finset.sum_empty, sub_zero,
      lintegral_const, pow_zero, Nat.cast_zero, mul_zero, zero_add]
    have hvol0 : (volume : Measure (Fin 0 → ℝ)) univ = 1 := by
      change Measure.pi (fun _ : Fin 0 ↦ (volume : Measure ℝ)) univ = 1
      rw [Measure.pi_of_empty, Measure.dirac_apply' _ MeasurableSet.univ,
        indicator_of_mem (mem_univ _), Pi.one_apply]
    rw [hvol0, mul_one, div_self (Real.Gamma_pos_of_pos hq).ne', one_mul]
  | succ M ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (M + 1) ↦ ℝ) 0
    have he : MeasurePreserving e.symm (volume.prod volume) volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (M + 1) ↦ ℝ) 0).symm
    let f : (Fin (M + 1) → ℝ) → ℝ≥0∞ :=
      (simplexSet (M + 1) ε).indicator fun y ↦
        ENNReal.ofReal
          ((∏ k : Fin (M + 1), y k ^ (p - 1)) * (ε - ∑ k : Fin (M + 1), y k) ^ (q - 1))
    have hf_meas : Measurable f := by
      refine Measurable.indicator ?_ (measurableSet_simplexSet (M + 1) ε)
      refine ENNReal.measurable_ofReal.comp (Measurable.mul ?_ ?_)
      · exact Finset.measurable_prod Finset.univ fun k _ ↦
          (measurable_pi_apply k).pow_const _
      · exact (measurable_const.sub
          (Finset.measurable_sum Finset.univ fun k _ ↦ measurable_pi_apply k)).pow_const _
    rw [← lintegral_indicator (measurableSet_simplexSet (M + 1) ε),
      ← he.lintegral_comp_emb e.symm.measurableEmbedding]
    change ∫⁻ a, (f ∘ e.symm) a ∂(volume.prod volume) = _
    rw [lintegral_prod_symm _ (hf_meas.comp e.symm.measurable).aemeasurable]
    change ∫⁻ z : Fin M → ℝ, (∫⁻ t : ℝ, f (e.symm (t, z))) = _
    have hinner : ∀ z : Fin M → ℝ,
        (∫⁻ t : ℝ, f (e.symm (t, z))) =
          (simplexSet M ε).indicator (fun z ↦
            ENNReal.ofReal (Real.Gamma p * Real.Gamma q / Real.Gamma (p + q)) *
              ENNReal.ofReal
                ((∏ k : Fin M, z k ^ (p - 1)) * (ε - ∑ k : Fin M, z k) ^ (p + q - 1))) z := by
      intro z
      have hcons : ∀ t : ℝ, e.symm (t, z) = Fin.cons t z := by
        intro t
        ext i
        refine Fin.cases ?_ ?_ i <;> simp [e]
      by_cases hz : z ∈ simplexSet M ε
      · rw [indicator_of_mem hz]
        have hs : 0 < ε - ∑ k : Fin M, z k := sub_pos.2 hz.2
        have hmem_iff :
            ∀ t : ℝ, Fin.cons t z ∈ simplexSet (M + 1) ε ↔ t ∈ Ioo 0 (ε - ∑ k, z k) := by
          intro t
          simp only [simplexSet_def, mem_ofPred_eq, Fin.forall_fin_succ, Fin.cons_zero,
            Fin.cons_succ, Fin.sum_univ_succ, mem_Ioo]
          constructor
          · rintro ⟨⟨ht0, _⟩, hsum⟩
            exact ⟨ht0, by linarith⟩
          · rintro ⟨ht0, hts⟩
            exact ⟨⟨ht0, hz.1⟩, by linarith⟩
        have hcongr_t : (fun t : ℝ ↦ f (e.symm (t, z))) =
            (Ioo 0 (ε - ∑ k, z k)).indicator (fun t : ℝ ↦
              ENNReal.ofReal (∏ k : Fin M, z k ^ (p - 1)) *
                ENNReal.ofReal (t ^ (p - 1) * ((ε - ∑ k, z k) - t) ^ (q - 1))) := by
          ext t
          rw [hcons]
          by_cases ht : t ∈ Ioo 0 (ε - ∑ k, z k)
          · dsimp [f]
            rw [indicator_of_mem ht, indicator_of_mem ((hmem_iff t).2 ht)]
            simp only [Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
            have hprod_nonneg : 0 ≤ ∏ k : Fin M, z k ^ (p - 1) :=
              Finset.prod_nonneg fun k _ ↦ Real.rpow_nonneg (hz.1 k).le _
            rw [← ENNReal.ofReal_mul hprod_nonneg]
            congr 1
            have hsub_eq : ε - (t + ∑ k, z k) = (ε - ∑ k, z k) - t := by ring
            rw [hsub_eq]
            ring
          · rw [indicator_of_notMem ht]
            dsimp [f]
            rw [indicator_of_notMem (mt (hmem_iff t).1 ht)]
        have hmeas_t : Measurable (fun t : ℝ ↦
            ENNReal.ofReal (t ^ (p - 1) * ((ε - ∑ k, z k) - t) ^ (q - 1))) :=
          ENNReal.measurable_ofReal.comp
            ((measurable_id.pow_const _).mul ((measurable_const.sub measurable_id).pow_const _))
        rw [hcongr_t, lintegral_indicator measurableSet_Ioo,
          lintegral_const_mul (ENNReal.ofReal (∏ k : Fin M, z k ^ (p - 1))) hmeas_t,
          lintegral_Ioo_rpow_mul_sub_rpow hp hq hs]
        have hprod_nonneg : 0 ≤ ∏ k : Fin M, z k ^ (p - 1) :=
          Finset.prod_nonneg fun k _ ↦ Real.rpow_nonneg (hz.1 k).le _
        have hconst_nonneg : 0 ≤ Real.Gamma p * Real.Gamma q / Real.Gamma (p + q) := by
          have := Real.Gamma_pos_of_pos hp
          have := Real.Gamma_pos_of_pos hq
          have := Real.Gamma_pos_of_pos (add_pos hp hq)
          positivity
        rw [← ENNReal.ofReal_mul hprod_nonneg, ← ENNReal.ofReal_mul hconst_nonneg]
        congr 1
        ring
      · rw [indicator_of_notMem hz]
        have hnot : ∀ t : ℝ, e.symm (t, z) ∉ simplexSet (M + 1) ε := by
          intro t hmem
          apply hz
          rw [hcons] at hmem
          simp only [simplexSet_def, mem_ofPred_eq, Fin.forall_fin_succ, Fin.cons_zero,
            Fin.cons_succ, Fin.sum_univ_succ] at hmem
          refine ⟨hmem.1.2, ?_⟩
          linarith [hmem.1.1, hmem.2]
        have hzero : (fun t : ℝ ↦ f (e.symm (t, z))) = 0 := by
          funext t
          dsimp [f]
          rw [indicator_of_notMem (hnot t)]
        rw [hzero]
        exact lintegral_zero
    simp_rw [hinner]
    have hmeas_z : Measurable (fun z : Fin M → ℝ ↦
        ENNReal.ofReal ((∏ k : Fin M, z k ^ (p - 1)) * (ε - ∑ k : Fin M, z k) ^ (p + q - 1))) :=
      ENNReal.measurable_ofReal.comp
        ((Finset.measurable_prod Finset.univ fun k _ ↦ (measurable_pi_apply k).pow_const _).mul
          ((measurable_const.sub
            (Finset.measurable_sum Finset.univ fun k _ ↦ measurable_pi_apply k)).pow_const _))
    rw [lintegral_indicator (measurableSet_simplexSet M ε),
      lintegral_const_mul (ENNReal.ofReal (Real.Gamma p * Real.Gamma q / Real.Gamma (p + q)))
        hmeas_z,
      ih (add_pos hp hq)]
    have hconst1 : 0 ≤ Real.Gamma p * Real.Gamma q / Real.Gamma (p + q) := by
      have := Real.Gamma_pos_of_pos hp
      have := Real.Gamma_pos_of_pos hq
      have := Real.Gamma_pos_of_pos (add_pos hp hq)
      positivity
    have hconst2 :
        0 ≤ Real.Gamma p ^ M * Real.Gamma (p + q) / Real.Gamma (p * (M : ℝ) + (p + q)) *
          ε ^ (p * (M : ℝ) + (p + q) - 1) := by
      have := Real.Gamma_pos_of_pos hp
      have := Real.Gamma_pos_of_pos (add_pos hp hq)
      have := Real.Gamma_pos_of_pos (show 0 < p * (M : ℝ) + (p + q) by positivity)
      positivity
    rw [← ENNReal.ofReal_mul hconst1]
    congr 1
    have hGpq_ne : Real.Gamma (p + q) ≠ 0 := (Real.Gamma_pos_of_pos (add_pos hp hq)).ne'
    have harg1 : p * (M : ℝ) + (p + q) = p * ((M + 1 : ℕ) : ℝ) + q := by
      push_cast
      ring
    rw [harg1, pow_succ]
    field_simp [hGpq_ne]

/-- **Dirichlet simplex integral**: for every `M : ℕ`, `0 < p`, and `0 < ε`,
`∫ y in {y : Fin M → ℝ | (∀ k, 0 < y k) ∧ ∑ k, y k < ε}, ∏ k, y k ^ (p - 1) =
  (Real.Gamma p) ^ M / Real.Gamma (p * M + 1) * ε ^ (p * M)`. -/
theorem integral_simplexSet_prod_rpow (M : ℕ) {p ε : ℝ} (hp : 0 < p) (hε : 0 < ε) :
    ∫ y in simplexSet M ε, ∏ k : Fin M, y k ^ (p - 1) =
      (Real.Gamma p) ^ M / Real.Gamma (p * (M : ℝ) + 1) * ε ^ (p * (M : ℝ)) := by
  have hlin := lintegral_simplexSet_prod_rpow_mul_sub M hp zero_lt_one hε
  simp only [sub_self, Real.rpow_zero, mul_one, Real.Gamma_one, add_sub_cancel_right] at hlin
  have hnonneg : 0 ≤ᵐ[volume.restrict (simplexSet M ε)] fun y : Fin M → ℝ ↦
      ∏ k : Fin M, y k ^ (p - 1) := by
    filter_upwards [ae_restrict_mem (measurableSet_simplexSet M ε)] with y hy
    exact Finset.prod_nonneg fun k _ ↦ Real.rpow_nonneg (hy.1 k).le _
  have hmeas : AEStronglyMeasurable (fun y : Fin M → ℝ ↦ ∏ k : Fin M, y k ^ (p - 1))
      (volume.restrict (simplexSet M ε)) :=
    (Finset.measurable_prod Finset.univ fun k _ ↦
      (measurable_pi_apply k).pow_const _).aestronglyMeasurable
  rw [integral_eq_lintegral_of_nonneg_ae hnonneg hmeas, hlin, ENNReal.toReal_ofReal]
  have := Real.Gamma_pos_of_pos hp
  have := Real.Gamma_pos_of_pos (show 0 < p * (M : ℝ) + 1 by positivity)
  positivity

/-- Probability density function `f_{|h_{pf,k}|^2}(y) = (1 / (2 √y)) f_{|h_{pf,k}|}(√y)` of
the squared channel envelope `Y_k = |h_{pf,k}|^2` on `(0, ∞)`, extended by `0` on `(-∞, 0]`. -/
def alphaMuPointingSqPdf (α μ ϕ S_0 h_hat y : ℝ) : ℝ :=
  if 0 < y then
    (1 / (2 * Real.sqrt y)) * alphaMuPointingPdf α μ ϕ S_0 h_hat (Real.sqrt y)
  else 0

/-- Unfolding lemma for `alphaMuPointingSqPdf`. -/
theorem alphaMuPointingSqPdf_def (α μ ϕ S_0 h_hat y : ℝ) :
    alphaMuPointingSqPdf α μ ϕ S_0 h_hat y =
      if 0 < y then
        (1 / (2 * Real.sqrt y)) * alphaMuPointingPdf α μ ϕ S_0 h_hat (Real.sqrt y)
      else 0 := by
  rfl

/-- Evaluation of `alphaMuPointingSqPdf` on `(0, ∞)`. -/
@[simp]
theorem alphaMuPointingSqPdf_of_pos (α μ ϕ S_0 h_hat : ℝ) {y : ℝ} (hy : 0 < y) :
    alphaMuPointingSqPdf α μ ϕ S_0 h_hat y =
      (1 / (2 * Real.sqrt y)) * alphaMuPointingPdf α μ ϕ S_0 h_hat (Real.sqrt y) := by
  rw [alphaMuPointingSqPdf_def]
  exact ite_eq_left hy

/-- Vanishing of `alphaMuPointingSqPdf` on `(-∞, 0]`. -/
@[simp]
theorem alphaMuPointingSqPdf_of_nonpos (α μ ϕ S_0 h_hat : ℝ) {y : ℝ} (hy : y ≤ 0) :
    alphaMuPointingSqPdf α μ ϕ S_0 h_hat y = 0 := by
  rw [alphaMuPointingSqPdf_def]
  exact ite_eq_right (not_lt.2 hy)

/-- Nonnegativity of `alphaMuPointingSqPdf` for positive parameters. -/
theorem alphaMuPointingSqPdf_nonneg {α μ ϕ S_0 h_hat : ℝ} (hμ : 0 < μ) (hϕ : 0 < ϕ)
    (hS : 0 < S_0) (hh : 0 < h_hat) (y : ℝ) :
    0 ≤ alphaMuPointingSqPdf α μ ϕ S_0 h_hat y := by
  rcases le_or_gt y 0 with hy | hy
  · rw [alphaMuPointingSqPdf_of_nonpos _ _ _ _ _ hy]
  · rw [alphaMuPointingSqPdf_of_pos _ _ _ _ _ hy]
    have h1 := alphaMuPointingPdf_nonneg (α := α) hμ hϕ hS hh (Real.sqrt y)
    have h2 : 0 < Real.sqrt y := Real.sqrt_pos.2 hy
    positivity

/-- Borel measurability of `alphaMuPointingSqPdf` for positive parameters. -/
theorem measurable_alphaMuPointingSqPdf {α μ ϕ S_0 h_hat : ℝ}
    (hμ : 0 < μ) (hS : 0 < S_0) (hh : 0 < h_hat) :
    Measurable (alphaMuPointingSqPdf α μ ϕ S_0 h_hat) := by
  have hsqrt : Measurable Real.sqrt := Real.continuous_sqrt.measurable
  have h1 : Measurable (fun y : ℝ ↦
      (1 / (2 * Real.sqrt y)) * alphaMuPointingPdf α μ ϕ S_0 h_hat (Real.sqrt y)) :=
    (measurable_const.div (measurable_const.mul hsqrt)).mul
      ((measurable_alphaMuPointingPdf hμ hS hh).comp hsqrt)
  exact h1.ite measurableSet_Ioi measurable_const

/-- Pushforward of `alphaMuPointingMeasure` under `x ↦ x ^ 2` has density
`alphaMuPointingSqPdf` with respect to Lebesgue measure on `ℝ`. -/
theorem map_sq_alphaMuPointingMeasure (α μ ϕ S_0 h_hat : ℝ) :
    (alphaMuPointingMeasure α μ ϕ S_0 h_hat).map (fun x : ℝ ↦ x ^ 2) =
      volume.withDensity fun y : ℝ ↦ ENNReal.ofReal (alphaMuPointingSqPdf α μ ϕ S_0 h_hat y) := by
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply (by fun_prop) hs, withDensity_apply _ hs]
  have hpre_split : (fun x : ℝ ↦ x ^ 2) ⁻¹' s =
      (((fun x : ℝ ↦ x ^ 2) ⁻¹' s) ∩ Iic 0) ∪ (((fun x : ℝ ↦ x ^ 2) ⁻¹' s) ∩ Ioi 0) :=
    (inter_union_compl _ _).symm.trans (by rw [compl_Iic])
  have hdisj : Disjoint (((fun x : ℝ ↦ x ^ 2) ⁻¹' s) ∩ Iic 0)
      (((fun x : ℝ ↦ x ^ 2) ⁻¹' s) ∩ Ioi 0) :=
    Disjoint.mono inter_subset_right inter_subset_right (Set.Iic_disjoint_Ioi le_rfl)
  have hnull :
      alphaMuPointingMeasure α μ ϕ S_0 h_hat (((fun x : ℝ ↦ x ^ 2) ⁻¹' s) ∩ Iic 0) = 0 :=
    measure_mono_null inter_subset_right (alphaMuPointingMeasure_Iic_zero α μ ϕ S_0 h_hat)
  have hsqrt_img : Real.sqrt '' (s ∩ Ioi 0) = ((fun x : ℝ ↦ x ^ 2) ⁻¹' s) ∩ Ioi 0 := by
    ext x
    simp only [mem_image, mem_inter_iff, mem_Ioi, mem_preimage]
    constructor
    · rintro ⟨y, ⟨hys, hy0⟩, rfl⟩
      exact ⟨by rwa [Real.sq_sqrt hy0.le], Real.sqrt_pos.2 hy0⟩
    · rintro ⟨hx2, hx0⟩
      exact ⟨x ^ 2, ⟨hx2, sq_pos_of_pos hx0⟩, Real.sqrt_sq hx0.le⟩
  have hsqrt_meas : MeasurableSet (Real.sqrt '' (s ∩ Ioi 0)) := by
    rw [hsqrt_img]
    exact (hs.preimage (by fun_prop)).inter measurableSet_Ioi
  rw [hpre_split,
    measure_union hdisj ((hs.preimage (by fun_prop)).inter measurableSet_Ioi),
    hnull, zero_add, ← hsqrt_img, alphaMuPointingMeasure_def,
    withDensity_apply _ hsqrt_meas]
  have hderiv : ∀ y ∈ s ∩ Ioi (0 : ℝ),
      HasDerivWithinAt Real.sqrt (1 / (2 * Real.sqrt y)) (s ∩ Ioi 0) y := by
    intro y hy
    have hy0 : 0 < y := hy.2
    have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * Real.sqrt y) (Real.sqrt y) := by
      simpa using (hasDerivAt_pow 2 (Real.sqrt y))
    have hinv : HasDerivAt Real.sqrt (2 * Real.sqrt y)⁻¹ y :=
      hsq.of_local_left_inverse Real.continuous_sqrt.continuousAt
        (mul_pos two_pos (Real.sqrt_pos.2 hy0)).ne'
        (Eventually.mono (Ioi_mem_nhds hy0) fun t ht ↦ Real.sq_sqrt ht.le)
    rw [← one_div] at hinv
    exact hinv.hasDerivWithinAt
  rw [lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn (hs.inter measurableSet_Ioi) hderiv
    (Real.sqrt_monotone.monotoneOn _)]
  have hcongr_pos :
      ∫⁻ y in s ∩ Ioi 0,
          ENNReal.ofReal (1 / (2 * Real.sqrt y)) *
            ENNReal.ofReal (alphaMuPointingPdf α μ ϕ S_0 h_hat (Real.sqrt y)) =
        ∫⁻ y in s ∩ Ioi 0, ENNReal.ofReal (alphaMuPointingSqPdf α μ ϕ S_0 h_hat y) := by
    refine setLIntegral_congr_fun (hs.inter measurableSet_Ioi) fun y hy ↦ ?_
    have hsqrt_pos : 0 < Real.sqrt y := Real.sqrt_pos.2 hy.2
    rw [← ENNReal.ofReal_mul (by positivity), alphaMuPointingSqPdf_of_pos _ _ _ _ _ hy.2]
  rw [hcongr_pos]
  have hs_split : s = (s ∩ Ioi 0) ∪ (s \ Ioi 0) := (inter_union_sdiff s (Ioi 0)).symm
  have hs_disj : Disjoint (s ∩ Ioi 0) (s \ Ioi 0) := disjoint_inf_sdiff
  have hs_rest :
      ∫⁻ y in s \ Ioi 0, ENNReal.ofReal (alphaMuPointingSqPdf α μ ϕ S_0 h_hat y) = 0 := by
    refine setLIntegral_eq_zero (hs.diff measurableSet_Ioi) fun y hy ↦ ?_
    rw [alphaMuPointingSqPdf_of_nonpos _ _ _ _ _ (not_lt.1 hy.2), Pi.zero_apply,
      ENNReal.ofReal_zero]
  conv_rhs =>
    rw [hs_split, lintegral_union (hs.diff measurableSet_Ioi) hs_disj, hs_rest, add_zero]

private lemma pi_withDensity_apply (M : ℕ) {w : ℝ → ℝ} (hw_meas : Measurable w)
    (hw_nonneg : ∀ y, 0 ≤ w y)
    (hprob : IsProbabilityMeasure (volume.withDensity fun y ↦ ENNReal.ofReal (w y)))
    {S : Set (Fin M → ℝ)} (hS : MeasurableSet S) :
    Measure.pi (fun _ : Fin M ↦ volume.withDensity fun y ↦ ENNReal.ofReal (w y)) S =
      ∫⁻ y in S, ENNReal.ofReal (∏ k : Fin M, w (y k)) := by
  let ν : Measure ℝ := volume.withDensity fun y ↦ ENNReal.ofReal (w y)
  have hν_prob : IsProbabilityMeasure ν := hprob
  induction M with
  | zero =>
    rw [Measure.pi_of_empty, Measure.dirac_apply' _ hS,
      ← lintegral_indicator hS]
    by_cases h0 : (Fin.elim0 : Fin 0 → ℝ) ∈ S
    · have huniv : S = univ := by
        ext y
        simp [Subsingleton.elim y Fin.elim0, h0]
      subst huniv
      simp only [indicator_univ, Pi.one_apply, Finset.univ_eq_empty, Finset.prod_empty,
        ENNReal.ofReal_one, lintegral_const]
      change 1 = 1 * Measure.pi (fun _ : Fin 0 ↦ (volume : Measure ℝ)) univ
      rw [Measure.pi_of_empty, Measure.dirac_apply' _ MeasurableSet.univ,
        indicator_of_mem (mem_univ _), Pi.one_apply, mul_one]
    · have hemp : S = ∅ := by
        ext y
        simp [Subsingleton.elim y Fin.elim0, h0]
      subst hemp
      simp
  | succ M ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (M + 1) ↦ ℝ) 0
    have he : MeasurePreserving e.symm (ν.prod (Measure.pi fun _ : Fin M ↦ ν))
        (Measure.pi fun _ : Fin (M + 1) ↦ ν) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (M + 1) ↦ ν) 0).symm
    have hprod_meas : Measurable (fun y : Fin M → ℝ ↦ ∏ k : Fin M, w (y k)) :=
      Finset.measurable_prod Finset.univ fun k _ ↦ hw_meas.comp (measurable_pi_apply k)
    have hS_prod : MeasurableSet (e.symm ⁻¹' S) := e.symm.measurable hS
    rw [← he.measure_preimage hS.nullMeasurableSet, Measure.prod_apply hS_prod]
    have hslice : ∀ t : ℝ,
        Measure.pi (fun _ : Fin M ↦ ν) (Prod.mk t ⁻¹' (e.symm ⁻¹' S)) =
          ∫⁻ z : Fin M → ℝ, (e.symm ⁻¹' S).indicator
            (fun p : ℝ × (Fin M → ℝ) ↦ ENNReal.ofReal (∏ k : Fin M, w (p.2 k))) (t, z) := by
      intro t
      have hm_t : MeasurableSet (Prod.mk t ⁻¹' (e.symm ⁻¹' S)) :=
        hS_prod.preimage measurable_prodMk_left
      rw [ih hm_t, ← lintegral_indicator hm_t]
      rfl
    simp_rw [hslice]
    have hw_enn_meas : Measurable (fun t : ℝ ↦ ENNReal.ofReal (w t)) :=
      ENNReal.measurable_ofReal.comp hw_meas
    have hinner_meas :
        Measurable (fun x : ℝ ↦ ∫⁻ z : Fin M → ℝ, (e.symm ⁻¹' S).indicator
          (fun p : ℝ × (Fin M → ℝ) ↦ ENNReal.ofReal (∏ k : Fin M, w (p.2 k))) (x, z)) :=
      Measurable.lintegral_prod_right' (Measurable.indicator
        (ENNReal.measurable_ofReal.comp (hprod_meas.comp measurable_snd)) hS_prod)
    change ∫⁻ x : ℝ, (∫⁻ z : Fin M → ℝ, (e.symm ⁻¹' S).indicator
        (fun p : ℝ × (Fin M → ℝ) ↦ ENNReal.ofReal (∏ k : Fin M, w (p.2 k))) (x, z))
      ∂(volume.withDensity fun t : ℝ ↦ ENNReal.ofReal (w t)) = _
    rw [lintegral_withDensity_eq_lintegral_mul volume hw_enn_meas hinner_meas]
    have hpull : ∀ t : ℝ,
        ENNReal.ofReal (w t) *
          ∫⁻ z : Fin M → ℝ, (e.symm ⁻¹' S).indicator
            (fun p : ℝ × (Fin M → ℝ) ↦ ENNReal.ofReal (∏ k : Fin M, w (p.2 k))) (t, z) =
        ∫⁻ z : Fin M → ℝ, (e.symm ⁻¹' S).indicator
          (fun p : ℝ × (Fin M → ℝ) ↦
            ENNReal.ofReal (∏ k : Fin (M + 1), w (e.symm p k)))
          (t, z) := by
      intro t
      have hmeas_slice :
          Measurable (fun z : Fin M → ℝ ↦ (e.symm ⁻¹' S).indicator
            (fun p : ℝ × (Fin M → ℝ) ↦ ENNReal.ofReal (∏ k : Fin M, w (p.2 k))) (t, z)) :=
        ((ENNReal.measurable_ofReal.comp
          (hprod_meas.comp measurable_snd)).indicator hS_prod).comp measurable_prodMk_left
      rw [← lintegral_const_mul (ENNReal.ofReal (w t)) hmeas_slice]
      congr 1
      ext z
      by_cases hz : (t, z) ∈ e.symm ⁻¹' S
      · rw [indicator_of_mem hz, indicator_of_mem hz,
          ← ENNReal.ofReal_mul (hw_nonneg t)]
        congr 1
        have hcons : e.symm (t, z) = Fin.cons t z := by
          ext i
          refine Fin.cases ?_ ?_ i <;> simp [e]
        rw [hcons, Fin.prod_univ_succ, Fin.cons_zero]
        simp only [Fin.cons_succ]
      · rw [indicator_of_notMem hz, indicator_of_notMem hz, mul_zero]
    change ∫⁻ t : ℝ, (ENNReal.ofReal (w t) *
        ∫⁻ z : Fin M → ℝ, (e.symm ⁻¹' S).indicator
          (fun p : ℝ × (Fin M → ℝ) ↦ ENNReal.ofReal (∏ k : Fin M, w (p.2 k))) (t, z)) = _
    simp_rw [hpull]
    have hvol_mp : MeasurePreserving e.symm (volume.prod volume) volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (M + 1) ↦ ℝ) 0).symm
    have hprod_all_meas :
        Measurable ((e.symm ⁻¹' S).indicator fun p : ℝ × (Fin M → ℝ) ↦
          ENNReal.ofReal (∏ k : Fin (M + 1), w (e.symm p k))) :=
      (ENNReal.measurable_ofReal.comp
        ((Finset.measurable_prod Finset.univ fun k _ ↦
          hw_meas.comp (measurable_pi_apply k)).comp e.symm.measurable)).indicator hS_prod
    rw [← lintegral_prod _ hprod_all_meas.aemeasurable]
    change ∫⁻ z : ℝ × (Fin M → ℝ),
        S.indicator (fun y : Fin (M + 1) → ℝ ↦ ENNReal.ofReal (∏ k : Fin (M + 1), w (y k)))
          (e.symm z) ∂(volume.prod volume) = _
    rw [hvol_mp.lintegral_comp_emb e.symm.measurableEmbedding, lintegral_indicator hS]

private lemma tendsto_rpow_mul_upperIncompleteGamma_neg_zero {b : ℝ} (hb : 0 < b) :
    Tendsto (fun u : ℝ ↦ u ^ b * Real.upperIncompleteGamma (-b) u) (𝓝[>] 0) (𝓝 (1 / b)) := by
  let θ : ℝ := min (b / 2) 1
  have hθ_pos : 0 < θ := lt_min (half_pos hb) zero_lt_one
  have hθ_le_one : θ ≤ 1 := min_le_right _ _
  have hθ_lt_b : θ < b := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hb)
  have hbθ : 0 < b - θ := sub_pos.2 hθ_lt_b
  let C : ℝ := Real.upperIncompleteGamma (-b) 1
  have hbounds : ∀ u ∈ Ioo (0 : ℝ) 1,
      (1 - u ^ b) / b - (u ^ θ - u ^ b) / (b - θ) + u ^ b * C ≤
        u ^ b * Real.upperIncompleteGamma (-b) u ∧
      u ^ b * Real.upperIncompleteGamma (-b) u ≤
        (1 - u ^ b) / b + u ^ b * C := by
    intro u hu
    have hu0 : 0 < u := hu.1
    have hu1 : u < 1 := hu.2
    have hsplit : Real.upperIncompleteGamma (-b) u =
        (∫ t in Ioc u 1, t ^ (-b - 1) * Real.exp (-t)) + C := by
      dsimp [C]
      rw [Real.upperIncompleteGamma_eq_integral hu0.le,
        Real.upperIncompleteGamma_eq_integral zero_le_one,
        ← Ioc_union_Ioi_eq_Ioi hu1.le,
        setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
          ((Real.integrableOn_rpow_mul_exp_neg_Ioi hu0).mono_set Ioc_subset_Ioi_self)
          (Real.integrableOn_rpow_mul_exp_neg_Ioi zero_lt_one)]
    have hpow_int : ∫ t in Ioc u 1, t ^ (-b - 1) = (1 - u ^ (-b)) / (-b) := by
      have hu_not_mem : (0 : ℝ) ∉ Set.uIcc u 1 := by
        rw [Set.uIcc_of_le hu1.le]
        simp [hu0.not_ge]
      rw [← intervalIntegral.integral_of_le hu1.le,
        integral_rpow (Or.inr ⟨by linarith, hu_not_mem⟩), Real.one_rpow]
      ring_nf
    have hpow_θ_int : ∫ t in Ioc u 1, t ^ (-b - 1 + θ) = (1 - u ^ (-b + θ)) / (-b + θ) := by
      have hu_not_mem : (0 : ℝ) ∉ Set.uIcc u 1 := by
        rw [Set.uIcc_of_le hu1.le]
        simp [hu0.not_ge]
      rw [← intervalIntegral.integral_of_le hu1.le,
        integral_rpow (Or.inr ⟨by linarith, hu_not_mem⟩), Real.one_rpow]
      ring_nf
    have hint1 : IntegrableOn (fun t : ℝ ↦ t ^ (-b - 1)) (Ioc u 1) := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hu1.le]
      refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
      rw [Set.uIcc_of_le hu1.le] at ht
      exact (continuousAt_id.rpow_const (Or.inl (hu0.trans_le ht.1).ne')).continuousWithinAt
    have hint2 : IntegrableOn (fun t : ℝ ↦ t ^ (-b - 1 + θ)) (Ioc u 1) := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hu1.le]
      refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
      rw [Set.uIcc_of_le hu1.le] at ht
      exact (continuousAt_id.rpow_const (Or.inl (hu0.trans_le ht.1).ne')).continuousWithinAt
    have hint_exp : IntegrableOn (fun t : ℝ ↦ t ^ (-b - 1) * Real.exp (-t)) (Ioc u 1) :=
      (Real.integrableOn_rpow_mul_exp_neg_Ioi hu0).mono_set Ioc_subset_Ioi_self
    have hupper_int :
        ∫ t in Ioc u 1, t ^ (-b - 1) * Real.exp (-t) ≤ (1 - u ^ (-b)) / (-b) := by
      rw [← hpow_int]
      refine setIntegral_mono_on hint_exp hint1 measurableSet_Ioc fun t ht ↦ ?_
      have ht0 : 0 < t := hu0.trans ht.1
      have hexp : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      simpa using mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg ht0.le _)
    have hlower_int :
        (1 - u ^ (-b)) / (-b) - (1 - u ^ (-b + θ)) / (-b + θ) ≤
          ∫ t in Ioc u 1, t ^ (-b - 1) * Real.exp (-t) := by
      rw [← hpow_int, ← hpow_θ_int, ← integral_sub hint1 hint2]
      refine setIntegral_mono_on (hint1.sub hint2) hint_exp measurableSet_Ioc fun t ht ↦ ?_
      have ht0 : 0 < t := hu0.trans ht.1
      have ht1 : t ≤ 1 := ht.2
      have h1mt : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
      have htθ : t ≤ t ^ θ := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge ht0 ht1 hθ_le_one
      have hpow_split : t ^ (-b - 1 + θ) = t ^ (-b - 1) * t ^ θ := by
        rw [Real.rpow_add ht0]
      calc
        t ^ (-b - 1) - t ^ (-b - 1 + θ)
          = t ^ (-b - 1) * (1 - t ^ θ) := by rw [hpow_split]; ring
        _ ≤ t ^ (-b - 1) * (1 - t) :=
            mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg ht0.le _)
        _ ≤ t ^ (-b - 1) * Real.exp (-t) :=
            mul_le_mul_of_nonneg_left h1mt (Real.rpow_nonneg ht0.le _)
    have hub_pos : 0 < u ^ b := Real.rpow_pos_of_pos hu0 _
    have halg1 : u ^ b * ((1 - u ^ (-b)) / (-b)) = (1 - u ^ b) / b := by
      have : u ^ b * u ^ (-b) = 1 := by
        rw [← Real.rpow_add hu0, add_neg_cancel, Real.rpow_zero]
      field_simp [hb.ne']
      linarith
    have halg2 : u ^ b * ((1 - u ^ (-b + θ)) / (-b + θ)) = (u ^ θ - u ^ b) / (b - θ) := by
      have hneg_bθ : -b + θ ≠ 0 := by linarith
      have hpow_eq : u ^ b * u ^ (-b + θ) = u ^ θ := by
        rw [← Real.rpow_add hu0, add_neg_cancel_left]
      field_simp [hbθ.ne', hneg_bθ]
      calc
        u ^ b * (1 - u ^ (-b + θ)) * (b - θ)
          = (u ^ b - u ^ b * u ^ (-b + θ)) * (b - θ) := by ring
        _ = (u ^ b - u ^ θ) * (b - θ) := by rw [hpow_eq]
        _ = (-b + θ) * (u ^ θ - u ^ b) := by ring
    rw [hsplit, mul_add]
    refine ⟨?_, ?_⟩
    · have h1 := mul_le_mul_of_nonneg_left hlower_int hub_pos.le
      rw [mul_sub, halg1, halg2] at h1
      linarith
    · have h1 := mul_le_mul_of_nonneg_left hupper_int hub_pos.le
      rw [halg1] at h1
      linarith
  have h_u_rpow : ∀ {r : ℝ}, 0 < r → Tendsto (fun u : ℝ ↦ u ^ r) (𝓝[>] 0) (𝓝 0) := by
    intro r hr
    have hc := (Real.continuousAt_rpow_const 0 r (Or.inr hr.le)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa [Real.zero_rpow hr.ne'] using hc
  have hlim_rhs : Tendsto (fun u : ℝ ↦ (1 - u ^ b) / b + u ^ b * C) (𝓝[>] 0) (𝓝 (1 / b)) := by
    have h := (((tendsto_const_nhds (x := (1 : ℝ))).sub (h_u_rpow hb)).div_const b).add
      ((h_u_rpow hb).mul_const C)
    simpa using h
  have hlim_lhs :
      Tendsto (fun u : ℝ ↦ (1 - u ^ b) / b - (u ^ θ - u ^ b) / (b - θ) + u ^ b * C)
        (𝓝[>] 0) (𝓝 (1 / b)) := by
    have h := ((((tendsto_const_nhds (x := (1 : ℝ))).sub (h_u_rpow hb)).div_const b).sub
      (((h_u_rpow hθ_pos).sub (h_u_rpow hb)).div_const (b - θ))).add
      ((h_u_rpow hb).mul_const C)
    simpa using h
  have hIoo : Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT zero_lt_one
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_lhs hlim_rhs
    (eventually_of_mem hIoo fun u hu ↦ (hbounds u hu).1)
    (eventually_of_mem hIoo fun u hu ↦ (hbounds u hu).2)

private lemma half_inv_rpow_mul_rpow {y ϕ : ℝ} (hy0 : 0 < y) :
    1 / (2 * y ^ (1 / 2 : ℝ)) * (y ^ (1 / 2 : ℝ)) ^ (ϕ - 1) = (1 / 2) * y ^ (ϕ / 2 - 1) := by
  have h1 : (y ^ (1 / 2 : ℝ))⁻¹ = y ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_neg hy0.le]
  have h2 : (y ^ (1 / 2 : ℝ)) ^ (ϕ - 1) = y ^ ((1 / 2 : ℝ) * (ϕ - 1)) := by
    rw [← Real.rpow_mul hy0.le]
  calc
    1 / (2 * y ^ (1 / 2 : ℝ)) * (y ^ (1 / 2 : ℝ)) ^ (ϕ - 1)
      = (1 / 2) * ((y ^ (1 / 2 : ℝ))⁻¹ * (y ^ (1 / 2 : ℝ)) ^ (ϕ - 1)) := by ring
    _ = (1 / 2) * (y ^ (-(1 / 2 : ℝ)) * y ^ ((1 / 2 : ℝ) * (ϕ - 1))) := by rw [h1, h2]
    _ = (1 / 2) * y ^ (ϕ / 2 - 1) := by
        rw [← Real.rpow_add hy0]; congr 2; ring

private lemma sq_rpow_half_mul_eq_abs_rpow (x s : ℝ) :
    (x ^ 2) ^ (s / 2) = |x| ^ s := by
  have h1 : x ^ 2 = |x| ^ (2 : ℝ) := by norm_cast; exact (sq_abs x).symm
  rw [h1, ← Real.rpow_mul (abs_nonneg x)]
  congr 1
  ring

private lemma tendsto_alphaMuPointingSqPdf_div_of_pos {α μ ϕ S_0 h_hat : ℝ}
    (hα : 0 < α) (hμ : 0 < μ) (hϕ : 0 < ϕ) (hS : 0 < S_0) (hh : 0 < h_hat)
    (hdom : 0 < α * μ - ϕ) :
    Tendsto
      (fun y : ℝ ↦
        alphaMuPointingSqPdf α μ ϕ S_0 h_hat y /
          ((μ ^ (ϕ / α) * Real.Gamma ((α * μ - ϕ) / α) /
              (S_0 ^ ϕ * h_hat ^ ϕ * Real.Gamma μ)) *
            (ϕ / 2) * y ^ (ϕ / 2 - 1)))
      (𝓝[>] 0) (𝓝 1) := by
  let a : ℝ := (α * μ - ϕ) / α
  have ha : 0 < a := div_pos hdom hα
  let k : ℝ := μ / (S_0 ^ α * h_hat ^ α)
  have hk : 0 < k := by positivity
  have heq : ∀ y ∈ Ioi (0 : ℝ),
      alphaMuPointingSqPdf α μ ϕ S_0 h_hat y /
          ((μ ^ (ϕ / α) * Real.Gamma ((α * μ - ϕ) / α) /
              (S_0 ^ ϕ * h_hat ^ ϕ * Real.Gamma μ)) *
            (ϕ / 2) * y ^ (ϕ / 2 - 1)) =
        Real.upperIncompleteGamma a (k * y ^ (α / 2)) / Real.Gamma a := by
    intro y hy0
    rw [alphaMuPointingSqPdf_of_pos _ _ _ _ _ hy0,
      alphaMuPointingPdf_of_pos _ _ _ _ _ (Real.sqrt_pos.2 hy0), Real.sqrt_eq_rpow,
      show μ * (y ^ (1 / 2 : ℝ)) ^ α / (S_0 ^ α * h_hat ^ α) = k * y ^ (α / 2) by
        dsimp [k]
        rw [← Real.rpow_mul hy0.le, show (1 / 2 : ℝ) * α = α / 2 by ring]
        ring]
    have hGμ_ne : Real.Gamma μ ≠ 0 := (Real.Gamma_pos_of_pos hμ).ne'
    have hGa_ne : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
    have hS_ne : S_0 ^ ϕ ≠ 0 := (Real.rpow_pos_of_pos hS _).ne'
    have hh_ne : h_hat ^ ϕ ≠ 0 := (Real.rpow_pos_of_pos hh _).ne'
    have hϕ_ne : ϕ ≠ 0 := hϕ.ne'
    have hy_ne : y ^ (ϕ / 2 - 1) ≠ 0 := (Real.rpow_pos_of_pos hy0 _).ne'
    have hμ_ne : μ ^ (ϕ / α) ≠ 0 := (Real.rpow_pos_of_pos hμ _).ne'
    calc
      1 / (2 * y ^ (1 / 2 : ℝ)) *
            (ϕ * μ ^ (ϕ / α) * (y ^ (1 / 2 : ℝ)) ^ (ϕ - 1) /
              (S_0 ^ ϕ * h_hat ^ ϕ * Real.Gamma μ) *
              Real.upperIncompleteGamma ((α * μ - ϕ) / α) (k * y ^ (α / 2))) /
          (μ ^ (ϕ / α) * Real.Gamma ((α * μ - ϕ) / α) /
              (S_0 ^ ϕ * h_hat ^ ϕ * Real.Gamma μ) *
            (ϕ / 2) * y ^ (ϕ / 2 - 1))
        = ((1 / (2 * y ^ (1 / 2 : ℝ)) * (y ^ (1 / 2 : ℝ)) ^ (ϕ - 1)) *
            (ϕ * μ ^ (ϕ / α) / (S_0 ^ ϕ * h_hat ^ ϕ * Real.Gamma μ) *
              Real.upperIncompleteGamma a (k * y ^ (α / 2)))) /
          (μ ^ (ϕ / α) * Real.Gamma a /
              (S_0 ^ ϕ * h_hat ^ ϕ * Real.Gamma μ) *
            (ϕ / 2) * y ^ (ϕ / 2 - 1)) := by dsimp [a]; ring
      _ = ((1 / 2) * y ^ (ϕ / 2 - 1) *
            (ϕ * μ ^ (ϕ / α) / (S_0 ^ ϕ * h_hat ^ ϕ * Real.Gamma μ) *
              Real.upperIncompleteGamma a (k * y ^ (α / 2)))) /
          (μ ^ (ϕ / α) * Real.Gamma a /
              (S_0 ^ ϕ * h_hat ^ ϕ * Real.Gamma μ) *
            (ϕ / 2) * y ^ (ϕ / 2 - 1)) := by rw [half_inv_rpow_mul_rpow hy0]
      _ = Real.upperIncompleteGamma a (k * y ^ (α / 2)) / Real.Gamma a := by
          field_simp [hGμ_ne, hGa_ne, hS_ne, hh_ne, hϕ_ne, hy_ne, hμ_ne]
          simp [(Real.rpow_pos_of_pos hy0 _).ne']
  have h_u0 : Tendsto (fun y : ℝ ↦ k * y ^ (α / 2)) (𝓝[>] 0) (𝓝 0) := by
    have hc :=
      (Real.continuousAt_rpow_const 0 (α / 2) (Or.inr (half_pos hα).le)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa [Real.zero_rpow (half_pos hα).ne'] using hc.const_mul k
  have hlim :
      Tendsto (fun y : ℝ ↦ Real.upperIncompleteGamma a (k * y ^ (α / 2)) / Real.Gamma a)
        (𝓝[>] 0) (𝓝 1) := by
    have hcont :=
      ((Real.continuous_upperIncompleteGamma ha).continuousAt.tendsto.comp h_u0).div_const
        (Real.Gamma a)
    rwa [Real.upperIncompleteGamma_zero_right ha,
      div_self (Real.Gamma_pos_of_pos ha).ne'] at hcont
  exact hlim.congr' (eventually_of_mem self_mem_nhdsWithin fun y hy ↦ (heq y hy).symm)

private lemma tendsto_alphaMuPointingSqPdf_div_of_neg {α μ ϕ S_0 h_hat : ℝ}
    (hα : 0 < α) (hμ : 0 < μ) (hϕ : 0 < ϕ) (hS : 0 < S_0) (hh : 0 < h_hat)
    (hdom : α * μ - ϕ < 0) :
    Tendsto
      (fun y : ℝ ↦
        alphaMuPointingSqPdf α μ ϕ S_0 h_hat y /
          ((ϕ * μ ^ (μ - 1) /
              ((ϕ - α * μ) * S_0 ^ (α * μ) * h_hat ^ (α * μ) * Real.Gamma μ)) *
            (α * μ / 2) * y ^ (α * μ / 2 - 1)))
      (𝓝[>] 0) (𝓝 1) := by
  let b : ℝ := (ϕ - α * μ) / α
  have hb : 0 < b := div_pos (by linarith) hα
  let k : ℝ := μ / (S_0 ^ α * h_hat ^ α)
  have hk : 0 < k := by positivity
  have heq : ∀ y ∈ Ioi (0 : ℝ),
      alphaMuPointingSqPdf α μ ϕ S_0 h_hat y /
          ((ϕ * μ ^ (μ - 1) /
              ((ϕ - α * μ) * S_0 ^ (α * μ) * h_hat ^ (α * μ) * Real.Gamma μ)) *
            (α * μ / 2) * y ^ (α * μ / 2 - 1)) =
        b * ((k * y ^ (α / 2)) ^ b * Real.upperIncompleteGamma (-b) (k * y ^ (α / 2))) := by
    intro y hy0
    rw [alphaMuPointingSqPdf_of_pos _ _ _ _ _ hy0,
      alphaMuPointingPdf_of_pos _ _ _ _ _ (Real.sqrt_pos.2 hy0), Real.sqrt_eq_rpow,
      show μ * (y ^ (1 / 2 : ℝ)) ^ α / (S_0 ^ α * h_hat ^ α) = k * y ^ (α / 2) by
        dsimp [k]
        rw [← Real.rpow_mul hy0.le, show (1 / 2 : ℝ) * α = α / 2 by ring]
        ring,
      show (α * μ - ϕ) / α = -b by dsimp [b]; ring]
    have hkb : (k * y ^ (α / 2)) ^ b =
        (μ ^ (ϕ / α - μ) / (S_0 ^ (ϕ - α * μ) * h_hat ^ (ϕ - α * μ))) *
          y ^ ((ϕ - α * μ) / 2) := by
      dsimp [k, b]
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hy0.le _),
        Real.div_rpow hμ.le (by positivity),
        Real.mul_rpow (Real.rpow_nonneg hS.le _) (Real.rpow_nonneg hh.le _),
        ← Real.rpow_mul hS.le, ← Real.rpow_mul hh.le, ← Real.rpow_mul hy0.le]
      congr 1
      · rw [mul_div_cancel₀ _ hα.ne']
        congr 2
        field_simp [hα.ne']
      · congr 1
        field_simp [hα.ne']
    have hy_merge : y ^ (ϕ / 2 - 1) = y ^ (α * μ / 2 - 1) * y ^ ((ϕ - α * μ) / 2) := by
      rw [← Real.rpow_add hy0]; congr 1; ring
    have hμ_split : μ ^ (ϕ / α) = μ ^ (μ - 1) * μ * μ ^ (ϕ / α - μ) := by
      rw [Real.rpow_sub hμ, Real.rpow_one, div_mul_cancel₀ _ hμ.ne', ← Real.rpow_add hμ]
      congr 1; ring
    have hS_split : S_0 ^ ϕ = S_0 ^ (α * μ) * S_0 ^ (ϕ - α * μ) := by
      rw [← Real.rpow_add hS]; congr 1; ring
    have hh_split : h_hat ^ ϕ = h_hat ^ (α * μ) * h_hat ^ (ϕ - α * μ) := by
      rw [← Real.rpow_add hh]; congr 1; ring
    rw [hkb]
    have hGμ_ne : Real.Gamma μ ≠ 0 := (Real.Gamma_pos_of_pos hμ).ne'
    have hsub_ne : ϕ - α * μ ≠ 0 := by linarith
    have hα_ne : α ≠ 0 := hα.ne'
    have hμ_ne : μ ≠ 0 := hμ.ne'
    have hϕ_ne : ϕ ≠ 0 := hϕ.ne'
    have hS1_ne : S_0 ^ (α * μ) ≠ 0 := (Real.rpow_pos_of_pos hS _).ne'
    have hS2_ne : S_0 ^ (ϕ - α * μ) ≠ 0 := (Real.rpow_pos_of_pos hS _).ne'
    have hh1_ne : h_hat ^ (α * μ) ≠ 0 := (Real.rpow_pos_of_pos hh _).ne'
    have hh2_ne : h_hat ^ (ϕ - α * μ) ≠ 0 := (Real.rpow_pos_of_pos hh _).ne'
    have hy1_ne : y ^ (α * μ / 2 - 1) ≠ 0 := (Real.rpow_pos_of_pos hy0 _).ne'
    have hy2_ne : y ^ ((ϕ - α * μ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hy0 _).ne'
    have hμ1_ne : μ ^ (μ - 1) ≠ 0 := (Real.rpow_pos_of_pos hμ _).ne'
    have hμ2_ne : μ ^ (ϕ / α - μ) ≠ 0 := (Real.rpow_pos_of_pos hμ _).ne'
    calc
      1 / (2 * y ^ (1 / 2 : ℝ)) *
            (ϕ * μ ^ (ϕ / α) * (y ^ (1 / 2 : ℝ)) ^ (ϕ - 1) /
              (S_0 ^ ϕ * h_hat ^ ϕ * Real.Gamma μ) *
              Real.upperIncompleteGamma (-b) (k * y ^ (α / 2))) /
          (ϕ * μ ^ (μ - 1) /
              ((ϕ - α * μ) * S_0 ^ (α * μ) * h_hat ^ (α * μ) * Real.Gamma μ) *
            (α * μ / 2) * y ^ (α * μ / 2 - 1))
        = ((1 / 2) * y ^ (ϕ / 2 - 1) *
            (ϕ * μ ^ (ϕ / α) / (S_0 ^ ϕ * h_hat ^ ϕ * Real.Gamma μ) *
              Real.upperIncompleteGamma (-b) (k * y ^ (α / 2)))) /
          (ϕ * μ ^ (μ - 1) /
              ((ϕ - α * μ) * S_0 ^ (α * μ) * h_hat ^ (α * μ) * Real.Gamma μ) *
            (α * μ / 2) * y ^ (α * μ / 2 - 1)) := by
          rw [← half_inv_rpow_mul_rpow hy0]; ring
      _ = b * ((μ ^ (ϕ / α - μ) / (S_0 ^ (ϕ - α * μ) * h_hat ^ (ϕ - α * μ)) *
              y ^ ((ϕ - α * μ) / 2)) *
            Real.upperIncompleteGamma (-b) (k * y ^ (α / 2))) := by
          rw [hy_merge, hμ_split, hS_split, hh_split]
          dsimp [b]
          field_simp [hGμ_ne, hsub_ne, hα_ne, hμ_ne, hϕ_ne, hS1_ne, hS2_ne, hh1_ne, hh2_ne,
            hy1_ne, hy2_ne, hμ1_ne, hμ2_ne]
          simp [(Real.rpow_pos_of_pos hy0 _).ne']
  have h_u0 : Tendsto (fun y : ℝ ↦ k * y ^ (α / 2)) (𝓝[>] 0) (𝓝 0) := by
    have hc :=
      (Real.continuousAt_rpow_const 0 (α / 2) (Or.inr (half_pos hα).le)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa [Real.zero_rpow (half_pos hα).ne'] using hc.const_mul k
  have h_u_pos : Tendsto (fun y : ℝ ↦ k * y ^ (α / 2)) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h_u0
      (eventually_of_mem self_mem_nhdsWithin fun y (hy : 0 < y) ↦
        mul_pos hk (Real.rpow_pos_of_pos hy _))
  have hlim :
      Tendsto (fun y : ℝ ↦
          b * ((k * y ^ (α / 2)) ^ b * Real.upperIncompleteGamma (-b) (k * y ^ (α / 2))))
        (𝓝[>] 0) (𝓝 1) := by
    have h1 :=
      ((tendsto_rpow_mul_upperIncompleteGamma_neg_zero hb).comp h_u_pos).const_mul b
    rwa [mul_one_div_cancel hb.ne'] at h1
  exact hlim.congr' (eventually_of_mem self_mem_nhdsWithin fun y hy ↦ (heq y hy).symm)

private lemma lintegral_const_mul_simplexSet_prod_rpow (M : ℕ) {c p ε : ℝ}
    (hc : 0 ≤ c) (hp : 0 < p) (hε : 0 < ε) :
    ∫⁻ y in simplexSet M ε, ENNReal.ofReal (c * ∏ k : Fin M, y k ^ (p - 1)) =
      ENNReal.ofReal
        (c * ((Real.Gamma p) ^ M / Real.Gamma (p * (M : ℝ) + 1) * ε ^ (p * (M : ℝ)))) := by
  have hcongr :
      (fun y : Fin M → ℝ ↦ ENNReal.ofReal (c * ∏ k : Fin M, y k ^ (p - 1))) =
        fun y : Fin M → ℝ ↦ ENNReal.ofReal c * ENNReal.ofReal (∏ k : Fin M, y k ^ (p - 1)) := by
    ext y; rw [ENNReal.ofReal_mul hc]
  have hint_eq :
      ENNReal.ofReal (∫ y in simplexSet M ε, ∏ k : Fin M, y k ^ (p - 1)) =
        ∫⁻ y in simplexSet M ε, ENNReal.ofReal (∏ k : Fin M, y k ^ (p - 1)) :=
    ofReal_integral_eq_lintegral_ofReal
      (Integrable.of_integral_ne_zero (by
        rw [integral_simplexSet_prod_rpow M hp hε]
        have := Real.Gamma_pos_of_pos hp
        have := Real.Gamma_pos_of_pos (show 0 < p * (M : ℝ) + 1 by positivity)
        positivity))
      (by filter_upwards [ae_restrict_mem (measurableSet_simplexSet M ε)] with y hy
          exact Finset.prod_nonneg fun k _ ↦ Real.rpow_nonneg (hy.1 k).le _)
  rw [hcongr, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← hint_eq,
    integral_simplexSet_prod_rpow M hp hε, ← ENNReal.ofReal_mul hc]

private lemma outageProb_chaseCombining_eq_lintegral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M : ℕ} {h_pf : Fin M → Ω → ℝ} {α μ ϕ S_0 h_hat h_l R ρ : ℝ}
    (hα : 0 < α) (hμ : 0 < μ) (hϕ : 0 < ϕ) (hS : 0 < S_0) (hh : 0 < h_hat)
    (hhl : h_l ≠ 0) (hR : 0 < R) (hρ : 0 < ρ)
    (hfam : IsFastFadingHarqFamily P h_pf α μ ϕ S_0 h_hat) :
    ENNReal.ofReal
        (outageProb P (fun ω ↦ chaseCombiningMutualInfo ρ h_l (fun k ↦ h_pf k ω)) R) =
      ∫⁻ y in simplexSet M (((2 : ℝ) ^ R - 1) / (ρ * h_l ^ 2)),
        ENNReal.ofReal (∏ k : Fin M, alphaMuPointingSqPdf α μ ϕ S_0 h_hat (y k)) := by
  have : IsProbabilityMeasure P := hfam.indep.isProbabilityMeasure
  let ν : Measure ℝ := alphaMuPointingMeasure α μ ϕ S_0 h_hat
  have : IsProbabilityMeasure ν := isProbabilityMeasure_alphaMuPointingMeasure hα hμ hϕ hS hh
  let ε : ℝ := ((2 : ℝ) ^ R - 1) / (ρ * h_l ^ 2)
  have hε_pos : 0 < ε := by
    have h2R : 0 < (2 : ℝ) ^ R - 1 := by
      have : (1 : ℝ) < (2 : ℝ) ^ R := by simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hR
      linarith
    have hhl2 : 0 < h_l ^ 2 := sq_pos_of_ne_zero hhl
    positivity
  have h_event :
      {ω : Ω | chaseCombiningMutualInfo ρ h_l (fun k ↦ h_pf k ω) < R} =
        (fun ω (k : Fin M) ↦ |h_pf k ω| ^ 2) ⁻¹' {y : Fin M → ℝ | ∑ k : Fin M, y k < ε} := by
    ext ω
    simp only [mem_ofPred_eq, mem_preimage, chaseCombiningMutualInfo_def, totalChaseSnr_def,
      instantaneousSnr_def, sq_abs]
    have hsum_nonneg : 0 ≤ ∑ k : Fin M, ρ * h_l ^ 2 * h_pf k ω ^ 2 :=
      Finset.sum_nonneg fun k _ ↦ by positivity
    rw [Real.logb_lt_iff_lt_rpow one_lt_two (by linarith), add_comm, ← lt_sub_iff_add_lt,
      ← Finset.mul_sum]
    exact (lt_div_iff₀' (mul_pos hρ (sq_pos_of_ne_zero hhl))).symm
  have hlaw_abs : P.map (fun ω (k : Fin M) ↦ |h_pf k ω|) = Measure.pi (fun _ : Fin M ↦ ν) := by
    rw [(hfam.iIndepFun_abs).map_fun_eq_pi_map fun k ↦ (hfam.hasLaw_abs k).aemeasurable]
    congr 1
    funext k
    exact (hfam.hasLaw_abs k).map_eq
  have hsq_meas : Measurable (fun x : Fin M → ℝ ↦ fun k : Fin M ↦ x k ^ 2) :=
    measurable_pi_iff.2 fun k ↦ (measurable_pi_apply k).pow_const 2
  have hlaw_sq :
      P.map (fun ω (k : Fin M) ↦ |h_pf k ω| ^ 2) =
        Measure.pi (fun _ : Fin M ↦ ν.map (fun x : ℝ ↦ x ^ 2)) := by
    have hcomp : (fun ω (k : Fin M) ↦ |h_pf k ω| ^ 2) =
        (fun x : Fin M → ℝ ↦ fun k : Fin M ↦ x k ^ 2) ∘ (fun ω (k : Fin M) ↦ |h_pf k ω|) := rfl
    have hsq1 : Measurable (fun x : ℝ ↦ x ^ 2) := by fun_prop
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable hsq_meas.aemeasurable
      (AEMeasurable.of_eval fun k ↦ (hfam.hasLaw_abs k).aemeasurable), hlaw_abs,
      Measure.pi_map_pi fun _ ↦ hsq1.aemeasurable]
  have hν_sq : ν.map (fun x : ℝ ↦ x ^ 2) =
      volume.withDensity fun y : ℝ ↦ ENNReal.ofReal (alphaMuPointingSqPdf α μ ϕ S_0 h_hat y) :=
    map_sq_alphaMuPointingMeasure α μ ϕ S_0 h_hat
  have hν_sq_prob : IsProbabilityMeasure
      (volume.withDensity fun y : ℝ ↦ ENNReal.ofReal (alphaMuPointingSqPdf α μ ϕ S_0 h_hat y)) := by
    have hsq1 : Measurable (fun x : ℝ ↦ x ^ 2) := by fun_prop
    rw [← hν_sq]
    exact ⟨by rw [Measure.map_apply hsq1 MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hsum_meas : MeasurableSet {y : Fin M → ℝ | ∑ k : Fin M, y k < ε} :=
    measurableSet_lt (Finset.measurable_sum Finset.univ fun k _ ↦ measurable_pi_apply k)
      measurable_const
  rw [outageProb_def, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _),
    h_event, ← Measure.map_apply_of_aemeasurable
      (AEMeasurable.of_eval fun k ↦ ((hfam.hasLaw_abs k).aemeasurable).pow_const 2)
      hsum_meas,
    hlaw_sq, hν_sq,
    pi_withDensity_apply M (measurable_alphaMuPointingSqPdf hμ hS hh)
      (alphaMuPointingSqPdf_nonneg hμ hϕ hS hh) hν_sq_prob hsum_meas]
  have hsub : simplexSet M ε ⊆ {y : Fin M → ℝ | ∑ k : Fin M, y k < ε} := fun _ hy ↦ hy.2
  have hdiff_zero :
      ∫⁻ y in {y : Fin M → ℝ | ∑ k : Fin M, y k < ε} \ simplexSet M ε,
        ENNReal.ofReal (∏ k : Fin M, alphaMuPointingSqPdf α μ ϕ S_0 h_hat (y k)) = 0 := by
    refine setLIntegral_eq_zero (hsum_meas.diff (measurableSet_simplexSet M ε)) fun y hy ↦ ?_
    have hnot : ¬ ∀ k : Fin M, 0 < y k := fun hall ↦ hy.2 ⟨hall, hy.1⟩
    push Not at hnot
    obtain ⟨k₀, hk₀⟩ := hnot
    rw [Finset.prod_eq_zero (Finset.mem_univ k₀) (alphaMuPointingSqPdf_of_nonpos _ _ _ _ _ hk₀),
      Pi.zero_apply, ENNReal.ofReal_zero]
  have hunion : {y : Fin M → ℝ | ∑ k : Fin M, y k < ε} =
      simplexSet M ε ∪ ({y : Fin M → ℝ | ∑ k : Fin M, y k < ε} \ simplexSet M ε) :=
    (union_sdiff_cancel hsub).symm
  conv_lhs =>
    rw [hunion,
      lintegral_union (hsum_meas.diff (measurableSet_simplexSet M ε)) disjoint_sdiff_self_right,
      hdiff_zero, add_zero]

private lemma tendsto_chaseCombiningOutageProb_div_asymptotic_general
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : ℕ}
    {h_pf : Fin M → Ω → ℝ} {α μ ϕ S_0 h_hat h_l R c p : ℝ}
    (hα : 0 < α) (hμ : 0 < μ) (hϕ : 0 < ϕ) (hS : 0 < S_0) (hh : 0 < h_hat)
    (hhl : h_l ≠ 0) (hR : 0 < R) (hc : 0 < c) (hp : 0 < p)
    (hfam : IsFastFadingHarqFamily P h_pf α μ ϕ S_0 h_hat)
    (hasym : Tendsto (fun y : ℝ ↦ alphaMuPointingSqPdf α μ ϕ S_0 h_hat y / (c * p * y ^ (p - 1)))
      (𝓝[>] 0) (𝓝 1))
    (hformula : ∀ ρ : ℝ, 0 < ρ →
      (c * p) ^ M * ((Real.Gamma p) ^ M / Real.Gamma (p * (M : ℝ) + 1) *
          (((2 : ℝ) ^ R - 1) / (ρ * h_l ^ 2)) ^ (p * (M : ℝ))) =
        chaseCombiningGain α μ ϕ M * typeIAsymptoticOutage α μ ϕ S_0 h_hat h_l R M ρ) :
    Tendsto
      (fun ρ : ℝ ↦
        outageProb P (fun ω ↦ chaseCombiningMutualInfo ρ h_l (fun k ↦ h_pf k ω)) R /
          (chaseCombiningGain α μ ϕ M * typeIAsymptoticOutage α μ ϕ S_0 h_hat h_l R M ρ))
      atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  have h_upper_lim : Tendsto (fun δ : ℝ ↦ (1 + δ) ^ M) (𝓝 0) (𝓝 1) := by
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_id : Tendsto (fun δ : ℝ ↦ δ) (𝓝 0) (𝓝 0))).pow M)
  have h_lower_lim : Tendsto (fun δ : ℝ ↦ (1 - δ) ^ M) (𝓝 0) (𝓝 1) := by
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_id : Tendsto (fun δ : ℝ ↦ δ) (𝓝 0) (𝓝 0))).pow M)
  obtain ⟨δ₀, hδ₀_pos, hδ₀_bounds⟩ :=
    Metric.eventually_nhds_iff.1 ((Metric.tendsto_nhds.1 h_upper_lim η hη).and
      (Metric.tendsto_nhds.1 h_lower_lim η hη))
  let δ : ℝ := min (δ₀ / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos) (by norm_num)
  have hδ_lt_one : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hδ_dist : dist δ 0 < δ₀ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₀_pos)
  obtain ⟨hδ_upper_dist, hδ_lower_dist⟩ := hδ₀_bounds hδ_dist
  have hratio_mem := Metric.tendsto_nhds.1 hasym δ hδ_pos
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hratio_mem
  obtain ⟨ε₀, hε₀_pos, hε₀_bound⟩ := hratio_mem
  have h2R : 0 < (2 : ℝ) ^ R - 1 := by
    have : (1 : ℝ) < (2 : ℝ) ^ R := by simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hR
    linarith
  have hhl2 : 0 < h_l ^ 2 := sq_pos_of_ne_zero hhl
  let ρ₀ : ℝ := max 1 (((2 : ℝ) ^ R - 1) / (ε₀ * h_l ^ 2) + 1)
  filter_upwards [eventually_gt_atTop ρ₀] with ρ hρ_gt
  have hρ : 0 < ρ := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hρ_gt.le)
  let ε : ℝ := ((2 : ℝ) ^ R - 1) / (ρ * h_l ^ 2)
  have hε_pos : 0 < ε := by positivity
  have hε_lt : ε < ε₀ := by
    have hρ1 : ((2 : ℝ) ^ R - 1) / (ε₀ * h_l ^ 2) < ρ :=
      lt_of_lt_of_le
        (by linarith [le_max_right (1 : ℝ) (((2 : ℝ) ^ R - 1) / (ε₀ * h_l ^ 2) + 1)])
        hρ_gt.le
    dsimp [ε]
    rw [div_lt_iff₀ (mul_pos hρ hhl2)]
    have h1 := (div_lt_iff₀ (mul_pos hε₀_pos hhl2)).1 hρ1
    nlinarith
  have hcoord_bounds : ∀ y ∈ simplexSet M ε, ∀ k : Fin M,
      (1 - δ) * (c * p * y k ^ (p - 1)) ≤ alphaMuPointingSqPdf α μ ϕ S_0 h_hat (y k) ∧
      alphaMuPointingSqPdf α μ ϕ S_0 h_hat (y k) ≤ (1 + δ) * (c * p * y k ^ (p - 1)) := by
    intro y hy k
    have hyk_pos : 0 < y k := hy.1 k
    have hyk_le_sum : y k ≤ ∑ j : Fin M, y j :=
      Finset.single_le_sum (fun j _ ↦ (hy.1 j).le) (Finset.mem_univ k)
    have hdist_y : dist (y k) 0 < ε₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hyk_pos]
      exact lt_of_le_of_lt hyk_le_sum (hy.2.trans hε_lt)
    have hrat := hε₀_bound hdist_y hyk_pos
    rw [Real.dist_eq, abs_sub_lt_iff] at hrat
    have hden_pos : 0 < c * p * y k ^ (p - 1) := by positivity
    have hrat1 := hrat.1
    have hrat2 := hrat.2
    rw [sub_lt_iff_lt_add', div_lt_iff₀ hden_pos] at hrat1
    rw [sub_lt_comm, lt_div_iff₀ hden_pos] at hrat2
    exact ⟨hrat2.le, hrat1.le⟩
  have hprod_bounds : ∀ y ∈ simplexSet M ε,
      (1 - δ) ^ M * (c * p) ^ M * (∏ k : Fin M, y k ^ (p - 1)) ≤
        ∏ k : Fin M, alphaMuPointingSqPdf α μ ϕ S_0 h_hat (y k) ∧
      ∏ k : Fin M, alphaMuPointingSqPdf α μ ϕ S_0 h_hat (y k) ≤
        (1 + δ) ^ M * (c * p) ^ M * (∏ k : Fin M, y k ^ (p - 1)) := by
    intro y hy
    have hprod_mono : ∀ (f g : Fin M → ℝ),
        (∀ k, 0 ≤ f k) → (∀ k, f k ≤ g k) → ∏ k : Fin M, f k ≤ ∏ k : Fin M, g k := by
      intro f g hf hfg
      refine Finset.induction_on Finset.univ (by simp) fun a s ha ih ↦ ?_
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (hfg a) ih (Finset.prod_nonneg fun k _ ↦ hf k) ((hf a).trans (hfg a))
    have h1 := hprod_mono
      (fun k : Fin M ↦ (1 - δ) * (c * p * y k ^ (p - 1)))
      (fun k : Fin M ↦ alphaMuPointingSqPdf α μ ϕ S_0 h_hat (y k))
      (fun k ↦ mul_nonneg (by linarith)
        (mul_nonneg (by positivity) (Real.rpow_nonneg (hy.1 k).le _)))
      (fun k ↦ (hcoord_bounds y hy k).1)
    have h2 := hprod_mono
      (fun k : Fin M ↦ alphaMuPointingSqPdf α μ ϕ S_0 h_hat (y k))
      (fun k : Fin M ↦ (1 + δ) * (c * p * y k ^ (p - 1)))
      (fun k ↦ alphaMuPointingSqPdf_nonneg hμ hϕ hS hh (y k))
      (fun k ↦ (hcoord_bounds y hy k).2)
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← mul_assoc] at h1 h2
    exact ⟨h1, h2⟩
  let A : ℝ :=
    (c * p) ^ M * ((Real.Gamma p) ^ M / Real.Gamma (p * (M : ℝ) + 1) * ε ^ (p * (M : ℝ)))
  have hA_pos : 0 < A := by
    have := Real.Gamma_pos_of_pos hp
    have := Real.Gamma_pos_of_pos (show 0 < p * (M : ℝ) + 1 by positivity)
    positivity
  have hlin := outageProb_chaseCombining_eq_lintegral hα hμ hϕ hS hh hhl hR hρ hfam
  have hlin_low :
      ENNReal.ofReal ((1 - δ) ^ M * A) ≤
        ENNReal.ofReal
          (outageProb P (fun ω ↦ chaseCombiningMutualInfo ρ h_l (fun k ↦ h_pf k ω)) R) := by
    rw [hlin, show (1 - δ) ^ M * A =
        ((1 - δ) ^ M * (c * p) ^ M) *
          ((Real.Gamma p) ^ M / Real.Gamma (p * (M : ℝ) + 1) * ε ^ (p * (M : ℝ))) by
        dsimp [A]; ring,
      ← lintegral_const_mul_simplexSet_prod_rpow M
        (mul_nonneg (pow_nonneg (by linarith) _) (by positivity)) hp hε_pos]
    exact setLIntegral_mono' (measurableSet_simplexSet M ε) fun y hy ↦
      ENNReal.ofReal_le_ofReal (hprod_bounds y hy).1
  have hlin_upp :
      ENNReal.ofReal
          (outageProb P (fun ω ↦ chaseCombiningMutualInfo ρ h_l (fun k ↦ h_pf k ω)) R) ≤
        ENNReal.ofReal ((1 + δ) ^ M * A) := by
    rw [hlin, show (1 + δ) ^ M * A =
        ((1 + δ) ^ M * (c * p) ^ M) *
          ((Real.Gamma p) ^ M / Real.Gamma (p * (M : ℝ) + 1) * ε ^ (p * (M : ℝ))) by
        dsimp [A]; ring,
      ← lintegral_const_mul_simplexSet_prod_rpow M (by positivity) hp hε_pos]
    exact setLIntegral_mono' (measurableSet_simplexSet M ε) fun y hy ↦
      ENNReal.ofReal_le_ofReal (hprod_bounds y hy).2
  have hpout_nonneg :
      0 ≤ outageProb P (fun ω ↦ chaseCombiningMutualInfo ρ h_l (fun k ↦ h_pf k ω)) R := by
    rw [outageProb_def]; exact measureReal_nonneg
  have hlow_real :
      (1 - δ) ^ M * A ≤
        outageProb P (fun ω ↦ chaseCombiningMutualInfo ρ h_l (fun k ↦ h_pf k ω)) R :=
    (ENNReal.ofReal_le_ofReal_iff hpout_nonneg).1 hlin_low
  have hupp_real :
      outageProb P (fun ω ↦ chaseCombiningMutualInfo ρ h_l (fun k ↦ h_pf k ω)) R ≤
        (1 + δ) ^ M * A :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) hA_pos.le)).1 hlin_upp
  have hA_eq :
      A = chaseCombiningGain α μ ϕ M * typeIAsymptoticOutage α μ ϕ S_0 h_hat h_l R M ρ :=
    hformula ρ hρ
  rw [hA_eq] at hA_pos hlow_real hupp_real
  have hdiv_low :
      (1 - δ) ^ M ≤
        outageProb P (fun ω ↦ chaseCombiningMutualInfo ρ h_l (fun k ↦ h_pf k ω)) R /
          (chaseCombiningGain α μ ϕ M * typeIAsymptoticOutage α μ ϕ S_0 h_hat h_l R M ρ) :=
    (le_div_iff₀ hA_pos).2 hlow_real
  have hdiv_upp :
      outageProb P (fun ω ↦ chaseCombiningMutualInfo ρ h_l (fun k ↦ h_pf k ω)) R /
          (chaseCombiningGain α μ ϕ M * typeIAsymptoticOutage α μ ϕ S_0 h_hat h_l R M ρ) ≤
        (1 + δ) ^ M :=
    (div_le_iff₀ hA_pos).2 hupp_real
  rw [Real.dist_eq, abs_lt] at hδ_upper_dist hδ_lower_dist ⊢
  exact ⟨by linarith [hδ_lower_dist.1], by linarith [hδ_upper_dist.2]⟩

/-- **High-SNR asymptotic outage probability for HARQ-CC (`\eqref{eqn:asy cc}`)**:
for `M : ℕ`, positive channel parameters `α, μ, ϕ, S_0, h_hat`, `h_l ≠ 0`, `0 < R`, and
`α * μ - ϕ ≠ 0`, the ratio of the exact HARQ-CC outage probability to
`chaseCombiningGain α μ ϕ M * typeIAsymptoticOutage α μ ϕ S_0 h_hat h_l R M ρ` converges to `1`
as the transmit SNR `ρ → ∞`. -/
theorem tendsto_chaseCombiningOutageProb_div_asymptotic
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : ℕ}
    {h_pf : Fin M → Ω → ℝ} {α μ ϕ S_0 h_hat h_l R : ℝ}
    (hα : 0 < α) (hμ : 0 < μ) (hϕ : 0 < ϕ) (hS : 0 < S_0) (hh : 0 < h_hat)
    (hhl : h_l ≠ 0) (hR : 0 < R) (hdom : α * μ - ϕ ≠ 0)
    (hfam : IsFastFadingHarqFamily P h_pf α μ ϕ S_0 h_hat) :
    Tendsto
      (fun ρ : ℝ ↦
        outageProb P (fun ω ↦ chaseCombiningMutualInfo ρ h_l (fun k ↦ h_pf k ω)) R /
          (chaseCombiningGain α μ ϕ M * typeIAsymptoticOutage α μ ϕ S_0 h_hat h_l R M ρ))
      atTop (𝓝 1) := by
  have h2R : 0 < (2 : ℝ) ^ R - 1 := by
    have : (1 : ℝ) < (2 : ℝ) ^ R := by simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hR
    linarith
  have hhl2 : 0 < h_l ^ 2 := sq_pos_of_ne_zero hhl
  rcases lt_or_gt_of_ne hdom with hneg | hpos
  · let p : ℝ := α * μ / 2
    let c : ℝ := ϕ * μ ^ (μ - 1) /
      ((ϕ - α * μ) * S_0 ^ (α * μ) * h_hat ^ (α * μ) * Real.Gamma μ)
    have hp : 0 < p := by positivity
    have hc : 0 < c := by
      have : 0 < ϕ - α * μ := by linarith
      have := Real.Gamma_pos_of_pos hμ
      positivity
    refine tendsto_chaseCombiningOutageProb_div_asymptotic_general hα hμ hϕ hS hh hhl hR hc hp
      hfam (tendsto_alphaMuPointingSqPdf_div_of_neg hα hμ hϕ hS hh hneg) fun ρ hρ ↦ ?_
    rw [chaseCombiningGain_of_neg hneg, typeIAsymptoticOutage_of_neg hneg]
    have hG_rec : (α * μ / 2) * Real.Gamma (α * μ / 2) = Real.Gamma (μ * α / 2 + 1) := by
      rw [mul_comm α μ]; exact (Real.Gamma_add_one (half_pos (mul_pos hμ hα)).ne').symm
    have hε_pow :
        (((2 : ℝ) ^ R - 1) / (ρ * h_l ^ 2)) ^ (p * (M : ℝ)) =
          (((2 : ℝ) ^ R - 1) ^ (α * μ / 2) / (|h_l| ^ (α * μ) * ρ ^ (α * μ / 2))) ^ M := by
      dsimp [p]
      rw [Real.div_rpow h2R.le (mul_pos hρ hhl2).le, Real.mul_rpow hρ.le hhl2.le,
        Real.rpow_mul h2R.le, Real.rpow_mul hρ.le, Real.rpow_mul hhl2.le,
        Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast,
        sq_rpow_half_mul_eq_abs_rpow h_l (α * μ), mul_comm ((ρ ^ (α * μ / 2)) ^ M),
        ← mul_pow, div_pow]
    have hmerge_lhs :
        (c * p) ^ M * ((Real.Gamma p) ^ M / Real.Gamma (p * (M : ℝ) + 1) *
            (((2 : ℝ) ^ R - 1) ^ (α * μ / 2) / (|h_l| ^ (α * μ) * ρ ^ (α * μ / 2))) ^ M) =
          (c * p * Real.Gamma p *
            (((2 : ℝ) ^ R - 1) ^ (α * μ / 2) / (|h_l| ^ (α * μ) * ρ ^ (α * μ / 2)))) ^ M /
            Real.Gamma (p * (M : ℝ) + 1) := by
      rw [mul_pow, mul_pow]
      ring
    have hmerge_rhs :
        (Real.Gamma (μ * α / 2 + 1) ^ M / Real.Gamma (μ * α * (M : ℝ) / 2 + 1)) *
            ((ϕ * μ ^ (μ - 1) * ((2 : ℝ) ^ R - 1) ^ (α * μ / 2)) /
              (Real.Gamma μ * (ϕ - α * μ) * h_hat ^ (α * μ) * S_0 ^ (α * μ) *
                |h_l| ^ (α * μ) * ρ ^ (α * μ / 2))) ^ M =
          (Real.Gamma (μ * α / 2 + 1) *
            ((ϕ * μ ^ (μ - 1) * ((2 : ℝ) ^ R - 1) ^ (α * μ / 2)) /
              (Real.Gamma μ * (ϕ - α * μ) * h_hat ^ (α * μ) * S_0 ^ (α * μ) *
                |h_l| ^ (α * μ) * ρ ^ (α * μ / 2)))) ^ M /
            Real.Gamma (μ * α * (M : ℝ) / 2 + 1) := by
      rw [mul_pow]
      ring
    rw [hε_pow, hmerge_lhs, hmerge_rhs,
      show p * (M : ℝ) + 1 = μ * α * (M : ℝ) / 2 + 1 by dsimp [p]; ring]
    congr 2
    dsimp [c, p]
    have hGμ_ne : Real.Gamma μ ≠ 0 := (Real.Gamma_pos_of_pos hμ).ne'
    have hsub_ne : ϕ - α * μ ≠ 0 := by linarith
    have hS_ne : S_0 ^ (α * μ) ≠ 0 := (Real.rpow_pos_of_pos hS _).ne'
    have hh_ne : h_hat ^ (α * μ) ≠ 0 := (Real.rpow_pos_of_pos hh _).ne'
    have habs_ne : |h_l| ^ (α * μ) ≠ 0 := (Real.rpow_pos_of_pos (abs_pos.2 hhl) _).ne'
    have hρ_ne : ρ ^ (α * μ / 2) ≠ 0 := (Real.rpow_pos_of_pos hρ _).ne'
    calc
      ϕ * μ ^ (μ - 1) / ((ϕ - α * μ) * S_0 ^ (α * μ) * h_hat ^ (α * μ) * Real.Gamma μ) *
            (α * μ / 2) * Real.Gamma (α * μ / 2) *
          (((2 : ℝ) ^ R - 1) ^ (α * μ / 2) / (|h_l| ^ (α * μ) * ρ ^ (α * μ / 2)))
        = ((α * μ / 2) * Real.Gamma (α * μ / 2)) *
            (ϕ * μ ^ (μ - 1) * ((2 : ℝ) ^ R - 1) ^ (α * μ / 2) /
              (Real.Gamma μ * (ϕ - α * μ) * h_hat ^ (α * μ) * S_0 ^ (α * μ) *
                |h_l| ^ (α * μ) * ρ ^ (α * μ / 2))) := by
          field_simp [hGμ_ne, hsub_ne, hS_ne, hh_ne, habs_ne, hρ_ne]
      _ = Real.Gamma (μ * α / 2 + 1) *
            (ϕ * μ ^ (μ - 1) * ((2 : ℝ) ^ R - 1) ^ (α * μ / 2) /
              (Real.Gamma μ * (ϕ - α * μ) * h_hat ^ (α * μ) * S_0 ^ (α * μ) *
                |h_l| ^ (α * μ) * ρ ^ (α * μ / 2))) := by rw [hG_rec]
  · let p : ℝ := ϕ / 2
    let c : ℝ := μ ^ (ϕ / α) * Real.Gamma ((α * μ - ϕ) / α) /
      (S_0 ^ ϕ * h_hat ^ ϕ * Real.Gamma μ)
    have hp : 0 < p := half_pos hϕ
    have hc : 0 < c := by
      have : 0 < (α * μ - ϕ) / α := div_pos hpos hα
      have := Real.Gamma_pos_of_pos this
      have := Real.Gamma_pos_of_pos hμ
      positivity
    refine tendsto_chaseCombiningOutageProb_div_asymptotic_general hα hμ hϕ hS hh hhl hR hc hp
      hfam (tendsto_alphaMuPointingSqPdf_div_of_pos hα hμ hϕ hS hh hpos) fun ρ hρ ↦ ?_
    rw [chaseCombiningGain_of_pos hpos, typeIAsymptoticOutage_of_pos hpos]
    have hG_rec : (ϕ / 2) * Real.Gamma (ϕ / 2) = Real.Gamma (ϕ / 2 + 1) :=
      (Real.Gamma_add_one (half_pos hϕ).ne').symm
    have hε_pow :
        (((2 : ℝ) ^ R - 1) / (ρ * h_l ^ 2)) ^ (p * (M : ℝ)) =
          (((2 : ℝ) ^ R - 1) ^ (ϕ / 2) / (|h_l| ^ ϕ * ρ ^ (ϕ / 2))) ^ M := by
      dsimp [p]
      rw [Real.div_rpow h2R.le (mul_pos hρ hhl2).le, Real.mul_rpow hρ.le hhl2.le,
        Real.rpow_mul h2R.le, Real.rpow_mul hρ.le, Real.rpow_mul hhl2.le,
        Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast,
        sq_rpow_half_mul_eq_abs_rpow h_l ϕ, mul_comm ((ρ ^ (ϕ / 2)) ^ M),
        ← mul_pow, div_pow]
    have hmerge_lhs :
        (c * p) ^ M * ((Real.Gamma p) ^ M / Real.Gamma (p * (M : ℝ) + 1) *
            (((2 : ℝ) ^ R - 1) ^ (ϕ / 2) / (|h_l| ^ ϕ * ρ ^ (ϕ / 2))) ^ M) =
          (c * p * Real.Gamma p *
            (((2 : ℝ) ^ R - 1) ^ (ϕ / 2) / (|h_l| ^ ϕ * ρ ^ (ϕ / 2)))) ^ M /
            Real.Gamma (p * (M : ℝ) + 1) := by
      rw [mul_pow, mul_pow]
      ring
    have hmerge_rhs :
        (Real.Gamma (ϕ / 2 + 1) ^ M / Real.Gamma (ϕ * (M : ℝ) / 2 + 1)) *
            ((Real.Gamma ((α * μ - ϕ) / α) * μ ^ (ϕ / α) * ((2 : ℝ) ^ R - 1) ^ (ϕ / 2)) /
              (Real.Gamma μ * h_hat ^ ϕ * S_0 ^ ϕ * |h_l| ^ ϕ * ρ ^ (ϕ / 2))) ^ M =
          (Real.Gamma (ϕ / 2 + 1) *
            ((Real.Gamma ((α * μ - ϕ) / α) * μ ^ (ϕ / α) * ((2 : ℝ) ^ R - 1) ^ (ϕ / 2)) /
              (Real.Gamma μ * h_hat ^ ϕ * S_0 ^ ϕ * |h_l| ^ ϕ * ρ ^ (ϕ / 2)))) ^ M /
            Real.Gamma (ϕ * (M : ℝ) / 2 + 1) := by
      rw [mul_pow]
      ring
    rw [hε_pow, hmerge_lhs, hmerge_rhs,
      show p * (M : ℝ) + 1 = ϕ * (M : ℝ) / 2 + 1 by dsimp [p]; ring]
    congr 2
    dsimp [c, p]
    have hGμ_ne : Real.Gamma μ ≠ 0 := (Real.Gamma_pos_of_pos hμ).ne'
    have hS_ne : S_0 ^ ϕ ≠ 0 := (Real.rpow_pos_of_pos hS _).ne'
    have hh_ne : h_hat ^ ϕ ≠ 0 := (Real.rpow_pos_of_pos hh _).ne'
    have habs_ne : |h_l| ^ ϕ ≠ 0 := (Real.rpow_pos_of_pos (abs_pos.2 hhl) _).ne'
    have hρ_ne : ρ ^ (ϕ / 2) ≠ 0 := (Real.rpow_pos_of_pos hρ _).ne'
    calc
      μ ^ (ϕ / α) * Real.Gamma ((α * μ - ϕ) / α) / (S_0 ^ ϕ * h_hat ^ ϕ * Real.Gamma μ) *
            (ϕ / 2) * Real.Gamma (ϕ / 2) *
          (((2 : ℝ) ^ R - 1) ^ (ϕ / 2) / (|h_l| ^ ϕ * ρ ^ (ϕ / 2)))
        = ((ϕ / 2) * Real.Gamma (ϕ / 2)) *
            (Real.Gamma ((α * μ - ϕ) / α) * μ ^ (ϕ / α) * ((2 : ℝ) ^ R - 1) ^ (ϕ / 2) /
              (Real.Gamma μ * h_hat ^ ϕ * S_0 ^ ϕ * |h_l| ^ ϕ * ρ ^ (ϕ / 2))) := by
          field_simp [hGμ_ne, hS_ne, hh_ne, habs_ne, hρ_ne]
      _ = Real.Gamma (ϕ / 2 + 1) *
            (Real.Gamma ((α * μ - ϕ) / α) * μ ^ (ϕ / α) * ((2 : ℝ) ^ R - 1) ^ (ϕ / 2) /
              (Real.Gamma μ * h_hat ^ ϕ * S_0 ^ ϕ * |h_l| ^ ϕ * ρ ^ (ϕ / 2))) := by rw [hG_rec]

/-! ### 2. Diversity Order Equality for HARQ-CC (`\eqref{eqn:div_2}`) -/

private lemma typeIAsymptoticOutage_eq_const_mul_rpow {α μ ϕ S_0 h_hat h_l R : ℝ}
    (hα : 0 < α) (hμ : 0 < μ) (hϕ : 0 < ϕ) (hS : 0 < S_0) (hh : 0 < h_hat)
    (hhl : h_l ≠ 0) (hR : 0 < R) (hdom : α * μ - ϕ ≠ 0) (M : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ ρ : ℝ, 0 < ρ →
      typeIAsymptoticOutage α μ ϕ S_0 h_hat h_l R M ρ =
        K * ρ ^ (-typeIDiversityOrder α μ ϕ M) := by
  have h2R : 0 < (2 : ℝ) ^ R - 1 := by
    have : (1 : ℝ) < (2 : ℝ) ^ R := by simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hR
    linarith
  rcases lt_or_gt_of_ne hdom with hneg | hpos
  · refine ⟨((ϕ * μ ^ (μ - 1) * ((2 : ℝ) ^ R - 1) ^ (α * μ / 2)) /
        (Real.Gamma μ * (ϕ - α * μ) * h_hat ^ (α * μ) * S_0 ^ (α * μ) *
          |h_l| ^ (α * μ))) ^ M, ?_, fun ρ hρ ↦ ?_⟩
    · have : 0 < ϕ - α * μ := by linarith
      have := Real.Gamma_pos_of_pos hμ
      have := abs_pos.2 hhl
      positivity
    · rw [typeIAsymptoticOutage_of_neg hneg, typeIDiversityOrder_of_neg hneg,
        div_eq_mul_inv (ϕ * _ * _), mul_inv, ← mul_assoc, mul_pow,
        ← Real.rpow_neg hρ.le, ← Real.rpow_natCast (ρ ^ (-(α * μ / 2))), ← Real.rpow_mul hρ.le,
        show -(α * μ / 2) * (M : ℝ) = -(α * μ * (M : ℝ) / 2) by ring, ← div_eq_mul_inv]
  · refine ⟨((Real.Gamma ((α * μ - ϕ) / α) * μ ^ (ϕ / α) * ((2 : ℝ) ^ R - 1) ^ (ϕ / 2)) /
        (Real.Gamma μ * h_hat ^ ϕ * S_0 ^ ϕ * |h_l| ^ ϕ)) ^ M, ?_, fun ρ hρ ↦ ?_⟩
    · have : 0 < (α * μ - ϕ) / α := div_pos hpos hα
      have := Real.Gamma_pos_of_pos this
      have := Real.Gamma_pos_of_pos hμ
      have := abs_pos.2 hhl
      positivity
    · rw [typeIAsymptoticOutage_of_pos hpos, typeIDiversityOrder_of_pos hpos,
        div_eq_mul_inv (Real.Gamma _ * _ * _), mul_inv, ← mul_assoc, mul_pow,
        ← Real.rpow_neg hρ.le, ← Real.rpow_natCast (ρ ^ (-(ϕ / 2))), ← Real.rpow_mul hρ.le,
        show -(ϕ / 2) * (M : ℝ) = -(ϕ * (M : ℝ) / 2) by ring, ← div_eq_mul_inv]

/-- **Diversity order predicate for HARQ-CC (`\eqref{eqn:div_2}`)**: under fast-fading HARQ-CC
with `M` rounds and positive parameters (`α * μ - ϕ ≠ 0`), the outage probability curve
`ρ ↦ outageProb P (fun ω ↦ chaseCombiningMutualInfo ρ h_l (fun k ↦ h_pf k ω)) R` has diversity
order equal to `typeIDiversityOrder α μ ϕ M`. -/
theorem hasDiversityOrder_chaseCombiningOutageProb
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : ℕ}
    {h_pf : Fin M → Ω → ℝ} {α μ ϕ S_0 h_hat h_l R : ℝ}
    (hα : 0 < α) (hμ : 0 < μ) (hϕ : 0 < ϕ) (hS : 0 < S_0) (hh : 0 < h_hat)
    (hhl : h_l ≠ 0) (hR : 0 < R) (hdom : α * μ - ϕ ≠ 0)
    (hfam : IsFastFadingHarqFamily P h_pf α μ ϕ S_0 h_hat) :
    HasDiversityOrder
      (fun ρ : ℝ ↦ outageProb P (fun ω ↦ chaseCombiningMutualInfo ρ h_l (fun k ↦ h_pf k ω)) R)
      (typeIDiversityOrder α μ ϕ M) := by
  rw [hasDiversityOrder_iff]
  obtain ⟨K, hK, hK_eq⟩ :=
    typeIAsymptoticOutage_eq_const_mul_rpow hα hμ hϕ hS hh hhl hR hdom M
  have hη : 0 < chaseCombiningGain α μ ϕ M := chaseCombiningGain_pos hα hμ hϕ hdom M
  let d : ℝ := typeIDiversityOrder α μ ϕ M
  let C : ℝ := chaseCombiningGain α μ ϕ M * K
  have hC : 0 < C := mul_pos hη hK
  have h_asym :=
    tendsto_chaseCombiningOutageProb_div_asymptotic hα hμ hϕ hS hh hhl hR hdom hfam
  have h_ratio :
      Tendsto
        (fun ρ : ℝ ↦
          outageProb P (fun ω ↦ chaseCombiningMutualInfo ρ h_l (fun k ↦ h_pf k ω)) R /
            (C * ρ ^ (-d)))
        atTop (𝓝 1) := by
    refine h_asym.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ hρ
    rw [hK_eq ρ hρ]
    dsimp [C, d]
    ring
  have h_log_ratio :
      Tendsto
        (fun ρ : ℝ ↦
          Real.log (outageProb P (fun ω ↦ chaseCombiningMutualInfo ρ h_l (fun k ↦ h_pf k ω)) R /
            (C * ρ ^ (-d))))
        atTop (𝓝 0) := by
    have h0 : Real.log 1 = 0 := Real.log_one
    exact h0 ▸ ((Real.continuousAt_log one_ne_zero).tendsto.comp h_ratio)
  have h_div1 :
      Tendsto
        (fun ρ : ℝ ↦
          Real.log (outageProb P (fun ω ↦ chaseCombiningMutualInfo ρ h_l (fun k ↦ h_pf k ω)) R /
            (C * ρ ^ (-d))) / Real.log ρ)
        atTop (𝓝 0) := by
    simpa using h_log_ratio.div_atTop Real.tendsto_log_atTop
  have h_div2 : Tendsto (fun ρ : ℝ ↦ Real.log C / Real.log ρ) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have h_lim :
      Tendsto
        (fun ρ : ℝ ↦
          d -
            Real.log
              (outageProb P (fun ω ↦ chaseCombiningMutualInfo ρ h_l (fun k ↦ h_pf k ω)) R /
                (C * ρ ^ (-d))) / Real.log ρ -
            Real.log C / Real.log ρ)
        atTop (𝓝 d) := by
    simpa using (tendsto_const_nhds.sub h_div1).sub h_div2
  refine h_lim.congr' ?_
  have h_pos_ev :
      ∀ᶠ ρ : ℝ in atTop,
        0 < outageProb P (fun ω ↦ chaseCombiningMutualInfo ρ h_l (fun k ↦ h_pf k ω)) R /
          (C * ρ ^ (-d)) :=
    (Metric.tendsto_nhds.1 h_ratio (1 / 2) (by norm_num)).mono fun ρ hρ ↦ by
      rw [Real.dist_eq, abs_lt] at hρ
      linarith
  filter_upwards [eventually_gt_atTop (1 : ℝ), h_pos_ev] with ρ hρ1 hrat_pos
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ1
  have hlogρ_ne : Real.log ρ ≠ 0 := (Real.log_pos hρ1).ne'
  have hden_pos : 0 < C * ρ ^ (-d) := mul_pos hC (Real.rpow_pos_of_pos hρ0 _)
  have hpout_pos :
      0 < outageProb P (fun ω ↦ chaseCombiningMutualInfo ρ h_l (fun k ↦ h_pf k ω)) R :=
    (div_pos_iff_of_pos_right hden_pos).1 hrat_pos
  rw [Real.log_div hpout_pos.ne' hden_pos.ne',
    Real.log_mul hC.ne' (Real.rpow_pos_of_pos hρ0 _).ne',
    Real.log_rpow hρ0]
  field_simp [hlogρ_ne]
  ring

/-- **Diversity order equality `d^{CC} = d^{Type-I}` (`\eqref{eqn:div_2}`)**:
under fast-fading HARQ-CC with `M` rounds and positive parameters (`α * μ - ϕ ≠ 0`),
`diversityOrder` of the HARQ-CC outage curve equals `typeIDiversityOrder α μ ϕ M`. -/
theorem diversityOrder_chaseCombiningOutageProb
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : ℕ}
    {h_pf : Fin M → Ω → ℝ} {α μ ϕ S_0 h_hat h_l R : ℝ}
    (hα : 0 < α) (hμ : 0 < μ) (hϕ : 0 < ϕ) (hS : 0 < S_0) (hh : 0 < h_hat)
    (hhl : h_l ≠ 0) (hR : 0 < R) (hdom : α * μ - ϕ ≠ 0)
    (hfam : IsFastFadingHarqFamily P h_pf α μ ϕ S_0 h_hat) :
    diversityOrder
      (fun ρ : ℝ ↦ outageProb P (fun ω ↦ chaseCombiningMutualInfo ρ h_l (fun k ↦ h_pf k ω)) R) =
    typeIDiversityOrder α μ ϕ M :=
  (hasDiversityOrder_chaseCombiningOutageProb hα hμ hϕ hS hh hhl hR hdom hfam).diversityOrder_eq

end Papers.arxiv_2209_13638
