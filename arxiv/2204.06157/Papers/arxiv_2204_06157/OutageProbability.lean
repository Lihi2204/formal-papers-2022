module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongwu Liu, Zhiquan Bai, Hongjiang Lei,
   Gaofeng Pan, Kyeong Jin Kim, Theodoros A. Tsiftsis, "A New Rate Splitting Strategy for Uplink
   CR-NOMA Systems", arXiv:2204.06157 (v1), https://arxiv.org/abs/2204.06157. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_06157.OutageEvents
public import Papers.arxiv_2204_06157.OutageExpressions
public import Papers.arxiv_2204_06157.ExponentialIntegrals
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Distributions.Exponential.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Outage Probabilities for Uplink CR-NOMA Rate Splitting

This module proves the Appendix A double-integral reduction and the exact closed-form outage
probabilities for the adaptive rate splitting (RS) scheme in Section III of Liu et al.,
`arXiv:2204.06157v1` (Theorems 1–2, Corollary 1), together with strict `(0, 1)` bounds.

## Main declarations

* `Papers.arxiv_2204_06157.caseII_bounds_lt_iff`,
  `Papers.arxiv_2204_06157.caseII_upper_pos_iff`,
  `Papers.arxiv_2204_06157.outageEventII_mem_iff`,
  `Papers.arxiv_2204_06157.outageProbII_eq_integral_of_exp`,
  `Papers.arxiv_2204_06157.outageProbII_eq_integral`: Appendix A hidden constraints and
  double-integral reduction for `P_out^(II)`.
* `Papers.arxiv_2204_06157.outageProbII_eq_pOutIIExpr_of_exp`,
  `Papers.arxiv_2204_06157.outageProbII_eq_pOutIIExpr`: Theorem 1 closed form for
  `P_out^(II)` via `muRepaired`.
* `Papers.arxiv_2204_06157.outageProbI_eq_pOutIExpr_of_exp`,
  `Papers.arxiv_2204_06157.outageProbI_eq_pOutIExpr`,
  `Papers.arxiv_2204_06157.outageProbIII_eq_pOutIIIExpr_of_exp`,
  `Papers.arxiv_2204_06157.outageProbIII_eq_pOutIIIExpr`: Theorem 2 closed forms for
  `P_out^(I)` and `P_out^(III)`.
* `Papers.arxiv_2204_06157.outageProbRS_eq_add_of_exp`,
  `Papers.arxiv_2204_06157.outageProbRS_eq_add`,
  `Papers.arxiv_2204_06157.outageProbRS_eq_pOutExpr_of_exp`,
  `Papers.arxiv_2204_06157.outageProbRS_eq_pOutExpr`: Corollary 1 total outage probability
  decomposition and closed form `P_out`.
* `Papers.arxiv_2204_06157.outageProb0_rs_eq_oma`,
  `Papers.arxiv_2204_06157.outageProb0_rs_eq`: primary user OMA outage equivalence and
  exact outage probability `1 - exp (-η₀)`.
* `Papers.arxiv_2204_06157.pOutIExpr_pos`, `Papers.arxiv_2204_06157.pOutIIExpr_pos`,
  `Papers.arxiv_2204_06157.pOutIIIExpr_pos`, `Papers.arxiv_2204_06157.pOutExpr_pos`,
  `Papers.arxiv_2204_06157.pOutExpr_lt_one`: strict positivity and unit upper bound.

## Source correspondence

* `RS_CR_NOMA-arxiv.tex`, `arXiv:2204.06157v1`:
  * Appendix (`RS_CR_NOMA-arxiv.tex:384-409`): hidden constraint ,
    positivity constraint , and double integral .
  * Section III (`RS_CR_NOMA-arxiv.tex:228-288`): Theorem 1, Theorem 2,
    and Corollary 1.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set

namespace Papers.arxiv_2204_06157

/-! ### Private Helpers -/

private lemma threshold_eq_sub_one {P₀ ε₀ g₀ : ℝ}
    (hτ : 0 < interferenceThreshold P₀ ε₀ g₀) :
    interferenceThreshold P₀ ε₀ g₀ = P₀ / ε₀ * g₀ - 1 := by
  rw [interferenceThreshold_of_pos hτ]
  ring

private lemma mul_etaParam_mul {P₀ ε₀ t : ℝ} (hP₀ : P₀ ≠ 0) (hε₀ : ε₀ ≠ 0) :
    P₀ / ε₀ * (etaParam ε₀ P₀ * t) = t := by
  rw [etaParam_def]
  field_simp [hP₀, hε₀]

private lemma intervalIntegral_exp_neg (a b : ℝ) :
    ∫ y in a..b, Real.exp (-y) = Real.exp (-a) - Real.exp (-b) := by
  have hrew : (fun y : ℝ ↦ Real.exp (-y)) = fun y : ℝ ↦ Real.exp (-(1 * y)) := by
    funext y; ring_nf
  rw [hrew, intervalIntegral_exp_neg_mul 1 a b]
  split_ifs with h
  · norm_num at h
  · simp

private lemma ae_ne_of_hasLaw_expMeasure_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g : Ω → ℝ} (hg : HasLaw g (expMeasure 1) P) (c : ℝ) : ∀ᵐ ω ∂P, g ω ≠ c := by
  rw [ae_iff]; simp only [not_not]
  have _ : NullSingletonClass (expMeasure (1 : ℝ)) :=
    TauCeti.Probability.nullSingletonClass_expMeasure 1
  have hset : {x : ℝ | x = c} = ({c} : Set ℝ) := by ext x; simp
  have hmeas : MeasurableSet {x : ℝ | x = c} := hset ▸ measurableSet_singleton c
  rw [hg.measure_eq hmeas, hset, measure_singleton]

private lemma measureReal_preimage_expMeasure_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g : Ω → ℝ} (hg : HasLaw g (expMeasure 1) P) {s : Set ℝ} (hs : MeasurableSet s) :
    P.real (g ⁻¹' s) = (expMeasure 1).real s := by
  rw [measureReal_def, measureReal_def, ← hg.map_eq,
    Measure.map_apply_of_aemeasurable hg.aemeasurable hs]

private lemma nullMeasurableSet_of_measurable_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g₀ g₁ : Ω → ℝ} (hg₀ : AEMeasurable g₀ P) (hg₁ : AEMeasurable g₁ P)
    {F : (Ω → ℝ) → (Ω → ℝ) → Set Ω}
    (hmeas : ∀ {u v : Ω → ℝ}, Measurable u → Measurable v → MeasurableSet (F u v))
    (hcongr : ∀ {u u' v v' : Ω → ℝ} (ω : Ω),
      u ω = u' ω → v ω = v' ω → (ω ∈ F u v ↔ ω ∈ F u' v')) :
    NullMeasurableSet (F g₀ g₁) P := by
  refine (hmeas hg₀.measurable_mk hg₁.measurable_mk).nullMeasurableSet.congr ?_
  filter_upwards [hg₀.ae_eq_mk, hg₁.ae_eq_mk] with ω h0 h1
  exact (hcongr ω h0 h1).symm

private lemma nullMeasurableSet_outageEventI {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {P₀ P₁ Rhat₀ Rhat₁ : ℝ} {g₀ g₁ : Ω → ℝ}
    (hg₀ : AEMeasurable g₀ P) (hg₁ : AEMeasurable g₁ P) :
    NullMeasurableSet (outageEventI P₀ P₁ Rhat₀ Rhat₁ g₀ g₁) P :=
  nullMeasurableSet_of_measurable_ae hg₀ hg₁ (fun hu hv ↦ measurableSet_outageEventI hu hv)
    (fun ω h0 h1 ↦ by simp only [outageEventI_def, mem_ofPred_eq, h0, h1])

private lemma nullMeasurableSet_outageEventII {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {P₀ P₁ Rhat₀ Rhat₁ : ℝ} {g₀ g₁ : Ω → ℝ}
    (hg₀ : AEMeasurable g₀ P) (hg₁ : AEMeasurable g₁ P) :
    NullMeasurableSet (outageEventII P₀ P₁ Rhat₀ Rhat₁ g₀ g₁) P :=
  nullMeasurableSet_of_measurable_ae hg₀ hg₁ (fun hu hv ↦ measurableSet_outageEventII hu hv)
    (fun ω h0 h1 ↦ by simp only [outageEventII_def, mem_ofPred_eq, h0, h1])

private lemma nullMeasurableSet_outageEventIII {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {P₀ P₁ Rhat₀ Rhat₁ : ℝ} {g₀ g₁ : Ω → ℝ}
    (hg₀ : AEMeasurable g₀ P) (hg₁ : AEMeasurable g₁ P) :
    NullMeasurableSet (outageEventIII P₀ P₁ Rhat₀ Rhat₁ g₀ g₁) P :=
  nullMeasurableSet_of_measurable_ae hg₀ hg₁ (fun hu hv ↦ measurableSet_outageEventIII hu hv)
    (fun ω h0 h1 ↦ by simp only [outageEventIII_def, mem_ofPred_eq, h0, h1])

private lemma lowerBound_nonneg {P₀ P₁ ε₀ y : ℝ}
    (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) (hε₀ : 0 < ε₀) (hy : etaParam ε₀ P₀ < y) :
    0 ≤ (P₀ / ε₀ * y - 1) / P₁ := by
  have h1 : P₀ / ε₀ * (etaParam ε₀ P₀ * 1) = 1 := mul_etaParam_mul hP₀.ne' hε₀.ne'
  rw [mul_one] at h1
  exact div_nonneg (by nlinarith [hy.le, div_pos hP₀ hε₀]) hP₁.le

private lemma rateCaseII_lt_iff {P₀ P₁ ε₀ Rhat₁ g₀ g₁ : ℝ}
    (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) (hε₀ : 0 < ε₀) (hg₀ : 0 ≤ g₀)
    (hτ : 0 < interferenceThreshold P₀ ε₀ g₀)
    (hgt : interferenceThreshold P₀ ε₀ g₀ < P₁ * g₁) :
    rateCaseII P₀ P₁ ε₀ g₀ g₁ < Rhat₁ ↔
      g₁ < ((1 + ε₀) * (1 + targetSnr Rhat₁) - (1 + P₀ * g₀)) / P₁ := by
  have harg_pos : 0 < (1 + P₀ * g₀ + P₁ * g₁) / (1 + ε₀) :=
    div_pos (by linarith [mul_nonneg hP₀.le hg₀, hτ.trans hgt]) (by linarith)
  rw [rateCaseII_eq_logb_joint hP₀ hε₀ hg₀ hτ hgt,
    Real.logb_lt_iff_lt_rpow (by norm_num) harg_pos,
    ← one_add_targetSnr Rhat₁, div_lt_iff₀ (by linarith : (0 : ℝ) < 1 + ε₀), lt_div_iff₀ hP₁]
  constructor <;> intro h <;> linarith

private lemma integral_exp_lower_bound {P₀ P₁ ε₀ ε₁ : ℝ}
    (hP₁ : 0 < P₁) (hε₀ : 0 < ε₀) :
    ∫ y in (etaParam ε₀ P₀)..(etaParam ε₀ P₀ * (1 + ε₁)),
        Real.exp (-((P₀ / ε₀ * y - 1) / P₁)) * Real.exp (-y) =
      Real.exp (1 / P₁) * muRepaired (etaParam ε₀ P₀) ε₁ (1 / (P₁ * etaParam ε₀ P₀)) := by
  have hcongr : Set.EqOn
      (fun y : ℝ ↦ Real.exp (-((P₀ / ε₀ * y - 1) / P₁)) * Real.exp (-y))
      (fun y : ℝ ↦ Real.exp (1 / P₁) *
        Real.exp (-((1 / (P₁ * etaParam ε₀ P₀) + 1) * y)))
      (Set.uIcc (etaParam ε₀ P₀) (etaParam ε₀ P₀ * (1 + ε₁))) := by
    intro y _; dsimp only
    rw [← Real.exp_add, ← Real.exp_add]; congr 1
    rw [etaParam_def]; field_simp [hP₁.ne', hε₀.ne']; ring
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
    ← muRepaired_eq_intervalIntegral]

private lemma measureReal_rect_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g₀ g₁ : Ω → ℝ} (hind : IndepFun g₀ g₁ P)
    (hg₀ : HasLaw g₀ (expMeasure 1) P) (hg₁ : HasLaw g₁ (expMeasure 1) P)
    {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : 0 ≤ a₁) (hab₁ : a₁ < b₁) (ha₂ : 0 ≤ a₂) (hab₂ : a₂ < b₂)
    {E : Set Ω} (hsub : ∀ ω, a₁ < g₀ ω → g₀ ω < b₁ → a₂ < g₁ ω → g₁ ω < b₂ → ω ∈ E) :
    0 < P.real E := by
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  have _ : IsProbabilityMeasure P := hg₀.isProbabilityMeasure
  let R : Set Ω := g₀ ⁻¹' Set.Ioo a₁ b₁ ∩ g₁ ⁻¹' Set.Ioo a₂ b₂
  have hRE : R ⊆ E := fun ω ⟨⟨h0l, h0r⟩, ⟨h1l, h1r⟩⟩ ↦ hsub ω h0l h0r h1l h1r
  have hinter : P R = P (g₀ ⁻¹' Set.Ioo a₁ b₁) * P (g₁ ⁻¹' Set.Ioo a₂ b₂) :=
    hind.measure_inter_preimage_eq_mul (Set.Ioo a₁ b₁) (Set.Ioo a₂ b₂)
      measurableSet_Ioo measurableSet_Ioo
  have hreal : P.real R =
      (expMeasure 1).real (Set.Ioo a₁ b₁) * (expMeasure 1).real (Set.Ioo a₂ b₂) := by
    rw [measureReal_def, hinter, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
      measureReal_preimage_expMeasure_one hg₀ measurableSet_Ioo,
      measureReal_preimage_expMeasure_one hg₁ measurableSet_Ioo]
  have hpos₀ : 0 < (expMeasure 1).real (Set.Ioo a₁ b₁) := by
    rw [measureReal_Ioo_expMeasure_one ha₁ hab₁.le, sub_pos, Real.exp_lt_exp]; linarith
  have hpos₁ : 0 < (expMeasure 1).real (Set.Ioo a₂ b₂) := by
    rw [measureReal_Ioo_expMeasure_one ha₂ hab₂.le, sub_pos, Real.exp_lt_exp]; linarith
  exact lt_of_lt_of_le (hreal ▸ mul_pos hpos₀ hpos₁) (measureReal_mono hRE (measure_ne_top P E))

private lemma pos_of_witness_rect {a₁ b₁ a₂ b₂ val : ℝ}
    (ha₁ : 0 ≤ a₁) (hab₁ : a₁ < b₁) (ha₂ : 0 ≤ a₂) (hab₂ : a₂ < b₂)
    (E : ∀ {Ω : Type}, (Ω → Fin 2 → ℂ) → Set Ω)
    (hval : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → Fin 2 → ℂ},
      HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 1) P →
      P.real (E h) = val)
    (hsub : ∀ {Ω : Type} (h : Ω → Fin 2 → ℂ) (ω : Ω),
      a₁ < channelGain (h ω 0) → channelGain (h ω 0) < b₁ →
      a₂ < channelGain (h ω 1) → channelGain (h ω 1) < b₂ → ω ∈ E h) :
    0 < val := by
  obtain ⟨Ω, _, P, _, h, hh⟩ := exists_crNomaChannel_witness
  rw [← hval hh]
  exact measureReal_rect_pos (indepFun_channelGain hh) (hasLaw_channelGain_zero hh)
    (hasLaw_channelGain_one hh) ha₁ hab₁ ha₂ hab₂ (hsub h)

/-! ### Appendix A Double-Integral Reduction -/

/-- Hidden constraint ordering the lower and upper Case II inner bounds on `g₁`:
`(P₀ / ε₀ * y - 1) / P₁ < ((1 + ε₀) * (1 + ε₁) - (1 + P₀ * y)) / P₁ ↔ y < η₀ * (1 + ε₁)`. -/
theorem caseII_bounds_lt_iff {P₀ P₁ ε₀ ε₁ y : ℝ}
    (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) (hε₀ : 0 < ε₀) :
    (P₀ / ε₀ * y - 1) / P₁ < ((1 + ε₀) * (1 + ε₁) - (1 + P₀ * y)) / P₁ ↔
      y < etaParam ε₀ P₀ * (1 + ε₁) := by
  rw [div_lt_div_iff_of_pos_right hP₁, etaParam_def]
  have h1ε : 0 < 1 + ε₀ := by linarith
  have hcoef : 0 < (1 + ε₀) * P₀ / ε₀ := by positivity
  have hid₁ : (P₀ / ε₀ * y - 1) - ((1 + ε₀) * (1 + ε₁) - (1 + P₀ * y)) =
      ((1 + ε₀) * P₀ / ε₀) * y - (1 + ε₀) * (1 + ε₁) := by
    field_simp [hε₀.ne']; ring
  have hid₂ : ((1 + ε₀) * P₀ / ε₀) * (ε₀ / P₀ * (1 + ε₁)) = (1 + ε₀) * (1 + ε₁) := by
    field_simp [hP₀.ne', hε₀.ne']
  constructor <;> intro h
  · have h' : ((1 + ε₀) * P₀ / ε₀) * y <
        ((1 + ε₀) * P₀ / ε₀) * (ε₀ / P₀ * (1 + ε₁)) := by rw [hid₂]; linarith [hid₁]
    exact lt_of_mul_lt_mul_left h' hcoef.le
  · have h' := mul_lt_mul_of_pos_left h hcoef
    rw [hid₂] at h'; linarith [hid₁]

/-- Positivity range of the Case II upper bound on `g₁`:
`0 < ((1 + ε₀) * (1 + ε₁) - (1 + P₀ * y)) / P₁ ↔ y < η₀ * (1 + ε₁) + ε₁ / P₀`. -/
theorem caseII_upper_pos_iff {P₀ P₁ ε₀ ε₁ y : ℝ} (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) :
    0 < ((1 + ε₀) * (1 + ε₁) - (1 + P₀ * y)) / P₁ ↔
      y < etaParam ε₀ P₀ * (1 + ε₁) + ε₁ / P₀ := by
  rw [div_pos_iff_of_pos_right hP₁, sub_pos, etaParam_def]
  have hmul : P₀ * (ε₀ / P₀ * (1 + ε₁) + ε₁ / P₀) = ε₀ * (1 + ε₁) + ε₁ := by
    field_simp [hP₀.ne']
  constructor <;> intro h
  · have h' : P₀ * y < P₀ * (ε₀ / P₀ * (1 + ε₁) + ε₁ / P₀) := by rw [hmul]; linarith
    exact lt_of_mul_lt_mul_left h' hP₀.le
  · have h' := mul_lt_mul_of_pos_left h hP₀
    rw [hmul] at h'; linarith

/-- Membership characterization of the Case II outage event in terms of the bivariate strip
bounds on `(g₀, g₁)`. -/
theorem outageEventII_mem_iff {Ω : Type*} {P₀ P₁ Rhat₀ Rhat₁ : ℝ} {g₀ g₁ : Ω → ℝ}
    (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) (hR₀ : 0 < Rhat₀) (ω : Ω) :
    ω ∈ outageEventII P₀ P₁ Rhat₀ Rhat₁ g₀ g₁ ↔
      etaParam (targetSnr Rhat₀) P₀ < g₀ ω ∧
        g₀ ω < etaParam (targetSnr Rhat₀) P₀ * (1 + targetSnr Rhat₁) ∧
        (P₀ / targetSnr Rhat₀ * g₀ ω - 1) / P₁ < g₁ ω ∧
        g₁ ω < ((1 + targetSnr Rhat₀) * (1 + targetSnr Rhat₁) -
          (1 + P₀ * g₀ ω)) / P₁ := by
  set ε₀ := targetSnr Rhat₀; set ε₁ := targetSnr Rhat₁; set η₀ := etaParam ε₀ P₀
  have hε₀ := targetSnr_pos hR₀
  have hη₀ := etaParam_pos hε₀ hP₀
  rw [outageEventII_def, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hτ, hgt, hr⟩
    have hg₀_gt : η₀ < g₀ ω := (interferenceThreshold_pos_iff hP₀ hε₀).mp hτ
    have hg₁_lb : (P₀ / ε₀ * g₀ ω - 1) / P₁ < g₁ ω := by
      rw [div_lt_iff₀ hP₁]; linarith [threshold_eq_sub_one hτ]
    have hg₁_ub := (rateCaseII_lt_iff hP₀ hP₁ hε₀ (hη₀.trans hg₀_gt).le hτ hgt).mp hr
    exact ⟨hg₀_gt, (caseII_bounds_lt_iff hP₀ hP₁ hε₀).mp (hg₁_lb.trans hg₁_ub), hg₁_lb, hg₁_ub⟩
  · rintro ⟨hg₀_gt, _, hg₁_lb, hg₁_ub⟩
    have hτ := (interferenceThreshold_pos_iff hP₀ hε₀).mpr hg₀_gt
    have hgt : interferenceThreshold P₀ ε₀ (g₀ ω) < P₁ * g₁ ω := by
      rw [div_lt_iff₀ hP₁] at hg₁_lb; linarith [threshold_eq_sub_one hτ]
    exact ⟨hτ, hgt, (rateCaseII_lt_iff hP₀ hP₁ hε₀ (hη₀.trans hg₀_gt).le hτ hgt).mpr hg₁_ub⟩

/-- Appendix A double-integral reduction for `P_out^(II)` under independent unit-rate
exponential channel gains `g₀, g₁ ~ expMeasure 1`. -/
theorem outageProbII_eq_integral_of_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {P₀ P₁ Rhat₀ Rhat₁ : ℝ} {g₀ g₁ : Ω → ℝ}
    (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) (hR₀ : 0 < Rhat₀) (hR₁ : 0 < Rhat₁)
    (hind : IndepFun g₀ g₁ P) (hg₀ : HasLaw g₀ (expMeasure 1) P)
    (hg₁ : HasLaw g₁ (expMeasure 1) P) :
    P.real (outageEventII P₀ P₁ Rhat₀ Rhat₁ g₀ g₁) =
      ∫ y in (etaParam (targetSnr Rhat₀) P₀)..
          (etaParam (targetSnr Rhat₀) P₀ * (1 + targetSnr Rhat₁)),
        (Real.exp (-((P₀ / targetSnr Rhat₀ * y - 1) / P₁)) -
          Real.exp (-(((1 + targetSnr Rhat₀) * (1 + targetSnr Rhat₁) -
            (1 + P₀ * y)) / P₁))) * Real.exp (-y) := by
  set ε₀ := targetSnr Rhat₀; set ε₁ := targetSnr Rhat₁; set η₀ := etaParam ε₀ P₀
  have hε₀ := targetSnr_pos hR₀; have hε₁ := targetSnr_pos hR₁
  have hη₀ := etaParam_pos hε₀ hP₀
  have hset : outageEventII P₀ P₁ Rhat₀ Rhat₁ g₀ g₁ =
      {ω | η₀ < g₀ ω ∧ g₀ ω < η₀ * (1 + ε₁) ∧
        (P₀ / ε₀ * g₀ ω - 1) / P₁ < g₁ ω ∧
        g₁ ω < ((1 + ε₀) * (1 + ε₁) - (1 + P₀ * g₀ ω)) / P₁} := by
    ext ω; exact outageEventII_mem_iff hP₀ hP₁ hR₀ ω
  rw [hset]
  refine measureReal_strip_Ioo hind hg₀ hg₁ (a := η₀) (b := η₀ * (1 + ε₁))
    (L := fun y ↦ (P₀ / ε₀ * y - 1) / P₁)
    (U := fun y ↦ ((1 + ε₀) * (1 + ε₁) - (1 + P₀ * y)) / P₁)
    hη₀.le (le_mul_of_one_le_right hη₀.le (by linarith)) (by fun_prop) (by fun_prop) ?_ ?_
  · exact fun y hy ↦ lowerBound_nonneg hP₀ hP₁ hε₀ hy.1
  · exact fun y hy ↦ ((caseII_bounds_lt_iff hP₀ hP₁ hε₀).mpr hy.2).le

/-- Appendix A double-integral reduction for `P_out^(II)` under a centered proper complex
Gaussian channel vector. -/
theorem outageProbII_eq_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {P₀ P₁ Rhat₀ Rhat₁ : ℝ} {h : Ω → Fin 2 → ℂ}
    (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) (hR₀ : 0 < Rhat₀) (hR₁ : 0 < Rhat₁)
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 1) P) :
    P.real (outageEventII P₀ P₁ Rhat₀ Rhat₁
        (fun ω ↦ channelGain (h ω 0)) (fun ω ↦ channelGain (h ω 1))) =
      ∫ y in (etaParam (targetSnr Rhat₀) P₀)..
          (etaParam (targetSnr Rhat₀) P₀ * (1 + targetSnr Rhat₁)),
        (Real.exp (-((P₀ / targetSnr Rhat₀ * y - 1) / P₁)) -
          Real.exp (-(((1 + targetSnr Rhat₀) * (1 + targetSnr Rhat₁) -
            (1 + P₀ * y)) / P₁))) * Real.exp (-y) :=
  outageProbII_eq_integral_of_exp hP₀ hP₁ hR₀ hR₁
    (indepFun_channelGain hh) (hasLaw_channelGain_zero hh) (hasLaw_channelGain_one hh)

/-! ### Theorem 1: Closed-Form Outage Probability in Case II -/

/-- Closed-form expression for `P_out^(II)` under independent unit-rate exponential channel
gains `g₀, g₁ ~ expMeasure 1`. -/
theorem outageProbII_eq_pOutIIExpr_of_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {P₀ P₁ Rhat₀ Rhat₁ : ℝ} {g₀ g₁ : Ω → ℝ}
    (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) (hR₀ : 0 < Rhat₀) (hR₁ : 0 < Rhat₁)
    (hind : IndepFun g₀ g₁ P) (hg₀ : HasLaw g₀ (expMeasure 1) P)
    (hg₁ : HasLaw g₁ (expMeasure 1) P) :
    P.real (outageEventII P₀ P₁ Rhat₀ Rhat₁ g₀ g₁) = pOutIIExpr P₀ P₁ Rhat₀ Rhat₁ := by
  set ε₀ := targetSnr Rhat₀; set ε₁ := targetSnr Rhat₁; set η₀ := etaParam ε₀ P₀
  have hε₀ := targetSnr_pos hR₀
  rw [outageProbII_eq_integral_of_exp hP₀ hP₁ hR₀ hR₁ hind hg₀ hg₁]
  have hsub :
      (fun y : ℝ ↦ (Real.exp (-((P₀ / ε₀ * y - 1) / P₁)) -
          Real.exp (-(((1 + ε₀) * (1 + ε₁) - (1 + P₀ * y)) / P₁))) * Real.exp (-y)) =
        fun y : ℝ ↦
          Real.exp (-((P₀ / ε₀ * y - 1) / P₁)) * Real.exp (-y) -
          Real.exp (-(((1 + ε₀) * (1 + ε₁) - (1 + P₀ * y)) / P₁)) * Real.exp (-y) := by
    funext y; ring
  rw [hsub, intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    integral_exp_lower_bound hP₁ hε₀]
  have hcongr₂ : Set.EqOn
      (fun y : ℝ ↦ Real.exp (-(((1 + ε₀) * (1 + ε₁) - (1 + P₀ * y)) / P₁)) * Real.exp (-y))
      (fun y : ℝ ↦ Real.exp (-(ε₀ + ε₁ + ε₀ * ε₁) / P₁) *
        Real.exp (-((-P₀ / P₁ + 1) * y)))
      (Set.uIcc η₀ (η₀ * (1 + ε₁))) := by
    intro y _; dsimp only
    rw [← Real.exp_add, ← Real.exp_add]; congr 1
    field_simp [hP₁.ne']; ring
  rw [intervalIntegral.integral_congr hcongr₂, intervalIntegral.integral_const_mul,
    ← muRepaired_eq_intervalIntegral, pOutIIExpr_def]

/-- Closed-form expression for `P_out^(II)` under a centered proper complex Gaussian channel
vector. -/
theorem outageProbII_eq_pOutIIExpr {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {P₀ P₁ Rhat₀ Rhat₁ : ℝ} {h : Ω → Fin 2 → ℂ}
    (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) (hR₀ : 0 < Rhat₀) (hR₁ : 0 < Rhat₁)
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 1) P) :
    P.real (outageEventII P₀ P₁ Rhat₀ Rhat₁
        (fun ω ↦ channelGain (h ω 0)) (fun ω ↦ channelGain (h ω 1))) =
      pOutIIExpr P₀ P₁ Rhat₀ Rhat₁ :=
  outageProbII_eq_pOutIIExpr_of_exp hP₀ hP₁ hR₀ hR₁
    (indepFun_channelGain hh) (hasLaw_channelGain_zero hh) (hasLaw_channelGain_one hh)

/-! ### Theorem 2: Closed-Form Outage Probabilities in Cases I and III -/

/-- Closed-form expression for `P_out^(I)` under independent unit-rate exponential channel
gains `g₀, g₁ ~ expMeasure 1`. -/
theorem outageProbI_eq_pOutIExpr_of_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {P₀ P₁ Rhat₀ Rhat₁ : ℝ} {g₀ g₁ : Ω → ℝ}
    (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) (hR₀ : 0 < Rhat₀) (hR₁ : 0 < Rhat₁)
    (hind : IndepFun g₀ g₁ P) (hg₀ : HasLaw g₀ (expMeasure 1) P)
    (hg₁ : HasLaw g₁ (expMeasure 1) P) :
    P.real (outageEventI P₀ P₁ Rhat₀ Rhat₁ g₀ g₁) = pOutIExpr P₀ P₁ Rhat₀ Rhat₁ := by
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  have _ : IsProbabilityMeasure P := hg₀.isProbabilityMeasure
  set ε₀ := targetSnr Rhat₀; set ε₁ := targetSnr Rhat₁
  set η₀ := etaParam ε₀ P₀; set η₁ := etaParam ε₁ P₁
  set b := η₀ * (1 + ε₁)
  have hε₀ := targetSnr_pos hR₀; have hε₁ := targetSnr_pos hR₁
  have hη₀ := etaParam_pos hε₀ hP₀; have hη₁ := etaParam_pos hε₁ hP₁
  have hb_eq : P₀ / ε₀ * b - 1 = ε₁ := by
    have h := mul_etaParam_mul hP₀.ne' hε₀.ne' (t := 1 + ε₁)
    linarith [show b = η₀ * (1 + ε₁) from rfl]
  let A₁ : Set Ω := {ω | η₀ < g₀ ω ∧ g₀ ω ≤ b ∧ g₁ ω ≤ (P₀ / ε₀ * g₀ ω - 1) / P₁}
  let A₂ : Set Ω := g₀ ⁻¹' Set.Ioi b ∩ g₁ ⁻¹' Set.Iio η₁
  have hae : outageEventI P₀ P₁ Rhat₀ Rhat₁ g₀ g₁ =ᵐ[P] (A₁ ∪ A₂) := by
    filter_upwards [TauCeti.Probability.ae_pos_of_hasLaw_expMeasure hg₁,
      ae_ne_of_hasLaw_expMeasure_one hg₀ b] with ω hg₁_pos hg₀_ne
    rw [outageEventI_def, mem_union, mem_ofPred_eq, mem_ofPred_eq]
    simp only [A₂, mem_inter_iff, mem_preimage, mem_Ioi, mem_Iio]
    have hrate : rateCaseI P₁ (g₁ ω) < Rhat₁ ↔ g₁ ω < η₁ := by
      dsimp only [η₁]
      rw [rateCaseI_def, logb_two_one_add_lt_iff (mul_nonneg hP₁.le hg₁_pos.le), etaParam_def,
        lt_div_iff₀ hP₁, mul_comm]
    have hτ_iff : 0 < interferenceThreshold P₀ ε₀ (g₀ ω) ↔ η₀ < g₀ ω :=
      interferenceThreshold_pos_iff hP₀ hε₀
    constructor
    · rintro ⟨hτ, hle, hr⟩
      have hg₁_le : g₁ ω ≤ (P₀ / ε₀ * g₀ ω - 1) / P₁ := by
        rw [le_div_iff₀ hP₁]; linarith [threshold_eq_sub_one hτ]
      rcases le_or_gt (g₀ ω) b with hgb | hgb
      · exact Or.inl ⟨hτ_iff.mp hτ, hgb, hg₁_le⟩
      · exact Or.inr ⟨hgb, hrate.mp hr⟩
    · rintro (⟨hg₀_gt, hgb, hg₁_le⟩ | ⟨hgb, hg₁_lt⟩)
      · have hτ := hτ_iff.mpr hg₀_gt
        have hle : P₁ * g₁ ω ≤ interferenceThreshold P₀ ε₀ (g₀ ω) := by
          rw [le_div_iff₀ hP₁] at hg₁_le; linarith [threshold_eq_sub_one hτ]
        have hg₀_lt : g₀ ω < b := lt_of_le_of_ne hgb hg₀_ne
        have hub_lt : (P₀ / ε₀ * g₀ ω - 1) / P₁ < η₁ := by
          dsimp only [η₁]; rw [etaParam_def, div_lt_div_iff_of_pos_right hP₁]
          nlinarith [div_pos hP₀ hε₀, hb_eq]
        exact ⟨hτ, hle, hrate.mpr (lt_of_le_of_lt hg₁_le hub_lt)⟩
      · have hg₀_gt : η₀ < g₀ ω :=
          (le_mul_of_one_le_right hη₀.le (by linarith)).trans_lt hgb
        have hτ := hτ_iff.mpr hg₀_gt
        have hη₁_lt : η₁ < (P₀ / ε₀ * g₀ ω - 1) / P₁ := by
          dsimp only [η₁]; rw [etaParam_def, div_lt_div_iff_of_pos_right hP₁]
          nlinarith [div_pos hP₀ hε₀, hb_eq]
        have hle : P₁ * g₁ ω ≤ interferenceThreshold P₀ ε₀ (g₀ ω) := by
          have hg₁_le := (hg₁_lt.trans hη₁_lt).le
          rw [le_div_iff₀ hP₁] at hg₁_le; linarith [threshold_eq_sub_one hτ]
        exact ⟨hτ, hle, hrate.mpr hg₁_lt⟩
  have hdisj : Disjoint A₁ A₂ := by
    rw [Set.disjoint_left]; intro ω h1 h2; exact (not_lt.mpr h1.2.1) h2.1
  have hA₂_meas : NullMeasurableSet A₂ P :=
    (hg₀.aemeasurable.nullMeasurable measurableSet_Ioi).inter
      (hg₁.aemeasurable.nullMeasurable measurableSet_Iio)
  rw [measureReal_congr hae, measureReal_union₀ hA₂_meas hdisj.aedisjoint]
  have hA₁ : P.real A₁ = Real.exp (-η₀) - Real.exp (-η₀ * (1 + ε₁)) -
      Real.exp (1 / P₁) * muRepaired η₀ ε₁ (1 / (P₁ * η₀)) := by
    have hstrip := measureReal_strip_Ioc_le hind hg₀ hg₁ (a := η₀) (b := b)
      (U := fun y ↦ (P₀ / ε₀ * y - 1) / P₁)
      hη₀.le (le_mul_of_one_le_right hη₀.le (by linarith)) (by fun_prop)
      fun y hy ↦ lowerBound_nonneg hP₀ hP₁ hε₀ hy.1
    change P.real A₁ = _ at hstrip
    have hsub :
        (fun y : ℝ ↦ (1 - Real.exp (-((P₀ / ε₀ * y - 1) / P₁))) * Real.exp (-y)) =
          fun y : ℝ ↦
            Real.exp (-y) - Real.exp (-((P₀ / ε₀ * y - 1) / P₁)) * Real.exp (-y) := by
      funext y; ring
    rw [hstrip, hsub, intervalIntegral.integral_sub
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      show b = η₀ * (1 + ε₁) from rfl, intervalIntegral_exp_neg,
      integral_exp_lower_bound hP₁ hε₀,
      show -(η₀ * (1 + ε₁)) = -η₀ * (1 + ε₁) by ring]
  have hA₂ : P.real A₂ = Real.exp (-η₀ * (1 + ε₁)) - Real.exp (-η₀ * (1 + ε₁) - η₁) := by
    have hinter : P A₂ = P (g₀ ⁻¹' Set.Ioi b) * P (g₁ ⁻¹' Set.Iio η₁) :=
      hind.measure_inter_preimage_eq_mul (Set.Ioi b) (Set.Iio η₁)
        measurableSet_Ioi measurableSet_Iio
    rw [measureReal_def, hinter, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
      measureReal_preimage_expMeasure_one hg₀ measurableSet_Ioi,
      measureReal_preimage_expMeasure_one hg₁ measurableSet_Iio,
      measureReal_Ioi_expMeasure_one (mul_pos hη₀ (by linarith)).le,
      measureReal_Iio_expMeasure_one hη₁.le, mul_sub, mul_one, ← Real.exp_add,
      show -b + -η₁ = -η₀ * (1 + ε₁) - η₁ by dsimp only [b]; ring,
      show -b = -η₀ * (1 + ε₁) by dsimp only [b]; ring]
  rw [hA₁, hA₂, pOutIExpr_def]; ring

/-- Closed-form expression for `P_out^(I)` under a centered proper complex Gaussian channel
vector. -/
theorem outageProbI_eq_pOutIExpr {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {P₀ P₁ Rhat₀ Rhat₁ : ℝ} {h : Ω → Fin 2 → ℂ}
    (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) (hR₀ : 0 < Rhat₀) (hR₁ : 0 < Rhat₁)
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 1) P) :
    P.real (outageEventI P₀ P₁ Rhat₀ Rhat₁
        (fun ω ↦ channelGain (h ω 0)) (fun ω ↦ channelGain (h ω 1))) =
      pOutIExpr P₀ P₁ Rhat₀ Rhat₁ :=
  outageProbI_eq_pOutIExpr_of_exp hP₀ hP₁ hR₀ hR₁
    (indepFun_channelGain hh) (hasLaw_channelGain_zero hh) (hasLaw_channelGain_one hh)

/-- Closed-form expression for `P_out^(III)` under independent unit-rate exponential channel
gains `g₀, g₁ ~ expMeasure 1`. -/
theorem outageProbIII_eq_pOutIIIExpr_of_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {P₀ P₁ Rhat₀ Rhat₁ : ℝ} {g₀ g₁ : Ω → ℝ}
    (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) (hR₀ : 0 < Rhat₀) (hR₁ : 0 < Rhat₁)
    (hind : IndepFun g₀ g₁ P) (hg₀ : HasLaw g₀ (expMeasure 1) P)
    (hg₁ : HasLaw g₁ (expMeasure 1) P) :
    P.real (outageEventIII P₀ P₁ Rhat₀ Rhat₁ g₀ g₁) = pOutIIIExpr P₀ P₁ Rhat₀ Rhat₁ := by
  set ε₀ := targetSnr Rhat₀; set ε₁ := targetSnr Rhat₁
  set η₀ := etaParam ε₀ P₀; set η₁ := etaParam ε₁ P₁
  have hε₀ := targetSnr_pos hR₀; have hε₁ := targetSnr_pos hR₁
  have hη₀ := etaParam_pos hε₀ hP₀; have hη₁ := etaParam_pos hε₁ hP₁
  have hae : outageEventIII P₀ P₁ Rhat₀ Rhat₁ g₀ g₁ =ᵐ[P]
      {ω | 0 < g₀ ω ∧ g₀ ω ≤ η₀ ∧ g₁ ω < η₁ * (1 + P₀ * g₀ ω)} := by
    filter_upwards [TauCeti.Probability.ae_pos_of_hasLaw_expMeasure hg₀,
      TauCeti.Probability.ae_pos_of_hasLaw_expMeasure hg₁] with ω hg₀_pos hg₁_pos
    rw [outageEventIII_def]; simp only [mem_ofPred_eq]
    rw [interferenceThreshold_eq_zero_iff hP₀ hε₀, rateCaseIII_def]
    have hden_pos : 0 < P₀ * g₀ ω + 1 := by linarith [mul_pos hP₀ hg₀_pos]
    have harg_nn : 0 ≤ P₁ * g₁ ω / (P₀ * g₀ ω + 1) :=
      div_nonneg (mul_nonneg hP₁.le hg₁_pos.le) hden_pos.le
    rw [logb_two_one_add_lt_iff harg_nn, div_lt_iff₀ hden_pos]
    have hlt_iff : P₁ * g₁ ω < ε₁ * (P₀ * g₀ ω + 1) ↔ g₁ ω < η₁ * (1 + P₀ * g₀ ω) := by
      dsimp only [η₁]; rw [etaParam_def]
      have hid : ε₁ * (P₀ * g₀ ω + 1) = P₁ * (ε₁ / P₁ * (1 + P₀ * g₀ ω)) := by
        field_simp [hP₁.ne']; ring
      rw [hid, mul_lt_mul_iff_right₀ hP₁]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨hg₀_pos, h1, hlt_iff.mp h2⟩, fun ⟨_, h1, h2⟩ ↦ ⟨h1, hlt_iff.mpr h2⟩⟩
  rw [measureReal_congr hae,
    measureReal_strip_Ioc_lt hind hg₀ hg₁ (a := 0) (b := η₀)
      (U := fun y ↦ η₁ * (1 + P₀ * y)) le_rfl hη₀.le (by fun_prop)
      fun y hy ↦ mul_nonneg hη₁.le (by linarith [mul_pos hP₀ hy.1])]
  have hsub : (fun y : ℝ ↦ (1 - Real.exp (-(η₁ * (1 + P₀ * y)))) * Real.exp (-y)) =
      fun y : ℝ ↦ Real.exp (-y) - Real.exp (-η₁) * Real.exp (-((P₀ * η₁ + 1) * y)) := by
    funext y
    have hexp : Real.exp (-(η₁ * (1 + P₀ * y))) * Real.exp (-y) =
        Real.exp (-η₁) * Real.exp (-((P₀ * η₁ + 1) * y)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    linarith [show (1 - Real.exp (-(η₁ * (1 + P₀ * y)))) * Real.exp (-y) =
      Real.exp (-y) - Real.exp (-(η₁ * (1 + P₀ * y))) * Real.exp (-y) by ring]
  have hc_pos : 0 < P₀ * η₁ + 1 := by positivity
  have h2 : ∫ y in (0 : ℝ)..η₀, Real.exp (-((P₀ * η₁ + 1) * y)) =
      (1 - Real.exp (-η₀ * (P₀ * η₁ + 1))) / (P₀ * η₁ + 1) := by
    rw [intervalIntegral_exp_neg_mul (P₀ * η₁ + 1) 0 η₀]
    split_ifs with h
    · exact absurd h hc_pos.ne'
    · simp only [mul_zero, neg_zero, Real.exp_zero]; ring_nf
  rw [hsub, intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral_exp_neg, h2, pOutIIIExpr_def]
  simp only [neg_zero, Real.exp_zero]; ring

/-- Closed-form expression for `P_out^(III)` under a centered proper complex Gaussian channel
vector. -/
theorem outageProbIII_eq_pOutIIIExpr {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {P₀ P₁ Rhat₀ Rhat₁ : ℝ} {h : Ω → Fin 2 → ℂ}
    (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) (hR₀ : 0 < Rhat₀) (hR₁ : 0 < Rhat₁)
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 1) P) :
    P.real (outageEventIII P₀ P₁ Rhat₀ Rhat₁
        (fun ω ↦ channelGain (h ω 0)) (fun ω ↦ channelGain (h ω 1))) =
      pOutIIIExpr P₀ P₁ Rhat₀ Rhat₁ :=
  outageProbIII_eq_pOutIIIExpr_of_exp hP₀ hP₁ hR₀ hR₁
    (indepFun_channelGain hh) (hasLaw_channelGain_zero hh) (hasLaw_channelGain_one hh)

/-! ### Corollary 1: Total Outage Probability -/

/-- Decomposition of the total RS outage probability into the sum of Case I, II, and III
outage probabilities for exponential channel gains. -/
theorem outageProbRS_eq_add_of_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {P₀ P₁ Rhat₀ Rhat₁ : ℝ} {g₀ g₁ : Ω → ℝ}
    (hg₀ : HasLaw g₀ (expMeasure 1) P) (hg₁ : HasLaw g₁ (expMeasure 1) P) :
    P.real (outageEventRS P₀ P₁ Rhat₀ Rhat₁ g₀ g₁) =
      P.real (outageEventI P₀ P₁ Rhat₀ Rhat₁ g₀ g₁) +
        P.real (outageEventII P₀ P₁ Rhat₀ Rhat₁ g₀ g₁) +
        P.real (outageEventIII P₀ P₁ Rhat₀ Rhat₁ g₀ g₁) := by
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  have _ : IsProbabilityMeasure P := hg₀.isProbabilityMeasure
  have hII_nm := nullMeasurableSet_outageEventII (P₀ := P₀) (P₁ := P₁) (Rhat₀ := Rhat₀)
    (Rhat₁ := Rhat₁) hg₀.aemeasurable hg₁.aemeasurable
  have hIII_nm := nullMeasurableSet_outageEventIII (P₀ := P₀) (P₁ := P₁) (Rhat₀ := Rhat₀)
    (Rhat₁ := Rhat₁) hg₀.aemeasurable hg₁.aemeasurable
  have hdisj12 := outageEventI_disjoint_II (P₀ := P₀) (P₁ := P₁) (Rhat₀ := Rhat₀)
    (Rhat₁ := Rhat₁) g₀ g₁
  have hdisj12_3 : Disjoint
      (outageEventI P₀ P₁ Rhat₀ Rhat₁ g₀ g₁ ∪ outageEventII P₀ P₁ Rhat₀ Rhat₁ g₀ g₁)
      (outageEventIII P₀ P₁ Rhat₀ Rhat₁ g₀ g₁) :=
    Disjoint.union_left (outageEventI_disjoint_III P₀ P₁ Rhat₀ Rhat₁ g₀ g₁)
      (outageEventII_disjoint_III P₀ P₁ Rhat₀ Rhat₁ g₀ g₁)
  rw [outageEventRS_eq_union,
    measureReal_union₀ hIII_nm hdisj12_3.aedisjoint,
    measureReal_union₀ hII_nm hdisj12.aedisjoint]

/-- Decomposition of the total RS outage probability into the sum of Case I, II, and III
outage probabilities under a centered proper complex Gaussian channel vector. -/
theorem outageProbRS_eq_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {P₀ P₁ Rhat₀ Rhat₁ : ℝ} {h : Ω → Fin 2 → ℂ}
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 1) P) :
    P.real (outageEventRS P₀ P₁ Rhat₀ Rhat₁
        (fun ω ↦ channelGain (h ω 0)) (fun ω ↦ channelGain (h ω 1))) =
      P.real (outageEventI P₀ P₁ Rhat₀ Rhat₁
          (fun ω ↦ channelGain (h ω 0)) (fun ω ↦ channelGain (h ω 1))) +
        P.real (outageEventII P₀ P₁ Rhat₀ Rhat₁
          (fun ω ↦ channelGain (h ω 0)) (fun ω ↦ channelGain (h ω 1))) +
        P.real (outageEventIII P₀ P₁ Rhat₀ Rhat₁
          (fun ω ↦ channelGain (h ω 0)) (fun ω ↦ channelGain (h ω 1))) :=
  outageProbRS_eq_add_of_exp (hasLaw_channelGain_zero hh) (hasLaw_channelGain_one hh)

/-- Closed-form total RS outage probability `P_out` under independent unit-rate exponential
channel gains `g₀, g₁ ~ expMeasure 1`. -/
theorem outageProbRS_eq_pOutExpr_of_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {P₀ P₁ Rhat₀ Rhat₁ : ℝ} {g₀ g₁ : Ω → ℝ}
    (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) (hR₀ : 0 < Rhat₀) (hR₁ : 0 < Rhat₁)
    (hind : IndepFun g₀ g₁ P) (hg₀ : HasLaw g₀ (expMeasure 1) P)
    (hg₁ : HasLaw g₁ (expMeasure 1) P) :
    P.real (outageEventRS P₀ P₁ Rhat₀ Rhat₁ g₀ g₁) = pOutExpr P₀ P₁ Rhat₀ Rhat₁ := by
  rw [outageProbRS_eq_add_of_exp hg₀ hg₁,
    outageProbI_eq_pOutIExpr_of_exp hP₀ hP₁ hR₀ hR₁ hind hg₀ hg₁,
    outageProbII_eq_pOutIIExpr_of_exp hP₀ hP₁ hR₀ hR₁ hind hg₀ hg₁,
    outageProbIII_eq_pOutIIIExpr_of_exp hP₀ hP₁ hR₀ hR₁ hind hg₀ hg₁,
    pOutIExpr_add_pOutIIExpr_add_pOutIIIExpr]

/-- Closed-form total RS outage probability `P_out` under a centered proper complex Gaussian
channel vector. -/
theorem outageProbRS_eq_pOutExpr {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {P₀ P₁ Rhat₀ Rhat₁ : ℝ} {h : Ω → Fin 2 → ℂ}
    (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) (hR₀ : 0 < Rhat₀) (hR₁ : 0 < Rhat₁)
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 1) P) :
    P.real (outageEventRS P₀ P₁ Rhat₀ Rhat₁
        (fun ω ↦ channelGain (h ω 0)) (fun ω ↦ channelGain (h ω 1))) =
      pOutExpr P₀ P₁ Rhat₀ Rhat₁ :=
  outageProbRS_eq_pOutExpr_of_exp hP₀ hP₁ hR₀ hR₁
    (indepFun_channelGain hh) (hasLaw_channelGain_zero hh) (hasLaw_channelGain_one hh)

/-! ### Primary User OMA Outage Equivalence -/

/-- Primary user outage probability under the proposed RS strategy equals the OMA outage
probability (`RS_CR_NOMA-arxiv.tex:170, 177, 198, 228`), for unit-rate exponential gains. -/
theorem outageProb0_rs_eq_oma_of_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {P₀ P₁ Rhat₀ : ℝ} {g₀ g₁ : Ω → ℝ}
    (hP₀ : 0 < P₀) (hP₁ : 0 ≤ P₁) (hR₀ : 0 < Rhat₀)
    (hg₀ : HasLaw g₀ (expMeasure 1) P) (hg₁ : HasLaw g₁ (expMeasure 1) P) :
    P.real {ω | rate0 P₀ P₁ (g₀ ω) (g₁ ω)
        (rsAlpha P₀ P₁ (targetSnr Rhat₀) (g₀ ω) (g₁ ω)) < Rhat₀} =
      P.real {ω | omaRate0 P₀ (g₀ ω) < Rhat₀} := by
  refine measureReal_congr ?_
  filter_upwards [TauCeti.Probability.ae_pos_of_hasLaw_expMeasure hg₀,
    TauCeti.Probability.ae_pos_of_hasLaw_expMeasure hg₁] with ω hg₀_pos hg₁_pos
  exact rate0_rsAlpha_lt_target_iff_omaRate0_lt hP₀ hP₁ hR₀ hg₀_pos.le hg₁_pos.le

/-- Exact primary user outage probability `1 - exp (-η₀)` under RS for exponential gains. -/
theorem outageProb0_rs_eq_of_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {P₀ P₁ Rhat₀ : ℝ} {g₀ g₁ : Ω → ℝ}
    (hP₀ : 0 < P₀) (hP₁ : 0 ≤ P₁) (hR₀ : 0 < Rhat₀)
    (hg₀ : HasLaw g₀ (expMeasure 1) P) (hg₁ : HasLaw g₁ (expMeasure 1) P) :
    P.real {ω | rate0 P₀ P₁ (g₀ ω) (g₁ ω)
        (rsAlpha P₀ P₁ (targetSnr Rhat₀) (g₀ ω) (g₁ ω)) < Rhat₀} =
      1 - Real.exp (-etaParam (targetSnr Rhat₀) P₀) := by
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  have _ : IsProbabilityMeasure P := hg₀.isProbabilityMeasure
  rw [outageProb0_rs_eq_oma_of_exp hP₀ hP₁ hR₀ hg₀ hg₁]
  have hae : {ω | omaRate0 P₀ (g₀ ω) < Rhat₀} =ᵐ[P]
      (g₀ ⁻¹' Set.Iio (etaParam (targetSnr Rhat₀) P₀)) := by
    filter_upwards [TauCeti.Probability.ae_pos_of_hasLaw_expMeasure hg₀] with ω hg₀_pos
    simp only [Set.mem_preimage, Set.mem_Iio]
    rw [omaRate0_def,
      logb_two_one_add_lt_iff (mul_nonneg hP₀.le hg₀_pos.le), etaParam_def, lt_div_iff₀ hP₀,
      mul_comm]
  rw [measureReal_congr hae, measureReal_preimage_expMeasure_one hg₀ measurableSet_Iio,
    measureReal_Iio_expMeasure_one (etaParam_pos (targetSnr_pos hR₀) hP₀).le]

/-- Primary user outage equivalence under a centered proper complex Gaussian channel vector:
the primary user `U₀` experiences the exact same outage probability in RS as in OMA. -/
theorem outageProb0_rs_eq_oma {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {P₀ P₁ Rhat₀ : ℝ} {h : Ω → Fin 2 → ℂ}
    (hP₀ : 0 < P₀) (hP₁ : 0 ≤ P₁) (hR₀ : 0 < Rhat₀)
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 1) P) :
    P.real {ω | rate0 P₀ P₁ (channelGain (h ω 0)) (channelGain (h ω 1))
          (rsAlpha P₀ P₁ (targetSnr Rhat₀)
            (channelGain (h ω 0)) (channelGain (h ω 1))) < Rhat₀} =
      P.real {ω | omaRate0 P₀ (channelGain (h ω 0)) < Rhat₀} :=
  outageProb0_rs_eq_oma_of_exp hP₀ hP₁ hR₀ (hasLaw_channelGain_zero hh) (hasLaw_channelGain_one hh)

/-- Exact primary user outage probability `1 - exp (-η₀)` under a centered proper complex
Gaussian channel vector. -/
theorem outageProb0_rs_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {P₀ P₁ Rhat₀ : ℝ} {h : Ω → Fin 2 → ℂ}
    (hP₀ : 0 < P₀) (hP₁ : 0 ≤ P₁) (hR₀ : 0 < Rhat₀)
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 1) P) :
    P.real {ω | rate0 P₀ P₁ (channelGain (h ω 0)) (channelGain (h ω 1))
          (rsAlpha P₀ P₁ (targetSnr Rhat₀)
            (channelGain (h ω 0)) (channelGain (h ω 1))) < Rhat₀} =
      1 - Real.exp (-etaParam (targetSnr Rhat₀) P₀) :=
  outageProb0_rs_eq_of_exp hP₀ hP₁ hR₀ (hasLaw_channelGain_zero hh) (hasLaw_channelGain_one hh)

/-! ### Strict Positivity and Bounds `(0, 1)` -/

/-- Strict positivity of `pOutIExpr` for positive powers and target rates. -/
theorem pOutIExpr_pos {P₀ P₁ Rhat₀ Rhat₁ : ℝ}
    (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) (hR₀ : 0 < Rhat₀) (hR₁ : 0 < Rhat₁) :
    0 < pOutIExpr P₀ P₁ Rhat₀ Rhat₁ := by
  set ε₀ := targetSnr Rhat₀; set ε₁ := targetSnr Rhat₁
  set η₀ := etaParam ε₀ P₀; set η₁ := etaParam ε₁ P₁
  have hε₀ := targetSnr_pos hR₀; have hε₁ := targetSnr_pos hR₁
  have hη₀ := etaParam_pos hε₀ hP₀; have hη₁ := etaParam_pos hε₁ hP₁
  refine pos_of_witness_rect (a₁ := η₀ * (1 + ε₁)) (b₁ := η₀ * (1 + ε₁) + 1)
    (a₂ := 0) (b₂ := η₁) (mul_pos hη₀ (by linarith)).le (lt_add_one _) le_rfl hη₁
    (fun h ↦ outageEventI P₀ P₁ Rhat₀ Rhat₁
      (fun ω ↦ channelGain (h ω 0)) (fun ω ↦ channelGain (h ω 1)))
    (fun hh ↦ outageProbI_eq_pOutIExpr hP₀ hP₁ hR₀ hR₁ hh)
    fun h ω hg₀_l _ hg₁_l hg₁_r ↦ ?_
  rw [outageEventI_def, mem_ofPred_eq]
  have hg₀_gt : η₀ < channelGain (h ω 0) :=
    lt_of_le_of_lt (le_mul_of_one_le_right hη₀.le (by linarith)) hg₀_l
  have hτ : 0 < interferenceThreshold P₀ ε₀ (channelGain (h ω 0)) :=
    (interferenceThreshold_pos_iff hP₀ hε₀).mpr hg₀_gt
  have h1 : P₀ / ε₀ * (η₀ * (1 + ε₁)) = 1 + ε₁ := mul_etaParam_mul hP₀.ne' hε₀.ne'
  have hε₁_lt : ε₁ < interferenceThreshold P₀ ε₀ (channelGain (h ω 0)) := by
    nlinarith [threshold_eq_sub_one hτ, show 0 < P₀ / ε₀ from div_pos hP₀ hε₀]
  have hg₁_mul : P₁ * channelGain (h ω 1) < ε₁ := by
    dsimp only [η₁] at hg₁_r; rw [etaParam_def, lt_div_iff₀ hP₁] at hg₁_r; linarith
  have hrate : rateCaseI P₁ (channelGain (h ω 1)) < Rhat₁ := by
    rw [rateCaseI_def, logb_two_one_add_lt_iff (mul_nonneg hP₁.le hg₁_l.le)]; exact hg₁_mul
  exact ⟨hτ, (hg₁_mul.trans hε₁_lt).le, hrate⟩

/-- Strict positivity of `pOutIIExpr` for positive powers and target rates. -/
theorem pOutIIExpr_pos {P₀ P₁ Rhat₀ Rhat₁ : ℝ}
    (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) (hR₀ : 0 < Rhat₀) (hR₁ : 0 < Rhat₁) :
    0 < pOutIIExpr P₀ P₁ Rhat₀ Rhat₁ := by
  set ε₀ := targetSnr Rhat₀; set ε₁ := targetSnr Rhat₁
  set η₀ := etaParam ε₀ P₀; set η₁ := etaParam ε₁ P₁
  have hε₀ := targetSnr_pos hR₀; have hε₁ := targetSnr_pos hR₁
  have hη₀ := etaParam_pos hε₀ hP₀; have hη₁ := etaParam_pos hε₁ hP₁
  refine pos_of_witness_rect (a₁ := η₀) (b₁ := η₀ * (1 + ε₁ / 2)) (a₂ := η₁ / 2) (b₂ := η₁)
    hη₀.le (lt_mul_of_one_lt_right hη₀ (by linarith)) (by positivity) (by linarith)
    (fun h ↦ outageEventII P₀ P₁ Rhat₀ Rhat₁
      (fun ω ↦ channelGain (h ω 0)) (fun ω ↦ channelGain (h ω 1)))
    (fun hh ↦ outageProbII_eq_pOutIIExpr hP₀ hP₁ hR₀ hR₁ hh)
    fun h ω hg₀_l hg₀_r hg₁_l hg₁_r ↦ ?_
  rw [outageEventII_mem_iff hP₀ hP₁ hR₀ ω]
  have hg₀_ub : channelGain (h ω 0) < η₀ * (1 + ε₁) :=
    hg₀_r.trans (mul_lt_mul_of_pos_left (by linarith) hη₀)
  have hmul : P₀ / ε₀ * channelGain (h ω 0) - 1 < ε₁ / 2 := by
    have h1 : P₀ / ε₀ * (η₀ * (1 + ε₁ / 2)) = 1 + ε₁ / 2 := mul_etaParam_mul hP₀.ne' hε₀.ne'
    nlinarith [show 0 < P₀ / ε₀ from div_pos hP₀ hε₀]
  have hlb : (P₀ / ε₀ * channelGain (h ω 0) - 1) / P₁ < η₁ / 2 := by
    dsimp only [η₁]; rw [etaParam_def, div_div, div_lt_div_iff₀ hP₁ (by positivity)]
    nlinarith [hmul]
  have hub : η₁ < ((1 + ε₀) * (1 + ε₁) - (1 + P₀ * channelGain (h ω 0))) / P₁ := by
    have h2 : P₀ * (η₀ * (1 + ε₁ / 2)) = ε₀ * (1 + ε₁ / 2) := by
      dsimp only [η₀]; rw [etaParam_def]; field_simp [hP₀.ne']
    dsimp only [η₁]; rw [etaParam_def, div_lt_div_iff_of_pos_right hP₁]
    nlinarith [mul_pos hε₀ hε₁]
  exact ⟨hg₀_l, hg₀_ub, hlb.trans hg₁_l, hg₁_r.trans hub⟩

/-- Strict positivity of `pOutIIIExpr` for positive powers and target rates. -/
theorem pOutIIIExpr_pos {P₀ P₁ Rhat₀ Rhat₁ : ℝ}
    (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) (hR₀ : 0 < Rhat₀) (hR₁ : 0 < Rhat₁) :
    0 < pOutIIIExpr P₀ P₁ Rhat₀ Rhat₁ := by
  set ε₀ := targetSnr Rhat₀; set ε₁ := targetSnr Rhat₁
  set η₀ := etaParam ε₀ P₀; set η₁ := etaParam ε₁ P₁
  have hε₀ := targetSnr_pos hR₀; have hε₁ := targetSnr_pos hR₁
  have hη₀ := etaParam_pos hε₀ hP₀; have hη₁ := etaParam_pos hε₁ hP₁
  refine pos_of_witness_rect (a₁ := 0) (b₁ := η₀) (a₂ := 0) (b₂ := η₁)
    le_rfl hη₀ le_rfl hη₁
    (fun h ↦ outageEventIII P₀ P₁ Rhat₀ Rhat₁
      (fun ω ↦ channelGain (h ω 0)) (fun ω ↦ channelGain (h ω 1)))
    (fun hh ↦ outageProbIII_eq_pOutIIIExpr hP₀ hP₁ hR₀ hR₁ hh)
    fun h ω hg₀_l hg₀_r hg₁_l hg₁_r ↦ ?_
  rw [outageEventIII_def, mem_ofPred_eq, interferenceThreshold_eq_zero_iff hP₀ hε₀,
    rateCaseIII_def]
  refine ⟨hg₀_r.le, ?_⟩
  have hden : 1 < P₀ * channelGain (h ω 0) + 1 := by linarith [mul_pos hP₀ hg₀_l]
  have hnn : 0 ≤ P₁ * channelGain (h ω 1) / (P₀ * channelGain (h ω 0) + 1) :=
    div_nonneg (mul_nonneg hP₁.le hg₁_l.le) (by linarith)
  rw [logb_two_one_add_lt_iff hnn, div_lt_iff₀ (by linarith)]
  dsimp only [η₁] at hg₁_r; rw [etaParam_def, lt_div_iff₀ hP₁] at hg₁_r
  nlinarith

/-- Strict positivity of `pOutExpr` for positive powers and target rates. -/
theorem pOutExpr_pos {P₀ P₁ Rhat₀ Rhat₁ : ℝ}
    (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) (hR₀ : 0 < Rhat₀) (hR₁ : 0 < Rhat₁) :
    0 < pOutExpr P₀ P₁ Rhat₀ Rhat₁ := by
  rw [← pOutIExpr_add_pOutIIExpr_add_pOutIIIExpr]
  linarith [pOutIExpr_pos hP₀ hP₁ hR₀ hR₁, pOutIIExpr_pos hP₀ hP₁ hR₀ hR₁,
    pOutIIIExpr_pos hP₀ hP₁ hR₀ hR₁]

/-- Strict upper bound `pOutExpr < 1` for positive powers and target rates. -/
theorem pOutExpr_lt_one {P₀ P₁ Rhat₀ Rhat₁ : ℝ}
    (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) (hR₀ : 0 < Rhat₀) (hR₁ : 0 < Rhat₁) :
    pOutExpr P₀ P₁ Rhat₀ Rhat₁ < 1 := by
  set ε₀ := targetSnr Rhat₀; set ε₁ := targetSnr Rhat₁
  set η₀ := etaParam ε₀ P₀
  have hε₀ := targetSnr_pos hR₀; have hε₁ := targetSnr_pos hR₁
  have hη₀ := etaParam_pos hε₀ hP₀
  set a₁ := η₀ * (1 + ε₁)
  set b₁ := a₁ + 1
  set a₂ := (P₀ / ε₀ * b₁ - 1) / P₁
  have h1 : P₀ / ε₀ * a₁ = 1 + ε₁ := mul_etaParam_mul hP₀.ne' hε₀.ne'
  have ha₁_nn : 0 ≤ a₁ := (mul_pos hη₀ (by linarith)).le
  have ha₂_pos : 0 < a₂ := by
    have h2 : ε₁ < P₀ / ε₀ * b₁ - 1 := by nlinarith [show 0 < P₀ / ε₀ from div_pos hP₀ hε₀]
    exact div_pos (hε₁.trans h2) hP₁
  have hcompl_pos : 0 < 1 - pOutExpr P₀ P₁ Rhat₀ Rhat₁ := by
    refine pos_of_witness_rect (a₁ := a₁) (b₁ := b₁) (a₂ := a₂) (b₂ := a₂ + 1)
      ha₁_nn (lt_add_one a₁) ha₂_pos.le (lt_add_one a₂)
      (fun h ↦ (outageEventRS P₀ P₁ Rhat₀ Rhat₁
        (fun ω ↦ channelGain (h ω 0)) (fun ω ↦ channelGain (h ω 1)))ᶜ)
      (fun {Ω _ P h} hh ↦ ?_)
      fun h ω hg₀_l hg₀_r hg₁_l _ ↦ ?_
    · have _ := hh.isProbabilityMeasure
      have hg₀_ae := (hasLaw_channelGain_zero hh).aemeasurable
      have hg₁_ae := (hasLaw_channelGain_one hh).aemeasurable
      have hRS_nm : NullMeasurableSet (outageEventRS P₀ P₁ Rhat₀ Rhat₁
          (fun ω ↦ channelGain (h ω 0)) (fun ω ↦ channelGain (h ω 1))) P := by
        rw [outageEventRS_eq_union]
        exact ((nullMeasurableSet_outageEventI hg₀_ae hg₁_ae).union
          (nullMeasurableSet_outageEventII hg₀_ae hg₁_ae)).union
          (nullMeasurableSet_outageEventIII hg₀_ae hg₁_ae)
      have hsum := measureReal_add_measureReal_compl₀ hRS_nm
      rw [probReal_univ, outageProbRS_eq_pOutExpr hP₀ hP₁ hR₀ hR₁ hh] at hsum
      linarith
    · rw [mem_compl_iff, outageEventRS_def, mem_ofPred_eq, not_lt]
      have hg₀_gt : η₀ < channelGain (h ω 0) :=
        lt_of_le_of_lt (le_mul_of_one_le_right hη₀.le (by linarith)) hg₀_l
      have hg₀_nn : 0 ≤ channelGain (h ω 0) := (hη₀.trans hg₀_gt).le
      have hτ : 0 < interferenceThreshold P₀ ε₀ (channelGain (h ω 0)) :=
        (interferenceThreshold_pos_iff hP₀ hε₀).mpr hg₀_gt
      have hgt : interferenceThreshold P₀ ε₀ (channelGain (h ω 0)) <
          P₁ * channelGain (h ω 1) := by
        have hb_lt : P₀ / ε₀ * channelGain (h ω 0) - 1 < P₀ / ε₀ * b₁ - 1 := by
          nlinarith [show 0 < P₀ / ε₀ from div_pos hP₀ hε₀]
        dsimp only [a₂] at hg₁_l; rw [div_lt_iff₀ hP₁] at hg₁_l
        linarith [threshold_eq_sub_one hτ]
      rw [rsAchievableRate1_eq_caseII hτ hgt, rateCaseII_eq_logb_joint hP₀ hε₀ hg₀_nn hτ hgt]
      have harg_pos : 0 < (1 + P₀ * channelGain (h ω 0) + P₁ * channelGain (h ω 1)) / (1 + ε₀) :=
        div_pos (by linarith [mul_nonneg hP₀.le hg₀_nn, hτ.trans hgt]) (by linarith)
      rw [Real.le_logb_iff_rpow_le (by norm_num) harg_pos, ← one_add_targetSnr Rhat₁,
        le_div_iff₀ (by linarith : (0 : ℝ) < 1 + ε₀)]
      have hPg₀ : ε₀ * (1 + ε₁) < P₀ * channelGain (h ω 0) := by
        have h2 : P₀ * a₁ = ε₀ * (1 + ε₁) := by
          dsimp only [a₁, η₀]; rw [etaParam_def]; field_simp [hP₀.ne']
        nlinarith
      have hPg₁ : ε₁ < P₁ * channelGain (h ω 1) := by
        have h2 : ε₁ < P₀ / ε₀ * b₁ - 1 := by nlinarith [show 0 < P₀ / ε₀ from div_pos hP₀ hε₀]
        dsimp only [a₂] at hg₁_l; rw [div_lt_iff₀ hP₁] at hg₁_l; linarith
      linarith
  linarith

end Papers.arxiv_2204_06157

end

end
