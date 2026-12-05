module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chongjun Ouyang, Hao Xu, Xujie Zang,
   Hongwen Yang, "Some Discussions on PHY Security in DF Relay", arXiv:2207.04601 (v1),
   https://arxiv.org/abs/2207.04601. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Probability.Distributions.ExponentialThreshold
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2207_04601.SystemModel
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Closed-Form Secrecy Outage Probabilities

This module formalizes Section III (`\label{Theorem_Case1_1}`, `\label{Theorem_Case2_1}`, and
`\label{Theorem_Case3_1}`) of Chongjun Ouyang, Hao Xu, Xujie Zang, and Hongwen Yang, *Some
Discussions on PHY Security in DF Relay* (`arXiv:2207.04601v1`), deriving exact closed-form
secrecy outage probability (SOP) formulas for Cases I–III under proper complex Gaussian Rayleigh
fading.

## Main declarations

* `Papers.«arxiv-2207.04601».sop1Expr`, `Papers.«arxiv-2207.04601».sop2Expr`,
  `Papers.«arxiv-2207.04601».sop3Expr`: closed-form algebraic SOP expressions for Cases I–III.
* `Papers.«arxiv-2207.04601».prob_channelCapacity_ge`: exact survival probability for a single
  Rayleigh AWGN hop.
* `Papers.«arxiv-2207.04601».prob_linkSecrecyCapacity_lt`,
  `Papers.«arxiv-2207.04601».prob_linkSecrecyCapacity_ge`: exact outage and survival
  probabilities for a Rayleigh wiretap link.
* `Papers.«arxiv-2207.04601».sopI_eq`, `Papers.«arxiv-2207.04601».sopII_eq`,
  `Papers.«arxiv-2207.04601».sopIII_eq`: exact SOP identities for Cases I–III under
  `HasLaw h (properComplexGaussianMeasure 0 1) P`, together with equal-power SNR specializations
  (`sopI_eq_avgSNR`, `sopII_eq_avgSNR`, `sopIII_eq_avgSNR`) and an explicit canonical Rayleigh
  non-vacuity witness (`exists_rayleigh_df_sop_witness`).

## Source correspondence

`conference_101719.tex` (`arXiv:2207.04601v1`):
* `\label{Theorem_Case1_1}` (Section III.A, Eqs. (9)–(10)): `sop1Expr`, `sopI_eq`,
  `sopI_eq_avgSNR`.
* `\label{Theorem_Case2_1}` (Section III.B): `sop2Expr`, `sopII_eq`, `sopII_eq_avgSNR`.
* `\label{Theorem_Case3_1}` (Section III.C): `sop3Expr`, `sopIII_eq`, `sopIII_eq_avgSNR`.
-/

public section

namespace Papers.arxiv_2207_04601

open MeasureTheory ProbabilityTheory Real

/-- Closed-form SOP expression for Case I. -/
noncomputable def sop1Expr (γD γR γE R : ℝ) : ℝ :=
  1 - Real.exp (-(2 ^ R - 1) / γR - (2 ^ R - 1) / γD) / (1 + (2 ^ R / γD) * γE)

/-- Definitional unfolding of `sop1Expr`. -/
theorem sop1Expr_def (γD γR γE R : ℝ) :
    sop1Expr γD γR γE R =
      1 - Real.exp (-(2 ^ R - 1) / γR - (2 ^ R - 1) / γD) / (1 + (2 ^ R / γD) * γE) := by
  rfl

/-- Closed-form SOP expression for Case II. -/
noncomputable def sop2Expr (γD γR γE R : ℝ) : ℝ :=
  1 - Real.exp (-(2 ^ R - 1) / γD - (2 ^ R - 1) / γR) / (1 + (2 ^ R / γR) * γE)

/-- Definitional unfolding of `sop2Expr`. -/
theorem sop2Expr_def (γD γR γE R : ℝ) :
    sop2Expr γD γR γE R =
      1 - Real.exp (-(2 ^ R - 1) / γD - (2 ^ R - 1) / γR) / (1 + (2 ^ R / γR) * γE) := by
  rfl

/-- Closed-form SOP expression for Case III. -/
noncomputable def sop3Expr (γD γR γE R : ℝ) : ℝ :=
  1 - Real.exp (-(2 ^ R - 1) / γD - (2 ^ R - 1) / γR) /
    ((1 + (2 ^ R / γD) * γE) * (1 + (2 ^ R / γR) * γE))

/-- Definitional unfolding of `sop3Expr`. -/
theorem sop3Expr_def (γD γR γE R : ℝ) :
    sop3Expr γD γR γE R =
      1 - Real.exp (-(2 ^ R - 1) / γD - (2 ^ R - 1) / γR) /
        ((1 + (2 ^ R / γD) * γE) * (1 + (2 ^ R / γR) * γE)) := by
  rfl

/-- Symmetry of `sop2Expr` in `(γR, γD)` with respect to `sop1Expr`. -/
theorem sop2Expr_eq_sop1Expr_swap (γD γR γE R : ℝ) :
    sop2Expr γD γR γE R = sop1Expr γR γD γE R := by
  rw [sop2Expr_def, sop1Expr_def]

/-! ### Link-level survival probabilities under unit-rate exponential power gains -/

private lemma two_rpow_sub_one_pos {R : ℝ} (hR : 0 < R) : 0 < (2 : ℝ) ^ R - 1 := by
  have h : (1 : ℝ) < (2 : ℝ) ^ R := by
    simpa using Real.one_lt_rpow one_lt_two hR
  linarith

/-- Exact survival probability of a direct Rayleigh hop: if `X ~ expMeasure 1`, `0 < γ`, and
`0 < R`, then `Pr(log₂(1 + γ * X) ≥ R) = exp(-(2^R - 1) / γ)`. -/
theorem prob_channelCapacity_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : HasLaw X (expMeasure 1) P)
    {γ R : ℝ} (hγ : 0 < γ) (hR : 0 < R) :
    P.real {ω | R ≤ Real.logb 2 (1 + γ * X ω)} = Real.exp (-(2 ^ R - 1) / γ) := by
  have h2R : 0 < (2 : ℝ) ^ R - 1 := two_rpow_sub_one_pos hR
  have hthres : 0 ≤ ((2 : ℝ) ^ R - 1) / γ := div_nonneg h2R.le hγ.le
  have hmeas_Ioi : MeasurableSet (Set.Ioi (((2 : ℝ) ^ R - 1) / γ)) := measurableSet_Ioi
  have hset : {ω | R ≤ Real.logb 2 (1 + γ * X ω)} =ᵐ[P]
      X ⁻¹' Set.Ioi (((2 : ℝ) ^ R - 1) / γ) := by
    have hpos : ∀ᵐ ω ∂P, 0 < X ω := TauCeti.Probability.ae_pos_of_hasLaw_expMeasure hX
    have hne : ∀ᵐ ω ∂P, X ω ≠ ((2 : ℝ) ^ R - 1) / γ := by
      have _ : NullSingletonClass (expMeasure 1) :=
        TauCeti.Probability.nullSingletonClass_expMeasure 1
      have h0 : P (X ⁻¹' {((2 : ℝ) ^ R - 1) / γ}) = 0 := by
        calc
          P (X ⁻¹' {((2 : ℝ) ^ R - 1) / γ}) = P.map X {((2 : ℝ) ^ R - 1) / γ} := by
            rw [Measure.map_apply_of_aemeasurable hX.aemeasurable (measurableSet_singleton _)]
          _ = expMeasure 1 {((2 : ℝ) ^ R - 1) / γ} := by rw [hX.map_eq]
          _ = 0 := measure_singleton _
      exact ae_iff.2 (by simpa [Set.preimage, Ne] using h0)
    filter_upwards [hpos, hne] with ω _ hω_ne
    simp only [Set.mem_preimage, Set.mem_Ioi]
    have hlog : R ≤ Real.logb 2 (1 + γ * X ω) ↔ (2 : ℝ) ^ R ≤ 1 + γ * X ω :=
      Real.le_logb_iff_rpow_le one_lt_two (by positivity)
    rw [hlog]
    constructor
    · intro hle
      have hdiv : ((2 : ℝ) ^ R - 1) / γ ≤ X ω := (div_le_iff₀ hγ).2 (by linarith)
      exact lt_of_le_of_ne hdiv hω_ne.symm
    · intro hlt
      have hmul : (2 : ℝ) ^ R - 1 < γ * X ω := by
        rw [mul_comm]
        exact (div_lt_iff₀ hγ).1 hlt
      linarith
  rw [measureReal_congr hset, measureReal_def]
  have hm : P (X ⁻¹' Set.Ioi (((2 : ℝ) ^ R - 1) / γ)) =
      expMeasure 1 (Set.Ioi (((2 : ℝ) ^ R - 1) / γ)) := by
    rw [← Measure.map_apply_of_aemeasurable hX.aemeasurable hmeas_Ioi, hX.map_eq]
  rw [hm, ← measureReal_def, TauCeti.Probability.measureReal_Ioi_expMeasure one_pos,
    ite_eq_left hthres]
  congr 1
  ring

/-- Exact outage probability of a single wiretap hop: if `X, Y ~ expMeasure 1` are independent,
`0 < γMain`, `0 ≤ γEve`, and `0 < R`, then
`Pr(max (log₂((1 + γMain * X) / (1 + γEve * Y))) 0 < R) =
  1 - exp(-(2^R - 1) / γMain) / (1 + (2^R / γMain) * γEve)`. -/
theorem prob_linkSecrecyCapacity_lt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hXY : IndepFun X Y P)
    (hX : HasLaw X (expMeasure 1) P) (hY : HasLaw Y (expMeasure 1) P)
    {γMain γEve R : ℝ} (hM : 0 < γMain) (hE : 0 ≤ γEve) (hR : 0 < R) :
    P.real {ω | max (Real.logb 2 ((1 + γMain * X ω) / (1 + γEve * Y ω))) 0 < R} =
      1 - Real.exp (-(2 ^ R - 1) / γMain) / (1 + (2 ^ R / γMain) * γEve) := by
  have h2R : 0 < (2 : ℝ) ^ R - 1 := two_rpow_sub_one_pos hR
  let N : ℝ → ℝ := fun y ↦ ((2 : ℝ) ^ R - 1) + (2 : ℝ) ^ R * γEve * y
  have hN_meas : Measurable N :=
    measurable_const.add (measurable_const.mul measurable_id)
  have hN_pos : ∀ y : ℝ, 0 < y → 0 < N y := fun y hy ↦ by
    dsimp only [N]
    have hmul : 0 ≤ (2 : ℝ) ^ R * γEve * y := by positivity
    linarith
  have hset : {ω | max (Real.logb 2 ((1 + γMain * X ω) / (1 + γEve * Y ω))) 0 < R} =ᵐ[P]
      {ω | X ω * (γMain - 0 * Y ω) < N (Y ω)} := by
    filter_upwards [TauCeti.Probability.ae_pos_of_hasLaw_expMeasure hX,
      TauCeti.Probability.ae_pos_of_hasLaw_expMeasure hY] with ω hωX hωY
    simp only [zero_mul, sub_zero, max_lt_iff, hR, and_true, N]
    have hden : 0 < 1 + γEve * Y ω := by positivity
    have hnum : 0 < 1 + γMain * X ω := by positivity
    rw [Real.logb_lt_iff_lt_rpow one_lt_two (div_pos hnum hden), div_lt_iff₀ hden]
    constructor <;> intro h <;> nlinarith
  rw [measureReal_congr hset,
    ProbabilityTheory.measureReal_mul_sub_lt_of_pos_of_nonpos hXY hX hY hM le_rfl hN_meas hN_pos]
  have hrate : 0 < 1 + (2 : ℝ) ^ R * γEve / γMain := by positivity
  have hint_eq : ∀ y : ℝ,
      Real.exp (-(1 * (N y / (γMain - 0 * y))) - 1 * y) =
        Real.exp (-((2 : ℝ) ^ R - 1) / γMain - (1 + (2 : ℝ) ^ R * γEve / γMain) * y) := by
    intro y
    congr 1
    dsimp only [N]
    field_simp [hM.ne']
    ring
  simp_rw [hint_eq, one_mul]
  have hint_val := ProbabilityTheory.integral_exp_sub_mul_Ioi (-((2 : ℝ) ^ R - 1) / γMain) hrate
  have hint_solved :
      ∫ y in Set.Ioi (0 : ℝ),
          Real.exp (-((2 : ℝ) ^ R - 1) / γMain - (1 + (2 : ℝ) ^ R * γEve / γMain) * y) =
        Real.exp (-((2 : ℝ) ^ R - 1) / γMain) / (1 + (2 : ℝ) ^ R * γEve / γMain) :=
    eq_div_of_mul_eq hrate.ne' (by rw [mul_comm]; exact hint_val)
  rw [hint_solved]
  congr 1
  congr 1
  field_simp [hM.ne']

private lemma measurable_logb_two : Measurable (fun t : ℝ ↦ Real.logb 2 t) :=
  Real.measurable_log.div_const (Real.log 2)

/-- Exact survival probability of a single wiretap hop under independent unit-rate exponential
power gains. -/
theorem prob_linkSecrecyCapacity_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hXY : IndepFun X Y P)
    (hX : HasLaw X (expMeasure 1) P) (hY : HasLaw Y (expMeasure 1) P)
    {γMain γEve R : ℝ} (hM : 0 < γMain) (hE : 0 ≤ γEve) (hR : 0 < R) :
    P.real {ω | R ≤ max (Real.logb 2 ((1 + γMain * X ω) / (1 + γEve * Y ω))) 0} =
      Real.exp (-(2 ^ R - 1) / γMain) / (1 + (2 ^ R / γMain) * γEve) := by
  have hmeas_fun : AEMeasurable
      (fun ω ↦ max (Real.logb 2 ((1 + γMain * X ω) / (1 + γEve * Y ω))) 0) P := by
    have hnum : AEMeasurable (fun ω ↦ 1 + γMain * X ω) P :=
      aemeasurable_const.add (aemeasurable_const.mul hX.aemeasurable)
    have hden : AEMeasurable (fun ω ↦ 1 + γEve * Y ω) P :=
      aemeasurable_const.add (aemeasurable_const.mul hY.aemeasurable)
    exact (measurable_logb_two.aemeasurable.comp_aemeasurable (hnum.div hden)).max
      aemeasurable_const
  have hnull : NullMeasurableSet
      {ω | max (Real.logb 2 ((1 + γMain * X ω) / (1 + γEve * Y ω))) 0 < R} P :=
    hmeas_fun.nullMeasurableSet_preimage (measurableSet_Iio (a := R))
  have hcompl :
      {ω | R ≤ max (Real.logb 2 ((1 + γMain * X ω) / (1 + γEve * Y ω))) 0} =
        {ω | max (Real.logb 2 ((1 + γMain * X ω) / (1 + γEve * Y ω))) 0 < R}ᶜ := by
    ext ω
    rw [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_ofPred_eq, not_lt]
  rw [hcompl, measureReal_compl₀ hnull, probReal_univ,
    prob_linkSecrecyCapacity_lt hXY hX hY hM hE hR]
  ring

/-! ### Independence of two-hop secrecy capacities and exact SOP theorems -/

private lemma aemeasurable_normSq_rayleigh {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → DFLink → ℂ}
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 1) P)
    (l : DFLink) :
    AEMeasurable (fun ω ↦ ‖h ω l‖ ^ 2) P :=
  (hasLaw_normSq_rayleigh hh l).aemeasurable

private lemma indepFun_normSq_links {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → DFLink → ℂ}
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 1) P)
    {a b : DFLink} (hab : a ≠ b) :
    IndepFun (fun ω ↦ ‖h ω a‖ ^ 2) (fun ω ↦ ‖h ω b‖ ^ 2) P :=
  (iIndepFun_normSq_rayleigh hh).indepFun hab

private lemma aemeasurable_linkSecrecyCapacity_normSq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {h : Ω → DFLink → ℂ}
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 1) P)
    (γMain γEve : ℝ) (a b : DFLink) :
    AEMeasurable (fun ω ↦ linkSecrecyCapacity γMain γEve (h ω a) (h ω b)) P := by
  have h1 : AEMeasurable (fun ω ↦ 1 + γMain * ‖h ω a‖ ^ 2) P :=
    aemeasurable_const.add (aemeasurable_const.mul (aemeasurable_normSq_rayleigh hh a))
  have h2 : AEMeasurable (fun ω ↦ 1 + γEve * ‖h ω b‖ ^ 2) P :=
    aemeasurable_const.add (aemeasurable_const.mul (aemeasurable_normSq_rayleigh hh b))
  have hfun : (fun ω ↦ linkSecrecyCapacity γMain γEve (h ω a) (h ω b)) =
      fun ω ↦ max (Real.logb 2 ((1 + γMain * ‖h ω a‖ ^ 2) / (1 + γEve * ‖h ω b‖ ^ 2))) 0 := by
    funext ω
    exact linkSecrecyCapacity_def γMain γEve (h ω a) (h ω b)
  rw [hfun]
  exact (measurable_logb_two.aemeasurable.comp_aemeasurable (h1.div h2)).max aemeasurable_const

private lemma aemeasurable_channelCapacity_normSq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {h : Ω → DFLink → ℂ}
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 1) P)
    (γ : ℝ) (a : DFLink) :
    AEMeasurable (fun ω ↦ channelCapacity γ (h ω a)) P := by
  have h1 : AEMeasurable (fun ω ↦ 1 + γ * ‖h ω a‖ ^ 2) P :=
    aemeasurable_const.add (aemeasurable_const.mul (aemeasurable_normSq_rayleigh hh a))
  have hfun : (fun ω ↦ channelCapacity γ (h ω a)) =
      fun ω ↦ Real.logb 2 (1 + γ * ‖h ω a‖ ^ 2) := by
    funext ω
    exact channelCapacity_def γ (h ω a)
  rw [hfun]
  exact measurable_logb_two.aemeasurable.comp_aemeasurable h1

private lemma indepFun_min_sop_split {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A B : Ω → ℝ}
    (hAB : IndepFun A B P) (hA : AEMeasurable A P) (hB : AEMeasurable B P)
    (R : ℝ) :
    P.real {ω | min (A ω) (B ω) < R} =
      1 - P.real {ω | R ≤ A ω} * P.real {ω | R ≤ B ω} := by
  have hmin_set : NullMeasurableSet {ω | min (A ω) (B ω) < R} P :=
    (hA.min hB).nullMeasurableSet_preimage (measurableSet_Iio (a := R))
  have hcompl : {ω | R ≤ min (A ω) (B ω)} = {ω | min (A ω) (B ω) < R}ᶜ := by
    ext ω
    rw [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_ofPred_eq, not_lt]
  have hinter : {ω | R ≤ min (A ω) (B ω)} = {ω | R ≤ A ω} ∩ {ω | R ≤ B ω} := by
    ext ω
    simp [le_min_iff]
  have hmul : P.real ({ω | R ≤ A ω} ∩ {ω | R ≤ B ω}) =
      P.real {ω | R ≤ A ω} * P.real {ω | R ≤ B ω} := by
    have hA_eq : A =ᵐ[P] hA.mk A := hA.ae_eq_mk
    have hB_eq : B =ᵐ[P] hB.mk B := hB.ae_eq_mk
    have hAB_mk : IndepFun (hA.mk A) (hB.mk B) P := hAB.congr hA_eq hB_eq
    have hsA : {ω | R ≤ A ω} =ᵐ[P] hA.mk A ⁻¹' Set.Ici R := by
      filter_upwards [hA_eq] with ω hω
      simp [Set.mem_preimage, Set.mem_Ici, hω]
    have hsB : {ω | R ≤ B ω} =ᵐ[P] hB.mk B ⁻¹' Set.Ici R := by
      filter_upwards [hB_eq] with ω hω
      simp [Set.mem_preimage, Set.mem_Ici, hω]
    have hsAB : ({ω | R ≤ A ω} ∩ {ω | R ≤ B ω}) =ᵐ[P]
        (hA.mk A ⁻¹' Set.Ici R ∩ hB.mk B ⁻¹' Set.Ici R) :=
      hsA.inter hsB
    rw [measureReal_congr hsAB, measureReal_congr hsA, measureReal_congr hsB]
    have hm := (indepFun_iff_measure_inter_preimage_eq_mul.1 hAB_mk)
      (Set.Ici R) (Set.Ici R) measurableSet_Ici measurableSet_Ici
    simp only [measureReal_def, hm, ENNReal.toReal_mul]
  have hc2 : {ω | min (A ω) (B ω) < R} = ({ω | R ≤ min (A ω) (B ω)})ᶜ := by
    rw [hcompl, compl_compl]
  have hcompl_eq : P.real {ω | min (A ω) (B ω) < R} =
      1 - P.real {ω | R ≤ min (A ω) (B ω)} := by
    have hs := measureReal_add_measureReal_compl₀ hmin_set
    rw [probReal_univ, ← hcompl] at hs
    linarith
  rw [hcompl_eq, hinter, hmul]

private lemma indepFun_link_pair_one_of_disjoint {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → DFLink → ℂ}
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 1) P)
    {a b c : DFLink} (hac : a ≠ c) (hbc : b ≠ c)
    (φ : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ) (hφ : Measurable (Function.uncurry φ)) (hψ : Measurable ψ) :
    IndepFun (fun ω ↦ φ (‖h ω a‖ ^ 2) (‖h ω b‖ ^ 2)) (fun ω ↦ ψ (‖h ω c‖ ^ 2)) P := by
  have hind := (iIndepFun_normSq_rayleigh hh).indepFun_prodMk₀
    (fun l ↦ aemeasurable_normSq_rayleigh hh l) a b c hac hbc
  exact hind.comp (φ := fun p : ℝ × ℝ ↦ φ p.1 p.2) (ψ := ψ) hφ hψ

private lemma indepFun_link_pair_two_of_disjoint {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → DFLink → ℂ}
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 1) P)
    {a b c d : DFLink} (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (φ ψ : ℝ → ℝ → ℝ) (hφ : Measurable (Function.uncurry φ))
    (hψ : Measurable (Function.uncurry ψ)) :
    IndepFun (fun ω ↦ φ (‖h ω a‖ ^ 2) (‖h ω b‖ ^ 2))
      (fun ω ↦ ψ (‖h ω c‖ ^ 2) (‖h ω d‖ ^ 2)) P := by
  have hind := (iIndepFun_normSq_rayleigh hh).indepFun_prodMk_prodMk₀
    (fun l ↦ aemeasurable_normSq_rayleigh hh l) a b c d hac had hbc hbd
  exact hind.comp (φ := fun p : ℝ × ℝ ↦ φ p.1 p.2) (ψ := fun p : ℝ × ℝ ↦ ψ p.1 p.2) hφ hψ

/-- Case I exact SOP: under independent standard Rayleigh fading
`HasLaw h (properComplexGaussianMeasure 0 1) P` and `0 < γD`, `0 < γR`, `0 ≤ γE`, `0 < R`,
`sopI P h γD γR γE R = sop1Expr γD γR γE R`. -/
theorem sopI_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → DFLink → ℂ}
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 1) P)
    {γD γR γE R : ℝ} (hD : 0 < γD) (hR : 0 < γR) (hE : 0 ≤ γE) (hRate : 0 < R) :
    sopI P h γD γR γE R = sop1Expr γD γR γE R := by
  have _ : IsProbabilityMeasure P := hh.isProbabilityMeasure
  rw [sopI_def]
  have hset_cap : {ω | secrecyCapacityI γD γR γE (h ω) < R} =
      {ω | min (secrecyCapacityRD1 γD γE (h ω)) (secrecyCapacitySR1 γR (h ω)) < R} := by
    ext ω
    change secrecyCapacityI γD γR γE (h ω) < R ↔
      min (secrecyCapacityRD1 γD γE (h ω)) (secrecyCapacitySR1 γR (h ω)) < R
    rw [secrecyCapacityI_eq_min hR.le (h ω)]
  rw [hset_cap]
  let φ : ℝ → ℝ → ℝ := fun x y ↦ max (Real.logb 2 ((1 + γD * x) / (1 + γE * y))) 0
  let ψ : ℝ → ℝ := fun z ↦ Real.logb 2 (1 + γR * z)
  have hφ_meas : Measurable (Function.uncurry φ) := by
    have hnum : Measurable fun p : ℝ × ℝ ↦ 1 + γD * p.1 :=
      measurable_const.add (measurable_const.mul measurable_fst)
    have hden : Measurable fun p : ℝ × ℝ ↦ 1 + γE * p.2 :=
      measurable_const.add (measurable_const.mul measurable_snd)
    exact (measurable_logb_two.comp (hnum.div hden)).max measurable_const
  have hψ_meas : Measurable ψ :=
    measurable_logb_two.comp (measurable_const.add (measurable_const.mul measurable_id))
  have hind : IndepFun (fun ω ↦ secrecyCapacityRD1 γD γE (h ω))
      (fun ω ↦ secrecyCapacitySR1 γR (h ω)) P := by
    have hRD_eq : (fun ω ↦ secrecyCapacityRD1 γD γE (h ω)) =
        fun ω ↦ φ (‖h ω DFLink.rd‖ ^ 2) (‖h ω DFLink.re‖ ^ 2) := by
      funext ω
      exact secrecyCapacityRD1_def γD γE (h ω) |>.trans (linkSecrecyCapacity_def _ _ _ _)
    have hSR_eq : (fun ω ↦ secrecyCapacitySR1 γR (h ω)) = fun ω ↦ ψ (‖h ω DFLink.sr‖ ^ 2) := by
      funext ω
      exact secrecyCapacitySR1_def γR (h ω) |>.trans (channelCapacity_def _ _)
    rw [hRD_eq, hSR_eq]
    exact indepFun_link_pair_one_of_disjoint hh (by decide) (by decide) φ ψ hφ_meas hψ_meas
  have hRD_meas : AEMeasurable (fun ω ↦ secrecyCapacityRD1 γD γE (h ω)) P := by
    have hfn : (fun ω ↦ secrecyCapacityRD1 γD γE (h ω)) =
        fun ω ↦ linkSecrecyCapacity γD γE (h ω DFLink.rd) (h ω DFLink.re) :=
      funext fun ω ↦ secrecyCapacityRD1_def γD γE (h ω)
    rw [hfn]
    exact aemeasurable_linkSecrecyCapacity_normSq hh γD γE DFLink.rd DFLink.re
  have hSR_meas : AEMeasurable (fun ω ↦ secrecyCapacitySR1 γR (h ω)) P := by
    have hfn : (fun ω ↦ secrecyCapacitySR1 γR (h ω)) =
        fun ω ↦ channelCapacity γR (h ω DFLink.sr) :=
      funext fun ω ↦ secrecyCapacitySR1_def γR (h ω)
    rw [hfn]
    exact aemeasurable_channelCapacity_normSq hh γR DFLink.sr
  rw [indepFun_min_sop_split hind hRD_meas hSR_meas R]
  have hRD_prob : P.real {ω | R ≤ secrecyCapacityRD1 γD γE (h ω)} =
      Real.exp (-(2 ^ R - 1) / γD) / (1 + (2 ^ R / γD) * γE) := by
    have hs : {ω | R ≤ secrecyCapacityRD1 γD γE (h ω)} =
        {ω | R ≤ max (Real.logb 2 ((1 + γD * ‖h ω .rd‖ ^ 2) / (1 + γE * ‖h ω .re‖ ^ 2))) 0} := by
      ext ω
      simp only [Set.mem_ofPred_eq, secrecyCapacityRD1_def, linkSecrecyCapacity_def]
    rw [hs]
    exact prob_linkSecrecyCapacity_ge (indepFun_normSq_links hh (by decide))
      (hasLaw_normSq_rayleigh hh .rd) (hasLaw_normSq_rayleigh hh .re) hD hE hRate
  have hSR_prob : P.real {ω | R ≤ secrecyCapacitySR1 γR (h ω)} =
      Real.exp (-(2 ^ R - 1) / γR) := by
    have hs : {ω | R ≤ secrecyCapacitySR1 γR (h ω)} =
        {ω | R ≤ Real.logb 2 (1 + γR * ‖h ω .sr‖ ^ 2)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, secrecyCapacitySR1_def, channelCapacity_def]
    rw [hs]
    exact prob_channelCapacity_ge (hasLaw_normSq_rayleigh hh .sr) hR hRate
  rw [hRD_prob, hSR_prob, sop1Expr_def]
  have hexp : -(2 ^ R - 1) / γR - (2 ^ R - 1) / γD =
      -(2 ^ R - 1) / γD + -(2 ^ R - 1) / γR := by ring
  rw [hexp, Real.exp_add]
  ring

/-- Case II exact SOP: under independent standard Rayleigh fading
`HasLaw h (properComplexGaussianMeasure 0 1) P` and `0 < γD`, `0 < γR`, `0 ≤ γE`, `0 < R`,
`sopII P h γD γR γE R = sop2Expr γD γR γE R`. -/
theorem sopII_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → DFLink → ℂ}
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 1) P)
    {γD γR γE R : ℝ} (hD : 0 < γD) (hR : 0 < γR) (hE : 0 ≤ γE) (hRate : 0 < R) :
    sopII P h γD γR γE R = sop2Expr γD γR γE R := by
  have _ : IsProbabilityMeasure P := hh.isProbabilityMeasure
  rw [sopII_def]
  have hset_cap : {ω | secrecyCapacityII γD γR γE (h ω) < R} =
      {ω | min (secrecyCapacitySR2 γR γE (h ω)) (secrecyCapacityRD2 γD (h ω)) < R} := by
    ext ω
    change secrecyCapacityII γD γR γE (h ω) < R ↔
      min (secrecyCapacitySR2 γR γE (h ω)) (secrecyCapacityRD2 γD (h ω)) < R
    rw [secrecyCapacityII_eq_min hD.le (h ω)]
  rw [hset_cap]
  let φ : ℝ → ℝ → ℝ := fun x y ↦ max (Real.logb 2 ((1 + γR * x) / (1 + γE * y))) 0
  let ψ : ℝ → ℝ := fun z ↦ Real.logb 2 (1 + γD * z)
  have hφ_meas : Measurable (Function.uncurry φ) := by
    have hnum : Measurable fun p : ℝ × ℝ ↦ 1 + γR * p.1 :=
      measurable_const.add (measurable_const.mul measurable_fst)
    have hden : Measurable fun p : ℝ × ℝ ↦ 1 + γE * p.2 :=
      measurable_const.add (measurable_const.mul measurable_snd)
    exact (measurable_logb_two.comp (hnum.div hden)).max measurable_const
  have hψ_meas : Measurable ψ :=
    measurable_logb_two.comp (measurable_const.add (measurable_const.mul measurable_id))
  have hind : IndepFun (fun ω ↦ secrecyCapacitySR2 γR γE (h ω))
      (fun ω ↦ secrecyCapacityRD2 γD (h ω)) P := by
    have hSR_eq : (fun ω ↦ secrecyCapacitySR2 γR γE (h ω)) =
        fun ω ↦ φ (‖h ω DFLink.sr‖ ^ 2) (‖h ω DFLink.se‖ ^ 2) := by
      funext ω
      exact secrecyCapacitySR2_def γR γE (h ω) |>.trans (linkSecrecyCapacity_def _ _ _ _)
    have hRD_eq : (fun ω ↦ secrecyCapacityRD2 γD (h ω)) = fun ω ↦ ψ (‖h ω DFLink.rd‖ ^ 2) := by
      funext ω
      exact secrecyCapacityRD2_def γD (h ω) |>.trans (channelCapacity_def _ _)
    rw [hSR_eq, hRD_eq]
    exact indepFun_link_pair_one_of_disjoint hh (by decide) (by decide) φ ψ hφ_meas hψ_meas
  have hSR_meas : AEMeasurable (fun ω ↦ secrecyCapacitySR2 γR γE (h ω)) P := by
    have hfn : (fun ω ↦ secrecyCapacitySR2 γR γE (h ω)) =
        fun ω ↦ linkSecrecyCapacity γR γE (h ω DFLink.sr) (h ω DFLink.se) :=
      funext fun ω ↦ secrecyCapacitySR2_def γR γE (h ω)
    rw [hfn]
    exact aemeasurable_linkSecrecyCapacity_normSq hh γR γE DFLink.sr DFLink.se
  have hRD_meas : AEMeasurable (fun ω ↦ secrecyCapacityRD2 γD (h ω)) P := by
    have hfn : (fun ω ↦ secrecyCapacityRD2 γD (h ω)) =
        fun ω ↦ channelCapacity γD (h ω DFLink.rd) :=
      funext fun ω ↦ secrecyCapacityRD2_def γD (h ω)
    rw [hfn]
    exact aemeasurable_channelCapacity_normSq hh γD DFLink.rd
  rw [indepFun_min_sop_split hind hSR_meas hRD_meas R]
  have hSR_prob : P.real {ω | R ≤ secrecyCapacitySR2 γR γE (h ω)} =
      Real.exp (-(2 ^ R - 1) / γR) / (1 + (2 ^ R / γR) * γE) := by
    have hs : {ω | R ≤ secrecyCapacitySR2 γR γE (h ω)} =
        {ω | R ≤ max (Real.logb 2 ((1 + γR * ‖h ω .sr‖ ^ 2) / (1 + γE * ‖h ω .se‖ ^ 2))) 0} := by
      ext ω
      simp only [Set.mem_ofPred_eq, secrecyCapacitySR2_def, linkSecrecyCapacity_def]
    rw [hs]
    exact prob_linkSecrecyCapacity_ge (indepFun_normSq_links hh (by decide))
      (hasLaw_normSq_rayleigh hh .sr) (hasLaw_normSq_rayleigh hh .se) hR hE hRate
  have hRD_prob : P.real {ω | R ≤ secrecyCapacityRD2 γD (h ω)} =
      Real.exp (-(2 ^ R - 1) / γD) := by
    have hs : {ω | R ≤ secrecyCapacityRD2 γD (h ω)} =
        {ω | R ≤ Real.logb 2 (1 + γD * ‖h ω .rd‖ ^ 2)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, secrecyCapacityRD2_def, channelCapacity_def]
    rw [hs]
    exact prob_channelCapacity_ge (hasLaw_normSq_rayleigh hh .rd) hD hRate
  rw [hSR_prob, hRD_prob, sop2Expr_def]
  have hexp : -(2 ^ R - 1) / γD - (2 ^ R - 1) / γR =
      -(2 ^ R - 1) / γR + -(2 ^ R - 1) / γD := by ring
  rw [hexp, Real.exp_add]
  ring

/-- Case III exact SOP: under independent standard Rayleigh fading
`HasLaw h (properComplexGaussianMeasure 0 1) P` and `0 < γD`, `0 < γR`, `0 ≤ γE`, `0 < R`,
`sopIII P h γD γR γE R = sop3Expr γD γR γE R`. -/
theorem sopIII_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → DFLink → ℂ}
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 1) P)
    {γD γR γE R : ℝ} (hD : 0 < γD) (hR : 0 < γR) (hE : 0 ≤ γE) (hRate : 0 < R) :
    sopIII P h γD γR γE R = sop3Expr γD γR γE R := by
  have _ : IsProbabilityMeasure P := hh.isProbabilityMeasure
  rw [sopIII_def]
  have hset_cap : {ω | secrecyCapacityIII γD γR γE (h ω) < R} =
      {ω | min (secrecyCapacitySR3 γR γE (h ω)) (secrecyCapacityRD3 γD γE (h ω)) < R} := by
    ext ω
    change secrecyCapacityIII γD γR γE (h ω) < R ↔
      min (secrecyCapacitySR3 γR γE (h ω)) (secrecyCapacityRD3 γD γE (h ω)) < R
    rw [secrecyCapacityIII_eq_min γD γR γE (h ω)]
  rw [hset_cap]
  let φ : ℝ → ℝ → ℝ := fun x y ↦ max (Real.logb 2 ((1 + γR * x) / (1 + γE * y))) 0
  let ψ : ℝ → ℝ → ℝ := fun x y ↦ max (Real.logb 2 ((1 + γD * x) / (1 + γE * y))) 0
  have hφ_meas : Measurable (Function.uncurry φ) := by
    have hnum : Measurable fun p : ℝ × ℝ ↦ 1 + γR * p.1 :=
      measurable_const.add (measurable_const.mul measurable_fst)
    have hden : Measurable fun p : ℝ × ℝ ↦ 1 + γE * p.2 :=
      measurable_const.add (measurable_const.mul measurable_snd)
    exact (measurable_logb_two.comp (hnum.div hden)).max measurable_const
  have hψ_meas : Measurable (Function.uncurry ψ) := by
    have hnum : Measurable fun p : ℝ × ℝ ↦ 1 + γD * p.1 :=
      measurable_const.add (measurable_const.mul measurable_fst)
    have hden : Measurable fun p : ℝ × ℝ ↦ 1 + γE * p.2 :=
      measurable_const.add (measurable_const.mul measurable_snd)
    exact (measurable_logb_two.comp (hnum.div hden)).max measurable_const
  have hind : IndepFun (fun ω ↦ secrecyCapacitySR3 γR γE (h ω))
      (fun ω ↦ secrecyCapacityRD3 γD γE (h ω)) P := by
    have hSR_eq : (fun ω ↦ secrecyCapacitySR3 γR γE (h ω)) =
        fun ω ↦ φ (‖h ω DFLink.sr‖ ^ 2) (‖h ω DFLink.se‖ ^ 2) := by
      funext ω
      exact secrecyCapacitySR3_def γR γE (h ω) |>.trans (linkSecrecyCapacity_def _ _ _ _)
    have hRD_eq : (fun ω ↦ secrecyCapacityRD3 γD γE (h ω)) =
        fun ω ↦ ψ (‖h ω DFLink.rd‖ ^ 2) (‖h ω DFLink.re‖ ^ 2) := by
      funext ω
      exact secrecyCapacityRD3_def γD γE (h ω) |>.trans (linkSecrecyCapacity_def _ _ _ _)
    rw [hSR_eq, hRD_eq]
    exact indepFun_link_pair_two_of_disjoint hh (by decide) (by decide) (by decide) (by decide)
      φ ψ hφ_meas hψ_meas
  have hSR_meas : AEMeasurable (fun ω ↦ secrecyCapacitySR3 γR γE (h ω)) P := by
    have hfn : (fun ω ↦ secrecyCapacitySR3 γR γE (h ω)) =
        fun ω ↦ linkSecrecyCapacity γR γE (h ω DFLink.sr) (h ω DFLink.se) :=
      funext fun ω ↦ secrecyCapacitySR3_def γR γE (h ω)
    rw [hfn]
    exact aemeasurable_linkSecrecyCapacity_normSq hh γR γE DFLink.sr DFLink.se
  have hRD_meas : AEMeasurable (fun ω ↦ secrecyCapacityRD3 γD γE (h ω)) P := by
    have hfn : (fun ω ↦ secrecyCapacityRD3 γD γE (h ω)) =
        fun ω ↦ linkSecrecyCapacity γD γE (h ω DFLink.rd) (h ω DFLink.re) :=
      funext fun ω ↦ secrecyCapacityRD3_def γD γE (h ω)
    rw [hfn]
    exact aemeasurable_linkSecrecyCapacity_normSq hh γD γE DFLink.rd DFLink.re
  rw [indepFun_min_sop_split hind hSR_meas hRD_meas R]
  have hSR_prob : P.real {ω | R ≤ secrecyCapacitySR3 γR γE (h ω)} =
      Real.exp (-(2 ^ R - 1) / γR) / (1 + (2 ^ R / γR) * γE) := by
    have hs : {ω | R ≤ secrecyCapacitySR3 γR γE (h ω)} =
        {ω | R ≤ max (Real.logb 2 ((1 + γR * ‖h ω .sr‖ ^ 2) / (1 + γE * ‖h ω .se‖ ^ 2))) 0} := by
      ext ω; simp [secrecyCapacitySR3_def, linkSecrecyCapacity_def]
    rw [hs]
    exact prob_linkSecrecyCapacity_ge (indepFun_normSq_links hh (by decide))
      (hasLaw_normSq_rayleigh hh .sr) (hasLaw_normSq_rayleigh hh .se) hR hE hRate
  have hRD_prob : P.real {ω | R ≤ secrecyCapacityRD3 γD γE (h ω)} =
      Real.exp (-(2 ^ R - 1) / γD) / (1 + (2 ^ R / γD) * γE) := by
    have hs : {ω | R ≤ secrecyCapacityRD3 γD γE (h ω)} =
        {ω | R ≤ max (Real.logb 2 ((1 + γD * ‖h ω .rd‖ ^ 2) / (1 + γE * ‖h ω .re‖ ^ 2))) 0} := by
      ext ω; simp [secrecyCapacityRD3_def, linkSecrecyCapacity_def]
    rw [hs]
    exact prob_linkSecrecyCapacity_ge (indepFun_normSq_links hh (by decide))
      (hasLaw_normSq_rayleigh hh .rd) (hasLaw_normSq_rayleigh hh .re) hD hE hRate
  rw [hSR_prob, hRD_prob, sop3Expr_def]
  have hexp : -(2 ^ R - 1) / γD - (2 ^ R - 1) / γR =
      -(2 ^ R - 1) / γR + -(2 ^ R - 1) / γD := by ring
  rw [hexp, Real.exp_add]
  have h1 : 0 < 1 + 2 ^ R / γD * γE := by positivity
  have h2 : 0 < 1 + 2 ^ R / γR * γE := by positivity
  field_simp [h1.ne', h2.ne']

/-! ### Equal-power SNR specialization and intended-domain non-vacuity -/

/-- Case I exact SOP expressed directly in terms of total transmit power `txPower` and receiver
noise variances `σSqD`, `σSqR`, `σSqE` via `avgSNR`. -/
theorem sopI_eq_avgSNR {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → DFLink → ℂ}
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 1) P)
    {txPower σSqD σSqR σSqE R : ℝ} (hP : 0 < txPower)
    (hD : 0 < σSqD) (hR : 0 < σSqR) (hE : 0 < σSqE) (hRate : 0 < R) :
    sopI P h (avgSNR txPower σSqD) (avgSNR txPower σSqR) (avgSNR txPower σSqE) R =
      sop1Expr (avgSNR txPower σSqD) (avgSNR txPower σSqR) (avgSNR txPower σSqE) R :=
  sopI_eq hh (avgSNR_pos hP hD) (avgSNR_pos hP hR) (avgSNR_pos hP hE).le hRate

/-- Case II exact SOP expressed directly in terms of total transmit power `txPower` and receiver
noise variances `σSqD`, `σSqR`, `σSqE` via `avgSNR`. -/
theorem sopII_eq_avgSNR {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → DFLink → ℂ}
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 1) P)
    {txPower σSqD σSqR σSqE R : ℝ} (hP : 0 < txPower)
    (hD : 0 < σSqD) (hR : 0 < σSqR) (hE : 0 < σSqE) (hRate : 0 < R) :
    sopII P h (avgSNR txPower σSqD) (avgSNR txPower σSqR) (avgSNR txPower σSqE) R =
      sop2Expr (avgSNR txPower σSqD) (avgSNR txPower σSqR) (avgSNR txPower σSqE) R :=
  sopII_eq hh (avgSNR_pos hP hD) (avgSNR_pos hP hR) (avgSNR_pos hP hE).le hRate

/-- Case III exact SOP expressed directly in terms of total transmit power `txPower` and receiver
noise variances `σSqD`, `σSqR`, `σSqE` via `avgSNR`. -/
theorem sopIII_eq_avgSNR {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → DFLink → ℂ}
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 1) P)
    {txPower σSqD σSqR σSqE R : ℝ} (hP : 0 < txPower)
    (hD : 0 < σSqD) (hR : 0 < σSqR) (hE : 0 < σSqE) (hRate : 0 < R) :
    sopIII P h (avgSNR txPower σSqD) (avgSNR txPower σSqR) (avgSNR txPower σSqE) R =
      sop3Expr (avgSNR txPower σSqD) (avgSNR txPower σSqR) (avgSNR txPower σSqE) R :=
  sopIII_eq hh (avgSNR_pos hP hD) (avgSNR_pos hP hR) (avgSNR_pos hP hE).le hRate

/-- Non-vacuity witness on the canonical proper complex Gaussian Rayleigh probability space
`properComplexGaussianMeasure 0 1` (`h = id`): for `γD = 2`, `γR = 1`, `γE = 1`, `R = 1`, all
three exact SOPs lie strictly in `(0, 1)`. -/
theorem exists_rayleigh_df_sop_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (h : Ω → DFLink → ℂ),
      HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 1) P ∧
        0 < sopI P h 2 1 1 1 ∧ sopI P h 2 1 1 1 < 1 ∧
        0 < sopII P h 2 1 1 1 ∧ sopII P h 2 1 1 1 < 1 ∧
        0 < sopIII P h 2 1 1 1 ∧ sopIII P h 2 1 1 1 < 1 := by
  let P : Measure (DFLink → ℂ) := TauCeti.Probability.properComplexGaussianMeasure 0 1
  have hh : HasLaw (id : (DFLink → ℂ) → DFLink → ℂ)
      (TauCeti.Probability.properComplexGaussianMeasure 0 1) P :=
    ⟨measurable_id.aemeasurable, Measure.map_id⟩
  refine ⟨DFLink → ℂ, inferInstance, P, inferInstance, id, hh, ?_⟩
  rw [sopI_eq hh (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    sopII_eq hh (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    sopIII_eq hh (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    sop1Expr_def, sop2Expr_def, sop3Expr_def]
  have hexp_pos : 0 < Real.exp (-(2 ^ (1 : ℝ) - 1) / 2 - (2 ^ (1 : ℝ) - 1) / 1) := Real.exp_pos _
  have hexp_lt : Real.exp (-(2 ^ (1 : ℝ) - 1) / 2 - (2 ^ (1 : ℝ) - 1) / 1) < 1 := by
    rw [Real.exp_lt_one_iff]
    norm_num
  have h1 : 0 < 1 - Real.exp (-(3 / 2)) / 2 := by linarith
  have h2 : 1 - Real.exp (-(3 / 2)) / 2 < 1 := by linarith
  have h3 : 0 < 1 - Real.exp (-(3 / 2)) / 3 := by linarith
  have h4 : 1 - Real.exp (-(3 / 2)) / 3 < 1 := by linarith
  have h5 : 0 < 1 - Real.exp (-(3 / 2)) / 6 := by linarith
  have h6 : 1 - Real.exp (-(3 / 2)) / 6 < 1 := by linarith
  norm_num at hexp_pos hexp_lt ⊢
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

end Papers.arxiv_2207_04601
