module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongwu Liu, Kyeong Jin Kim, Theodoros A.
   Tsiftsis, Bruno Clerckx, Kyung Sup Kwak, and H. Vincent Poor, "Cognitive Radio-Inspired
   Rate-Splitting Multiple Access for Semi-Grant-Free Transmissions", arXiv:2208.07155 (v1),
   https://arxiv.org/abs/2208.07155. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2208_07155.ChannelOrderStatistics

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Independence.Basic

/-!
# Outage Event Decomposition and 1D Fubini Integral Reductions (`arXiv:2208.07155v1`)

This module formalizes the outage probability decomposition
`P_out = P_out^{(I)} + P_out^{(II)} + P_out^{(III)}` and its exact 1D Lebesgue integral reductions
over the GBU fading gain `|h_0|^2` from Section III and Appendix A of Hongwu Liu, Kyeong Jin Kim,
Theodoros A. Tsiftsis, Bruno Clerckx, Kyung Sup Kwak, and H. Vincent Poor, *"Cognitive
Radio-Inspired Rate-Splitting Multiple Access for Semi-Grant-Free Transmissions"*
(`arXiv:2208.07155v1`).

## Main declarations
* `outageProb`, `outageProbI`, `outageProbIIPart`, `outageProbII`, `outageProbIII` — exact
  admitted GFU outage probability and its Case I / Case II / Case III components.
* `outageProb_eq_sum` — exact decomposition `P_out = P_out^{(I)} + P_out^{(II)} + P_out^{(III)}`
  for all `K ≥ 1` and `P_s > 0`.
* `outageProbI_eq_integral`, `outageProbIIPart_eq_integral`, `outageProbIII_eq_integral` — exact
  Fubini 1D Lebesgue integral reductions over `|h_0|^2`.

## Source correspondence
* `SGF_NOMA_RS_v4.2_-_Arxiv.tex` §III (`eq:Pout_I`, `eq:Pout_III`, `eq:Pout_II_0`) and Appendix A.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped Topology

namespace Papers.arxiv_2208_07155

section OutageDefinitions

/-- Exact outage probability `P_out = Pr(R_K < \hat R_s)` of the admitted GFU under the
CR-RSMA-SGF protocol. -/
def outageProb {K : ℕ} (hK : 1 ≤ K) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (h₀ : Ω → ℂ) (hGFU : Ω → Fin K → ℂ) (P₀ P_s R_hat_0 R_hat_s : ℝ) : ℝ :=
  P.real {ω | admittedRateRSMA P₀ P_s (‖h₀ ω‖ ^ 2)
    (orderedChannelGain (fun i ↦ ‖hGFU ω i‖ ^ 2) K hK le_rfl) R_hat_0 < R_hat_s}

/-- Case I outage probability `P_out^{(I)} = Pr(0 < P_s |h_K|^2 < τ, R_K^{(I)} < \hat R_s)`. -/
def outageProbI {K : ℕ} (hK : 1 ≤ K) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (h₀ : Ω → ℂ) (hGFU : Ω → Fin K → ℂ) (P₀ P_s R_hat_0 R_hat_s : ℝ) : ℝ :=
  P.real {ω |
    0 < P_s * orderedChannelGain (fun i ↦ ‖hGFU ω i‖ ^ 2) K hK le_rfl ∧
    P_s * orderedChannelGain (fun i ↦ ‖hGFU ω i‖ ^ 2) K hK le_rfl <
      interferenceThreshold P₀ (‖h₀ ω‖ ^ 2) R_hat_0 ∧
    rateCaseI P_s (orderedChannelGain (fun i ↦ ‖hGFU ω i‖ ^ 2) K hK le_rfl) < R_hat_s}

/-- `k`-th Case II outage probability (`k = 0`: `0 < τ < P_s |h_1|^2`,
`1 ≤ k ≤ K - 1`: `P_s |h_k|^2 < τ < P_s |h_{k+1}|^2`, together with `R_K^{(II)} < \hat R_s`). -/
def outageProbIIPart {K : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (h₀ : Ω → ℂ) (hGFU : Ω → Fin K → ℂ) (P₀ P_s R_hat_0 R_hat_s : ℝ) (k : Fin K) : ℝ :=
  P.real {ω |
    0 < interferenceThreshold P₀ (‖h₀ ω‖ ^ 2) R_hat_0 ∧
    (if hk0 : k.1 = 0 then
      interferenceThreshold P₀ (‖h₀ ω‖ ^ 2) R_hat_0 <
        P_s * orderedChannelGain (fun i ↦ ‖hGFU ω i‖ ^ 2) 1 le_rfl (Nat.one_le_of_lt k.isLt)
    else
      P_s * orderedChannelGain (fun i ↦ ‖hGFU ω i‖ ^ 2) k.1 (by omega) k.isLt.le <
        interferenceThreshold P₀ (‖h₀ ω‖ ^ 2) R_hat_0 ∧
      interferenceThreshold P₀ (‖h₀ ω‖ ^ 2) R_hat_0 <
        P_s * orderedChannelGain (fun i ↦ ‖hGFU ω i‖ ^ 2) (k.1 + 1) (by omega) k.isLt) ∧
    rateCaseII P₀ P_s (‖h₀ ω‖ ^ 2)
      (orderedChannelGain (fun i ↦ ‖hGFU ω i‖ ^ 2) K (Nat.one_le_of_lt k.isLt) le_rfl)
      R_hat_0 < R_hat_s}

/-- Total Case II outage probability `P_out^{(II)} = ∑_{k=0}^{K-1} P_out^{(II, k)}`. -/
def outageProbII {K : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (h₀ : Ω → ℂ) (hGFU : Ω → Fin K → ℂ) (P₀ P_s R_hat_0 R_hat_s : ℝ) : ℝ :=
  ∑ k : Fin K, outageProbIIPart P h₀ hGFU P₀ P_s R_hat_0 R_hat_s k

/-- Case III outage probability `P_out^{(III)} = Pr(τ = 0, R_K^{(III)} < \hat R_s)`. -/
def outageProbIII {K : ℕ} (hK : 1 ≤ K) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (h₀ : Ω → ℂ) (hGFU : Ω → Fin K → ℂ) (P₀ P_s R_hat_0 R_hat_s : ℝ) : ℝ :=
  P.real {ω |
    interferenceThreshold P₀ (‖h₀ ω‖ ^ 2) R_hat_0 = 0 ∧
    rateCaseIII P₀ P_s (‖h₀ ω‖ ^ 2)
      (orderedChannelGain (fun i ↦ ‖hGFU ω i‖ ^ 2) K hK le_rfl) < R_hat_s}

theorem outageProb_def {K : ℕ} (hK : 1 ≤ K) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (h₀ : Ω → ℂ) (hGFU : Ω → Fin K → ℂ) (P₀ P_s R_hat_0 R_hat_s : ℝ) :
    outageProb hK P h₀ hGFU P₀ P_s R_hat_0 R_hat_s =
      P.real {ω | admittedRateRSMA P₀ P_s (‖h₀ ω‖ ^ 2)
        (orderedChannelGain (fun i ↦ ‖hGFU ω i‖ ^ 2) K hK le_rfl) R_hat_0 < R_hat_s} := (rfl)

theorem outageProbI_def {K : ℕ} (hK : 1 ≤ K) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (h₀ : Ω → ℂ) (hGFU : Ω → Fin K → ℂ) (P₀ P_s R_hat_0 R_hat_s : ℝ) :
    outageProbI hK P h₀ hGFU P₀ P_s R_hat_0 R_hat_s =
      P.real {ω |
        0 < P_s * orderedChannelGain (fun i ↦ ‖hGFU ω i‖ ^ 2) K hK le_rfl ∧
        P_s * orderedChannelGain (fun i ↦ ‖hGFU ω i‖ ^ 2) K hK le_rfl <
          interferenceThreshold P₀ (‖h₀ ω‖ ^ 2) R_hat_0 ∧
        rateCaseI P_s (orderedChannelGain (fun i ↦ ‖hGFU ω i‖ ^ 2) K hK le_rfl) < R_hat_s} := (rfl)

theorem outageProbII_def {K : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (h₀ : Ω → ℂ) (hGFU : Ω → Fin K → ℂ) (P₀ P_s R_hat_0 R_hat_s : ℝ) :
    outageProbII P h₀ hGFU P₀ P_s R_hat_0 R_hat_s =
      ∑ k : Fin K, outageProbIIPart P h₀ hGFU P₀ P_s R_hat_0 R_hat_s k := (rfl)

theorem outageProbIII_def {K : ℕ} (hK : 1 ≤ K) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (h₀ : Ω → ℂ) (hGFU : Ω → Fin K → ℂ) (P₀ P_s R_hat_0 R_hat_s : ℝ) :
    outageProbIII hK P h₀ hGFU P₀ P_s R_hat_0 R_hat_s =
      P.real {ω |
        interferenceThreshold P₀ (‖h₀ ω‖ ^ 2) R_hat_0 = 0 ∧
        rateCaseIII P₀ P_s (‖h₀ ω‖ ^ 2)
          (orderedChannelGain (fun i ↦ ‖hGFU ω i‖ ^ 2) K hK le_rfl) < R_hat_s} := (rfl)

end OutageDefinitions

section MeasurabilityAndNullHelpers

private lemma measureReal_congr_null {α : Type*} [MeasurableSpace α] (ν : Measure α)
    {A B N : Set α} (hN : ν N = 0)
    (hAB : ∀ x, x ∉ N → (x ∈ A ↔ x ∈ B)) : ν.real A = ν.real B := by
  refine measureReal_congr ?_
  have hN_ae : ∀ᵐ x ∂ν, x ∉ N := by
    rw [ae_iff, show {x | ¬x ∉ N} = N from by ext x; simp]
    exact hN
  filter_upwards [hN_ae] with x hx
  exact hAB x hx

private lemma measurable_orderedGain_pi {K : ℕ} (j : ℕ) (hj1 : 1 ≤ j) (hjK : j ≤ K) :
    Measurable (fun g : Fin K → ℝ ↦ orderedChannelGain g j hj1 hjK) := by
  simp only [orderedChannelGain_def]
  exact TauCeti.measurable_orderStatistic ⟨j - 1, by omega⟩

private lemma measurable_logb2_fun {α : Type*} [MeasurableSpace α] {f : α → ℝ}
    (hf : Measurable f) : Measurable (fun x ↦ Real.logb 2 (f x)) := by
  have heq : (fun x ↦ Real.logb 2 (f x)) = fun x ↦ Real.log (f x) / Real.log 2 := by
    ext x; rfl
  rw [heq]
  exact (Real.measurable_log.comp hf).div_const _

private lemma measurable_tauHat_fst {K : ℕ} (P₀ R_hat_0 : ℝ) :
    Measurable (fun p : ℝ × (Fin K → ℝ) ↦ tauHat P₀ p.1 R_hat_0) := by
  simp only [tauHat_def]
  exact ((measurable_const.mul measurable_fst).div_const _).sub_const _

private lemma measurable_interferenceThreshold_fst {K : ℕ} (P₀ R_hat_0 : ℝ) :
    Measurable (fun p : ℝ × (Fin K → ℝ) ↦ interferenceThreshold P₀ p.1 R_hat_0) := by
  simp only [interferenceThreshold_def]
  exact measurable_const.max (measurable_tauHat_fst P₀ R_hat_0)

private lemma measurable_rateCaseI_prod {K : ℕ} (hK : 1 ≤ K) (P_s : ℝ) :
    Measurable (fun p : ℝ × (Fin K → ℝ) ↦
      rateCaseI P_s (orderedChannelGain p.2 K hK le_rfl)) := by
  simp only [rateCaseI_def]
  exact measurable_logb2_fun (measurable_const.add
    (measurable_const.mul ((measurable_orderedGain_pi K hK le_rfl).comp measurable_snd)))

private lemma measurable_rateCaseII_prod {K : ℕ} (hK : 1 ≤ K) (P₀ P_s R_hat_0 : ℝ) :
    Measurable (fun p : ℝ × (Fin K → ℝ) ↦
      rateCaseII P₀ P_s p.1 (orderedChannelGain p.2 K hK le_rfl) R_hat_0) := by
  have hτHat := measurable_tauHat_fst (K := K) P₀ R_hat_0
  have hgK : Measurable (fun p : ℝ × (Fin K → ℝ) ↦ orderedChannelGain p.2 K hK le_rfl) :=
    (measurable_orderedGain_pi K hK le_rfl).comp measurable_snd
  simp only [rateCaseII_def, rateCaseII1_def, rateCaseII2_def]
  refine (measurable_logb2_fun (measurable_const.add (((measurable_const.mul hgK).sub hτHat).div
    (((measurable_const.mul measurable_fst).add hτHat).add measurable_const)))).add
    (measurable_logb2_fun (measurable_const.add hτHat))

private lemma measurable_rateCaseIII_prod {K : ℕ} (hK : 1 ≤ K) (P₀ P_s : ℝ) :
    Measurable (fun p : ℝ × (Fin K → ℝ) ↦
      rateCaseIII P₀ P_s p.1 (orderedChannelGain p.2 K hK le_rfl)) := by
  have hgK : Measurable (fun p : ℝ × (Fin K → ℝ) ↦ orderedChannelGain p.2 K hK le_rfl) :=
    (measurable_orderedGain_pi K hK le_rfl).comp measurable_snd
  simp only [rateCaseIII_def]
  exact measurable_logb2_fun (measurable_const.add ((measurable_const.mul hgK).div
    ((measurable_const.mul measurable_fst).add measurable_const)))

private lemma measurableSet_caseI_prod {K : ℕ} (hK : 1 ≤ K) (P₀ P_s R_hat_0 R_hat_s : ℝ) :
    MeasurableSet {p : ℝ × (Fin K → ℝ) |
      0 < P_s * orderedChannelGain p.2 K hK le_rfl ∧
      P_s * orderedChannelGain p.2 K hK le_rfl < interferenceThreshold P₀ p.1 R_hat_0 ∧
      rateCaseI P_s (orderedChannelGain p.2 K hK le_rfl) < R_hat_s} := by
  have hgK : Measurable (fun p : ℝ × (Fin K → ℝ) ↦ orderedChannelGain p.2 K hK le_rfl) :=
    (measurable_orderedGain_pi K hK le_rfl).comp measurable_snd
  exact (measurableSet_lt measurable_const (measurable_const.mul hgK)).inter
    ((measurableSet_lt (measurable_const.mul hgK)
      (measurable_interferenceThreshold_fst P₀ R_hat_0)).inter
      (measurableSet_lt (measurable_rateCaseI_prod hK P_s) measurable_const))

private lemma measurableSet_caseII_prod {K : ℕ} (k : Fin K) (P₀ P_s R_hat_0 R_hat_s : ℝ) :
    MeasurableSet {p : ℝ × (Fin K → ℝ) |
      0 < interferenceThreshold P₀ p.1 R_hat_0 ∧
      (if hk0 : k.1 = 0 then
        interferenceThreshold P₀ p.1 R_hat_0 <
          P_s * orderedChannelGain p.2 1 le_rfl (Nat.one_le_of_lt k.isLt)
      else
        P_s * orderedChannelGain p.2 k.1 (by omega) k.isLt.le <
          interferenceThreshold P₀ p.1 R_hat_0 ∧
        interferenceThreshold P₀ p.1 R_hat_0 <
          P_s * orderedChannelGain p.2 (k.1 + 1) (by omega) k.isLt) ∧
      rateCaseII P₀ P_s p.1
        (orderedChannelGain p.2 K (Nat.one_le_of_lt k.isLt) le_rfl) R_hat_0 < R_hat_s} := by
  have hK1 : 1 ≤ K := Nat.one_le_of_lt k.isLt
  have hτ := measurable_interferenceThreshold_fst (K := K) P₀ R_hat_0
  have hm2 : MeasurableSet {p : ℝ × (Fin K → ℝ) |
      if hk0 : k.1 = 0 then
        interferenceThreshold P₀ p.1 R_hat_0 <
          P_s * orderedChannelGain p.2 1 le_rfl hK1
      else
        P_s * orderedChannelGain p.2 k.1 (by omega) k.isLt.le <
          interferenceThreshold P₀ p.1 R_hat_0 ∧
        interferenceThreshold P₀ p.1 R_hat_0 <
          P_s * orderedChannelGain p.2 (k.1 + 1) (by omega) k.isLt} := by
    by_cases hk0 : k.1 = 0
    · simp only [hk0, ↓reduceDIte]
      exact measurableSet_lt hτ
        (measurable_const.mul ((measurable_orderedGain_pi 1 le_rfl hK1).comp measurable_snd))
    · simp only [hk0, ↓reduceDIte]
      exact (measurableSet_lt (measurable_const.mul
        ((measurable_orderedGain_pi k.1 (by omega) k.isLt.le).comp measurable_snd)) hτ).inter
        (measurableSet_lt hτ (measurable_const.mul
          ((measurable_orderedGain_pi (k.1 + 1) (by omega) k.isLt).comp measurable_snd)))
  exact (measurableSet_lt measurable_const hτ).inter
    (hm2.inter (measurableSet_lt (measurable_rateCaseII_prod hK1 P₀ P_s R_hat_0) measurable_const))

private lemma measurableSet_caseIII_prod {K : ℕ} (hK : 1 ≤ K) (P₀ P_s R_hat_0 R_hat_s : ℝ) :
    MeasurableSet {p : ℝ × (Fin K → ℝ) |
      interferenceThreshold P₀ p.1 R_hat_0 = 0 ∧
      rateCaseIII P₀ P_s p.1 (orderedChannelGain p.2 K hK le_rfl) < R_hat_s} :=
  (measurableSet_eq_fun (measurable_interferenceThreshold_fst P₀ R_hat_0) measurable_const).inter
    (measurableSet_lt (measurable_rateCaseIII_prod hK P₀ P_s) measurable_const)

private lemma measurableSet_admitted_prod {K : ℕ} (hK : 1 ≤ K) (P₀ P_s R_hat_0 R_hat_s : ℝ) :
    MeasurableSet {p : ℝ × (Fin K → ℝ) |
      admittedRateRSMA P₀ P_s p.1 (orderedChannelGain p.2 K hK le_rfl) R_hat_0 < R_hat_s} := by
  have hτ := measurable_interferenceThreshold_fst (K := K) P₀ R_hat_0
  have hgK : Measurable (fun p : ℝ × (Fin K → ℝ) ↦ orderedChannelGain p.2 K hK le_rfl) :=
    (measurable_orderedGain_pi K hK le_rfl).comp measurable_snd
  have hfun : Measurable (fun p : ℝ × (Fin K → ℝ) ↦
      admittedRateRSMA P₀ P_s p.1 (orderedChannelGain p.2 K hK le_rfl) R_hat_0) := by
    simp only [admittedRateRSMA_def]
    exact Measurable.ite (measurableSet_le (measurable_const.mul hgK) hτ)
      (measurable_rateCaseI_prod hK P_s)
      (Measurable.ite (measurableSet_lt measurable_const hτ)
        (measurable_rateCaseII_prod hK P₀ P_s R_hat_0)
        (measurable_rateCaseIII_prod hK P₀ P_s))
  exact measurableSet_lt hfun measurable_const

private lemma pi_exp_null_coord_eq {K : ℕ} (i : Fin K) (c : ℝ) :
    (Measure.pi (fun _ : Fin K ↦ expMeasure 1)) {g : Fin K → ℝ | g i = c} = 0 := by
  have := isProbabilityMeasure_expMeasure one_pos
  have heq : {g : Fin K → ℝ | g i = c} = Set.univ.pi (fun j ↦ if j = i then {c} else Set.univ) := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
    constructor
    · intro h j; split_ifs with hji <;> [subst hji; trivial]; exact Set.mem_singleton_iff.mpr h
    · intro h; simpa using h i
  rw [heq, Measure.pi_pi]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  simp

private lemma pi_exp_null_nonpos {K : ℕ} :
    (Measure.pi (fun _ : Fin K ↦ expMeasure 1)) {g : Fin K → ℝ | ∃ i : Fin K, g i ≤ 0} = 0 := by
  have := isProbabilityMeasure_expMeasure one_pos
  have hu : {g : Fin K → ℝ | ∃ i : Fin K, g i ≤ 0} = ⋃ i : Fin K, {g | g i ≤ 0} := by
    ext g; simp
  rw [hu]
  refine measure_iUnion_null (fun i ↦ ?_)
  have hpi_i : {g : Fin K → ℝ | g i ≤ 0} =
      Set.univ.pi (fun j ↦ if j = i then Set.Iic 0 else Set.univ) := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
    constructor
    · intro h j; split_ifs with hji <;> [subst hji; trivial]; exact h
    · intro h; simpa using h i
  rw [hpi_i, Measure.pi_pi]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  simp only [↓reduceIte]
  have hsub' : Set.Iic (0 : ℝ) = {t | ¬ (0 < t)} := by ext t; simp [not_lt]
  rw [hsub', ← ae_iff]
  exact TauCeti.Probability.ae_pos_expMeasure 1

private lemma prod_exp_null_fst_eq {K : ℕ} (c : ℝ) :
    ((expMeasure 1).prod (Measure.pi (fun _ : Fin K ↦ expMeasure 1)))
      {p : ℝ × (Fin K → ℝ) | p.1 = c} = 0 := by
  have := isProbabilityMeasure_expMeasure one_pos
  have heq : {p : ℝ × (Fin K → ℝ) | p.1 = c} = {c} ×ˢ Set.univ := by ext p; simp
  rw [heq, Measure.prod_prod]
  simp [measure_singleton]

private lemma prod_exp_measure_null_boundary {K : ℕ} {P₀ P_s R_hat_0 : ℝ} (hPs : 0 < P_s) :
    let ρ : Measure (Fin K → ℝ) := Measure.pi (fun _ ↦ expMeasure 1)
    let μProd := (expMeasure 1).prod ρ
    μProd {p : ℝ × (Fin K → ℝ) |
      p.1 ≤ 0 ∨ (∃ i : Fin K, p.2 i ≤ 0) ∨ p.1 = eta₀ P₀ R_hat_0 ∨
      ∃ i : Fin K, P_s * p.2 i = interferenceThreshold P₀ p.1 R_hat_0} = 0 := by
  intro ρ μProd
  have := isProbabilityMeasure_expMeasure one_pos
  have h1 : μProd {p | p.1 ≤ 0} = 0 := by
    have heq : {p : ℝ × (Fin K → ℝ) | p.1 ≤ 0} = (Set.Iic 0) ×ˢ Set.univ := by ext p; simp
    rw [heq, Measure.prod_prod]
    have hle : (expMeasure 1) (Set.Iic 0) = 0 := by
      have hsub : Set.Iic (0 : ℝ) = {x | ¬ (0 < x)} := by ext x; simp [not_lt]
      rw [hsub, ← ae_iff]
      exact TauCeti.Probability.ae_pos_expMeasure 1
    simp [hle]
  have h2 : μProd {p | ∃ i : Fin K, p.2 i ≤ 0} = 0 := by
    have heq : {p : ℝ × (Fin K → ℝ) | ∃ i : Fin K, p.2 i ≤ 0} =
        Set.univ ×ˢ {g : Fin K → ℝ | ∃ i : Fin K, g i ≤ 0} := by ext p; simp
    rw [heq, Measure.prod_prod, pi_exp_null_nonpos]
    simp
  have h3 : μProd {p | p.1 = eta₀ P₀ R_hat_0} = 0 := prod_exp_null_fst_eq _
  have h4 : μProd {p | ∃ i : Fin K, P_s * p.2 i = interferenceThreshold P₀ p.1 R_hat_0} = 0 := by
    have hu : {p : ℝ × (Fin K → ℝ) |
        ∃ i : Fin K, P_s * p.2 i = interferenceThreshold P₀ p.1 R_hat_0} =
        ⋃ i : Fin K, {p | P_s * p.2 i = interferenceThreshold P₀ p.1 R_hat_0} := by
      ext p; simp
    rw [hu]
    refine measure_iUnion_null (fun i ↦ ?_)
    have hm : MeasurableSet {p : ℝ × (Fin K → ℝ) |
        P_s * p.2 i = interferenceThreshold P₀ p.1 R_hat_0} :=
      measurableSet_eq_fun (measurable_const.mul ((measurable_pi_apply i).comp measurable_snd))
        (measurable_interferenceThreshold_fst P₀ R_hat_0)
    rw [Measure.prod_apply hm]
    refine lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall (fun x ↦ ?_))
    have hslice : Prod.mk x ⁻¹' {p : ℝ × (Fin K → ℝ) |
        P_s * p.2 i = interferenceThreshold P₀ p.1 R_hat_0} =
        {g : Fin K → ℝ | g i = interferenceThreshold P₀ x R_hat_0 / P_s} := by
      ext g
      simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      rw [eq_div_iff_mul_eq hPs.ne', mul_comm]
    change ρ (Prod.mk x ⁻¹' _) = 0
    rw [hslice]
    exact pi_exp_null_coord_eq i (interferenceThreshold P₀ x R_hat_0 / P_s)
  have hunion : {p : ℝ × (Fin K → ℝ) |
      p.1 ≤ 0 ∨ (∃ i : Fin K, p.2 i ≤ 0) ∨ p.1 = eta₀ P₀ R_hat_0 ∨
      ∃ i : Fin K, P_s * p.2 i = interferenceThreshold P₀ p.1 R_hat_0} =
      {p | p.1 ≤ 0} ∪ ({p | ∃ i : Fin K, p.2 i ≤ 0} ∪ ({p | p.1 = eta₀ P₀ R_hat_0} ∪
      {p | ∃ i : Fin K, P_s * p.2 i = interferenceThreshold P₀ p.1 R_hat_0})) := by
    ext p; simp
  rw [hunion]
  exact measure_union_null h1 (measure_union_null h2 (measure_union_null h3 h4))

private lemma tau_div_eq_of_gt_eta0 {P₀ P_s R_hat_0 x : ℝ} (hP₀ : 0 < P₀) (hR₀ : 0 < R_hat_0)
    (hax : eta₀ P₀ R_hat_0 < x) :
    0 < tauHat P₀ x R_hat_0 ∧
    interferenceThreshold P₀ x R_hat_0 = tauHat P₀ x R_hat_0 ∧
    interferenceThreshold P₀ x R_hat_0 / P_s = (P₀ * (epsilon₀ R_hat_0)⁻¹ * x - 1) / P_s := by
  have hτ_pos : 0 < tauHat P₀ x R_hat_0 := (zero_lt_tauHat_iff hP₀ hR₀).mpr hax
  have hτ : interferenceThreshold P₀ x R_hat_0 = tauHat P₀ x R_hat_0 := by
    rw [interferenceThreshold_def, max_eq_right hτ_pos.le]
  refine ⟨hτ_pos, hτ, ?_⟩
  rw [hτ, tauHat_def]
  ring

private lemma prod_real_eq_integral_Ioi {K : ℕ} (S : Set (ℝ × (Fin K → ℝ))) (hS : MeasurableSet S) :
    let ρ : Measure (Fin K → ℝ) := Measure.pi (fun _ ↦ expMeasure 1)
    ((expMeasure 1).prod ρ).real S =
      ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * ρ.real {g | (x, g) ∈ S} := by
  intro ρ
  have := isProbabilityMeasure_expMeasure one_pos
  have hint : Integrable (S.indicator (1 : ℝ × (Fin K → ℝ) → ℝ)) ((expMeasure 1).prod ρ) :=
    IntegrableOn.integrable_indicator integrableOn_const hS
  rw [← integral_indicator_one hS, MeasureTheory.integral_prod _ hint]
  have hinner : ∀ x : ℝ, (∫ g : Fin K → ℝ, S.indicator (1 : ℝ × (Fin K → ℝ) → ℝ) (x, g) ∂ρ) =
      ρ.real {g | (x, g) ∈ S} := by
    intro x
    have hSx : MeasurableSet {g : Fin K → ℝ | (x, g) ∈ S} :=
      hS.preimage (measurable_const.prodMk measurable_id)
    have hind : (fun g ↦ S.indicator (1 : ℝ × (Fin K → ℝ) → ℝ) (x, g)) =
        {g : Fin K → ℝ | (x, g) ∈ S}.indicator (1 : (Fin K → ℝ) → ℝ) := by
      ext g
      simp [Set.indicator]
    rw [hind, integral_indicator_one hSx]
  simp_rw [hinner]
  rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi one_pos]
  simp [smul_eq_mul]

private lemma setIntegral_Ioi_eq_setIntegral_Ioo {a b : ℝ} (ha : 0 ≤ a)
    (f : ℝ → ℝ) (hf_out : ∀ x, x ∈ Set.Ioi (0 : ℝ) → x ∉ Set.Ioo a b → f x = 0) :
    (∫ x in Set.Ioi (0 : ℝ), f x) = ∫ x in Set.Ioo a b, f x := by
  have hsub : Set.Ioo a b ⊆ Set.Ioi (0 : ℝ) :=
    fun x hx ↦ lt_of_le_of_lt ha hx.1
  rw [← MeasureTheory.integral_indicator measurableSet_Ioi,
    ← MeasureTheory.integral_indicator measurableSet_Ioo]
  congr 1
  ext x
  by_cases hx0 : x ∈ Set.Ioi (0 : ℝ)
  · by_cases hxab : x ∈ Set.Ioo a b
    · simp [hx0, hxab]
    · simp [hx0, hxab, hf_out x hx0 hxab]
  · have hnot : x ∉ Set.Ioo a b := fun h ↦ hx0 (hsub h)
    simp [hx0, hnot]

end MeasurabilityAndNullHelpers

section OutageDecompositionAndIntegrals

/-- Exact outage decomposition `P_out = P_out^{(I)} + P_out^{(II)} + P_out^{(III)}` matching
Section III (`eq:Pout_I`, `eq:Pout_III`, `eq:Pout_II_0`) of the paper. -/
theorem outageProb_eq_sum {K : ℕ} (hK : 1 ≤ K) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h₀ : Ω → ℂ} {hGFU : Ω → Fin K → ℂ}
    (hh : HasLaw (fun ω ↦ Option.elim' (h₀ ω) (hGFU ω))
      (TauCeti.Probability.properComplexGaussianMeasure 0
        (1 : Matrix (Option (Fin K)) (Option (Fin K)) ℂ)) P)
    {P₀ P_s R_hat_0 R_hat_s : ℝ} (hPs : 0 < P_s) :
    outageProb hK P h₀ hGFU P₀ P_s R_hat_0 R_hat_s =
      outageProbI hK P h₀ hGFU P₀ P_s R_hat_0 R_hat_s +
      outageProbII P h₀ hGFU P₀ P_s R_hat_0 R_hat_s +
      outageProbIII hK P h₀ hGFU P₀ P_s R_hat_0 R_hat_s := by
  let ρ : Measure (Fin K → ℝ) := Measure.pi (fun _ ↦ expMeasure 1)
  let μProd := (expMeasure 1).prod ρ
  have := isProbabilityMeasure_expMeasure one_pos
  have hlaw := hasLaw_prod_gbu_gfuChannelGains hh
  let S_out : Set (ℝ × (Fin K → ℝ)) :=
    {p | admittedRateRSMA P₀ P_s p.1 (orderedChannelGain p.2 K hK le_rfl) R_hat_0 < R_hat_s}
  let S_I : Set (ℝ × (Fin K → ℝ)) :=
    {p | 0 < P_s * orderedChannelGain p.2 K hK le_rfl ∧
      P_s * orderedChannelGain p.2 K hK le_rfl < interferenceThreshold P₀ p.1 R_hat_0 ∧
      rateCaseI P_s (orderedChannelGain p.2 K hK le_rfl) < R_hat_s}
  let S_II : Fin K → Set (ℝ × (Fin K → ℝ)) := fun k ↦
    {p | 0 < interferenceThreshold P₀ p.1 R_hat_0 ∧
      (if hk0 : k.1 = 0 then
        interferenceThreshold P₀ p.1 R_hat_0 < P_s * orderedChannelGain p.2 1 (by omega) (by omega)
      else
        P_s * orderedChannelGain p.2 k.1 (by omega) (by omega) <
          interferenceThreshold P₀ p.1 R_hat_0 ∧
        interferenceThreshold P₀ p.1 R_hat_0 <
          P_s * orderedChannelGain p.2 (k.1 + 1) (by omega) (by omega)) ∧
      rateCaseII P₀ P_s p.1 (orderedChannelGain p.2 K (by omega) le_rfl) R_hat_0 < R_hat_s}
  let S_III : Set (ℝ × (Fin K → ℝ)) :=
    {p | interferenceThreshold P₀ p.1 R_hat_0 = 0 ∧
      rateCaseIII P₀ P_s p.1 (orderedChannelGain p.2 K hK le_rfl) < R_hat_s}
  rw [outageProb_def, outageProbI_def, outageProbII_def, outageProbIII_def]
  rw [hlaw.measureReal_eq (measurableSet_admitted_prod hK P₀ P_s R_hat_0 R_hat_s)]
  rw [hlaw.measureReal_eq (measurableSet_caseI_prod hK P₀ P_s R_hat_0 R_hat_s)]
  have hII_eq : ∀ k : Fin K, outageProbIIPart P h₀ hGFU P₀ P_s R_hat_0 R_hat_s k =
      μProd.real (S_II k) := fun k ↦
    hlaw.measureReal_eq (measurableSet_caseII_prod k P₀ P_s R_hat_0 R_hat_s)
  simp_rw [hII_eq]
  rw [hlaw.measureReal_eq (measurableSet_caseIII_prod hK P₀ P_s R_hat_0 R_hat_s)]
  let N : Set (ℝ × (Fin K → ℝ)) :=
    {p | p.1 ≤ 0 ∨ (∃ i : Fin K, p.2 i ≤ 0) ∨ p.1 = eta₀ P₀ R_hat_0 ∨
      ∃ i : Fin K, P_s * p.2 i = interferenceThreshold P₀ p.1 R_hat_0}
  have hN : μProd N = 0 := prod_exp_measure_null_boundary hPs
  let S_union := S_I ∪ (⋃ k : Fin K, S_II k) ∪ S_III
  have hdisj_II : Pairwise (Function.onFun Disjoint S_II) := by
    have hlt_disj : ∀ (k₁ k₂ : Fin K), k₁.1 < k₂.1 → Disjoint (S_II k₁) (S_II k₂) := by
      intro k₁ k₂ hlt
      rw [Set.disjoint_iff]
      intro p ⟨hp1, hp2⟩
      simp only [S_II, Set.mem_ofPred_eq] at hp1 hp2
      have hk2_ne : k₂.1 ≠ 0 := by omega
      have hupper1 : interferenceThreshold P₀ p.1 R_hat_0 <
          P_s * orderedChannelGain p.2 (k₁.1 + 1) (by omega) (by omega) := by
        split_ifs at hp1 with h0
        · simpa [h0] using hp1.2.1
        · exact hp1.2.1.2
      have hlower2 : P_s * orderedChannelGain p.2 k₂.1 (by omega) (by omega) <
          interferenceThreshold P₀ p.1 R_hat_0 := by
        split_ifs at hp2 with h0
        · exact absurd h0 hk2_ne
        · exact hp2.2.1.1
      have hmono : orderedChannelGain p.2 (k₁.1 + 1) (by omega) (by omega) ≤
          orderedChannelGain p.2 k₂.1 (by omega) (by omega) :=
        orderedChannelGain_mono p.2 (by omega) (by omega) (by omega)
      linarith [mul_le_mul_of_nonneg_left hmono hPs.le]
    intro k₁ k₂ hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact hlt_disj k₁ k₂ hlt
    · exact (hlt_disj k₂ k₁ hgt).symm
  have hdisj_I_II : Disjoint S_I (⋃ k : Fin K, S_II k) := by
    rw [Set.disjoint_iUnion_right]
    intro k
    rw [Set.disjoint_iff]
    intro p ⟨hpI, hpII⟩
    have hk_le : orderedChannelGain p.2 (k.1 + 1) (by omega) (by omega) ≤
        orderedChannelGain p.2 K hK le_rfl :=
      orderedChannelGain_mono p.2 (by omega) (by omega) le_rfl
    have hupper : interferenceThreshold P₀ p.1 R_hat_0 <
        P_s * orderedChannelGain p.2 (k.1 + 1) (by omega) (by omega) := by
      simp only [S_II, Set.mem_ofPred_eq] at hpII
      split_ifs at hpII with h0
      · simpa [h0] using hpII.2.1
      · exact hpII.2.1.2
    linarith [hpI.2.1, mul_le_mul_of_nonneg_left hk_le hPs.le]
  have hdisj_I_III : Disjoint S_I S_III := by
    rw [Set.disjoint_iff]; intro p ⟨hpI, hpIII⟩; linarith [hpI.1, hpI.2.1, hpIII.1]
  have hdisj_II_III : Disjoint (⋃ k : Fin K, S_II k) S_III := by
    rw [Set.disjoint_iUnion_left]
    intro k; rw [Set.disjoint_iff]; intro p ⟨hpII, hpIII⟩; linarith [hpII.1, hpIII.1]
  have hmeas_II : ∀ k, MeasurableSet (S_II k) := fun k ↦
    measurableSet_caseII_prod k P₀ P_s R_hat_0 R_hat_s
  have hcongr_out : μProd.real S_out = μProd.real S_union := by
    refine measureReal_congr_null μProd hN (fun p hp ↦ ?_)
    have hp2_pos : ∀ i : Fin K, 0 < p.2 i := fun i ↦
      lt_of_not_ge (fun hle ↦ hp (Or.inr (Or.inl ⟨i, hle⟩)))
    have hno_eq : ∀ j (hj1 : 1 ≤ j) (hjK : j ≤ K),
        P_s * orderedChannelGain p.2 j hj1 hjK ≠ interferenceThreshold P₀ p.1 R_hat_0 := by
      intro j hj1 hjK heq
      rw [orderedChannelGain_def, TauCeti.orderStatistic_def] at heq
      exact hp (Or.inr (Or.inr (Or.inr ⟨Tuple.sort p.2 ⟨j - 1, by omega⟩, heq⟩)))
    have hgK_pos : 0 < orderedChannelGain p.2 K hK le_rfl := by
      rw [orderedChannelGain_def, TauCeti.orderStatistic_def]
      exact hp2_pos _
    have hPgK_pos : 0 < P_s * orderedChannelGain p.2 K hK le_rfl := mul_pos hPs hgK_pos
    simp only [S_union, Set.mem_union, Set.mem_iUnion, S_out, S_I, S_II, S_III, Set.mem_ofPred_eq]
    rw [admittedRateRSMA_def]
    split_ifs with hI hII
    · have hI_lt : P_s * orderedChannelGain p.2 K hK le_rfl <
          interferenceThreshold P₀ p.1 R_hat_0 :=
        lt_of_le_of_ne hI (hno_eq K hK le_rfl)
      constructor
      · intro hr; left; left; exact ⟨hPgK_pos, hI_lt, hr⟩
      · rintro ((⟨_, _, hr⟩ | ⟨k, hk⟩) | ⟨h0, _⟩)
        · exact hr
        · exfalso
          have hk_le := orderedChannelGain_mono p.2 (by omega : 1 ≤ k.1 + 1) (by omega) le_rfl
          have hup : interferenceThreshold P₀ p.1 R_hat_0 <
              P_s * orderedChannelGain p.2 (k.1 + 1) (by omega) (by omega) := by
            split_ifs at hk with h0
            · simpa [h0] using hk.2.1
            · exact hk.2.1.2
          linarith [mul_le_mul_of_nonneg_left hk_le hPs.le]
        · linarith
    · push Not at hI
      constructor
      · intro hr
        left; right
        let s : Finset (Fin K) :=
          Finset.univ.filter (fun k : Fin K ↦
            interferenceThreshold P₀ p.1 R_hat_0 <
              P_s * orderedChannelGain p.2 (k.1 + 1) (by omega) (by omega))
        have hsne : s.Nonempty := by
          refine ⟨⟨K - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          have hsub : K - 1 + 1 = K := by omega
          simpa [hsub] using hI
        let k₀ : Fin K := s.min' hsne
        have hk₀_lt : interferenceThreshold P₀ p.1 R_hat_0 <
            P_s * orderedChannelGain p.2 (k₀.1 + 1) (by omega) (by omega) :=
          (Finset.mem_filter.mp (Finset.min'_mem s hsne)).2
        refine ⟨k₀, hII, ?_, hr⟩
        split_ifs with h0
        · simpa [h0] using hk₀_lt
        · refine ⟨?_, hk₀_lt⟩
          let j : Fin K := ⟨k₀.1 - 1, by omega⟩
          have hj_not : j ∉ s :=
            fun hmem ↦ (Finset.min'_le s j hmem).not_gt (show k₀.1 - 1 < k₀.1 by omega)
          simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, j] at hj_not
          have hj_eq : k₀.1 - 1 + 1 = k₀.1 := by omega
          exact lt_of_le_of_ne (by simpa [hj_eq] using hj_not) (hno_eq k₀.1 (by omega) (by omega))
      · rintro ((⟨_, hlt, _⟩ | ⟨_, _, _, hr⟩) | ⟨h0, _⟩) <;> [linarith; exact hr; linarith]
    · have hτ0 : interferenceThreshold P₀ p.1 R_hat_0 = 0 :=
        le_antisymm (not_lt.mp hII) (interferenceThreshold_nonneg _ _ _)
      constructor
      · intro hr; right; exact ⟨hτ0, hr⟩
      · rintro ((⟨h0, hlt, _⟩ | ⟨_, h0, _⟩) | ⟨_, hr⟩) <;> [linarith; linarith; exact hr]
  rw [hcongr_out]
  have hsum_ne : (∑' k : Fin K, μProd (S_II k)) ≠ ⊤ := by
    rw [tsum_fintype]
    exact ENNReal.sum_ne_top.mpr (fun _ _ ↦ measure_ne_top _ _)
  rw [measureReal_def,
    measure_union (Set.disjoint_union_left.mpr ⟨hdisj_I_III, hdisj_II_III⟩)
      (measurableSet_caseIII_prod hK P₀ P_s R_hat_0 R_hat_s),
    measure_union hdisj_I_II (MeasurableSet.iUnion hmeas_II),
    measure_iUnion hdisj_II hmeas_II,
    ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, hsum_ne⟩)
      (measure_ne_top _ _),
    ENNReal.toReal_add (measure_ne_top _ _) hsum_ne,
    tsum_fintype, ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
  rfl

/-- 1D Fubini integral representation for `P_out^{(I)}` (Appendix A, §III-E). -/
theorem outageProbI_eq_integral {K : ℕ} (hK : 1 ≤ K) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {h₀ : Ω → ℂ} {hGFU : Ω → Fin K → ℂ}
    (hh : HasLaw (fun ω ↦ Option.elim' (h₀ ω) (hGFU ω))
      (TauCeti.Probability.properComplexGaussianMeasure 0
        (1 : Matrix (Option (Fin K)) (Option (Fin K)) ℂ)) P)
    {P₀ P_s R_hat_0 R_hat_s : ℝ} (hP₀ : 0 < P₀) (hPs : 0 < P_s) (hR₀ : 0 < R_hat_0)
    (hRs : 0 < R_hat_s) :
    outageProbI hK P h₀ hGFU P₀ P_s R_hat_0 R_hat_s =
      (∫ x in Set.Ioo (eta₀ P₀ R_hat_0) (eta₀ P₀ R_hat_0 * (1 + epsilonS R_hat_s)),
        (1 - Real.exp (-((P₀ * (epsilon₀ R_hat_0)⁻¹ * x - 1) / P_s))) ^ K * Real.exp (-x)) +
      (1 - Real.exp (-etaS P_s R_hat_s)) ^ K *
        Real.exp (-(eta₀ P₀ R_hat_0 * (1 + epsilonS R_hat_s))) := by
  let ρ : Measure (Fin K → ℝ) := Measure.pi (fun _ ↦ expMeasure 1)
  have := isProbabilityMeasure_expMeasure one_pos
  have hlaw := hasLaw_prod_gbu_gfuChannelGains hh
  let S_I : Set (ℝ × (Fin K → ℝ)) :=
    {p | 0 < P_s * orderedChannelGain p.2 K hK le_rfl ∧
      P_s * orderedChannelGain p.2 K hK le_rfl < interferenceThreshold P₀ p.1 R_hat_0 ∧
      rateCaseI P_s (orderedChannelGain p.2 K hK le_rfl) < R_hat_s}
  have hmS := measurableSet_caseI_prod hK P₀ P_s R_hat_0 R_hat_s
  rw [outageProbI_def, hlaw.measureReal_eq hmS]
  change ((expMeasure 1).prod ρ).real S_I = _
  let a := eta₀ P₀ R_hat_0
  let b := eta₀ P₀ R_hat_0 * (1 + epsilonS R_hat_s)
  have ha_pos : 0 < a := eta₀_pos hP₀ hR₀
  have hepss_pos : 0 < epsilonS R_hat_s := epsilonS_pos hRs
  have hab : a < b := lt_mul_of_one_lt_right ha_pos (by linarith)
  have heps₀ : 0 < epsilon₀ R_hat_0 := epsilon₀_pos hR₀
  let S_I1 : Set (ℝ × (Fin K → ℝ)) := {p | p.1 ∈ Set.Ioo a b ∧ p ∈ S_I}
  let S_I2 : Set (ℝ × (Fin K → ℝ)) := {p | p.1 ∈ Set.Ioi b ∧ p ∈ S_I}
  have hmI1 : MeasurableSet S_I1 := (measurableSet_Ioo.preimage measurable_fst).inter hmS
  have hmI2 : MeasurableSet S_I2 := (measurableSet_Ioi.preimage measurable_fst).inter hmS
  have hdisj12 : Disjoint S_I1 S_I2 := by
    rw [Set.disjoint_iff]; intro p ⟨hp1, hp2⟩; exact absurd hp1.1.2 (not_lt.mpr hp2.1.le)
  have hS_split : ((expMeasure 1).prod ρ).real S_I =
      ((expMeasure 1).prod ρ).real S_I1 + ((expMeasure 1).prod ρ).real S_I2 := by
    have hcongr_b : ((expMeasure 1).prod ρ).real S_I =
        ((expMeasure 1).prod ρ).real (S_I1 ∪ S_I2) := by
      refine measureReal_congr_null _ (prod_exp_null_fst_eq b) (fun p hp ↦ ?_)
      simp only [S_I1, S_I2, Set.mem_union, Set.mem_ofPred_eq, Set.mem_Ioo, Set.mem_Ioi]
      constructor
      · intro hpS
        have hτ_pos : 0 < interferenceThreshold P₀ p.1 R_hat_0 := hpS.1.trans hpS.2.1
        have hax : a < p.1 := by
          by_contra! hle
          rw [interferenceThreshold_def,
            max_eq_left ((tauHat_nonpos_iff hP₀ hR₀).mpr hle)] at hτ_pos
          exact lt_irrefl 0 hτ_pos
        rcases lt_or_gt_of_ne hp with hxb | hbx
        · exact Or.inl ⟨⟨hax, hxb⟩, hpS⟩
        · exact Or.inr ⟨hbx, hpS⟩
      · rintro (⟨_, hpS⟩ | ⟨_, hpS⟩) <;> exact hpS
    rw [hcongr_b, measureReal_union hdisj12 hmI2]
  rw [hS_split, prod_real_eq_integral_Ioi S_I1 hmI1, prod_real_eq_integral_Ioi S_I2 hmI2]
  have hid : iIndepFun (fun (i : Fin K) (g : Fin K → ℝ) ↦ g i) ρ :=
    iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)
  have hlaw_id : ∀ i : Fin K, HasLaw (fun g : Fin K → ℝ ↦ g i) (expMeasure 1) ρ :=
    fun i ↦ (measurePreserving_eval (fun _ : Fin K ↦ expMeasure 1) i).hasLaw
  have hterm1 : (∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * ρ.real {g | (x, g) ∈ S_I1}) =
      ∫ x in Set.Ioo a b,
        (1 - Real.exp (-((P₀ * (epsilon₀ R_hat_0)⁻¹ * x - 1) / P_s))) ^ K * Real.exp (-x) := by
    rw [setIntegral_Ioi_eq_setIntegral_Ioo ha_pos.le]
    · refine setIntegral_congr_fun measurableSet_Ioo (fun x hx ↦ ?_)
      obtain ⟨_, _, hτ_div⟩ := tau_div_eq_of_gt_eta0 (P_s := P_s) hP₀ hR₀ hx.1
      have hupper : (P₀ * (epsilon₀ R_hat_0)⁻¹ * x - 1) / P_s < etaS P_s R_hat_s := by
        rw [etaS_def, div_lt_div_iff_of_pos_right hPs]
        have hx_lt : x < (epsilon₀ R_hat_0 / P₀) * (1 + epsilonS R_hat_s) := by
          simpa [b, a, eta₀_def] using hx.2
        have h1 : P₀ * x < epsilon₀ R_hat_0 * (1 + epsilonS R_hat_s) := by
          calc
            P₀ * x < P₀ * ((epsilon₀ R_hat_0 / P₀) * (1 + epsilonS R_hat_s)) :=
              mul_lt_mul_of_pos_left hx_lt hP₀
            _ = epsilon₀ R_hat_0 * (1 + epsilonS R_hat_s) := by field_simp [hP₀.ne']
        have h2 : (P₀ * x) / epsilon₀ R_hat_0 < 1 + epsilonS R_hat_s := by
          rw [div_lt_iff₀ heps₀]; linarith
        have h3 : P₀ * (epsilon₀ R_hat_0)⁻¹ * x = (P₀ * x) / epsilon₀ R_hat_0 := by ring
        linarith
      have hcongr : ρ.real {g | (x, g) ∈ S_I1} =
          ρ.real {g | orderedChannelGain g K hK le_rfl <
            (P₀ * (epsilon₀ R_hat_0)⁻¹ * x - 1) / P_s} := by
        refine measureReal_congr_null ρ pi_exp_null_nonpos (fun g hg ↦ ?_)
        have hgpos : ∀ i : Fin K, 0 < g i := fun i ↦ lt_of_not_ge (fun hle ↦ hg ⟨i, hle⟩)
        have hgK_pos : 0 < orderedChannelGain g K hK le_rfl := by
          rw [orderedChannelGain_def, TauCeti.orderStatistic_def]; exact hgpos _
        simp only [S_I1, S_I, Set.mem_ofPred_eq, hx, true_and]
        have hgK_lt : P_s * orderedChannelGain g K hK le_rfl <
            interferenceThreshold P₀ x R_hat_0 ↔
            orderedChannelGain g K hK le_rfl < (P₀ * (epsilon₀ R_hat_0)⁻¹ * x - 1) / P_s := by
          rw [← hτ_div, lt_div_iff₀' hPs]
        rw [hgK_lt, rateCaseI_lt_iff hPs hgK_pos.le]
        exact ⟨fun h ↦ h.2.1, fun h ↦ ⟨mul_pos hPs hgK_pos, h, h.trans hupper⟩⟩
      have hnonneg : 0 ≤ (P₀ * (epsilon₀ R_hat_0)⁻¹ * x - 1) / P_s := by
        rw [← hτ_div]; exact div_nonneg (interferenceThreshold_nonneg _ _ _) hPs.le
      rw [hcongr, measureReal_orderedChannelGain_last_lt_exp hK hid hlaw_id hnonneg, mul_comm]
    · intro x _ hxnot
      have hemp : {g : Fin K → ℝ | (x, g) ∈ S_I1} = ∅ := by
        ext g; simp only [S_I1, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hxmem, _⟩; exact hxnot hxmem
      simp [hemp]
  have hterm2 : (∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * ρ.real {g | (x, g) ∈ S_I2}) =
      (1 - Real.exp (-etaS P_s R_hat_s)) ^ K * Real.exp (-b) := by
    have hsub : Set.Ioi b ⊆ Set.Ioi (0 : ℝ) := fun x hx ↦ (ha_pos.trans hab).trans hx
    have hind_eq : (∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * ρ.real {g | (x, g) ∈ S_I2}) =
        ∫ x in Set.Ioi b, Real.exp (-x) * ρ.real {g | (x, g) ∈ S_I2} := by
      rw [← MeasureTheory.integral_indicator measurableSet_Ioi,
        ← MeasureTheory.integral_indicator measurableSet_Ioi]
      congr 1; ext x
      by_cases hbx : x ∈ Set.Ioi b
      · simp [hbx, hsub hbx]
      · by_cases hx0 : x ∈ Set.Ioi (0 : ℝ)
        · have hemp : {g : Fin K → ℝ | (x, g) ∈ S_I2} = ∅ := by
            ext g; simp only [S_I2, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
            rintro ⟨hxmem, _⟩; exact hbx hxmem
          simp [hbx, hx0, hemp]
        · simp [hbx, hx0]
    rw [hind_eq]
    have hcongr_fn : (∫ x in Set.Ioi b, Real.exp (-x) * ρ.real {g | (x, g) ∈ S_I2}) =
        ∫ x in Set.Ioi b, (1 - Real.exp (-etaS P_s R_hat_s)) ^ K * Real.exp (-1 * x) := by
      refine setIntegral_congr_fun measurableSet_Ioi (fun x hbx ↦ ?_)
      obtain ⟨_, _, hτ_div⟩ := tau_div_eq_of_gt_eta0 (P_s := P_s) hP₀ hR₀ (hab.trans hbx)
      have hlower : etaS P_s R_hat_s < (P₀ * (epsilon₀ R_hat_0)⁻¹ * x - 1) / P_s := by
        rw [etaS_def, div_lt_div_iff_of_pos_right hPs]
        have hx_gt : (epsilon₀ R_hat_0 / P₀) * (1 + epsilonS R_hat_s) < x := by
          simpa [b, a, eta₀_def] using hbx
        have h1 : epsilon₀ R_hat_0 * (1 + epsilonS R_hat_s) < P₀ * x := by
          calc
            epsilon₀ R_hat_0 * (1 + epsilonS R_hat_s) =
                P₀ * ((epsilon₀ R_hat_0 / P₀) * (1 + epsilonS R_hat_s)) := by field_simp [hP₀.ne']
            _ < P₀ * x := mul_lt_mul_of_pos_left hx_gt hP₀
        have h2 : 1 + epsilonS R_hat_s < (P₀ * x) / epsilon₀ R_hat_0 := by
          rw [lt_div_iff₀ heps₀]; linarith
        have h3 : P₀ * (epsilon₀ R_hat_0)⁻¹ * x = (P₀ * x) / epsilon₀ R_hat_0 := by ring
        linarith
      have hcongr : ρ.real {g | (x, g) ∈ S_I2} =
          ρ.real {g | orderedChannelGain g K hK le_rfl < etaS P_s R_hat_s} := by
        refine measureReal_congr_null ρ pi_exp_null_nonpos (fun g hg ↦ ?_)
        have hgpos : ∀ i : Fin K, 0 < g i := fun i ↦ lt_of_not_ge (fun hle ↦ hg ⟨i, hle⟩)
        have hgK_pos : 0 < orderedChannelGain g K hK le_rfl := by
          rw [orderedChannelGain_def, TauCeti.orderStatistic_def]; exact hgpos _
        simp only [S_I2, S_I, Set.mem_ofPred_eq, hbx, true_and]
        have hgK_lt : P_s * orderedChannelGain g K hK le_rfl <
            interferenceThreshold P₀ x R_hat_0 ↔
            orderedChannelGain g K hK le_rfl < (P₀ * (epsilon₀ R_hat_0)⁻¹ * x - 1) / P_s := by
          rw [← hτ_div, lt_div_iff₀' hPs]
        rw [hgK_lt, rateCaseI_lt_iff hPs hgK_pos.le]
        exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨mul_pos hPs hgK_pos, h.trans hlower, h⟩⟩
      rw [hcongr, measureReal_orderedChannelGain_last_lt_exp hK hid hlaw_id (etaS_pos hPs hRs).le]
      ring_nf
    rw [hcongr_fn, MeasureTheory.integral_const_mul, integral_exp_mul_Ioi (by norm_num) b]
    ring_nf
  rw [hterm1, hterm2]

/-- 1D Fubini integral representation for `P_out^{(II, k)}` over `(η_0, η_0 (1 + ε_s))`
(Appendix A, §III-A through §III-D). -/
theorem outageProbIIPart_eq_integral {K : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h₀ : Ω → ℂ} {hGFU : Ω → Fin K → ℂ}
    (hh : HasLaw (fun ω ↦ Option.elim' (h₀ ω) (hGFU ω))
      (TauCeti.Probability.properComplexGaussianMeasure 0
        (1 : Matrix (Option (Fin K)) (Option (Fin K)) ℂ)) P)
    {P₀ P_s R_hat_0 R_hat_s : ℝ} (hP₀ : 0 < P₀) (hPs : 0 < P_s) (hR₀ : 0 < R_hat_0)
    (hRs : 0 < R_hat_s) (k : Fin K) :
    outageProbIIPart P h₀ hGFU P₀ P_s R_hat_0 R_hat_s k =
      ∫ x in Set.Ioo (eta₀ P₀ R_hat_0) (eta₀ P₀ R_hat_0 * (1 + epsilonS R_hat_s)),
        (Nat.choose K k.1 : ℝ) *
          (1 - Real.exp (-((P₀ * (epsilon₀ R_hat_0)⁻¹ * x - 1) / P_s))) ^ k.1 *
          (Real.exp (-((P₀ * (epsilon₀ R_hat_0)⁻¹ * x - 1) / P_s)) -
            Real.exp (-(((1 + epsilonS R_hat_s) * (1 + epsilon₀ R_hat_0) -
              (1 + P₀ * x)) / P_s))) ^ (K - k.1) *
          Real.exp (-x) := by
  have hK1 : 1 ≤ K := Nat.one_le_of_lt k.isLt
  let ρ : Measure (Fin K → ℝ) := Measure.pi (fun _ ↦ expMeasure 1)
  have := isProbabilityMeasure_expMeasure one_pos
  have hlaw := hasLaw_prod_gbu_gfuChannelGains hh
  let S_IIk : Set (ℝ × (Fin K → ℝ)) :=
    {p | 0 < interferenceThreshold P₀ p.1 R_hat_0 ∧
      (if hk0 : k.1 = 0 then
        interferenceThreshold P₀ p.1 R_hat_0 < P_s * orderedChannelGain p.2 1 le_rfl hK1
      else
        P_s * orderedChannelGain p.2 k.1 (by omega) k.isLt.le <
          interferenceThreshold P₀ p.1 R_hat_0 ∧
        interferenceThreshold P₀ p.1 R_hat_0 <
          P_s * orderedChannelGain p.2 (k.1 + 1) (by omega) k.isLt) ∧
      rateCaseII P₀ P_s p.1 (orderedChannelGain p.2 K hK1 le_rfl) R_hat_0 < R_hat_s}
  have hmS : MeasurableSet S_IIk := measurableSet_caseII_prod k P₀ P_s R_hat_0 R_hat_s
  change P.real {ω | (‖h₀ ω‖ ^ 2, fun i ↦ ‖hGFU ω i‖ ^ 2) ∈ S_IIk} = _
  rw [hlaw.measureReal_eq (p := fun p ↦ p ∈ S_IIk) hmS,
    show {p | p ∈ S_IIk} = S_IIk from rfl, prod_real_eq_integral_Ioi S_IIk hmS]
  let a := eta₀ P₀ R_hat_0
  let b := eta₀ P₀ R_hat_0 * (1 + epsilonS R_hat_s)
  have ha_pos : 0 < a := eta₀_pos hP₀ hR₀
  have hid : iIndepFun (fun (i : Fin K) (g : Fin K → ℝ) ↦ g i) ρ :=
    iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)
  have hlaw_id : ∀ i : Fin K, HasLaw (fun g : Fin K → ℝ ↦ g i) (expMeasure 1) ρ :=
    fun i ↦ (measurePreserving_eval (fun _ : Fin K ↦ expMeasure 1) i).hasLaw
  rw [setIntegral_Ioi_eq_setIntegral_Ioo ha_pos.le]
  · refine setIntegral_congr_fun measurableSet_Ioo (fun x hx ↦ ?_)
    obtain ⟨hτ_pos, hτ, hτ_div⟩ := tau_div_eq_of_gt_eta0 (P_s := P_s) hP₀ hR₀ hx.1
    let low := (P₀ * (epsilon₀ R_hat_0)⁻¹ * x - 1) / P_s
    let high := ((1 + epsilonS R_hat_s) * (1 + epsilon₀ R_hat_0) - (1 + P₀ * x)) / P_s
    have hlow_lt_high : low < high :=
      (caseII_outage_interval_nonempty (x := x) hP₀ hPs hR₀ hRs).2.mp
        (by simpa [b, a, eta₀_def] using hx.2)
    have hlow_nn : 0 ≤ low := by
      change 0 ≤ (P₀ * (epsilon₀ R_hat_0)⁻¹ * x - 1) / P_s
      rw [← hτ_div]; exact div_nonneg (interferenceThreshold_nonneg _ _ _) hPs.le
    have hslice_eq : {g : Fin K → ℝ | (x, g) ∈ S_IIk} =
        {g : Fin K → ℝ | caseIIIntervalEvent k low high g} := by
      ext g
      simp only [S_IIk, caseIIIntervalEvent_def, Set.mem_ofPred_eq]
      have hτ_gt0 : 0 < interferenceThreshold P₀ x R_hat_0 := by rw [hτ]; exact hτ_pos
      simp only [hτ_gt0, true_and]
      split_ifs with hk0
      · have h1 : interferenceThreshold P₀ x R_hat_0 <
            P_s * orderedChannelGain g 1 le_rfl hK1 ↔
            low < orderedChannelGain g 1 le_rfl hK1 := by
          change _ ↔ (P₀ * (epsilon₀ R_hat_0)⁻¹ * x - 1) / P_s < _
          rw [← hτ_div, div_lt_iff₀' hPs]
        rw [h1]
        refine and_congr_right (fun hlow_g1 ↦ ?_)
        have hgt_K : tauHat P₀ x R_hat_0 < P_s * orderedChannelGain g K hK1 le_rfl := by
          rw [← hτ, ← div_lt_iff₀' hPs, hτ_div]
          exact hlow_g1.trans_le (orderedChannelGain_mono g le_rfl hK1 le_rfl)
        exact rateCaseII_lt_iff hP₀.le hPs (ha_pos.trans hx.1).le hR₀ hτ_pos hgt_K
      · have h1 : P_s * orderedChannelGain g k.1 (by omega) k.isLt.le <
            interferenceThreshold P₀ x R_hat_0 ↔
            orderedChannelGain g k.1 (by omega) k.isLt.le < low := by
          change _ ↔ _ < (P₀ * (epsilon₀ R_hat_0)⁻¹ * x - 1) / P_s
          rw [← hτ_div, lt_div_iff₀' hPs]
        have h2 : interferenceThreshold P₀ x R_hat_0 <
            P_s * orderedChannelGain g (k.1 + 1) (by omega) k.isLt ↔
            low < orderedChannelGain g (k.1 + 1) (by omega) k.isLt := by
          change _ ↔ (P₀ * (epsilon₀ R_hat_0)⁻¹ * x - 1) / P_s < _
          rw [← hτ_div, div_lt_iff₀' hPs]
        rw [h1, h2, and_assoc]
        refine and_congr_right (fun _ ↦ and_congr_right (fun hlow_gk1 ↦ ?_))
        have hgt_K : tauHat P₀ x R_hat_0 < P_s * orderedChannelGain g K hK1 le_rfl := by
          rw [← hτ, ← div_lt_iff₀' hPs, hτ_div]
          exact hlow_gk1.trans_le (orderedChannelGain_mono g (by omega) k.isLt le_rfl)
        exact rateCaseII_lt_iff hP₀.le hPs (ha_pos.trans hx.1).le hR₀ hτ_pos hgt_K
    rw [hslice_eq, measureReal_caseIIIntervalEvent_exp hid hlaw_id k hlow_nn hlow_lt_high.le]
    ring
  · intro x hx0 hxnot
    have hemp : {g : Fin K → ℝ | (x, g) ∈ S_IIk} = ∅ := by
      ext g
      simp only [S_IIk, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hτ_gt0, hmid, hrII⟩
      rcases le_or_gt x a with hxa | hax
      · rw [interferenceThreshold_def, max_eq_left ((tauHat_nonpos_iff hP₀ hR₀).mpr hxa)] at hτ_gt0
        exact lt_irrefl 0 hτ_gt0
      · have hxb_ge : b ≤ x := by by_contra! hlt; exact hxnot ⟨hax, hlt⟩
        obtain ⟨hτ_pos, hτ, _⟩ := tau_div_eq_of_gt_eta0 (P_s := P_s) hP₀ hR₀ hax
        have hlow_gK : tauHat P₀ x R_hat_0 < P_s * orderedChannelGain g K hK1 le_rfl := by
          split_ifs at hmid with hk0
          · rw [hτ] at hmid
            linarith [mul_le_mul_of_nonneg_left
              (orderedChannelGain_mono g le_rfl hK1 le_rfl) hPs.le]
          · rw [hτ] at hmid
            linarith [mul_le_mul_of_nonneg_left
              (orderedChannelGain_mono g (by omega : 1 ≤ k.1 + 1) k.isLt le_rfl) hPs.le]
        have hgK_lt := (rateCaseII_lt_iff hP₀.le hPs hx0.out.le hR₀ hτ_pos hlow_gK).mp hrII
        have hgK_gt : (P₀ * (epsilon₀ R_hat_0)⁻¹ * x - 1) / P_s <
            orderedChannelGain g K hK1 le_rfl := by
          have heq : tauHat P₀ x R_hat_0 = P₀ * (epsilon₀ R_hat_0)⁻¹ * x - 1 := by
            rw [tauHat_def]; ring
          rw [← heq, div_lt_iff₀' hPs]
          exact hlow_gK
        have hlt_x : x < b := by
          simpa [b, a, eta₀_def] using
            (caseII_outage_interval_nonempty (x := x) hP₀ hPs hR₀ hRs).2.mpr (hgK_gt.trans hgK_lt)
        exact hxb_ge.not_gt hlt_x
    simp [hemp]

/-- 1D Fubini integral representation for `P_out^{(III)}` over `(0, η_0)`
(Appendix A, §III-E). -/
theorem outageProbIII_eq_integral {K : ℕ} (hK : 1 ≤ K) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {h₀ : Ω → ℂ} {hGFU : Ω → Fin K → ℂ}
    (hh : HasLaw (fun ω ↦ Option.elim' (h₀ ω) (hGFU ω))
      (TauCeti.Probability.properComplexGaussianMeasure 0
        (1 : Matrix (Option (Fin K)) (Option (Fin K)) ℂ)) P)
    {P₀ P_s R_hat_0 R_hat_s : ℝ} (hP₀ : 0 < P₀) (hPs : 0 < P_s) (hR₀ : 0 < R_hat_0)
    (hRs : 0 < R_hat_s) :
    outageProbIII hK P h₀ hGFU P₀ P_s R_hat_0 R_hat_s =
      ∫ x in Set.Ioo 0 (eta₀ P₀ R_hat_0),
        (1 - Real.exp (-(etaS P_s R_hat_s * (P₀ * x + 1)))) ^ K * Real.exp (-x) := by
  let ρ : Measure (Fin K → ℝ) := Measure.pi (fun _ ↦ expMeasure 1)
  have := isProbabilityMeasure_expMeasure one_pos
  have hlaw := hasLaw_prod_gbu_gfuChannelGains hh
  let S_III : Set (ℝ × (Fin K → ℝ)) :=
    {p | interferenceThreshold P₀ p.1 R_hat_0 = 0 ∧
      rateCaseIII P₀ P_s p.1 (orderedChannelGain p.2 K hK le_rfl) < R_hat_s}
  have hmS := measurableSet_caseIII_prod hK P₀ P_s R_hat_0 R_hat_s
  rw [outageProbIII_def, hlaw.measureReal_eq hmS]
  change ((expMeasure 1).prod ρ).real S_III = _
  let a := eta₀ P₀ R_hat_0
  let S_III' : Set (ℝ × (Fin K → ℝ)) := {p | p.1 < a ∧ p ∈ S_III}
  have hmS' : MeasurableSet S_III' :=
    (measurableSet_lt measurable_fst measurable_const).inter hmS
  have hcongr_a : ((expMeasure 1).prod ρ).real S_III = ((expMeasure 1).prod ρ).real S_III' := by
    refine measureReal_congr_null _ (prod_exp_null_fst_eq a) (fun p hp ↦ ?_)
    simp only [S_III', S_III, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hτ0, hr⟩
      have hle : p.1 ≤ a := by
        by_contra! hgt
        have hpos : 0 < tauHat P₀ p.1 R_hat_0 := (zero_lt_tauHat_iff hP₀ hR₀).mpr hgt
        have hτ : 0 < interferenceThreshold P₀ p.1 R_hat_0 := by
          rw [interferenceThreshold_def]; exact lt_of_lt_of_le hpos (le_max_right 0 _)
        linarith
      exact ⟨lt_of_le_of_ne hle hp, hτ0, hr⟩
    · exact fun h ↦ h.2
  rw [hcongr_a, prod_real_eq_integral_Ioi S_III' hmS', setIntegral_Ioi_eq_setIntegral_Ioo le_rfl]
  · have hid : iIndepFun (fun (i : Fin K) (g : Fin K → ℝ) ↦ g i) ρ :=
      iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)
    have hlaw_id : ∀ i : Fin K, HasLaw (fun g : Fin K → ℝ ↦ g i) (expMeasure 1) ρ :=
      fun i ↦ (measurePreserving_eval (fun _ : Fin K ↦ expMeasure 1) i).hasLaw
    refine setIntegral_congr_fun measurableSet_Ioo (fun x hx ↦ ?_)
    have hτ0 : interferenceThreshold P₀ x R_hat_0 = 0 := by
      rw [interferenceThreshold_def, max_eq_left ((tauHat_nonpos_iff hP₀ hR₀).mpr hx.2.le)]
    have hxa : x < a := hx.2
    have hcongr : ρ.real {g | (x, g) ∈ S_III'} =
        ρ.real {g | orderedChannelGain g K hK le_rfl < etaS P_s R_hat_s * (P₀ * x + 1)} := by
      refine measureReal_congr_null ρ pi_exp_null_nonpos (fun g hg ↦ ?_)
      have hgpos : ∀ i : Fin K, 0 < g i := fun i ↦ lt_of_not_ge (fun hle ↦ hg ⟨i, hle⟩)
      have hgK_pos : 0 < orderedChannelGain g K hK le_rfl := by
        rw [orderedChannelGain_def, TauCeti.orderStatistic_def]; exact hgpos _
      simp only [S_III', S_III, Set.mem_ofPred_eq, hxa, hτ0, true_and]
      exact rateCaseIII_lt_iff hP₀.le hPs hx.1.le hgK_pos.le
    have hnonneg : 0 ≤ etaS P_s R_hat_s * (P₀ * x + 1) := by
      have := etaS_pos hPs hRs
      have : 0 < P₀ * x + 1 := by linarith [mul_pos hP₀ hx.1]
      positivity
    rw [hcongr, measureReal_orderedChannelGain_last_lt_exp hK hid hlaw_id hnonneg, mul_comm]
  · intro x hx0 hxnot
    have hxa : a ≤ x := by by_contra! hlt; exact hxnot ⟨hx0, hlt⟩
    have hemp : {g : Fin K → ℝ | (x, g) ∈ S_III'} = ∅ := by
      ext g; simp [S_III', not_lt.mpr hxa]
    simp [hemp]

end OutageDecompositionAndIntegrals

end Papers.arxiv_2208_07155
