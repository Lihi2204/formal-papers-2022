module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chongjun Ouyang, Yuanwei Liu, Hongwen Yang,
   "On the Performance of Uplink ISAC Systems", arXiv:2201.01422 (v2),
   https://arxiv.org/abs/2201.01422. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/
public import Papers.arxiv_2201_01422.SystemModel
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma

import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.Cdf
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Outage Probability Definitions, Closed-Form Expressions, and Moschopoulos Series

Formalization in Lean 4 under standard Lean axioms of the outage probability definitions,
closed-form near-user and cell-edge outage expressions, orthogonal multiple access (OMA)
specializations, and convergent Moschopoulos series with explicit truncation error bounds for the
NOMA group outage probability in Section III-B, Remark 5, and Appendix A of Chongjun Ouyang,
Yuanwei Liu, and Hongwen Yang, "On the Performance of Uplink ISAC Systems" (`arXiv:2201.01422v2`).

## Main declarations

- **Target SINRs & outage probabilities**: `targetSINR`, `outageProbNear`, `outageProbEdge`,
  `outageProbGroup`, `outageProbEdge_eq_measureReal_compl`,
  `outageProbEdge_eq_measureReal_union_le`.
- **Closed-form analytical expressions & OMA specializations**: `outageProbNearFormula`,
  `outageProbNear_eq`, `outageProbNear_of_alphaEdge_eq_zero`,
  `outageProbEdge_of_alphaEdge_eq_zero`, `outageProbGroup_of_alphaEdge_eq_zero`,
  `outageProbEdgeFormula`, `outageProbEdge_eq`.
- **Moschopoulos series & truncation error bounds**: `lowerIncompleteGamma_nat_le_pow_div`,
  `outageProbGroupSeriesTerm`, `outageProbGroupApprox`, `outageProbGroupTailBound`,
  `hasSum_outageProbGroup`, `tendsto_outageProbGroupApprox_atTop`,
  `abs_outageProbGroup_sub_approx_le`, `outageProbGroup_sub_approx_nonneg`,
  `outageProbGroup_sub_approx_le`, `tendsto_outageProbGroupTailBound_atTop`.

## Source correspondence

- Section III-B, eq. (4a)–(4c) (`\label{OP_Calculation_Expression}`): `targetSINR`,
  `outageProbNear`, `outageProbEdge`, `outageProbGroup`.
- Section III-B, Theorem 1 (`\label{Theorem_CR_OP}`), eq. (5a)–(5c) & Appendix A
  (`\label{Proof_Theorem_CR_OP}`): `outageProbNearFormula` / `outageProbNear_eq` (repaired),
  `outageProbEdgeFormula` / `outageProbEdge_eq`, `outageProbGroupSeriesTerm` /
  `outageProbGroupApprox` / `hasSum_outageProbGroup`.
- Section III-C, Remark 5 (OMA specialization `α_{k'} = 0`):
  `outageProbNear_of_alphaEdge_eq_zero`, `outageProbEdge_of_alphaEdge_eq_zero`,
  `outageProbGroup_of_alphaEdge_eq_zero`.

## Formalization notes

- **Section III-B, Theorem 1, eq. (5a) (`arXiv:2201.01422v2`)**: The `n!` factor from integrating
  `y^n exp(-(ε_k γ̄_{k,i} + 1) y)` cancels the `n!` in `1 / ((l - n)! n!)`, leaving `(l - n)!`
  rather than `(l - n)! n!` in eq. (5a); repaired in `outageProbNearFormula` and
  `outageProbNear_eq` (see `counterexample_unrepaired_eq_5a_and_6a` in
  `Papers.arxiv-2201.01422.OutageProbability`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ComplexOrder ENNReal NNReal Topology

namespace Papers.arxiv_2201_01422

/-! ### 1. Target SINRs and Outage Probabilities -/

section Definitions

/-- Target SINR threshold `2 ^ r - 1` corresponding to a target communication rate `r`. -/
def targetSINR (r : ℝ) : ℝ := (2 : ℝ) ^ r - 1

/-- Definitional unfolding of `targetSINR`. -/
theorem targetSINR_def (r : ℝ) : targetSINR r = (2 : ℝ) ^ r - 1 := by rfl

/-- Nonnegativity of `targetSINR r` for `0 ≤ r`. -/
theorem targetSINR_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ targetSINR r := by
  rw [targetSINR_def]; linarith [Real.one_le_rpow one_le_two hr]

/-- Strict positivity of `targetSINR r` for `0 < r`. -/
theorem targetSINR_pos {r : ℝ} (hr : 0 < r) : 0 < targetSINR r := by
  rw [targetSINR_def]; linarith [Real.one_lt_rpow one_lt_two hr]

/-- Zero target rate gives zero target SINR. -/
@[simp]
theorem targetSINR_zero : targetSINR 0 = 0 := by rw [targetSINR_def]; norm_num

/-- Outage probability `P_{k,i} = Pr(γ_{k,i} < 2^{R̄_{k,i}} - 1)` of the `k`-th near user. -/
def outageProbNear (N : ℕ) {M L K : ℕ} (α α' : Fin K → ℝ) (R_T : Matrix (Fin M) (Fin M) ℂ)
    (S : Matrix (Fin M) (Fin L) ℂ) (pc rNear : ℝ) (k : Fin K) (i : Fin L) : ℝ :=
  (isacMeasure N M L K pc).real
    {ω | sinrNear α α' R_T S pc (channelMat ω.1) k i < targetSINR rNear}

/-- Definitional unfolding of `outageProbNear`. -/
theorem outageProbNear_def (N : ℕ) {M L K : ℕ} (α α' : Fin K → ℝ)
    (R_T : Matrix (Fin M) (Fin M) ℂ) (S : Matrix (Fin M) (Fin L) ℂ) (pc rNear : ℝ) (k : Fin K)
    (i : Fin L) : outageProbNear N α α' R_T S pc rNear k i = (isacMeasure N M L K pc).real
      {ω | sinrNear α α' R_T S pc (channelMat ω.1) k i < targetSINR rNear} := by rfl

/-- Outage probability `P_{k',i} = 1 - Pr(γ_{k,i} > 2^{R̄_{k,i}} - 1, γ_{k',i} > 2^{R̄_{k',i}} - 1)`
of the `k`-th cell-edge user under SIC decoding. -/
def outageProbEdge (N : ℕ) {M L K : ℕ} (α α' : Fin K → ℝ) (R_T : Matrix (Fin M) (Fin M) ℂ)
    (S : Matrix (Fin M) (Fin L) ℂ) (pc rNear rEdge : ℝ) (k : Fin K) (i : Fin L) : ℝ :=
  1 - (isacMeasure N M L K pc).real
    {ω | targetSINR rNear < sinrNear α α' R_T S pc (channelMat ω.1) k i ∧
      targetSINR rEdge < sinrEdge α' R_T S pc (channelMat ω.1) k i}

/-- Definitional unfolding of `outageProbEdge`. -/
theorem outageProbEdge_def (N : ℕ) {M L K : ℕ} (α α' : Fin K → ℝ)
    (R_T : Matrix (Fin M) (Fin M) ℂ) (S : Matrix (Fin M) (Fin L) ℂ) (pc rNear rEdge : ℝ)
    (k : Fin K) (i : Fin L) : outageProbEdge N α α' R_T S pc rNear rEdge k i =
      1 - (isacMeasure N M L K pc).real
        {ω | targetSINR rNear < sinrNear α α' R_T S pc (channelMat ω.1) k i ∧
          targetSINR rEdge < sinrEdge α' R_T S pc (channelMat ω.1) k i} := by rfl

/-- Outage probability `P_{g,k,i} = Pr(γ_{g,k,i} < 2^{R̄_{g,k,i}} - 1)` of the `k`-th NOMA user
pair. -/
def outageProbGroup (N : ℕ) {M L K : ℕ} (α α' : Fin K → ℝ) (R_T : Matrix (Fin M) (Fin M) ℂ)
    (S : Matrix (Fin M) (Fin L) ℂ) (pc rGroup : ℝ) (k : Fin K) (i : Fin L) : ℝ :=
  (isacMeasure N M L K pc).real
    {ω | sinrGroup α α' R_T S pc (channelMat ω.1) k i < targetSINR rGroup}

/-- Definitional unfolding of `outageProbGroup`. -/
theorem outageProbGroup_def (N : ℕ) {M L K : ℕ} (α α' : Fin K → ℝ)
    (R_T : Matrix (Fin M) (Fin M) ℂ) (S : Matrix (Fin M) (Fin L) ℂ) (pc rGroup : ℝ) (k : Fin K)
    (i : Fin L) : outageProbGroup N α α' R_T S pc rGroup k i = (isacMeasure N M L K pc).real
      {ω | sinrGroup α α' R_T S pc (channelMat ω.1) k i < targetSINR rGroup} := by rfl

end Definitions

/-! ### 2. Distributional and Integral Helpers -/

section Helpers

open TauCeti TauCeti.Probability

private lemma hasLaw_nearGain_prod_edgeGain {N M L K : ℕ} (hK : 0 < K) (hN : 2 * K ≤ N)
    (pc : ℝ) (k : Fin K) :
    HasLaw (fun ω : ISACSampleSpace N M L K ↦
        (nearGain (channelMat ω.1) k, edgeGain (channelMat ω.1) k))
      ((gammaMeasure (antennaExcessSucc N K : ℝ) 1).prod (expMeasure 1))
      (isacMeasure N M L K pc) :=
  (indepFun_nearGain_edgeGain hK hN pc k).hasLaw_prod
    (hasLaw_nearGain hK hN pc k) (hasLaw_edgeGain hK hN pc k)

private lemma measurable_sinrNear_pair (a b s : ℝ) :
    Measurable fun z : ℝ × ℝ ↦ (a * z.1) / (b * z.2 + s) :=
  (measurable_const.mul measurable_fst).div
    ((measurable_const.mul measurable_snd).add measurable_const)

private lemma measureReal_prod_eq_integral_symm {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {S : Set (α × β)} (hS : MeasurableSet S) :
    (μ.prod ν).real S = ∫ y, μ.real ((fun x ↦ (x, y)) ⁻¹' S) ∂ν := by
  rw [← mul_one ((μ.prod ν).real S), ← smul_eq_mul, ← integral_indicator_const (1 : ℝ) hS,
    MeasureTheory.integral_prod_symm _ ((integrable_const (1 : ℝ)).indicator hS)]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_); dsimp only
  rw [show (fun x ↦ S.indicator (fun _ : α × β ↦ (1 : ℝ)) (x, y)) =
        ((fun x ↦ (x, y)) ⁻¹' S).indicator (fun _ : α ↦ (1 : ℝ)) by
      ext x; by_cases hx : (x, y) ∈ S <;> simp [hx],
    integral_indicator_const (1 : ℝ) (hS.preimage (by fun_prop)), smul_eq_mul, mul_one]

private lemma measureReal_prod_eq_integral {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {S : Set (α × β)} (hS : MeasurableSet S) :
    (μ.prod ν).real S = ∫ x, ν.real ((fun y ↦ (x, y)) ⁻¹' S) ∂μ := by
  rw [← mul_one ((μ.prod ν).real S), ← smul_eq_mul, ← integral_indicator_const (1 : ℝ) hS,
    MeasureTheory.integral_prod _ ((integrable_const (1 : ℝ)).indicator hS)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only
  rw [show (fun y ↦ S.indicator (fun _ : α × β ↦ (1 : ℝ)) (x, y)) =
        ((fun y ↦ (x, y)) ⁻¹' S).indicator (fun _ : β ↦ (1 : ℝ)) by
      ext y; by_cases hy : (x, y) ∈ S <;> simp [hy],
    integral_indicator_const (1 : ℝ) (hS.preimage (by fun_prop)), smul_eq_mul, mul_one]

private lemma measureReal_joint_eq_integral_Ioi {N M L K : ℕ} (hK : 0 < K) (hN : 2 * K ≤ N)
    (pc : ℝ) (k : Fin K) {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) :
    (isacMeasure N M L K pc).real
        {ω | (nearGain (channelMat ω.1) k, edgeGain (channelMat ω.1) k) ∈ S} =
      ∫ y in Ioi (0 : ℝ), Real.exp (-y) *
        (gammaMeasure (antennaExcessSucc N K : ℝ) 1).real ((fun x ↦ (x, y)) ⁻¹' S) := by
  have hshape : (0 : ℝ) < (antennaExcessSucc N K : ℝ) := by
    rw [antennaExcessSucc_def]; positivity
  have _ := isProbabilityMeasure_gammaMeasure hshape zero_lt_one
  have _ := isProbabilityMeasure_expMeasure (r := (1 : ℝ)) zero_lt_one
  have hpair := hasLaw_nearGain_prod_edgeGain (N := N) (M := M) (L := L) hK hN pc k
  rw [hpair.measureReal_eq (p := fun z ↦ z ∈ S) hS, show {z : ℝ × ℝ | z ∈ S} = S from rfl,
    measureReal_prod_eq_integral_symm _ _ hS, integral_expMeasure_eq_integral_Ioi zero_lt_one]
  refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
  rw [one_mul, one_mul, smul_eq_mul]

private lemma measureReal_Iio_of_nullSingleton (μ : Measure ℝ) [IsFiniteMeasure μ]
    [NullSingletonClass μ] (t : ℝ) : μ.real (Iio t) = μ.real (Iic t) := by
  have hsing : μ.real {t} = 0 := by simp [measureReal_def]
  rw [← Iio_union_right, measureReal_union (disjoint_singleton_right.mpr (lt_irrefl t))
    (measurableSet_singleton t), hsing, add_zero]

private lemma measureReal_Iio_gammaMeasure {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (t : ℝ) :
    (gammaMeasure a r).real (Iio t) = regularizedGamma a (r * t) := by
  have _ := isProbabilityMeasure_gammaMeasure ha hr
  rw [measureReal_Iio_of_nullSingleton, measureReal_Iic_gammaMeasure ha hr t]

private lemma measureReal_Iio_expMeasure_one (t : ℝ) :
    (expMeasure 1).real (Iio t) = if 0 ≤ t then 1 - Real.exp (-t) else 0 := by
  have _ := isProbabilityMeasure_expMeasure (r := (1 : ℝ)) zero_lt_one
  rw [measureReal_Iio_of_nullSingleton, ← compl_Ioi, measureReal_compl measurableSet_Ioi,
    probReal_univ, measureReal_Ioi_expMeasure zero_lt_one t]
  split_ifs <;> simp only [one_mul, sub_self]

private lemma zpow_sub_nat_eq_inv_pow {ρ : ℝ} {n l : ℕ} (hnl : n ≤ l) :
    ρ ^ ((n : ℤ) - (l : ℤ)) = ρ⁻¹ ^ (l - n) := by
  rw [show (n : ℤ) - (l : ℤ) = -((l - n : ℕ) : ℤ) by rw [Nat.cast_sub hnl]; ring,
    zpow_neg, zpow_natCast, inv_pow]

private lemma choose_div_factorial {l n : ℕ} (hnl : n ≤ l) :
    (l.choose n : ℝ) / (l.factorial : ℝ) =
      1 / (((l - n).factorial : ℝ) * (n.factorial : ℝ)) := by
  have h1 : (l.choose n : ℝ) * (n.factorial : ℝ) * ((l - n).factorial : ℝ) =
      (l.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hnl
  have hfl : (l.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
  have hfn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hfln : ((l - n).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (l - n))
  rw [div_eq_div_iff hfl (mul_ne_zero hfln hfn)]; linarith [h1]

private lemma exp_neg_mul_rpow_sum_eq_double_sum (m : ℕ) (α_k α'_k ρ γBar y : ℝ) :
    Real.exp (-y) * (Real.exp (-(γBar * ((α'_k / α_k) * y + (α_k * ρ)⁻¹))) *
      ∑ l ∈ Finset.range (m + 1),
        (γBar * ((α'_k / α_k) * y + (α_k * ρ)⁻¹)) ^ l / (l.factorial : ℝ)) =
    ∑ l ∈ Finset.range (m + 1), ∑ n ∈ Finset.range (l + 1),
      (Real.exp (-γBar / (α_k * ρ)) *
        ((α_k)⁻¹ ^ l * α'_k ^ n * ρ ^ ((n : ℤ) - (l : ℤ)) * γBar ^ l /
          (((l - n).factorial : ℝ) * (n.factorial : ℝ)))) *
        (y ^ (((n + 1 : ℕ) : ℝ) - 1) * Real.exp (-(((α'_k / α_k) * γBar + 1) * y))) := by
  rw [← mul_assoc (Real.exp (-y)) _ (∑ _ ∈ _, _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [show (γBar * ((α'_k / α_k) * y + (α_k * ρ)⁻¹)) ^ l = γBar ^ l *
      ∑ n ∈ Finset.range (l + 1), ((α'_k / α_k) * y) ^ n * (α_k * ρ)⁻¹ ^ (l - n) *
        (l.choose n : ℝ) by rw [mul_pow, add_pow], Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hnl : n ≤ l := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
  have hexp : Real.exp (-y) * Real.exp (-(γBar * ((α'_k / α_k) * y + (α_k * ρ)⁻¹))) =
      Real.exp (-γBar / (α_k * ρ)) * Real.exp (-(((α'_k / α_k) * γBar + 1) * y)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hcoeff : (α'_k / α_k) ^ n * (α_k * ρ)⁻¹ ^ (l - n) =
      (α_k)⁻¹ ^ l * α'_k ^ n * ρ ^ ((n : ℤ) - (l : ℤ)) := by
    rw [zpow_sub_nat_eq_inv_pow hnl, div_pow, div_eq_mul_inv, ← inv_pow, mul_inv, mul_pow,
      show α'_k ^ n * (α_k)⁻¹ ^ n * ((α_k)⁻¹ ^ (l - n) * ρ⁻¹ ^ (l - n)) =
        ((α_k)⁻¹ ^ n * (α_k)⁻¹ ^ (l - n)) * α'_k ^ n * ρ⁻¹ ^ (l - n) by ring,
      ← pow_add, Nat.add_sub_of_le hnl]
  rw [show γBar ^ l * (((α'_k / α_k) * y) ^ n * (α_k * ρ)⁻¹ ^ (l - n) *
        (l.choose n : ℝ)) / (l.factorial : ℝ) =
      γBar ^ l * (((α'_k / α_k) * y) ^ n * (α_k * ρ)⁻¹ ^ (l - n)) *
        ((l.choose n : ℝ) / (l.factorial : ℝ)) by ring,
    Nat.cast_succ, add_sub_cancel_right, Real.rpow_natCast, choose_div_factorial hnl, mul_pow]
  calc _ = (Real.exp (-y) * Real.exp (-(γBar * ((α'_k / α_k) * y + (α_k * ρ)⁻¹)))) *
          (((α'_k / α_k) ^ n * (α_k * ρ)⁻¹ ^ (l - n)) * γBar ^ l *
            (1 / (((l - n).factorial : ℝ) * (n.factorial : ℝ)))) * y ^ n := by ring
    _ = _ := by rw [hexp, hcoeff]; ring

private lemma integral_Ioi_double_sum_rpow_exp (m : ℕ) {α_k α'_k ρ γBar c y₀ : ℝ}
    (hc : 0 < c) (hy₀ : 0 ≤ y₀) :
    ∫ y in Ioi y₀, (∑ l ∈ Finset.range (m + 1), ∑ n ∈ Finset.range (l + 1),
      (Real.exp (-γBar / (α_k * ρ)) *
        ((α_k)⁻¹ ^ l * α'_k ^ n * ρ ^ ((n : ℤ) - (l : ℤ)) * γBar ^ l /
          (((l - n).factorial : ℝ) * (n.factorial : ℝ)))) *
        (y ^ (((n + 1 : ℕ) : ℝ) - 1) * Real.exp (-(c * y)))) =
    ∑ l ∈ Finset.range (m + 1), ∑ n ∈ Finset.range (l + 1),
      (Real.exp (-γBar / (α_k * ρ)) *
        ((α_k)⁻¹ ^ l * α'_k ^ n * ρ ^ ((n : ℤ) - (l : ℤ)) * γBar ^ l /
          (((l - n).factorial : ℝ) * (n.factorial : ℝ)))) *
        (c ^ (-((n + 1 : ℕ) : ℝ)) * Real.upperIncompleteGamma ((n + 1 : ℕ) : ℝ) (c * y₀)) := by
  have hint : ∀ l ∈ Finset.range (m + 1), ∀ n ∈ Finset.range (l + 1),
      IntegrableOn (fun y : ℝ ↦
        (Real.exp (-γBar / (α_k * ρ)) *
          ((α_k)⁻¹ ^ l * α'_k ^ n * ρ ^ ((n : ℤ) - (l : ℤ)) * γBar ^ l /
            (((l - n).factorial : ℝ) * (n.factorial : ℝ)))) *
          (y ^ (((n + 1 : ℕ) : ℝ) - 1) * Real.exp (-(c * y)))) (Ioi y₀) := fun l _ n _ ↦
    (Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos (by positivity) hc hy₀).const_mul _
  rw [integral_finsetSum _ (fun l hl ↦ integrable_finsetSum _ fun n hn ↦ hint l hl n hn)]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [integral_finsetSum _ (hint l hl)]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [integral_const_mul, Real.integral_Ioi_rpow_mul_exp_neg_mul ((n + 1 : ℕ) : ℝ) hc hy₀]

private lemma hasSum_pow_div_factorial (x : ℝ) :
    HasSum (fun n : ℕ ↦ x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp x

private lemma summable_pow_div_factorial_real (x : ℝ) :
    Summable (fun n : ℕ ↦ x ^ n / (n.factorial : ℝ)) :=
  NormedSpace.expSeries_div_summable x

private lemma hasSum_intervalIntegral_exp_series {g : ℝ → ℝ} (hg : Continuous g) (c : ℝ)
    {w M : ℝ} (hw : 0 ≤ w) (hM : 0 ≤ M) (hbound : ∀ s ∈ Ioc 0 w, |g s| ≤ M) :
    HasSum (fun l : ℕ ↦ ∫ s in (0 : ℝ)..w, g s * ((c * s) ^ l / (l.factorial : ℝ)))
      (∫ s in (0 : ℝ)..w, g s * Real.exp (c * s)) := by
  let bound : ℕ → ℝ → ℝ := fun l _ ↦ M * ((|c| * w) ^ l / (l.factorial : ℝ))
  refine intervalIntegral.hasSum_integral_of_dominated_convergence bound
    (fun l ↦ (hg.mul
      (((continuous_const.mul continuous_id).pow l).div_const _)).aestronglyMeasurable)
    (fun l ↦ ae_of_all _ fun s hs ↦ ?_)
    (ae_of_all _ fun s _ ↦ (summable_pow_div_factorial_real (|c| * w)).mul_left M)
    (intervalIntegrable_const (c := ∑' n : ℕ, M * ((|c| * w) ^ n / (n.factorial : ℝ))))
    (ae_of_all _ fun s _ ↦ (hasSum_pow_div_factorial (c * s)).mul_left (g s))
  rw [uIoc_of_le hw] at hs
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_mul, abs_of_nonneg hs.1.le,
    abs_of_pos (a := (l.factorial : ℝ)) (Nat.cast_pos.mpr (Nat.factorial_pos l))]
  exact mul_le_mul (hbound s hs)
    (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) hs.1.le)
        (mul_le_mul_of_nonneg_left hs.2 (abs_nonneg _)) l) (Nat.cast_nonneg _))
    (div_nonneg (pow_nonneg (mul_nonneg (abs_nonneg _) hs.1.le) l) (Nat.cast_nonneg _)) hM

private lemma intervalIntegral_comp_mul_left_eq {ε w : ℝ} (hε : ε ≠ 0) (f : ℝ → ℝ) :
    ∫ x in (0 : ℝ)..(ε * w), f x = ε * ∫ s in (0 : ℝ)..w, f (ε * s) := by
  have h := intervalIntegral.integral_comp_mul_left f hε (a := 0) (b := w)
  rw [mul_zero, smul_eq_mul] at h; rw [h, ← mul_assoc, mul_inv_cancel₀ hε, one_mul]

/-- Monomial upper bound `γ(n + 1, w) ≤ w ^ (n + 1) / (n + 1)` on the lower incomplete gamma
function at positive integer shape `n + 1` for `0 ≤ w`. -/
theorem lowerIncompleteGamma_nat_le_pow_div {n : ℕ} {w : ℝ} (hw : 0 ≤ w) :
    TauCeti.lowerIncompleteGamma ((n + 1 : ℕ) : ℝ) w ≤ w ^ (n + 1) / ((n + 1 : ℕ) : ℝ) := by
  have hp : (-1 : ℝ) < ((n + 1 : ℕ) : ℝ) - 1 := by
    rw [Nat.cast_succ, add_sub_cancel_right]; linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [TauCeti.lowerIncompleteGamma_eq_integral hw]
  have hmono : ∫ t in (0 : ℝ)..w, t ^ (((n + 1 : ℕ) : ℝ) - 1) * Real.exp (-t) ≤
      ∫ t in (0 : ℝ)..w, t ^ n := by
    refine intervalIntegral.integral_mono_on hw
      (TauCeti.intervalIntegrable_rpow_mul_exp_neg hp 0 w)
      (intervalIntegral.intervalIntegrable_pow n) fun t ht ↦ ?_
    rw [Nat.cast_succ, add_sub_cancel_right, Real.rpow_natCast]
    exact mul_le_of_le_one_right (pow_nonneg ht.1 n)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.1))
  rw [integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero] at hmono
  simpa only [Nat.cast_succ] using hmono

end Helpers

/-! ### 3. Complement Form of Cell-Edge Outage Probability -/

section Complement

/-- Cell-edge outage probability equals the probability of the complement event
`¬ (γ_{k,i} > γ̄_{k,i} ∧ γ_{k',i} > γ̄_{k',i})`. -/
theorem outageProbEdge_eq_measureReal_compl {N M L K : ℕ} (hK : 0 < K) (hN : 2 * K ≤ N)
    (α α' : Fin K → ℝ) (R_T : Matrix (Fin M) (Fin M) ℂ) (S : Matrix (Fin M) (Fin L) ℂ)
    (pc rNear rEdge : ℝ) (k : Fin K) (i : Fin L) :
    outageProbEdge N α α' R_T S pc rNear rEdge k i =
      (isacMeasure N M L K pc).real
        {ω | ¬ (targetSINR rNear < sinrNear α α' R_T S pc (channelMat ω.1) k i ∧
          targetSINR rEdge < sinrEdge α' R_T S pc (channelMat ω.1) k i)} := by
  open TauCeti.Probability in
  have _ := isProbabilityMeasure_gammaMeasure
    (by rw [antennaExcessSucc_def]; positivity : (0 : ℝ) < (antennaExcessSucc N K : ℝ)) zero_lt_one
  have _ := isProbabilityMeasure_expMeasure (r := (1 : ℝ)) zero_lt_one
  have hpair := hasLaw_nearGain_prod_edgeGain (N := N) (M := M) (L := L) hK hN pc k
  let S_succ : Set (ℝ × ℝ) :=
    {z | targetSINR rNear < (α k * pc * z.1) / (α' k * pc * z.2 + sigmaSq R_T S i) ∧
      targetSINR rEdge < (α' k * pc * z.2) / sigmaSq R_T S i}
  have hS_meas : MeasurableSet S_succ :=
    (measurableSet_lt measurable_const (measurable_sinrNear_pair _ _ _)).inter
      (measurableSet_lt measurable_const
        ((measurable_const.mul measurable_snd).div measurable_const))
  rw [outageProbEdge_def,
    show {ω : ISACSampleSpace N M L K |
        targetSINR rNear < sinrNear α α' R_T S pc (channelMat ω.1) k i ∧
          targetSINR rEdge < sinrEdge α' R_T S pc (channelMat ω.1) k i} =
      {ω | (fun z ↦ z ∈ S_succ) (nearGain (channelMat ω.1) k, edgeGain (channelMat ω.1) k)} by
      ext ω; simp [S_succ, sinrNear_def, sinrEdge_def],
    show {ω : ISACSampleSpace N M L K |
        ¬ (targetSINR rNear < sinrNear α α' R_T S pc (channelMat ω.1) k i ∧
          targetSINR rEdge < sinrEdge α' R_T S pc (channelMat ω.1) k i)} =
      {ω | (fun z ↦ z ∈ S_succᶜ) (nearGain (channelMat ω.1) k, edgeGain (channelMat ω.1) k)} by
      ext ω; simp [S_succ, sinrNear_def, sinrEdge_def],
    hpair.measureReal_eq (p := fun z ↦ z ∈ S_succ) hS_meas,
    hpair.measureReal_eq (p := fun z ↦ z ∈ S_succᶜ) hS_meas.compl,
    show {z : ℝ × ℝ | z ∈ S_succ} = S_succ from rfl,
    show {z : ℝ × ℝ | z ∈ S_succᶜ} = S_succᶜ from rfl, measureReal_compl hS_meas, probReal_univ]

/-- Disjunctive form of cell-edge outage probability:
`P_{k',i} = Pr(γ_{k,i} ≤ γ̄_{k,i} ∨ γ_{k',i} ≤ γ̄_{k',i})`. -/
theorem outageProbEdge_eq_measureReal_union_le {N M L K : ℕ} (hK : 0 < K) (hN : 2 * K ≤ N)
    (α α' : Fin K → ℝ) (R_T : Matrix (Fin M) (Fin M) ℂ) (S : Matrix (Fin M) (Fin L) ℂ)
    (pc rNear rEdge : ℝ) (k : Fin K) (i : Fin L) :
    outageProbEdge N α α' R_T S pc rNear rEdge k i =
      (isacMeasure N M L K pc).real
        {ω | sinrNear α α' R_T S pc (channelMat ω.1) k i ≤ targetSINR rNear ∨
          sinrEdge α' R_T S pc (channelMat ω.1) k i ≤ targetSINR rEdge} := by
  rw [outageProbEdge_eq_measureReal_compl hK hN]
  congr 1; ext ω; simp only [Set.mem_ofPred_eq, not_and_or, not_lt]

end Complement

/-! ### 4. Closed-Form Outage Probabilities for Near and Cell-Edge Users -/

section NearAndEdgeClosedForm

open TauCeti TauCeti.Probability

/-- Closed-form analytical expression for the near-user outage probability `P_{k,i}`:
`1 - exp(-γ̄ / (α_k ρ)) ∑_{l=0}^{N_K} ∑_{n=0}^{l} α_k^{-l} α_{k'}^n ρ^{n - l} γ̄^l /
  ((l - n)! (ε_k γ̄ + 1)^{n + 1})`. -/
def outageProbNearFormula (N K : ℕ) (α_k α'_k ρ γBar : ℝ) : ℝ :=
  1 - Real.exp (-γBar / (α_k * ρ)) *
    ∑ l ∈ Finset.range (antennaExcess N K + 1),
      ∑ n ∈ Finset.range (l + 1),
        ((α_k)⁻¹ ^ l * α'_k ^ n * ρ ^ ((n : ℤ) - (l : ℤ)) * γBar ^ l) /
          (((l - n).factorial : ℝ) * ((α'_k / α_k) * γBar + 1) ^ (n + 1))

/-- Definitional unfolding of `outageProbNearFormula`. -/
theorem outageProbNearFormula_def (N K : ℕ) (α_k α'_k ρ γBar : ℝ) :
    outageProbNearFormula N K α_k α'_k ρ γBar = 1 - Real.exp (-γBar / (α_k * ρ)) *
      ∑ l ∈ Finset.range (antennaExcess N K + 1), ∑ n ∈ Finset.range (l + 1),
        ((α_k)⁻¹ ^ l * α'_k ^ n * ρ ^ ((n : ℤ) - (l : ℤ)) * γBar ^ l) /
          (((l - n).factorial : ℝ) * ((α'_k / α_k) * γBar + 1) ^ (n + 1)) := by rfl

private lemma sinrNear_lt_iff_of_nonneg {α_k α'_k pc σSq x y γBar : ℝ}
    (hα : 0 < α_k) (hα' : 0 ≤ α'_k) (hpc : 0 < pc) (hσ : 0 < σSq) (hy : 0 ≤ y) :
    (α_k * pc * x) / (α'_k * pc * y + σSq) < γBar ↔
      x < γBar * ((α'_k / α_k) * y + (α_k * (pc / σSq))⁻¹) := by
  have hden : 0 < α'_k * pc * y + σSq := by positivity
  rw [div_lt_iff₀ hden, ← lt_div_iff₀' (mul_pos hα hpc),
    show γBar * (α'_k * pc * y + σSq) / (α_k * pc) =
      γBar * ((α'_k / α_k) * y + (α_k * (pc / σSq))⁻¹) by field_simp [hα.ne', hpc.ne', hσ.ne']]

private lemma sinrNear_gt_iff_of_nonneg {α_k α'_k pc σSq x y γBar : ℝ}
    (hα : 0 < α_k) (hα' : 0 ≤ α'_k) (hpc : 0 < pc) (hσ : 0 < σSq) (hy : 0 ≤ y) :
    γBar < (α_k * pc * x) / (α'_k * pc * y + σSq) ↔
      γBar * ((α'_k / α_k) * y + (α_k * (pc / σSq))⁻¹) < x := by
  have hden : 0 < α'_k * pc * y + σSq := by positivity
  rw [lt_div_iff₀ hden, ← div_lt_iff₀' (mul_pos hα hpc),
    show γBar * (α'_k * pc * y + σSq) / (α_k * pc) =
      γBar * ((α'_k / α_k) * y + (α_k * (pc / σSq))⁻¹) by field_simp [hα.ne', hpc.ne', hσ.ne']]

private lemma sinrEdge_gt_iff_of_pos {α'_k pc σSq y γBar' : ℝ}
    (hα' : 0 < α'_k) (hpc : 0 < pc) (hσ : 0 < σSq) :
    γBar' < (α'_k * pc * y) / σSq ↔ γBar' / (α'_k * (pc / σSq)) < y := by
  rw [lt_div_iff₀ hσ, div_lt_iff₀ (mul_pos hα' (div_pos hpc hσ))]
  constructor <;> intro h
  · exact lt_of_mul_lt_mul_right (h.trans_eq (by field_simp [hσ.ne'])) hσ.le
  · exact (mul_lt_mul_of_pos_right h hσ).trans_eq (by field_simp [hσ.ne'])

/-- Exact closed-form outage probability `P_{k,i}` of the `k`-th near user. -/
theorem outageProbNear_eq {N M L K : ℕ} (hK : 0 < K) (hN : 2 * K ≤ N) (α α' : Fin K → ℝ)
    (R_T : Matrix (Fin M) (Fin M) ℂ) (S : Matrix (Fin M) (Fin L) ℂ) (pc rNear : ℝ) (k : Fin K)
    (i : Fin L) (hα : 0 < α k) (hα' : 0 ≤ α' k) (hpc : 0 < pc) (hr : 0 ≤ rNear) :
    outageProbNear N α α' R_T S pc rNear k i =
      outageProbNearFormula N K (α k) (α' k) (effSNR R_T S pc i) (targetSINR rNear) := by
  let m := antennaExcess N K; let ρ := effSNR R_T S pc i; let γBar := targetSINR rNear
  let c := (α' k / α k) * γBar + 1; have hσ := sigmaSq_pos R_T S i
  have hρ : 0 < ρ := by dsimp only [ρ]; rw [effSNR_def]; exact div_pos hpc hσ
  have hγ := targetSINR_nonneg hr
  have hc : 0 < c := by linarith [mul_nonneg (div_nonneg hα' hα.le) hγ]
  have hm_succ : (antennaExcessSucc N K : ℝ) = ((m + 1 : ℕ) : ℝ) := by
    rw [antennaExcessSucc_eq_antennaExcess_add_one]
  have hshape : (0 : ℝ) < (antennaExcessSucc N K : ℝ) := by rw [antennaExcessSucc_def]; positivity
  let S_near : Set (ℝ × ℝ) :=
    {z | (α k * pc * z.1) / (α' k * pc * z.2 + sigmaSq R_T S i) < γBar}
  have hS_meas : MeasurableSet S_near :=
    measurableSet_lt (measurable_sinrNear_pair _ _ _) measurable_const
  rw [outageProbNear_def, show {ω : ISACSampleSpace N M L K |
      sinrNear α α' R_T S pc (channelMat ω.1) k i < targetSINR rNear} =
      {ω | (nearGain (channelMat ω.1) k, edgeGain (channelMat ω.1) k) ∈ S_near} by
      ext ω; simp [S_near, γBar, sinrNear_def],
    measureReal_joint_eq_integral_Ioi hK hN pc k hS_meas,
    show ∫ y in Ioi (0 : ℝ), Real.exp (-y) *
        (gammaMeasure (antennaExcessSucc N K : ℝ) 1).real ((fun x ↦ (x, y)) ⁻¹' S_near) =
      ∫ y in Ioi (0 : ℝ), (Real.exp (-y) -
        ∑ l ∈ Finset.range (m + 1), ∑ n ∈ Finset.range (l + 1),
          (Real.exp (-γBar / (α k * ρ)) *
            ((α k)⁻¹ ^ l * (α' k) ^ n * ρ ^ ((n : ℤ) - (l : ℤ)) * γBar ^ l /
              (((l - n).factorial : ℝ) * (n.factorial : ℝ)))) *
            (y ^ (((n + 1 : ℕ) : ℝ) - 1) * Real.exp (-(c * y)))) by
      refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
      rw [show (fun x ↦ (x, y)) ⁻¹' S_near = Iio (γBar * ((α' k / α k) * y + (α k * ρ)⁻¹)) by
            ext x; simp only [mem_preimage, Set.mem_ofPred_eq, mem_Iio, S_near, ρ, effSNR_def]
            exact sinrNear_lt_iff_of_nonneg hα hα' hpc hσ hy.le,
        measureReal_Iio_gammaMeasure hshape zero_lt_one, one_mul, hm_succ,
        regularizedGamma_natCast (n := m + 1) (Nat.succ_ne_zero m) (by positivity),
        mul_sub, mul_one, exp_neg_mul_rpow_sum_eq_double_sum m (α k) (α' k) ρ γBar y],
    integral_sub (integrableOn_exp_neg_Ioi 0)
      (integrable_finsetSum _ fun l _ ↦ integrable_finsetSum _ fun n _ ↦
        (Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos (by positivity) hc le_rfl).const_mul _),
    integral_exp_neg_Ioi_zero, integral_Ioi_double_sum_rpow_exp m hc le_rfl,
    outageProbNearFormula_def, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hs : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  rw [mul_zero, Real.upperIncompleteGamma_zero_right hs, Real.rpow_neg hc.le,
    Real.rpow_natCast, Nat.cast_succ, Real.Gamma_nat_eq_factorial]
  have hfn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  dsimp [m, ρ, γBar, c]; field_simp [hfn]

/-- Orthogonally multiplexed specialization of the near-user outage probability when
`α' k = 0`. -/
theorem outageProbNear_of_alphaEdge_eq_zero {N M L K : ℕ} (hK : 0 < K) (hN : 2 * K ≤ N)
    (α α' : Fin K → ℝ) (R_T : Matrix (Fin M) (Fin M) ℂ) (S : Matrix (Fin M) (Fin L) ℂ)
    (pc rNear : ℝ) (k : Fin K) (i : Fin L) (hα : 0 < α k) (hα' : α' k = 0) (hpc : 0 < pc)
    (hr : 0 ≤ rNear) :
    outageProbNear N α α' R_T S pc rNear k i =
      TauCeti.regularizedGamma (antennaExcessSucc N K : ℝ)
        (targetSINR rNear / (α k * effSNR R_T S pc i)) := by
  rw [outageProbNear_eq hK hN α α' R_T S pc rNear k i hα (by rw [hα']) hpc hr,
    outageProbNearFormula_def, hα']
  let m := antennaExcess N K; let ρ := effSNR R_T S pc i; let γBar := targetSINR rNear
  have hρ : 0 < ρ := by dsimp only [ρ]; rw [effSNR_def]; exact div_pos hpc (sigmaSq_pos R_T S i)
  have hx : 0 ≤ γBar / (α k * ρ) := div_nonneg (targetSINR_nonneg hr) (mul_nonneg hα.le hρ.le)
  rw [show (antennaExcessSucc N K : ℝ) = ((m + 1 : ℕ) : ℝ) by
        rw [antennaExcessSucc_eq_antennaExcess_add_one],
    TauCeti.regularizedGamma_natCast (n := m + 1) (Nat.succ_ne_zero m) hx,
    show -γBar / (α k * ρ) = -(γBar / (α k * ρ)) by ring]
  congr 2; refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.sum_eq_single 0]
  · simp only [pow_zero, mul_one, CharP.cast_eq_zero, zero_sub, zpow_neg, zpow_natCast,
      Nat.sub_zero, zero_div, zero_mul, zero_add, one_pow, div_pow, mul_pow, inv_pow]
    dsimp only [ρ, γBar]; ring
  · intro n _ hn; simp [zero_pow hn]
  · intro h0; exact (h0 (Finset.mem_range.mpr (Nat.succ_pos l))).elim

/-- Orthogonally multiplexed specialization of the cell-edge outage probability: when
`α' k = 0` and `0 ≤ rEdge`, the cell-edge SINR vanishes identically and `P_{k',i} = 1`. -/
theorem outageProbEdge_of_alphaEdge_eq_zero {N M L K : ℕ} (α α' : Fin K → ℝ)
    (R_T : Matrix (Fin M) (Fin M) ℂ) (S : Matrix (Fin M) (Fin L) ℂ)
    (pc rNear rEdge : ℝ) (k : Fin K) (i : Fin L) (hα' : α' k = 0) (hr' : 0 ≤ rEdge) :
    outageProbEdge N α α' R_T S pc rNear rEdge k i = 1 := by
  have hγ' : ¬ targetSINR rEdge < 0 := (targetSINR_nonneg hr').not_gt
  rw [outageProbEdge_def, show {ω : ISACSampleSpace N M L K |
      targetSINR rNear < sinrNear α α' R_T S pc (channelMat ω.1) k i ∧
        targetSINR rEdge < sinrEdge α' R_T S pc (channelMat ω.1) k i} = ∅ by
    ext ω; simp [sinrEdge_def, hα', hγ'], measureReal_empty, sub_zero]

/-- Orthogonally multiplexed specialization of the group outage probability when `α' k = 0`. -/
theorem outageProbGroup_of_alphaEdge_eq_zero {N M L K : ℕ} (hK : 0 < K) (hN : 2 * K ≤ N)
    (α α' : Fin K → ℝ) (R_T : Matrix (Fin M) (Fin M) ℂ) (S : Matrix (Fin M) (Fin L) ℂ)
    (pc rGroup : ℝ) (k : Fin K) (i : Fin L) (hα : 0 < α k) (hα' : α' k = 0) (hpc : 0 < pc)
    (hr : 0 ≤ rGroup) :
    outageProbGroup N α α' R_T S pc rGroup k i =
      TauCeti.regularizedGamma (antennaExcessSucc N K : ℝ)
        (targetSINR rGroup / (α k * effSNR R_T S pc i)) := by
  rw [show outageProbGroup N α α' R_T S pc rGroup k i = outageProbNear N α α' R_T S pc rGroup k i
      by rw [outageProbGroup_def, outageProbNear_def]; congr 1; ext ω
         simp only [Set.mem_ofPred_eq, sinrGroup_def, sinrNear_def, hα', zero_mul, add_zero,
           zero_add]
         have hσ := sigmaSq_pos R_T S i
         rw [show (α k * nearGain (channelMat ω.1) k) / (pc⁻¹ * sigmaSq R_T S i) =
           (α k * pc * nearGain (channelMat ω.1) k) / sigmaSq R_T S i by
           field_simp [hpc.ne', hσ.ne']],
    outageProbNear_of_alphaEdge_eq_zero hK hN α α' R_T S pc rGroup k i hα hα' hpc hr]

/-- Closed-form analytical expression for the cell-edge outage probability `P_{k',i}`:
`1 - ∑_{l=0}^{N_K} ∑_{n=0}^{l} (γ̄^l α_{k'}^n ρ^{n - l} Γ(n + 1, γ̄' (ε_k γ̄ + 1) / (α_{k'} ρ))) /
  (α_k^l e^{γ̄ / (α_k ρ)} (l - n)! n! (ε_k γ̄ + 1)^{n + 1})`. -/
def outageProbEdgeFormula (N K : ℕ) (α_k α'_k ρ γBar γBar' : ℝ) : ℝ :=
  1 - ∑ l ∈ Finset.range (antennaExcess N K + 1),
    ∑ n ∈ Finset.range (l + 1),
      (γBar ^ l * α'_k ^ n * ρ ^ ((n : ℤ) - (l : ℤ)) *
        Real.upperIncompleteGamma ((n + 1 : ℕ) : ℝ)
          (γBar' * ((α'_k / α_k) * γBar + 1) / (α'_k * ρ))) /
        (α_k ^ l * Real.exp (γBar / (α_k * ρ)) *
          ((l - n).factorial : ℝ) * (n.factorial : ℝ) * ((α'_k / α_k) * γBar + 1) ^ (n + 1))

/-- Definitional unfolding of `outageProbEdgeFormula`. -/
theorem outageProbEdgeFormula_def (N K : ℕ) (α_k α'_k ρ γBar γBar' : ℝ) :
    outageProbEdgeFormula N K α_k α'_k ρ γBar γBar' =
      1 - ∑ l ∈ Finset.range (antennaExcess N K + 1), ∑ n ∈ Finset.range (l + 1),
        (γBar ^ l * α'_k ^ n * ρ ^ ((n : ℤ) - (l : ℤ)) *
          Real.upperIncompleteGamma ((n + 1 : ℕ) : ℝ)
            (γBar' * ((α'_k / α_k) * γBar + 1) / (α'_k * ρ))) /
          (α_k ^ l * Real.exp (γBar / (α_k * ρ)) * ((l - n).factorial : ℝ) *
            (n.factorial : ℝ) * ((α'_k / α_k) * γBar + 1) ^ (n + 1)) := by rfl

/-- Exact closed-form outage probability `P_{k',i}` of the `k`-th cell-edge user. -/
theorem outageProbEdge_eq {N M L K : ℕ} (hK : 0 < K) (hN : 2 * K ≤ N) (α α' : Fin K → ℝ)
    (R_T : Matrix (Fin M) (Fin M) ℂ) (S : Matrix (Fin M) (Fin L) ℂ) (pc rNear rEdge : ℝ)
    (k : Fin K) (i : Fin L) (hα : 0 < α k) (hα' : 0 < α' k) (hpc : 0 < pc) (hr : 0 ≤ rNear)
    (hr' : 0 ≤ rEdge) :
    outageProbEdge N α α' R_T S pc rNear rEdge k i =
      outageProbEdgeFormula N K (α k) (α' k) (effSNR R_T S pc i)
        (targetSINR rNear) (targetSINR rEdge) := by
  let m := antennaExcess N K; let ρ := effSNR R_T S pc i
  let γBar := targetSINR rNear; let γBar' := targetSINR rEdge
  let c := (α' k / α k) * γBar + 1; let y₀ := γBar' / (α' k * ρ)
  have hσ := sigmaSq_pos R_T S i
  have hρ : 0 < ρ := by dsimp only [ρ]; rw [effSNR_def]; exact div_pos hpc hσ
  have hγ := targetSINR_nonneg hr
  have hc : 0 < c := by linarith [mul_nonneg (div_nonneg hα'.le hα.le) hγ]
  have hy₀ : 0 ≤ y₀ := div_nonneg (targetSINR_nonneg hr') (mul_nonneg hα'.le hρ.le)
  have hm_succ : (antennaExcessSucc N K : ℝ) = ((m + 1 : ℕ) : ℝ) := by
    rw [antennaExcessSucc_eq_antennaExcess_add_one]
  have hshape : (0 : ℝ) < (antennaExcessSucc N K : ℝ) := by rw [antennaExcessSucc_def]; positivity
  let S_succ : Set (ℝ × ℝ) :=
    {z | γBar < (α k * pc * z.1) / (α' k * pc * z.2 + sigmaSq R_T S i) ∧
      γBar' < (α' k * pc * z.2) / sigmaSq R_T S i}
  have hS_meas : MeasurableSet S_succ :=
    (measurableSet_lt measurable_const (measurable_sinrNear_pair _ _ _)).inter
      (measurableSet_lt measurable_const
        ((measurable_const.mul measurable_snd).div measurable_const))
  rw [outageProbEdge_def, show {ω : ISACSampleSpace N M L K |
      targetSINR rNear < sinrNear α α' R_T S pc (channelMat ω.1) k i ∧
        targetSINR rEdge < sinrEdge α' R_T S pc (channelMat ω.1) k i} =
      {ω | (nearGain (channelMat ω.1) k, edgeGain (channelMat ω.1) k) ∈ S_succ} by
      ext ω; simp [S_succ, γBar, γBar', sinrNear_def, sinrEdge_def],
    measureReal_joint_eq_integral_Ioi hK hN pc k hS_meas]
  let g : ℝ → ℝ := fun y ↦
    ∑ l ∈ Finset.range (m + 1), ∑ n ∈ Finset.range (l + 1),
      (Real.exp (-γBar / (α k * ρ)) *
        ((α k)⁻¹ ^ l * (α' k) ^ n * ρ ^ ((n : ℤ) - (l : ℤ)) * γBar ^ l /
          (((l - n).factorial : ℝ) * (n.factorial : ℝ)))) *
        (y ^ (((n + 1 : ℕ) : ℝ) - 1) * Real.exp (-(c * y)))
  have hcongr : ∫ y in Ioi (0 : ℝ), Real.exp (-y) *
        (gammaMeasure (antennaExcessSucc N K : ℝ) 1).real ((fun x ↦ (x, y)) ⁻¹' S_succ) =
      ∫ y in Ioi (0 : ℝ), (Ioi y₀).indicator g y := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
    have hedge_iff : γBar' < (α' k * pc * y) / sigmaSq R_T S i ↔ y₀ < y := by
      dsimp only [y₀, ρ]; rw [effSNR_def]; exact sinrEdge_gt_iff_of_pos hα' hpc hσ
    by_cases hy_gt : y₀ < y
    · rw [indicator_of_mem (mem_Ioi.mpr hy_gt)]
      have _ : IsProbabilityMeasure (gammaMeasure (antennaExcessSucc N K : ℝ) 1) :=
        isProbabilityMeasure_gammaMeasure hshape zero_lt_one
      rw [show (fun x ↦ (x, y)) ⁻¹' S_succ = Ioi (γBar * ((α' k / α k) * y + (α k * ρ)⁻¹)) by
            ext x; simp only [mem_preimage, Set.mem_ofPred_eq, mem_Ioi, S_succ, hedge_iff.mpr hy_gt,
              and_true, ρ, effSNR_def]
            exact sinrNear_gt_iff_of_nonneg hα hα'.le hpc hσ hy.le,
        ← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ,
        measureReal_Iic_gammaMeasure hshape zero_lt_one, one_mul, hm_succ,
        regularizedGamma_natCast (n := m + 1) (Nat.succ_ne_zero m) (by positivity),
        sub_sub_cancel (1 : ℝ), exp_neg_mul_rpow_sum_eq_double_sum m (α k) (α' k) ρ γBar y]
    · rw [indicator_of_notMem (mem_Ioi.not.mpr hy_gt),
        show (fun x ↦ (x, y)) ⁻¹' S_succ = ∅ by
          ext x; simp only [mem_preimage, Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, S_succ]
          exact fun h ↦ hy_gt (hedge_iff.mp h.2), measureReal_empty, mul_zero]
  rw [hcongr, setIntegral_indicator measurableSet_Ioi,
    inter_eq_self_of_subset_right (Ioi_subset_Ioi hy₀),
    integral_Ioi_double_sum_rpow_exp m hc hy₀, outageProbEdgeFormula_def]
  congr 1; refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  rw [show c * y₀ = γBar' * ((α' k / α k) * γBar + 1) / (α' k * ρ) by dsimp only [c, y₀]; ring,
    Real.rpow_neg hc.le, Real.rpow_natCast,
    show Real.exp (-γBar / (α k * ρ)) = (Real.exp (γBar / (α k * ρ)))⁻¹ by
      rw [← Real.exp_neg]; congr 1; ring, inv_pow]
  have hαl : (α k) ^ l ≠ 0 := pow_ne_zero l hα.ne'
  have hexp_ne : Real.exp (γBar / (α k * ρ)) ≠ 0 := (Real.exp_pos _).ne'
  have hfln : ((l - n).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (l - n))
  have hfn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hcn : c ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) hc.ne'
  dsimp [m, ρ, γBar, γBar', c]; field_simp [hαl, hexp_ne, hfln, hfn, hcn]

end NearAndEdgeClosedForm

/-! ### 5. Moschopoulos Series and Truncation Error Bound for Group Outage Probability -/

section GroupSeries

open TauCeti TauCeti.Probability

/-- `l`-th term of the Moschopoulos series for the group outage probability `P_{g,k,i}`:
`((1 - ε_k)^l ε_k^{N_K + 1} γ(l + N_K + 2, γ̄_g / (α_{k'} ρ))) / (l! N_K! (l + N_K + 1))`. -/
def outageProbGroupSeriesTerm (N K : ℕ) (α_k α'_k ρ γBar_g : ℝ) (l : ℕ) : ℝ :=
  ((1 - α'_k / α_k) ^ l * (α'_k / α_k) ^ (antennaExcess N K + 1) *
    TauCeti.lowerIncompleteGamma ((l + antennaExcess N K + 2 : ℕ) : ℝ)
      (γBar_g / (α'_k * ρ))) /
    ((l.factorial : ℝ) * ((antennaExcess N K).factorial : ℝ) *
      ((l + antennaExcess N K + 1 : ℕ) : ℝ))

/-- Definitional unfolding of `outageProbGroupSeriesTerm`. -/
theorem outageProbGroupSeriesTerm_def (N K : ℕ) (α_k α'_k ρ γBar_g : ℝ) (l : ℕ) :
    outageProbGroupSeriesTerm N K α_k α'_k ρ γBar_g l =
      ((1 - α'_k / α_k) ^ l * (α'_k / α_k) ^ (antennaExcess N K + 1) *
        TauCeti.lowerIncompleteGamma ((l + antennaExcess N K + 2 : ℕ) : ℝ)
          (γBar_g / (α'_k * ρ))) /
        ((l.factorial : ℝ) * ((antennaExcess N K).factorial : ℝ) *
          ((l + antennaExcess N K + 1 : ℕ) : ℝ)) := by rfl

/-- `T`-th partial sum approximation of `P_{g,k,i}` summing `l = 0, …, T`. -/
def outageProbGroupApprox (N K : ℕ) (α_k α'_k ρ γBar_g : ℝ) (T : ℕ) : ℝ :=
  ∑ l ∈ Finset.range (T + 1), outageProbGroupSeriesTerm N K α_k α'_k ρ γBar_g l

/-- Definitional unfolding of `outageProbGroupApprox`. -/
theorem outageProbGroupApprox_def (N K : ℕ) (α_k α'_k ρ γBar_g : ℝ) (T : ℕ) :
    outageProbGroupApprox N K α_k α'_k ρ γBar_g T =
      ∑ l ∈ Finset.range (T + 1), outageProbGroupSeriesTerm N K α_k α'_k ρ γBar_g l := by rfl

/-- Explicit upper bound on the remainder after summing `l = 0, …, T` of the Moschopoulos series. -/
def outageProbGroupTailBound (N K : ℕ) (α_k α'_k ρ γBar_g : ℝ) (T : ℕ) : ℝ :=
  ((α'_k / α_k) ^ (antennaExcess N K + 1) *
    (γBar_g / (α'_k * ρ)) ^ (antennaExcess N K + 2) *
    (|1 - α'_k / α_k| * (γBar_g / (α'_k * ρ))) ^ (T + 1) *
    Real.exp (|1 - α'_k / α_k| * (γBar_g / (α'_k * ρ)))) /
    (((T + 1).factorial : ℝ) * ((antennaExcess N K).factorial : ℝ) *
      ((T + antennaExcess N K + 2 : ℕ) : ℝ) * ((T + antennaExcess N K + 3 : ℕ) : ℝ))

/-- Definitional unfolding of `outageProbGroupTailBound`. -/
theorem outageProbGroupTailBound_def (N K : ℕ) (α_k α'_k ρ γBar_g : ℝ) (T : ℕ) :
    outageProbGroupTailBound N K α_k α'_k ρ γBar_g T =
      ((α'_k / α_k) ^ (antennaExcess N K + 1) * (γBar_g / (α'_k * ρ)) ^ (antennaExcess N K + 2) *
        (|1 - α'_k / α_k| * (γBar_g / (α'_k * ρ))) ^ (T + 1) *
        Real.exp (|1 - α'_k / α_k| * (γBar_g / (α'_k * ρ)))) /
        (((T + 1).factorial : ℝ) * ((antennaExcess N K).factorial : ℝ) *
          ((T + antennaExcess N K + 2 : ℕ) : ℝ) * ((T + antennaExcess N K + 3 : ℕ) : ℝ)) := by rfl

private lemma outageProbGroup_eq_integral {N M L K : ℕ} (hK : 0 < K) (hN : 2 * K ≤ N)
    (α α' : Fin K → ℝ) (R_T : Matrix (Fin M) (Fin M) ℂ) (S : Matrix (Fin M) (Fin L) ℂ)
    (pc rGroup : ℝ) (k : Fin K) (i : Fin L) (hα : 0 < α k) (hα' : 0 < α' k) (hpc : 0 < pc)
    (hr : 0 ≤ rGroup) :
    outageProbGroup N α α' R_T S pc rGroup k i =
      ∫ x in (0 : ℝ)..(targetSINR rGroup / (α k * effSNR R_T S pc i)),
        (x ^ antennaExcess N K * Real.exp (-x) / ((antennaExcess N K).factorial : ℝ)) *
          (1 - Real.exp (-(targetSINR rGroup / effSNR R_T S pc i - α k * x) / α' k)) := by
  let m := antennaExcess N K; let ρ := effSNR R_T S pc i
  let γBar_g := targetSINR rGroup; let z := γBar_g / ρ
  have hσ := sigmaSq_pos R_T S i
  have hρ : 0 < ρ := by dsimp only [ρ]; rw [effSNR_def]; exact div_pos hpc hσ
  have hzα : 0 ≤ z / α k := div_nonneg (div_nonneg (targetSINR_nonneg hr) hρ.le) hα.le
  have hm_succ : (antennaExcessSucc N K : ℝ) = ((m + 1 : ℕ) : ℝ) := by
    rw [antennaExcessSucc_eq_antennaExcess_add_one]
  let μX := gammaMeasure (antennaExcessSucc N K : ℝ) 1; let μY := expMeasure (1 : ℝ)
  have hshape : (0 : ℝ) < (antennaExcessSucc N K : ℝ) := by rw [antennaExcessSucc_def]; positivity
  have _ := isProbabilityMeasure_gammaMeasure hshape zero_lt_one
  have _ := isProbabilityMeasure_expMeasure (r := (1 : ℝ)) zero_lt_one
  have hpair := hasLaw_nearGain_prod_edgeGain (N := N) (M := M) (L := L) hK hN pc k
  let S_grp : Set (ℝ × ℝ) :=
    {q | (α k * q.1 + α' k * q.2) / (pc⁻¹ * sigmaSq R_T S i) < γBar_g}
  have hS_meas : MeasurableSet S_grp := measurableSet_lt
    (((measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd)).div
      measurable_const) measurable_const
  rw [outageProbGroup_def, show {ω : ISACSampleSpace N M L K |
      sinrGroup α α' R_T S pc (channelMat ω.1) k i < targetSINR rGroup} =
      {ω | (nearGain (channelMat ω.1) k, edgeGain (channelMat ω.1) k) ∈ S_grp} by
      ext ω; simp [S_grp, γBar_g, sinrGroup_def],
    hpair.measureReal_eq (p := fun q ↦ q ∈ S_grp) hS_meas,
    show {q : ℝ × ℝ | q ∈ S_grp} = S_grp from rfl,
    measureReal_prod_eq_integral μX μY hS_meas,
    integral_gammaMeasure_eq_integral_Ioi hshape zero_lt_one,
    show ∫ x in Ioi (0 : ℝ),
        ((1 : ℝ) ^ (antennaExcessSucc N K : ℝ) / Real.Gamma (antennaExcessSucc N K : ℝ) *
          x ^ ((antennaExcessSucc N K : ℝ) - 1) * Real.exp (-(1 * x))) •
          μY.real ((fun y ↦ (x, y)) ⁻¹' S_grp) =
      ∫ x in Ioi (0 : ℝ), (Ioc 0 (z / α k)).indicator (fun x ↦
        (x ^ m * Real.exp (-x) / (m.factorial : ℝ)) * (1 - Real.exp (-(z - α k * x) / α' k))) x by
      refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
      have hslice : (fun y ↦ (x, y)) ⁻¹' S_grp = Iio ((z - α k * x) / α' k) := by
        ext y; simp only [mem_preimage, Set.mem_ofPred_eq, mem_Iio, S_grp, z, ρ, effSNR_def]
        rw [div_lt_iff₀ (mul_pos (inv_pos.mpr hpc) hσ), lt_div_iff₀' hα',
          show γBar_g * (pc⁻¹ * sigmaSq R_T S i) = γBar_g / (pc / sigmaSq R_T S i) by
            field_simp [hpc.ne', hσ.ne']]
        constructor <;> intro h <;> linarith
      by_cases hx_le : x ≤ z / α k
      · rw [indicator_of_mem (show x ∈ Ioc 0 (z / α k) from ⟨hx, hx_le⟩), hm_succ, Real.one_rpow,
          Nat.cast_succ, Real.Gamma_nat_eq_factorial, add_sub_cancel_right, Real.rpow_natCast,
          one_mul, one_div, hslice, measureReal_Iio_expMeasure_one,
          ite_eq_left (div_nonneg (sub_nonneg.mpr ((le_div_iff₀' hα).mp hx_le)) hα'.le),
          smul_eq_mul, ← neg_div]; ring
      · push Not at hx_le
        rw [indicator_of_notMem (fun (h : x ∈ Ioc 0 (z / α k)) ↦ hx_le.not_ge h.2), hslice,
          measureReal_Iio_expMeasure_one,
          ite_eq_right (not_le.mpr (div_neg_of_neg_of_pos
            (sub_neg.mpr ((div_lt_iff₀' hα).mp hx_le)) hα')), smul_eq_mul, mul_zero],
    setIntegral_indicator measurableSet_Ioc,
    inter_eq_self_of_subset_right Ioc_subset_Ioi_self, ← intervalIntegral.integral_of_le hzα]
  congr 1; dsimp only [z, ρ]; rw [div_div, mul_comm (α k)]

private lemma hasSum_moschopoulos_core {m : ℕ} {α_k α'_k w : ℝ} (hα : 0 < α_k) (hα' : 0 < α'_k)
    (hw : 0 ≤ w) {φ : ℝ → ℝ} (hφ : Continuous φ) (hφ_bound : ∀ s ∈ Ioc 0 w, |φ s| ≤ 1) :
    HasSum (fun l : ℕ ↦
        ((1 - α'_k / α_k) ^ l * (α'_k / α_k) ^ (m + 1) *
          ∫ s in (0 : ℝ)..w, s ^ (l + m) * φ s) /
          ((l.factorial : ℝ) * (m.factorial : ℝ)))
      (∫ x in (0 : ℝ)..((α'_k / α_k) * w),
        (x ^ m / (m.factorial : ℝ)) *
          (φ ((α_k / α'_k) * x) * Real.exp ((1 - α'_k / α_k) * ((α_k / α'_k) * x)))) := by
  let ε := α'_k / α_k; have hε : 0 < ε := div_pos hα' hα
  let g : ℝ → ℝ := fun s ↦ ε ^ (m + 1) * s ^ m * φ s / (m.factorial : ℝ)
  let M : ℝ := ε ^ (m + 1) * w ^ m / (m.factorial : ℝ)
  have hg : Continuous g := ((continuous_const.mul (continuous_pow m)).mul hφ).div_const _
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hbound : ∀ s ∈ Ioc 0 w, |g s| ≤ M := fun s hs ↦ by
    dsimp only [g, M]
    rw [abs_div, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hε.le _),
      abs_of_nonneg (pow_nonneg hs.1.le m),
      abs_of_pos (a := (m.factorial : ℝ)) (Nat.cast_pos.mpr (Nat.factorial_pos m)),
      mul_assoc (ε ^ (m + 1))]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_right (pow_nonneg hs.1.le m) (hφ_bound s hs)).trans
        (pow_le_pow_left₀ hs.1.le hs.2 m)) (pow_nonneg hε.le (m + 1))) (Nat.cast_nonneg _)
  have hsum_F := hasSum_intervalIntegral_exp_series hg (1 - ε) hw hM hbound
  have hF_eq : ∀ l : ℕ, ∫ s in (0 : ℝ)..w, g s * (((1 - ε) * s) ^ l / (l.factorial : ℝ)) =
      ((1 - ε) ^ l * ε ^ (m + 1) * ∫ s in (0 : ℝ)..w, s ^ (l + m) * φ s) /
        ((l.factorial : ℝ) * (m.factorial : ℝ)) := fun l ↦ by
    rw [show ∫ s in (0 : ℝ)..w, g s * (((1 - ε) * s) ^ l / (l.factorial : ℝ)) =
        ((1 - ε) ^ l * ε ^ (m + 1) / ((l.factorial : ℝ) * (m.factorial : ℝ))) *
          ∫ s in (0 : ℝ)..w, s ^ (l + m) * φ s by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      dsimp only [g]; rw [mul_pow, pow_add]; ring]; ring
  rw [show ∫ s in (0 : ℝ)..w, g s * Real.exp ((1 - ε) * s) =
      ∫ x in (0 : ℝ)..(ε * w), (x ^ m / (m.factorial : ℝ)) *
        (φ ((α_k / α'_k) * x) * Real.exp ((1 - ε) * ((α_k / α'_k) * x))) by
    rw [intervalIntegral_comp_mul_left_eq hε.ne', ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    have hs_eq : (α_k / α'_k) * (ε * s) = s := by
      dsimp only [ε]; field_simp [hα.ne', hα'.ne']
    dsimp only [g]; rw [hs_eq, mul_pow, pow_succ]; ring] at hsum_F
  exact (funext hF_eq) ▸ hsum_F

/-- Exact Moschopoulos series convergence for the group outage probability `P_{g,k,i}`. -/
theorem hasSum_outageProbGroup {N M L K : ℕ} (hK : 0 < K) (hN : 2 * K ≤ N) (α α' : Fin K → ℝ)
    (R_T : Matrix (Fin M) (Fin M) ℂ) (S : Matrix (Fin M) (Fin L) ℂ) (pc rGroup : ℝ) (k : Fin K)
    (i : Fin L) (hα : 0 < α k) (hα' : 0 < α' k) (hpc : 0 < pc) (hr : 0 ≤ rGroup) :
    HasSum (outageProbGroupSeriesTerm N K (α k) (α' k) (effSNR R_T S pc i) (targetSINR rGroup))
      (outageProbGroup N α α' R_T S pc rGroup k i) := by
  let m := antennaExcess N K; let ρ := effSNR R_T S pc i
  let γBar_g := targetSINR rGroup; let w := γBar_g / (α' k * ρ)
  have hρ : 0 < ρ := by dsimp only [ρ]; rw [effSNR_def]; exact div_pos hpc (sigmaSq_pos R_T S i)
  have hw : 0 ≤ w := div_nonneg (targetSINR_nonneg hr) (mul_nonneg hα'.le hρ.le)
  have hpart1 := hasSum_moschopoulos_core (m := m) hα hα' hw (φ := fun s ↦ Real.exp (-s))
    (by fun_prop) fun s hs ↦ by
      rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs.1.le)
  have hpart2 := hasSum_moschopoulos_core (m := m) hα hα' hw (φ := fun _ ↦ Real.exp (-w))
    continuous_const fun _ _ ↦ by
      rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw)
  have hsub := hpart1.sub hpart2
  rw [show (∫ x in (0 : ℝ)..((α' k / α k) * w), (x ^ m / (m.factorial : ℝ)) *
        (Real.exp (-((α k / α' k) * x)) * Real.exp ((1 - α' k / α k) * ((α k / α' k) * x)))) -
      (∫ x in (0 : ℝ)..((α' k / α k) * w), (x ^ m / (m.factorial : ℝ)) *
        (Real.exp (-w) * Real.exp ((1 - α' k / α k) * ((α k / α' k) * x)))) =
      outageProbGroup N α α' R_T S pc rGroup k i by
    rw [show (α' k / α k) * w = γBar_g / (α k * ρ) by
          dsimp only [w]; field_simp [hα.ne', hα'.ne', hρ.ne'],
      outageProbGroup_eq_integral hK hN α α' R_T S pc rGroup k i hα hα' hpc hr,
      ← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have he1 : Real.exp (-((α k / α' k) * x)) *
        Real.exp ((1 - α' k / α k) * ((α k / α' k) * x)) = Real.exp (-x) := by
      rw [← Real.exp_add]; congr 1; field_simp [hα.ne', hα'.ne']; ring
    have he2 : Real.exp (-w) * Real.exp ((1 - α' k / α k) * ((α k / α' k) * x)) =
        Real.exp (-x) * Real.exp (-(γBar_g / ρ - α k * x) / α' k) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1
      dsimp only [w]; field_simp [hα.ne', hα'.ne', hρ.ne']; ring
    rw [he1, he2]; ring] at hsub
  have hterm_eq : (fun l : ℕ ↦
      ((1 - α' k / α k) ^ l * (α' k / α k) ^ (m + 1) *
        ∫ s in (0 : ℝ)..w, s ^ (l + m) * Real.exp (-s)) /
        ((l.factorial : ℝ) * (m.factorial : ℝ)) -
      ((1 - α' k / α k) ^ l * (α' k / α k) ^ (m + 1) *
        ∫ s in (0 : ℝ)..w, s ^ (l + m) * Real.exp (-w)) /
        ((l.factorial : ℝ) * (m.factorial : ℝ))) =
      outageProbGroupSeriesTerm N K (α k) (α' k) ρ γBar_g := by
    ext l; rw [outageProbGroupSeriesTerm_def]
    have hs_pos : (0 : ℝ) < ((l + m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos (l + m))
    have hrec := TauCeti.lowerIncompleteGamma_add_one hs_pos hw
    rw [show ((l + m + 1 : ℕ) : ℝ) + 1 = ((l + m + 2 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast] at hrec
    have hden : ((l + m + 1 : ℕ) : ℝ) ≠ 0 := hs_pos.ne'
    have hfl : (l.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
    have hfm : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    rw [show ∫ s in (0 : ℝ)..w, s ^ (l + m) * Real.exp (-s) =
          TauCeti.lowerIncompleteGamma ((l + m + 1 : ℕ) : ℝ) w by
        rw [TauCeti.lowerIncompleteGamma_eq_integral hw]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        rw [Nat.cast_succ, add_sub_cancel_right, Real.rpow_natCast],
      show ∫ s in (0 : ℝ)..w, s ^ (l + m) * Real.exp (-w) =
          Real.exp (-w) * (w ^ (l + m + 1) / ((l + m + 1 : ℕ) : ℝ)) by
        simp_rw [mul_comm _ (Real.exp (-w))]
        rw [intervalIntegral.integral_const_mul, integral_pow,
          zero_pow (Nat.succ_ne_zero (l + m)), sub_zero, Nat.cast_succ]]
    dsimp only [m, ρ, γBar_g, w]; rw [hrec]; field_simp [hden, hfl, hfm]; ring
  exact hterm_eq ▸ hsub

/-- Convergence of the `T`-term Moschopoulos partial sum `outageProbGroupApprox` to
`outageProbGroup` as `T → ∞`. -/
theorem tendsto_outageProbGroupApprox_atTop {N M L K : ℕ} (hK : 0 < K) (hN : 2 * K ≤ N)
    (α α' : Fin K → ℝ) (R_T : Matrix (Fin M) (Fin M) ℂ) (S : Matrix (Fin M) (Fin L) ℂ)
    (pc rGroup : ℝ) (k : Fin K) (i : Fin L) (hα : 0 < α k) (hα' : 0 < α' k) (hpc : 0 < pc)
    (hr : 0 ≤ rGroup) :
    Tendsto
      (outageProbGroupApprox N K (α k) (α' k) (effSNR R_T S pc i) (targetSINR rGroup))
      atTop (𝓝 (outageProbGroup N α α' R_T S pc rGroup k i)) :=
  (hasSum_outageProbGroup hK hN α α' R_T S pc rGroup k i hα hα' hpc hr).tendsto_sum_nat.comp
    (tendsto_add_atTop_nat 1)

/-- Truncation error bound for the `T`-term Moschopoulos approximation of `P_{g,k,i}`. -/
theorem abs_outageProbGroup_sub_approx_le {N M L K : ℕ} (hK : 0 < K) (hN : 2 * K ≤ N)
    (α α' : Fin K → ℝ) (R_T : Matrix (Fin M) (Fin M) ℂ) (S : Matrix (Fin M) (Fin L) ℂ)
    (pc rGroup : ℝ) (k : Fin K) (i : Fin L) (hα : 0 < α k) (hα' : 0 < α' k) (hpc : 0 < pc)
    (hr : 0 ≤ rGroup) (T : ℕ) :
    |outageProbGroup N α α' R_T S pc rGroup k i -
        outageProbGroupApprox N K (α k) (α' k) (effSNR R_T S pc i) (targetSINR rGroup) T| ≤
      outageProbGroupTailBound N K (α k) (α' k) (effSNR R_T S pc i) (targetSINR rGroup) T := by
  let m := antennaExcess N K; let ρ := effSNR R_T S pc i; let γBar_g := targetSINR rGroup
  let ε := α' k / α k; let w := γBar_g / (α' k * ρ); let x := |1 - ε| * w
  have hρ : 0 < ρ := by dsimp only [ρ]; rw [effSNR_def]; exact div_pos hpc (sigmaSq_pos R_T S i)
  have hε : 0 < ε := div_pos hα' hα
  have hw : 0 ≤ w := div_nonneg (targetSINR_nonneg hr) (mul_nonneg hα'.le hρ.le)
  have hx : 0 ≤ x := mul_nonneg (abs_nonneg _) hw
  have htail_sum := (hasSum_nat_add_iff' (T + 1)).mpr
    (hasSum_outageProbGroup hK hN α α' R_T S pc rGroup k i hα hα' hpc hr)
  rw [← outageProbGroupApprox_def] at htail_sum
  let C : ℝ := (ε ^ (m + 1) * w ^ (m + 2) * x ^ (T + 1)) /
    (((T + 1).factorial : ℝ) * (m.factorial : ℝ) *
      ((T + m + 2 : ℕ) : ℝ) * ((T + m + 3 : ℕ) : ℝ))
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hterm_le : ∀ j : ℕ,
      |outageProbGroupSeriesTerm N K (α k) (α' k) ρ γBar_g (j + (T + 1))| ≤
        C * (x ^ j / (j.factorial : ℝ)) := fun j ↦ by
    rw [outageProbGroupSeriesTerm_def]
    have hgamma_nn := TauCeti.lowerIncompleteGamma_nonneg
      (((j + (T + 1)) + m + 2 : ℕ) : ℝ) w
    have hgamma_le : TauCeti.lowerIncompleteGamma
        (((j + (T + 1)) + m + 2 : ℕ) : ℝ) w ≤
        w ^ ((j + (T + 1)) + m + 2) / (((j + (T + 1)) + m + 2 : ℕ) : ℝ) := by
      simpa only [Nat.add_assoc] using
        lowerIncompleteGamma_nat_le_pow_div (n := (j + (T + 1)) + m + 1) hw
    have hden_pos : 0 < ((j + (T + 1)).factorial : ℝ) * (m.factorial : ℝ) *
        (((j + (T + 1)) + m + 1 : ℕ) : ℝ) := by positivity
    rw [abs_div, abs_mul, abs_mul, abs_pow, abs_of_nonneg (pow_nonneg hε.le _),
      abs_of_nonneg hgamma_nn, abs_of_pos hden_pos]
    have hfac : ((T + 1).factorial : ℝ) * (j.factorial : ℝ) ≤
        ((j + (T + 1)).factorial : ℝ) := by
      have hc := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left (T + 1) j)
      rw [Nat.add_sub_cancel] at hc
      have hle := Nat.le_mul_of_pos_left ((T + 1).factorial * j.factorial)
        (Nat.choose_pos (Nat.le_add_left (T + 1) j))
      rw [← mul_assoc, hc] at hle; exact_mod_cast hle
    have hlin1 : ((T + m + 2 : ℕ) : ℝ) ≤ (((j + (T + 1)) + m + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : T + m + 2 ≤ (j + (T + 1)) + m + 1)
    have hlin2 : ((T + m + 3 : ℕ) : ℝ) ≤ (((j + (T + 1)) + m + 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : T + m + 3 ≤ (j + (T + 1)) + m + 2)
    have hm_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    have hden_le : (((T + 1).factorial : ℝ) * (m.factorial : ℝ) *
        ((T + m + 2 : ℕ) : ℝ) * ((T + m + 3 : ℕ) : ℝ)) * (j.factorial : ℝ) ≤
        (((j + (T + 1)).factorial : ℝ) * (m.factorial : ℝ) *
          (((j + (T + 1)) + m + 1 : ℕ) : ℝ)) * (((j + (T + 1)) + m + 2 : ℕ) : ℝ) := by
      calc _ = (((T + 1).factorial : ℝ) * (j.factorial : ℝ)) * (m.factorial : ℝ) *
              ((T + m + 2 : ℕ) : ℝ) * ((T + m + 3 : ℕ) : ℝ) := by ring
        _ ≤ _ := by gcongr
    have hnum_le : |1 - ε| ^ (j + (T + 1)) * ε ^ (m + 1) *
        TauCeti.lowerIncompleteGamma (((j + (T + 1)) + m + 2 : ℕ) : ℝ) w ≤
        |1 - ε| ^ (j + (T + 1)) * ε ^ (m + 1) *
          (w ^ ((j + (T + 1)) + m + 2) / (((j + (T + 1)) + m + 2 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left hgamma_le (by positivity)
    have hnum_eq : |1 - ε| ^ (j + (T + 1)) * ε ^ (m + 1) * w ^ ((j + (T + 1)) + m + 2) =
        (ε ^ (m + 1) * w ^ (m + 2) * x ^ (T + 1)) * x ^ j := by
      dsimp only [x]; rw [mul_pow, mul_pow, pow_add, pow_add, pow_add]; ring
    calc _ ≤ (|1 - ε| ^ (j + (T + 1)) * ε ^ (m + 1) * w ^ ((j + (T + 1)) + m + 2)) /
            ((((j + (T + 1)).factorial : ℝ) * (m.factorial : ℝ) *
              (((j + (T + 1)) + m + 1 : ℕ) : ℝ)) * (((j + (T + 1)) + m + 2 : ℕ) : ℝ)) :=
          (div_le_div_of_nonneg_right hnum_le hden_pos.le).trans_eq (by ring)
      _ ≤ (|1 - ε| ^ (j + (T + 1)) * ε ^ (m + 1) * w ^ ((j + (T + 1)) + m + 2)) /
            ((((T + 1).factorial : ℝ) * (m.factorial : ℝ) *
              ((T + m + 2 : ℕ) : ℝ) * ((T + m + 3 : ℕ) : ℝ)) * (j.factorial : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
      _ = C * (x ^ j / (j.factorial : ℝ)) := by rw [hnum_eq]; dsimp only [C]; ring
  have hbound_sum := (hasSum_pow_div_factorial x).mul_left C
  have hnorm_le : ‖outageProbGroup N α α' R_T S pc rGroup k i -
      outageProbGroupApprox N K (α k) (α' k) ρ γBar_g T‖ ≤ C * Real.exp x := by
    rw [← htail_sum.tsum_eq, ← hbound_sum.tsum_eq]
    exact (norm_tsum_le_tsum_norm htail_sum.summable.norm).trans
      (htail_sum.summable.norm.tsum_le_tsum (fun j ↦ by
        simpa only [Real.norm_eq_abs] using hterm_le j) hbound_sum.summable)
  rw [Real.norm_eq_abs] at hnorm_le
  refine hnorm_le.trans_eq ?_
  rw [outageProbGroupTailBound_def]; dsimp only [C, ε, w, x, m, ρ, γBar_g]; ring

/-- Nonnegativity of the Moschopoulos truncation remainder when `α' k ≤ α k`. -/
theorem outageProbGroup_sub_approx_nonneg {N M L K : ℕ} (hK : 0 < K) (hN : 2 * K ≤ N)
    (α α' : Fin K → ℝ) (R_T : Matrix (Fin M) (Fin M) ℂ) (S : Matrix (Fin M) (Fin L) ℂ)
    (pc rGroup : ℝ) (k : Fin K) (i : Fin L) (hα : 0 < α k) (hα' : 0 < α' k)
    (hα_le : α' k ≤ α k) (hpc : 0 < pc) (hr : 0 ≤ rGroup) (T : ℕ) :
    0 ≤ outageProbGroup N α α' R_T S pc rGroup k i -
      outageProbGroupApprox N K (α k) (α' k) (effSNR R_T S pc i) (targetSINR rGroup) T := by
  have htail_sum := (hasSum_nat_add_iff' (T + 1)).mpr
    (hasSum_outageProbGroup hK hN α α' R_T S pc rGroup k i hα hα' hpc hr)
  rw [← outageProbGroupApprox_def] at htail_sum; rw [← htail_sum.tsum_eq]
  refine tsum_nonneg fun j ↦ ?_; rw [outageProbGroupSeriesTerm_def]
  have h1 : 0 ≤ 1 - α' k / α k := sub_nonneg.mpr ((div_le_one hα).mpr hα_le)
  have h2 : 0 ≤ α' k / α k := div_nonneg hα'.le hα.le
  have h3 := TauCeti.lowerIncompleteGamma_nonneg
    (((j + (T + 1)) + antennaExcess N K + 2 : ℕ) : ℝ)
    (targetSINR rGroup / (α' k * effSNR R_T S pc i))
  positivity

/-- Explicit truncation error bound for `P_{g,k,i}` under standard NOMA power ordering
`α' k ≤ α k`. -/
theorem outageProbGroup_sub_approx_le {N M L K : ℕ} (hK : 0 < K) (hN : 2 * K ≤ N)
    (α α' : Fin K → ℝ) (R_T : Matrix (Fin M) (Fin M) ℂ) (S : Matrix (Fin M) (Fin L) ℂ)
    (pc rGroup : ℝ) (k : Fin K) (i : Fin L) (hα : 0 < α k) (hα' : 0 < α' k)
    (hα_le : α' k ≤ α k) (hpc : 0 < pc) (hr : 0 ≤ rGroup) (T : ℕ) :
    outageProbGroup N α α' R_T S pc rGroup k i -
      outageProbGroupApprox N K (α k) (α' k) (effSNR R_T S pc i) (targetSINR rGroup) T ≤
      ((α' k / α k) ^ (antennaExcess N K + 1) *
        (targetSINR rGroup / (α' k * effSNR R_T S pc i)) ^ (antennaExcess N K + 2) *
        ((1 - α' k / α k) * (targetSINR rGroup / (α' k * effSNR R_T S pc i))) ^ (T + 1) *
        Real.exp ((1 - α' k / α k) * (targetSINR rGroup / (α' k * effSNR R_T S pc i)))) /
        (((T + 1).factorial : ℝ) * ((antennaExcess N K).factorial : ℝ) *
          ((T + antennaExcess N K + 2 : ℕ) : ℝ) * ((T + antennaExcess N K + 3 : ℕ) : ℝ)) := by
  have hnn := outageProbGroup_sub_approx_nonneg hK hN α α' R_T S pc rGroup k i hα hα' hα_le hpc hr T
  have habs := abs_outageProbGroup_sub_approx_le hK hN α α' R_T S pc rGroup k i hα hα' hpc hr T
  rwa [abs_of_nonneg hnn, outageProbGroupTailBound_def,
    abs_of_nonneg (sub_nonneg.mpr ((div_le_one hα).mpr hα_le))] at habs

/-- The Moschopoulos truncation error bound decays to `0` as `T → ∞`. -/
theorem tendsto_outageProbGroupTailBound_atTop (N K : ℕ) {α_k α'_k ρ γBar_g : ℝ}
    (hα : 0 < α_k) (hα' : 0 < α'_k) (hρ : 0 < ρ) (hγ : 0 ≤ γBar_g) :
    Tendsto (outageProbGroupTailBound N K α_k α'_k ρ γBar_g) atTop (𝓝 0) := by
  let ε := α'_k / α_k; let w := γBar_g / (α'_k * ρ); let x := |1 - ε| * w
  let m := antennaExcess N K
  let K₀ := (ε ^ (m + 1) * w ^ (m + 2) * Real.exp x) / (m.factorial : ℝ)
  have hw : 0 ≤ w := div_nonneg hγ (mul_nonneg hα'.le hρ.le)
  have hx : 0 ≤ x := mul_nonneg (abs_nonneg _) hw
  have hK₀ : 0 ≤ K₀ := by dsimp only [K₀]; positivity
  have hpow_tend : Tendsto (fun T : ℕ ↦ x ^ (T + 1) / ((T + 1).factorial : ℝ)) atTop (𝓝 0) :=
    (FloorSemiring.tendsto_pow_div_factorial_atTop x).comp (tendsto_add_atTop_nat 1)
  refine squeeze_zero (fun T ↦ by rw [outageProbGroupTailBound_def]; positivity) (fun T ↦ ?_)
    (by simpa only [mul_zero] using hpow_tend.const_mul K₀)
  rw [outageProbGroupTailBound_def]
  have h1 : (1 : ℝ) ≤ ((T + m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ T + m + 2)
  have h2 : (1 : ℝ) ≤ ((T + m + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ T + m + 3)
  have hquad : (1 : ℝ) ≤ ((T + m + 2 : ℕ) : ℝ) * ((T + m + 3 : ℕ) : ℝ) := by nlinarith
  have hnum_nn : 0 ≤ ε ^ (m + 1) * w ^ (m + 2) * x ^ (T + 1) * Real.exp x := by positivity
  have hfac_pos : 0 < ((T + 1).factorial : ℝ) * (m.factorial : ℝ) := by positivity
  calc (ε ^ (m + 1) * w ^ (m + 2) * x ^ (T + 1) * Real.exp x) /
        (((T + 1).factorial : ℝ) * (m.factorial : ℝ) *
          ((T + m + 2 : ℕ) : ℝ) * ((T + m + 3 : ℕ) : ℝ))
      = (ε ^ (m + 1) * w ^ (m + 2) * x ^ (T + 1) * Real.exp x) /
          ((((T + 1).factorial : ℝ) * (m.factorial : ℝ)) *
            (((T + m + 2 : ℕ) : ℝ) * ((T + m + 3 : ℕ) : ℝ))) := by ring
    _ ≤ (ε ^ (m + 1) * w ^ (m + 2) * x ^ (T + 1) * Real.exp x) /
          ((((T + 1).factorial : ℝ) * (m.factorial : ℝ)) * 1) :=
        div_le_div_of_nonneg_left hnum_nn (by positivity)
          (mul_le_mul_of_nonneg_left hquad hfac_pos.le)
    _ = K₀ * (x ^ (T + 1) / ((T + 1).factorial : ℝ)) := by dsimp only [K₀]; ring

end GroupSeries

end Papers.arxiv_2201_01422
