module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gustavo O. de Carvalho, Fábio P. Machado,
   "The coverage ratio of the frog model on complete graphs", arXiv:2210.04968v1,
   https://arxiv.org/abs/2210.04968. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Probability.BranchingProcess.Extinction
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2210_04968.AuxProcess
public import Papers.arxiv_2210_04968.EquivalenceAndChernoff
public import Papers.arxiv_2210_04968.LukasiewiczHitting
public import Papers.arxiv_2210_04968.SupercriticalCoupling

import Papers.arxiv_2210_04968.Subcritical
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Independence.InfinitePi

/-!
# Supercritical Chernoff Window and Branching-Process Sandwich (`p > 1 / 2`)

This module formalizes Section 3.2(a), the first conditional bound of Section 3.2(b), and the
branching-process sandwich of Section 3.2(c) of de Carvalho and
Machado (`arXiv:2210.04968v1`), proving under standard Lean axioms:

- $\lim_{n \to \infty} P(R \in [k_-(p, n), k_+(p, n)]) = 0$,
- $P(V_\infty \le k_-(p, n) \mid R < k_-(p, n)) = 1$ for $k_-(p, n) > 1$, $p < 1$ (and limit $1$),
- $\lim_{n \to \infty} P(V'_{⌊k_+(p, n)⌋} \le c_{\mathrm{lin}}(p) n) = 0$,
- $\lim_{n \to \infty} P(R < k_-(p, n)) = \frac{1 - p}{p}$.

## Main declarations

- `Papers.arxiv_2210_04968.supercritYTwoProb`,
  `Papers.arxiv_2210_04968.measureReal_coupledThreshY_sum_le_exp`,
  `Papers.arxiv_2210_04968.measureReal_auxPotActive_le_exp`,
  `Papers.arxiv_2210_04968.tendsto_auxExtinctionTime_mem_Icc_zero`:
  Section 3.2(a) Chernoff window bound $\lim_{n \to \infty} P(R \in [k_-, k_+]) = 0$.
- `Papers.arxiv_2210_04968.cond_auxVisitedInfty_le_kMinus_eq_one`,
  `Papers.arxiv_2210_04968.tendsto_cond_auxVisitedInfty_le_kMinus`,
  `Papers.arxiv_2210_04968.tendsto_auxPotVisited_floor_kPlus_le_zero`:
  Section 3.2(b) lower conditional bound given $R < k_-$ and .
- `Papers.arxiv_2210_04968.tendsto_auxExtinctionTime_lt_kMinus`:
  Section 3.2(c) branching sandwich $\lim_{n \to \infty} P(R < k_-) = \frac{1 - p}{p}$.

## Source correspondence

- `CovRatio-Out10.tex`:
  - Section 3.2 ( items (a), (b), (c) and ,
    , ): `tendsto_auxExtinctionTime_mem_Icc_zero`,
    `cond_auxVisitedInfty_le_kMinus_eq_one`, `tendsto_cond_auxVisitedInfty_le_kMinus`,
    `tendsto_auxPotVisited_floor_kPlus_le_zero`, `tendsto_auxExtinctionTime_lt_kMinus`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory SimpleGraph Set
open scoped ENNReal Topology

namespace Papers.arxiv_2210_04968

/-! ### 1. Binomial Chernoff bound on $Y$ and extinction window $R \in [k_-, k_+]$ -/

section ChernoffAndWindow

/-- Upper-linear-threshold binary weight $p_Y = \frac{2p}{1 + 2p} \in [0, 1]$ for `Y_j = 2`. -/
def supercritYTwoProb (p : unitInterval) : unitInterval :=
  ⟨2 * (p : ℝ) / (1 + 2 * (p : ℝ)), by
    have hp0 : 0 ≤ (p : ℝ) := p.2.1
    have hden : 0 < 1 + 2 * (p : ℝ) := by linarith
    refine ⟨div_nonneg (by linarith) hden.le, (div_le_one hden).mpr (by linarith)⟩⟩

theorem supercritYTwoProb_coe (p : unitInterval) :
    (supercritYTwoProb p : ℝ) = 2 * (p : ℝ) / (1 + 2 * (p : ℝ)) := rfl

theorem mul_one_sub_supercritKPlusCoeff (p : unitInterval) :
    (p : ℝ) * (1 - supercritKPlusCoeff p) = (supercritYTwoProb p : ℝ) := by
  have hden : 1 + 2 * (p : ℝ) ≠ 0 := by linarith [p.2.1]
  rw [supercritKPlusCoeff_def, supercritYTwoProb_coe]
  field_simp [hden]
  ring

private lemma bernoulli_indicator_hasLaw {p : unitInterval} (hp : 1 / 2 < (p : ℝ)) (k : ℕ) :
    HasLaw (fun U : ℕ → ℝ ↦
        ∑ j ∈ Finset.range k,
          if coupledThreshX p (supercritKPlusCoeff p) U j = 2 then 1 else 0)
      Bin(k, supercritYTwoProb p) unitSeqMeasure := by
  have hcoo := supercritKPlusCoeff_mem_Ioo hp
  let q := supercritYTwoProb p
  let μY : Measure ℕ :=
    binaryOffspringMeasure (1 - (p : ℝ)) ((p : ℝ) * supercritKPlusCoeff p)
      ((p : ℝ) * (1 - supercritKPlusCoeff p))
  have _ := isProbabilityMeasure_binaryOffspringMeasure (sub_nonneg.mpr p.2.2)
    (mul_nonneg p.2.1 hcoo.1.le) (mul_nonneg p.2.1 (sub_nonneg.mpr hcoo.2.le)) (by ring)
  have hlaw_seq := hasLaw_coupledThreshSeq p hcoo.1.le hcoo.2.le
  let f : (ℕ → ℕ) → ℕ := fun η ↦ ∑ j : Fin k, if η j.1 = 2 then 1 else 0
  have hind : iIndepFun (fun (j : Fin k) (η : ℕ → ℕ) ↦ if η j.1 = 2 then 1 else 0)
      (Measure.infinitePi fun _ : ℕ ↦ μY) := by
    have hbase : iIndepFun (fun (j : Fin k) (η : ℕ → ℕ) ↦ η j.1)
        (Measure.infinitePi fun _ : ℕ ↦ μY) :=
      (iIndepFun_infinitePi (P := fun _ : ℕ ↦ μY) (X := fun _ x ↦ x)
        (fun _ ↦ measurable_id)).precomp Fin.val_injective
    exact hbase.comp (fun _ x ↦ if x = 2 then 1 else 0) fun _ ↦ measurable_of_countable _
  have hmarg : ∀ j : Fin k,
      HasLaw (fun η : ℕ → ℕ ↦ if η j.1 = 2 then 1 else 0) Ber((1 : ℕ), 0, q)
        (Measure.infinitePi fun _ : ℕ ↦ μY) := fun j ↦ by
    have hj := (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μY) j.1).hasLaw
    let ind : ℕ → ℕ := fun x ↦ if x = 2 then 1 else 0
    have hind_meas : Measurable ind := measurable_of_countable _
    refine ⟨hind_meas.comp_aemeasurable hj.aemeasurable, ?_⟩
    rw [show (fun η : ℕ → ℕ ↦ if η j.1 = 2 then 1 else 0) = ind ∘ (fun η ↦ η j.1) from rfl,
      ← AEMeasurable.map_map_of_aemeasurable hind_meas.aemeasurable hj.aemeasurable, hj.map_eq]
    refine Measure.ext_of_singleton fun b ↦ ?_
    rw [Measure.map_apply hind_meas (measurableSet_singleton b), bernoulliMeasure_def]
    have hq_val : (q : ℝ) = (p : ℝ) * (1 - supercritKPlusCoeff p) :=
      (mul_one_sub_supercritKPlusCoeff p).symm
    have hq_coe : (unitInterval.toNNReal q : ℝ≥0∞) =
        ENNReal.ofReal ((p : ℝ) * (1 - supercritKPlusCoeff p)) := by
      rw [← hq_val, ENNReal.ofReal_eq_coe_nnreal q.2.1]; rfl
    have hsym_coe : (unitInterval.toNNReal (unitInterval.symm q) : ℝ≥0∞) =
        ENNReal.ofReal (1 - (p : ℝ) * (1 - supercritKPlusCoeff p)) := by
      have h0 : 0 ≤ 1 - (q : ℝ) := sub_nonneg.mpr q.2.2
      rw [← hq_val, ENNReal.ofReal_eq_coe_nnreal h0]; rfl
    have hprob2 : μY {2} = ENNReal.ofReal ((p : ℝ) * (1 - supercritKPlusCoeff p)) := by
      simp [μY, binaryOffspringMeasure_apply]
    have hprob2c :
        μY ({2} : Set ℕ)ᶜ = ENNReal.ofReal (1 - (p : ℝ) * (1 - supercritKPlusCoeff p)) := by
      rw [prob_compl_eq_one_sub (measurableSet_singleton 2), hprob2,
        ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (mul_nonneg p.2.1 (sub_nonneg.mpr hcoo.2.le))]
    rcases eq_or_ne b 0 with rfl | hb0
    · have hpre : ind ⁻¹' {0} = ({2} : Set ℕ)ᶜ := by ext x; simp [ind]
      simp [hpre, hprob2c, hsym_coe]
    · rcases eq_or_ne b 1 with rfl | hb1
      · have hpre : ind ⁻¹' {1} = {2} := by ext x; simp [ind]
        simp [hpre, hprob2, hq_coe]
      · have hpre : ind ⁻¹' {b} = ∅ := by
          ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
            iff_false, ind]
          split_ifs <;> omega
        simp [hpre, hb0.symm, hb1.symm]
  have hsum_pi : HasLaw f Bin(k, q) (Measure.infinitePi fun _ : ℕ ↦ μY) := by
    have hsum : HasLaw (fun η : ℕ → ℕ ↦ ∑ j : Fin k, if η j.1 = 2 then 1 else 0)
        Bin(Fintype.card (Fin k), q) (Measure.infinitePi fun _ : ℕ ↦ μY) :=
      _root_.TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hind hmarg
    simpa only [Fintype.card_fin] using hsum
  have hcomp :
      (fun U : ℕ → ℝ ↦
        ∑ j ∈ Finset.range k,
          if coupledThreshX p (supercritKPlusCoeff p) U j = 2 then 1 else 0) =
        f ∘ (fun (U : ℕ → ℝ) (j : ℕ) ↦ coupledThreshX p (supercritKPlusCoeff p) U j) := by
    funext U
    simp only [Function.comp_apply, f]
    exact (Fin.sum_univ_eq_sum_range
      (fun j ↦ if coupledThreshX p (supercritKPlusCoeff p) U j = 2 then 1 else 0) k).symm
  rw [hcomp]
  exact hsum_pi.comp hlaw_seq

/-- Binomial Chernoff lower-tail bound on the threshold count
$\sum_{j < k} \mathbf{1}_{Y_j = 2} \le (k + a_k) / 2$:
probability at most $\exp(-k (1 + 2p) \mathrm{gap}(p)^2 / (4p))$. -/
theorem measureReal_coupledThreshY_sum_le_exp {p : unitInterval} (hp : 1 / 2 < (p : ℝ)) (k : ℕ) :
    unitSeqMeasure.real {U : ℕ → ℝ |
        (∑ j ∈ Finset.range k,
          if coupledThreshX p (supercritKPlusCoeff p) U j = 2 then 1 else 0 : ℝ) ≤
          ((k : ℝ) + supercritSlope p * (k : ℝ)) / 2} ≤
      Real.exp (-(k : ℝ) * (1 + 2 * (p : ℝ)) * supercritGap p ^ 2 / (4 * (p : ℝ))) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hlaw := bernoulli_indicator_hasLaw hp k
    have ht_pos : 0 < (k : ℝ) * supercritGap p :=
      mul_pos (Nat.cast_pos.mpr hk) (supercritGap_pos hp)
    have hmean_sub : (supercritYTwoProb p : ℝ) * (k : ℝ) - (k : ℝ) * supercritGap p =
        ((k : ℝ) + supercritSlope p * (k : ℝ)) / 2 := by
      have hden : 1 + 2 * (p : ℝ) ≠ 0 := by linarith [p.2.1]
      rw [supercritYTwoProb_coe, supercritGap_def, supercritSlope_def]
      field_simp [hden]
      ring
    have hexp_eq :
        -((k : ℝ) * supercritGap p) ^ 2 / (2 * ((supercritYTwoProb p : ℝ) * (k : ℝ))) =
          -(k : ℝ) * (1 + 2 * (p : ℝ)) * supercritGap p ^ 2 / (4 * (p : ℝ)) := by
      have hp0 : (p : ℝ) ≠ 0 := by linarith
      have hk0 : (k : ℝ) ≠ 0 := by positivity
      have hden : 1 + 2 * (p : ℝ) ≠ 0 := by linarith [p.2.1]
      rw [supercritYTwoProb_coe]
      field_simp [hp0, hk0, hden]
      ring
    have hch := binomial_chernoff_lower_tail hlaw ht_pos
    have hset : {U : ℕ → ℝ |
        (∑ j ∈ Finset.range k,
          if coupledThreshX p (supercritKPlusCoeff p) U j = 2 then 1 else 0 : ℝ) ≤
          ((k : ℝ) + supercritSlope p * (k : ℝ)) / 2} =
        {U : ℕ → ℝ |
          ((∑ j ∈ Finset.range k,
            if coupledThreshX p (supercritKPlusCoeff p) U j = 2 then 1 else 0 : ℕ) : ℝ) ≤
            (supercritYTwoProb p : ℝ) * (k : ℝ) - (k : ℝ) * supercritGap p} := by
      ext U
      simp only [Set.mem_ofPred_eq, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
        hmean_sub]
    rw [hset, ← hexp_eq]
    exact hch

/-- Pointwise comparison between the active-walk sum $\sum_{j<k} (X_j - 1)$ and the binary
discovery count $\sum_{j<k} \mathbf{1}_{Y_j = 2}$ when $Y_j \le X_j$ for all $j < k$. -/
private lemma thresh_two_sum_le_of_le {n : ℕ} {p : unitInterval} {U : ℕ → ℝ} {k : ℕ}
    (hle : ∀ j < k, coupledThreshX p (supercritKPlusCoeff p) U j ≤ coupledX n p U j) :
    (2 : ℤ) * (∑ j ∈ Finset.range k,
        if coupledThreshX p (supercritKPlusCoeff p) U j = 2 then 1 else 0 : ℕ) ≤
      ∑ j ∈ Finset.range k, (coupledX n p U j : ℤ) := by
  push_cast [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  have h1 := hle j (Finset.mem_range.mp hj)
  split_ifs with h2 <;> omega

/-- Chernoff tail bound on `{1 + parentWalk (coupledX n p U) k ≤ a_k + 1}` whenever
`k ≤ supercritKPlus p n` (`1 ≤ n`, `1 / 2 < p`). -/
theorem measureReal_coupled_potActive_le_exp {n : ℕ} (hn : 1 ≤ n) {p : unitInterval}
    (hp : 1 / 2 < (p : ℝ)) {k : ℕ} (hk : (k : ℝ) ≤ supercritKPlus p n) :
    unitSeqMeasure.real {U : ℕ → ℝ |
        ((1 : ℤ) + parentWalk (coupledX n p U) k : ℝ) ≤ supercritSlope p * (k : ℝ) + 1} ≤
      Real.exp (-(k : ℝ) * (1 + 2 * (p : ℝ)) * supercritGap p ^ 2 / (4 * (p : ℝ))) := by
  have hsub : {U : ℕ → ℝ |
        ((1 : ℤ) + parentWalk (coupledX n p U) k : ℝ) ≤ supercritSlope p * (k : ℝ) + 1} ⊆
      {U : ℕ → ℝ |
        (∑ j ∈ Finset.range k,
          if coupledThreshX p (supercritKPlusCoeff p) U j = 2 then 1 else 0 : ℝ) ≤
          ((k : ℝ) + supercritSlope p * (k : ℝ)) / 2} := by
    intro U hU
    simp only [Set.mem_ofPred_eq] at hU ⊢
    have hle : ∀ j < k, coupledThreshX p (supercritKPlusCoeff p) U j ≤ coupledX n p U j := by
      intro j hj
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      have hdiv : supercritKPlus p n / (n : ℝ) = supercritKPlusCoeff p := by
        rw [supercritKPlus_def]; field_simp [hn0]
      have hj_le : (j : ℝ) ≤ supercritKPlus p n := (Nat.cast_le.mpr hj.le).trans hk
      simpa only [hdiv] using coupledThreshX_le_coupledX_of_nat_le (n := n) p U hj_le
    have h2sum :
        (2 : ℝ) * (∑ j ∈ Finset.range k,
            if coupledThreshX p (supercritKPlusCoeff p) U j = 2 then 1 else 0 : ℝ) ≤
          ∑ j ∈ Finset.range k, (coupledX n p U j : ℝ) := by
      have hz := thresh_two_sum_le_of_le hle
      exact_mod_cast hz
    have hwalk : ((1 : ℤ) + parentWalk (coupledX n p U) k : ℝ) =
        1 + (∑ j ∈ Finset.range k, (coupledX n p U j : ℝ)) - (k : ℝ) := by
      rw [parentWalk_apply]
      push_cast [Finset.sum_sub_distrib]
      simp [Finset.sum_const, nsmul_eq_mul]
      ring
    linarith
  exact (measureReal_mono hsub).trans (measureReal_coupledThreshY_sum_le_exp hp k)

/-- Exponential-decay bound at `n⁻²`: for `k ≥ supercritKMinus p n`, the Chernoff exponent is at
most `-2 * Real.log n`. -/
theorem exp_supercrit_le_inv_sq {p : unitInterval} (hp : 1 / 2 < (p : ℝ)) {n k : ℕ}
    (hk : supercritKMinus p n ≤ (k : ℝ)) :
    Real.exp (-(k : ℝ) * (1 + 2 * (p : ℝ)) * supercritGap p ^ 2 / (4 * (p : ℝ))) ≤
      Real.exp (-2 * Real.log (n : ℝ)) := by
  have hp0 : 0 < (p : ℝ) := by linarith
  have h1p : 0 < 1 + 2 * (p : ℝ) := by linarith
  have hgap_ne : supercritGap p ≠ 0 := (supercritGap_pos hp).ne'
  refine Real.exp_le_exp.mpr ?_
  have hmul :
      supercritKMinus p n * (1 + 2 * (p : ℝ)) * supercritGap p ^ 2 / (4 * (p : ℝ)) ≤
        (k : ℝ) * (1 + 2 * (p : ℝ)) * supercritGap p ^ 2 / (4 * (p : ℝ)) := by
    gcongr
  have hid :
      supercritKMinus p n * (1 + 2 * (p : ℝ)) * supercritGap p ^ 2 / (4 * (p : ℝ)) =
        2 * Real.log (n : ℝ) := by
    rw [supercritKMinus_def, supercritKMinusCoeff_def]
    field_simp [hp0.ne', h1p.ne', hgap_ne]
  have hneg :
      -(k : ℝ) * (1 + 2 * (p : ℝ)) * supercritGap p ^ 2 / (4 * (p : ℝ)) =
        -((k : ℝ) * (1 + 2 * (p : ℝ)) * supercritGap p ^ 2 / (4 * (p : ℝ))) := by ring
  linarith

/-- Identical-distribution transfer of `{U | (1 + parentWalk (coupledX n p U) k : ℝ) ≤ b}` and
`{ξ | (auxPotActive v₀ ξ k : ℝ) ≤ b}` on `K_{n+1}`. -/
private lemma measureReal_coupled_potActive_eq_auxPotActive {n : ℕ} (hn : 1 ≤ n)
    (v₀ : Fin (n + 1)) (p : unitInterval) (k : ℕ) (b : ℝ) :
    unitSeqMeasure.real {U : ℕ → ℝ | ((1 : ℤ) + parentWalk (coupledX n p U) k : ℝ) ≤ b} =
      (frogAuxMeasure (⊤ : SimpleGraph (Fin (n + 1))) p).real
        {ξ | (auxPotActive v₀ ξ k : ℝ) ≤ b} := by
  let S : Set (ℕ → ℕ) := {η : ℕ → ℕ | (((1 : ℤ) + parentWalk η k : ℤ) : ℝ) ≤ b}
  have hmS : Measurable (fun η : ℕ → ℕ ↦ (((1 : ℤ) + parentWalk η k : ℤ) : ℝ)) :=
    (measurable_of_countable (Int.cast : ℤ → ℝ)).comp
      (measurable_const.add (measurable_parentWalk k))
  have hS : MeasurableSet S := hmS measurableSet_Iic
  have hpre1 :
      {U : ℕ → ℝ | ((1 : ℤ) + parentWalk (coupledX n p U) k : ℝ) ≤ b} =
        (fun U k ↦ coupledX n p U k) ⁻¹' S := by
    ext U; simp only [Set.mem_preimage, Set.mem_ofPred_eq, S]; norm_cast
  have hpre2 :
      {ξ | (auxPotActive v₀ ξ k : ℝ) ≤ b} = (fun ξ k ↦ auxOffspring v₀ ξ k) ⁻¹' S := by
    ext ξ; simp only [Set.mem_preimage, Set.mem_ofPred_eq, S]
    rw [auxPotActive_eq_one_add_parentWalk]
  rw [hpre1, hpre2]
  simpa only [measureReal_def] using
    congrArg ENNReal.toReal ((identDistrib_coupledX_auxOffspring hn v₀ p).measure_mem_eq hS)

/-- Pointwise Chernoff estimate transferred to the auxiliary process:
for `1 ≤ n`, `1 / 2 < p`, and `k ≤ supercritKPlus p n`,
`P(A'_k ≤ a_k + 1) ≤ exp (-k * (1 + 2p) * supercritGap p ^ 2 / (4p))`. -/
theorem measureReal_auxPotActive_le_exp {n : ℕ} (hn : 1 ≤ n) (v₀ : Fin (n + 1))
    {p : unitInterval} (hp : 1 / 2 < (p : ℝ)) {k : ℕ} (hk : (k : ℝ) ≤ supercritKPlus p n) :
    (frogAuxMeasure (⊤ : SimpleGraph (Fin (n + 1))) p).real
        {ξ | (auxPotActive v₀ ξ k : ℝ) ≤ supercritSlope p * (k : ℝ) + 1} ≤
      Real.exp (-(k : ℝ) * (1 + 2 * (p : ℝ)) * supercritGap p ^ 2 / (4 * (p : ℝ))) := by
  rw [← measureReal_coupled_potActive_eq_auxPotActive hn v₀ p k]
  exact measureReal_coupled_potActive_le_exp hn hp hk

/-- Asymptotic vanishing of the union probability
`P(∃ k ∈ [⌈k_-⌉, ⌊k_+⌋], A'_k ≤ a_k + 1)` on `K_{n+1}` for `1 / 2 < p` as `n → ∞`. -/
theorem tendsto_auxPotActive_window_union_zero {p : unitInterval} (hp : 1 / 2 < (p : ℝ)) :
    Tendsto (fun n : ℕ ↦
        (frogAuxMeasure (⊤ : SimpleGraph (Fin (n + 1))) p).real
          (⋃ k ∈ Finset.Icc (Nat.ceil (supercritKMinus p n)) (Nat.floor (supercritKPlus p n)),
            {ξ : ℕ → Bool × (Fin (n + 1) → Fin (n + 1)) |
              (auxPotActive (0 : Fin (n + 1)) ξ k : ℝ) ≤ supercritSlope p * (k : ℝ) + 1}))
      atTop (𝓝 0) := by
  have hbound : ∀ n ≥ 2,
      (frogAuxMeasure (⊤ : SimpleGraph (Fin (n + 1))) p).real
        (⋃ k ∈ Finset.Icc (Nat.ceil (supercritKMinus p n)) (Nat.floor (supercritKPlus p n)),
          {ξ : ℕ → Bool × (Fin (n + 1) → Fin (n + 1)) |
            (auxPotActive (0 : Fin (n + 1)) ξ k : ℝ) ≤ supercritSlope p * (k : ℝ) + 1}) ≤
        1 / (n : ℝ) := by
    intro n hn2
    have hn1 : 1 ≤ n := by omega
    have hn_pos : (0 : ℝ) < n := by positivity
    let I := Finset.Icc (Nat.ceil (supercritKMinus p n)) (Nat.floor (supercritKPlus p n))
    have hU :
        (frogAuxMeasure (⊤ : SimpleGraph (Fin (n + 1))) p).real
          (⋃ k ∈ I, {ξ : ℕ → Bool × (Fin (n + 1) → Fin (n + 1)) |
            (auxPotActive (0 : Fin (n + 1)) ξ k : ℝ) ≤ supercritSlope p * (k : ℝ) + 1}) ≤
          ∑ k ∈ I, (frogAuxMeasure (⊤ : SimpleGraph (Fin (n + 1))) p).real
            {ξ | (auxPotActive (0 : Fin (n + 1)) ξ k : ℝ) ≤ supercritSlope p * (k : ℝ) + 1} :=
      measureReal_biUnion_finset_le _ _
    have hsum :
        ∑ k ∈ I, (frogAuxMeasure (⊤ : SimpleGraph (Fin (n + 1))) p).real
          {ξ | (auxPotActive (0 : Fin (n + 1)) ξ k : ℝ) ≤ supercritSlope p * (k : ℝ) + 1} ≤
          ∑ _ ∈ I, Real.exp (-2 * Real.log (n : ℝ)) := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      have hk_low : supercritKMinus p n ≤ (k : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr hk.1)
      have hk_high : (k : ℝ) ≤ supercritKPlus p n :=
        (Nat.cast_le.mpr hk.2).trans (Nat.floor_le (supercritKPlus_nonneg hp n))
      exact (measureReal_auxPotActive_le_exp hn1 0 hp hk_high).trans
        (exp_supercrit_le_inv_sq hp hk_low)
    have hexp_log : Real.exp (-2 * Real.log (n : ℝ)) = ((n : ℝ) ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) * Real.log (n : ℝ) = -(2 * Real.log (n : ℝ)) by ring, Real.exp_neg,
        show (2 : ℝ) * Real.log (n : ℝ) = ((2 : ℕ) : ℝ) * Real.log (n : ℝ) by norm_num,
        ← Real.log_pow, Real.exp_log (pow_pos hn_pos 2)]
    have hcard : (I.card : ℝ) ≤ (n : ℝ) := by
      have hcard_le : I.card ≤ Nat.floor (supercritKPlus p n) + 1 := by
        have hsub : I ⊆ Finset.range (Nat.floor (supercritKPlus p n) + 1) := by
          intro k hk
          rw [Finset.mem_Icc] at hk
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le hk.2)
        exact (Finset.card_le_card hsub).trans_eq (Finset.card_range _)
      have hfloor_lt : (Nat.floor (supercritKPlus p n) : ℝ) ≤ (n : ℝ) - 1 := by
        by_cases hlt : (Nat.floor (supercritKPlus p n) : ℝ) = (n : ℝ)
        · exfalso
          have h1 : (n : ℝ) ≤ supercritKPlus p n :=
            hlt ▸ Nat.floor_le (supercritKPlus_nonneg hp n)
          have hklt : supercritKPlus p n < (n : ℝ) := by
            rw [supercritKPlus_def]
            exact mul_lt_of_lt_one_left hn_pos (supercritKPlusCoeff_mem_Ioo hp).2
          linarith
        · have hle_nat : Nat.floor (supercritKPlus p n) ≤ n := by
            have hfl : (Nat.floor (supercritKPlus p n) : ℝ) ≤ (n : ℝ) :=
              (Nat.floor_le (supercritKPlus_nonneg hp n)).trans (supercritKPlus_le hp n)
            exact_mod_cast hfl
          have hlt_nat : Nat.floor (supercritKPlus p n) < n :=
            lt_of_le_of_ne hle_nat (fun h ↦ hlt (by exact_mod_cast h))
          have hsucc : (Nat.floor (supercritKPlus p n) + 1 : ℝ) ≤ (n : ℝ) := by
            exact_mod_cast hlt_nat
          linarith
      have hcard_le_real : (I.card : ℝ) ≤ (Nat.floor (supercritKPlus p n) : ℝ) + 1 := by
        exact_mod_cast hcard_le
      linarith
    have hprod : (I.card : ℝ) * ((n : ℝ) ^ 2)⁻¹ ≤ 1 / (n : ℝ) := by
      calc (I.card : ℝ) * ((n : ℝ) ^ 2)⁻¹
          ≤ (n : ℝ) * ((n : ℝ) ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_right hcard (inv_nonneg.mpr (sq_nonneg _))
        _ = 1 / (n : ℝ) := by field_simp [hn_pos.ne']
    calc
      (frogAuxMeasure (⊤ : SimpleGraph (Fin (n + 1))) p).real _ ≤ _ := hU
      _ ≤ ∑ _ ∈ I, Real.exp (-2 * Real.log (n : ℝ)) := hsum
      _ = (I.card : ℝ) * ((n : ℝ) ^ 2)⁻¹ := by
          rw [Finset.sum_const, nsmul_eq_mul, hexp_log]
      _ ≤ 1 / (n : ℝ) := hprod
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    tendsto_one_div_atTop_nhds_zero_nat (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 2] with n hn2
  exact hbound n hn2

/-- Intermediate extinction-window limit: for `p > 1 / 2`, on `K_{n+1}` the probability that
`auxExtinctionTime 0 ξ` lies in `[k_-(p, n), k_+(p, n)]` tends to `0` as `n → ∞`. -/
theorem tendsto_auxExtinctionTime_mem_Icc_zero {p : unitInterval} (hp : 1 / 2 < (p : ℝ)) :
    Tendsto (fun n : ℕ ↦
        (frogAuxMeasure (⊤ : SimpleGraph (Fin (n + 1))) p).real
          {ξ : ℕ → Bool × (Fin (n + 1) → Fin (n + 1)) |
            ∃ r : ℕ, auxExtinctionTime (0 : Fin (n + 1)) ξ = (r : ℕ∞) ∧
              supercritKMinus p n ≤ (r : ℝ) ∧ (r : ℝ) ≤ supercritKPlus p n})
      atTop (𝓝 0) := by
  have hsub : ∀ n : ℕ, 1 ≤ n →
      {ξ : ℕ → Bool × (Fin (n + 1) → Fin (n + 1)) |
        ∃ r : ℕ, auxExtinctionTime (0 : Fin (n + 1)) ξ = (r : ℕ∞) ∧
          supercritKMinus p n ≤ (r : ℝ) ∧ (r : ℝ) ≤ supercritKPlus p n} ⊆
        ⋃ k ∈ Finset.Icc (Nat.ceil (supercritKMinus p n)) (Nat.floor (supercritKPlus p n)),
          {ξ : ℕ → Bool × (Fin (n + 1) → Fin (n + 1)) |
            (auxPotActive (0 : Fin (n + 1)) ξ k : ℝ) ≤ supercritSlope p * (k : ℝ) + 1} := by
    rintro n hn ξ ⟨r, hR, hlo, hhi⟩
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_Icc]
    refine ⟨r, ⟨Nat.ceil_le.mpr hlo, Nat.le_floor hhi⟩, ?_⟩
    rw [auxPotActive_eq_zero_of_auxExtinctionTime_eq hR, Int.cast_zero]
    have hsl : 0 < supercritSlope p := (supercritSlope_mem_Ioo hp).1
    positivity
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_auxPotActive_window_union_zero hp) (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn1
  exact measureReal_mono (hsub n hn1) (measure_ne_top _ _)

end ChernoffAndWindow

/-! ### 2. Conditional visited-vertex bounds given $R < k_-$ and $R > k_+$ (Section 3.2(b)) -/

section ConditionalVisitedBounds

/-- Whenever `auxExtinctionTime 0 ξ` is finite and strictly below `k_-(p, n)`, the total visited
count satisfies `(auxVisitedInfty 0 ξ : ℝ) ≤ supercritKMinus p n`. -/
theorem auxVisitedInfty_le_kMinus_of_lt {V : Type*} [Finite V] [DecidableEq V] (v₀ : V)
    {ξ : ℕ → Bool × (V → V)} {p : unitInterval} {n r : ℕ}
    (hR : auxExtinctionTime v₀ ξ = (r : ℕ∞)) (hr : (r : ℝ) < supercritKMinus p n) :
    (auxVisitedInfty v₀ ξ : ℝ) ≤ supercritKMinus p n := by
  have hle : auxVisitedInfty v₀ ξ ≤ r :=
    auxVisitedInfty_le_of_auxExtinctionTime_le hR.le
  exact (Nat.cast_le.mpr hle).trans hr.le

/-- Conditional upper-tail identity below `k_-(p, n)`: for `p < 1`, the conditional probability
`P(V_\infty ≤ c_-(p) log n | R < k_-(p, n)) = 1` for every `n` with `1 < k_-(p, n)`. -/
theorem cond_auxVisitedInfty_le_kMinus_eq_one {p : unitInterval} (hp1 : (p : ℝ) < 1)
    {n : ℕ} (hn : 1 < supercritKMinus p n) :
    ((frogAuxMeasure (⊤ : SimpleGraph (Fin (n + 1))) p)[|
        {ξ : ℕ → Bool × (Fin (n + 1) → Fin (n + 1)) |
          ∃ r : ℕ, auxExtinctionTime (0 : Fin (n + 1)) ξ = (r : ℕ∞) ∧
            (r : ℝ) < supercritKMinus p n}]).real
        {ξ | (auxVisitedInfty (0 : Fin (n + 1)) ξ : ℝ) ≤ supercritKMinus p n} = 1 := by
  let P := frogAuxMeasure (⊤ : SimpleGraph (Fin (n + 1))) p
  let E : Set (ℕ → Bool × (Fin (n + 1) → Fin (n + 1))) :=
    {ξ | ∃ r : ℕ, auxExtinctionTime (0 : Fin (n + 1)) ξ = (r : ℕ∞) ∧
      (r : ℝ) < supercritKMinus p n}
  let T : Set (ℕ → Bool × (Fin (n + 1) → Fin (n + 1))) :=
    {ξ | (auxVisitedInfty (0 : Fin (n + 1)) ξ : ℝ) ≤ supercritKMinus p n}
  have hdeath : {ξ : ℕ → Bool × (Fin (n + 1) → Fin (n + 1)) | auxOffspring 0 ξ 0 = 0} ⊆ E := by
    intro ξ hξ
    have hact0 : auxPotActive (0 : Fin (n + 1)) ξ 1 = 0 := by
      rw [auxPotActive_succ, auxPotActive_zero, hξ]; ring
    have hle : auxExtinctionTime (0 : Fin (n + 1)) ξ ≤ ((1 : ℕ) : ℕ∞) :=
      (auxExtinctionTime_le_coe_iff (0 : Fin (n + 1)) ξ 1).mpr ⟨1, le_rfl, le_rfl, hact0⟩
    have hne0 := auxExtinctionTime_ne_zero (0 : Fin (n + 1)) ξ
    cases hR : auxExtinctionTime (0 : Fin (n + 1)) ξ with
    | top => rw [hR] at hle; simp at hle
    | coe r =>
        rw [hR, Nat.cast_le] at hle
        have hr0 : r ≠ 0 := fun h ↦ hne0 (by simp [hR, h])
        obtain rfl : r = 1 := by omega
        exact ⟨1, hR, by simpa using hn⟩
  have hdeath_real :
      P.real {ξ : ℕ → Bool × (Fin (n + 1) → Fin (n + 1)) | auxOffspring 0 ξ 0 = 0} =
        1 - (p : ℝ) := by
    have h0 := measureReal_prefix_inter_auxOffspring_eq_zero (⊤ : SimpleGraph (Fin (n + 1))) 0 p 0
      MeasurableSet.univ (fun _ _ _ ↦ Iff.rfl)
    simpa [P, Set.univ_inter, probReal_univ] using h0
  have hE_pos_real : 0 < P.real E := by
    have h1 : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
    rw [← hdeath_real] at h1
    exact h1.trans_le (measureReal_mono hdeath (measure_ne_top P _))
  have hE_ne0 : P E ≠ 0 := fun h0 ↦ by simp [measureReal_def, h0] at hE_pos_real
  have hET : E ⊆ T := fun ξ ⟨r, hR, hr⟩ ↦ auxVisitedInfty_le_kMinus_of_lt 0 hR hr
  have hT_meas : MeasurableSet T := by
    change MeasurableSet (auxVisitedInfty 0 ⁻¹' {k : ℕ | (k : ℝ) ≤ supercritKMinus p n})
    exact (measurable_auxVisitedInfty 0) MeasurableSet.of_discrete
  rw [measureReal_def, cond_apply' hT_meas, Set.inter_eq_left.mpr hET,
    ENNReal.inv_mul_cancel hE_ne0 (measure_ne_top P E), ENNReal.toReal_one]

/-- Conditional upper-tail limit below `k_-(p, n)`: for `1 / 2 < p < 1`,
`lim_{n → ∞} P(V_\infty ≤ c_-(p) log n | R < k_-(p, n)) = 1`. -/
theorem tendsto_cond_auxVisitedInfty_le_kMinus {p : unitInterval} (hp : 1 / 2 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) :
    Tendsto (fun n : ℕ ↦
        ((frogAuxMeasure (⊤ : SimpleGraph (Fin (n + 1))) p)[|
          {ξ : ℕ → Bool × (Fin (n + 1) → Fin (n + 1)) |
            ∃ r : ℕ, auxExtinctionTime (0 : Fin (n + 1)) ξ = (r : ℕ∞) ∧
              (r : ℝ) < supercritKMinus p n}]).real
          {ξ | (auxVisitedInfty (0 : Fin (n + 1)) ξ : ℝ) ≤ supercritKMinus p n})
      atTop (𝓝 1) := by
  have hk_atTop : Tendsto (fun n : ℕ ↦ supercritKMinus p n) atTop atTop := by
    simp_rw [supercritKMinus_def]
    exact (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
      (supercritKMinusCoeff_pos hp)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hk_atTop (eventually_gt_atTop 1)] with n hn
  exact (cond_auxVisitedInfty_le_kMinus_eq_one hp1 hn).symm

/-- Asymptotic vanishing of the sublinear potential-visited tail at round `⌊k_+(p, n)⌋`:
for `1 / 2 < p`, `P(V'_{⌊k_+⌋} ≤ c_{lin}(p) * n) → 0` as `n → ∞`. -/
theorem tendsto_auxPotVisited_floor_kPlus_le_zero {p : unitInterval} (hp : 1 / 2 < (p : ℝ)) :
    Tendsto (fun n : ℕ ↦
        (frogAuxMeasure (⊤ : SimpleGraph (Fin (n + 1))) p).real
          {ξ : ℕ → Bool × (Fin (n + 1) → Fin (n + 1)) |
            (auxPotVisited (0 : Fin (n + 1)) ξ (Nat.floor (supercritKPlus p n)) : ℝ) ≤
              supercritLinearVisitedCoeff p * (n : ℝ)})
      atTop (𝓝 0) := by
  have hk_nonneg := supercritKPlus_nonneg hp
  have hsl := supercritSlope_mem_Ioo hp
  have hsub : ∀ n : ℕ, 1 ≤ n →
      {ξ : ℕ → Bool × (Fin (n + 1) → Fin (n + 1)) |
        (auxPotVisited (0 : Fin (n + 1)) ξ (Nat.floor (supercritKPlus p n)) : ℝ) ≤
          supercritLinearVisitedCoeff p * (n : ℝ)} ⊆
        {ξ : ℕ → Bool × (Fin (n + 1) → Fin (n + 1)) |
          (auxPotVisited (0 : Fin (n + 1)) ξ (Nat.floor (supercritKPlus p n)) : ℝ) ≤
            1 + ((Nat.floor (supercritKPlus p n) : ℝ) +
              supercritSlope p * (Nat.floor (supercritKPlus p n) : ℝ)) / 2} := by
    intro n _ ξ hξ
    simp only [Set.mem_ofPred_eq] at hξ ⊢
    let kp := supercritKPlus p n
    let k := Nat.floor kp
    have hfl : kp - 1 ≤ (k : ℝ) := by linarith [Nat.lt_floor_add_one kp]
    have hsl1 : supercritSlope p * kp - 1 ≤ supercritSlope p * (k : ℝ) := by
      have : supercritSlope p * (kp - 1) ≤ supercritSlope p * (k : ℝ) :=
        mul_le_mul_of_nonneg_left hfl hsl.1.le
      linarith [hsl.2]
    have hEq : supercritLinearVisitedCoeff p * (n : ℝ) =
        (kp + supercritSlope p * kp) / 2 := by
      dsimp only [kp]
      rw [supercritLinearVisitedCoeff_def, supercritKPlus_def]
      ring
    linarith
  have hcpl_eq : ∀ n : ℕ, 1 ≤ n →
      (frogAuxMeasure (⊤ : SimpleGraph (Fin (n + 1))) p).real
          {ξ : ℕ → Bool × (Fin (n + 1) → Fin (n + 1)) |
            (auxPotVisited (0 : Fin (n + 1)) ξ (Nat.floor (supercritKPlus p n)) : ℝ) ≤
              1 + ((Nat.floor (supercritKPlus p n) : ℝ) +
                supercritSlope p * (Nat.floor (supercritKPlus p n) : ℝ)) / 2} =
        unitSeqMeasure.real
          {U : ℕ → ℝ |
            (1 + ∑ j ∈ Finset.range (Nat.floor (supercritKPlus p n)),
              if coupledX n p U j = 2 then 1 else 0 : ℝ) ≤
              1 + ((Nat.floor (supercritKPlus p n) : ℝ) +
                supercritSlope p * (Nat.floor (supercritKPlus p n) : ℝ)) / 2} := by
    intro n hn
    let k := Nat.floor (supercritKPlus p n)
    let b : ℝ := 1 + ((k : ℝ) + supercritSlope p * (k : ℝ)) / 2
    let S : Set (ℕ → ℕ) :=
      {η : ℕ → ℕ | (1 + ∑ j ∈ Finset.range k, if η j = 2 then 1 else 0 : ℝ) ≤ b}
    have hmS : Measurable (fun η : ℕ → ℕ ↦
        ((1 + ∑ j ∈ Finset.range k, if η j = 2 then 1 else 0 : ℕ) : ℝ)) :=
      measurable_from_top.comp (measurable_const.add (Finset.measurable_sum (Finset.range k)
        fun j _ ↦ (measurable_of_countable (fun x : ℕ ↦ if x = 2 then 1 else 0)).comp
          (measurable_pi_apply j)))
    have hS : MeasurableSet S := by
      have hpre : S = (fun η : ℕ → ℕ ↦
          ((1 + ∑ j ∈ Finset.range k, if η j = 2 then 1 else 0 : ℕ) : ℝ)) ⁻¹' Set.Iic b := by
        ext η; simp only [S, Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq]; norm_cast
      rw [hpre]
      exact hmS measurableSet_Iic
    have hpre1 :
        {U : ℕ → ℝ | (1 + ∑ j ∈ Finset.range k, if coupledX n p U j = 2 then 1 else 0 : ℝ) ≤ b} =
          (fun U j ↦ coupledX n p U j) ⁻¹' S := by
      ext U; simp only [Set.mem_preimage, Set.mem_ofPred_eq, S]
    have hpre2 :
        {ξ : ℕ → Bool × (Fin (n + 1) → Fin (n + 1)) |
          (auxPotVisited 0 ξ k : ℝ) ≤ b} =
          (fun ξ j ↦ auxOffspring 0 ξ j) ⁻¹' S := by
      ext ξ
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, S, auxPotVisited_apply]
      norm_cast
    rw [hpre1, hpre2]
    simpa only [measureReal_def] using
      congrArg ENNReal.toReal ((identDistrib_coupledX_auxOffspring hn 0 p).measure_mem_eq hS).symm
  have hY_le : ∀ n : ℕ, 1 ≤ n →
      unitSeqMeasure.real
          {U : ℕ → ℝ |
            (1 + ∑ j ∈ Finset.range (Nat.floor (supercritKPlus p n)),
              if coupledX n p U j = 2 then 1 else 0 : ℝ) ≤
              1 + ((Nat.floor (supercritKPlus p n) : ℝ) +
                supercritSlope p * (Nat.floor (supercritKPlus p n) : ℝ)) / 2} ≤
        Real.exp (-((Nat.floor (supercritKPlus p n) : ℝ)) * (1 + 2 * (p : ℝ)) *
          supercritGap p ^ 2 / (4 * (p : ℝ))) := by
    intro n _
    let k := Nat.floor (supercritKPlus p n)
    have hsubY :
        {U : ℕ → ℝ |
          (1 + ∑ j ∈ Finset.range k, if coupledX n p U j = 2 then 1 else 0 : ℝ) ≤
            1 + ((k : ℝ) + supercritSlope p * (k : ℝ)) / 2} ⊆
          {U : ℕ → ℝ |
            (∑ j ∈ Finset.range k,
              if coupledThreshX p (supercritKPlusCoeff p) U j = 2 then 1 else 0 : ℝ) ≤
              ((k : ℝ) + supercritSlope p * (k : ℝ)) / 2} := by
      intro U hU
      simp only [Set.mem_ofPred_eq] at hU ⊢
      have hle_sum :
          (∑ j ∈ Finset.range k,
            if coupledThreshX p (supercritKPlusCoeff p) U j = 2 then 1 else 0 : ℝ) ≤
          ∑ j ∈ Finset.range k, if coupledX n p U j = 2 then 1 else 0 := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hn0 : (n : ℝ) ≠ 0 := by positivity
        have hdiv : supercritKPlus p n / (n : ℝ) = supercritKPlusCoeff p := by
          rw [supercritKPlus_def]; field_simp [hn0]
        have hj_le : (j : ℝ) ≤ supercritKPlus p n :=
          (Nat.cast_le.mpr (Finset.mem_range.mp hj).le).trans (Nat.floor_le (hk_nonneg n))
        have hcomp : coupledThreshX p (supercritKPlusCoeff p) U j ≤ coupledX n p U j := by
          simpa only [hdiv] using coupledThreshX_le_coupledX_of_nat_le (n := n) p U hj_le
        have h2X := coupledX_le_two n p U j
        by_cases hY2 : coupledThreshX p (supercritKPlusCoeff p) U j = 2
        · have hX2 : coupledX n p U j = 2 := by omega
          simp [hY2, hX2]
        · simp only [hY2, ↓reduceIte]
          split_ifs <;> norm_num
      linarith
    exact (measureReal_mono hsubY (measure_ne_top _ _)).trans
      (measureReal_coupledThreshY_sum_le_exp hp k)
  have hexp_tend :
      Tendsto (fun n : ℕ ↦
          Real.exp (-((Nat.floor (supercritKPlus p n) : ℝ)) * (1 + 2 * (p : ℝ)) *
            supercritGap p ^ 2 / (4 * (p : ℝ))))
        atTop (𝓝 0) := by
    have hcoeff_pos : 0 < (1 + 2 * (p : ℝ)) * supercritGap p ^ 2 / (4 * (p : ℝ)) := by
      have hp0 : 0 < (p : ℝ) := by linarith
      have hgap : 0 < supercritGap p ^ 2 := pow_pos (supercritGap_pos hp) 2
      positivity
    have hfloor_atTop :
        Tendsto (fun n : ℕ ↦ (Nat.floor (supercritKPlus p n) : ℝ)) atTop atTop := by
      have hk_atTop : Tendsto (fun n : ℕ ↦ supercritKPlus p n) atTop atTop := by
        simp_rw [supercritKPlus_def]
        exact tendsto_natCast_atTop_atTop.const_mul_atTop (supercritKPlusCoeff_mem_Ioo hp).1
      exact tendsto_natCast_atTop_atTop.comp (tendsto_nat_floor_atTop.comp hk_atTop)
    have hneg_atBot :
        Tendsto (fun n : ℕ ↦ -((Nat.floor (supercritKPlus p n) : ℝ)) * (1 + 2 * (p : ℝ)) *
            supercritGap p ^ 2 / (4 * (p : ℝ)))
          atTop atBot := by
      have heq : (fun n : ℕ ↦ -((Nat.floor (supercritKPlus p n) : ℝ)) * (1 + 2 * (p : ℝ)) *
            supercritGap p ^ 2 / (4 * (p : ℝ))) =
          fun n : ℕ ↦ -((Nat.floor (supercritKPlus p n) : ℝ) *
            ((1 + 2 * (p : ℝ)) * supercritGap p ^ 2 / (4 * (p : ℝ)))) := by
        ext n; ring
      rw [heq]
      exact tendsto_neg_atTop_atBot.comp (hfloor_atTop.atTop_mul_const hcoeff_pos)
    exact Real.tendsto_exp_atBot.comp hneg_atBot
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_tend
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn1
  calc
    (frogAuxMeasure (⊤ : SimpleGraph (Fin (n + 1))) p).real _ ≤
        (frogAuxMeasure (⊤ : SimpleGraph (Fin (n + 1))) p).real
          {ξ | (auxPotVisited (0 : Fin (n + 1)) ξ (Nat.floor (supercritKPlus p n)) : ℝ) ≤
            1 + ((Nat.floor (supercritKPlus p n) : ℝ) +
              supercritSlope p * (Nat.floor (supercritKPlus p n) : ℝ)) / 2} :=
      measureReal_mono (hsub n hn1) (measure_ne_top _ _)
    _ = unitSeqMeasure.real _ := hcpl_eq n hn1
    _ ≤ _ := hY_le n hn1

end ConditionalVisitedBounds

/-! ### 3. Supercritical branching-process sandwich for $R < k_-$ (Section 3.2(c)) -/

section BranchingSandwich

private lemma walkHitTime_coupledXPlus_eq {p : unitInterval} (U : ℕ → ℝ) :
    walkHitTime 1 (coupledXPlus p U) = walkHitTime 1 (coupledThreshX p 0 U) := by
  have heq : coupledXPlus p U = coupledThreshX p 0 U := rfl
  rw [heq]

private lemma binaryOffspringMeasure_xPlus_ext {p : unitInterval} (hp : 1 / 2 < (p : ℝ)) :
    gwExtinctionProb (binaryOffspringMeasure (1 - (p : ℝ)) ((p : ℝ) * 0) ((p : ℝ) * (1 - 0))) =
      (1 - (p : ℝ)) / (p : ℝ) := by
  have hp0 : 0 < (p : ℝ) := by linarith
  have hp1 : (1 - (p : ℝ)) / (p : ℝ) ≤ 1 := (div_le_one hp0).mpr (by linarith)
  rw [mul_zero, sub_zero, mul_one,
    gwExtinctionProb_binaryOffspringMeasure (sub_nonneg.mpr p.2.2) le_rfl hp0 (by ring),
    min_eq_right hp1]

private lemma auxExtinctionTime_le_floor_iff {V : Type*} [DecidableEq V] (v₀ : V)
    {ξ : ℕ → Bool × (V → V)} {r : ℝ} (hr : 0 ≤ r) :
    (∃ k : ℕ, auxExtinctionTime v₀ ξ = (k : ℕ∞) ∧ (k : ℝ) ≤ r) ↔
      auxExtinctionTime v₀ ξ ≤ (Nat.floor r : ℕ∞) := by
  constructor
  · rintro ⟨k, hR, hk⟩
    rw [hR, Nat.cast_le]
    exact Nat.le_floor hk
  · intro hle
    have hlt : auxExtinctionTime v₀ ξ < ⊤ := lt_of_le_of_lt hle (ENat.natCast_lt_top _)
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hlt.ne
    rw [← hk, Nat.cast_le] at hle
    exact ⟨k, hk.symm, (Nat.cast_le.mpr hle).trans (Nat.floor_le hr)⟩

private lemma auxExtinctionTime_le_floor_eq_walkHitTime {n : ℕ} (hn : 1 ≤ n)
    (v₀ : Fin (n + 1)) (p : unitInterval) (r : ℝ) :
    (frogAuxMeasure (⊤ : SimpleGraph (Fin (n + 1))) p).real
        {ξ | auxExtinctionTime v₀ ξ ≤ (Nat.floor r : ℕ∞)} =
      unitSeqMeasure.real
        {U : ℕ → ℝ | walkHitTime 1 (coupledX n p U) ≤ (Nat.floor r : ℕ∞)} := by
  let S : Set (ℕ → ℕ) := {η : ℕ → ℕ | walkHitTime 1 η ≤ (Nat.floor r : ℕ∞)}
  have hS : MeasurableSet S := by
    change MeasurableSet (walkHitTime 1 ⁻¹' Set.Iic (Nat.floor r : ℕ∞))
    exact (measurable_walkHitTime 1) MeasurableSet.of_discrete
  have hpre1 :
      {U : ℕ → ℝ | walkHitTime 1 (coupledX n p U) ≤ (Nat.floor r : ℕ∞)} =
        (fun U k ↦ coupledX n p U k) ⁻¹' S := rfl
  have hpre2 :
      {ξ : ℕ → Bool × (Fin (n + 1) → Fin (n + 1)) |
        auxExtinctionTime v₀ ξ ≤ (Nat.floor r : ℕ∞)} =
          (fun ξ k ↦ auxOffspring v₀ ξ k) ⁻¹' S := by
    ext ξ; simp only [Set.mem_preimage, Set.mem_ofPred_eq, S, auxExtinctionTime_eq_walkHitTime]
  rw [hpre1, hpre2]
  simpa only [measureReal_def] using
    congrArg ENNReal.toReal ((identDistrib_coupledX_auxOffspring hn v₀ p).measure_mem_eq hS).symm

theorem tendsto_supercritKMinus_div_atTop (p : unitInterval) :
    Tendsto (fun n : ℕ ↦ supercritKMinus p n / (n : ℝ)) atTop (𝓝 0) := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    have ht := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    exact ht.congr fun n ↦ by simp only [Function.comp_apply, pow_one, one_mul, add_zero]
  have hmul : Tendsto (fun n : ℕ ↦ supercritKMinusCoeff p * (Real.log (n : ℝ) / (n : ℝ)))
      atTop (𝓝 (supercritKMinusCoeff p * 0)) := hlog.const_mul (supercritKMinusCoeff p)
  rw [mul_zero] at hmul
  exact hmul.congr fun n ↦ by rw [supercritKMinus_def, mul_div_assoc]

theorem eventually_supercritKMinus_le_kPlus {p : unitInterval} (hp : 1 / 2 < (p : ℝ)) :
    ∀ᶠ n : ℕ in atTop, supercritKMinus p n ≤ supercritKPlus p n := by
  have hratio : ∀ᶠ n : ℕ in atTop, supercritKMinus p n / (n : ℝ) < supercritKPlusCoeff p :=
    (tendsto_supercritKMinus_div_atTop p).eventually
      (gt_mem_nhds (supercritKPlusCoeff_mem_Ioo hp).1)
  filter_upwards [hratio, eventually_ge_atTop 1] with n hn _
  have hn_pos : (0 : ℝ) < n := by positivity
  rw [supercritKPlus_def]
  exact ((div_lt_iff₀ hn_pos).mp hn).le

theorem eventually_supercritKMinus_lt_linear {p : unitInterval} (hp : 1 / 2 < (p : ℝ)) :
    ∀ᶠ n : ℕ in atTop, supercritKMinus p n < supercritLinearVisitedCoeff p * (n : ℝ) := by
  have hratio : ∀ᶠ n : ℕ in atTop,
      supercritKMinus p n / (n : ℝ) < supercritLinearVisitedCoeff p :=
    (tendsto_supercritKMinus_div_atTop p).eventually
      (gt_mem_nhds (supercritLinearVisitedCoeff_mem_Ioo hp).1)
  filter_upwards [hratio, eventually_ge_atTop 1] with n hn _
  have hn_pos : (0 : ℝ) < n := by positivity
  exact (div_lt_iff₀ hn_pos).mp hn

/-- Lower extinction-tail limit on `K_{n+1}`: for `1 / 2 < p`,
`lim_{n → ∞} P(R < k_-(p, n)) = (1 - p) / p`. -/
theorem tendsto_auxExtinctionTime_lt_kMinus {p : unitInterval} (hp : 1 / 2 < (p : ℝ)) :
    Tendsto (fun n : ℕ ↦
        (frogAuxMeasure (⊤ : SimpleGraph (Fin (n + 1))) p).real
          {ξ : ℕ → Bool × (Fin (n + 1) → Fin (n + 1)) |
            ∃ r : ℕ, auxExtinctionTime (0 : Fin (n + 1)) ξ = (r : ℕ∞) ∧
              (r : ℝ) < supercritKMinus p n})
      atTop (𝓝 ((1 - (p : ℝ)) / (p : ℝ))) := by
  have hp0 : 0 < (p : ℝ) := by linarith
  have hk_div_zero := tendsto_supercritKMinus_div_atTop p
  let μPlus : Measure ℕ :=
    binaryOffspringMeasure (1 - (p : ℝ)) ((p : ℝ) * 0) ((p : ℝ) * (1 - 0))
  have _ : IsProbabilityMeasure μPlus :=
    isProbabilityMeasure_binaryOffspringMeasure (sub_nonneg.mpr p.2.2)
      (mul_nonneg p.2.1 le_rfl) (mul_nonneg p.2.1 (by norm_num)) (by ring)
  have hlaw_plus := hasLaw_coupledThreshSeq p (r := 0) le_rfl zero_le_one
  have hExtPlus : gwExtinctionProb μPlus = (1 - (p : ℝ)) / (p : ℝ) :=
    binaryOffspringMeasure_xPlus_ext hp
  have hBPlus_tend : Tendsto (fun n : ℕ ↦
        (Measure.infinitePi fun _ : ℕ ↦ μPlus).real
          {η : ℕ → ℕ |
            (Nat.floor (supercritKMinus p n) : ℕ∞) < walkHitTime 1 η ∧ walkHitFinite 1 η})
      atTop (𝓝 0) := by
    let b : ℕ → ℝ := fun n ↦ supercritSlope p * (Nat.ceil (supercritKMinus p n) : ℝ) + 1
    have hb_ge1 : ∀ n, 1 ≤ b n := fun n ↦ by
      have hsl : 0 ≤ supercritSlope p := (supercritSlope_mem_Ioo hp).1.le
      have hc : 0 ≤ (Nat.ceil (supercritKMinus p n) : ℝ) := Nat.cast_nonneg _
      dsimp only [b]; linarith [mul_nonneg hsl hc]
    have hq_nonneg : 0 ≤ gwExtinctionProb μPlus := (gwExtinctionProb_mem_Icc μPlus).1
    have hq_lt1 : gwExtinctionProb μPlus < 1 := by
      rw [hExtPlus, div_lt_one hp0]; linarith
    have hb_atTop : Tendsto b atTop atTop := by
      have hk_atTop : Tendsto (fun n : ℕ ↦ supercritKMinus p n) atTop atTop := by
        simp_rw [supercritKMinus_def]
        exact (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
          (supercritKMinusCoeff_pos hp)
      have hceil_atTop :
          Tendsto (fun n : ℕ ↦ (Nat.ceil (supercritKMinus p n) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_nat_ceil_atTop.comp hk_atTop)
      exact (hceil_atTop.const_mul_atTop (supercritSlope_mem_Ioo hp).1).atTop_add tendsto_const_nhds
    have hpow_tend : Tendsto (fun n : ℕ ↦ gwExtinctionProb μPlus ^ b n) atTop (𝓝 0) := by
      rcases eq_or_lt_of_le hq_nonneg with hq0 | hq_pos
      · refine tendsto_const_nhds.congr fun n ↦ ?_
        have hbn : b n ≠ 0 := by linarith [hb_ge1 n]
        rw [← hq0, Real.zero_rpow hbn]
      · have hlog_neg : Real.log (gwExtinctionProb μPlus) < 0 := Real.log_neg hq_pos hq_lt1
        have hcomp : (fun n : ℕ ↦ gwExtinctionProb μPlus ^ b n) =
            fun n ↦ Real.exp (Real.log (gwExtinctionProb μPlus) * b n) := by
          ext n; rw [Real.rpow_def_of_pos hq_pos]
        rw [hcomp]
        have hbot : Tendsto (fun n : ℕ ↦ Real.log (gwExtinctionProb μPlus) * b n) atTop atBot := by
          rw [show (fun n : ℕ ↦ Real.log (gwExtinctionProb μPlus) * b n) =
              fun n ↦ -((-Real.log (gwExtinctionProb μPlus)) * b n) by ext n; ring]
          exact tendsto_neg_atTop_atBot.comp (hb_atTop.const_mul_atTop (neg_pos.mpr hlog_neg))
        exact Real.tendsto_exp_atBot.comp hbot
    have hwalk_tend : Tendsto (fun n : ℕ ↦
          (Measure.infinitePi fun _ : ℕ ↦ μPlus).real
            {η : ℕ → ℕ |
              ((1 : ℤ) + parentWalk η (Nat.ceil (supercritKMinus p n)) : ℝ) ≤ b n})
        atTop (𝓝 0) := by
      have hev_le : ∀ᶠ n : ℕ in atTop,
          (Nat.ceil (supercritKMinus p n) : ℝ) ≤ supercritKPlus p n ∧ 1 ≤ n ∧
            supercritKMinus p n ≤ (Nat.ceil (supercritKMinus p n) : ℝ) := by
        have hratio : ∀ᶠ n : ℕ in atTop,
            supercritKMinus p n / (n : ℝ) < supercritKPlusCoeff p / 2 :=
          hk_div_zero.eventually (gt_mem_nhds (half_pos (supercritKPlusCoeff_mem_Ioo hp).1))
        have hlarge : ∀ᶠ n : ℕ in atTop, 2 / supercritKPlusCoeff p ≤ (n : ℝ) :=
          tendsto_natCast_atTop_atTop.eventually_ge_atTop _
        filter_upwards [hratio, hlarge, eventually_ge_atTop 1] with n hn h2 hn1
        have hn_pos : (0 : ℝ) < n := by positivity
        have hcpos : 0 < supercritKPlusCoeff p := (supercritKPlusCoeff_mem_Ioo hp).1
        have hkn : supercritKMinus p n < supercritKPlusCoeff p / 2 * (n : ℝ) :=
          (div_lt_iff₀ hn_pos).mp hn
        have hone : 1 ≤ supercritKPlusCoeff p / 2 * (n : ℝ) := by
          have := (div_le_iff₀ hcpos).mp h2
          linarith
        have hceil_lt : (Nat.ceil (supercritKMinus p n) : ℝ) < supercritKMinus p n + 1 :=
          Nat.ceil_lt_add_one (supercritKMinus_nonneg p hn1)
        have hplus : supercritKMinus p n + 1 ≤ supercritKPlus p n := by
          rw [supercritKPlus_def]; linarith
        exact ⟨hceil_lt.le.trans hplus, hn1, Nat.le_ceil _⟩
      have hexp_zero : Tendsto (fun n : ℕ ↦ Real.exp (-2 * Real.log (n : ℝ))) atTop (𝓝 0) := by
        have hbot : Tendsto (fun n : ℕ ↦ -(2 * Real.log (n : ℝ))) atTop atBot :=
          tendsto_neg_atTop_atBot.comp
            ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop two_pos)
        have hexp : Tendsto (fun n : ℕ ↦ Real.exp (-(2 * Real.log (n : ℝ)))) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp hbot
        exact hexp.congr fun n ↦ by ring_nf
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_zero
        (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
      filter_upwards [hev_le] with n ⟨hceil_le, hn1, hkm_le⟩
      let m := Nat.ceil (supercritKMinus p n)
      have hS : MeasurableSet {η : ℕ → ℕ | ((1 : ℤ) + parentWalk η m : ℝ) ≤ b n} := by
        have hm1 : Measurable (fun η : ℕ → ℕ ↦ (((1 : ℤ) + parentWalk η m : ℤ) : ℝ)) :=
          measurable_from_top.comp (measurable_const.add (measurable_parentWalk m))
        have hpre : {η : ℕ → ℕ | ((1 : ℤ) + parentWalk η m : ℝ) ≤ b n} =
            (fun η : ℕ → ℕ ↦ (((1 : ℤ) + parentWalk η m : ℤ) : ℝ)) ⁻¹' Set.Iic (b n) := by
          ext η; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iic]; norm_cast
        rw [hpre]
        exact hm1 measurableSet_Iic
      have hlaw_eq :
          (Measure.infinitePi fun _ : ℕ ↦ μPlus).real
              {η : ℕ → ℕ | ((1 : ℤ) + parentWalk η m : ℝ) ≤ b n} =
            unitSeqMeasure.real
              {U : ℕ → ℝ | ((1 : ℤ) + parentWalk (coupledThreshX p 0 U) m : ℝ) ≤ b n} :=
        (hlaw_plus.measureReal_eq hS).symm
      have hsub :
          {U : ℕ → ℝ | ((1 : ℤ) + parentWalk (coupledThreshX p 0 U) m : ℝ) ≤ b n} ⊆
            {U : ℕ → ℝ | ((1 : ℤ) + parentWalk (coupledX n p U) m : ℝ) ≤
              supercritSlope p * (m : ℝ) + 1} := by
        intro U hU
        simp only [Set.mem_ofPred_eq] at hU ⊢
        have hwalk_le :
            parentWalk (coupledX n p U) m ≤ parentWalk (coupledThreshX p 0 U) m :=
          parentWalk_mono_of_lt fun j _ ↦ coupledX_le_coupledXPlus p n U j
        have hcast : ((1 : ℤ) + parentWalk (coupledX n p U) m : ℝ) ≤
            ((1 : ℤ) + parentWalk (coupledThreshX p 0 U) m : ℝ) := by
          exact_mod_cast Int.add_le_add_left hwalk_le 1
        exact hcast.trans hU
      rw [hlaw_eq]
      exact (measureReal_mono hsub (measure_ne_top _ _)).trans
        ((measureReal_coupled_potActive_le_exp hn1 hp hceil_le).trans
          (exp_supercrit_le_inv_sq hp hkm_le))
    have hhit_bound : ∀ᶠ n : ℕ in atTop,
        (Measure.infinitePi fun _ : ℕ ↦ μPlus).real
          {η : ℕ → ℕ |
            (Nat.floor (supercritKMinus p n) : ℕ∞) < walkHitTime 1 η ∧ walkHitFinite 1 η} ≤
          gwExtinctionProb μPlus ^ b n +
            (Measure.infinitePi fun _ : ℕ ↦ μPlus).real
              {η : ℕ → ℕ |
                ((1 : ℤ) + parentWalk η (Nat.ceil (supercritKMinus p n)) : ℝ) ≤ b n} := by
      filter_upwards [eventually_ge_atTop 1] with n hn1
      exact measureReal_hitWindow_le μPlus (supercritKMinus_nonneg p hn1) (by linarith [hb_ge1 n])
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [add_zero] using hpow_tend.add hwalk_tend)
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) hhit_bound
  have hlow_tend :
      Tendsto (fun n : ℕ ↦
          gwExtinctionProb μPlus -
            (Measure.infinitePi fun _ : ℕ ↦ μPlus).real
              {η : ℕ → ℕ |
                (Nat.floor (supercritKMinus p n) : ℕ∞) < walkHitTime 1 η ∧ walkHitFinite 1 η})
        atTop (𝓝 ((1 - (p : ℝ)) / (p : ℝ))) := by
    rw [← hExtPlus]
    simpa only [sub_zero] using tendsto_const_nhds.sub hBPlus_tend
  have hhigh_tend :
      Tendsto (fun n : ℕ ↦
          min (1 : ℝ) ((1 - (p : ℝ)) / ((p : ℝ) * (1 - supercritKMinus p n / (n : ℝ)))))
        atTop (𝓝 ((1 - (p : ℝ)) / (p : ℝ))) := by
    have h1r : Tendsto (fun n : ℕ ↦ 1 - supercritKMinus p n / (n : ℝ)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hk_div_zero
    rw [sub_zero] at h1r
    have hden : Tendsto (fun n : ℕ ↦ (p : ℝ) * (1 - supercritKMinus p n / (n : ℝ)))
        atTop (𝓝 ((p : ℝ) * 1)) :=
      tendsto_const_nhds.mul h1r
    rw [mul_one] at hden
    have hdiv := (tendsto_const_nhds (x := 1 - (p : ℝ))).div hden hp0.ne'
    have hmin_eq : min (1 : ℝ) ((1 - (p : ℝ)) / (p : ℝ)) = (1 - (p : ℝ)) / (p : ℝ) :=
      min_eq_right ((div_le_one hp0).mpr (by linarith))
    rw [← hmin_eq]
    exact tendsto_const_nhds.min hdiv
  have hfloor_low : ∀ᶠ n : ℕ in atTop,
      gwExtinctionProb μPlus -
          (Measure.infinitePi fun _ : ℕ ↦ μPlus).real
            {η : ℕ → ℕ |
              (Nat.floor (supercritKMinus p n) : ℕ∞) < walkHitTime 1 η ∧ walkHitFinite 1 η} ≤
        (frogAuxMeasure (⊤ : SimpleGraph (Fin (n + 1))) p).real
          {ξ | auxExtinctionTime (0 : Fin (n + 1)) ξ ≤ (Nat.floor (supercritKMinus p n) : ℕ∞)} := by
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hk_nn := supercritKMinus_nonneg p hn1
    rw [auxExtinctionTime_le_floor_eq_walkHitTime hn1 0 p (supercritKMinus p n)]
    have hS : MeasurableSet
        {η : ℕ → ℕ | walkHitTime 1 η ≤ (Nat.floor (supercritKMinus p n) : ℕ∞)} := by
      change MeasurableSet (walkHitTime 1 ⁻¹' {a : ℕ∞ | a ≤ (Nat.floor (supercritKMinus p n) : ℕ∞)})
      exact (measurable_walkHitTime 1) MeasurableSet.of_discrete
    have hlaw_eq :
        (Measure.infinitePi fun _ : ℕ ↦ μPlus).real
            {η : ℕ → ℕ | walkHitTime 1 η ≤ (Nat.floor (supercritKMinus p n) : ℕ∞)} =
          unitSeqMeasure.real
            {U : ℕ → ℝ |
              walkHitTime 1 (coupledThreshX p 0 U) ≤ (Nat.floor (supercritKMinus p n) : ℕ∞)} :=
      (hlaw_plus.measureReal_eq hS).symm
    have hsub :
        {U : ℕ → ℝ |
          walkHitTime 1 (coupledThreshX p 0 U) ≤ (Nat.floor (supercritKMinus p n) : ℕ∞)} ⊆
          {U : ℕ → ℝ |
            walkHitTime 1 (coupledX n p U) ≤ (Nat.floor (supercritKMinus p n) : ℕ∞)} :=
      fun U hU ↦ (walkHitTime_mono Nat.one_pos le_rfl (coupledX_le_coupledXPlus p n U)).trans hU
    have hdecomp := measureReal_walkHitTime_le_floor_eq_sub μPlus 1 (supercritKMinus p n)
    have hfin := measureReal_walkHitFinite μPlus Nat.one_pos
    rw [pow_one] at hfin
    rw [hfin] at hdecomp
    rw [← hdecomp, hlaw_eq]
    exact measureReal_mono hsub (measure_ne_top _ _)
  have hfloor_high : ∀ᶠ n : ℕ in atTop,
      (frogAuxMeasure (⊤ : SimpleGraph (Fin (n + 1))) p).real
          {ξ | auxExtinctionTime (0 : Fin (n + 1)) ξ ≤ (Nat.floor (supercritKMinus p n) : ℕ∞)} ≤
        min (1 : ℝ) ((1 - (p : ℝ)) / ((p : ℝ) * (1 - supercritKMinus p n / (n : ℝ)))) := by
    have hr_lt1 : ∀ᶠ n : ℕ in atTop, supercritKMinus p n / (n : ℝ) < 1 :=
      hk_div_zero.eventually (gt_mem_nhds one_pos)
    filter_upwards [eventually_ge_atTop 1, hr_lt1] with n hn1 hr_lt
    have hk_nn := supercritKMinus_nonneg p hn1
    have hn_pos : (0 : ℝ) < n := by positivity
    let r : ℝ := supercritKMinus p n / (n : ℝ)
    have hr0 : 0 ≤ r := div_nonneg hk_nn hn_pos.le
    let μMinus : Measure ℕ :=
      binaryOffspringMeasure (1 - (p : ℝ)) ((p : ℝ) * r) ((p : ℝ) * (1 - r))
    have _ : IsProbabilityMeasure μMinus :=
      isProbabilityMeasure_binaryOffspringMeasure (sub_nonneg.mpr p.2.2)
        (mul_nonneg p.2.1 hr0) (mul_nonneg p.2.1 (sub_nonneg.mpr hr_lt.le)) (by ring)
    have hlaw_minus := hasLaw_coupledThreshSeq p hr0 hr_lt.le
    have hsub :
        {U : ℕ → ℝ |
          walkHitTime 1 (coupledX n p U) ≤ (Nat.floor (supercritKMinus p n) : ℕ∞)} ⊆
          {U : ℕ → ℝ | walkHitFinite 1 (coupledThreshX p r U)} := by
      intro U hU
      have hpref : ∀ j < Nat.floor (supercritKMinus p n),
          coupledThreshX p r U j ≤ coupledX n p U j := fun j hj ↦ by
        have hj_le : (j : ℝ) ≤ supercritKMinus p n :=
          (Nat.cast_le.mpr hj.le).trans (Nat.floor_le hk_nn)
        exact coupledThreshX_le_coupledX_of_nat_le (n := n) p U hj_le
      have hle := walkHitTime_le_of_le_of_lt Nat.one_pos le_rfl hpref hU
      exact walkHitTime_lt_top_iff.mp (lt_of_le_of_lt (hle.trans hU) (ENat.natCast_lt_top _))
    have hlaw_eq :
        unitSeqMeasure.real {U : ℕ → ℝ | walkHitFinite 1 (coupledThreshX p r U)} =
          (Measure.infinitePi fun _ : ℕ ↦ μMinus).real {η : ℕ → ℕ | walkHitFinite 1 η} :=
      hlaw_minus.measureReal_eq (measurableSet_walkHitFinite 1)
    have hfin : (Measure.infinitePi fun _ : ℕ ↦ μMinus).real {η : ℕ → ℕ | walkHitFinite 1 η} =
        gwExtinctionProb μMinus := by
      simpa only [pow_one] using measureReal_walkHitFinite μMinus Nat.one_pos
    have hExtMinus : gwExtinctionProb μMinus = min 1 ((1 - (p : ℝ)) / ((p : ℝ) * (1 - r))) :=
      gwExtinctionProb_binaryOffspringMeasure (sub_nonneg.mpr p.2.2) (mul_nonneg p.2.1 hr0)
        (mul_pos hp0 (sub_pos.mpr hr_lt)) (by ring)
    rw [auxExtinctionTime_le_floor_eq_walkHitTime hn1 0 p (supercritKMinus p n),
      ← hExtMinus, ← hfin, ← hlaw_eq]
    exact measureReal_mono hsub (measure_ne_top _ _)
  have hfloor_tend :
      Tendsto (fun n : ℕ ↦
          (frogAuxMeasure (⊤ : SimpleGraph (Fin (n + 1))) p).real
            {ξ | auxExtinctionTime (0 : Fin (n + 1)) ξ ≤ (Nat.floor (supercritKMinus p n) : ℕ∞)})
        atTop (𝓝 ((1 - (p : ℝ)) / (p : ℝ))) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_tend hhigh_tend hfloor_low hfloor_high
  have hdiff_tend :
      Tendsto (fun n : ℕ ↦
          (frogAuxMeasure (⊤ : SimpleGraph (Fin (n + 1))) p).real
            {ξ | auxExtinctionTime (0 : Fin (n + 1)) ξ ≤ (Nat.floor (supercritKMinus p n) : ℕ∞)} -
          (frogAuxMeasure (⊤ : SimpleGraph (Fin (n + 1))) p).real
            {ξ | ∃ r : ℕ, auxExtinctionTime (0 : Fin (n + 1)) ξ = (r : ℕ∞) ∧
              supercritKMinus p n ≤ (r : ℝ) ∧ (r : ℝ) ≤ supercritKPlus p n})
        atTop (𝓝 ((1 - (p : ℝ)) / (p : ℝ))) := by
    simpa only [sub_zero] using hfloor_tend.sub (tendsto_auxExtinctionTime_mem_Icc_zero hp)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hdiff_tend hfloor_tend ?_ ?_
  · filter_upwards [eventually_ge_atTop 1, eventually_supercritKMinus_le_kPlus hp] with n hn1 hmp
    have hk_nn := supercritKMinus_nonneg p hn1
    let P := frogAuxMeasure (⊤ : SimpleGraph (Fin (n + 1))) p
    let A := {ξ : ℕ → Bool × (Fin (n + 1) → Fin (n + 1)) |
      auxExtinctionTime (0 : Fin (n + 1)) ξ ≤ (Nat.floor (supercritKMinus p n) : ℕ∞)}
    let B := {ξ : ℕ → Bool × (Fin (n + 1) → Fin (n + 1)) |
      ∃ r : ℕ, auxExtinctionTime (0 : Fin (n + 1)) ξ = (r : ℕ∞) ∧ (r : ℝ) < supercritKMinus p n}
    let W := {ξ : ℕ → Bool × (Fin (n + 1) → Fin (n + 1)) |
      ∃ r : ℕ, auxExtinctionTime (0 : Fin (n + 1)) ξ = (r : ℕ∞) ∧
        supercritKMinus p n ≤ (r : ℝ) ∧ (r : ℝ) ≤ supercritKPlus p n}
    have hsub : A ⊆ B ∪ W := by
      intro ξ hξ
      have hξ' : auxExtinctionTime (0 : Fin (n + 1)) ξ ≤ (Nat.floor (supercritKMinus p n) : ℕ∞) :=
        hξ
      have hlt : auxExtinctionTime (0 : Fin (n + 1)) ξ < ⊤ :=
        lt_of_le_of_lt hξ' (ENat.natCast_lt_top _)
      obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp hlt.ne
      rw [← hr, Nat.cast_le] at hξ'
      have hr_le : (r : ℝ) ≤ supercritKMinus p n := (Nat.cast_le.mpr hξ').trans (Nat.floor_le hk_nn)
      rcases lt_or_ge (r : ℝ) (supercritKMinus p n) with hlt' | hge'
      · exact Or.inl ⟨r, hr.symm, hlt'⟩
      · exact Or.inr ⟨r, hr.symm, hge', hr_le.trans hmp⟩
    have hle := (measureReal_mono hsub (measure_ne_top P _)).trans (measureReal_union_le B W)
    linarith
  · filter_upwards [eventually_ge_atTop 1] with n hn1
    have hsub :
        {ξ : ℕ → Bool × (Fin (n + 1) → Fin (n + 1)) |
          ∃ r : ℕ, auxExtinctionTime (0 : Fin (n + 1)) ξ = (r : ℕ∞) ∧
            (r : ℝ) < supercritKMinus p n} ⊆
          {ξ | auxExtinctionTime (0 : Fin (n + 1)) ξ ≤
            (Nat.floor (supercritKMinus p n) : ℕ∞)} := by
      rintro ξ ⟨r, hR, hr⟩
      exact (auxExtinctionTime_le_floor_iff 0 (supercritKMinus_nonneg p hn1)).mp ⟨r, hR, hr.le⟩
    exact measureReal_mono hsub (measure_ne_top _ _)

end BranchingSandwich

end Papers.arxiv_2210_04968
