module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jialin Zhang, Jingyi Shi, "Asymptotic
   Normality for Plug-in Estimators of Generalized Shannon's Entropy", arXiv:2205.01022 (v1),
   https://arxiv.org/abs/2205.01022, DOI: https://doi.org/10.3390/e24050683. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2205_01022.Defs

import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Examples and Zeta Distributions

This module formalizes the concrete distributions and examples from Zhang & Shi
(`arXiv:2205.01022v1`) under standard Lean axioms:
- Example 1 (`example-CDOTC`): the `s = 2` Zeta distribution `zetaTwoPMF` with
  `p_k = 6 / (π² (k + 1)²)` (indexing `k : ℕ` for the `1`-based categories `k + 1 ≥ 1`), and its
  2nd-order CDOTC (`example_cdotc_order2`, `example_cdotc_order2_closed`);
- Example 2 (`example-GSE`): the 2nd-order GSE `H_2` of `zetaTwoPMF` (`example_gse_order2`,
  `example_gse_order2_pos`);
- Section 3 simulation distribution: the general Zeta(`s`) distribution `zetaPMF s hs` for
  `1 < s`, including the `s = 3 / 2` case used in the paper's simulation study.
-/

namespace Papers.arxiv_2205_01022

open Filter Topology
open scoped ENNReal NNReal BigOperators

private noncomputable def pmfOfReal {α : Type*} (w : α → ℝ) (hw_nonneg : ∀ k, 0 ≤ w k)
    (hw_sum : HasSum w 1) : PMF α :=
  ⟨fun k ↦ ENNReal.ofReal (w k), by
    rw [HasSum]
    have hcont : Tendsto (fun s : Finset α ↦ ENNReal.ofReal (∑ k ∈ s, w k))
        atTop (𝓝 (ENNReal.ofReal 1)) :=
      (ENNReal.continuous_ofReal.tendsto 1).comp hw_sum
    rw [ENNReal.ofReal_one] at hcont
    exact hcont.congr fun s ↦ ENNReal.ofReal_sum_of_nonneg fun k _ ↦ hw_nonneg k⟩

private lemma prob_pmfOfReal {α : Type*} (w : α → ℝ) (hw_nonneg : ∀ k, 0 ≤ w k)
    (hw_sum : HasSum w 1) (k : α) :
    prob (pmfOfReal w hw_nonneg hw_sum) k = w k := by
  rw [prob_def]
  exact ENNReal.toReal_ofReal (hw_nonneg k)

private lemma hasSum_nat_succ_inv_sq :
    HasSum (fun k : ℕ ↦ (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 6) := by
  have h := hasSum_zeta_two
  rw [← hasSum_nat_add_iff' 1] at h
  simpa using h

private lemma hasSum_nat_succ_inv_pow_four :
    HasSum (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) ^ 4)⁻¹) (Real.pi ^ 4 / 90) := by
  have h := hasSum_zeta_four
  rw [← hasSum_nat_add_iff' 1] at h
  simpa [one_div] using h

private lemma hasSum_zetaTwo_weights :
    HasSum (fun k : ℕ ↦ 6 / (Real.pi ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2)) 1 := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h := hasSum_nat_succ_inv_sq.mul_left (6 / Real.pi ^ 2)
  have hval : 6 / Real.pi ^ 2 * (Real.pi ^ 2 / 6) = 1 := by field_simp [hpi]
  rw [hval] at h
  refine h.congr_fun fun k ↦ ?_
  have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hpi, hk]

private lemma summable_nat_succ_rpow_neg {s : ℝ} (hs : 1 < s) :
    Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (-s)) := by
  have h : Summable (fun n : ℕ ↦ ((n : ℝ) ^ s)⁻¹) := Real.summable_nat_rpow_inv.mpr hs
  have hshift : Summable (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) ^ s)⁻¹) :=
    (summable_nat_add_iff 1).mpr h
  refine hshift.congr fun k ↦ ?_
  rw [Real.rpow_neg (Nat.cast_nonneg (k + 1))]

private lemma tsum_nat_succ_rpow_neg_pos {s : ℝ} (hs : 1 < s) :
    0 < ∑' i : ℕ, ((i + 1 : ℕ) : ℝ) ^ (-s) := by
  have h0 : (0 : ℝ) < ((0 + 1 : ℕ) : ℝ) ^ (-s) := by
    simp
  exact lt_of_lt_of_le h0 ((summable_nat_succ_rpow_neg hs).le_tsum 0 fun i _ ↦
    Real.rpow_nonneg (Nat.cast_nonneg (i + 1)) (-s))

private lemma hasSum_zetaPMF_weights {s : ℝ} (hs : 1 < s) :
    HasSum (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (-s) / ∑' i : ℕ, ((i + 1 : ℕ) : ℝ) ^ (-s)) 1 := by
  have hpos : 0 < ∑' i : ℕ, ((i + 1 : ℕ) : ℝ) ^ (-s) := tsum_nat_succ_rpow_neg_pos hs
  have h := (summable_nat_succ_rpow_neg hs).hasSum.div_const
    (∑' i : ℕ, ((i + 1 : ℕ) : ℝ) ^ (-s))
  rwa [div_self hpos.ne'] at h

public section

/-- The `s = 2` Zeta distribution on `ℕ` (representing categories `k + 1 ≥ 1`) with mass
`p_k = 6 / (π² (k + 1)²)` from Examples 1 and 2 (`asymptoticGSE.tex`). -/
noncomputable def zetaTwoPMF : PMF ℕ :=
  pmfOfReal (fun k : ℕ ↦ 6 / (Real.pi ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2))
    (fun k ↦ by positivity) hasSum_zetaTwo_weights

/-- Probability mass formula for `zetaTwoPMF`. -/
@[simp]
lemma prob_zetaTwoPMF (k : ℕ) :
    prob zetaTwoPMF k = 6 / (Real.pi ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2) :=
  prob_pmfOfReal _ _ _ k

/-- Every category has strictly positive probability under `zetaTwoPMF`. -/
lemma prob_zetaTwoPMF_pos (k : ℕ) : 0 < prob zetaTwoPMF k := by
  rw [prob_zetaTwoPMF]
  positivity

/-- The support of `zetaTwoPMF` is countably infinite. -/
theorem zetaTwoPMF_support_infinite : zetaTwoPMF.support.Infinite := by
  have hsupp : zetaTwoPMF.support = Set.univ := by
    ext k
    simp only [Set.mem_univ, iff_true]
    exact (prob_pos_iff zetaTwoPMF k).mp (prob_zetaTwoPMF_pos k)
  rw [hsupp]
  exact Set.infinite_univ

/-- Example 1 (`example-CDOTC`): the 2nd-order CDOTC of `zetaTwoPMF` satisfies
`p_{2,k} = (k + 1)⁻⁴ / ∑' i, (i + 1)⁻⁴`. -/
theorem example_cdotc_order2 (k : ℕ) :
    cdotcProb zetaTwoPMF 2 k =
      (((k + 1 : ℕ) : ℝ) ^ 4)⁻¹ / (∑' i : ℕ, (((i + 1 : ℕ) : ℝ) ^ 4)⁻¹) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hc : (36 / Real.pi ^ 4 : ℝ) ≠ 0 := by positivity
  have hsq : ∀ i : ℕ, (prob zetaTwoPMF i) ^ 2 =
      (36 / Real.pi ^ 4) * (((i + 1 : ℕ) : ℝ) ^ 4)⁻¹ := by
    intro i
    rw [prob_zetaTwoPMF]
    have hi : ((i + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hpi, hi]
    ring
  rw [cdotcProb_def, collisionSum_def]
  simp_rw [hsq]
  rw [tsum_mul_left, mul_div_mul_left _ _ hc]

/-- Closed-form evaluation of Example 1 (`example-CDOTC`) via `ζ(4) = π⁴ / 90`:
`p_{2,k} = 90 / (π⁴ (k + 1)⁴)`. -/
theorem example_cdotc_order2_closed (k : ℕ) :
    cdotcProb zetaTwoPMF 2 k = 90 / (Real.pi ^ 4 * ((k + 1 : ℕ) : ℝ) ^ 4) := by
  rw [example_cdotc_order2, hasSum_nat_succ_inv_pow_four.tsum_eq]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hpi, hk]

/-- Example 2 (`example-GSE`): the 2nd-order GSE of `zetaTwoPMF` is
`H_2 = - ∑' k, p_{2,k} ln p_{2,k}`. -/
theorem example_gse_order2 :
    gse zetaTwoPMF 2 =
      - ∑' k : ℕ, cdotcProb zetaTwoPMF 2 k * Real.log (cdotcProb zetaTwoPMF 2 k) := by
  rw [gse_def]
  simp_rw [Real.negMulLog, neg_mul]
  exact tsum_neg

/-- The 2nd-order GSE of `zetaTwoPMF` is strictly positive. -/
theorem example_gse_order2_pos : 0 < gse zetaTwoPMF 2 := by
  have hm1 : 1 ≤ (2 : ℕ) := by norm_num
  have h0_pos : 0 < cdotcProb zetaTwoPMF 2 0 :=
    (cdotcProb_pos_iff zetaTwoPMF hm1 0).mpr (prob_zetaTwoPMF_pos 0)
  have h1_pos : 0 < cdotcProb zetaTwoPMF 2 1 :=
    (cdotcProb_pos_iff zetaTwoPMF hm1 1).mpr (prob_zetaTwoPMF_pos 1)
  have hpair : cdotcProb zetaTwoPMF 2 0 + cdotcProb zetaTwoPMF 2 1 ≤ 1 := by
    have hsum := (summable_cdotcProb zetaTwoPMF hm1).sum_le_tsum ({0, 1} : Finset ℕ)
      (fun i _ ↦ cdotcProb_nonneg zetaTwoPMF hm1 i)
    rwa [tsum_cdotcProb zetaTwoPMF hm1, Finset.sum_pair (by decide)] at hsum
  have h0_lt1 : cdotcProb zetaTwoPMF 2 0 < 1 := by linarith
  have hterm0_pos : 0 < Real.negMulLog (cdotcProb zetaTwoPMF 2 0) := by
    rw [Real.negMulLog]
    exact mul_pos_of_neg_of_neg (neg_neg_of_pos h0_pos) (Real.log_neg h0_pos h0_lt1)
  rw [gse_def]
  exact lt_of_lt_of_le hterm0_pos
    ((summable_cdotc_negMulLog zetaTwoPMF (by norm_num)).le_tsum 0 fun k _ ↦
      Real.negMulLog_nonneg (cdotcProb_nonneg zetaTwoPMF hm1 k) (cdotcProb_le_one zetaTwoPMF hm1 k))

/-- The Zeta(`s`) distribution on `ℕ` (representing categories `k + 1 ≥ 1`) for `1 < s`, used in
Section 3 (`asymptoticGSE.tex`) with `s = 3 / 2`. -/
noncomputable def zetaPMF (s : ℝ) (hs : 1 < s) : PMF ℕ :=
  pmfOfReal (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (-s) / ∑' i : ℕ, ((i + 1 : ℕ) : ℝ) ^ (-s))
    (fun k ↦ div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg (k + 1)) (-s))
      (tsum_nat_succ_rpow_neg_pos hs).le)
    (hasSum_zetaPMF_weights hs)

/-- Probability mass formula for the Zeta(`s`) distribution `zetaPMF s hs`. -/
@[simp]
lemma prob_zetaPMF (s : ℝ) (hs : 1 < s) (k : ℕ) :
    prob (zetaPMF s hs) k =
      ((k + 1 : ℕ) : ℝ) ^ (-s) / ∑' i : ℕ, ((i + 1 : ℕ) : ℝ) ^ (-s) :=
  prob_pmfOfReal _ _ _ k

/-- Every category has strictly positive probability under `zetaPMF s hs`. -/
lemma prob_zetaPMF_pos (s : ℝ) (hs : 1 < s) (k : ℕ) : 0 < prob (zetaPMF s hs) k := by
  rw [prob_zetaPMF]
  exact div_pos (Real.rpow_pos_of_pos (by positivity) (-s)) (tsum_nat_succ_rpow_neg_pos hs)

/-- The Zeta(`s`) distribution has strictly decreasing probability masses. -/
lemma zetaPMF_strictAnti (s : ℝ) (hs : 1 < s) : StrictAnti (prob (zetaPMF s hs)) := by
  intro a b hab
  rw [prob_zetaPMF, prob_zetaPMF]
  refine div_lt_div_of_pos_right ?_ (tsum_nat_succ_rpow_neg_pos hs)
  have hcast : ((a + 1 : ℕ) : ℝ) < ((b + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_lt_succ hab
  exact Real.rpow_lt_rpow_of_neg (by positivity) hcast (by linarith)

/-- The support of `zetaPMF s hs` is countably infinite. -/
theorem zetaPMF_support_infinite (s : ℝ) (hs : 1 < s) : (zetaPMF s hs).support.Infinite := by
  have hsupp : (zetaPMF s hs).support = Set.univ := by
    ext k
    simp only [Set.mem_univ, iff_true]
    exact (prob_pos_iff (zetaPMF s hs) k).mp (prob_zetaPMF_pos s hs k)
  rw [hsupp]
  exact Set.infinite_univ

/-- The Section 3 simulation distribution `Zeta(3 / 2)` has strictly positive asymptotic GSE
variance for every order `m ≥ 2`. -/
theorem gseVar_pos_zetaPMF_three_halves {m : ℕ} (hm : 2 ≤ m) :
    0 < gseVar (zetaPMF (3 / 2) (by norm_num)) m :=
  gseVar_pos_of_infinite_support _ hm (zetaPMF_support_infinite (3 / 2) (by norm_num))

end

end Papers.arxiv_2205_01022
