module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meng Mei, Tao Yu, Yuan Jiang, "Asymptotic
   Uncertainty of False Discovery Proportion", arXiv:2207.00926,
   https://arxiv.org/abs/2207.00926. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_00926.Setup
public import Papers.arxiv_2207_00926.HermiteDerivatives
public import Papers.arxiv_2207_00926.Moments
public import Papers.arxiv_2207_00926.CovarianceSigns
public import Papers.arxiv_2207_00926.CumulantReduction
public import Papers.arxiv_2207_00926.CumulantMoments
public import Papers.arxiv_2207_00926.CubicExpansion4
public import Papers.arxiv_2207_00926.MultivariateCumulantsPointwise
public import Papers.arxiv_2207_00926.MultivariateCumulantsReduction

import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Independence

/-!
# Lemma 3 (`lem-6`): Fourth-Order Cumulant Sum Bounds for `arXiv:2207.00926v1`

This module formalizes Lemma 3 (`\label{lem-6}` of `Supp.tex:405-560`), evaluating and bounding
the sum of fourth-order centered cumulants
$\sum_{i \ne j \ne k \ne l} \kappa_4(t_i, t_j, t_k, t_l)$:

- `lem6Const`: universal positive constant covering all `O(·)` remainders and overlap terms.
- `lem6_distinct_subset`, `lem6_distinct`: exact `Distinct4` form of `\label{lem-6}` on any subset
  `S : Finset (Fin p)` and on `Finset.univ`.
- `lem6_repaired_subset`, `lem6_repaired`: repaired form of `\label{lem-6}` using the squared
  sum `I_{1,1}^2` and product `I_{1,1} I_{2,2}` together with the missing index-overlap bounds
  $O(\sum_{i \in \mathcal{H}_1} (\sum_{j \in \mathcal{H}_1 \setminus \{i\}} |\sigma_{ij}|)^2)$
  and $O(p \sum_{i \ne j} \sigma_{ij}^2)$.
- `erratum_lem6_overlap`: rigorous counterexample showing that the literal squared/factored formula
  in `Supp.tex:412-414` fails without the overlap error terms.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology Matrix Finset

namespace Papers.arxiv_2207_00926

/-! ### Universal Constant and Distinct-4 Lemma 3 (`lem-6`) -/

section Lemma6Bounds

/-- Explicit universal constant for Lemma 3 (`lem-6`). -/
def lem6Const : ℝ :=
  1 + 12 * dCoef1Bound ^ 4 + 12 * dCoef1Bound ^ 2 * dCoef2Bound ^ 2 +
    4 * dCoef3Bound * dCoef1Bound ^ 3 +
    12 * dCoef2Bound ^ 2 * dCoef1Bound ^ 2 +
    12 * cumulantExpandConst

/-- Definitional equality for `lem6Const`. -/
theorem lem6Const_def :
    lem6Const =
      1 + 12 * dCoef1Bound ^ 4 + 12 * dCoef1Bound ^ 2 * dCoef2Bound ^ 2 +
        4 * dCoef3Bound * dCoef1Bound ^ 3 +
        12 * dCoef2Bound ^ 2 * dCoef1Bound ^ 2 +
        12 * cumulantExpandConst :=
  rfl

/-- `lem6Const` is strictly positive. -/
theorem lem6Const_pos : 0 < lem6Const := by
  rw [lem6Const_def]
  have h1 := dCoef1Bound_nonneg
  have h2 := dCoef2Bound_nonneg
  have h3 := dCoef3Bound_nonneg
  have hc := cumulantExpandConst_pos
  positivity

/-- Subset-parameterized `Distinct4` fourth-order cumulant sum bound (`\label{lem-6}` of
`Supp.tex:405-560`). -/
theorem lem6_distinct_subset {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ}
    {Z : Ω → EuclideanSpace ℝ (Fin p)} {μ : EuclideanSpace ℝ (Fin p)}
    {Sigma : Matrix (Fin p) (Fin p) ℝ} (hZ : HasLaw Z (multivariateGaussian μ Sigma) P)
    (hSigma : Sigma.PosSemidef) (hdiag : ∀ k, Sigma k k = 1) {t : ℝ} (ht : t ∈ Set.Ioo 0 1)
    (S : Finset (Fin p)) :
    |(∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S,
          if Distinct4 i j k l then cumul4 P t Z i j k l else 0) -
        (3 * (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S, if Distinct4 i j k l then
            dCoef1 t (μ i) * dCoef1 t (μ j) * Sigma i j *
              (dCoef1 t (μ k) * dCoef1 t (μ l) * Sigma k l) else 0) +
          3 * (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S, if Distinct4 i j k l then
            dCoef1 t (μ i) * dCoef1 t (μ j) * Sigma i j *
              (dCoef2 t (μ k) * dCoef2 t (μ l) * Sigma k l ^ 2) else 0))| ≤
      lem6Const *
        ((∑ i ∈ S ∩ H1 μ, (∑ j ∈ (S ∩ H1 μ).erase i, |Sigma i j|) ^ 3) +
          (∑ i ∈ S, ∑ j ∈ S, if i ≠ j then
            |Sigma i j| * (∑ k ∈ (S ∩ H1 μ).erase i, |Sigma i k|) *
              (∑ l ∈ (S ∩ H1 μ).erase j, |Sigma j l|) else 0) +
          (#S : ℝ) ^ 2 * ∑ i ∈ S, ∑ j ∈ S, if i ≠ j then Sigma i j ^ 4 else 0) := by
  rw [← sum4_distinct_approx4_eq S t μ Sigma, ← sum4_cond_sub]
  have htri := abs_sum4_cond_le S (fun i j k l => Distinct4 i j k l)
    (fun i j k l => cumul4 P t Z i j k l - approx4 t μ Sigma i j k l)
  have hpt_sum : (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S, if Distinct4 i j k l then
        |cumul4 P t Z i j k l - approx4 t μ Sigma i j k l| else 0) ≤
      ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S, if Distinct4 i j k l then
        dCoef2Bound ^ 2 * dCoef1Bound ^ 2 *
          (pathTerm4 μ Sigma i j l k + pathTerm4 μ Sigma i j k l +
            pathTerm4 μ Sigma i k l j + pathTerm4 μ Sigma i k j l +
            pathTerm4 μ Sigma i l k j + pathTerm4 μ Sigma i l j k +
            pathTerm4 μ Sigma j k l i + pathTerm4 μ Sigma j k i l +
            pathTerm4 μ Sigma j l k i + pathTerm4 μ Sigma j l i k +
            pathTerm4 μ Sigma k l j i + pathTerm4 μ Sigma k l i j) +
        dCoef3Bound * dCoef1Bound ^ 3 *
          (starTerm4 μ Sigma i j k l + starTerm4 μ Sigma j i k l +
            starTerm4 μ Sigma k i j l + starTerm4 μ Sigma l i j k) +
        2 * cumulantExpandConst *
          (Sigma i j ^ 4 + Sigma i k ^ 4 + Sigma i l ^ 4 +
            Sigma j k ^ 4 + Sigma j l ^ 4 + Sigma k l ^ 4) else 0 := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => ?_
    split_ifs
    · exact abs_cumul4_sub_approx4_le hZ hSigma hdiag ht i j k l
    · exact le_rfl
  simp only [sum4_cond_add, sum4_cond_mul] at hpt_sum
  set sPath := ∑ i ∈ S, ∑ j ∈ S, if i ≠ j then
    |Sigma i j| * (∑ k ∈ (S ∩ H1 μ).erase i, |Sigma i k|) *
      (∑ l ∈ (S ∩ H1 μ).erase j, |Sigma j l|) else 0
  set sStar := ∑ i ∈ S ∩ H1 μ, (∑ j ∈ (S ∩ H1 μ).erase i, |Sigma i j|) ^ 3
  set sRem4 := (#S : ℝ) ^ 2 * ∑ i ∈ S, ∑ j ∈ S, if i ≠ j then Sigma i j ^ 4 else 0
  have hp0 := sum4_distinct_path_le S μ Sigma
  have hs0 := sum4_distinct_star_le S μ Sigma
  have hr0 := sum4_distinct_rem4_le S (fun i j => Sigma i j ^ 4) fun _ _ => by positivity
  simp only [sum4_cond_add] at hr0
  have ep1 : (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S,
        if Distinct4 i j k l then pathTerm4 μ Sigma i j l k else 0) ≤ sPath := by
    rw [sum4_distinct_swap34 S (fun a b c d => pathTerm4 μ Sigma a b d c)]; exact hp0
  have ep4 : (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S,
        if Distinct4 i j k l then pathTerm4 μ Sigma i k j l else 0) ≤ sPath := by
    rw [sum4_distinct_swap23 S (fun a b c d => pathTerm4 μ Sigma a c b d)]; exact hp0
  have ep3 : (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S,
        if Distinct4 i j k l then pathTerm4 μ Sigma i k l j else 0) ≤ sPath := by
    rw [sum4_distinct_swap23 S (fun a b c d => pathTerm4 μ Sigma a c d b)]; exact ep1
  have ep6 : (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S,
        if Distinct4 i j k l then pathTerm4 μ Sigma i l j k else 0) ≤ sPath := by
    rw [sum4_distinct_swap34 S (fun a b c d => pathTerm4 μ Sigma a d b c)]; exact ep4
  have ep5 : (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S,
        if Distinct4 i j k l then pathTerm4 μ Sigma i l k j else 0) ≤ sPath := by
    rw [sum4_distinct_swap23 S (fun a b c d => pathTerm4 μ Sigma a d c b)]; exact ep6
  have ep7 : (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S,
        if Distinct4 i j k l then pathTerm4 μ Sigma j k l i else 0) ≤ sPath := by
    rw [sum4_distinct_swap12 S (fun a b c d => pathTerm4 μ Sigma b c d a)]; exact ep3
  have ep8 : (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S,
        if Distinct4 i j k l then pathTerm4 μ Sigma j k i l else 0) ≤ sPath := by
    rw [sum4_distinct_swap12 S (fun a b c d => pathTerm4 μ Sigma b c a d)]; exact ep4
  have ep9 : (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S,
        if Distinct4 i j k l then pathTerm4 μ Sigma j l k i else 0) ≤ sPath := by
    rw [sum4_distinct_swap12 S (fun a b c d => pathTerm4 μ Sigma b d c a)]; exact ep5
  have ep10 : (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S,
        if Distinct4 i j k l then pathTerm4 μ Sigma j l i k else 0) ≤ sPath := by
    rw [sum4_distinct_swap12 S (fun a b c d => pathTerm4 μ Sigma b d a c)]; exact ep6
  have ep11 : (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S,
        if Distinct4 i j k l then pathTerm4 μ Sigma k l j i else 0) ≤ sPath := by
    rw [sum4_distinct_swap_pairs S (fun a b c d => pathTerm4 μ Sigma c d b a)]; exact ep1
  have ep12 : (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S,
        if Distinct4 i j k l then pathTerm4 μ Sigma k l i j else 0) ≤ sPath := by
    rw [sum4_distinct_swap_pairs S (fun a b c d => pathTerm4 μ Sigma c d a b)]; exact hp0
  have es2 : (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S,
        if Distinct4 i j k l then starTerm4 μ Sigma j i k l else 0) ≤ sStar := by
    rw [sum4_distinct_swap12 S (fun a b c d => starTerm4 μ Sigma b a c d)]; exact hs0
  have es3 : (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S,
        if Distinct4 i j k l then starTerm4 μ Sigma k i j l else 0) ≤ sStar := by
    rw [sum4_distinct_swap23 S (fun a b c d => starTerm4 μ Sigma c a b d)]; exact es2
  have es4 : (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S,
        if Distinct4 i j k l then starTerm4 μ Sigma l i j k else 0) ≤ sStar := by
    rw [sum4_distinct_swap34 S (fun a b c d => starTerm4 μ Sigma d a b c)]; exact es3
  have hsStar_nn : 0 ≤ sStar := Finset.sum_nonneg fun _ _ => by positivity
  have hsPath_nn : 0 ≤ sPath := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
    split_ifs <;> positivity
  have hsRem4_nn : 0 ≤ sRem4 := mul_nonneg (sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
  have h1n := dCoef1Bound_nonneg
  have h2n := dCoef2Bound_nonneg
  have h3n := dCoef3Bound_nonneg
  have hcn := cumulantExpandConst_pos.le
  have ht1n : 0 ≤ 12 * dCoef1Bound ^ 4 := by positivity
  have ht2n : 0 ≤ 12 * dCoef1Bound ^ 2 * dCoef2Bound ^ 2 := by positivity
  have ht3n : 0 ≤ 4 * dCoef3Bound * dCoef1Bound ^ 3 := by positivity
  have ht4n : 0 ≤ 12 * dCoef2Bound ^ 2 * dCoef1Bound ^ 2 := by positivity
  have ht5n : 0 ≤ 12 * cumulantExpandConst := by positivity
  have hcPath : 12 * (dCoef2Bound ^ 2 * dCoef1Bound ^ 2) ≤ lem6Const := by
    rw [lem6Const_def]; linarith
  have hcStar : 4 * (dCoef3Bound * dCoef1Bound ^ 3) ≤ lem6Const := by
    rw [lem6Const_def]; linarith
  have hcRem : 12 * cumulantExpandConst ≤ lem6Const := by
    rw [lem6Const_def]; linarith
  have hp_coef : 0 ≤ dCoef2Bound ^ 2 * dCoef1Bound ^ 2 := by positivity
  have hs_coef : 0 ≤ dCoef3Bound * dCoef1Bound ^ 3 := by positivity
  have hr_coef : 0 ≤ 2 * cumulantExpandConst := by positivity
  have hbound :
      dCoef2Bound ^ 2 * dCoef1Bound ^ 2 * (12 * sPath) +
        dCoef3Bound * dCoef1Bound ^ 3 * (4 * sStar) +
        2 * cumulantExpandConst * (6 * sRem4) ≤ lem6Const * (sStar + sPath + sRem4) := by
    nlinarith [hcPath, hcStar, hcRem, hsStar_nn, hsPath_nn, hsRem4_nn]
  have hpath_sum : dCoef2Bound ^ 2 * dCoef1Bound ^ 2 * (
        (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S,
          if Distinct4 i j k l then pathTerm4 μ Sigma i j l k else 0) +
        (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S,
          if Distinct4 i j k l then pathTerm4 μ Sigma i j k l else 0) +
        (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S,
          if Distinct4 i j k l then pathTerm4 μ Sigma i k l j else 0) +
        (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S,
          if Distinct4 i j k l then pathTerm4 μ Sigma i k j l else 0) +
        (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S,
          if Distinct4 i j k l then pathTerm4 μ Sigma i l k j else 0) +
        (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S,
          if Distinct4 i j k l then pathTerm4 μ Sigma i l j k else 0) +
        (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S,
          if Distinct4 i j k l then pathTerm4 μ Sigma j k l i else 0) +
        (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S,
          if Distinct4 i j k l then pathTerm4 μ Sigma j k i l else 0) +
        (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S,
          if Distinct4 i j k l then pathTerm4 μ Sigma j l k i else 0) +
        (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S,
          if Distinct4 i j k l then pathTerm4 μ Sigma j l i k else 0) +
        (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S,
          if Distinct4 i j k l then pathTerm4 μ Sigma k l j i else 0) +
        (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S,
          if Distinct4 i j k l then pathTerm4 μ Sigma k l i j else 0)) ≤
      dCoef2Bound ^ 2 * dCoef1Bound ^ 2 * (12 * sPath) :=
    mul_le_mul_of_nonneg_left (by linarith [ep1, hp0, ep3, ep4, ep5, ep6, ep7, ep8, ep9, ep10,
      ep11, ep12]) hp_coef
  have hstar_sum : dCoef3Bound * dCoef1Bound ^ 3 * (
        (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S,
          if Distinct4 i j k l then starTerm4 μ Sigma i j k l else 0) +
        (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S,
          if Distinct4 i j k l then starTerm4 μ Sigma j i k l else 0) +
        (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S,
          if Distinct4 i j k l then starTerm4 μ Sigma k i j l else 0) +
        (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S,
          if Distinct4 i j k l then starTerm4 μ Sigma l i j k else 0)) ≤
      dCoef3Bound * dCoef1Bound ^ 3 * (4 * sStar) :=
    mul_le_mul_of_nonneg_left (by linarith [hs0, es2, es3, es4]) hs_coef
  have hrem_sum : 2 * cumulantExpandConst * (
        (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S, if Distinct4 i j k l then Sigma i j ^ 4 else 0) +
        (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S, if Distinct4 i j k l then Sigma i k ^ 4 else 0) +
        (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S, if Distinct4 i j k l then Sigma i l ^ 4 else 0) +
        (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S, if Distinct4 i j k l then Sigma j k ^ 4 else 0) +
        (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S, if Distinct4 i j k l then Sigma j l ^ 4 else 0) +
        (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S, if Distinct4 i j k l then Sigma k l ^ 4 else 0)) ≤
      2 * cumulantExpandConst * (6 * sRem4) :=
    mul_le_mul_of_nonneg_left (by linarith [hr0]) hr_coef
  calc |(∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S,
          if Distinct4 i j k l then cumul4 P t Z i j k l - approx4 t μ Sigma i j k l else 0)|
      ≤ ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S, if Distinct4 i j k l then
          |cumul4 P t Z i j k l - approx4 t μ Sigma i j k l| else 0 := htri
    _ ≤ _ := hpt_sum
    _ ≤ dCoef2Bound ^ 2 * dCoef1Bound ^ 2 * (12 * sPath) +
          dCoef3Bound * dCoef1Bound ^ 3 * (4 * sStar) +
          2 * cumulantExpandConst * (6 * sRem4) :=
        add_le_add (add_le_add hpath_sum hstar_sum) hrem_sum
    _ ≤ lem6Const * (sStar + sPath + sRem4) := hbound

/-- Full-space `Distinct4` fourth-order cumulant sum bound (`\label{lem-6}` of
`Supp.tex:405-560`). -/
theorem lem6_distinct {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ}
    {Z : Ω → EuclideanSpace ℝ (Fin p)} {μ : EuclideanSpace ℝ (Fin p)}
    {Sigma : Matrix (Fin p) (Fin p) ℝ} (hZ : HasLaw Z (multivariateGaussian μ Sigma) P)
    (hSigma : Sigma.PosSemidef) (hdiag : ∀ k, Sigma k k = 1) {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    |(∑ i : Fin p, ∑ j : Fin p, ∑ k : Fin p, ∑ l : Fin p,
          if Distinct4 i j k l then cumul4 P t Z i j k l else 0) -
        (3 * (∑ i : Fin p, ∑ j : Fin p, ∑ k : Fin p, ∑ l : Fin p, if Distinct4 i j k l then
            dCoef1 t (μ i) * dCoef1 t (μ j) * Sigma i j *
              (dCoef1 t (μ k) * dCoef1 t (μ l) * Sigma k l) else 0) +
          3 * (∑ i : Fin p, ∑ j : Fin p, ∑ k : Fin p, ∑ l : Fin p, if Distinct4 i j k l then
            dCoef1 t (μ i) * dCoef1 t (μ j) * Sigma i j *
              (dCoef2 t (μ k) * dCoef2 t (μ l) * Sigma k l ^ 2) else 0))| ≤
      lem6Const *
        ((∑ i ∈ H1 μ, (∑ j ∈ (H1 μ).erase i, |Sigma i j|) ^ 3) +
          (∑ i : Fin p, ∑ j : Fin p, if i ≠ j then
            |Sigma i j| * (∑ k ∈ (H1 μ).erase i, |Sigma i k|) *
              (∑ l ∈ (H1 μ).erase j, |Sigma j l|) else 0) +
          (p : ℝ) ^ 2 * ∑ i : Fin p, ∑ j : Fin p, if i ≠ j then Sigma i j ^ 4 else 0) := by
  simpa [Finset.univ_inter] using lem6_distinct_subset hZ hSigma hdiag ht Finset.univ

/-- Repaired subset-parameterized fourth-order cumulant sum bound using squared `I_{1,1}^2` and
product `I_{1,1} I_{2,2}` plus the missing index-overlap error bounds (`\label{lem-6}` of
`Supp.tex:405-560`). -/
theorem lem6_repaired_subset {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ}
    {Z : Ω → EuclideanSpace ℝ (Fin p)} {μ : EuclideanSpace ℝ (Fin p)}
    {Sigma : Matrix (Fin p) (Fin p) ℝ} (hZ : HasLaw Z (multivariateGaussian μ Sigma) P)
    (hSigma : Sigma.PosSemidef) (hdiag : ∀ k, Sigma k k = 1) {t : ℝ} (ht : t ∈ Set.Ioo 0 1)
    (S : Finset (Fin p)) :
    |(∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S,
          if Distinct4 i j k l then cumul4 P t Z i j k l else 0) -
        (3 * (∑ i ∈ S ∩ H1 μ, ∑ j ∈ S ∩ H1 μ, if i ≠ j then
            dCoef1 t (μ i) * dCoef1 t (μ j) * Sigma i j else 0) ^ 2 +
          3 * (∑ i ∈ S ∩ H1 μ, ∑ j ∈ S ∩ H1 μ, if i ≠ j then
            dCoef1 t (μ i) * dCoef1 t (μ j) * Sigma i j else 0) *
            (∑ k ∈ S, ∑ l ∈ S, if k ≠ l then
              dCoef2 t (μ k) * dCoef2 t (μ l) * Sigma k l ^ 2 else 0))| ≤
      lem6Const *
        ((∑ i ∈ S ∩ H1 μ, (∑ j ∈ (S ∩ H1 μ).erase i, |Sigma i j|) ^ 3) +
          (∑ i ∈ S, ∑ j ∈ S, if i ≠ j then
            |Sigma i j| * (∑ k ∈ (S ∩ H1 μ).erase i, |Sigma i k|) *
              (∑ l ∈ (S ∩ H1 μ).erase j, |Sigma j l|) else 0) +
          (#S : ℝ) ^ 2 * (∑ i ∈ S, ∑ j ∈ S, if i ≠ j then Sigma i j ^ 4 else 0) +
          (∑ i ∈ S ∩ H1 μ, (∑ j ∈ (S ∩ H1 μ).erase i, |Sigma i j|) ^ 2) +
          (#S : ℝ) * (∑ i ∈ S, ∑ j ∈ S, if i ≠ j then Sigma i j ^ 2 else 0)) := by
  have hdist := lem6_distinct_subset hZ hSigma hdiag ht S
  have hov1 := sum4_overlap_u1_u1_le S ht μ hSigma
  have hov2 := sum4_overlap_u1_u2_le S ht μ hSigma hdiag
  set cSum := ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S,
    if Distinct4 i j k l then cumul4 P t Z i j k l else 0
  set d11 := ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S, if Distinct4 i j k l then
    dCoef1 t (μ i) * dCoef1 t (μ j) * Sigma i j *
      (dCoef1 t (μ k) * dCoef1 t (μ l) * Sigma k l) else 0
  set d12 := ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S, if Distinct4 i j k l then
    dCoef1 t (μ i) * dCoef1 t (μ j) * Sigma i j *
      (dCoef2 t (μ k) * dCoef2 t (μ l) * Sigma k l ^ 2) else 0
  set i11 := ∑ i ∈ S ∩ H1 μ, ∑ j ∈ S ∩ H1 μ, if i ≠ j then
    dCoef1 t (μ i) * dCoef1 t (μ j) * Sigma i j else 0
  set i22 := ∑ k ∈ S, ∑ l ∈ S, if k ≠ l then
    dCoef2 t (μ k) * dCoef2 t (μ l) * Sigma k l ^ 2 else 0
  set sStar := ∑ i ∈ S ∩ H1 μ, (∑ j ∈ (S ∩ H1 μ).erase i, |Sigma i j|) ^ 3
  set sPath := ∑ i ∈ S, ∑ j ∈ S, if i ≠ j then
    |Sigma i j| * (∑ k ∈ (S ∩ H1 μ).erase i, |Sigma i k|) *
      (∑ l ∈ (S ∩ H1 μ).erase j, |Sigma j l|) else 0
  set sRem4 := (#S : ℝ) ^ 2 * ∑ i ∈ S, ∑ j ∈ S, if i ≠ j then Sigma i j ^ 4 else 0
  set sOv1 := ∑ i ∈ S ∩ H1 μ, (∑ j ∈ (S ∩ H1 μ).erase i, |Sigma i j|) ^ 2
  set sOv2 := (#S : ℝ) * ∑ i ∈ S, ∑ j ∈ S, if i ≠ j then Sigma i j ^ 2 else 0
  have hsplit : cSum - (3 * i11 ^ 2 + 3 * i11 * i22) =
      (cSum - (3 * d11 + 3 * d12)) + 3 * (d11 - i11 ^ 2) + 3 * (d12 - i11 * i22) := by ring
  have htri1 := abs_add_le ((cSum - (3 * d11 + 3 * d12)) + 3 * (d11 - i11 ^ 2))
    (3 * (d12 - i11 * i22))
  have htri2 := abs_add_le (cSum - (3 * d11 + 3 * d12)) (3 * (d11 - i11 ^ 2))
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at htri1 htri2
  have h3_1 : |d11 - i11 ^ 2| ≤ 4 * dCoef1Bound ^ 4 * sOv1 := by
    rw [abs_sub_comm]; exact hov1
  have h3_2 : |d12 - i11 * i22| ≤ 4 * dCoef1Bound ^ 2 * dCoef2Bound ^ 2 * sOv2 := by
    rw [abs_sub_comm]
    rw [mul_assoc (4 * dCoef1Bound ^ 2 * dCoef2Bound ^ 2) (#S : ℝ) _] at hov2
    exact hov2
  have h1n := dCoef1Bound_nonneg
  have h2n := dCoef2Bound_nonneg
  have h3n := dCoef3Bound_nonneg
  have hcn := cumulantExpandConst_pos.le
  have ht1n : 0 ≤ 12 * dCoef1Bound ^ 4 := by positivity
  have ht2n : 0 ≤ 12 * dCoef1Bound ^ 2 * dCoef2Bound ^ 2 := by positivity
  have ht3n : 0 ≤ 4 * dCoef3Bound * dCoef1Bound ^ 3 := by positivity
  have ht4n : 0 ≤ 12 * dCoef2Bound ^ 2 * dCoef1Bound ^ 2 := by positivity
  have ht5n : 0 ≤ 12 * cumulantExpandConst := by positivity
  have hc1 : 12 * dCoef1Bound ^ 4 ≤ lem6Const := by
    rw [lem6Const_def]; linarith
  have hc2 : 12 * (dCoef1Bound ^ 2 * dCoef2Bound ^ 2) ≤ lem6Const := by
    rw [lem6Const_def]; linarith
  have hsOv1_nn : 0 ≤ sOv1 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsOv2_nn : 0 ≤ sOv2 := mul_nonneg (Nat.cast_nonneg _)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
  have ht1 : 3 * |d11 - i11 ^ 2| ≤ lem6Const * sOv1 := by nlinarith [hc1, h3_1, hsOv1_nn]
  have ht2 : 3 * |d12 - i11 * i22| ≤ lem6Const * sOv2 := by nlinarith [hc2, h3_2, hsOv2_nn]
  rw [hsplit]
  linarith [htri1, htri2, hdist, ht1, ht2]

/-- Repaired full-space fourth-order cumulant sum bound (`\label{lem-6}` of
`Supp.tex:405-560`). -/
theorem lem6_repaired {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ}
    {Z : Ω → EuclideanSpace ℝ (Fin p)} {μ : EuclideanSpace ℝ (Fin p)}
    {Sigma : Matrix (Fin p) (Fin p) ℝ} (hZ : HasLaw Z (multivariateGaussian μ Sigma) P)
    (hSigma : Sigma.PosSemidef) (hdiag : ∀ k, Sigma k k = 1) {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    |(∑ i : Fin p, ∑ j : Fin p, ∑ k : Fin p, ∑ l : Fin p,
          if Distinct4 i j k l then cumul4 P t Z i j k l else 0) -
        (3 * (∑ i ∈ H1 μ, ∑ j ∈ H1 μ, if i ≠ j then
            dCoef1 t (μ i) * dCoef1 t (μ j) * Sigma i j else 0) ^ 2 +
          3 * (∑ i ∈ H1 μ, ∑ j ∈ H1 μ, if i ≠ j then
            dCoef1 t (μ i) * dCoef1 t (μ j) * Sigma i j else 0) *
            (∑ k : Fin p, ∑ l : Fin p, if k ≠ l then
              dCoef2 t (μ k) * dCoef2 t (μ l) * Sigma k l ^ 2 else 0))| ≤
      lem6Const *
        ((∑ i ∈ H1 μ, (∑ j ∈ (H1 μ).erase i, |Sigma i j|) ^ 3) +
          (∑ i : Fin p, ∑ j : Fin p, if i ≠ j then
            |Sigma i j| * (∑ k ∈ (H1 μ).erase i, |Sigma i k|) *
              (∑ l ∈ (H1 μ).erase j, |Sigma j l|) else 0) +
          (p : ℝ) ^ 2 * (∑ i : Fin p, ∑ j : Fin p, if i ≠ j then Sigma i j ^ 4 else 0) +
          (∑ i ∈ H1 μ, (∑ j ∈ (H1 μ).erase i, |Sigma i j|) ^ 2) +
          (p : ℝ) * (∑ i : Fin p, ∑ j : Fin p, if i ≠ j then Sigma i j ^ 2 else 0)) := by
  simpa [Finset.univ_inter] using lem6_repaired_subset hZ hSigma hdiag ht Finset.univ

end Lemma6Bounds

/-! ### Source Erratum Counterexample for Literal `Supp.tex:412-414` -/

section Lemma6Erratum

private lemma fin_lt_two_iff {p : ℕ} (hp : 2 ≤ p) (k : Fin p) :
    k.val < 2 ↔ k = ⟨0, by omega⟩ ∨ k = ⟨1, by omega⟩ := by
  constructor
  · intro hk
    have h01 : k.val = 0 ∨ k.val = 1 := by omega
    rcases h01 with h | h <;> [left; right] <;> exact Fin.ext (by omega)
  · rintro (rfl | rfl) <;> norm_num

private lemma sigmaSpike_posSemidef (p : ℕ) (hp : 4 ≤ p) :
    (Matrix.of fun a b : Fin p =>
      if a = b then (1 : ℝ) else if a.val < 2 ∧ b.val < 2 then ((p : ℝ) ^ 2)⁻¹ else 0).PosSemidef
    := by
  classical
  let Sig : Matrix (Fin p) (Fin p) ℝ := Matrix.of fun a b =>
    if a = b then 1 else if a.val < 2 ∧ b.val < 2 then ((p : ℝ) ^ 2)⁻¹ else 0
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · ext a b
    by_cases hab : a = b
    · subst hab; simp
    · have hba : b ≠ a := Ne.symm hab
      simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.of_apply, hab, hba,
        ↓reduceIte, and_comm]
  · let i0 : Fin p := ⟨0, by omega⟩
    let i1 : Fin p := ⟨1, by omega⟩
    have hi01 : i0 ≠ i1 := by simp [Fin.ext_iff, i0, i1]
    have h2 : 2 ≤ p := by omega
    let r : ℝ := ((p : ℝ) ^ 2)⁻¹
    have hr_nn : 0 ≤ r := by positivity
    have hr_le : r ≤ 1 := by
      have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
      have hp2 : (1 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
      exact inv_le_one_of_one_le₀ hp2
    have hsum_split : star x ⬝ᵥ Sig.mulVec x =
        (∑ a : Fin p, x a ^ 2) + 2 * r * (x i0 * x i1) := by
      have hterm : ∀ a : Fin p,
          (∑ b : Fin p, x a * Sig a b * x b) =
            x a ^ 2 + (if a = i0 then r * (x i0 * x i1) else 0) +
              (if a = i1 then r * (x i0 * x i1) else 0) := by
        intro a
        have hpt : ∀ b : Fin p, x a * Sig a b * x b =
            (if b = a then x a ^ 2 else 0) +
              (if a = i0 ∧ b = i1 then r * (x i0 * x i1) else 0) +
              (if a = i1 ∧ b = i0 then r * (x i0 * x i1) else 0) := by
          intro b
          by_cases hab : a = b
          · subst hab
            have h0 : ¬ (a = i0 ∧ a = i1) := fun h => hi01 (h.1.symm.trans h.2)
            have h1 : ¬ (a = i1 ∧ a = i0) := fun h => hi01 (h.2.symm.trans h.1)
            simp only [Sig, Matrix.of_apply, ↓reduceIte, h0, h1, mul_one, add_zero]
            ring
          · by_cases h01 : a = i0 ∧ b = i1
            · rcases h01 with ⟨rfl, rfl⟩
              simp [Sig, r, hi01, hi01.symm, i0, i1]; ring
            · by_cases h10 : a = i1 ∧ b = i0
              · rcases h10 with ⟨rfl, rfl⟩
                simp [Sig, r, hi01, hi01.symm, i0, i1]; ring
              · have hlt : ¬ (a.val < 2 ∧ b.val < 2) := fun ⟨ha, hb⟩ => by
                  rcases (fin_lt_two_iff h2 a).mp ha with rfl | rfl <;>
                    rcases (fin_lt_two_iff h2 b).mp hb with rfl | rfl
                  · exact hab rfl
                  · exact h01 ⟨rfl, rfl⟩
                  · exact h10 ⟨rfl, rfl⟩
                  · exact hab rfl
                simp only [Sig, Matrix.of_apply, hab, Ne.symm hab, hlt, h01, h10, ↓reduceIte,
                  mul_zero, zero_mul, add_zero]
        simp_rw [hpt, Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have hs0 : (∑ b : Fin p, if a = i0 ∧ b = i1 then r * (x i0 * x i1) else 0) =
            if a = i0 then r * (x i0 * x i1) else 0 := by
          by_cases ha0 : a = i0
          · simp only [ha0, true_and, ↓reduceIte]
            rw [Finset.sum_eq_single i1]
            · simp
            · intro b _ hb; simp [hb]
            · intro hi; exact absurd (Finset.mem_univ i1) hi
          · simp [ha0]
        have hs1 : (∑ b : Fin p, if a = i1 ∧ b = i0 then r * (x i0 * x i1) else 0) =
            if a = i1 then r * (x i0 * x i1) else 0 := by
          by_cases ha1 : a = i1
          · simp only [ha1, true_and, ↓reduceIte]
            rw [Finset.sum_eq_single i0]
            · simp
            · intro b _ hb; simp [hb]
            · intro hi; exact absurd (Finset.mem_univ i0) hi
          · simp [ha1]
        rw [hs0, hs1]
      calc star x ⬝ᵥ Sig.mulVec x
          = ∑ a : Fin p, ∑ b : Fin p, x a * Sig a b * x b := by
              simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
        _ = ∑ a : Fin p, (x a ^ 2 + (if a = i0 then r * (x i0 * x i1) else 0) +
              (if a = i1 then r * (x i0 * x i1) else 0)) := Finset.sum_congr rfl fun a _ => hterm a
        _ = (∑ a : Fin p, x a ^ 2) + 2 * r * (x i0 * x i1) := by
              simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
              ring
    have hsq_sub : x i0 ^ 2 + x i1 ^ 2 ≤ ∑ a : Fin p, x a ^ 2 := by
      have hpair : x i0 ^ 2 + x i1 ^ 2 = ∑ a ∈ ({i0, i1} : Finset (Fin p)), x a ^ 2 := by
        rw [Finset.sum_pair hi01]
      rw [hpair]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
    have hquad : 0 ≤ x i0 ^ 2 + x i1 ^ 2 + 2 * r * (x i0 * x i1) := by
      have hid : x i0 ^ 2 + x i1 ^ 2 + 2 * r * (x i0 * x i1) =
          (1 - r) * (x i0 ^ 2 + x i1 ^ 2) + r * (x i0 + x i1) ^ 2 := by ring
      rw [hid]
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr hr_le) (by positivity))
        (mul_nonneg hr_nn (sq_nonneg _))
    linarith

private lemma cumul4_factor_zero_of_uncorr {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : ℕ} {Z : Ω → EuclideanSpace ℝ (Fin p)} {μ : EuclideanSpace ℝ (Fin p)}
    {Sigma : Matrix (Fin p) (Fin p) ℝ} (hZ : HasLaw Z (multivariateGaussian μ Sigma) P)
    (hSigma : Sigma.PosSemidef) (t : ℝ) (a b c d : Fin p)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (huncorr : ∀ x ≠ a, Sigma a x = 0) :
    ∫ ω, (testInd t (Z ω) a - ∫ ω', testInd t (Z ω') a ∂P) *
      (testInd t (Z ω) b - ∫ ω', testInd t (Z ω') b ∂P) *
      (testInd t (Z ω) c - ∫ ω', testInd t (Z ω') c ∂P) *
      (testInd t (Z ω) d - ∫ ω', testInd t (Z ω') d ∂P) ∂P = 0 := by
  classical
  have _instP : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  let L : Matrix (Fin 1) (Fin p) ℝ := Matrix.of fun _ k => if k = a then 1 else 0
  let K : Matrix (Fin 3) (Fin p) ℝ := Matrix.of fun r k => if k = ![b, c, d] r then 1 else 0
  have hLK : L * Sigma * K.transpose = 0 := by
    ext _ j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply, L, K, Matrix.of_apply]
    have hs1 : ∀ x : Fin p, (∑ y : Fin p, Sigma x y * if y = ![b, c, d] j then 1 else 0) =
        Sigma x (![b, c, d] j) := fun x => by
      rw [Finset.sum_eq_single (![b, c, d] j)]
      · simp
      · intro y _ hy; simp [hy]
      · intro hi; exact absurd (Finset.mem_univ _) hi
    have hs2 : (∑ x : Fin p, (if x = a then (1 : ℝ) else 0) * Sigma x (![b, c, d] j)) =
        Sigma a (![b, c, d] j) := by
      rw [Finset.sum_eq_single a]
      · simp
      · intro x _ hx; simp [hx]
      · intro hi; exact absurd (Finset.mem_univ _) hi
    calc (∑ y : Fin p, (∑ x : Fin p, (if x = a then (1 : ℝ) else 0) * Sigma x y) *
            if y = ![b, c, d] j then 1 else 0)
        = ∑ y : Fin p, ∑ x : Fin p,
            ((if x = a then (1 : ℝ) else 0) * Sigma x y) *
              (if y = ![b, c, d] j then 1 else 0) :=
          Finset.sum_congr rfl fun y _ => Finset.sum_mul _ _ _
      _ = ∑ x : Fin p, (if x = a then (1 : ℝ) else 0) *
            ∑ y : Fin p, Sigma x y * (if y = ![b, c, d] j then 1 else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => by ring
      _ = Sigma a (![b, c, d] j) := by
          simp_rw [hs1]
          exact hs2
      _ = 0 := by
          fin_cases j
          · exact huncorr b hab.symm
          · exact huncorr c hac.symm
          · exact huncorr d had.symm
  have hind : IndepFun (fun ω => L.toEuclideanLin (Z ω)) (fun ω => K.toEuclideanLin (Z ω)) P :=
    (TauCeti.Probability.indepFun_matrix_of_hasLaw_multivariateGaussian_iff hSigma hZ L K).mpr hLK
  have hLx : ∀ z : EuclideanSpace ℝ (Fin p), L.toEuclideanLin z 0 = z a := fun z => by
    change ((Matrix.toLpLin 2 2) L z).ofLp 0 = z.ofLp a
    rw [Matrix.toLpLin_apply]
    change (L.mulVec z.ofLp) 0 = z.ofLp a
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single a]
    · simp [L]
    · intro k _ hk; simp [L, hk]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  have hKx : ∀ z : EuclideanSpace ℝ (Fin p), ∀ r : Fin 3,
      K.toEuclideanLin z r = z (![b, c, d] r) := fun z r => by
    change ((Matrix.toLpLin 2 2) K z).ofLp r = z.ofLp (![b, c, d] r)
    rw [Matrix.toLpLin_apply]
    change (K.mulVec z.ofLp) r = z.ofLp (![b, c, d] r)
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (![b, c, d] r)]
    · simp [K]
    · intro k _ hk; simp [K, hk]
    · intro hr; exact absurd (Finset.mem_univ _) hr
  let m : Fin p → ℝ := fun u => ∫ ω', testInd t (Z ω') u ∂P
  let f1 : EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun u => (if |zQuantile t| < |u 0| then (1 : ℝ) else 0) - m a
  let f2 : EuclideanSpace ℝ (Fin 3) → ℝ := fun w =>
    ((if |zQuantile t| < |w 0| then (1 : ℝ) else 0) - m b) *
      ((if |zQuantile t| < |w 1| then (1 : ℝ) else 0) - m c) *
      ((if |zQuantile t| < |w 2| then (1 : ℝ) else 0) - m d)
  have hcoord : ∀ (n : ℕ) (k : Fin n) (c0 : ℝ),
      Measurable fun w : EuclideanSpace ℝ (Fin n) =>
        (if |zQuantile t| < |w k| then (1 : ℝ) else 0) - c0 := fun n k c0 =>
    (Measurable.ite
      (measurableSet_lt measurable_const (continuous_abs.measurable.comp (by fun_prop)))
      measurable_const measurable_const).sub measurable_const
  have hf1_m : Measurable f1 := hcoord 1 0 (m a)
  have hf2_m : Measurable f2 := ((hcoord 3 0 (m b)).mul (hcoord 3 1 (m c))).mul (hcoord 3 2 (m d))
  have hLA : AEMeasurable (fun ω => L.toEuclideanLin (Z ω)) P :=
    L.toEuclideanLin.toContinuousLinearMap.measurable.comp_aemeasurable hZ.aemeasurable
  have hKA : AEMeasurable (fun ω => K.toEuclideanLin (Z ω)) P :=
    K.toEuclideanLin.toContinuousLinearMap.measurable.comp_aemeasurable hZ.aemeasurable
  have hind_int := ProbabilityTheory.IndepFun.integral_fun_comp_mul_comp hind hLA hKA
    hf1_m.aestronglyMeasurable hf2_m.aestronglyMeasurable
  have hlhs : (fun ω => (testInd t (Z ω) a - m a) * (testInd t (Z ω) b - m b) *
        (testInd t (Z ω) c - m c) * (testInd t (Z ω) d - m d)) =
      fun ω => f1 (L.toEuclideanLin (Z ω)) * f2 (K.toEuclideanLin (Z ω)) := by
    have hk0 : ![b, c, d] 0 = b := rfl
    have hk1 : ![b, c, d] 1 = c := rfl
    have hk2 : ![b, c, d] 2 = d := rfl
    ext ω
    simp only [f1, f2, hLx, hKx, hk0, hk1, hk2, testInd_def]
    ring
  have hf1_zero : ∫ ω, f1 (L.toEuclideanLin (Z ω)) ∂P = 0 := by
    have heq : (fun ω => f1 (L.toEuclideanLin (Z ω))) = fun ω => testInd t (Z ω) a - m a := by
      ext ω; simp [f1, hLx, testInd_def]
    rw [heq, integral_sub ((memLp_testInd hZ.aemeasurable t a 1).integrable le_rfl)
      (integrable_const _), integral_const, probReal_univ, one_smul]
    exact sub_self _
  rw [hlhs, hind_int, hf1_zero, zero_mul]

private lemma dCoef1_half_one_pos : 0 < dCoef1 (1 / 2) 1 := by
  have ht : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  rw [dCoef1_def, Ccoef_diff_one ht 1]
  simp_rw [← phiPdf_def]
  set z : ℝ := |(gaussianReal 0 1).quantile ((1 / 2 : ℝ) / 2)|
  have hz_pos : 0 < z := by
    have hq : (gaussianReal 0 1).quantile ((1 / 2 : ℝ) / 2) < 0 :=
      quantile_gaussianReal_zero_one_lt_zero ⟨by norm_num, by norm_num⟩
    exact abs_pos.mpr hq.ne
  have hlt : |z - 1| < z + 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hanti := strictAntiOn_phiPdf_Ici (Set.mem_Ici.mpr (abs_nonneg (z - 1)))
    (Set.mem_Ici.mpr (by linarith)) hlt
  have heq : phiPdf (z - 1) = phiPdf |z - 1| := by
    rcases le_or_gt 0 (z - 1) with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, phiPdf_neg]
  rw [heq]
  linarith

private lemma sum_two_point_pair {p : ℕ} (i0 i1 : Fin p) (hi01 : i0 ≠ i1) (c : ℝ) :
    (∑ i : Fin p, ∑ j : Fin p, if (i = i0 ∧ j = i1) ∨ (i = i1 ∧ j = i0) then c else 0) =
      2 * c := by
  have hi_split : ∀ i : Fin p, (∑ j : Fin p,
      if (i = i0 ∧ j = i1) ∨ (i = i1 ∧ j = i0) then c else 0) =
      (if i = i0 then c else 0) + (if i = i1 then c else 0) := fun i => by
    by_cases h0 : i = i0
    · subst h0; simp [hi01]
    · by_cases h1 : i = i1
      · subst h1; simp [h0]
      · simp [h0, h1]
  simp_rw [hi_split, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

private lemma cumul4_eq_zero_swap {p : ℕ} {μ : EuclideanSpace ℝ (Fin p)}
    {Sigma : Matrix (Fin p) (Fin p) ℝ} (t : ℝ) (x y z w : Fin p)
    (heq : ∀ a b c d : Fin p, a ≠ b → a ≠ c → a ≠ d → (∀ u ≠ a, Sigma a u = 0) →
      cumul4 (multivariateGaussian μ Sigma) t id a b c d = 0)
    (h1 : x ≠ y) (h2 : x ≠ z) (h3 : x ≠ w) (h4 : y ≠ z) (h5 : y ≠ w) (h6 : z ≠ w)
    (hu : (∀ u ≠ x, Sigma x u = 0) ∨ (∀ u ≠ y, Sigma y u = 0) ∨
      (∀ u ≠ z, Sigma z u = 0) ∨ (∀ u ≠ w, Sigma w u = 0)) :
    cumul4 (multivariateGaussian μ Sigma) t id x y z w = 0 := by
  have hperm : ∀ a b c d : Fin p, (∀ ω : EuclideanSpace ℝ (Fin p),
      (testInd t ω x - ∫ ω', testInd t ω' x ∂multivariateGaussian μ Sigma) *
        (testInd t ω y - ∫ ω', testInd t ω' y ∂multivariateGaussian μ Sigma) *
        (testInd t ω z - ∫ ω', testInd t ω' z ∂multivariateGaussian μ Sigma) *
        (testInd t ω w - ∫ ω', testInd t ω' w ∂multivariateGaussian μ Sigma) =
      (testInd t ω a - ∫ ω', testInd t ω' a ∂multivariateGaussian μ Sigma) *
        (testInd t ω b - ∫ ω', testInd t ω' b ∂multivariateGaussian μ Sigma) *
        (testInd t ω c - ∫ ω', testInd t ω' c ∂multivariateGaussian μ Sigma) *
        (testInd t ω d - ∫ ω', testInd t ω' d ∂multivariateGaussian μ Sigma)) →
      a ≠ b → a ≠ c → a ≠ d → (∀ u ≠ a, Sigma a u = 0) →
      cumul4 (multivariateGaussian μ Sigma) t id x y z w = 0 := by
    intro a b c d hfn hab hac had hua
    have hid : (fun ω : EuclideanSpace ℝ (Fin p) =>
        (testInd t (id ω) x - ∫ ω', testInd t (id ω') x ∂multivariateGaussian μ Sigma) *
          (testInd t (id ω) y - ∫ ω', testInd t (id ω') y ∂multivariateGaussian μ Sigma) *
          (testInd t (id ω) z - ∫ ω', testInd t (id ω') z ∂multivariateGaussian μ Sigma) *
          (testInd t (id ω) w - ∫ ω', testInd t (id ω') w ∂multivariateGaussian μ Sigma)) =
        fun ω =>
        (testInd t (id ω) a - ∫ ω', testInd t (id ω') a ∂multivariateGaussian μ Sigma) *
          (testInd t (id ω) b - ∫ ω', testInd t (id ω') b ∂multivariateGaussian μ Sigma) *
          (testInd t (id ω) c - ∫ ω', testInd t (id ω') c ∂multivariateGaussian μ Sigma) *
          (testInd t (id ω) d - ∫ ω', testInd t (id ω') d ∂multivariateGaussian μ Sigma) :=
      funext hfn
    rw [cumul4_def, hid, ← cumul4_def]
    exact heq a b c d hab hac had hua
  rcases hu with hx | hy | hz | hw
  · exact heq x y z w h1 h2 h3 hx
  · exact hperm y x z w (fun _ => by ring) h1.symm h4 h5 hy
  · exact hperm z x y w (fun _ => by ring) h2.symm h4.symm h6 hz
  · exact hperm w x y z (fun _ => by ring) h3.symm h5.symm h6.symm hw

private lemma not_pair_eq_of_eq {p : ℕ} {i0 i1 i : Fin p} (hi01 : i0 ≠ i1) :
    ¬ ((i = i0 ∧ i = i1) ∨ (i = i1 ∧ i = i0)) := by
  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · exact hi01 (h1.symm.trans h2)
  · exact hi01 (h2.symm.trans h1)

/-- Counterexample showing that the literal squared/factored formula in `Supp.tex:412-414` fails
without the index-overlap error bounds `O(∑_{i ∈ H1} (∑_{j ∈ H1 \ {i}} |σ_{ij}|)^2)` and
`O(p ∑_{i ≠ j} σ_{ij}^2)`: for every constant `C`, taking `t = 1 / 2`, two signal coordinates
with `μ = 1` and correlation `p^(-2)` plus `p - 2` independent nulls makes the left-hand side of
`\label{lem-6}` vanish while `3 I_{1,1}^2 ≥ 12 dCoef1(1/2, 1)^4 p^(-4)` exceeds `C * O(p^(-6))`
for large `p`. -/
theorem erratum_lem6_overlap :
    ∀ C : ℝ, ∃ p : ℕ, ∃ (_hp : 4 ≤ p) (t : ℝ) (_ht : t ∈ Set.Ioo 0 1)
      (μ : EuclideanSpace ℝ (Fin p)) (Sigma : Matrix (Fin p) (Fin p) ℝ)
      (_hSigma : Sigma.PosSemidef) (_hdiag : ∀ k, Sigma k k = 1),
      C *
          ((∑ i ∈ H1 μ, (∑ j ∈ (H1 μ).erase i, |Sigma i j|) ^ 3) +
            (∑ i : Fin p, ∑ j : Fin p, if i ≠ j then
              |Sigma i j| * (∑ k ∈ (H1 μ).erase i, |Sigma i k|) *
                (∑ l ∈ (H1 μ).erase j, |Sigma j l|) else 0) +
            (p : ℝ) ^ 2 * ∑ i : Fin p, ∑ j : Fin p, if i ≠ j then Sigma i j ^ 4 else 0) <
        |(∑ i : Fin p, ∑ j : Fin p, ∑ k : Fin p, ∑ l : Fin p,
            if Distinct4 i j k l then cumul4 (multivariateGaussian μ Sigma) t id i j k l else 0) -
          (3 * (∑ i ∈ H1 μ, ∑ j ∈ H1 μ, if i ≠ j then
              dCoef1 t (μ i) * dCoef1 t (μ j) * Sigma i j else 0) ^ 2 +
            3 * (∑ i ∈ H1 μ, ∑ j ∈ H1 μ, if i ≠ j then
              dCoef1 t (μ i) * dCoef1 t (μ j) * Sigma i j else 0) *
              (∑ k : Fin p, ∑ l : Fin p, if k ≠ l then
                dCoef2 t (μ k) * dCoef2 t (μ l) * Sigma k l ^ 2 else 0))| := by
  intro C
  have hd1_pos : 0 < dCoef1 (1 / 2) 1 := dCoef1_half_one_pos
  have hden_pos : 0 < 2 * dCoef1 (1 / 2) 1 ^ 4 := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (max C 0 / (2 * dCoef1 (1 / 2) 1 ^ 4))
  let p : ℕ := max 4 N
  have hp4 : 4 ≤ p := le_max_left 4 N
  have h2 : 2 ≤ p := by omega
  have hp_gt : max C 0 / (2 * dCoef1 (1 / 2) 1 ^ 4) < (p : ℝ) :=
    hN.trans_le (Nat.cast_le.mpr (le_max_right 4 N))
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have ht : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  let μp : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 fun k => if k.val < 2 then 1 else 0
  let Sig : Matrix (Fin p) (Fin p) ℝ := Matrix.of fun a b =>
    if a = b then 1 else if a.val < 2 ∧ b.val < 2 then ((p : ℝ) ^ 2)⁻¹ else 0
  have hSig : Sig.PosSemidef := sigmaSpike_posSemidef p hp4
  have hdiag : ∀ k, Sig k k = 1 := fun k => by simp [Sig]
  refine ⟨p, hp4, 1 / 2, ht, μp, Sig, hSig, hdiag, ?_⟩
  let i0 : Fin p := ⟨0, by omega⟩
  let i1 : Fin p := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by simp [Fin.ext_iff, i0, i1]
  have hH1_eq : H1 μp = {i0, i1} := by
    ext k
    rw [mem_H1_iff]
    change (if k.val < 2 then (1 : ℝ) else 0) ≠ 0 ↔ k ∈ ({i0, i1} : Finset (Fin p))
    rw [Finset.mem_insert, Finset.mem_singleton, ← fin_lt_two_iff h2 k]
    split_ifs with hk <;> simp [hk]
  have hcum_zero : ∀ i j k l : Fin p, Distinct4 i j k l →
      cumul4 (multivariateGaussian μp Sig) (1 / 2) id i j k l = 0 := by
    intro i j k l hd
    have hpig : 2 ≤ i.val ∨ 2 ≤ j.val ∨ 2 ≤ k.val ∨ 2 ≤ l.val := by
      by_contra h
      push Not at h
      have hij : i.val ≠ j.val := Fin.val_ne_of_ne hd.1
      have hik : i.val ≠ k.val := Fin.val_ne_of_ne hd.2.1
      have hil : i.val ≠ l.val := Fin.val_ne_of_ne hd.2.2.1
      have hjk : j.val ≠ k.val := Fin.val_ne_of_ne hd.2.2.2.1
      have hjl : j.val ≠ l.val := Fin.val_ne_of_ne hd.2.2.2.2.1
      have hkl : k.val ≠ l.val := Fin.val_ne_of_ne hd.2.2.2.2.2
      omega
    have huncorr : ∀ a : Fin p, 2 ≤ a.val → ∀ x ≠ a, Sig a x = 0 := fun a ha x hxa => by
      have ha2 : ¬ (a.val < 2) := by omega
      simp only [Sig, Matrix.of_apply, hxa.symm, ↓reduceIte, ha2, false_and]
    have hfact : ∀ a b c d : Fin p, a ≠ b → a ≠ c → a ≠ d → (∀ x ≠ a, Sig a x = 0) →
        cumul4 (multivariateGaussian μp Sig) (1 / 2) id a b c d = 0 := by
      intro a b c d hab hac had hua
      rw [cumul4_def]
      exact cumul4_factor_zero_of_uncorr HasLaw.id hSig (1 / 2) a b c d hab hac had hua
    refine cumul4_eq_zero_swap (1 / 2) i j k l hfact
      hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2 ?_
    rcases hpig with hi | hj | hk | hl
    · exact Or.inl (huncorr i hi)
    · exact Or.inr (Or.inl (huncorr j hj))
    · exact Or.inr (Or.inr (Or.inl (huncorr k hk)))
    · exact Or.inr (Or.inr (Or.inr (huncorr l hl)))
  have hLHS_zero : (∑ i : Fin p, ∑ j : Fin p, ∑ k : Fin p, ∑ l : Fin p,
      if Distinct4 i j k l then
        cumul4 (multivariateGaussian μp Sig) (1 / 2) id i j k l else 0) = 0 :=
    Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ =>
      Finset.sum_eq_zero fun l _ => by
        split_ifs with hd
        · exact hcum_zero i j k l hd
        · rfl
  let r : ℝ := ((p : ℝ) ^ 2)⁻¹
  have hr_pos : 0 < r := by positivity
  have hSig01 : Sig i0 i1 = r := by simp [Sig, r, hi01, i0, i1]
  have hSig10 : Sig i1 i0 = r := by simp [Sig, r, hi01.symm, i0, i1]
  have hSig_zero : ∀ a b : Fin p, a ≠ b → ¬ ((a = i0 ∧ b = i1) ∨ (a = i1 ∧ b = i0)) →
      Sig a b = 0 := by
    intro a b hab hnot
    have hlt : ¬ (a.val < 2 ∧ b.val < 2) := fun ⟨ha, hb⟩ => by
      rcases (fin_lt_two_iff h2 a).mp ha with rfl | rfl <;>
        rcases (fin_lt_two_iff h2 b).mp hb with rfl | rfl
      · exact hab rfl
      · exact hnot (Or.inl ⟨rfl, rfl⟩)
      · exact hnot (Or.inr ⟨rfl, rfl⟩)
      · exact hab rfl
    simp only [Sig, Matrix.of_apply, hab, ↓reduceIte, hlt]
  have hμ0 : μp i0 = 1 := by simp [μp, i0]
  have hμ1 : μp i1 = 1 := by simp [μp, i1]
  have hI11 : (∑ i ∈ H1 μp, ∑ j ∈ H1 μp, if i ≠ j then
      dCoef1 (1 / 2) (μp i) * dCoef1 (1 / 2) (μp j) * Sig i j else 0) =
      2 * dCoef1 (1 / 2) 1 ^ 2 * r := by
    rw [hH1_eq, Finset.sum_pair hi01, Finset.sum_pair hi01, Finset.sum_pair hi01]
    simp [hi01, hi01.symm, hSig01, hSig10, hμ0, hμ1]; ring
  have hI22_nn : 0 ≤ ∑ k : Fin p, ∑ l : Fin p, if k ≠ l then
      dCoef2 (1 / 2) (μp k) * dCoef2 (1 / 2) (μp l) * Sig k l ^ 2 else 0 :=
    Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => by
      split_ifs with hkl
      · by_cases hm : (k = i0 ∧ l = i1) ∨ (k = i1 ∧ l = i0)
        · rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            · simp only [hμ0, hμ1]
              exact mul_nonneg (mul_self_nonneg _) (sq_nonneg _)
        · simp [hSig_zero k l hkl hm]
      · exact le_rfl
  have he0 : (H1 μp).erase i0 = {i1} := by
    rw [hH1_eq, Finset.erase_insert (Finset.notMem_singleton.mpr hi01)]
  have he1 : (H1 μp).erase i1 = {i0} := by
    rw [hH1_eq, Finset.pair_comm, Finset.erase_insert (Finset.notMem_singleton.mpr hi01.symm)]
  have hE1 : (∑ i ∈ H1 μp, (∑ j ∈ (H1 μp).erase i, |Sig i j|) ^ 3) = 2 * r ^ 3 := by
    rw [hH1_eq, Finset.sum_pair hi01]
    have he0' : ({i0, i1} : Finset (Fin p)).erase i0 = {i1} :=
      Finset.erase_insert (Finset.notMem_singleton.mpr hi01)
    have he1' : ({i0, i1} : Finset (Fin p)).erase i1 = {i0} := by
      rw [Finset.pair_comm]; exact Finset.erase_insert (Finset.notMem_singleton.mpr hi01.symm)
    rw [he0', he1']
    simp only [Finset.sum_singleton, hSig01, hSig10, abs_of_pos hr_pos]
    ring
  have hE2 : (∑ i : Fin p, ∑ j : Fin p, if i ≠ j then
      |Sig i j| * (∑ k ∈ (H1 μp).erase i, |Sig i k|) *
        (∑ l ∈ (H1 μp).erase j, |Sig j l|) else 0) = 2 * r ^ 3 := by
    have hpt : ∀ i j : Fin p, (if i ≠ j then
        |Sig i j| * (∑ k ∈ (H1 μp).erase i, |Sig i k|) *
          (∑ l ∈ (H1 μp).erase j, |Sig j l|) else 0) =
        if (i = i0 ∧ j = i1) ∨ (i = i1 ∧ j = i0) then r ^ 3 else 0 := fun i j => by
      by_cases hij : i = j
      · subst hij; simp [not_pair_eq_of_eq hi01]
      · by_cases hm : (i = i0 ∧ j = i1) ∨ (i = i1 ∧ j = i0)
        · rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            simp [hij, he0, he1, hSig01, hSig10, abs_of_pos hr_pos] <;> ring
        · simp [hij, hm, hSig_zero i j hij hm]
    simp_rw [hpt]
    exact sum_two_point_pair i0 i1 hi01 (r ^ 3)
  have hE3 : (p : ℝ) ^ 2 * (∑ i : Fin p, ∑ j : Fin p, if i ≠ j then Sig i j ^ 4 else 0) =
      2 * (p : ℝ) ^ 2 * r ^ 4 := by
    have hpt : ∀ i j : Fin p, (if i ≠ j then Sig i j ^ 4 else 0) =
        if (i = i0 ∧ j = i1) ∨ (i = i1 ∧ j = i0) then r ^ 4 else 0 := fun i j => by
      by_cases hij : i = j
      · subst hij; simp [not_pair_eq_of_eq hi01]
      · by_cases hm : (i = i0 ∧ j = i1) ∨ (i = i1 ∧ j = i0)
        · rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hij, hSig01, hSig10]
        · simp [hij, hm, hSig_zero i j hij hm]
    simp_rw [hpt]
    rw [sum_two_point_pair i0 i1 hi01 (r ^ 4)]
    ring
  rw [hLHS_zero, hI11, zero_sub, abs_neg, hE1, hE2, hE3]
  have hRHS_ge : 12 * dCoef1 (1 / 2) 1 ^ 4 * r ^ 2 ≤
      |3 * (2 * dCoef1 (1 / 2) 1 ^ 2 * r) ^ 2 + 3 * (2 * dCoef1 (1 / 2) 1 ^ 2 * r) *
        ∑ k : Fin p, ∑ l : Fin p, if k ≠ l then
          dCoef2 (1 / 2) (μp k) * dCoef2 (1 / 2) (μp l) * Sig k l ^ 2 else 0| := by
    have hnonneg : 0 ≤ 3 * (2 * dCoef1 (1 / 2) 1 ^ 2 * r) ^ 2 +
        3 * (2 * dCoef1 (1 / 2) 1 ^ 2 * r) * ∑ k : Fin p, ∑ l : Fin p, if k ≠ l then
          dCoef2 (1 / 2) (μp k) * dCoef2 (1 / 2) (μp l) * Sig k l ^ 2 else 0 :=
      add_nonneg (by positivity) (mul_nonneg (by positivity) hI22_nn)
    rw [abs_of_nonneg hnonneg]
    have h2 : 0 ≤ 3 * (2 * dCoef1 (1 / 2) 1 ^ 2 * r) * ∑ k : Fin p, ∑ l : Fin p, if k ≠ l then
        dCoef2 (1 / 2) (μp k) * dCoef2 (1 / 2) (μp l) * Sig k l ^ 2 else 0 :=
      mul_nonneg (by positivity) hI22_nn
    linarith [show 3 * (2 * dCoef1 (1 / 2) 1 ^ 2 * r) ^ 2 = 12 * dCoef1 (1 / 2) 1 ^ 4 * r ^ 2 by
      ring]
  have hErr_eq : 2 * r ^ 3 + 2 * r ^ 3 + 2 * (p : ℝ) ^ 2 * r ^ 4 = 6 * r ^ 3 := by
    have hp2r : (p : ℝ) ^ 2 * r = 1 := mul_inv_cancel₀ (pow_ne_zero 2 hp_pos.ne')
    calc 2 * r ^ 3 + 2 * r ^ 3 + 2 * (p : ℝ) ^ 2 * r ^ 4
        = 4 * r ^ 3 + 2 * ((p : ℝ) ^ 2 * r) * r ^ 3 := by ring
      _ = 6 * r ^ 3 := by rw [hp2r]; ring
  have hC_lt : C * (6 * r ^ 3) < 12 * dCoef1 (1 / 2) 1 ^ 4 * r ^ 2 := by
    have h1 : max C 0 < 2 * dCoef1 (1 / 2) 1 ^ 4 * (p : ℝ) := by
      have h := mul_lt_mul_of_pos_right hp_gt hden_pos
      rw [div_mul_cancel₀ _ hden_pos.ne'] at h
      linarith
    have h2' : C * (6 * r ^ 3) ≤ max C 0 * (6 * r ^ 3) :=
      mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)
    have h3 : max C 0 * (6 * r ^ 3) < (2 * dCoef1 (1 / 2) 1 ^ 4 * (p : ℝ)) * (6 * r ^ 3) :=
      mul_lt_mul_of_pos_right h1 (by positivity)
    have h4 : (2 * dCoef1 (1 / 2) 1 ^ 4 * (p : ℝ)) * (6 * r ^ 3) ≤
        12 * dCoef1 (1 / 2) 1 ^ 4 * r ^ 2 := by
      have hp_inv : (p : ℝ) * r ≤ 1 := by
        dsimp only [r]
        rw [sq, mul_inv, ← mul_assoc, mul_inv_cancel₀ hp_pos.ne', one_mul]
        exact inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ p))
      have hnonneg : 0 ≤ 12 * dCoef1 (1 / 2) 1 ^ 4 * r ^ 2 := by positivity
      calc (2 * dCoef1 (1 / 2) 1 ^ 4 * (p : ℝ)) * (6 * r ^ 3)
          = (12 * dCoef1 (1 / 2) 1 ^ 4 * r ^ 2) * ((p : ℝ) * r) := by ring
        _ ≤ (12 * dCoef1 (1 / 2) 1 ^ 4 * r ^ 2) * 1 := mul_le_mul_of_nonneg_left hp_inv hnonneg
        _ = 12 * dCoef1 (1 / 2) 1 ^ 4 * r ^ 2 := mul_one _
    linarith
  rw [hErr_eq]
  exact hC_lt.trans_le hRHS_ge

end Lemma6Erratum

end Papers.arxiv_2207_00926

end
