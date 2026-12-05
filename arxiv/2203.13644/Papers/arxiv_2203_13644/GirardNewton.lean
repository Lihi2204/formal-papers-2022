module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Hickman, James Wright, "A
   non-archimedean variant of Littlewood--Paley theory for curves", arXiv:2203.13644v1,
   https://arxiv.org/abs/2203.13644v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.LocalField.Classification
public import Papers.arxiv_2203_13644.SublevelSets

import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities

/-!
# Girard–Newton Perturbation Bounds and Local-Field Specializations

This module formalizes the Girard–Newton power-sum to elementary-symmetric perturbation bounds
(both in the ultrametric setting and over general normed fields / normed `ℝ`-algebras) together with
the nonarchimedean local field specializations of Phong–Stein–Sturm sublevel decompositions from
Section 3 and Appendix A.1 of Hickman–Wright (`arXiv:2203.13644`).

## Main declarations

- `Papers.«arxiv-2203.13644».esymm_norm_sub_le_of_psum_ultrametric`,
  `Papers.«arxiv-2203.13644».splitMonicPoly_unitSublevel_eq_of_psum_ultrametric`: ultrametric
  Girard–Newton coefficient and sublevel set invariance.
- `Papers.«arxiv-2203.13644».girardNewtonBase`, `Papers.«arxiv-2203.13644».girardNewtonConst`,
  `Papers.«arxiv-2203.13644».esymm_norm_sub_le_of_psum`,
  `Papers.«arxiv-2203.13644».eval_splitMonicPoly_norm_sub_le_of_psum`,
  `Papers.«arxiv-2203.13644».pssTransferDilation`,
  `Papers.«arxiv-2203.13644».closedBall_pssRadius_subset_iUnion_of_psum_normAlgebra`: general
  normed-field and archimedean Girard–Newton perturbation bounds.
- `Papers.«arxiv-2203.13644».normalizedAbsoluteValue_natCast_eq_one_of_lt_residueChar`,
  `Papers.«arxiv-2203.13644».norm_natCast_eq_one_of_lt_residueChar`,
  `Papers.«arxiv-2203.13644».localPssRadius`, `Papers.«arxiv-2203.13644».localPssCluster`,
  `Papers.«arxiv-2203.13644».splitMonicPoly_integerSublevel_eq_iUnion`,
  `Papers.«arxiv-2203.13644».esymm_normalizedAbsoluteValue_sub_le_of_psum`,
  `Papers.«arxiv-2203.13644».splitMonicPoly_integerSublevel_eq_of_psum`: specializations to
  `IsNonarchimedeanLocalField K`.

## Source correspondence

- `\eqref{eq: main prop 1 1}`, `\eqref{eq: main prop 2 2}`:
  `norm_natCast_eq_one_of_lt_residueChar`, `esymm_norm_sub_le_of_psum_ultrametric`,
  `splitMonicPoly_unitSublevel_eq_of_psum_ultrametric`,
  `esymm_normalizedAbsoluteValue_sub_le_of_psum`,
  `splitMonicPoly_integerSublevel_eq_of_psum`.
- `\label{lem: PSS}`, `\label{rmk: coarse scale}`, `\label{self-ref lem}` on nonarchimedean local
  fields: `localPssRadius`, `localPssCluster`, `localPssRadius_le_rpow_inv`,
  `localPssRadius_eq_localPssCluster_term`, `localPssRadius_pow_mul_prod_eq`,
  `splitMonicPoly_integerSublevel_eq_iUnion`.
- Appendix `\label{appendix}` (archimedean Girard–Newton bounds): `girardNewtonBase`,
  `girardNewtonConst`, `esymm_norm_sub_le_of_psum`, `eval_splitMonicPoly_norm_sub_le_of_psum`,
  `pssTransferDilation`, `closedBall_pssRadius_subset_iUnion_of_psum_normAlgebra`.
-/

@[expose] public section

namespace Papers.arxiv_2203_13644

noncomputable section

open scoped Polynomial NNRat
open ValuativeRel Finset.HasAntidiagonal Polynomial TauCeti

/-! ### 1. Girard–Newton power-sum to elementary-symmetric perturbation bounds -/

section GirardNewton

private lemma aeval_psum_eq_sum_pow {K : Type*} [CommRing K] {n : ℕ} (x : Fin n → K) (m : ℕ) :
    MvPolynomial.aeval x (MvPolynomial.psum (Fin n) K m) = ∑ i : Fin n, x i ^ m := by
  simp [MvPolynomial.psum, map_sum]

private lemma esymm_eq_zero_of_lt {K : Type*} [CommRing K] {n k : ℕ} (hk : n < k) :
    MvPolynomial.esymm (Fin n) K k = 0 := by
  have hcard : (Finset.univ : Finset (Fin n)).card < k := by simpa using hk
  rw [MvPolynomial.esymm, Finset.powersetCard_eq_empty.mpr hcard, Finset.sum_empty]

private lemma mul_aeval_esymm_sub_eq {K : Type*} [CommRing K] {n : ℕ} (x y : Fin n → K) (k : ℕ) :
    (k : K) *
        (MvPolynomial.aeval x (MvPolynomial.esymm (Fin n) K k) -
          MvPolynomial.aeval y (MvPolynomial.esymm (Fin n) K k)) =
      (-1 : K) ^ (k + 1) *
        ∑ a ∈ (antidiagonal k).filter (fun a ↦ a.1 < k),
          (-1 : K) ^ a.1 *
            ((MvPolynomial.aeval x (MvPolynomial.esymm (Fin n) K a.1) -
                MvPolynomial.aeval y (MvPolynomial.esymm (Fin n) K a.1)) *
              (∑ i : Fin n, x i ^ a.2) +
              MvPolynomial.aeval y (MvPolynomial.esymm (Fin n) K a.1) *
                ((∑ i : Fin n, x i ^ a.2) - (∑ i : Fin n, y i ^ a.2))) := by
  have hx_id := congrArg (MvPolynomial.aeval x) (MvPolynomial.mul_esymm_eq_sum (Fin n) K k)
  have hy_id := congrArg (MvPolynomial.aeval y) (MvPolynomial.mul_esymm_eq_sum (Fin n) K k)
  simp only [map_mul, map_pow, map_neg, map_one, map_natCast, map_sum, aeval_psum_eq_sum_pow]
    at hx_id hy_id
  rw [mul_sub, hx_id, hy_id, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  ring

section UltrametricGirardNewton

variable {K : Type*} [NormedField K] [IsUltrametricDist K] {n : ℕ}

private lemma norm_aeval_esymm_le_one_ultrametric {y : Fin n → K} (hy : ∀ i : Fin n, ‖y i‖ ≤ 1)
    (m : ℕ) : ‖MvPolynomial.aeval y (MvPolynomial.esymm (Fin n) K m)‖ ≤ 1 := by
  rw [MvPolynomial.esymm, map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun t _ ↦ ?_
  simp only [map_prod, MvPolynomial.aeval_X, norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ hy i

private lemma norm_sum_pow_le_one_ultrametric {x : Fin n → K} (hx : ∀ i : Fin n, ‖x i‖ ≤ 1)
    (m : ℕ) : ‖∑ i : Fin n, x i ^ m‖ ≤ 1 := by
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ ↦ ?_
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (hx i)

/-- Ultrametric Girard–Newton bound: if `x, y : Fin n → K` lie in the unit ball, every positive
integer `1 ≤ k ≤ n` has unit norm `‖(k : K)‖ = 1`, and the first `n` power sums of `x` and `y`
agree within `δ ≥ 0`, then all elementary symmetric polynomials of `x` and `y` agree within `δ`. -/
theorem esymm_norm_sub_le_of_psum_ultrametric
    (hchar : ∀ k : ℕ, 1 ≤ k → k ≤ n → ‖(k : K)‖ = 1)
    {x y : Fin n → K} (hx : ∀ i : Fin n, ‖x i‖ ≤ 1) (hy : ∀ i : Fin n, ‖y i‖ ≤ 1)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hpsum : ∀ j : Fin n, ‖(∑ i : Fin n, x i ^ ((j : ℕ) + 1)) -
      (∑ i : Fin n, y i ^ ((j : ℕ) + 1))‖ ≤ δ)
    (k : ℕ) :
    ‖MvPolynomial.aeval x (MvPolynomial.esymm (Fin n) K k) -
      MvPolynomial.aeval y (MvPolynomial.esymm (Fin n) K k)‖ ≤ δ := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · simpa using hδ
    · by_cases hkn : k ≤ n
      · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
        have hmul := congrArg norm (mul_aeval_esymm_sub_eq x y k)
        rw [norm_mul, hchar k hk1 hkn, one_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
          one_mul] at hmul
        rw [hmul]
        refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hδ fun a ha ↦ ?_
        rw [Finset.mem_filter, mem_antidiagonal] at ha
        obtain ⟨hsum, ha1_lt⟩ := ha
        have ha2_pos : 1 ≤ a.2 := by omega
        let j : Fin n := ⟨a.2 - 1, by omega⟩
        have hj_eq : (j : ℕ) + 1 = a.2 := Nat.sub_add_cancel ha2_pos
        rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
        · rw [norm_mul]
          exact (mul_le_mul_of_nonneg_right (ih a.1 ha1_lt) (norm_nonneg _)).trans
            (mul_le_of_le_one_right hδ (norm_sum_pow_le_one_ultrametric hx a.2))
        · rw [norm_mul]
          exact (mul_le_mul (norm_aeval_esymm_le_one_ultrametric hy a.1) (hj_eq ▸ hpsum j)
            (norm_nonneg _) zero_le_one).trans_eq (one_mul δ)
      · rw [esymm_eq_zero_of_lt (Nat.lt_of_not_ge hkn)]
        simpa using hδ

/-- Ultrametric polynomial evaluation bound from elementary-symmetric proximity: if the elementary
symmetric polynomials of `x` and `y` agree within `δ ≥ 0`, then `|(splitMonicPoly x).eval z -
(splitMonicPoly y).eval z| ≤ δ` for every `z` in the unit ball `‖z‖ ≤ 1`. -/
theorem eval_splitMonicPoly_norm_sub_le_ultrametric {x y : Fin n → K} {δ : ℝ} (hδ : 0 ≤ δ)
    (hesymm : ∀ k ≤ n,
      ‖MvPolynomial.aeval x (MvPolynomial.esymm (Fin n) K k) -
        MvPolynomial.aeval y (MvPolynomial.esymm (Fin n) K k)‖ ≤ δ)
    {z : K} (hz : ‖z‖ ≤ 1) :
    ‖(splitMonicPoly x).eval z - (splitMonicPoly y).eval z‖ ≤ δ := by
  rw [eval_splitMonicPoly_eq_sum_esymm, eval_splitMonicPoly_eq_sum_esymm, ← Finset.sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hδ fun j _ ↦ ?_
  have hsub :
      (-1 : K) ^ (n - j) * MvPolynomial.aeval x (MvPolynomial.esymm (Fin n) K (n - j)) * z ^ j -
        (-1 : K) ^ (n - j) * MvPolynomial.aeval y (MvPolynomial.esymm (Fin n) K (n - j)) * z ^ j =
      (-1 : K) ^ (n - j) *
        (MvPolynomial.aeval x (MvPolynomial.esymm (Fin n) K (n - j)) -
          MvPolynomial.aeval y (MvPolynomial.esymm (Fin n) K (n - j))) * z ^ j := by ring
  rw [hsub, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
  exact (mul_le_mul (hesymm (n - j) (Nat.sub_le n j)) (pow_le_one₀ (norm_nonneg z) hz)
    (pow_nonneg (norm_nonneg z) j) hδ).trans_eq (mul_one δ)

/-- Ultrametric invariance of unit polynomial sublevel sets under power-sum perturbation: if
`x, y : Fin n → K` lie in the unit ball, `‖(k : K)‖ = 1` for `1 ≤ k ≤ n`, and their first `n`
power sums agree within `δ ≥ 0`, then `splitMonicPoly x` and `splitMonicPoly y` have the exact
same sublevel set at level `δ` inside `{z : K | ‖z‖ ≤ 1}`. -/
theorem splitMonicPoly_unitSublevel_eq_of_psum_ultrametric
    (hchar : ∀ k : ℕ, 1 ≤ k → k ≤ n → ‖(k : K)‖ = 1)
    {x y : Fin n → K} (hx : ∀ i : Fin n, ‖x i‖ ≤ 1) (hy : ∀ i : Fin n, ‖y i‖ ≤ 1)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hpsum : ∀ j : Fin n, ‖(∑ i : Fin n, x i ^ ((j : ℕ) + 1)) -
      (∑ i : Fin n, y i ^ ((j : ℕ) + 1))‖ ≤ δ) :
    {z : K | ‖z‖ ≤ 1 ∧ ‖(splitMonicPoly x).eval z‖ ≤ δ} =
      {z : K | ‖z‖ ≤ 1 ∧ ‖(splitMonicPoly y).eval z‖ ≤ δ} := by
  have heval : ∀ z : K, ‖z‖ ≤ 1 → ‖(splitMonicPoly x).eval z - (splitMonicPoly y).eval z‖ ≤ δ :=
    fun z hz ↦ eval_splitMonicPoly_norm_sub_le_ultrametric hδ
      (fun k _ ↦ esymm_norm_sub_le_of_psum_ultrametric hchar hx hy hδ hpsum k) hz
  ext z
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun ⟨hz1, hzx⟩ ↦ ⟨hz1, ?_⟩, fun ⟨hz1, hzy⟩ ↦ ⟨hz1, ?_⟩⟩
  · have htri : ‖(splitMonicPoly y).eval z‖ ≤ max ‖(splitMonicPoly x).eval z‖
        ‖(splitMonicPoly x).eval z - (splitMonicPoly y).eval z‖ := by
      simpa [add_sub_cancel, norm_sub_rev] using
        IsUltrametricDist.norm_add_le_max ((splitMonicPoly x).eval z)
          ((splitMonicPoly y).eval z - (splitMonicPoly x).eval z)
    exact htri.trans (max_le hzx (heval z hz1))
  · have htri : ‖(splitMonicPoly x).eval z‖ ≤ max ‖(splitMonicPoly y).eval z‖
        ‖(splitMonicPoly x).eval z - (splitMonicPoly y).eval z‖ := by
      simpa [add_sub_cancel] using
        IsUltrametricDist.norm_add_le_max ((splitMonicPoly y).eval z)
          ((splitMonicPoly x).eval z - (splitMonicPoly y).eval z)
    exact htri.trans (max_le hzy (heval z hz1))

end UltrametricGirardNewton

section ArchimedeanGirardNewton

/-- Explicit degree-only amplification base `(n + 1) * (n + 2 ^ n)` for the general normed-field
Girard–Newton perturbation bound. -/
def girardNewtonBase (n : ℕ) : ℝ :=
  ((n : ℝ) + 1) * ((n : ℝ) + (2 : ℝ) ^ n)

/-- Unfolding identity for `girardNewtonBase`. -/
theorem girardNewtonBase_def (n : ℕ) :
    girardNewtonBase n = ((n : ℝ) + 1) * ((n : ℝ) + (2 : ℝ) ^ n) := rfl

/-- `girardNewtonBase n` is always at least `1`. -/
theorem one_le_girardNewtonBase (n : ℕ) : 1 ≤ girardNewtonBase n := by
  rw [girardNewtonBase]
  have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  nlinarith

/-- Explicit degree-only constant `girardNewtonBase n ^ n` bounding elementary-symmetric
perturbations in terms of power-sum perturbations over general normed fields. -/
def girardNewtonConst (n : ℕ) : ℝ :=
  girardNewtonBase n ^ n

/-- Unfolding identity for `girardNewtonConst`. -/
theorem girardNewtonConst_def (n : ℕ) :
    girardNewtonConst n = girardNewtonBase n ^ n := rfl

/-- `girardNewtonConst n` is always at least `1`. -/
theorem one_le_girardNewtonConst (n : ℕ) : 1 ≤ girardNewtonConst n :=
  one_le_pow₀ (one_le_girardNewtonBase n)

variable {K : Type*} [NormedField K] {n : ℕ}

private lemma norm_aeval_esymm_le_two_pow {y : Fin n → K} (hy : ∀ i : Fin n, ‖y i‖ ≤ 1) (m : ℕ) :
    ‖MvPolynomial.aeval y (MvPolynomial.esymm (Fin n) K m)‖ ≤ (2 : ℝ) ^ n := by
  rw [MvPolynomial.esymm, map_sum]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ t ∈ Finset.powersetCard m (Finset.univ : Finset (Fin n)),
      ‖MvPolynomial.aeval y (∏ i ∈ t, (MvPolynomial.X i : MvPolynomial (Fin n) K))‖ ≤ (1 : ℝ) := by
    intro t _
    simp only [map_prod, MvPolynomial.aeval_X, norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ hy i
  refine (Finset.sum_le_card_nsmul _ _ 1 hterm).trans ?_
  rw [nsmul_eq_mul, mul_one, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  exact_mod_cast Nat.choose_le_two_pow n m

private lemma norm_sum_pow_le_nat {x : Fin n → K} (hx : ∀ i : Fin n, ‖x i‖ ≤ 1) (m : ℕ) :
    ‖∑ i : Fin n, x i ^ m‖ ≤ n := by
  refine (norm_sum_le _ _).trans ?_
  simpa using Finset.sum_le_card_nsmul Finset.univ (fun i : Fin n ↦ ‖x i ^ m‖) 1 fun i _ ↦ by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (hx i)

/-- General normed-field Girard–Newton bound: if `1 ≤ ‖(k : K)‖` for `1 ≤ k ≤ n`, `x, y : Fin n → K`
lie in the unit ball, and their first `n` power sums agree within `δ ≥ 0`, then every elementary
symmetric polynomial of `x` and `y` agrees within `girardNewtonConst n * δ`. -/
theorem esymm_norm_sub_le_of_psum
    (hchar : ∀ k : ℕ, 1 ≤ k → k ≤ n → 1 ≤ ‖(k : K)‖)
    {x y : Fin n → K} (hx : ∀ i : Fin n, ‖x i‖ ≤ 1) (hy : ∀ i : Fin n, ‖y i‖ ≤ 1)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hpsum : ∀ j : Fin n, ‖(∑ i : Fin n, x i ^ ((j : ℕ) + 1)) -
      (∑ i : Fin n, y i ^ ((j : ℕ) + 1))‖ ≤ δ)
    (k : ℕ) :
    ‖MvPolynomial.aeval x (MvPolynomial.esymm (Fin n) K k) -
      MvPolynomial.aeval y (MvPolynomial.esymm (Fin n) K k)‖ ≤ girardNewtonConst n * δ := by
  have hB1 : 1 ≤ girardNewtonBase n := one_le_girardNewtonBase n
  suffices hrec : ∀ m : ℕ, m ≤ n →
      ‖MvPolynomial.aeval x (MvPolynomial.esymm (Fin n) K m) -
        MvPolynomial.aeval y (MvPolynomial.esymm (Fin n) K m)‖ ≤
          girardNewtonBase n ^ m * δ by
    by_cases hkn : k ≤ n
    · exact (hrec k hkn).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB1 hkn) hδ)
    · rw [esymm_eq_zero_of_lt (Nat.lt_of_not_ge hkn)]
      simpa using mul_nonneg (zero_le_one.trans (one_le_girardNewtonConst n)) hδ
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hmn
    rcases eq_or_ne m 0 with rfl | hm0
    · simpa using hδ
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
      have hmul := congrArg norm (mul_aeval_esymm_sub_eq x y m)
      rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] at hmul
      let S := (antidiagonal m).filter fun a ↦ a.1 < m
      have hcard_S : (S.card : ℝ) ≤ (n : ℝ) + 1 := by
        have hc : S.card ≤ m + 1 := (Finset.card_filter_le _ _).trans
          (by rw [Finset.Nat.card_antidiagonal])
        exact_mod_cast hc.trans (Nat.add_le_add_right hmn 1)
      have hB_nonneg : 0 ≤ girardNewtonBase n ^ (m - 1) := pow_nonneg (zero_le_one.trans hB1) _
      have hbound : ‖MvPolynomial.aeval x (MvPolynomial.esymm (Fin n) K m) -
          MvPolynomial.aeval y (MvPolynomial.esymm (Fin n) K m)‖ ≤
          ∑ _a ∈ S, (((n : ℝ) + (2 : ℝ) ^ n) * girardNewtonBase n ^ (m - 1) * δ) := by
        refine (le_mul_of_one_le_left (norm_nonneg _) (hchar m hm1 hmn)).trans ?_
        rw [hmul]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha ↦ ?_)
        rw [Finset.mem_filter, mem_antidiagonal] at ha
        obtain ⟨hsum, ha1_lt⟩ := ha
        have ha1_le : a.1 ≤ m - 1 := by omega
        have ha2_pos : 1 ≤ a.2 := by omega
        let j : Fin n := ⟨a.2 - 1, by omega⟩
        have hj_eq : (j : ℕ) + 1 = a.2 := Nat.sub_add_cancel ha2_pos
        rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul]
        have hih := (ih a.1 ha1_lt (by omega)).trans
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB1 ha1_le) hδ)
        have hterm1 : ‖MvPolynomial.aeval x (MvPolynomial.esymm (Fin n) K a.1) -
            MvPolynomial.aeval y (MvPolynomial.esymm (Fin n) K a.1)‖ *
            ‖∑ i : Fin n, x i ^ a.2‖ ≤ (n : ℝ) * girardNewtonBase n ^ (m - 1) * δ :=
          (mul_le_mul hih (norm_sum_pow_le_nat hx a.2) (norm_nonneg _)
            (mul_nonneg hB_nonneg hδ)).trans_eq (by ring)
        have hterm2 : ‖MvPolynomial.aeval y (MvPolynomial.esymm (Fin n) K a.1)‖ *
            ‖(∑ i : Fin n, x i ^ a.2) - (∑ i : Fin n, y i ^ a.2)‖ ≤
            (2 : ℝ) ^ n * girardNewtonBase n ^ (m - 1) * δ := by
          have h1 : ‖MvPolynomial.aeval y (MvPolynomial.esymm (Fin n) K a.1)‖ *
              ‖(∑ i : Fin n, x i ^ a.2) - (∑ i : Fin n, y i ^ a.2)‖ ≤ (2 : ℝ) ^ n * δ :=
            mul_le_mul (norm_aeval_esymm_le_two_pow hy a.1) (hj_eq ▸ hpsum j)
              (norm_nonneg _) (by positivity)
          exact h1.trans (mul_le_mul_of_nonneg_right
            (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hB1 (n := m - 1))) hδ)
        linarith
      refine hbound.trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      calc
        (S.card : ℝ) * (((n : ℝ) + (2 : ℝ) ^ n) * girardNewtonBase n ^ (m - 1) * δ)
          ≤ ((n : ℝ) + 1) * (((n : ℝ) + (2 : ℝ) ^ n) * girardNewtonBase n ^ (m - 1) * δ) :=
            mul_le_mul_of_nonneg_right hcard_S
              (mul_nonneg (mul_nonneg (by positivity) hB_nonneg) hδ)
        _ = (girardNewtonBase n * girardNewtonBase n ^ (m - 1)) * δ := by
            rw [girardNewtonBase]; ring
        _ = girardNewtonBase n ^ m * δ := by
            rw [← pow_succ', Nat.sub_add_cancel hm1]

/-- General normed-field polynomial evaluation perturbation bound from power-sum proximity:
on any ball `‖z‖ ≤ R` (`1 ≤ R`), `‖(splitMonicPoly x).eval z - (splitMonicPoly y).eval z‖` is
at most `(n + 1) * girardNewtonConst n * R ^ n * δ`. -/
theorem eval_splitMonicPoly_norm_sub_le_of_psum
    (hchar : ∀ k : ℕ, 1 ≤ k → k ≤ n → 1 ≤ ‖(k : K)‖)
    {x y : Fin n → K} (hx : ∀ i : Fin n, ‖x i‖ ≤ 1) (hy : ∀ i : Fin n, ‖y i‖ ≤ 1)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hpsum : ∀ j : Fin n, ‖(∑ i : Fin n, x i ^ ((j : ℕ) + 1)) -
      (∑ i : Fin n, y i ^ ((j : ℕ) + 1))‖ ≤ δ)
    {R : ℝ} (hR : 1 ≤ R) {z : K} (hz : ‖z‖ ≤ R) :
    ‖(splitMonicPoly x).eval z - (splitMonicPoly y).eval z‖ ≤
      ((n : ℝ) + 1) * girardNewtonConst n * R ^ n * δ := by
  rw [eval_splitMonicPoly_eq_sum_esymm, eval_splitMonicPoly_eq_sum_esymm, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (girardNewtonConst n * R ^ n * δ) fun j hj ↦ ?_).trans ?_
  · rw [Finset.mem_range] at hj
    have hsub :
        (-1 : K) ^ (n - j) * MvPolynomial.aeval x (MvPolynomial.esymm (Fin n) K (n - j)) * z ^ j -
          (-1 : K) ^ (n - j) * MvPolynomial.aeval y (MvPolynomial.esymm (Fin n) K (n - j)) * z ^ j =
        (-1 : K) ^ (n - j) *
          (MvPolynomial.aeval x (MvPolynomial.esymm (Fin n) K (n - j)) -
            MvPolynomial.aeval y (MvPolynomial.esymm (Fin n) K (n - j))) * z ^ j := by ring
    rw [hsub, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
    have he := esymm_norm_sub_le_of_psum hchar hx hy hδ hpsum (n - j)
    have hzpow : ‖z‖ ^ j ≤ R ^ n :=
      (pow_le_pow_left₀ (norm_nonneg z) hz j).trans (pow_le_pow_right₀ hR (by omega))
    exact (mul_le_mul he hzpow (by positivity)
      (mul_nonneg (zero_le_one.trans (one_le_girardNewtonConst n)) hδ)).trans_eq (by ring)
  · rw [Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    ring_nf
    exact le_rfl

/-- Explicit degree-only dilation factor transferring inner Phong–Stein–Sturm balls of `x` into
dilated Phong–Stein–Sturm balls of `y` when their first `n` power sums agree within `ε`. -/
def pssTransferDilation (n : ℕ) : ℝ :=
  (2 : ℝ) ^ (2 * n) * (1 + ((n : ℝ) + 1) * girardNewtonConst n * (2 : ℝ) ^ n)

/-- Unfolding identity for `pssTransferDilation`. -/
theorem pssTransferDilation_def (n : ℕ) :
    pssTransferDilation n =
      (2 : ℝ) ^ (2 * n) * (1 + ((n : ℝ) + 1) * girardNewtonConst n * (2 : ℝ) ^ n) := rfl

/-- `pssTransferDilation n` is always at least `1`. -/
theorem one_le_pssTransferDilation (n : ℕ) : 1 ≤ pssTransferDilation n := by
  rw [pssTransferDilation]
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * n) := one_le_pow₀ (by norm_num)
  have h2 : (0 : ℝ) ≤ ((n : ℝ) + 1) * girardNewtonConst n * (2 : ℝ) ^ n := by
    have := one_le_girardNewtonConst n
    positivity
  nlinarith

/-- Over any normed `ℝ`-algebra field (such as `ℝ` or `ℂ`), every positive natural cast `1 ≤ k`
satisfies `1 ≤ ‖(k : K)‖`. -/
theorem one_le_norm_natCast_of_normedAlgebra [NormedAlgebra ℝ K] {k : ℕ} (hk : 1 ≤ k) :
    1 ≤ ‖(k : K)‖ := by
  have hcast : (k : K) = algebraMap ℝ K (k : ℝ) := (map_natCast (algebraMap ℝ K) k).symm
  rw [hcast, norm_algebraMap', Real.norm_natCast]
  exact_mod_cast hk

/-- Archimedean / normed-`ℝ`-algebra sublevel transfer: if `x, y : Fin n → K` lie in the unit ball
and their first `n` power sums agree within `ε` (`0 ≤ ε ≤ 1`), then the shrunk Phong–Stein–Sturm
balls `B(x j, 2 ^ (-n) * r_j(x, ε))` are covered by the `pssTransferDilation n`-dilated shrunk
balls `B(y j', pssTransferDilation n * (2 ^ (-n) * r_{j'}(y, ε)))`. -/
theorem closedBall_pssRadius_subset_iUnion_of_psum_normAlgebra [NormedAlgebra ℝ K]
    (hn : 1 ≤ n) {x y : Fin n → K} (hx : ∀ i : Fin n, ‖x i‖ ≤ 1) (hy : ∀ i : Fin n, ‖y i‖ ≤ 1)
    {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hpsum : ∀ j : Fin n, ‖(∑ i : Fin n, x i ^ ((j : ℕ) + 1)) -
      (∑ i : Fin n, y i ^ ((j : ℕ) + 1))‖ ≤ ε) :
    (⋃ j : Fin n, Metric.closedBall (x j) (((2 : ℝ) ^ n)⁻¹ * pssRadius x ε j)) ⊆
      ⋃ j' : Fin n,
        Metric.closedBall (y j')
          (pssTransferDilation n * (((2 : ℝ) ^ n)⁻¹ * pssRadius y ε j')) := by
  intro z hz
  have hzx : ‖(splitMonicPoly x).eval z‖ ≤ ε :=
    iUnion_closedBall_pssRadius_subset_sublevel x hε₀ hz
  have hz2 : ‖z‖ ≤ 2 := by
    simp only [Set.mem_iUnion, Metric.mem_closedBall, dist_eq_norm] at hz
    obtain ⟨j, hjz⟩ := hz
    have hr1 : pssRadius x ε j ≤ 1 := pssRadius_le_one x hε₀ hε₁ j
    have h2n : ((2 : ℝ) ^ n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    have hzx1 : ‖z - x j‖ ≤ 1 := hjz.trans ((mul_le_mul h2n hr1
      (pssRadius_nonneg x hε₀ j) zero_le_one).trans_eq (one_mul 1))
    have htri : ‖z‖ ≤ ‖z - x j‖ + ‖x j‖ := by
      simpa [sub_add_cancel] using norm_add_le (z - x j) (x j)
    linarith [hx j]
  let M : ℝ := 1 + ((n : ℝ) + 1) * girardNewtonConst n * (2 : ℝ) ^ n
  have hM_term : (0 : ℝ) ≤ ((n : ℝ) + 1) * girardNewtonConst n * (2 : ℝ) ^ n := by
    have := one_le_girardNewtonConst n
    positivity
  have hM1 : 1 ≤ M := by dsimp [M]; linarith
  have hdiff : ‖(splitMonicPoly x).eval z - (splitMonicPoly y).eval z‖ ≤
      ((n : ℝ) + 1) * girardNewtonConst n * (2 : ℝ) ^ n * ε :=
    eval_splitMonicPoly_norm_sub_le_of_psum (fun k hk _ ↦ one_le_norm_natCast_of_normedAlgebra hk)
      hx hy hε₀ hpsum (by norm_num) hz2
  have hzy : ‖(splitMonicPoly y).eval z‖ ≤ M * ε := by
    have htri : ‖(splitMonicPoly y).eval z‖ ≤
        ‖(splitMonicPoly x).eval z‖ + ‖(splitMonicPoly x).eval z - (splitMonicPoly y).eval z‖ := by
      simpa [sub_sub_cancel] using
        norm_sub_le ((splitMonicPoly x).eval z)
          ((splitMonicPoly x).eval z - (splitMonicPoly y).eval z)
    exact (htri.trans (add_le_add hzx hdiff)).trans_eq (by dsimp [M]; ring)
  have hcov := sublevel_subset_iUnion_closedBall_pssRadius hn y (mul_nonneg (by linarith) hε₀) hzy
  simp only [Set.mem_iUnion, Metric.mem_closedBall, dist_eq_norm] at hcov ⊢
  obtain ⟨j', hj'⟩ := hcov
  refine ⟨j', hj'.trans ?_⟩
  calc
    (2 : ℝ) ^ n * pssRadius y (M * ε) j'
      ≤ (2 : ℝ) ^ n * (M * pssRadius y ε j') :=
        mul_le_mul_of_nonneg_left (pssRadius_mul_le y hε₀ hM1 j') (by positivity)
    _ = pssTransferDilation n * (((2 : ℝ) ^ n)⁻¹ * pssRadius y ε j') := by
        rw [pssTransferDilation, two_mul, pow_add]
        dsimp [M]
        field_simp

end ArchimedeanGirardNewton

end GirardNewton

/-! ### 2. Nonarchimedean local field specializations -/

section LocalField

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {n : ℕ}

/-- In a nonarchimedean local field `K`, every positive natural number `1 ≤ k < residueChar K`
has normalized absolute value `1`. -/
theorem normalizedAbsoluteValue_natCast_eq_one_of_lt_residueChar {k : ℕ} (hk₀ : 1 ≤ k)
    (hk : k < residueChar K) :
    normalizedAbsoluteValue K (k : K) = 1 := by
  have hndvd : ¬ ringChar 𝓀[K] ∣ k := by
    rw [ringChar_residueField_eq_residueChar]
    exact Nat.not_dvd_of_pos_of_lt hk₀ hk
  have hres : ((k : 𝒪[K]) : K) = (k : K) := rfl
  have hu : IsUnit (k : 𝒪[K]) := by
    refine (IsLocalRing.residue_ne_zero_iff_isUnit (k : 𝒪[K])).mp ?_
    rw [map_natCast]
    exact fun h0 ↦ hndvd ((ringChar.spec 𝓀[K] k).mp h0)
  obtain ⟨u, hu_eq⟩ := hu
  rw [← hres, ← hu_eq]
  exact normalizedAbsoluteValue_coe_unit u

/-- Under `normalizedNormedField K`, every positive natural number `1 ≤ k < residueChar K` has
norm `1`. -/
theorem norm_natCast_eq_one_of_lt_residueChar {k : ℕ} (hk₀ : 1 ≤ k) (hk : k < residueChar K) :
    let _ := normalizedNormedField K
    ‖(k : K)‖ = 1 := by
  let _ := normalizedNormedField K
  dsimp only
  rw [normalizedNormedField_norm_def]
  exact_mod_cast normalizedAbsoluteValue_natCast_eq_one_of_lt_residueChar hk₀ hk

/-- Phong–Stein–Sturm radius `r_j(ξ; ε)` on a nonarchimedean local field `K` equipped with its
normalized absolute value. -/
def localPssRadius (ξ : Fin n → K) (ε : ℝ) (j : Fin n) : ℝ :=
  let _ := normalizedNormedField K
  pssRadius ξ ε j

/-- Unfolding bridge identifying `localPssRadius` with `pssRadius` under
`normalizedNormedField K`. -/
theorem localPssRadius_def (ξ : Fin n → K) (ε : ℝ) (j : Fin n) :
    localPssRadius ξ ε j =
      (let _ := normalizedNormedField K; pssRadius ξ ε j) := rfl

/-- Self-referential Phong–Stein–Sturm root cluster around `ξ j` on a nonarchimedean local field
`K` equipped with its normalized absolute value. -/
def localPssCluster (ξ : Fin n → K) (ε : ℝ) (j : Fin n) : Finset (Fin n) :=
  let _ := normalizedNormedField K
  pssCluster ξ ε j

/-- Unfolding bridge identifying `localPssCluster` with `pssCluster` under
`normalizedNormedField K`. -/
theorem localPssCluster_def (ξ : Fin n → K) (ε : ℝ) (j : Fin n) :
    localPssCluster ξ ε j =
      (let _ := normalizedNormedField K; pssCluster ξ ε j) := rfl

@[simp, grind =]
theorem mem_localPssCluster {ξ : Fin n → K} {ε : ℝ} {j i : Fin n} :
    i ∈ localPssCluster ξ ε j ↔
      (normalizedAbsoluteValue K (ξ j - ξ i) : ℝ) ≤ localPssRadius ξ ε j := by
  let _ := normalizedNormedField K
  simp [localPssCluster, localPssRadius, normalizedNormedField_norm_def]

/-- Positivity of `localPssRadius ξ ε j` for `0 < ε`. -/
theorem localPssRadius_pos (ξ : Fin n → K) {ε : ℝ} (hε : 0 < ε) (j : Fin n) :
    0 < localPssRadius ξ ε j := by
  let _ := normalizedNormedField K
  exact pssRadius_pos ξ hε j

/-- Nonnegativity of `localPssRadius ξ ε j` for `0 ≤ ε`. -/
theorem localPssRadius_nonneg (ξ : Fin n → K) {ε : ℝ} (hε : 0 ≤ ε) (j : Fin n) :
    0 ≤ localPssRadius ξ ε j := by
  let _ := normalizedNormedField K
  exact pssRadius_nonneg ξ hε j

/-- Coarse-scale bound `localPssRadius ξ ε j ≤ ε ^ (n⁻¹)` on a nonarchimedean local field `K`. -/
theorem localPssRadius_le_rpow_inv (ξ : Fin n → K) (ε : ℝ) (j : Fin n) :
    localPssRadius ξ ε j ≤ ε ^ ((n : ℝ)⁻¹) := by
  let _ := normalizedNormedField K
  exact pssRadius_le_rpow_inv ξ ε j

/-- Exact self-referential formula for `localPssRadius ξ ε j` on a nonarchimedean local field
`K`. -/
theorem localPssRadius_eq_localPssCluster_term (ξ : Fin n → K) {ε : ℝ} (hε : 0 ≤ ε) (j : Fin n) :
    localPssRadius ξ ε j =
      (ε / ∏ i ∈ Finset.univ \ localPssCluster ξ ε j,
        (normalizedAbsoluteValue K (ξ j - ξ i) : ℝ)) ^
          (((localPssCluster ξ ε j).card : ℝ)⁻¹) := by
  let _ := normalizedNormedField K
  simpa [localPssRadius, localPssCluster, normalizedNormedField_norm_def] using
    pssRadius_eq_pssCluster_term ξ hε j

/-- Cleared-exponent self-referential identity for `localPssRadius ξ ε j` on a nonarchimedean
local field `K`. -/
theorem localPssRadius_pow_mul_prod_eq (ξ : Fin n → K) {ε : ℝ} (hε : 0 ≤ ε) (j : Fin n) :
    localPssRadius ξ ε j ^ (localPssCluster ξ ε j).card *
        (∏ i ∈ Finset.univ \ localPssCluster ξ ε j,
          (normalizedAbsoluteValue K (ξ j - ξ i) : ℝ)) = ε := by
  let _ := normalizedNormedField K
  simpa [localPssRadius, localPssCluster, normalizedNormedField_norm_def] using
    pssRadius_pow_mul_prod_eq ξ hε j

/-- Phong–Stein–Sturm sublevel set decomposition over the ring of integers `𝒪[K]` of any
nonarchimedean local field `K`: for `1 ≤ n`, roots `ξ j ∈ 𝒪[K]`, and `0 ≤ ε ≤ 1`,
`{z ∈ 𝒪[K] | |P_ξ(z)|_K ≤ ε} = ⋃ j, {z : K | |z - ξ j|_K ≤ localPssRadius ξ ε j}`. -/
theorem splitMonicPoly_integerSublevel_eq_iUnion (hn : 1 ≤ n) {ξ : Fin n → K}
    (hξ : ∀ j : Fin n, ξ j ∈ 𝒪[K]) {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) :
    {z : K | z ∈ 𝒪[K] ∧
        (normalizedAbsoluteValue K ((splitMonicPoly ξ).eval z) : ℝ) ≤ ε} =
      ⋃ j : Fin n, {z : K | (normalizedAbsoluteValue K (z - ξ j) : ℝ) ≤ localPssRadius ξ ε j} := by
  let _ := normalizedNormedField K
  have _ := normalizedNormedField_isUltrametricDist K
  have hmem_int : ∀ x : K, x ∈ 𝒪[K] ↔ ‖x‖ ≤ 1 := by
    intro x
    rw [mem_integer_iff_normalizedAbsoluteValue_le_one, normalizedNormedField_norm_def]
    exact_mod_cast Iff.rfl
  have hξ_norm : ∀ j : Fin n, ‖ξ j‖ ≤ 1 := fun j ↦ (hmem_int (ξ j)).mp (hξ j)
  simpa [hmem_int, normalizedNormedField_norm_def, localPssRadius] using
    splitMonicPoly_unitSublevel_eq_iUnion hn hξ_norm hε₀ hε₁

/-- Elementary symmetric polynomial proximity from power-sum proximity over any nonarchimedean
local field `K` with `n < residueChar K`. -/
theorem esymm_normalizedAbsoluteValue_sub_le_of_psum (hn_char : n < residueChar K)
    {x y : Fin n → K} (hx : ∀ i : Fin n, x i ∈ 𝒪[K]) (hy : ∀ i : Fin n, y i ∈ 𝒪[K])
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hpsum : ∀ j : Fin n,
      (normalizedAbsoluteValue K
        ((∑ i : Fin n, x i ^ ((j : ℕ) + 1)) - (∑ i : Fin n, y i ^ ((j : ℕ) + 1))) : ℝ) ≤ δ)
    (k : ℕ) :
    (normalizedAbsoluteValue K
      (MvPolynomial.aeval x (MvPolynomial.esymm (Fin n) K k) -
        MvPolynomial.aeval y (MvPolynomial.esymm (Fin n) K k)) : ℝ) ≤ δ := by
  let _ := normalizedNormedField K
  have _ := normalizedNormedField_isUltrametricDist K
  have hchar : ∀ m : ℕ, 1 ≤ m → m ≤ n → ‖(m : K)‖ = 1 :=
    fun m hm1 hmn ↦ norm_natCast_eq_one_of_lt_residueChar hm1 (hmn.trans_lt hn_char)
  have hx' : ∀ i : Fin n, ‖x i‖ ≤ 1 := fun i ↦ by
    rw [normalizedNormedField_norm_def]
    exact_mod_cast (mem_integer_iff_normalizedAbsoluteValue_le_one (x i)).mp (hx i)
  have hy' : ∀ i : Fin n, ‖y i‖ ≤ 1 := fun i ↦ by
    rw [normalizedNormedField_norm_def]
    exact_mod_cast (mem_integer_iff_normalizedAbsoluteValue_le_one (y i)).mp (hy i)
  have hpsum' : ∀ j : Fin n,
      ‖(∑ i : Fin n, x i ^ ((j : ℕ) + 1)) - (∑ i : Fin n, y i ^ ((j : ℕ) + 1))‖ ≤ δ := by
    intro j
    rw [normalizedNormedField_norm_def]
    exact hpsum j
  simpa [normalizedNormedField_norm_def] using
    esymm_norm_sub_le_of_psum_ultrametric hchar hx' hy' hδ hpsum' k

/-- Exact equality of integer polynomial sublevel sets over any nonarchimedean local field `K`
with `n < residueChar K` when the first `n` power sums of `x, y ∈ (𝒪[K])^n` agree within `δ ≥ 0`. -/
theorem splitMonicPoly_integerSublevel_eq_of_psum (hn_char : n < residueChar K)
    {x y : Fin n → K} (hx : ∀ i : Fin n, x i ∈ 𝒪[K]) (hy : ∀ i : Fin n, y i ∈ 𝒪[K])
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hpsum : ∀ j : Fin n,
      (normalizedAbsoluteValue K
        ((∑ i : Fin n, x i ^ ((j : ℕ) + 1)) - (∑ i : Fin n, y i ^ ((j : ℕ) + 1))) : ℝ) ≤ δ) :
    {z : K | z ∈ 𝒪[K] ∧
        (normalizedAbsoluteValue K ((splitMonicPoly x).eval z) : ℝ) ≤ δ} =
      {z : K | z ∈ 𝒪[K] ∧
        (normalizedAbsoluteValue K ((splitMonicPoly y).eval z) : ℝ) ≤ δ} := by
  let _ := normalizedNormedField K
  have _ := normalizedNormedField_isUltrametricDist K
  have hchar : ∀ m : ℕ, 1 ≤ m → m ≤ n → ‖(m : K)‖ = 1 :=
    fun m hm1 hmn ↦ norm_natCast_eq_one_of_lt_residueChar hm1 (hmn.trans_lt hn_char)
  have hmem_int : ∀ z : K, z ∈ 𝒪[K] ↔ ‖z‖ ≤ 1 := by
    intro z
    rw [mem_integer_iff_normalizedAbsoluteValue_le_one, normalizedNormedField_norm_def]
    exact_mod_cast Iff.rfl
  have hx' : ∀ i : Fin n, ‖x i‖ ≤ 1 := fun i ↦ (hmem_int (x i)).mp (hx i)
  have hy' : ∀ i : Fin n, ‖y i‖ ≤ 1 := fun i ↦ (hmem_int (y i)).mp (hy i)
  have hpsum' : ∀ j : Fin n,
      ‖(∑ i : Fin n, x i ^ ((j : ℕ) + 1)) - (∑ i : Fin n, y i ^ ((j : ℕ) + 1))‖ ≤ δ := by
    intro j
    rw [normalizedNormedField_norm_def]
    exact hpsum j
  simpa [hmem_int, normalizedNormedField_norm_def] using
    splitMonicPoly_unitSublevel_eq_of_psum_ultrametric hchar hx' hy' hδ hpsum'

end LocalField

end

end Papers.arxiv_2203_13644
