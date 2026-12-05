module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clemens Heuberger, Sarah J. Selkirk,
   Stephan Wagner, "Enumeration of Generalized Dyck Paths Based on the Height of Down-Steps
   Modulo $k$", arXiv:2204.14023 (v1), https://arxiv.org/abs/2204.14023, DOI:
   https://doi.org/10.37236/11218. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Analytic.LagrangeInversion
public import Papers.arxiv_2204_14023.Decomposition
public import Papers.arxiv_2204_14023.DoubleMarkedBijection
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basic

import Mathlib.Data.Fintype.BigOperators
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Cauchy

/-!
# Main Enumeration Formula, Schur-Positivity, and OEIS A002740 Closed Form

This module formalizes Proposition 2, Theorem 3 (the main enumeration formula), the remark on
Schur-positivity, the verification of Table 2, and the closed-form OEIS A002740 evaluation for
`arXiv:2204.14023v1` under standard Lean axioms.

Starting from the functional equations for the multivariate generating series `genSeries` proved
in `Decomposition`, we identify `X * genSeries R k (k - 1)` with `PowerSeries.lagrangeSeries` of
`lagrangeKernel R k` and express `genSeries R k t` by substitution into `upperKernel R k t`.
Lagrange inversion (`PowerSeries.nsmul_coeff_succ_lagrangeSeries` and
`PowerSeries.nsmul_coeff_succ_subst_lagrangeSeries`) yields both the symmetric $t = k - 1$ formula
(Proposition 2) and the general $0 \le t < k$ enumeration formula (Theorem 3), stated in cleared-
denominator, exact natural-number division, and rational forms together with the $n = 0$ boundary
evaluation. Combining Lagrange inversion with the Cauchy identity
(`TauCeti.mk_sum_aeval_schurPoly_mul_aeval_schurPoly`) establishes the Schur-positivity expansion
of `[z^n] F_{k-1}`. Finally, we verify all 45 entries and row sums of Table 2 ($k = 3, n = 4$) and
derive the OEIS A002740 closed form $\frac{n - 2}{2}\binom{2n - 2}{n}$ for both
$\#\mathcal{K}_{2, 0}^n(2, n - 2)$ and the total valley-index sum over classical Dyck words.

## Main declarations

- `Papers.arxiv_2204_14023.X_mul_genSeries_pred_eq_lagrangeSeries`,
  `Papers.arxiv_2204_14023.genSeries_eq_subst_lagrangeSeries`,
  `Papers.arxiv_2204_14023.coeff_geomFactor_pow`,
  `Papers.arxiv_2204_14023.derivative_geomFactor`: Lagrange inversion bridge and geometric-factor
  power and derivative formulas.
- `Papers.arxiv_2204_14023.mul_card_pathsWithModCounts_pred`,
  `Papers.arxiv_2204_14023.dvd_prod_choose_pred`,
  `Papers.arxiv_2204_14023.card_pathsWithModCounts_pred`,
  `Papers.arxiv_2204_14023.cast_card_pathsWithModCounts_pred`: Proposition 2 enumeration for
  $t = k - 1$.
- `Papers.arxiv_2204_14023.upperIndices`, `Papers.arxiv_2204_14023.lowerIndices`,
  `Papers.arxiv_2204_14023.mul_card_pathsWithModCounts_eq`,
  `Papers.arxiv_2204_14023.dvd_mul_prod_choose_pathsWithModCounts`,
  `Papers.arxiv_2204_14023.card_pathsWithModCounts_eq`,
  `Papers.arxiv_2204_14023.cast_card_pathsWithModCounts_eq`,
  `Papers.arxiv_2204_14023.card_pathsWithModCounts_zero`: Theorem 3 enumeration for general
  $0 \le t < k$ and its $n = 0$ boundary companion.
- `Papers.arxiv_2204_14023.nsmul_coeff_genSeries_pred_eq_sum_schurPoly`,
  `Papers.arxiv_2204_14023.coeff_genSeries_pred_eq_sum_schurPoly`,
  `Papers.arxiv_2204_14023.schurCoeff_pred_nonneg`: Schur-positivity expansion of
  `[z^n] F_{k-1}` in terms of `TauCeti.schurPoly` and `TauCeti.BoundedSSYT`.
- `Papers.arxiv_2204_14023.table2Tuples`, `Papers.arxiv_2204_14023.table2_row_zero`,
  `Papers.arxiv_2204_14023.table2_row_one`, `Papers.arxiv_2204_14023.table2_row_two`,
  `Papers.arxiv_2204_14023.table2_row_sums`: concrete verification of Table 2 ($k = 3, n = 4$).
- `Papers.arxiv_2204_14023.card_pathsWithModCounts_two_zero_two`,
  `Papers.arxiv_2204_14023.cast_card_pathsWithModCounts_two_zero_two`,
  `Papers.arxiv_2204_14023.card_pathsWithModCounts_two_zero_two_eq_ite`,
  `Papers.arxiv_2204_14023.sum_valleyIndexSum_eq_a002740`,
  `Papers.arxiv_2204_14023.sum_valleyIndexSum_eq_zero_of_lt`: OEIS A002740 closed form and
  connection to `valleyIndexSum`.

## Source correspondence

- `modk.tex` (lines 343–538, Proposition 2
  , Equation ):
  `X_mul_genSeries_pred_eq_lagrangeSeries`, `mul_card_pathsWithModCounts_pred`,
  `dvd_prod_choose_pred`, `card_pathsWithModCounts_pred`, `cast_card_pathsWithModCounts_pred`.
- `modk.tex` (lines 225–233 and 540–600, Theorem 3
  , Equation ): `genSeries_eq_subst_lagrangeSeries`,
  `upperIndices`, `lowerIndices`, `mul_card_pathsWithModCounts_eq`,
  `dvd_mul_prod_choose_pathsWithModCounts`, `card_pathsWithModCounts_eq`,
  `cast_card_pathsWithModCounts_eq`, `card_pathsWithModCounts_zero`.
- `modk.tex` (lines 602–621, Table 2
  ): `table2Tuples`, `table2_row_zero`, `table2_row_one`,
  `table2_row_two`, `table2_row_sums`.
- `modk.tex` (lines 623–644, Remark on Schur-positivity):
  `nsmul_coeff_genSeries_pred_eq_sum_schurPoly`, `coeff_genSeries_pred_eq_sum_schurPoly`,
  `schurCoeff_pred_nonneg`.
- `modk.tex` (lines 743–746, OEIS A002740 closed form):
  `card_pathsWithModCounts_two_zero_two`, `cast_card_pathsWithModCounts_two_zero_two`,
  `card_pathsWithModCounts_two_zero_two_eq_ite`, `sum_valleyIndexSum_eq_a002740`,
  `sum_valleyIndexSum_eq_zero_of_lt`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_14023

open scoped Finset PowerSeries

/-! ### 1. Power-series and Lagrange inversion helpers -/

/-- The shifted generating series $z F_{k-1}(\bar{x})$ equals the unique Lagrange inversion series
of the kernel $\Phi(s) = \prod_{i=1}^k (1 - x_i s)^{-1}$ for `1 ≤ k`. -/
theorem X_mul_genSeries_pred_eq_lagrangeSeries (R : Type*) [CommRing R] {k : ℕ} (hk : 1 ≤ k) :
    PowerSeries.X * genSeries R k (k - 1) =
      PowerSeries.lagrangeSeries (lagrangeKernel R k) (by simp) := by
  rw [PowerSeries.eq_lagrangeSeries_iff]
  exact ⟨by simp [PowerSeries.constantCoeff_X], X_mul_genSeries_pred_eq R hk⟩

/-- For `t < k`, the generating series $F_t(\bar{x})$ is obtained by substituting the Lagrange
inversion series of `lagrangeKernel R k` into `upperKernel R k t`. -/
theorem genSeries_eq_subst_lagrangeSeries (R : Type*) [CommRing R] {k t : ℕ} (ht : t < k) :
    genSeries R k t =
      (upperKernel R k t).subst (PowerSeries.lagrangeSeries (lagrangeKernel R k) (by simp)) := by
  rw [← X_mul_genSeries_pred_eq_lagrangeSeries R (by omega : 1 ≤ k)]
  exact genSeries_eq_subst_upperKernel R ht

private lemma sum_range_choose_add (r m : ℕ) :
    ∑ a ∈ Finset.range (m + 1), (r + a).choose a = (r + 1 + m).choose m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, show r + (m + 1) = r + 1 + m by omega,
      show r + 1 + (m + 1) = (r + 1 + m) + 1 by omega]
    exact (Nat.choose_succ_succ (r + 1 + m) m).symm

/-- Coefficient extraction for positive integer powers of $(1 - x_i s)^{-1}$:
$[s^m](1 - x_i s)^{-N} = \binom{N - 1 + m}{m} x_i^m$ for `1 ≤ N`. -/
theorem coeff_geomFactor_pow (R : Type*) [CommRing R] {k : ℕ} (i : Fin k) {N : ℕ} (hN : 1 ≤ N)
    (m : ℕ) :
    PowerSeries.coeff m (geomFactor R i ^ N) =
      MvPolynomial.C (((N - 1 + m).choose m : R)) * MvPolynomial.X i ^ m := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hN
  clear hN
  induction r generalizing m with
  | zero =>
    simp
  | succ r ih =>
    rw [pow_succ, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ PowerSeries.coeff a (geomFactor R i ^ (r + 1)) *
        PowerSeries.coeff b (geomFactor R i))]
    have hterm (a : ℕ) (ha : a ∈ Finset.range (m + 1)) :
        PowerSeries.coeff a (geomFactor R i ^ (r + 1)) *
            PowerSeries.coeff (m - a) (geomFactor R i) =
          MvPolynomial.C (((r + a).choose a : R)) * MvPolynomial.X i ^ m := by
      rw [ih a, Nat.add_sub_cancel, coeff_geomFactor, mul_assoc, ← pow_add]
      have hle : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      rw [Nat.add_sub_of_le hle]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← map_sum]
    have hcast : (∑ a ∈ Finset.range (m + 1), ((r + a).choose a : R)) =
        (((r + 1 + m).choose m : ℕ) : R) := by
      rw [← Nat.cast_sum, sum_range_choose_add r m]
    simpa [Nat.add_sub_cancel] using
      congrArg (fun c ↦ MvPolynomial.C c * MvPolynomial.X i ^ m) hcast

private lemma coeff_geomFactor_pow_eq_monomial (R : Type*) [CommRing R] {k : ℕ} (i : Fin k)
    {N : ℕ} (hN : 1 ≤ N) (m : ℕ) :
    PowerSeries.coeff m (geomFactor R i ^ N) =
      MvPolynomial.monomial (Finsupp.single i m) (((N - 1 + m).choose m : R)) := by
  rw [coeff_geomFactor_pow R i hN m, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial,
    mul_one]

/-- Formal derivative of the geometric factor $(1 - x_i s)^{-1}$:
$\frac{d}{ds}(1 - x_i s)^{-1} = x_i (1 - x_i s)^{-2}$. -/
theorem derivative_geomFactor (R : Type*) [CommRing R] {k : ℕ} (i : Fin k) :
    d⁄dX (geomFactor R i) =
      PowerSeries.C (MvPolynomial.X i : MvPolynomial (Fin k) R) * geomFactor R i ^ 2 := by
  refine PowerSeries.ext fun m ↦ ?_
  rw [PowerSeries.coeff_derivative, coeff_geomFactor, PowerSeries.coeff_C_mul,
    coeff_geomFactor_pow R i (by decide : 1 ≤ 2) m]
  have hch : (2 - 1 + m).choose m = m + 1 := by
    rw [show 2 - 1 + m = m + 1 by omega, Nat.choose_succ_self_right]
  rw [hch, pow_succ', MvPolynomial.C_eq_natCast]
  push_cast
  ring

private lemma coeff_coeff_prod_single_monomial (R : Type*) [CommRing R] {k : ℕ}
    (F : Fin k → PowerSeries (MvPolynomial (Fin k) R)) (c : Fin k → ℕ → R)
    (hF : ∀ i m, PowerSeries.coeff m (F i) = MvPolynomial.monomial (Finsupp.single i m) (c i m))
    (s : Finset (Fin k)) :
    ∀ (n : ℕ) (d : Fin k →₀ ℕ),
      (PowerSeries.coeff n (∏ i ∈ s, F i)).coeff d =
        if ∑ i ∈ s, d i = n ∧ ∀ i ∉ s, d i = 0 then ∏ i ∈ s, c i (d i) else 0 := by
  classical
  induction s using Finset.induction with
  | empty =>
    intro n d
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [Finset.prod_empty, PowerSeries.coeff_one, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
        MvPolynomial.coeff_one]
      have hiff : (0 = d) ↔
          (∑ i ∈ (∅ : Finset (Fin k)), d i = 0 ∧ ∀ i ∉ (∅ : Finset (Fin k)), d i = 0) := by
        simp only [Finset.sum_empty, true_and, Finset.notMem_empty, not_false_eq_true, forall_const]
        exact ⟨fun h i ↦ by simp [← h], fun h ↦ by ext i; exact (h i).symm⟩
      by_cases h0 : (0 : Fin k →₀ ℕ) = d
      · rw [ite_eq_left_iff.mpr (fun h ↦ (h h0).elim),
          ite_eq_left_iff.mpr (fun h ↦ (h (hiff.mp h0)).elim), Finset.prod_empty]
      · rw [ite_eq_right_iff.mpr (fun h ↦ (h0 h).elim),
          ite_eq_right_iff.mpr (fun h ↦ (h0 (hiff.mpr h)).elim)]
    · rw [Finset.prod_empty, PowerSeries.coeff_one, ite_eq_right_iff.mpr (fun h ↦ (hn.ne' h).elim),
        AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      refine (ite_eq_right_iff.mpr ?_).symm
      rintro ⟨hsum, _⟩
      simp only [Finset.sum_empty] at hsum
      exact (hn.ne hsum).elim
  | @insert j s hj ih =>
    intro n d
    rw [Finset.prod_insert hj, PowerSeries.coeff_mul, MvPolynomial.coeff_sum]
    have hterm (p : ℕ × ℕ) :
        (PowerSeries.coeff p.1 (F j) * PowerSeries.coeff p.2 (∏ i ∈ s, F i)).coeff d =
          if p.1 = d j ∧ ∑ i ∈ s, d i = p.2 ∧ ∀ i ∉ insert j s, d i = 0 then
            c j (d j) * ∏ i ∈ s, c i (d i)
          else 0 := by
      rw [hF j p.1, MvPolynomial.coeff_monomial_mul']
      have hle_iff (hle : Finsupp.single j p.1 ≤ d) :
          (∑ i ∈ s, (d - Finsupp.single j p.1) i = p.2 ∧
            ∀ i ∉ s, (d - Finsupp.single j p.1) i = 0) ↔
          (p.1 = d j ∧ ∑ i ∈ s, d i = p.2 ∧ ∀ i ∉ insert j s, d i = 0) := by
        have hdj_le : p.1 ≤ d j := by simpa using hle j
        constructor
        · rintro ⟨hsum, hzero⟩
          have hj0 : (d - Finsupp.single j p.1) j = 0 := hzero j hj
          simp only [Finsupp.tsub_apply, Finsupp.single_eq_same] at hj0
          refine ⟨by omega, ?_, ?_⟩
          · rw [← hsum]
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
            simp [Finsupp.single_eq_of_ne hij]
          · intro i hi
            have his : i ∉ s := fun h ↦ hi (Finset.mem_insert_of_mem h)
            have hij : i ≠ j := fun h ↦ hi (h ▸ Finset.mem_insert_self j s)
            simpa [Finsupp.single_eq_of_ne hij] using hzero i his
        · rintro ⟨hp1, hsum, hzero⟩
          refine ⟨?_, ?_⟩
          · rw [← hsum]
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
            simp [Finsupp.single_eq_of_ne hij]
          · intro i his
            by_cases hij : i = j
            · subst hij; simp [hp1]
            · have hni : i ∉ insert j s := by simp [Finset.mem_insert, hij, his]
              simp [Finsupp.single_eq_of_ne hij, hzero i hni]
      split_ifs with hle hcond hcond
      · rw [ih p.2 (d - Finsupp.single j p.1),
          ite_eq_left_iff.mpr (fun h ↦ (h ((hle_iff hle).mpr hcond)).elim), hcond.1]
        congr 1
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
        simp [Finsupp.single_eq_of_ne hij]
      · rw [ih p.2 (d - Finsupp.single j p.1),
          ite_eq_right_iff.mpr (fun h ↦ (hcond ((hle_iff hle).mp h)).elim), mul_zero]
      · exfalso
        apply hle
        intro i
        by_cases hij : i = j
        · subst hij; simp [hcond.1]
        · simp [Finsupp.single_eq_of_ne hij]
      · rfl
    simp_rw [hterm]
    split_ifs with hmain
    · rcases hmain with ⟨hsum, hzero⟩
      rw [Finset.sum_insert hj] at hsum
      have hmem : (d j, ∑ i ∈ s, d i) ∈ Finset.antidiagonal n := by
        rw [Finset.mem_antidiagonal]; exact hsum
      rw [Finset.sum_eq_single (d j, ∑ i ∈ s, d i)]
      · rw [ite_eq_left_iff.mpr (fun h ↦ (h ⟨rfl, rfl, hzero⟩).elim), Finset.prod_insert hj]
      · intro p _ hne
        refine ite_eq_right_iff.mpr ?_
        rintro ⟨hp1, hp2, _⟩
        exact (hne (Prod.ext hp1 hp2.symm)).elim
      · intro hnot; exact (hnot hmem).elim
    · refine Finset.sum_eq_zero fun p hp ↦ ?_
      refine ite_eq_right_iff.mpr ?_
      rintro ⟨hp1, hp2, hzero⟩
      rw [Finset.mem_antidiagonal] at hp
      exact (hmain ⟨by rw [Finset.sum_insert hj, ← hp1, hp2, hp], hzero⟩).elim

private lemma coeff_coeff_prod_geomFactor_pow (R : Type*) [CommRing R] {k : ℕ}
    (N : Fin k → ℕ) (hN : ∀ i, 1 ≤ N i) (n : ℕ) (d : Fin k →₀ ℕ) (hd : ∑ i : Fin k, d i = n) :
    (PowerSeries.coeff n (∏ i : Fin k, geomFactor R i ^ N i)).coeff d =
      ∏ i : Fin k, (((N i - 1 + d i).choose (d i) : R)) := by
  have h := coeff_coeff_prod_single_monomial R (fun i ↦ geomFactor R i ^ N i)
    (fun i m ↦ ((N i - 1 + m).choose m : R))
    (fun i m ↦ coeff_geomFactor_pow_eq_monomial R i (hN i) m) Finset.univ n d
  simpa [hd] using h

/-! ### 2. Proposition 2: Symmetric enumeration for $t = k - 1$ -/

/-- Cleared-denominator form of Proposition 2:
for `1 ≤ k` and `∑ i, a i = n`,
$(n + 1) \cdot |\mathcal{K}_{k, k-1}^n(a_1, \ldots, a_k)| = \prod_{i=1}^k \binom{n + a_i}{a_i}$. -/
theorem mul_card_pathsWithModCounts_pred {k : ℕ} (hk : 1 ≤ k) (n : ℕ) {a : Fin k → ℕ}
    (ha : ∑ i : Fin k, a i = n) :
    (n + 1) * #(GenDyckPath.pathsWithModCounts k (k - 1) n a) =
      ∏ i : Fin k, (n + a i).choose (a i) := by
  have hlag := PowerSeries.nsmul_coeff_succ_lagrangeSeries (lagrangeKernel ℤ k) (by simp) n
  rw [← X_mul_genSeries_pred_eq_lagrangeSeries ℤ hk, PowerSeries.coeff_succ_X_mul] at hlag
  have hcoeff := congrArg (fun p : MvPolynomial (Fin k) ℤ ↦
    p.coeff (Finsupp.equivFunOnFinite.symm a)) hlag
  rw [MvPolynomial.coeff_smul, coeff_coeff_genSeries, lagrangeKernel_def, ← Finset.prod_pow]
    at hcoeff
  have hprod := coeff_coeff_prod_geomFactor_pow ℤ (fun _ ↦ n + 1) (fun _ ↦ by omega) n
    (Finsupp.equivFunOnFinite.symm a) (by simpa using ha)
  rw [hprod] at hcoeff
  simp only [Nat.add_sub_cancel, nsmul_eq_mul] at hcoeff
  have hcast : (((n + 1) * #(GenDyckPath.pathsWithModCounts k (k - 1) n a) : ℕ) : ℤ) =
      ((∏ i : Fin k, (n + a i).choose (a i) : ℕ) : ℤ) := by
    push_cast
    simpa using hcoeff
  exact Int.ofNat.inj hcast

/-- Divisibility consequence of Proposition 2: `n + 1 ∣ ∏ i, (n + a i).choose (a i)` whenever
`1 ≤ k` and `∑ i, a i = n`. -/
theorem dvd_prod_choose_pred {k : ℕ} (hk : 1 ≤ k) (n : ℕ) {a : Fin k → ℕ}
    (ha : ∑ i : Fin k, a i = n) :
    n + 1 ∣ ∏ i : Fin k, (n + a i).choose (a i) :=
  ⟨#(GenDyckPath.pathsWithModCounts k (k - 1) n a), (mul_card_pathsWithModCounts_pred hk n ha).symm⟩

/-- Exact natural-number division form of Proposition 2:
$|\mathcal{K}_{k, k-1}^n(a_1, \ldots, a_k)| = \bigl(\prod_{i=1}^k \binom{n + a_i}{a_i}\bigr) /
(n + 1)$. -/
theorem card_pathsWithModCounts_pred {k : ℕ} (hk : 1 ≤ k) (n : ℕ) {a : Fin k → ℕ}
    (ha : ∑ i : Fin k, a i = n) :
    #(GenDyckPath.pathsWithModCounts k (k - 1) n a) =
      (∏ i : Fin k, (n + a i).choose (a i)) / (n + 1) := by
  rw [← mul_card_pathsWithModCounts_pred hk n ha, Nat.mul_div_cancel_left _ (Nat.succ_pos n)]

/-- Rational form of Proposition 2:
$|\mathcal{K}_{k, k-1}^n(a_1, \ldots, a_k)| = \frac{1}{n + 1} \prod_{i=1}^k
\binom{n + a_i}{a_i}$ in `ℚ`. -/
theorem cast_card_pathsWithModCounts_pred {k : ℕ} (hk : 1 ≤ k) (n : ℕ) {a : Fin k → ℕ}
    (ha : ∑ i : Fin k, a i = n) :
    (#(GenDyckPath.pathsWithModCounts k (k - 1) n a) : ℚ) =
      (1 / (n + 1 : ℚ)) * ∏ i : Fin k, ((n + a i).choose (a i) : ℚ) := by
  have h := congrArg (Nat.cast (R := ℚ)) (mul_card_pathsWithModCounts_pred hk n ha)
  push_cast at h
  have hpos : (n : ℚ) + 1 ≠ 0 := by positivity
  field_simp [hpos]
  linarith

/-! ### 3. Theorem 3: Main enumeration formula for general $0 \le t < k$ -/

/-- Upper residue indices $\{i \in \mathrm{Fin}\, k \mid k - t \le i + 1\}$, corresponding to the
$1$-based residues $k - t, \ldots, k$. -/
def upperIndices (k t : ℕ) : Finset (Fin k) :=
  Finset.univ.filter (fun i : Fin k ↦ k - t ≤ i.val + 1)

theorem upperIndices_def (k t : ℕ) :
    upperIndices k t = Finset.univ.filter (fun i : Fin k ↦ k - t ≤ i.val + 1) := by rfl

@[simp, grind =]
theorem mem_upperIndices {k t : ℕ} {i : Fin k} :
    i ∈ upperIndices k t ↔ k - t ≤ i.val + 1 := by
  simp [upperIndices_def]

/-- Lower residue indices $\{i \in \mathrm{Fin}\, k \mid i + 1 < k - t\}$, corresponding to the
$1$-based residues $1, \ldots, k - t - 1$. -/
def lowerIndices (k t : ℕ) : Finset (Fin k) :=
  Finset.univ.filter (fun i : Fin k ↦ i.val + 1 < k - t)

theorem lowerIndices_def (k t : ℕ) :
    lowerIndices k t = Finset.univ.filter (fun i : Fin k ↦ i.val + 1 < k - t) := by rfl

@[simp, grind =]
theorem mem_lowerIndices {k t : ℕ} {i : Fin k} :
    i ∈ lowerIndices k t ↔ i.val + 1 < k - t := by
  simp [lowerIndices_def]

private lemma disjoint_upperIndices_lowerIndices (k t : ℕ) :
    Disjoint (upperIndices k t) (lowerIndices k t) := by
  rw [Finset.disjoint_left]
  intro i hi hlo
  rw [mem_upperIndices] at hi
  rw [mem_lowerIndices] at hlo
  omega

private lemma upperIndices_union_lowerIndices (k t : ℕ) :
    upperIndices k t ∪ lowerIndices k t = Finset.univ := by
  ext i
  simp only [Finset.mem_union, mem_upperIndices, mem_lowerIndices, Finset.mem_univ, iff_true]
  omega

private lemma derivative_prod_geomFactor (R : Type*) [CommRing R] {k : ℕ} (s : Finset (Fin k)) :
    d⁄dX (∏ i ∈ s, geomFactor R i) =
      ∑ j ∈ s, PowerSeries.C (MvPolynomial.X j : MvPolynomial (Fin k) R) *
        geomFactor R j * ∏ i ∈ s, geomFactor R i := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, Derivation.leibniz, derivative_geomFactor R j, ih,
      Finset.sum_insert hj, smul_eq_mul, smul_eq_mul, Finset.mul_sum]
    have hrest :
        ∑ x ∈ s, geomFactor R j *
            (PowerSeries.C (MvPolynomial.X x : MvPolynomial (Fin k) R) *
              geomFactor R x * ∏ i ∈ s, geomFactor R i) =
          ∑ x ∈ s, PowerSeries.C (MvPolynomial.X x : MvPolynomial (Fin k) R) *
            geomFactor R x * (geomFactor R j * ∏ i ∈ s, geomFactor R i) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      ring
    rw [hrest]
    ring

private lemma derivative_upperKernel (R : Type*) [CommRing R] (k t : ℕ) :
    d⁄dX (upperKernel R k t) =
      ∑ j ∈ upperIndices k t,
        PowerSeries.C (MvPolynomial.X j : MvPolynomial (Fin k) R) *
          geomFactor R j * upperKernel R k t := by
  rw [upperKernel_def, ← upperIndices_def]
  exact derivative_prod_geomFactor R (upperIndices k t)

private lemma geomFactor_mul_upperKernel_mul_lagrangeKernel_pow (R : Type*) [CommRing R]
    (k t n : ℕ) (j : Fin k) :
    geomFactor R j * upperKernel R k t * lagrangeKernel R k ^ n =
      ∏ i : Fin k, geomFactor R i ^
        (n + (if i ∈ upperIndices k t then 1 else 0) + (if i = j then 1 else 0)) := by
  classical
  have h1 : upperKernel R k t =
      ∏ i : Fin k, geomFactor R i ^ (if i ∈ upperIndices k t then 1 else 0) := by
    rw [upperKernel_def, ← upperIndices_def]
    have hsplit : (∏ i : Fin k, geomFactor R i ^ (if i ∈ upperIndices k t then 1 else 0)) =
        ∏ i ∈ upperIndices k t, geomFactor R i := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ upperIndices k t)]
      have hA : Finset.univ.filter (· ∈ upperIndices k t) = upperIndices k t := by
        ext i; simp
      have hB : ∏ i ∈ Finset.univ.filter (fun i : Fin k ↦ i ∉ upperIndices k t),
          geomFactor R i ^ (if i ∈ upperIndices k t then 1 else 0) = 1 := by
        refine Finset.prod_eq_one fun i hi ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp [hi]
      rw [hA, hB, mul_one]
      refine Finset.prod_congr rfl fun i hi ↦ by simp [hi]
    exact hsplit.symm
  have h2 : geomFactor R j = ∏ i : Fin k, geomFactor R i ^ (if i = j then 1 else 0) := by
    rw [Finset.prod_eq_single j]
    · simp
    · intro i _ hij; simp [hij]
    · intro h; exact (h (Finset.mem_univ j)).elim
  rw [h2, h1, lagrangeKernel_def, ← Finset.prod_pow]
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← pow_add, ← pow_add]
  congr 1
  omega

private lemma coeff_X_mul_mvPoly (R : Type*) [CommRing R] {k : ℕ} (j : Fin k)
    (P : MvPolynomial (Fin k) R) (d : Fin k →₀ ℕ) :
    (MvPolynomial.X j * P).coeff d =
      if 1 ≤ d j then P.coeff (d - Finsupp.single j 1) else 0 := by
  rw [MvPolynomial.X, MvPolynomial.coeff_monomial_mul', one_mul]
  have hiff : Finsupp.single j 1 ≤ d ↔ 1 ≤ d j := by
    constructor
    · intro h; simpa using h j
    · intro h i
      by_cases hij : i = j
      · subst hij; simpa using h
      · simp [Finsupp.single_eq_of_ne hij]
  by_cases h : 1 ≤ d j
  · simp only [h, hiff.mpr h, ↓reduceIte]
  · simp only [h, show ¬ Finsupp.single j 1 ≤ d from fun h' ↦ h (hiff.mp h'), ↓reduceIte]

private lemma choose_mul_succ_eq (n a : ℕ) (ha : 1 ≤ a) :
    (n + 1) * (n + a).choose (a - 1) = a * (n + a).choose a := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ha
  have h := Nat.choose_succ_right_eq (n + (m + 1)) m
  have hsub : n + (m + 1) - m = n + 1 := by omega
  rw [hsub] at h
  simpa [Nat.add_sub_cancel, mul_comm] using h.symm

/-- Cleared-denominator form of Theorem 3, valid for all
`n : ℕ`: for `t < k` and `∑ i, a i = n`,
$n(n + 1) |\mathcal{K}_{k, t}^n(a_1, \ldots, a_k)| =
(\sum_{i = k - t}^k a_i) \prod_{i = k - t}^k \binom{n + a_i}{a_i}
\prod_{i = 1}^{k - t - 1} \binom{n + a_i - 1}{a_i}$. -/
theorem mul_card_pathsWithModCounts_eq {k t : ℕ} (ht : t < k) (n : ℕ) {a : Fin k → ℕ}
    (ha : ∑ i : Fin k, a i = n) :
    n * (n + 1) * #(GenDyckPath.pathsWithModCounts k t n a) =
      (∑ i ∈ upperIndices k t, a i) *
        (∏ i ∈ upperIndices k t, (n + a i).choose (a i)) *
        (∏ i ∈ lowerIndices k t, (n + a i - 1).choose (a i)) := by
  rcases n with _ | m
  · have ha0 : ∀ i : Fin k, a i = 0 := fun i ↦ by
      have hle : a i ≤ ∑ j : Fin k, a j :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      omega
    simp [ha0]
  · set n := m + 1
    have hn : 1 ≤ n := Nat.succ_pos m
    have hlag := PowerSeries.nsmul_coeff_succ_subst_lagrangeSeries
      (lagrangeKernel ℤ k) (upperKernel ℤ k t) (by simp) m
    rw [← genSeries_eq_subst_lagrangeSeries ℤ ht] at hlag
    rw [derivative_upperKernel ℤ k t, Finset.sum_mul] at hlag
    have hcoeff := congrArg (fun p : MvPolynomial (Fin k) ℤ ↦
      p.coeff (Finsupp.equivFunOnFinite.symm a)) hlag
    rw [MvPolynomial.coeff_smul, coeff_coeff_genSeries, map_sum, MvPolynomial.coeff_sum] at hcoeff
    set d : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm a
    have hsum_d : ∑ i : Fin k, d i = n := by simpa [d] using ha
    have hterm (j : Fin k) (hj : j ∈ upperIndices k t) :
        ((n + 1 : ℕ) : ℤ) *
          (PowerSeries.coeff m (PowerSeries.C (MvPolynomial.X j : MvPolynomial (Fin k) ℤ) *
            geomFactor ℤ j * upperKernel ℤ k t * lagrangeKernel ℤ k ^ n)).coeff d =
          ((a j * (∏ i ∈ upperIndices k t, (n + a i).choose (a i)) *
            (∏ i ∈ lowerIndices k t, (n + a i - 1).choose (a i)) : ℕ) : ℤ) := by
      have hassoc :
          PowerSeries.C (MvPolynomial.X j : MvPolynomial (Fin k) ℤ) *
            geomFactor ℤ j * upperKernel ℤ k t * lagrangeKernel ℤ k ^ n =
          PowerSeries.C (MvPolynomial.X j : MvPolynomial (Fin k) ℤ) *
            (geomFactor ℤ j * upperKernel ℤ k t * lagrangeKernel ℤ k ^ n) := by ring
      rw [hassoc, PowerSeries.coeff_C_mul, coeff_X_mul_mvPoly]
      have hdj : d j = a j := by simp [d]
      rw [hdj]
      by_cases haj : 1 ≤ a j
      · rw [ite_eq_left_iff.mpr (fun h ↦ (h haj).elim),
          geomFactor_mul_upperKernel_mul_lagrangeKernel_pow ℤ k t n j]
        set d' : Fin k →₀ ℕ := d - Finsupp.single j 1
        have hsum_d' : ∑ i : Fin k, d' i = m := by
          have h1 : ∑ i : Fin k, d' i + 1 = ∑ i : Fin k, d i := by
            rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j),
              ← Finset.sum_erase_add (a := j) (f := fun i ↦ d i) _ (Finset.mem_univ j)]
            have herase : ∑ i ∈ Finset.univ.erase j, d' i = ∑ i ∈ Finset.univ.erase j, d i := by
              refine Finset.sum_congr rfl fun i hi ↦ ?_
              have hij : i ≠ j := (Finset.mem_erase.mp hi).1
              simp [d', Finsupp.single_eq_of_ne hij]
            rw [herase, add_assoc]
            congr 1
            have : d' j = a j - 1 := by simp [d', hdj]
            omega
          omega
        have hN : ∀ i : Fin k,
            1 ≤ n + (if i ∈ upperIndices k t then 1 else 0) + (if i = j then 1 else 0) :=
          fun _ ↦ by omega
        rw [coeff_coeff_prod_geomFactor_pow ℤ _ hN m d' hsum_d']
        rw [← upperIndices_union_lowerIndices k t,
          Finset.prod_union (disjoint_upperIndices_lowerIndices k t)]
        have hlo :
            ∏ i ∈ lowerIndices k t,
              (((n + (if i ∈ upperIndices k t then 1 else 0) + (if i = j then 1 else 0) - 1 +
                d' i).choose (d' i) : ℕ) : ℤ) =
            ∏ i ∈ lowerIndices k t, (((n + a i - 1).choose (a i) : ℕ) : ℤ) := by
          refine Finset.prod_congr rfl fun i hi ↦ ?_
          have hnot : i ∉ upperIndices k t :=
            Finset.disjoint_right.mp (disjoint_upperIndices_lowerIndices k t) hi
          have hij : i ≠ j := fun h ↦ hnot (h ▸ hj)
          have hdi : d' i = a i := by simp [d', d, Finsupp.single_eq_of_ne hij]
          simp only [hnot, ↓reduceIte, hij, add_zero, hdi]
          have heq : n - 1 + a i = n + a i - 1 := by omega
          rw [heq]
        have hup :
            ∏ i ∈ upperIndices k t,
              (((n + (if i ∈ upperIndices k t then 1 else 0) + (if i = j then 1 else 0) - 1 +
                d' i).choose (d' i) : ℕ) : ℤ) =
            (((n + a j).choose (a j - 1) : ℕ) : ℤ) *
              ∏ i ∈ (upperIndices k t).erase j, (((n + a i).choose (a i) : ℕ) : ℤ) := by
          rw [← Finset.mul_prod_erase _ _ hj]
          congr 1
          · have hdj' : d' j = a j - 1 := by simp [d', hdj]
            simp only [hj, ↓reduceIte, hdj']
            have heq : n + 1 + 1 - 1 + (a j - 1) = n + a j := by omega
            rw [heq]
          · refine Finset.prod_congr rfl fun i hi ↦ ?_
            have hiu : i ∈ upperIndices k t := Finset.mem_of_mem_erase hi
            have hij : i ≠ j := (Finset.mem_erase.mp hi).1
            have hdi : d' i = a i := by simp [d', d, Finsupp.single_eq_of_ne hij]
            simp only [hiu, ↓reduceIte, hij, add_zero, hdi, Nat.add_sub_cancel]
        rw [hlo, hup]
        have hch : (((n + 1 : ℕ) : ℤ) * (((n + a j).choose (a j - 1) : ℕ) : ℤ)) =
            ((a j : ℕ) : ℤ) * (((n + a j).choose (a j) : ℕ) : ℤ) := by
          exact_mod_cast choose_mul_succ_eq n (a j) haj
        have hprod_up :
            (((n + a j).choose (a j) : ℕ) : ℤ) *
              ∏ i ∈ (upperIndices k t).erase j, (((n + a i).choose (a i) : ℕ) : ℤ) =
            ∏ i ∈ upperIndices k t, (((n + a i).choose (a i) : ℕ) : ℤ) :=
          Finset.mul_prod_erase (upperIndices k t)
            (fun i ↦ (((n + a i).choose (a i) : ℕ) : ℤ)) hj
        calc
          ((n + 1 : ℕ) : ℤ) *
              ((((n + a j).choose (a j - 1) : ℕ) : ℤ) *
                (∏ i ∈ (upperIndices k t).erase j, (((n + a i).choose (a i) : ℕ) : ℤ)) *
                (∏ i ∈ lowerIndices k t, (((n + a i - 1).choose (a i) : ℕ) : ℤ)))
              = (((n + 1 : ℕ) : ℤ) * (((n + a j).choose (a j - 1) : ℕ) : ℤ)) *
                  (∏ i ∈ (upperIndices k t).erase j, (((n + a i).choose (a i) : ℕ) : ℤ)) *
                  (∏ i ∈ lowerIndices k t, (((n + a i - 1).choose (a i) : ℕ) : ℤ)) := by ring
          _ = ((a j : ℕ) : ℤ) *
                ((((n + a j).choose (a j) : ℕ) : ℤ) *
                  ∏ i ∈ (upperIndices k t).erase j, (((n + a i).choose (a i) : ℕ) : ℤ)) *
                (∏ i ∈ lowerIndices k t, (((n + a i - 1).choose (a i) : ℕ) : ℤ)) := by
              rw [hch]; ring
          _ = ((a j : ℕ) : ℤ) *
                (∏ i ∈ upperIndices k t, (((n + a i).choose (a i) : ℕ) : ℤ)) *
                (∏ i ∈ lowerIndices k t, (((n + a i - 1).choose (a i) : ℕ) : ℤ)) := by
              rw [hprod_up]
          _ = ((a j * (∏ i ∈ upperIndices k t, (n + a i).choose (a i)) *
                (∏ i ∈ lowerIndices k t, (n + a i - 1).choose (a i)) : ℕ) : ℤ) := by
              push_cast; rfl
      · have haj0 : a j = 0 := by omega
        rw [ite_eq_right_iff.mpr (fun h ↦ (haj h).elim), mul_zero, haj0]
        simp
    have hmul : ((n + 1 : ℕ) : ℤ) *
        (n • (#(GenDyckPath.pathsWithModCounts k t n a) : ℤ)) =
      ∑ j ∈ upperIndices k t,
        ((a j * (∏ i ∈ upperIndices k t, (n + a i).choose (a i)) *
          (∏ i ∈ lowerIndices k t, (n + a i - 1).choose (a i)) : ℕ) : ℤ) := by
      rw [hcoeff, Finset.mul_sum]
      exact Finset.sum_congr rfl hterm
    have hcast : ((n * (n + 1) * #(GenDyckPath.pathsWithModCounts k t n a) : ℕ) : ℤ) =
        (((∑ i ∈ upperIndices k t, a i) *
          (∏ i ∈ upperIndices k t, (n + a i).choose (a i)) *
          (∏ i ∈ lowerIndices k t, (n + a i - 1).choose (a i)) : ℕ) : ℤ) := by
      have hlhs : ((n * (n + 1) * #(GenDyckPath.pathsWithModCounts k t n a) : ℕ) : ℤ) =
          ((n + 1 : ℕ) : ℤ) * (n • (#(GenDyckPath.pathsWithModCounts k t n a) : ℤ)) := by
        simp only [nsmul_eq_mul]
        push_cast
        ring
      rw [hlhs, hmul, ← Nat.cast_sum]
      congr 1
      rw [Finset.sum_mul, Finset.sum_mul]
    exact Int.ofNat.inj hcast

/-- Divisibility consequence of Theorem 3: for `t < k`, `1 ≤ n`, and `∑ i, a i = n`,
`n * (n + 1)` divides the numerator of Equation. -/
theorem dvd_mul_prod_choose_pathsWithModCounts {k t : ℕ} (ht : t < k) {n : ℕ}
    {a : Fin k → ℕ} (ha : ∑ i : Fin k, a i = n) :
    n * (n + 1) ∣
      (∑ i ∈ upperIndices k t, a i) *
        (∏ i ∈ upperIndices k t, (n + a i).choose (a i)) *
        (∏ i ∈ lowerIndices k t, (n + a i - 1).choose (a i)) :=
  ⟨#(GenDyckPath.pathsWithModCounts k t n a), (mul_card_pathsWithModCounts_eq ht n ha).symm⟩

/-- Exact natural-number division form of Theorem 3:
for `t < k`, `1 ≤ n`, and `∑ i, a i = n`,
$|\mathcal{K}_{k, t}^n(a_1, \ldots, a_k)| =
\bigl((\sum_{i = k - t}^k a_i) \prod_{i = k - t}^k \binom{n + a_i}{a_i}
\prod_{i = 1}^{k - t - 1} \binom{n + a_i - 1}{a_i}\bigr) / (n (n + 1))$. -/
theorem card_pathsWithModCounts_eq {k t : ℕ} (ht : t < k) {n : ℕ} (hn : 1 ≤ n)
    {a : Fin k → ℕ} (ha : ∑ i : Fin k, a i = n) :
    #(GenDyckPath.pathsWithModCounts k t n a) =
      ((∑ i ∈ upperIndices k t, a i) *
        (∏ i ∈ upperIndices k t, (n + a i).choose (a i)) *
        (∏ i ∈ lowerIndices k t, (n + a i - 1).choose (a i))) / (n * (n + 1)) := by
  rw [← mul_card_pathsWithModCounts_eq ht n ha,
    Nat.mul_div_cancel_left _ (Nat.mul_pos hn (Nat.succ_pos n))]

/-- Rational form of Theorem 3: for `t < k`, `1 ≤ n`, and `∑ i, a i = n`,
$|\mathcal{K}_{k, t}^n(a_1, \ldots, a_k)| =
\frac{\sum_{i = k - t}^k a_i}{n (n + 1)} \prod_{i = k - t}^k \binom{n + a_i}{a_i}
\prod_{i = 1}^{k - t - 1} \binom{n + a_i - 1}{a_i}$ in `ℚ`. -/
theorem cast_card_pathsWithModCounts_eq {k t : ℕ} (ht : t < k) {n : ℕ} (hn : 1 ≤ n)
    {a : Fin k → ℕ} (ha : ∑ i : Fin k, a i = n) :
    (#(GenDyckPath.pathsWithModCounts k t n a) : ℚ) =
      ((∑ i ∈ upperIndices k t, (a i : ℚ)) / ((n : ℚ) * (n + 1 : ℚ))) *
        (∏ i ∈ upperIndices k t, ((n + a i).choose (a i) : ℚ)) *
        (∏ i ∈ lowerIndices k t, ((n + a i - 1).choose (a i) : ℚ)) := by
  have h := congrArg (Nat.cast (R := ℚ)) (mul_card_pathsWithModCounts_eq ht n ha)
  push_cast at h
  have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
  have hdenom : (n : ℚ) * ((n : ℚ) + 1) ≠ 0 := by positivity
  field_simp [hdenom]
  linarith

/-- Boundary companion to Theorem 3 at `n = 0`: there is a unique empty $k_t$-Dyck path, whose
down-step residue count vector is identically `0`. -/
theorem card_pathsWithModCounts_zero (k t : ℕ) (a : Fin k → ℕ) :
    #(GenDyckPath.pathsWithModCounts k t 0 a) = if a = 0 then 1 else 0 := by
  have hzero : (GenDyckPath.empty k t).downStepCountMod = 0 := by
    ext j
    exact GenDyckPath.downStepCountMod_zero (GenDyckPath.empty k t) j
  by_cases ha : a = 0
  · subst ha
    have hset : GenDyckPath.pathsWithModCounts k t 0 0 = {GenDyckPath.empty k t} := by
      ext p
      rw [GenDyckPath.mem_pathsWithModCounts, Finset.mem_singleton]
      have hp : p = GenDyckPath.empty k t := Subsingleton.elim p _
      simp [hp, hzero]
    simp [hset]
  · have hset : GenDyckPath.pathsWithModCounts k t 0 a = ∅ := by
      ext p
      rw [GenDyckPath.mem_pathsWithModCounts]
      have hp : p = GenDyckPath.empty k t := Subsingleton.elim p _
      simp [hp, hzero, Ne.symm ha]
    simp [hset, ha]

/-! ### 4. Remark on Schur-positivity of $[z^n] F_{k-1}$ -/

/-- Integral Schur expansion of `[z^n] F_{k-1}` (`modk.tex`, Remark on Schur-positivity):
$(n + 1) [z^n] F_{k-1} = \sum_{\mu \vdash n} |\mathrm{SSYT}_{n+1}(\mu)| \, s_\mu(x_1, \ldots, x_k)$
over any commutative ring `R` for `1 ≤ k`. -/
theorem nsmul_coeff_genSeries_pred_eq_sum_schurPoly (R : Type*) [CommRing R] {k : ℕ}
    (hk : 1 ≤ k) (n : ℕ) :
    (n + 1) • PowerSeries.coeff n (genSeries R k (k - 1)) =
      ∑ μ : n.Partition,
        Nat.card (TauCeti.BoundedSSYT (n + 1) (YoungDiagram.ofPartition μ)) •
          TauCeti.schurPoly (Fin k) R μ := by
  have hlag := PowerSeries.nsmul_coeff_succ_lagrangeSeries (lagrangeKernel R k) (by simp) n
  rw [← X_mul_genSeries_pred_eq_lagrangeSeries R hk, PowerSeries.coeff_succ_X_mul] at hlag
  rw [hlag]
  have hcauchy := TauCeti.mk_sum_aeval_schurPoly_mul_aeval_schurPoly
    (R := R) (S := MvPolynomial (Fin k) R)
    (fun i : Fin k ↦ (MvPolynomial.X i : MvPolynomial (Fin k) R))
    (fun _ : Fin (n + 1) ↦ (1 : MvPolynomial (Fin k) R))
  have hrhs :
      (∏ i : Fin k, ∏ _ : Fin (n + 1),
          PowerSeries.mk fun m ↦ ((MvPolynomial.X i : MvPolynomial (Fin k) R) * 1) ^ m) =
        lagrangeKernel R k ^ (n + 1) := by
    rw [lagrangeKernel_def, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [geomFactor_def]
  rw [hrhs] at hcauchy
  have hcoeff := congrArg (PowerSeries.coeff n) hcauchy.symm
  rw [PowerSeries.coeff_mk] at hcoeff
  rw [hcoeff]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  have h1 : MvPolynomial.aeval (fun i : Fin k ↦ (MvPolynomial.X i : MvPolynomial (Fin k) R))
      (TauCeti.schurPoly (Fin k) R μ) = TauCeti.schurPoly (Fin k) R μ := by
    change MvPolynomial.aeval MvPolynomial.X (TauCeti.schurPoly (Fin k) R μ) = _
    rw [MvPolynomial.aeval_X_left, AlgHom.id_apply]
  have h2 :
      MvPolynomial.aeval (fun _ : Fin (n + 1) ↦ (1 : MvPolynomial (Fin k) R))
        (TauCeti.schurPoly (Fin (n + 1)) R μ) =
      MvPolynomial.C
        (Nat.card (TauCeti.BoundedSSYT (n + 1) (YoungDiagram.ofPartition μ)) : R) := by
    have hcomp :
        (fun _ : Fin (n + 1) ↦ (1 : MvPolynomial (Fin k) R)) =
          MvPolynomial.C ∘ (fun _ : Fin (n + 1) ↦ (1 : R)) := by
      ext _; simp
    have hhom : MvPolynomial.eval₂Hom (algebraMap R (MvPolynomial (Fin k) R))
        (MvPolynomial.C ∘ fun _ : Fin (n + 1) ↦ (1 : R)) =
        (MvPolynomial.C : R →+* MvPolynomial (Fin k) R).comp
          (MvPolynomial.eval (fun _ : Fin (n + 1) ↦ (1 : R))) := by
      ext i
      · simp
      · simp
    rw [hcomp, MvPolynomial.aeval_def]
    change MvPolynomial.eval₂Hom (algebraMap R (MvPolynomial (Fin k) R))
        (MvPolynomial.C ∘ fun _ : Fin (n + 1) ↦ (1 : R))
        (TauCeti.schurPoly (Fin (n + 1)) R μ) = _
    rw [hhom, RingHom.comp_apply, TauCeti.eval_one_schurPoly_eq_card_boundedSSYT,
      Fintype.card_fin]
  rw [h1, h2, mul_comm, ← MvPolynomial.smul_eq_C_mul, Nat.cast_smul_eq_nsmul]

/-- Rational Schur expansion of `[z^n] F_{k-1}` over any `ℚ`-algebra `R` for `1 ≤ k`:
$[z^n] F_{k-1} = \sum_{\mu \vdash n} \frac{|\mathrm{SSYT}_{n+1}(\mu)|}{n + 1}
s_\mu(x_1, \ldots, x_k)$. -/
theorem coeff_genSeries_pred_eq_sum_schurPoly (R : Type*) [CommRing R] [Algebra ℚ R] {k : ℕ}
    (hk : 1 ≤ k) (n : ℕ) :
    PowerSeries.coeff n (genSeries R k (k - 1)) =
      ∑ μ : n.Partition,
        algebraMap ℚ R
          ((Nat.card (TauCeti.BoundedSSYT (n + 1) (YoungDiagram.ofPartition μ)) : ℚ) /
            (n + 1 : ℚ)) •
          TauCeti.schurPoly (Fin k) R μ := by
  have h := nsmul_coeff_genSeries_pred_eq_sum_schurPoly R hk n
  have hinv : algebraMap ℚ R (1 / (n + 1 : ℚ)) •
      ((n + 1) • PowerSeries.coeff n (genSeries R k (k - 1))) =
      PowerSeries.coeff n (genSeries R k (k - 1)) := by
    rw [← Nat.cast_smul_eq_nsmul R, smul_smul, ← map_natCast (algebraMap ℚ R), ← map_mul]
    have hq : (1 / ((n : ℚ) + 1)) * ((n + 1 : ℕ) : ℚ) = 1 := by
      push_cast
      have hne : (n : ℚ) + 1 ≠ 0 := by positivity
      field_simp [hne]
    rw [hq, map_one, one_smul]
  rw [← hinv, h, Finset.smul_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [← Nat.cast_smul_eq_nsmul R, smul_smul, ← map_natCast (algebraMap ℚ R), ← map_mul]
  congr 2
  ring

/-- Non-negativity of every Schur coefficient in `[z^n] F_{k-1}` (`modk.tex`, Remark on
Schur-positivity). -/
theorem schurCoeff_pred_nonneg (n : ℕ) (μ : n.Partition) :
    0 ≤ (Nat.card (TauCeti.BoundedSSYT (n + 1) (YoungDiagram.ofPartition μ)) : ℚ) /
      (n + 1 : ℚ) :=
  div_nonneg (Nat.cast_nonneg _) (by positivity)

/-! ### 5. Table 2 verification ($k = 3, n = 4$) and OEIS A002740 closed form -/

/-- The 15 residue-count triples $(a_1, a_2, a_3)$ with $a_1 + a_2 + a_3 = 4$ in the column order
of Table 2. -/
def table2Tuples : List (Fin 3 → ℕ) :=
  [![0, 0, 4], ![0, 4, 0], ![4, 0, 0], ![0, 1, 3], ![0, 3, 1],
   ![1, 0, 3], ![1, 3, 0], ![3, 0, 1], ![3, 1, 0], ![0, 2, 2],
   ![2, 0, 2], ![2, 2, 0], ![1, 1, 2], ![1, 2, 1], ![2, 1, 1]]

theorem table2Tuples_def :
    table2Tuples =
      [![0, 0, 4], ![0, 4, 0], ![4, 0, 0], ![0, 1, 3], ![0, 3, 1],
       ![1, 0, 3], ![1, 3, 0], ![3, 0, 1], ![3, 1, 0], ![0, 2, 2],
       ![2, 0, 2], ![2, 2, 0], ![1, 1, 2], ![1, 2, 1], ![2, 1, 1]] := by rfl

private lemma table2_entry (t : ℕ) (ht : t < 3) (a : Fin 3 → ℕ) (ha : ∑ i : Fin 3, a i = 4)
    (m : ℕ)
    (hm : ((∑ i ∈ upperIndices 3 t, a i) *
      (∏ i ∈ upperIndices 3 t, (4 + a i).choose (a i)) *
      (∏ i ∈ lowerIndices 3 t, (4 + a i - 1).choose (a i))) / (4 * (4 + 1)) = m) :
    #(GenDyckPath.pathsWithModCounts 3 t 4 a) = m := by
  rw [card_pathsWithModCounts_eq ht (by decide : 1 ≤ 4) ha, hm]

/-- Verification of the $t = 0$ row of Table 2 (`k = 3, n = 4`). -/
theorem table2_row_zero :
    table2Tuples.map (fun a ↦ #(GenDyckPath.pathsWithModCounts 3 0 4 a)) =
      [14, 0, 0, 21, 5, 21, 0, 5, 0, 15, 15, 0, 24, 10, 10] := by
  simp only [table2Tuples_def, List.map_cons, List.map_nil]
  repeat' apply congrArg₂ List.cons (table2_entry 0 (by decide) _ (by decide) _ (by decide))
  rfl

/-- Verification of the $t = 1$ row of Table 2 (`k = 3, n = 4`). -/
theorem table2_row_one :
    table2Tuples.map (fun a ↦ #(GenDyckPath.pathsWithModCounts 3 1 4 a)) =
      [14, 14, 0, 35, 35, 21, 21, 5, 5, 45, 15, 15, 45, 45, 25] := by
  simp only [table2Tuples_def, List.map_cons, List.map_nil]
  repeat' apply congrArg₂ List.cons (table2_entry 1 (by decide) _ (by decide) _ (by decide))
  rfl

/-- Verification of the $t = 2$ row of Table 2 (`k = 3, n = 4`). -/
theorem table2_row_two :
    table2Tuples.map (fun a ↦ #(GenDyckPath.pathsWithModCounts 3 2 4 a)) =
      [14, 14, 14, 35, 35, 35, 35, 35, 35, 45, 45, 45, 75, 75, 75] := by
  simp only [table2Tuples_def, List.map_cons, List.map_nil]
  repeat' apply congrArg₂ List.cons (table2_entry 2 (by decide) _ (by decide) _ (by decide))
  rfl

/-- Row sums of Table 2 equal the Raney numbers `140`, `340`, and `612` for `t = 0, 1, 2`. -/
theorem table2_row_sums :
    (table2Tuples.map (fun a ↦ #(GenDyckPath.pathsWithModCounts 3 0 4 a))).sum = 140 ∧
    (table2Tuples.map (fun a ↦ #(GenDyckPath.pathsWithModCounts 3 1 4 a))).sum = 340 ∧
    (table2Tuples.map (fun a ↦ #(GenDyckPath.pathsWithModCounts 3 2 4 a))).sum = 612 := by
  rw [table2_row_zero, table2_row_one, table2_row_two]
  decide

/-- Cleared-denominator OEIS A002740 evaluation for `2 ≤ n`:
$2 \cdot |\mathcal{K}_{2, 0}^n(2, n - 2)| = (n - 2) \binom{2n - 2}{n}$. -/
theorem two_mul_card_pathsWithModCounts_two_zero_two {n : ℕ} (hn : 2 ≤ n) :
    2 * #(GenDyckPath.pathsWithModCounts 2 0 n ![2, n - 2]) =
      (n - 2) * (2 * n - 2).choose n := by
  have ha : ∑ i : Fin 2, (![2, n - 2] : Fin 2 → ℕ) i = n := by
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    omega
  have hmain := mul_card_pathsWithModCounts_eq (k := 2) (t := 0) (by decide) n ha
  have hup : upperIndices 2 0 = {1} := by decide
  have hlo : lowerIndices 2 0 = {0} := by decide
  rw [hup, hlo, Finset.sum_singleton, Finset.prod_singleton, Finset.prod_singleton] at hmain
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hmain
  have hch1 : (n + (n - 2)).choose (n - 2) = (2 * n - 2).choose n := by
    have h1 : n + (n - 2) = 2 * n - 2 := by omega
    rw [h1, ← Nat.choose_symm (by omega : n - 2 ≤ 2 * n - 2)]
    congr 1
    omega
  have hch2 : (n + 2 - 1).choose 2 * 2 = n * (n + 1) := by
    have h1 : n + 2 - 1 = n + 1 := by omega
    rw [h1, Nat.choose_two_right, Nat.add_sub_cancel]
    have hdvd : 2 ∣ (n + 1) * n := Nat.even_mul_pred_self (n + 1) |>.two_dvd
    rw [Nat.div_mul_cancel hdvd, mul_comm]
  rw [hch1] at hmain
  have h2 : n * (n + 1) * (2 * #(GenDyckPath.pathsWithModCounts 2 0 n ![2, n - 2])) =
      n * (n + 1) * ((n - 2) * (2 * n - 2).choose n) := by
    calc
      n * (n + 1) * (2 * #(GenDyckPath.pathsWithModCounts 2 0 n ![2, n - 2]))
          = 2 * (n * (n + 1) * #(GenDyckPath.pathsWithModCounts 2 0 n ![2, n - 2])) := by ring
      _ = (n - 2) * (2 * n - 2).choose n * ((n + 2 - 1).choose 2 * 2) := by rw [hmain]; ring
      _ = n * (n + 1) * ((n - 2) * (2 * n - 2).choose n) := by rw [hch2]; ring
  exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by omega) (Nat.succ_pos n)) h2

/-- OEIS A002740 closed form (`modk.tex`, lines 743–746): for `2 ≤ n`,
$|\mathcal{K}_{2, 0}^n(2, n - 2)| = (n - 2) \binom{2n - 2}{n} / 2$. -/
theorem card_pathsWithModCounts_two_zero_two {n : ℕ} (hn : 2 ≤ n) :
    #(GenDyckPath.pathsWithModCounts 2 0 n ![2, n - 2]) =
      (n - 2) * (2 * n - 2).choose n / 2 := by
  rw [← two_mul_card_pathsWithModCounts_two_zero_two hn,
    Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

/-- Rational OEIS A002740 closed form for `2 ≤ n`:
$|\mathcal{K}_{2, 0}^n(2, n - 2)| = \frac{n - 2}{2} \binom{2n - 2}{n}$ in `ℚ`. -/
theorem cast_card_pathsWithModCounts_two_zero_two {n : ℕ} (hn : 2 ≤ n) :
    (#(GenDyckPath.pathsWithModCounts 2 0 n ![2, n - 2]) : ℚ) =
      (((n : ℚ) - 2) / 2) * ((2 * n - 2).choose n : ℚ) := by
  have h := congrArg (Nat.cast (R := ℚ)) (two_mul_card_pathsWithModCounts_two_zero_two hn)
  push_cast [Nat.cast_sub hn] at h
  linarith

/-- Piecewise OEIS A002740 evaluation for all `n : ℕ`: equals
`(n - 2) * (2 * n - 2).choose n / 2` for `2 ≤ n` and `0` for `n < 2`. -/
theorem card_pathsWithModCounts_two_zero_two_eq_ite (n : ℕ) :
    #(GenDyckPath.pathsWithModCounts 2 0 n ![2, n - 2]) =
      if 2 ≤ n then (n - 2) * (2 * n - 2).choose n / 2 else 0 := by
  split_ifs with hn
  · exact card_pathsWithModCounts_two_zero_two hn
  · exact card_pathsWithModCounts_two_zero_two_eq_zero_of_lt (by omega)

/-- Closed-form OEIS A002740 evaluation of the sum of `1`-based valley down-step indices across
all classical Dyck words of semilength `n - 1`, for `2 ≤ n`. -/
theorem sum_valleyIndexSum_eq_a002740 {n : ℕ} (hn : 2 ≤ n) :
    ∑ w : {w : DyckWord // w.semilength = n - 1}, valleyIndexSum w.1 =
      (n - 2) * (2 * n - 2).choose n / 2 := by
  rw [← card_pathsWithModCounts_two_zero_two_eq_sum_valleyIndexSum hn,
    card_pathsWithModCounts_two_zero_two hn]

/-- Boundary vanishing for `n < 2`: classical Dyck words of semilength `n - 1 = 0` have no
valleys, so the total valley-index sum vanishes. -/
theorem sum_valleyIndexSum_eq_zero_of_lt {n : ℕ} (hn : n < 2) :
    ∑ w : {w : DyckWord // w.semilength = n - 1}, valleyIndexSum w.1 = 0 := by
  refine Finset.sum_eq_zero fun w _ ↦ ?_
  have hlen : w.1.semilength = 0 := by have := w.2; omega
  have hw : w.1 = 0 := by
    ext1
    have hU : w.1.toList.count .U = 0 := hlen
    have hD : w.1.toList.count .D = 0 := by rw [← w.1.count_U_eq_count_D, hU]
    refine List.eq_nil_iff_forall_not_mem.mpr fun s hs ↦ ?_
    have hpos : 0 < w.1.toList.count s := List.count_pos_iff.mpr hs
    cases s <;> omega
  rw [hw, valleyIndexSum_zero]

end Papers.arxiv_2204_14023
