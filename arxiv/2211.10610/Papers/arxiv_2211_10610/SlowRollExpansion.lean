/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Calin Iuliu Lazaroiu, "On the slow roll
   expansion of one-field cosmological models", arXiv:2211.10610 (v1),
   https://arxiv.org/abs/2211.10610, DOI: https://doi.org/10.1016/j.nuclphysb.2024.116466.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.HadamardIdeal.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Papers.arxiv_2211_10610.DeformedHJAndPowerSeries
public import Papers.arxiv_2211_10610.ModelDefs
public import Papers.arxiv_2211_10610.PolyAlgebra
public import Papers.arxiv_2211_10610.PolynomialStructure

import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Slow-Roll Polynomials, Potential Slow-Roll Expansions, and LPB Comparison

Formalizes Section 4.5 of Calin Iuliu Lazaroiu, *On the slow roll expansion of one-field
cosmological models* (`arXiv:2211.10610v1`), proved under standard Lean axioms.

## Main declarations

* `lemma_monSR_kconds`, `lemma_monSR_id1`, `lemma_monSR_id2`, `lemma_monSR_id3`,
  `lemma_monSR_monbeta`, `lemma_monSR`: index identities and slow-roll monomial rewrite
  (`lemma:monSR`, `\eqref{id1}`–`\eqref{monbeta}`).
* `slowRollPoly`, `hasVarsLe_slowRollPoly`, `vRatFn_eq_eval_slowRollPoly`,
  `slowRollPoly_unique`, `cor_vsigma`, `erratum_cor_vsigma_nonunique`: construction and
  uniqueness of `σ_n ∈ ℚ[X_0, ..., X_{n-1}]` (`cor:vsigma`), together with a counterexample
  showing non-uniqueness in `ℚ[X_0, ..., X_n]`.
* `potSlowRoll`, `reducedSlowRollZero`, `reducedSlowRollOne`, `reducedSlowRollXiSq`,
  `reducedSlowRollZetaCube`, `reducedSlowRoll`, `prop_SR`: potential slow-roll functions
  `upbeta_n`, reduced slow-roll functions, and slow-roll series expansions (`prop:SR`).
* `vRatFn_one`–`vRatFn_four`, `slowRollPoly_one`–`slowRollPoly_four`, `lpb_fourth_order_eq`,
  `lpb_fourth_order_bound`, `erratum_lpb_fourth_order`: explicit fourth-order slow-roll
  expansion for `(V_IR^{(4)} / V₀)^2` with `O(M₀^{10})` remainder and counterexamples to the
  un-squared / un-offset equation in `single.tex:2959–2966`.

## Source correspondence

* `single.tex` (`lemma:monSR`, `cor:vsigma`, `upbetadef`,
  `upbetadefred`, `prop:SR`, eqs. `id1`–`monbeta`, `uSR`, and LPB eq. (5.4)).
-/

public section

namespace Papers.arxiv_2211_10610

open Finset MvPolynomial
open scoped ContDiff Nat Topology

/-! ### 1. Slow-roll monomial lemma (`lemma:monSR`) -/

private lemma sum_Icc_le_mul_sum_Icc (n : ℕ) (k : ℕ → ℕ) :
    ∑ j ∈ Finset.Icc 1 n, k j ≤ ∑ j ∈ Finset.Icc 1 n, j * k j :=
  Finset.sum_le_sum fun j hj ↦ Nat.le_mul_of_pos_left (k j) (Finset.mem_Icc.mp hj).1

private lemma Icc_one_eq_insert_Icc_two {n : ℕ} (hn : 1 ≤ n) :
    Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
  ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

/-- Index bounds `\eqref{kconds}` in `lemma:monSR`: `0 < α`, `k₀ < n`, and `α = n - k₀`. -/
theorem lemma_monSR_kconds {n : ℕ} (_hn : 1 ≤ n) (k : ℕ → ℕ)
    (hord : ∑ j ∈ Finset.Icc 1 n, j * k j = 2 * n)
    (hsum : n < ∑ j ∈ Finset.Icc 1 n, k j) :
    0 < (∑ j ∈ Finset.Icc 1 n, k j) - n ∧
      2 * n - ∑ j ∈ Finset.Icc 1 n, k j < n ∧
      ∑ j ∈ Finset.Icc 1 n, k j ≤ 2 * n ∧
      (∑ j ∈ Finset.Icc 1 n, k j) - n = n - (2 * n - ∑ j ∈ Finset.Icc 1 n, k j) := by
  have hle : ∑ j ∈ Finset.Icc 1 n, k j ≤ 2 * n := hord ▸ sum_Icc_le_mul_sum_Icc n k
  refine ⟨by omega, by omega, hle, by omega⟩

/-- First index identity `\eqref{id1}` in `lemma:monSR`:
`k₁ = 2α + ∑_{j=2}^n (j - 2) k_j`. -/
theorem lemma_monSR_id1 {n : ℕ} (hn : 1 ≤ n) (k : ℕ → ℕ)
    (hord : ∑ j ∈ Finset.Icc 1 n, j * k j = 2 * n)
    (hsum : n < ∑ j ∈ Finset.Icc 1 n, k j) :
    k 1 = 2 * ((∑ j ∈ Finset.Icc 1 n, k j) - n) + ∑ j ∈ Finset.Icc 2 n, (j - 2) * k j := by
  have hnot : 1 ∉ Finset.Icc 2 n := fun h ↦ by have := (Finset.mem_Icc.mp h).1; omega
  have hk : ∑ j ∈ Finset.Icc 1 n, k j = k 1 + ∑ j ∈ Finset.Icc 2 n, k j := by
    rw [Icc_one_eq_insert_Icc_two hn, Finset.sum_insert hnot]
  have hjk : ∑ j ∈ Finset.Icc 1 n, j * k j = k 1 + ∑ j ∈ Finset.Icc 2 n, j * k j := by
    rw [Icc_one_eq_insert_Icc_two hn, Finset.sum_insert hnot, one_mul]
  have hadd : ∑ j ∈ Finset.Icc 2 n, (j - 2) * k j + 2 * ∑ j ∈ Finset.Icc 2 n, k j =
      ∑ j ∈ Finset.Icc 2 n, j * k j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [← add_mul, Nat.sub_add_cancel (Finset.mem_Icc.mp hj).1]
  omega

/-- Second index identity `\eqref{id2}` in `lemma:monSR`:
`∑_{j=1}^n k_j = 2α + ∑_{j=2}^n (j - 1) k_j`. -/
theorem lemma_monSR_id2 {n : ℕ} (hn : 1 ≤ n) (k : ℕ → ℕ)
    (hord : ∑ j ∈ Finset.Icc 1 n, j * k j = 2 * n)
    (hsum : n < ∑ j ∈ Finset.Icc 1 n, k j) :
    ∑ j ∈ Finset.Icc 1 n, k j =
      2 * ((∑ j ∈ Finset.Icc 1 n, k j) - n) + ∑ j ∈ Finset.Icc 2 n, (j - 1) * k j := by
  have hid1 := lemma_monSR_id1 hn k hord hsum
  have hnot : 1 ∉ Finset.Icc 2 n := fun h ↦ by have := (Finset.mem_Icc.mp h).1; omega
  have hk : ∑ j ∈ Finset.Icc 1 n, k j = k 1 + ∑ j ∈ Finset.Icc 2 n, k j := by
    rw [Icc_one_eq_insert_Icc_two hn, Finset.sum_insert hnot]
  have hadd : ∑ j ∈ Finset.Icc 2 n, (j - 2) * k j + ∑ j ∈ Finset.Icc 2 n, k j =
      ∑ j ∈ Finset.Icc 2 n, (j - 1) * k j := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
    zify [hj2, (by omega : 1 ≤ j)]; ring
  omega

/-- Third index identity `\eqref{id3}` in `lemma:monSR`:
`n = α + ∑_{j=2}^n (j - 1) k_j`. -/
theorem lemma_monSR_id3 {n : ℕ} (hn : 1 ≤ n) (k : ℕ → ℕ)
    (hord : ∑ j ∈ Finset.Icc 1 n, j * k j = 2 * n)
    (hsum : n < ∑ j ∈ Finset.Icc 1 n, k j) :
    n = ((∑ j ∈ Finset.Icc 1 n, k j) - n) + ∑ j ∈ Finset.Icc 2 n, (j - 1) * k j := by
  have := lemma_monSR_id2 hn k hord hsum; omega

/-- Slow-roll monomial rewrite `\eqref{monbeta}` in `lemma:monSR`. -/
theorem lemma_monSR_monbeta {n : ℕ} (hn : 1 ≤ n) (k : ℕ → ℕ)
    (hord : ∑ j ∈ Finset.Icc 1 n, j * k j = 2 * n)
    (hsum : n < ∑ j ∈ Finset.Icc 1 n, k j) (M₀ : ℝ) (w : ℕ → ℝ) (hw0 : w 0 ≠ 0) :
    M₀ ^ (2 * n) *
        ((∏ j ∈ Finset.Icc 1 n, w j ^ k j) / w 0 ^ (∑ j ∈ Finset.Icc 1 n, k j)) =
      betaRatFn M₀ 0 w ^ ((∑ j ∈ Finset.Icc 1 n, k j) - n) *
        ∏ j ∈ Finset.Icc 1 (n - 1), betaRatFn M₀ j w ^ k (j + 1) := by
  set α : ℕ := (∑ j ∈ Finset.Icc 1 n, k j) - n
  have hid1 := lemma_monSR_id1 hn k hord hsum
  have hid2 := lemma_monSR_id2 hn k hord hsum
  have hid3 := lemma_monSR_id3 hn k hord hsum
  have hshift : ∏ j ∈ Finset.Icc 1 (n - 1), betaRatFn M₀ j w ^ k (j + 1) =
      ∏ i ∈ Finset.Icc 2 n, (M₀ ^ (2 * (i - 1)) * (w 1 ^ (i - 2) * w i / w 0 ^ (i - 1))) ^ k i :=
    Finset.prod_bij (fun j _ ↦ j + 1)
      (fun j hj ↦ Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hj; omega))
      (fun _ _ _ _ h ↦ by omega)
      (fun i hi ↦ ⟨i - 1, Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hi; omega),
        by have := Finset.mem_Icc.mp hi; omega⟩)
      (fun j hj ↦ by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Icc.mp hj).1
        rw [betaRatFn_succ]; simp only [Nat.add_sub_cancel_right]; congr 3)
  have hexp : ∀ i ∈ Finset.Icc 2 n,
      (M₀ ^ (2 * (i - 1)) * (w 1 ^ (i - 2) * w i / w 0 ^ (i - 1))) ^ k i =
        (M₀ ^ (2 * (i - 1) * k i) * w 1 ^ ((i - 2) * k i) * w i ^ k i) /
          w 0 ^ ((i - 1) * k i) := fun i _ ↦ by
    rw [mul_pow, div_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]; ring
  rw [hshift, Finset.prod_congr rfl hexp, Finset.prod_div_distrib, Finset.prod_mul_distrib,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
    Finset.prod_pow_eq_pow_sum, betaRatFn_zero, mul_pow, div_pow, ← pow_mul, ← pow_mul, ← pow_mul]
  have hM : M₀ ^ (2 * α) * M₀ ^ (∑ i ∈ Finset.Icc 2 n, 2 * (i - 1) * k i) = M₀ ^ (2 * n) := by
    simp_rw [mul_assoc]
    rw [← pow_add, ← Finset.mul_sum, show 2 * α + 2 * ∑ i ∈ Finset.Icc 2 n, (i - 1) * k i =
      2 * (α + ∑ i ∈ Finset.Icc 2 n, (i - 1) * k i) by ring, ← hid3]
  have hW1 : w 1 ^ (2 * α) * w 1 ^ (∑ i ∈ Finset.Icc 2 n, (i - 2) * k i) = w 1 ^ k 1 := by
    rw [← pow_add, ← hid1]
  have hW0 : w 0 ^ (2 * α) * w 0 ^ (∑ i ∈ Finset.Icc 2 n, (i - 1) * k i) =
      w 0 ^ (∑ j ∈ Finset.Icc 1 n, k j) := by rw [← pow_add, ← hid2]
  have hnot : 1 ∉ Finset.Icc 2 n := fun h ↦ by have := (Finset.mem_Icc.mp h).1; omega
  have hsplit_prod : ∏ j ∈ Finset.Icc 1 n, w j ^ k j =
      w 1 ^ k 1 * ∏ i ∈ Finset.Icc 2 n, w i ^ k i := by
    rw [Icc_one_eq_insert_Icc_two hn, Finset.prod_insert hnot]
  rw [hsplit_prod]
  have hpow0_a : w 0 ^ (2 * α) ≠ 0 := pow_ne_zero _ hw0
  have hpow0_b : w 0 ^ (∑ i ∈ Finset.Icc 2 n, (i - 1) * k i) ≠ 0 := pow_ne_zero _ hw0
  have hpow0_c : w 0 ^ (∑ j ∈ Finset.Icc 1 n, k j) ≠ 0 := pow_ne_zero _ hw0
  field_simp; rw [← hM, ← hW1, ← hW0]; ring

/-- Full bundled statement of `lemma:monSR` (`single.tex:2845–2871`). -/
theorem lemma_monSR {n : ℕ} (hn : 1 ≤ n) (k : ℕ → ℕ)
    (hord : ∑ j ∈ Finset.Icc 1 n, j * k j = 2 * n)
    (hsum : n < ∑ j ∈ Finset.Icc 1 n, k j) :
    let α := (∑ j ∈ Finset.Icc 1 n, k j) - n
    let k₀ := 2 * n - ∑ j ∈ Finset.Icc 1 n, k j
    (0 < α ∧ k₀ < n) ∧
      (k 1 = 2 * α + ∑ j ∈ Finset.Icc 2 n, (j - 2) * k j) ∧
      (∑ j ∈ Finset.Icc 1 n, k j = 2 * α + ∑ j ∈ Finset.Icc 2 n, (j - 1) * k j) ∧
      (n = α + ∑ j ∈ Finset.Icc 2 n, (j - 1) * k j) ∧
      (∀ (M₀ : ℝ) (w : ℕ → ℝ), w 0 ≠ 0 →
        M₀ ^ (2 * n) *
            ((∏ j ∈ Finset.Icc 1 n, w j ^ k j) / w 0 ^ (∑ j ∈ Finset.Icc 1 n, k j)) =
          betaRatFn M₀ 0 w ^ α *
            ∏ j ∈ Finset.Icc 1 (n - 1), betaRatFn M₀ j w ^ k (j + 1)) := by
  have hk := lemma_monSR_kconds hn k hord hsum
  exact ⟨⟨hk.1, hk.2.1⟩, lemma_monSR_id1 hn k hord hsum, lemma_monSR_id2 hn k hord hsum,
    lemma_monSR_id3 hn k hord hsum, fun M₀ w hw0 ↦ lemma_monSR_monbeta hn k hord hsum M₀ w hw0⟩

/-! ### 2. Slow-roll polynomials `σ_n` (`cor:vsigma`) and Erratum #2 -/

private lemma hasVarsLe_pow {R : Type*} [CommSemiring R] {p : MvPolynomial ℕ R} {n : ℕ}
    (hp : hasVarsLe p n) (m : ℕ) : hasVarsLe (p ^ m) n := by
  induction m with
  | zero => simpa using hasVarsLe_C (1 : R) n
  | succ _ ih => rw [pow_succ]; exact ih.mul hp

private lemma mem_support_ratJetPoly_conditions {n : ℕ} (hn : 1 ≤ n) {d : ℕ →₀ ℕ}
    (hd : d ∈ (ratJetPoly n).support) :
    d.support ⊆ Finset.range (n + 1) ∧ (∑ j ∈ Finset.range (n + 1), d j = 2 * n) ∧
      (∑ j ∈ Finset.Icc 1 n, j * d j = 2 * n) ∧ d 0 < n ∧
      n < ∑ j ∈ Finset.Icc 1 n, d j ∧ (∑ j ∈ Finset.Icc 1 n, d j) - n = n - d 0 := by
  have hd_coeff : (ratJetPoly n).coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
  have hvars : d.support ⊆ Finset.range (n + 1) := fun j hj ↦
    (hasVarsLe_ratJetPoly n).vars_subset_range
      ((MvPolynomial.mem_vars_iff_mem_support j).mpr ⟨d, hd, hj⟩)
  have hbi := (isBihomogeneous_iff (ratJetPoly n) (2 * n) (2 * n)).mp
    (isBihomogeneous_ratJetPoly n)
  have hdeg : ∑ j ∈ Finset.range (n + 1), d j = 2 * n := by
    have hw := hbi.1 hd_coeff
    rw [Finsupp.weight_apply, Finsupp.sum] at hw
    simp_rw [jetDegWeight_apply, smul_eq_mul, mul_one] at hw
    exact hw ▸ (Finset.sum_subset hvars fun j _ hj_not ↦
      Finsupp.notMem_support_iff.mp hj_not).symm
  have hord_range : ∑ j ∈ Finset.range (n + 1), j * d j = 2 * n := by
    have hw := hbi.2 hd_coeff
    rw [Finsupp.weight_apply, Finsupp.sum] at hw
    simp_rw [jetOrdWeight_apply, smul_eq_mul, mul_comm (d _)] at hw
    exact hw ▸ (Finset.sum_subset hvars fun j _ hj_not ↦ by
      simp [Finsupp.notMem_support_iff.mp hj_not]).symm
  have hrange : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hrange, Finset.sum_insert (by simp), zero_mul, zero_add] at hord_range
  have hlt0 : d 0 < n := (hasX0ExponentLt_iff _ _).mp (hasX0ExponentLt_ratJetPoly hn) hd_coeff
  have hsum_split : d 0 + ∑ j ∈ Finset.Icc 1 n, d j = 2 * n := by
    rw [← hdeg, hrange, Finset.sum_insert (by simp)]
  exact ⟨hvars, hdeg, hord_range, hlt0, by omega, by omega⟩

/-- The slow-roll polynomials `σ_n ∈ ℚ[X_0, ..., X_{n-1}]` (`cor:vsigma`), defined by
monomial-to-product translation of `ratJetPoly n` for `n ≥ 1` (and `0` for `n = 0`). -/
noncomputable def slowRollPoly (n : ℕ) : MvPolynomial ℕ ℚ :=
  if n = 0 then 0
  else
    ∑ d ∈ (ratJetPoly n).support,
      C ((ratJetPoly n).coeff d) *
        (X 0 ^ (n - d 0) * ∏ j ∈ Finset.Icc 1 (n - 1), X j ^ d (j + 1))

theorem slowRollPoly_def (n : ℕ) :
    slowRollPoly n = if n = 0 then 0 else ∑ d ∈ (ratJetPoly n).support,
      C ((ratJetPoly n).coeff d) *
        (X 0 ^ (n - d 0) * ∏ j ∈ Finset.Icc 1 (n - 1), X j ^ d (j + 1)) := by rfl

@[simp]
theorem slowRollPoly_zero : slowRollPoly 0 = 0 := by
  rw [slowRollPoly_def, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

theorem slowRollPoly_of_pos {n : ℕ} (hn : 1 ≤ n) :
    slowRollPoly n = ∑ d ∈ (ratJetPoly n).support,
      C ((ratJetPoly n).coeff d) *
        (X 0 ^ (n - d 0) * ∏ j ∈ Finset.Icc 1 (n - 1), X j ^ d (j + 1)) := by
  rw [slowRollPoly_def, ite_eq_right_iff.mpr fun h ↦ by omega]

/-- Variable index bound `σ_n ∈ ℚ[X_0, ..., X_{n-1}]` (`n ≥ 1`, and `0` at `n = 0`). -/
theorem hasVarsLe_slowRollPoly (n : ℕ) : hasVarsLe (slowRollPoly n) (n - 1) := by
  cases n with
  | zero => rw [slowRollPoly_zero]; exact hasVarsLe_zero 0
  | succ m =>
    rw [slowRollPoly_of_pos (Nat.succ_pos m)]
    refine hasVarsLe.sum _ _ fun d _ ↦ (hasVarsLe.mul ?_ ?_).C_mul _
    · exact hasVarsLe_pow (hasVarsLe_X (Nat.zero_le _)) _
    · exact hasVarsLe.prod _ _ fun j hj ↦ hasVarsLe_pow (hasVarsLe_X (Finset.mem_Icc.mp hj).2) _

private lemma hasVarsLe_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {p : MvPolynomial ℕ R} {n : ℕ} (hp : hasVarsLe p n) :
    hasVarsLe (MvPolynomial.map f p) n := by
  rw [hasVarsLe_iff] at hp ⊢
  intro d hd j hj; rw [MvPolynomial.coeff_map] at hd; exact hp (fun h0 ↦ hd (by simp [h0])) j hj

/-- Exact evaluation identity `M₀^{2n} v_n(w) = σ_n(β_0(w), ..., β_{n-1}(w))`
(`cor:vsigma`, `single.tex:2900`). -/
theorem vRatFn_eq_eval_slowRollPoly {n : ℕ} (hn : 1 ≤ n) (M₀ : ℝ) (w : ℕ → ℝ) (hw0 : w 0 ≠ 0) :
    M₀ ^ (2 * n) * vRatFn n w =
      MvPolynomial.eval (fun j ↦ betaRatFn M₀ j w)
        (MvPolynomial.map (algebraMap ℚ ℝ) (slowRollPoly n)) := by
  classical
  rw [vRatFn_def, slowRollPoly_of_pos hn]
  conv_lhs => rw [MvPolynomial.eval_map, MvPolynomial.eval₂_eq, Finset.sum_div, Finset.mul_sum]
  rw [map_sum, MvPolynomial.eval_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [MvPolynomial.eval_map]
  obtain ⟨hvars, hdeg, hord, _, hgt_n, hsub⟩ := mem_support_ratJetPoly_conditions hn hd
  have hrange : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have hprod_split :
      (∏ j ∈ d.support, w j ^ d j) = w 0 ^ d 0 * ∏ j ∈ Finset.Icc 1 n, w j ^ d j := by
    have hfull : ∏ j ∈ d.support, w j ^ d j = ∏ j ∈ Finset.range (n + 1), w j ^ d j :=
      Finset.prod_subset hvars fun j _ hj_not ↦ by
        rw [Finsupp.notMem_support_iff.mp hj_not, pow_zero]
    rw [hfull, hrange, Finset.prod_insert (by simp)]
  have hsum_split : d 0 + ∑ j ∈ Finset.Icc 1 n, d j = 2 * n := by
    rw [← hdeg, hrange, Finset.sum_insert (by simp)]
  have hmon := lemma_monSR_monbeta hn d hord hgt_n M₀ w hw0
  rw [hsub] at hmon
  have hdiv :
      M₀ ^ (2 * n) * (((algebraMap ℚ ℝ) ((ratJetPoly n).coeff d) *
          ∏ j ∈ d.support, w j ^ d j) / w 0 ^ (2 * n)) =
        (algebraMap ℚ ℝ) ((ratJetPoly n).coeff d) * (M₀ ^ (2 * n) *
          ((∏ j ∈ Finset.Icc 1 n, w j ^ d j) / w 0 ^ (∑ j ∈ Finset.Icc 1 n, d j))) := by
    rw [hprod_split, show w 0 ^ (2 * n) = w 0 ^ d 0 * w 0 ^ (∑ j ∈ Finset.Icc 1 n, d j) by
      rw [← pow_add, hsum_split]]
    have ha : w 0 ^ d 0 ≠ 0 := pow_ne_zero _ hw0
    have hb : w 0 ^ (∑ j ∈ Finset.Icc 1 n, d j) ≠ 0 := pow_ne_zero _ hw0
    field_simp
  rw [hdiv, hmon, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, MvPolynomial.eval₂_mul,
    MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X, MvPolynomial.eval₂_prod]
  simp only [MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X]

/-- Truncated `n`-argument version of `vRatFn_eq_eval_slowRollPoly`. -/
theorem vRatFn_eq_eval_slowRollPoly_trunc {n : ℕ} (hn : 1 ≤ n) (M₀ : ℝ) (w : ℕ → ℝ)
    (hw0 : w 0 ≠ 0) :
    M₀ ^ (2 * n) * vRatFn n w =
      MvPolynomial.eval (fun j ↦ if j < n then betaRatFn M₀ j w else 0)
        (MvPolynomial.map (algebraMap ℚ ℝ) (slowRollPoly n)) := by
  rw [vRatFn_eq_eval_slowRollPoly hn M₀ w hw0]
  refine eval_eq_of_eqOn_le (hasVarsLe_map (algebraMap ℚ ℝ) (hasVarsLe_slowRollPoly n))
    fun j hj ↦ ?_
  rw [ite_eq_left_iff.mpr fun h ↦ by omega]

/-- Surjectivity of `w ↦ (betaRatFn M₀ j w)_{j≥0}` onto `(0, ∞) × ℝ^ℕ` when `M₀ ≠ 0`. -/
theorem betaRatFn_surjOn_orthant {M₀ : ℝ} (hM₀ : M₀ ≠ 0) (c : ℕ → ℝ) (hc0 : 0 < c 0) :
    ∃ w : ℕ → ℝ, 0 < w 0 ∧ w 0 = 1 ∧ ∀ j : ℕ, betaRatFn M₀ j w = c j := by
  let w₁ : ℝ := Real.sqrt (c 0 / M₀ ^ 2)
  have hw₁_pos : 0 < w₁ := Real.sqrt_pos.mpr (div_pos hc0 (sq_pos_of_ne_zero hM₀))
  let w : ℕ → ℝ
    | 0 => 1
    | 1 => w₁
    | k + 2 => c (k + 1) / (M₀ ^ (2 * (k + 1)) * w₁ ^ k)
  refine ⟨w, zero_lt_one, rfl, fun j ↦ ?_⟩
  cases j with
  | zero =>
    rw [betaRatFn_zero]; change M₀ ^ 2 * (w₁ ^ 2 / (1 : ℝ) ^ 2) = c 0
    rw [one_pow, div_one, Real.sq_sqrt (div_nonneg hc0.le (sq_nonneg M₀)),
      mul_div_cancel₀ _ (pow_ne_zero 2 hM₀)]
  | succ k =>
    rw [betaRatFn_succ]
    change M₀ ^ (2 * (k + 1)) *
        (w₁ ^ k * (c (k + 1) / (M₀ ^ (2 * (k + 1)) * w₁ ^ k)) / (1 : ℝ) ^ (k + 1)) = c (k + 1)
    have hden : M₀ ^ (2 * (k + 1)) * w₁ ^ k ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hM₀) (pow_ne_zero _ hw₁_pos.ne')
    rw [one_pow, div_one]; field_simp

/-- Uniqueness of `slowRollPoly n` among all polynomials agreeing on the full slow-roll sequence
`j ↦ betaRatFn M₀ j w`. -/
theorem slowRollPoly_unique_eval {n : ℕ} (hn : 1 ≤ n) {M₀ : ℝ} (hM₀ : M₀ ≠ 0)
    {p : MvPolynomial ℕ ℚ}
    (heq : ∀ w : ℕ → ℝ, 0 < w 0 →
      M₀ ^ (2 * n) * vRatFn n w =
        MvPolynomial.eval (fun j ↦ betaRatFn M₀ j w) (MvPolynomial.map (algebraMap ℚ ℝ) p)) :
    p = slowRollPoly n := by
  apply MvPolynomial.map_injective (algebraMap ℚ ℝ) (FaithfulSMul.algebraMap_injective ℚ ℝ)
  let s : ℕ → Set ℝ := fun j ↦ if j = 0 then Set.Ioi 0 else Set.univ
  have hs : ∀ j : ℕ, (s j).Infinite := fun j ↦ by
    by_cases hj : j = 0 <;> simp [s, hj, Set.Ioi_infinite, Set.infinite_univ]
  refine MvPolynomial.funext_set s hs fun c hc ↦ ?_
  have hc0 : 0 < c 0 := by simpa [s] using hc 0 (Set.mem_univ 0)
  obtain ⟨w, hw0_pos, _, hbw⟩ := betaRatFn_surjOn_orthant hM₀ c hc0
  simp only [show c = fun j ↦ betaRatFn M₀ j w from funext (fun j ↦ (hbw j).symm)]
  rw [← heq w hw0_pos, ← vRatFn_eq_eval_slowRollPoly hn M₀ w hw0_pos.ne']

/-- Uniqueness of `slowRollPoly n` in `ℚ[X_0, ..., X_{n-1}]` on the `n`-argument slow-roll input
`(β_0, ..., β_{n-1})` (`cor:vsigma`). -/
theorem slowRollPoly_unique {n : ℕ} (hn : 1 ≤ n) {M₀ : ℝ} (hM₀ : M₀ ≠ 0)
    {p : MvPolynomial ℕ ℚ} (hp : hasVarsLe p (n - 1))
    (heq : ∀ w : ℕ → ℝ, 0 < w 0 →
      M₀ ^ (2 * n) * vRatFn n w =
        MvPolynomial.eval (fun j ↦ if j < n then betaRatFn M₀ j w else 0)
          (MvPolynomial.map (algebraMap ℚ ℝ) p)) :
    p = slowRollPoly n := by
  refine slowRollPoly_unique_eval hn hM₀ fun w hw0 ↦ ?_
  rw [heq w hw0]
  refine eval_eq_of_eqOn_le (hasVarsLe_map (algebraMap ℚ ℝ) hp) fun j hj ↦ ?_
  rw [ite_eq_left_iff.mpr fun h ↦ by omega]

/-- Existence and uniqueness of `σ_n ∈ ℚ[X_0, ..., X_{n-1}]` (`cor:vsigma`, corrected variable
range `ℚ[X_0, ..., X_{n-1}]`). -/
theorem cor_vsigma {n : ℕ} (hn : 1 ≤ n) :
    ∃! σ : MvPolynomial ℕ ℚ,
      hasVarsLe σ (n - 1) ∧
        ∀ (M₀ : ℝ) (w : ℕ → ℝ), w 0 ≠ 0 →
          M₀ ^ (2 * n) * vRatFn n w =
            MvPolynomial.eval (fun j ↦ if j < n then betaRatFn M₀ j w else 0)
              (MvPolynomial.map (algebraMap ℚ ℝ) σ) := by
  refine ⟨slowRollPoly n, ⟨hasVarsLe_slowRollPoly n,
    fun M₀ w hw0 ↦ vRatFn_eq_eval_slowRollPoly_trunc hn M₀ w hw0⟩, ?_⟩
  rintro p ⟨hp_vars, hp_eq⟩
  exact slowRollPoly_unique hn one_ne_zero hp_vars fun w hw0 ↦ hp_eq 1 w hw0.ne'

/-- Erratum #2 counterexample (`single.tex:2897–2900`): in `ℚ[X_0, ..., X_n]` (`hasVarsLe _ n`),
`slowRollPoly n` and `slowRollPoly n + X n` are distinct polynomials that evaluate identically on
the `n`-argument slow-roll tuple `(β_0, ..., β_{n-1})` (zero-extended at index `n`). -/
theorem erratum_cor_vsigma_nonunique {n : ℕ} (hn : 1 ≤ n) :
    let p := slowRollPoly n
    let q := slowRollPoly n + MvPolynomial.X n
    hasVarsLe p n ∧ hasVarsLe q n ∧ p ≠ q ∧
      ∀ (M₀ : ℝ) (w : ℕ → ℝ), w 0 ≠ 0 →
        MvPolynomial.eval (fun j ↦ if j < n then betaRatFn M₀ j w else 0)
            (MvPolynomial.map (algebraMap ℚ ℝ) p) = M₀ ^ (2 * n) * vRatFn n w ∧
          MvPolynomial.eval (fun j ↦ if j < n then betaRatFn M₀ j w else 0)
            (MvPolynomial.map (algebraMap ℚ ℝ) q) = M₀ ^ (2 * n) * vRatFn n w := by
  dsimp only
  refine ⟨(hasVarsLe_slowRollPoly n).mono (Nat.sub_le n 1),
    ((hasVarsLe_slowRollPoly n).mono (Nat.sub_le n 1)).add (hasVarsLe_X le_rfl), ?_, ?_⟩
  · intro h
    have hX : (MvPolynomial.X n : MvPolynomial ℕ ℚ) = 0 := by
      simpa using congrArg (fun r ↦ r - slowRollPoly n) h.symm
    exact MvPolynomial.X_ne_zero n hX
  · intro M₀ w hw0
    have hp := (vRatFn_eq_eval_slowRollPoly_trunc hn M₀ w hw0).symm
    refine ⟨hp, ?_⟩
    rw [map_add, MvPolynomial.eval_add, MvPolynomial.map_X, MvPolynomial.eval_X,
      ite_eq_right_iff.mpr (fun h ↦ by omega), add_zero, hp]

/-! ### 3. Potential slow-roll functions, reduced slow-roll functions, and `prop:SR` -/

/-- The smooth reciprocal `Φ⁻¹ ∈ C^∞(ℝ)` for any `Φ : SmoothPosPotential`. -/
noncomputable def smoothRecipPhi (Φ : SmoothPosPotential) : SmoothFun :=
  mkSmoothFun (fun x ↦ (Φ.1 x)⁻¹) (Φ.2.contDiff.inv Φ.2.ne_zero)

theorem smoothRecipPhi_def (Φ : SmoothPosPotential) :
    smoothRecipPhi Φ = mkSmoothFun (fun x ↦ (Φ.1 x)⁻¹) (Φ.2.contDiff.inv Φ.2.ne_zero) := by
  rfl

@[simp]
theorem smoothRecipPhi_apply (Φ : SmoothPosPotential) (x : ℝ) :
    (smoothRecipPhi Φ : ℝ → ℝ) x = (Φ.1 x)⁻¹ := by
  rw [smoothRecipPhi_def, mkSmoothFun_apply]

/-- The `n`-th potential slow-roll function `upbeta_n ∈ C^∞(ℝ)` (`\eqref{upbetadef}`). -/
noncomputable def potSlowRoll (M₀ : PosReal) (Φ : SmoothPosPotential) (n : ℕ) : SmoothFun :=
  match n with
  | 0 =>
    algebraMap ℝ SmoothFun ((M₀.1 : ℝ) ^ 2) * smoothDeriv (smoothPhi Φ) ^ 2 *
      smoothRecipPhi Φ ^ 2
  | k + 1 =>
    algebraMap ℝ SmoothFun ((M₀.1 : ℝ) ^ (2 * (k + 1))) *
      smoothDeriv (smoothPhi Φ) ^ k * (smoothDeriv^[k + 2] (smoothPhi Φ)) *
      smoothRecipPhi Φ ^ (k + 1)

theorem potSlowRoll_zero_def (M₀ : PosReal) (Φ : SmoothPosPotential) :
    potSlowRoll M₀ Φ 0 =
      algebraMap ℝ SmoothFun ((M₀.1 : ℝ) ^ 2) * smoothDeriv (smoothPhi Φ) ^ 2 *
        smoothRecipPhi Φ ^ 2 := by rfl

theorem potSlowRoll_succ_def (M₀ : PosReal) (Φ : SmoothPosPotential) (k : ℕ) :
    potSlowRoll M₀ Φ (k + 1) =
      algebraMap ℝ SmoothFun ((M₀.1 : ℝ) ^ (2 * (k + 1))) *
        smoothDeriv (smoothPhi Φ) ^ k * (smoothDeriv^[k + 2] (smoothPhi Φ)) *
        smoothRecipPhi Φ ^ (k + 1) := by rfl

@[simp]
theorem potSlowRoll_apply (M₀ : PosReal) (Φ : SmoothPosPotential) (n : ℕ) (x : ℝ) :
    (potSlowRoll M₀ Φ n : ℝ → ℝ) x = betaRatFn (M₀.1 : ℝ) n (fun k ↦ iteratedDeriv k Φ.1 x) := by
  have hcoe : (smoothPhi Φ : ℝ → ℝ) = Φ.1 := funext (smoothPhi_apply Φ)
  cases n with
  | zero =>
    rw [potSlowRoll_zero_def, betaRatFn_zero]
    simp only [Subalgebra.coe_mul, Pi.mul_apply, Subalgebra.coe_pow, Pi.pow_apply,
      ContDiff.coe_algebraMap_smoothSubalgebra_apply, smoothDeriv_apply, hcoe,
      smoothRecipPhi_apply, iteratedDeriv_one, iteratedDeriv_zero, inv_pow, div_eq_mul_inv]
    ring
  | succ k =>
    rw [potSlowRoll_succ_def, betaRatFn_succ]
    have hdk : ((smoothDeriv^[k + 2] (smoothPhi Φ) : SmoothFun) : ℝ → ℝ) x =
        iteratedDeriv (k + 2) Φ.1 x := by
      simpa [hcoe] using (iteratedDeriv_smoothFun_eq (smoothPhi Φ) (k + 2) x).symm
    simp only [Subalgebra.coe_mul, Pi.mul_apply, Subalgebra.coe_pow, Pi.pow_apply,
      ContDiff.coe_algebraMap_smoothSubalgebra_apply, smoothDeriv_apply, hcoe,
      smoothRecipPhi_apply, hdk, iteratedDeriv_one, iteratedDeriv_zero, inv_pow, div_eq_mul_inv]
    ring

theorem potSlowRoll_zero_apply (M₀ : PosReal) (Φ : SmoothPosPotential) (x : ℝ) :
    (potSlowRoll M₀ Φ 0 : ℝ → ℝ) x = (M₀.1 : ℝ) ^ 2 * (deriv Φ.1 x ^ 2 / Φ.1 x ^ 2) := by
  rw [potSlowRoll_apply, betaRatFn_zero, iteratedDeriv_one, iteratedDeriv_zero]

theorem potSlowRoll_one_apply (M₀ : PosReal) (Φ : SmoothPosPotential) (x : ℝ) :
    (potSlowRoll M₀ Φ 1 : ℝ → ℝ) x = (M₀.1 : ℝ) ^ 2 * (iteratedDeriv 2 Φ.1 x / Φ.1 x) := by
  rw [potSlowRoll_apply, betaRatFn_one, iteratedDeriv_zero]

theorem potSlowRoll_zero_nonneg (M₀ : PosReal) (Φ : SmoothPosPotential) (x : ℝ) :
    0 ≤ (potSlowRoll M₀ Φ 0 : ℝ → ℝ) x := by
  rw [potSlowRoll_zero_apply]; positivity

/-- The first reduced slow-roll function `ε = (3/4) upbeta_0 ∈ C^∞(ℝ)`
(`\eqref{upbetadefred}`). -/
noncomputable def reducedSlowRollZero (M₀ : PosReal) (Φ : SmoothPosPotential) : SmoothFun :=
  (3 / 4 : ℝ) • potSlowRoll M₀ Φ 0

theorem reducedSlowRollZero_def (M₀ : PosReal) (Φ : SmoothPosPotential) :
    reducedSlowRollZero M₀ Φ = (3 / 4 : ℝ) • potSlowRoll M₀ Φ 0 := by rfl

@[simp]
theorem reducedSlowRollZero_apply (M₀ : PosReal) (Φ : SmoothPosPotential) (x : ℝ) :
    (reducedSlowRollZero M₀ Φ : ℝ → ℝ) x = (3 / 4 : ℝ) * (potSlowRoll M₀ Φ 0 : ℝ → ℝ) x := by rfl

theorem reducedSlowRollZero_nonneg (M₀ : PosReal) (Φ : SmoothPosPotential) (x : ℝ) :
    0 ≤ (reducedSlowRollZero M₀ Φ : ℝ → ℝ) x := by
  rw [reducedSlowRollZero_apply]; exact mul_nonneg (by norm_num) (potSlowRoll_zero_nonneg M₀ Φ x)

/-- The second reduced slow-roll function `η = (3/2) upbeta_1 ∈ C^∞(ℝ)`. -/
noncomputable def reducedSlowRollOne (M₀ : PosReal) (Φ : SmoothPosPotential) : SmoothFun :=
  (3 / 2 : ℝ) • potSlowRoll M₀ Φ 1

theorem reducedSlowRollOne_def (M₀ : PosReal) (Φ : SmoothPosPotential) :
    reducedSlowRollOne M₀ Φ = (3 / 2 : ℝ) • potSlowRoll M₀ Φ 1 := by rfl

@[simp]
theorem reducedSlowRollOne_apply (M₀ : PosReal) (Φ : SmoothPosPotential) (x : ℝ) :
    (reducedSlowRollOne M₀ Φ : ℝ → ℝ) x = (3 / 2 : ℝ) * (potSlowRoll M₀ Φ 1 : ℝ → ℝ) x := by rfl

/-- Smooth squared reduced slow-roll function `ξ² = (9/4) upbeta_2 ∈ C^∞(ℝ)`, avoiding real-root
singularities when `Φ' Φ''' < 0`. -/
noncomputable def reducedSlowRollXiSq (M₀ : PosReal) (Φ : SmoothPosPotential) : SmoothFun :=
  (9 / 4 : ℝ) • potSlowRoll M₀ Φ 2

theorem reducedSlowRollXiSq_def (M₀ : PosReal) (Φ : SmoothPosPotential) :
    reducedSlowRollXiSq M₀ Φ = (9 / 4 : ℝ) • potSlowRoll M₀ Φ 2 := by rfl

@[simp]
theorem reducedSlowRollXiSq_apply (M₀ : PosReal) (Φ : SmoothPosPotential) (x : ℝ) :
    (reducedSlowRollXiSq M₀ Φ : ℝ → ℝ) x = (9 / 4 : ℝ) * (potSlowRoll M₀ Φ 2 : ℝ → ℝ) x := by rfl

/-- Smooth cubed reduced slow-roll function `ζ³ = (27/8) upbeta_3 ∈ C^∞(ℝ)`. -/
noncomputable def reducedSlowRollZetaCube (M₀ : PosReal) (Φ : SmoothPosPotential) : SmoothFun :=
  (27 / 8 : ℝ) • potSlowRoll M₀ Φ 3

theorem reducedSlowRollZetaCube_def (M₀ : PosReal) (Φ : SmoothPosPotential) :
    reducedSlowRollZetaCube M₀ Φ = (27 / 8 : ℝ) • potSlowRoll M₀ Φ 3 := by rfl

@[simp]
theorem reducedSlowRollZetaCube_apply (M₀ : PosReal) (Φ : SmoothPosPotential) (x : ℝ) :
    (reducedSlowRollZetaCube M₀ Φ : ℝ → ℝ) x =
      (27 / 8 : ℝ) * (potSlowRoll M₀ Φ 3 : ℝ → ℝ) x := by rfl

/-- The reduced potential slow-roll functions `{}^{j} upbeta` (`\eqref{upbetadefred}`), using the
real signed `j`-th root `(3/2) * sign(upbeta_j) * |upbeta_j|^{1/j}` for `j ≥ 1`. -/
noncomputable def reducedSlowRoll (M₀ : PosReal) (Φ : SmoothPosPotential) (j : ℕ)
    (x : ℝ) : ℝ :=
  match j with
  | 0 => (reducedSlowRollZero M₀ Φ : ℝ → ℝ) x
  | k + 1 =>
    let b := (potSlowRoll M₀ Φ (k + 1) : ℝ → ℝ) x
    if 0 ≤ b then (3 / 2 : ℝ) * b ^ (1 / ((k + 1 : ℕ) : ℝ))
    else -(3 / 2 : ℝ) * (-b) ^ (1 / ((k + 1 : ℕ) : ℝ))

@[simp]
theorem reducedSlowRoll_zero (M₀ : PosReal) (Φ : SmoothPosPotential) (x : ℝ) :
    reducedSlowRoll M₀ Φ 0 x = (reducedSlowRollZero M₀ Φ : ℝ → ℝ) x := by rfl

@[simp]
theorem reducedSlowRoll_one (M₀ : PosReal) (Φ : SmoothPosPotential) (x : ℝ) :
    reducedSlowRoll M₀ Φ 1 x = (reducedSlowRollOne M₀ Φ : ℝ → ℝ) x := by
  rw [reducedSlowRoll, reducedSlowRollOne_apply]; split_ifs <;> simp [Real.rpow_one]

theorem reducedSlowRoll_pow_of_nonneg (M₀ : PosReal) (Φ : SmoothPosPotential) {j : ℕ}
    (hj : 1 ≤ j) {x : ℝ} (hb : 0 ≤ (potSlowRoll M₀ Φ j : ℝ → ℝ) x) :
    reducedSlowRoll M₀ Φ j x ^ j = (3 / 2 : ℝ) ^ j * (potSlowRoll M₀ Φ j : ℝ → ℝ) x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
  rw [reducedSlowRoll, ite_eq_left_iff.mpr fun h ↦ absurd hb h, mul_pow]
  congr 1
  rw [← Real.rpow_natCast (_ ^ _) (k + 1), ← Real.rpow_mul hb,
    one_div_mul_cancel (by positivity), Real.rpow_one]

theorem reducedSlowRoll_pow_of_odd (M₀ : PosReal) (Φ : SmoothPosPotential) {j : ℕ}
    (hj : 1 ≤ j) (hodd : j % 2 = 1) (x : ℝ) :
    reducedSlowRoll M₀ Φ j x ^ j = (3 / 2 : ℝ) ^ j * (potSlowRoll M₀ Φ j : ℝ → ℝ) x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
  by_cases hb : 0 ≤ (potSlowRoll M₀ Φ (k + 1) : ℝ → ℝ) x
  · exact reducedSlowRoll_pow_of_nonneg M₀ Φ hj hb
  · have hneg : 0 ≤ -(potSlowRoll M₀ Φ (k + 1) : ℝ → ℝ) x := by linarith
    rw [reducedSlowRoll, ite_eq_right_iff.mpr fun h ↦ absurd h hb, neg_mul,
      Odd.neg_pow (Nat.odd_iff.mpr hodd), mul_pow]
    have hp : ((-((potSlowRoll M₀ Φ (k + 1) : ℝ → ℝ) x)) ^ (1 / ((k + 1 : ℕ) : ℝ))) ^ (k + 1) =
        -(potSlowRoll M₀ Φ (k + 1) : ℝ → ℝ) x := by
      rw [← Real.rpow_natCast _ (k + 1), ← Real.rpow_mul hneg,
        one_div_mul_cancel (by positivity), Real.rpow_one]
    rw [hp]; ring

theorem reducedSlowRoll_two_eq_sqrt (M₀ : PosReal) (Φ : SmoothPosPotential) {x : ℝ}
    (hb : 0 ≤ (potSlowRoll M₀ Φ 2 : ℝ → ℝ) x) :
    reducedSlowRoll M₀ Φ 2 x = (3 / 2 : ℝ) * Real.sqrt ((potSlowRoll M₀ Φ 2 : ℝ → ℝ) x) := by
  rw [reducedSlowRoll, ite_eq_left_iff.mpr fun h ↦ absurd hb h, Real.sqrt_eq_rpow]; norm_num

theorem reducedSlowRoll_two_sq (M₀ : PosReal) (Φ : SmoothPosPotential) {x : ℝ}
    (hb : 0 ≤ (potSlowRoll M₀ Φ 2 : ℝ → ℝ) x) :
    reducedSlowRoll M₀ Φ 2 x ^ 2 = (reducedSlowRollXiSq M₀ Φ : ℝ → ℝ) x := by
  rw [reducedSlowRoll_pow_of_nonneg M₀ Φ (by omega) hb, reducedSlowRollXiSq_apply]; norm_num

@[simp]
theorem reducedSlowRoll_three_cube (M₀ : PosReal) (Φ : SmoothPosPotential) (x : ℝ) :
    reducedSlowRoll M₀ Φ 3 x ^ 3 = (reducedSlowRollZetaCube M₀ Φ : ℝ → ℝ) x := by
  rw [reducedSlowRoll_pow_of_odd M₀ Φ (by omega) (by decide) x, reducedSlowRollZetaCube_apply]
  norm_num

/-- Evaluation of `slowRollPoly n` on `potSlowRoll M₀ Φ` in `C^∞(ℝ)`. -/
noncomputable def slowRollEval (M₀ : PosReal) (Φ : SmoothPosPotential) (n : ℕ) : SmoothFun :=
  MvPolynomial.eval₂ ((algebraMap ℝ SmoothFun).comp (algebraMap ℚ ℝ)) (potSlowRoll M₀ Φ)
    (slowRollPoly n)

theorem slowRollEval_def (M₀ : PosReal) (Φ : SmoothPosPotential) (n : ℕ) :
    slowRollEval M₀ Φ n = MvPolynomial.eval₂ ((algebraMap ℝ SmoothFun).comp (algebraMap ℚ ℝ))
      (potSlowRoll M₀ Φ) (slowRollPoly n) := by rfl

@[simp]
theorem slowRollEval_zero (M₀ : PosReal) (Φ : SmoothPosPotential) :
    slowRollEval M₀ Φ 0 = 0 := by
  rw [slowRollEval_def, slowRollPoly_zero, MvPolynomial.eval₂_zero]

@[simp]
theorem slowRollEval_apply (M₀ : PosReal) (Φ : SmoothPosPotential) (n : ℕ) (x : ℝ) :
    (slowRollEval M₀ Φ n : ℝ → ℝ) x =
      MvPolynomial.eval (fun j ↦ (potSlowRoll M₀ Φ j : ℝ → ℝ) x)
        (MvPolynomial.map (algebraMap ℚ ℝ) (slowRollPoly n)) := by
  rw [slowRollEval_def, MvPolynomial.eval_map]
  induction slowRollPoly n using MvPolynomial.induction_on with
  | C q => simp only [MvPolynomial.eval₂_C, RingHom.comp_apply,
      ContDiff.coe_algebraMap_smoothSubalgebra_apply]
  | add _ _ hp hq => simp only [MvPolynomial.eval₂_add, Subalgebra.coe_add, Pi.add_apply, hp, hq]
  | mul_X _ _ hp =>
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, Subalgebra.coe_mul, Pi.mul_apply, hp]

/-- Truncated evaluation identity `slowRollEval_apply` on `(β_0(x), ..., β_{n-1}(x))`. -/
theorem slowRollEval_apply_trunc {M₀ : PosReal} {Φ : SmoothPosPotential} {n : ℕ} (x : ℝ) :
    (slowRollEval M₀ Φ n : ℝ → ℝ) x =
      MvPolynomial.eval (fun j ↦ if j < n then (potSlowRoll M₀ Φ j : ℝ → ℝ) x else 0)
        (MvPolynomial.map (algebraMap ℚ ℝ) (slowRollPoly n)) := by
  rw [slowRollEval_apply]
  cases n with
  | zero => simp [slowRollPoly_zero]
  | succ m =>
    refine eval_eq_of_eqOn_le (hasVarsLe_map (algebraMap ℚ ℝ) (hasVarsLe_slowRollPoly (m + 1)))
      fun j hj ↦ ?_
    rw [ite_eq_left_iff.mpr fun h ↦ by omega]

/-- Expression of `u_n` (`n ≥ 1`) as `u₀ * σ_n(upbeta_0, ..., upbeta_{n-1})` in `C^∞(ℝ)`. -/
theorem formalIRCoeff_eq_smoothU0_mul_slowRollEval (M₀ : PosReal) (Φ : SmoothPosPotential)
    {n : ℕ} (hn : 1 ≤ n) :
    formalIRCoeff M₀ Φ n = smoothU0 M₀ Φ * slowRollEval M₀ Φ n := by
  apply Subtype.ext; ext x
  rw [Subalgebra.coe_mul, Pi.mul_apply, (prop_ExpPhi M₀ Φ n x).1, smoothU0_eq_hjThreshold,
    slowRollEval_apply, mul_assoc, vRatFn_eq_eval_slowRollPoly hn (M₀.1 : ℝ)
      (fun k ↦ iteratedDeriv k Φ.1 x) (by rw [iteratedDeriv_zero]; exact Φ.2.ne_zero x)]
  simp_rw [potSlowRoll_apply]

/-- Formal series factor `1 + ∑_{n≥1} σ_n(β) ε^{2n}` in `C^∞(ℝ)⟦ε⟧` (`\eqref{uSR}`). -/
noncomputable def slowRollSeriesFactor (M₀ : PosReal) (Φ : SmoothPosPotential) :
    PowerSeries SmoothFun :=
  PowerSeries.mk fun m ↦
    if m = 0 then 1 else if m % 2 = 0 then slowRollEval M₀ Φ (m / 2) else 0

theorem formalIRFamily_eq_slowRoll (M₀ : PosReal) (Φ : SmoothPosPotential) :
    formalIRFamily M₀ Φ = PowerSeries.C (smoothU0 M₀ Φ) * slowRollSeriesFactor M₀ Φ := by
  refine PowerSeries.ext fun m ↦ ?_
  rw [PowerSeries.coeff_C_mul, slowRollSeriesFactor, PowerSeries.coeff_mk]
  rcases Nat.even_or_odd' m with ⟨n, rfl | rfl⟩
  · cases n with
    | zero => simp [coeff_zero_formalIRFamily]
    | succ k =>
      rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h),
        Nat.mul_div_cancel_left (k + 1) two_pos, coeff_two_mul_formalIRFamily,
        formalIRCoeff_eq_smoothU0_mul_slowRollEval M₀ Φ (Nat.succ_pos k)]
  · rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
      coeff_two_mul_add_one_formalIRFamily, mul_zero]

/-- Slow-roll expansion proposition (`prop:SR`, `single.tex:2936–2950`) for `formalIRFamily`,
`formalEffPotFamily`, `formalIRHJTerm`, `formalIREffPotTerm`, partial sums, and
`irEffPotApprox`. -/
theorem prop_SR (M₀ : PosReal) (Φ : SmoothPosPotential) (n N : ℕ) (x : ℝ) :
    (1 ≤ n →
      (((PowerSeries.coeff (2 * n) (formalIRFamily M₀ Φ) : SmoothFun) : ℝ → ℝ) x =
          hjThreshold (M₀.1 : ℝ) Φ.1 x *
            MvPolynomial.eval (fun j ↦ (potSlowRoll M₀ Φ j : ℝ → ℝ) x)
              (MvPolynomial.map (algebraMap ℚ ℝ) (slowRollPoly n)) ∧
        ((PowerSeries.coeff (2 * n) (formalEffPotFamily M₀ Φ) : SmoothFun) : ℝ → ℝ) x =
          leadingEffPotential (M₀.1 : ℝ) Φ.1 x *
            MvPolynomial.eval (fun j ↦ (potSlowRoll M₀ Φ j : ℝ → ℝ) x)
              (MvPolynomial.map (algebraMap ℚ ℝ) (slowRollPoly n)) ∧
        (formalIRHJTerm M₀ Φ n : ℝ → ℝ) x =
          hjThreshold (M₀.1 : ℝ) Φ.1 x *
            MvPolynomial.eval (fun j ↦ (potSlowRoll M₀ Φ j : ℝ → ℝ) x)
              (MvPolynomial.map (algebraMap ℚ ℝ) (slowRollPoly n)) ∧
        (formalIREffPotTerm M₀ Φ n : ℝ → ℝ) x =
          leadingEffPotential (M₀.1 : ℝ) Φ.1 x *
            MvPolynomial.eval (fun j ↦ (potSlowRoll M₀ Φ j : ℝ → ℝ) x)
              (MvPolynomial.map (algebraMap ℚ ℝ) (slowRollPoly n)))) ∧
      ((formalIRHJPartialSum M₀ Φ N : ℝ → ℝ) x =
        hjThreshold (M₀.1 : ℝ) Φ.1 x * (1 + ∑ k ∈ Finset.Icc 1 N,
          MvPolynomial.eval (fun j ↦ (potSlowRoll M₀ Φ j : ℝ → ℝ) x)
            (MvPolynomial.map (algebraMap ℚ ℝ) (slowRollPoly k)))) ∧
      ((formalIREffPotPartialSum M₀ Φ N : ℝ → ℝ) x =
        leadingEffPotential (M₀.1 : ℝ) Φ.1 x * (1 + ∑ k ∈ Finset.Icc 1 N,
          MvPolynomial.eval (fun j ↦ (potSlowRoll M₀ Φ j : ℝ → ℝ) x)
            (MvPolynomial.map (algebraMap ℚ ℝ) (slowRollPoly k)))) ∧
      ((irHJApprox M₀ Φ N : ℝ → ℝ) x =
        hjThreshold (M₀.1 : ℝ) Φ.1 x * (1 + ∑ k ∈ Finset.Icc 1 N,
          MvPolynomial.eval (fun j ↦ (potSlowRoll M₀ Φ j : ℝ → ℝ) x)
            (MvPolynomial.map (algebraMap ℚ ℝ) (slowRollPoly k)))) ∧
      ((irEffPotApprox M₀ Φ N : ℝ → ℝ) x =
        leadingEffPotential (M₀.1 : ℝ) Φ.1 x * (1 + ∑ k ∈ Finset.Icc 1 N,
          MvPolynomial.eval (fun j ↦ (potSlowRoll M₀ Φ j : ℝ → ℝ) x)
            (MvPolynomial.map (algebraMap ℚ ℝ) (slowRollPoly k)))) := by
  let evalSR (k : ℕ) : ℝ := MvPolynomial.eval (fun j ↦ (potSlowRoll M₀ Φ j : ℝ → ℝ) x)
    (MvPolynomial.map (algebraMap ℚ ℝ) (slowRollPoly k))
  have hterm : ∀ k : ℕ, 1 ≤ k →
      (formalIRHJTerm M₀ Φ k : ℝ → ℝ) x = hjThreshold (M₀.1 : ℝ) Φ.1 x * evalSR k := fun k hk ↦ by
    rw [formalIRHJTerm_apply, formalIRCoeff_eq_smoothU0_mul_slowRollEval M₀ Φ hk,
      Subalgebra.coe_mul, Pi.mul_apply, smoothU0_eq_hjThreshold, slowRollEval_apply]
  have hterm0 : (formalIRHJTerm M₀ Φ 0 : ℝ → ℝ) x = hjThreshold (M₀.1 : ℝ) Φ.1 x := by
    rw [formalIRHJTerm_apply, formalIRCoeff_zero, smoothU0_eq_hjThreshold]
  have hsum_hj : (formalIRHJPartialSum M₀ Φ N : ℝ → ℝ) x =
      hjThreshold (M₀.1 : ℝ) Φ.1 x * (1 + ∑ k ∈ Finset.Icc 1 N, evalSR k) := by
    rw [formalIRHJPartialSum_apply, show Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) from by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
      Finset.sum_insert (by simp), hterm0, mul_add, mul_one, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun k hk ↦ hterm k (Finset.mem_Icc.mp hk).1
  have hsum_eff : (formalIREffPotPartialSum M₀ Φ N : ℝ → ℝ) x =
      leadingEffPotential (M₀.1 : ℝ) Φ.1 x * (1 + ∑ k ∈ Finset.Icc 1 N, evalSR k) := by
    rw [formalIREffPotPartialSum_eq_smul, Subalgebra.coe_smul, Pi.smul_apply, smul_eq_mul,
      hsum_hj, leadingEffPotential_eq_mul_hjThreshold (posReal_pos M₀).ne']; ring
  refine ⟨fun hn ↦ ?_, hsum_hj, hsum_eff, by rw [irHJApprox_def, hsum_hj],
    by rw [irEffPotApprox_def, hsum_eff]⟩
  have h1 := hterm n hn
  refine ⟨by rw [coeff_two_mul_formalIRFamily, ← formalIRHJTerm_apply, h1], ?_, h1, ?_⟩
  · rw [coeff_formalEffPotFamily, coeff_two_mul_formalIRFamily, Subalgebra.coe_mul, Pi.mul_apply,
      ContDiff.coe_algebraMap_smoothSubalgebra_apply, ← formalIRHJTerm_apply, h1,
      leadingEffPotential_eq_mul_hjThreshold (posReal_pos M₀).ne']; ring
  · rw [formalIREffPotTerm_apply, h1, leadingEffPotential_eq_mul_hjThreshold (posReal_pos M₀).ne']
    ring

/-! ### 4. Explicit low-order terms (`n ≤ 4`), corrected LPB eq. (5.4), and Erratum #3 -/

private lemma coeff_two_mul_sq_of_odd_zero (u : PowerSeries SmoothFun)
    (hodd : ∀ k : ℕ, PowerSeries.coeff (2 * k + 1) u = 0) (n : ℕ) :
    PowerSeries.coeff (2 * n) (u ^ 2) =
      ∑ ab ∈ Finset.antidiagonal n,
        PowerSeries.coeff (2 * ab.1) u * PowerSeries.coeff (2 * ab.2) u := by
  classical
  rw [sq, PowerSeries.coeff_mul]
  let E := (Finset.antidiagonal (2 * n)).filter fun pq ↦ pq.1 % 2 = 0 ∧ pq.2 % 2 = 0
  have hfilt :
      (∑ pq ∈ Finset.antidiagonal (2 * n), PowerSeries.coeff pq.1 u * PowerSeries.coeff pq.2 u) =
        ∑ pq ∈ E, PowerSeries.coeff pq.1 u * PowerSeries.coeff pq.2 u := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun pq _ ↦ ?_
    split_ifs with hpq
    · rfl
    · rcases (by omega : pq.1 % 2 = 1 ∨ pq.2 % 2 = 1) with h1 | h2
      · rw [show pq.1 = 2 * (pq.1 / 2) + 1 by omega, hodd, zero_mul]
      · rw [show pq.2 = 2 * (pq.2 / 2) + 1 by omega, hodd, mul_zero]
  rw [hfilt]
  refine (Finset.sum_bij (fun ab _ ↦ (2 * ab.1, 2 * ab.2))
    (fun ab hab ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_antidiagonal.mpr (by have := Finset.mem_antidiagonal.mp hab; omega),
        by omega, by omega⟩)
    (fun _ _ _ _ h ↦ by
      ext <;> [have := congrArg Prod.fst h; have := congrArg Prod.snd h] <;> omega)
    (fun pq hpq ↦ by
      have hm := Finset.mem_filter.mp hpq
      have hs := Finset.mem_antidiagonal.mp hm.1
      refine ⟨(pq.1 / 2, pq.2 / 2), Finset.mem_antidiagonal.mpr (by omega), ?_⟩
      ext <;> dsimp only <;> omega)
    (fun _ _ ↦ rfl)).symm

private lemma formalIR_sq_coeff_even (M₀ : PosReal) (Φ : SmoothPosPotential) {n : ℕ}
    (hn : 1 ≤ n) :
    (∑ ab ∈ Finset.antidiagonal n, formalIRCoeff M₀ Φ ab.1 * formalIRCoeff M₀ Φ ab.2) =
      algebraMap ℝ SmoothFun ((M₀.1 : ℝ) ^ 2) *
        ∑ ab ∈ Finset.antidiagonal (n - 1),
          smoothDeriv (formalIRCoeff M₀ Φ ab.1) * smoothDeriv (formalIRCoeff M₀ Φ ab.2) := by
  have hsq := congrArg (PowerSeries.coeff (2 * n)) (formalIRFamily_sq_eq M₀ Φ)
  have hrhs : PowerSeries.coeff (2 * n)
      (PowerSeries.C (algebraMap ℝ SmoothFun (2 / (M₀.1 : ℝ) ^ 2) * smoothPhi Φ)) = 0 := by
    rw [PowerSeries.coeff_C, ite_eq_right_iff.mpr fun h ↦ by omega]
  have h1 : PowerSeries.coeff (2 * n) (formalIRFamily M₀ Φ ^ 2) =
      ∑ ab ∈ Finset.antidiagonal n, formalIRCoeff M₀ Φ ab.1 * formalIRCoeff M₀ Φ ab.2 := by
    rw [coeff_two_mul_sq_of_odd_zero _ (coeff_two_mul_add_one_formalIRFamily M₀ Φ)]
    simp_rw [coeff_two_mul_formalIRFamily]
  have h2 : PowerSeries.coeff (2 * n)
      (PowerSeries.C (algebraMap ℝ SmoothFun ((M₀.1 : ℝ) ^ 2)) * PowerSeries.X ^ 2 *
        seriesDeriv (formalIRFamily M₀ Φ) ^ 2) =
      algebraMap ℝ SmoothFun ((M₀.1 : ℝ) ^ 2) * ∑ ab ∈ Finset.antidiagonal (n - 1),
        smoothDeriv (formalIRCoeff M₀ Φ ab.1) * smoothDeriv (formalIRCoeff M₀ Φ ab.2) := by
    rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
      ite_eq_left_iff.mpr fun h ↦ by omega, show 2 * n - 2 = 2 * (n - 1) by omega,
      coeff_two_mul_sq_of_odd_zero _ fun k ↦ by
        rw [coeff_seriesDeriv, coeff_two_mul_add_one_formalIRFamily, map_zero]]
    congr 1; refine Finset.sum_congr rfl fun ab _ ↦ ?_
    rw [coeff_seriesDeriv, coeff_seriesDeriv, coeff_two_mul_formalIRFamily,
      coeff_two_mul_formalIRFamily]
  rw [map_sub, h1, h2, hrhs, sub_eq_zero] at hsq; exact hsq

private noncomputable def potRatio (Φ : SmoothPosPotential) (k : ℕ) (x : ℝ) : ℝ :=
  iteratedDeriv k Φ.1 x / Φ.1 x

private lemma hasDerivAt_potRatio (Φ : SmoothPosPotential) (k : ℕ) (x : ℝ) :
    HasDerivAt (potRatio Φ k) (potRatio Φ (k + 1) x - potRatio Φ 1 x * potRatio Φ k x) x := by
  have hd_num : HasDerivAt (iteratedDeriv k Φ.1) (iteratedDeriv (k + 1) Φ.1 x) x := by
    simpa [iteratedDeriv_succ] using (Φ.2.contDiff.differentiable_iteratedDeriv k
      (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top k)) x).hasDerivAt
  have hd_den : HasDerivAt Φ.1 (iteratedDeriv 1 Φ.1 x) x := by
    simpa [iteratedDeriv_one] using (Φ.2.contDiff.differentiable (by simp) x).hasDerivAt
  have hdiv := hd_num.div hd_den (Φ.2.ne_zero x)
  have hne : Φ.1 x ≠ 0 := Φ.2.ne_zero x
  have heq : (iteratedDeriv (k + 1) Φ.1 x * Φ.1 x -
      iteratedDeriv k Φ.1 x * iteratedDeriv 1 Φ.1 x) / Φ.1 x ^ 2 =
      potRatio Φ (k + 1) x - potRatio Φ 1 x * potRatio Φ k x := by
    simp only [potRatio]; field_simp
  exact heq ▸ hdiv

private lemma hasDerivAt_smoothU0 (M₀ : PosReal) (Φ : SmoothPosPotential) (x : ℝ) :
    HasDerivAt (smoothU0 M₀ Φ : ℝ → ℝ)
      ((smoothU0 M₀ Φ : ℝ → ℝ) x * ((1 / 2 : ℝ) * potRatio Φ 1 x)) x := by
  have hsq : (fun t ↦ (smoothU0 M₀ Φ : ℝ → ℝ) t ^ 2) =
      fun t ↦ (2 / (M₀.1 : ℝ) ^ 2) * Φ.1 t := by
    ext t; simpa using congrArg (fun f : SmoothFun ↦ (f : ℝ → ℝ) t) (smoothU0_sq M₀ Φ)
  have hd_u0 := ((smoothFun_contDiff (smoothU0 M₀ Φ)).differentiable (by simp) x).hasDerivAt
  have hd_sq : HasDerivAt (fun t ↦ (smoothU0 M₀ Φ : ℝ → ℝ) t ^ 2)
      (2 * (smoothU0 M₀ Φ : ℝ → ℝ) x * deriv (smoothU0 M₀ Φ : ℝ → ℝ) x) x := by
    simpa [pow_two, two_mul, add_mul, mul_add] using hd_u0.fun_pow 2
  have hd_phi : HasDerivAt (fun t ↦ (2 / (M₀.1 : ℝ) ^ 2) * Φ.1 t)
      ((2 / (M₀.1 : ℝ) ^ 2) * iteratedDeriv 1 Φ.1 x) x := by
    simpa [iteratedDeriv_one] using
      (Φ.2.contDiff.differentiable (by simp) x).hasDerivAt.const_mul (2 / (M₀.1 : ℝ) ^ 2)
  have heq := (hsq ▸ hd_sq).unique hd_phi
  have hpow_eq : (smoothU0 M₀ Φ : ℝ → ℝ) x ^ 2 = (2 / (M₀.1 : ℝ) ^ 2) * Φ.1 x := congrFun hsq x
  have hu0_ne := smoothU0_ne_zero M₀ Φ x
  have hphi_ne := Φ.2.ne_zero x
  have hm_ne := (posReal_pos M₀).ne'
  have hderiv : deriv (smoothU0 M₀ Φ : ℝ → ℝ) x =
      (smoothU0 M₀ Φ : ℝ → ℝ) x * ((1 / 2 : ℝ) * potRatio Φ 1 x) := by
    rw [potRatio]
    apply mul_left_cancel₀ (show 2 * (smoothU0 M₀ Φ : ℝ → ℝ) x ≠ 0 by positivity [hu0_ne])
    calc (2 * (smoothU0 M₀ Φ : ℝ → ℝ) x) * deriv (smoothU0 M₀ Φ : ℝ → ℝ) x
        = (2 / (M₀.1 : ℝ) ^ 2) * iteratedDeriv 1 Φ.1 x := heq
      _ = (smoothU0 M₀ Φ : ℝ → ℝ) x ^ 2 * (iteratedDeriv 1 Φ.1 x / Φ.1 x) := by
          rw [hpow_eq]; field_simp
      _ = _ := by ring
  rwa [hderiv] at hd_u0

private noncomputable def vPoly1 (r : ℕ → ℝ) : ℝ :=
  (1 / 8 : ℝ) * r 1 ^ 2

private noncomputable def vPoly2 (r : ℕ → ℝ) : ℝ :=
  -(13 / 128 : ℝ) * r 1 ^ 4 + (1 / 8 : ℝ) * r 1 ^ 2 * r 2

private noncomputable def vPoly3 (r : ℕ → ℝ) : ℝ :=
  (213 / 1024 : ℝ) * r 1 ^ 6 - (27 / 64 : ℝ) * r 1 ^ 4 * r 2 +
    (5 / 32 : ℝ) * r 1 ^ 2 * r 2 ^ 2 + (1 / 16 : ℝ) * r 1 ^ 3 * r 3

private noncomputable def vPoly4 (r : ℕ → ℝ) : ℝ :=
  -(21949 / 32768 : ℝ) * r 1 ^ 8 + (1907 / 1024 : ℝ) * r 1 ^ 6 * r 2 -
    (351 / 256 : ℝ) * r 1 ^ 4 * r 2 ^ 2 + (7 / 32 : ℝ) * r 1 ^ 2 * r 2 ^ 3 -
    (45 / 128 : ℝ) * r 1 ^ 5 * r 3 + (9 / 32 : ℝ) * r 1 ^ 3 * r 2 * r 3 +
    (1 / 32 : ℝ) * r 1 ^ 4 * r 4

private lemma formalIR_sq_coeff_even_eval (M₀ : PosReal) (Φ : SmoothPosPotential) {n : ℕ}
    (hn : 1 ≤ n) (t : ℝ) :
    (∑ k ∈ Finset.range (n + 1),
        (formalIRCoeff M₀ Φ k : ℝ → ℝ) t * (formalIRCoeff M₀ Φ (n - k) : ℝ → ℝ) t) =
      (M₀.1 : ℝ) ^ 2 * ∑ k ∈ Finset.range n,
        deriv (formalIRCoeff M₀ Φ k : ℝ → ℝ) t *
          deriv (formalIRCoeff M₀ Φ (n - 1 - k) : ℝ → ℝ) t := by
  have h := congrArg (fun f : SmoothFun ↦ (f : ℝ → ℝ) t) (formalIR_sq_coeff_even M₀ Φ hn)
  have hcoe : ∀ (s : Finset (ℕ × ℕ)) (g : ℕ × ℕ → SmoothFun),
      ((∑ x ∈ s, g x : SmoothFun) : ℝ → ℝ) t = ∑ x ∈ s, (g x : ℝ → ℝ) t := by
    intro s g; classical
    induction s using Finset.induction_on with
    | empty => rfl
    | insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx, Subalgebra.coe_add, Pi.add_apply, ih]
  rw [hcoe, Subalgebra.coe_mul, Pi.mul_apply, ContDiff.coe_algebraMap_smoothSubalgebra_apply,
    hcoe, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simp_rw [Nat.succ_eq_add_one] at h; rw [Nat.sub_add_cancel hn] at h
  simpa only [Subalgebra.coe_mul, Pi.mul_apply, smoothDeriv_apply] using h

private lemma deriv_smoothU0_mul (M₀ : PosReal) (Φ : SmoothPosPotential) {g dg : ℝ → ℝ}
    (hg : ∀ t : ℝ, HasDerivAt g (dg t) t) (t : ℝ) :
    deriv (fun s ↦ (smoothU0 M₀ Φ : ℝ → ℝ) s * g s) t =
      (smoothU0 M₀ Φ : ℝ → ℝ) t * ((1 / 2 : ℝ) * potRatio Φ 1 t * g t + dg t) := by
  rw [((hasDerivAt_smoothU0 M₀ Φ t).fun_mul (hg t)).deriv]; ring

private lemma formalIRCoeff_one_two_three_four (M₀ : PosReal) (Φ : SmoothPosPotential) (x : ℝ) :
    let u₀ := (smoothU0 M₀ Φ : ℝ → ℝ) x
    let r := fun k ↦ potRatio Φ k x
    (formalIRCoeff M₀ Φ 1 : ℝ → ℝ) x = u₀ * ((M₀.1 : ℝ) ^ 2 * vPoly1 r) ∧
      (formalIRCoeff M₀ Φ 2 : ℝ → ℝ) x = u₀ * ((M₀.1 : ℝ) ^ 4 * vPoly2 r) ∧
      (formalIRCoeff M₀ Φ 3 : ℝ → ℝ) x = u₀ * ((M₀.1 : ℝ) ^ 6 * vPoly3 r) ∧
      (formalIRCoeff M₀ Φ 4 : ℝ → ℝ) x = u₀ * ((M₀.1 : ℝ) ^ 8 * vPoly4 r) := by
  have hsub : (2 - 1 : ℕ) = 1 ∧ (3 - 1 : ℕ) = 2 ∧ (4 - 1 : ℕ) = 3 := by decide
  have hkill : ∀ t a b : ℝ, 2 * (smoothU0 M₀ Φ : ℝ → ℝ) t * a =
      2 * (smoothU0 M₀ Φ : ℝ → ℝ) t * b → a = b := fun t _ _ ↦
    mul_left_cancel₀ (by positivity [smoothU0_ne_zero M₀ Φ t])
  have hsq1 : ∀ t : ℝ, 2 * (smoothU0 M₀ Φ : ℝ → ℝ) t * (formalIRCoeff M₀ Φ 1 : ℝ → ℝ) t =
      (M₀.1 : ℝ) ^ 2 * deriv (smoothU0 M₀ Φ : ℝ → ℝ) t ^ 2 := fun t ↦ by
    have h := formalIR_sq_coeff_even_eval M₀ Φ (n := 1) (by omega) t
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.sub_zero, Nat.sub_self, formalIRCoeff_zero] at h
    refine Eq.trans ?_ (h.trans ?_) <;> ring
  have hsq2 : ∀ t : ℝ, 2 * (smoothU0 M₀ Φ : ℝ → ℝ) t * (formalIRCoeff M₀ Φ 2 : ℝ → ℝ) t +
      (formalIRCoeff M₀ Φ 1 : ℝ → ℝ) t ^ 2 = (M₀.1 : ℝ) ^ 2 *
        (2 * deriv (smoothU0 M₀ Φ : ℝ → ℝ) t * deriv (formalIRCoeff M₀ Φ 1 : ℝ → ℝ) t) :=
    fun t ↦ by
      have h := formalIR_sq_coeff_even_eval M₀ Φ (n := 2) (by omega) t
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.sub_zero, Nat.sub_self, hsub.1, formalIRCoeff_zero] at h
      refine Eq.trans ?_ (h.trans ?_) <;> ring
  have hsq3 : ∀ t : ℝ, 2 * (smoothU0 M₀ Φ : ℝ → ℝ) t * (formalIRCoeff M₀ Φ 3 : ℝ → ℝ) t +
      2 * (formalIRCoeff M₀ Φ 1 : ℝ → ℝ) t * (formalIRCoeff M₀ Φ 2 : ℝ → ℝ) t = (M₀.1 : ℝ) ^ 2 *
        (2 * deriv (smoothU0 M₀ Φ : ℝ → ℝ) t * deriv (formalIRCoeff M₀ Φ 2 : ℝ → ℝ) t +
          deriv (formalIRCoeff M₀ Φ 1 : ℝ → ℝ) t ^ 2) := fun t ↦ by
    have h := formalIR_sq_coeff_even_eval M₀ Φ (n := 3) (by omega) t
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.sub_zero, Nat.sub_self, hsub.1, hsub.2.1, formalIRCoeff_zero] at h
    refine Eq.trans ?_ (h.trans ?_) <;> ring
  have hsq4 : 2 * (smoothU0 M₀ Φ : ℝ → ℝ) x * (formalIRCoeff M₀ Φ 4 : ℝ → ℝ) x +
      (2 * (formalIRCoeff M₀ Φ 1 : ℝ → ℝ) x * (formalIRCoeff M₀ Φ 3 : ℝ → ℝ) x +
        (formalIRCoeff M₀ Φ 2 : ℝ → ℝ) x ^ 2) =
      (M₀.1 : ℝ) ^ 2 * (2 * deriv (smoothU0 M₀ Φ : ℝ → ℝ) x *
          deriv (formalIRCoeff M₀ Φ 3 : ℝ → ℝ) x + 2 * deriv (formalIRCoeff M₀ Φ 1 : ℝ → ℝ) x *
          deriv (formalIRCoeff M₀ Φ 2 : ℝ → ℝ) x) := by
    have h := formalIR_sq_coeff_even_eval M₀ Φ (n := 4) (by omega) x
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.sub_zero,
      Nat.sub_self, hsub.1, hsub.2.1, hsub.2.2, formalIRCoeff_zero] at h
    refine Eq.trans ?_ (h.trans ?_) <;> ring
  have hd0 : ∀ t : ℝ, deriv (smoothU0 M₀ Φ : ℝ → ℝ) t =
      (smoothU0 M₀ Φ : ℝ → ℝ) t * ((1 / 2 : ℝ) * potRatio Φ 1 t) := fun t ↦
    (hasDerivAt_smoothU0 M₀ Φ t).deriv
  have hu1 : ∀ t : ℝ, (formalIRCoeff M₀ Φ 1 : ℝ → ℝ) t =
      (smoothU0 M₀ Φ : ℝ → ℝ) t * ((M₀.1 : ℝ) ^ 2 * vPoly1 (fun k ↦ potRatio Φ k t)) :=
    fun t ↦ by
      have h := hsq1 t; rw [hd0 t] at h; exact hkill t _ _ (by rw [h]; simp only [vPoly1]; ring)
  have hd1 : ∀ t : ℝ, deriv (formalIRCoeff M₀ Φ 1 : ℝ → ℝ) t =
      (smoothU0 M₀ Φ : ℝ → ℝ) t * ((M₀.1 : ℝ) ^ 2 * (-(3 / 16 : ℝ) * potRatio Φ 1 t ^ 3 +
        (1 / 4 : ℝ) * potRatio Φ 1 t * potRatio Φ 2 t)) := fun t ↦ by
    have hg (s : ℝ) := (((hasDerivAt_potRatio Φ 1 s).fun_pow 2).const_mul (1 / 8 : ℝ)).const_mul
      ((M₀.1 : ℝ) ^ 2)
    rw [show (formalIRCoeff M₀ Φ 1 : ℝ → ℝ) = fun s ↦ (smoothU0 M₀ Φ : ℝ → ℝ) s *
        ((M₀.1 : ℝ) ^ 2 * ((1 / 8 : ℝ) * potRatio Φ 1 s ^ 2)) from funext fun s ↦ hu1 s,
      deriv_smoothU0_mul M₀ Φ hg t]; ring
  have hu2 : ∀ t : ℝ, (formalIRCoeff M₀ Φ 2 : ℝ → ℝ) t =
      (smoothU0 M₀ Φ : ℝ → ℝ) t * ((M₀.1 : ℝ) ^ 4 * vPoly2 (fun k ↦ potRatio Φ k t)) :=
    fun t ↦ by
      have h := hsq2 t; rw [hu1 t, hd0 t, hd1 t] at h
      exact hkill t _ _ (by rw [eq_sub_of_add_eq h]; simp only [vPoly1, vPoly2]; ring)
  have hd2 : ∀ t : ℝ, deriv (formalIRCoeff M₀ Φ 2 : ℝ → ℝ) t = (smoothU0 M₀ Φ : ℝ → ℝ) t *
      ((M₀.1 : ℝ) ^ 4 * ((91 / 256 : ℝ) * potRatio Φ 1 t ^ 5 -
        (23 / 32 : ℝ) * potRatio Φ 1 t ^ 3 * potRatio Φ 2 t +
        (1 / 4 : ℝ) * potRatio Φ 1 t * potRatio Φ 2 t ^ 2 +
        (1 / 8 : ℝ) * potRatio Φ 1 t ^ 2 * potRatio Φ 3 t)) := fun t ↦ by
    have hg (s : ℝ) := ((((hasDerivAt_potRatio Φ 1 s).fun_pow 4).const_mul
      (-(13 / 128 : ℝ))).fun_add ((((hasDerivAt_potRatio Φ 1 s).fun_pow 2).const_mul
        (1 / 8 : ℝ)).fun_mul (hasDerivAt_potRatio Φ 2 s))).const_mul ((M₀.1 : ℝ) ^ 4)
    rw [show (formalIRCoeff M₀ Φ 2 : ℝ → ℝ) = fun s ↦ (smoothU0 M₀ Φ : ℝ → ℝ) s *
        ((M₀.1 : ℝ) ^ 4 * (-(13 / 128 : ℝ) * potRatio Φ 1 s ^ 4 +
          (1 / 8 : ℝ) * potRatio Φ 1 s ^ 2 * potRatio Φ 2 s)) from funext fun s ↦ hu2 s,
      deriv_smoothU0_mul M₀ Φ hg t]; ring
  have hu3 : ∀ t : ℝ, (formalIRCoeff M₀ Φ 3 : ℝ → ℝ) t =
      (smoothU0 M₀ Φ : ℝ → ℝ) t * ((M₀.1 : ℝ) ^ 6 * vPoly3 (fun k ↦ potRatio Φ k t)) :=
    fun t ↦ by
      have h := hsq3 t; rw [hu1 t, hu2 t, hd0 t, hd1 t, hd2 t] at h
      exact hkill t _ _ (by rw [eq_sub_of_add_eq h]; simp only [vPoly1, vPoly2, vPoly3]; ring)
  have hd3 : deriv (formalIRCoeff M₀ Φ 3 : ℝ → ℝ) x =
      (smoothU0 M₀ Φ : ℝ → ℝ) x * ((M₀.1 : ℝ) ^ 6 * (-(2343 / 2048 : ℝ) * potRatio Φ 1 x ^ 7 +
        (1611 / 512 : ℝ) * potRatio Φ 1 x ^ 5 * potRatio Φ 2 x -
        (143 / 64 : ℝ) * potRatio Φ 1 x ^ 3 * potRatio Φ 2 x ^ 2 +
        (5 / 16 : ℝ) * potRatio Φ 1 x * potRatio Φ 2 x ^ 3 -
        (41 / 64 : ℝ) * potRatio Φ 1 x ^ 4 * potRatio Φ 3 x +
        (1 / 2 : ℝ) * potRatio Φ 1 x ^ 2 * potRatio Φ 2 x * potRatio Φ 3 x +
        (1 / 16 : ℝ) * potRatio Φ 1 x ^ 3 * potRatio Φ 4 x)) := by
    have hg (s : ℝ) := ((((((hasDerivAt_potRatio Φ 1 s).fun_pow 6).const_mul
        (213 / 1024 : ℝ)).fun_sub ((((hasDerivAt_potRatio Φ 1 s).fun_pow 4).const_mul
        (27 / 64 : ℝ)).fun_mul (hasDerivAt_potRatio Φ 2 s))).fun_add
      ((((hasDerivAt_potRatio Φ 1 s).fun_pow 2).const_mul (5 / 32 : ℝ)).fun_mul
        ((hasDerivAt_potRatio Φ 2 s).fun_pow 2))).fun_add
      ((((hasDerivAt_potRatio Φ 1 s).fun_pow 3).const_mul (1 / 16 : ℝ)).fun_mul
        (hasDerivAt_potRatio Φ 3 s))).const_mul ((M₀.1 : ℝ) ^ 6)
    rw [show (formalIRCoeff M₀ Φ 3 : ℝ → ℝ) = fun s ↦ (smoothU0 M₀ Φ : ℝ → ℝ) s *
        ((M₀.1 : ℝ) ^ 6 * ((213 / 1024 : ℝ) * potRatio Φ 1 s ^ 6 -
          (27 / 64 : ℝ) * potRatio Φ 1 s ^ 4 * potRatio Φ 2 s +
          (5 / 32 : ℝ) * potRatio Φ 1 s ^ 2 * potRatio Φ 2 s ^ 2 +
          (1 / 16 : ℝ) * potRatio Φ 1 s ^ 3 * potRatio Φ 3 s)) from funext fun s ↦ hu3 s,
      deriv_smoothU0_mul M₀ Φ hg x]; ring
  refine ⟨hu1 x, hu2 x, hu3 x, ?_⟩
  have h := hsq4; rw [hu1 x, hu2 x, hu3 x, hd0 x, hd1 x, hd2 x, hd3] at h
  exact hkill x _ _ (by rw [eq_sub_of_add_eq h]; simp only [vPoly1, vPoly2, vPoly3, vPoly4]; ring)

private lemma exists_smoothPosPotential_jet_eq (n : ℕ) (w : ℕ → ℝ) (hw0 : 0 < w 0) :
    ∃ Φ : SmoothPosPotential, ∀ k ≤ n, iteratedDeriv k Φ.1 0 = w k := by
  let P : ℝ → ℝ := fun x ↦ ∑ j ∈ Finset.range (n + 1), (w j / (j ! : ℝ)) * x ^ j
  have hP0 : P 0 = w 0 := by
    dsimp only [P]; rw [Finset.sum_eq_single 0]
    · simp
    · intro j _ hj0; rw [zero_pow hj0, mul_zero]
    · exact fun h ↦ absurd (Finset.mem_range.mpr (Nat.zero_lt_succ n)) h
  have hPs : ContDiff ℝ ∞ P := ContDiff.sum fun j _ ↦ contDiff_const.mul (contDiff_id.pow j)
  obtain ⟨r, _, hr⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const hPs.continuous) 0
    (by simpa using hP0 ▸ hw0)
  let b : ContDiffBump (0 : ℝ) := ⟨r / 2, r, by positivity, by linarith⟩
  let Φfun : ℝ → ℝ := fun x ↦ b x * P x + (1 - b x)
  have hΦ_smooth : ContDiff ℝ ∞ Φfun := (b.contDiff.mul hPs).add (contDiff_const.sub b.contDiff)
  have hΦ_pos : ∀ x : ℝ, 0 < Φfun x := fun x ↦ by
    by_cases hx : dist x 0 < r
    · have hPx : 0 < P x := hr (Metric.mem_ball.mpr hx)
      by_cases hbx : b x = 0
      · simp [Φfun, hbx]
      · have hmul : 0 < b x * P x := mul_pos (lt_of_le_of_ne b.nonneg (Ne.symm hbx)) hPx
        have hrem : 0 ≤ 1 - b x := sub_nonneg.mpr b.le_one
        dsimp only [Φfun]; linarith
    · simp [Φfun, b.zero_of_le_dist (by simpa [b] using not_lt.mp hx)]
  refine ⟨⟨Φfun, (isSmoothPosPotential_def Φfun).mpr ⟨hΦ_smooth, hΦ_pos⟩⟩, fun k hk ↦ ?_⟩
  have hev : Φfun =ᶠ[𝓝 0] P := by
    filter_upwards [b.eventuallyEq_one] with x hx; dsimp only [Φfun]; rw [hx, Pi.one_apply]; ring
  rw [hev.iteratedDeriv_eq k]
  have hsum : iteratedDeriv k P 0 =
      ∑ j ∈ Finset.range (n + 1), (w j / (j ! : ℝ)) * iteratedDeriv k (fun x : ℝ ↦ x ^ j) 0 := by
    rw [show P = fun z ↦ ∑ j ∈ Finset.range (n + 1), (w j / (j ! : ℝ)) * z ^ j from rfl,
      iteratedDeriv_fun_sum fun j _ ↦ (contDiff_const.mul (contDiff_id.pow j)).contDiffAt]
    exact Finset.sum_congr rfl fun j _ ↦
      iteratedDeriv_const_mul_field (w j / (j ! : ℝ)) (fun x : ℝ ↦ x ^ j)
  rw [hsum]; simp_rw [iteratedDeriv_fun_pow_zero]; rw [Finset.sum_eq_single k]
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]
  · intro j _ hjk; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hjk), Nat.cast_zero, mul_zero]
  · exact fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) h

private lemma eval_map_rat_eq (p : MvPolynomial ℕ ℚ) (w : ℕ → ℝ) :
    MvPolynomial.eval w (MvPolynomial.map (algebraMap ℚ ℝ) p) =
      MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) w p := by
  rw [MvPolynomial.eval_map, MvPolynomial.coe_eval₂Hom]

private lemma ratJetPoly_eq_of_vPoly {n : ℕ} (_hn : 1 ≤ n) (S : MvPolynomial ℕ ℚ)
    (vPoly : (ℕ → ℝ) → ℝ)
    (hv_eq : ∀ Φ : SmoothPosPotential, (formalIRCoeff 1 Φ n : ℝ → ℝ) 0 =
        (smoothU0 1 Φ : ℝ → ℝ) 0 * vPoly (fun k ↦ potRatio Φ k 0))
    (hSv : ∀ w : ℕ → ℝ, w 0 ≠ 0 →
      MvPolynomial.eval w (MvPolynomial.map (algebraMap ℚ ℝ) S) =
        w 0 ^ (2 * n) * vPoly (fun k ↦ w k / w 0))
    (hv_dep : ∀ f g : ℕ → ℝ, (∀ k ≤ n, f k = g k) → vPoly f = vPoly g) : ratJetPoly n = S := by
  apply MvPolynomial.map_injective (algebraMap ℚ ℝ) (FaithfulSMul.algebraMap_injective ℚ ℝ)
  let s : ℕ → Set ℝ := fun j ↦ if j = 0 then Set.Ioi 0 else Set.univ
  have hs : ∀ j : ℕ, (s j).Infinite := fun j ↦ by
    by_cases hj : j = 0 <;> simp [s, hj, Set.Ioi_infinite, Set.infinite_univ]
  refine MvPolynomial.funext_set s hs fun w hw ↦ ?_
  have hw0 : 0 < w 0 := by simpa [s] using hw 0 (Set.mem_univ 0)
  obtain ⟨Φ, hΦ⟩ := exists_smoothPosPotential_jet_eq n w hw0
  have hPhi0 : Φ.1 0 = w 0 := by simpa using hΦ 0 (Nat.zero_le n)
  have h1 := (prop_ExpPhi 1 Φ n 0).1
  rw [← smoothU0_eq_hjThreshold, posReal_one_val, one_pow, mul_one] at h1
  have hv_rat := mul_left_cancel₀ (smoothU0_ne_zero 1 Φ 0) (h1.symm.trans (hv_eq Φ))
  have hv_w : vRatFn n (fun k ↦ iteratedDeriv k Φ.1 0) = vRatFn n w := by
    rw [vRatFn_def, vRatFn_def, iteratedDeriv_zero, hPhi0]
    congr 1; exact eval_eq_of_eqOn_le (hasVarsLe_map (algebraMap ℚ ℝ) (hasVarsLe_ratJetPoly n))
      fun k hk ↦ hΦ k hk
  have hpot : vPoly (fun k ↦ potRatio Φ k 0) = vPoly (fun k ↦ w k / w 0) :=
    hv_dep _ _ fun k hk ↦ by rw [potRatio, hΦ k hk, hPhi0]
  rw [hv_w, hpot, vRatFn_def] at hv_rat
  rw [hSv w hw0.ne', ← hv_rat, mul_div_cancel₀ _ (pow_ne_zero _ hw0.ne')]

/-- Explicit formula for `ratJetPoly 1` (`S₁ = (1/8) X_1^2`). -/
theorem ratJetPoly_one : ratJetPoly 1 = C (1 / 8 : ℚ) * X 1 ^ 2 := by
  refine ratJetPoly_eq_of_vPoly (by omega) _ vPoly1
    (fun Φ ↦ by simpa using (formalIRCoeff_one_two_three_four 1 Φ 0).1)
    (fun w hw0 ↦ ?_) (fun f g h ↦ by simp only [vPoly1, h 1 (by omega)])
  rw [eval_map_rat_eq]; simp only [map_mul, map_pow, MvPolynomial.eval₂Hom_C,
    MvPolynomial.eval₂Hom_X', map_div₀, map_one, map_ofNat, vPoly1]; field_simp

/-- Explicit formula for `ratJetPoly 2`. -/
theorem ratJetPoly_two :
    ratJetPoly 2 = C (-(13 / 128 : ℚ)) * X 1 ^ 4 + C (1 / 8 : ℚ) * X 0 * X 1 ^ 2 * X 2 := by
  refine ratJetPoly_eq_of_vPoly (by omega) _ vPoly2
    (fun Φ ↦ by simpa using (formalIRCoeff_one_two_three_four 1 Φ 0).2.1)
    (fun w hw0 ↦ ?_) (fun f g h ↦ by simp only [vPoly2, h 1 (by omega), h 2 (by omega)])
  rw [eval_map_rat_eq]; simp only [map_add, map_mul, map_pow, map_neg, MvPolynomial.eval₂Hom_C,
    MvPolynomial.eval₂Hom_X', map_div₀, map_one, map_ofNat, vPoly2]; field_simp; ring

/-- Explicit formula for `ratJetPoly 3`. -/
theorem ratJetPoly_three :
    ratJetPoly 3 = C (213 / 1024 : ℚ) * X 1 ^ 6 - C (27 / 64 : ℚ) * X 0 * X 1 ^ 4 * X 2 +
      C (5 / 32 : ℚ) * X 0 ^ 2 * X 1 ^ 2 * X 2 ^ 2 +
      C (1 / 16 : ℚ) * X 0 ^ 2 * X 1 ^ 3 * X 3 := by
  refine ratJetPoly_eq_of_vPoly (by omega) _ vPoly3
    (fun Φ ↦ by simpa using (formalIRCoeff_one_two_three_four 1 Φ 0).2.2.1) (fun w hw0 ↦ ?_)
    (fun f g h ↦ by simp only [vPoly3, h 1 (by omega), h 2 (by omega), h 3 (by omega)])
  rw [eval_map_rat_eq]; simp only [map_add, map_sub, map_mul, map_pow, MvPolynomial.eval₂Hom_C,
    MvPolynomial.eval₂Hom_X', map_div₀, map_one, map_ofNat, vPoly3]; field_simp; ring

/-- Explicit formula for `ratJetPoly 4`. -/
theorem ratJetPoly_four :
    ratJetPoly 4 = C (-(21949 / 32768 : ℚ)) * X 1 ^ 8 +
      C (1907 / 1024 : ℚ) * X 0 * X 1 ^ 6 * X 2 -
      C (351 / 256 : ℚ) * X 0 ^ 2 * X 1 ^ 4 * X 2 ^ 2 +
      C (7 / 32 : ℚ) * X 0 ^ 3 * X 1 ^ 2 * X 2 ^ 3 -
      C (45 / 128 : ℚ) * X 0 ^ 2 * X 1 ^ 5 * X 3 +
      C (9 / 32 : ℚ) * X 0 ^ 3 * X 1 ^ 3 * X 2 * X 3 +
      C (1 / 32 : ℚ) * X 0 ^ 3 * X 1 ^ 4 * X 4 := by
  refine ratJetPoly_eq_of_vPoly (by omega) _ vPoly4
    (fun Φ ↦ by simpa using (formalIRCoeff_one_two_three_four 1 Φ 0).2.2.2) (fun w hw0 ↦ ?_)
    (fun f g h ↦ by
      simp only [vPoly4, h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega)])
  rw [eval_map_rat_eq]; simp only [map_add, map_sub, map_mul, map_pow, map_neg,
    MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', map_div₀, map_one, map_ofNat, vPoly4]
  field_simp; ring

/-- Explicit formula for `vRatFn 1`. -/
theorem vRatFn_one (w : ℕ → ℝ) : vRatFn 1 w = (1 / 8 : ℝ) * w 1 ^ 2 / w 0 ^ 2 := by
  rw [vRatFn_def, ratJetPoly_one, eval_map_rat_eq]; simp only [map_mul, map_pow,
    MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', map_div₀, map_one, map_ofNat]

/-- Explicit formula for `vRatFn 2`. -/
theorem vRatFn_two (w : ℕ → ℝ) :
    vRatFn 2 w = (-(13 / 128 : ℝ) * w 1 ^ 4 + (1 / 8 : ℝ) * w 0 * w 1 ^ 2 * w 2) / w 0 ^ 4 := by
  rw [vRatFn_def, ratJetPoly_two, eval_map_rat_eq]; simp only [map_add, map_mul, map_pow,
    map_neg, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', map_div₀, map_one, map_ofNat]

/-- Explicit formula for `vRatFn 3`. -/
theorem vRatFn_three (w : ℕ → ℝ) :
    vRatFn 3 w = ((213 / 1024 : ℝ) * w 1 ^ 6 - (27 / 64 : ℝ) * w 0 * w 1 ^ 4 * w 2 +
      (5 / 32 : ℝ) * w 0 ^ 2 * w 1 ^ 2 * w 2 ^ 2 +
      (1 / 16 : ℝ) * w 0 ^ 2 * w 1 ^ 3 * w 3) / w 0 ^ 6 := by
  rw [vRatFn_def, ratJetPoly_three, eval_map_rat_eq]; simp only [map_add, map_sub, map_mul,
    map_pow, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', map_div₀, map_one, map_ofNat]

/-- Explicit formula for `vRatFn 4`. -/
theorem vRatFn_four (w : ℕ → ℝ) :
    vRatFn 4 w = (-(21949 / 32768 : ℝ) * w 1 ^ 8 + (1907 / 1024 : ℝ) * w 0 * w 1 ^ 6 * w 2 -
      (351 / 256 : ℝ) * w 0 ^ 2 * w 1 ^ 4 * w 2 ^ 2 +
      (7 / 32 : ℝ) * w 0 ^ 3 * w 1 ^ 2 * w 2 ^ 3 -
      (45 / 128 : ℝ) * w 0 ^ 2 * w 1 ^ 5 * w 3 +
      (9 / 32 : ℝ) * w 0 ^ 3 * w 1 ^ 3 * w 2 * w 3 +
      (1 / 32 : ℝ) * w 0 ^ 3 * w 1 ^ 4 * w 4) / w 0 ^ 8 := by
  rw [vRatFn_def, ratJetPoly_four, eval_map_rat_eq]; simp only [map_add, map_sub, map_mul,
    map_pow, map_neg, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', map_div₀, map_one,
    map_ofNat]

/-- Explicit slow-roll polynomial `σ₁ = (1/8) X₀`. -/
theorem slowRollPoly_one : slowRollPoly 1 = C (1 / 8 : ℚ) * X 0 := by
  refine (slowRollPoly_unique_eval (by omega) one_ne_zero fun w hw0 ↦ ?_).symm
  have hw0' := hw0.ne'; rw [vRatFn_one, eval_map_rat_eq]
  simp only [map_mul, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', betaRatFn_zero,
    map_div₀, map_one, map_ofNat]; field_simp; ring

/-- Explicit slow-roll polynomial `σ₂ = -(13/128) X₀² + (1/8) X₀ X₁`. -/
theorem slowRollPoly_two :
    slowRollPoly 2 = C (-(13 / 128 : ℚ)) * X 0 ^ 2 + C (1 / 8 : ℚ) * X 0 * X 1 := by
  refine (slowRollPoly_unique_eval (by omega) one_ne_zero fun w hw0 ↦ ?_).symm
  have hw0' := hw0.ne'; rw [vRatFn_two, eval_map_rat_eq]
  simp only [map_add, map_mul, map_pow, map_neg, MvPolynomial.eval₂Hom_C,
    MvPolynomial.eval₂Hom_X', betaRatFn_zero, betaRatFn_succ, map_div₀, map_one, map_ofNat]
  field_simp; ring

/-- Explicit slow-roll polynomial `σ₃`. -/
theorem slowRollPoly_three :
    slowRollPoly 3 = C (213 / 1024 : ℚ) * X 0 ^ 3 - C (27 / 64 : ℚ) * X 0 ^ 2 * X 1 +
      C (5 / 32 : ℚ) * X 0 * X 1 ^ 2 + C (1 / 16 : ℚ) * X 0 * X 2 := by
  refine (slowRollPoly_unique_eval (by omega) one_ne_zero fun w hw0 ↦ ?_).symm
  have hw0' := hw0.ne'; rw [vRatFn_three, eval_map_rat_eq]
  simp only [map_add, map_sub, map_mul, map_pow, MvPolynomial.eval₂Hom_C,
    MvPolynomial.eval₂Hom_X', betaRatFn_zero, betaRatFn_succ, map_div₀, map_one, map_ofNat]
  field_simp; ring

/-- Explicit slow-roll polynomial `σ₄`. -/
theorem slowRollPoly_four :
    slowRollPoly 4 = C (-(21949 / 32768 : ℚ)) * X 0 ^ 4 +
      C (1907 / 1024 : ℚ) * X 0 ^ 3 * X 1 - C (351 / 256 : ℚ) * X 0 ^ 2 * X 1 ^ 2 +
      C (7 / 32 : ℚ) * X 0 * X 1 ^ 3 - C (45 / 128 : ℚ) * X 0 ^ 2 * X 2 +
      C (9 / 32 : ℚ) * X 0 * X 1 * X 2 + C (1 / 32 : ℚ) * X 0 * X 3 := by
  refine (slowRollPoly_unique_eval (by omega) one_ne_zero fun w hw0 ↦ ?_).symm
  have hw0' := hw0.ne'; rw [vRatFn_four, eval_map_rat_eq]
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, MvPolynomial.eval₂Hom_C,
    MvPolynomial.eval₂Hom_X', betaRatFn_zero, betaRatFn_succ, map_div₀, map_one, map_ofNat]
  field_simp; ring

/-- Corrected fourth-order LPB polynomial in reduced slow-roll functions (`single.tex:2959–2966`).
-/
noncomputable def lpbFourthOrderMain (M₀ : PosReal) (Φ : SmoothPosPotential) (x : ℝ) : ℝ :=
  let ε := (reducedSlowRollZero M₀ Φ : ℝ → ℝ) x
  let η := (reducedSlowRollOne M₀ Φ : ℝ → ℝ) x
  let xiSq := (reducedSlowRollXiSq M₀ Φ : ℝ → ℝ) x
  let zetaCube := (reducedSlowRollZetaCube M₀ Φ : ℝ → ℝ) x
  1 + ε / 3 - ε ^ 2 / 3 + (25 / 27 : ℝ) * ε ^ 3 - (109 / 27 : ℝ) * ε ^ 4 +
    (2 / 9 : ℝ) * ε * η - (26 / 27 : ℝ) * ε ^ 2 * η + (460 / 81 : ℝ) * ε ^ 3 * η +
    (5 / 27 : ℝ) * ε * η ^ 2 - (172 / 81 : ℝ) * ε ^ 2 * η ^ 2 + (14 / 81 : ℝ) * ε * η ^ 3 +
    (2 / 27 : ℝ) * ε * xiSq - (44 / 81 : ℝ) * ε ^ 2 * xiSq + (2 / 9 : ℝ) * ε * η * xiSq +
    (2 / 81 : ℝ) * ε * zetaCube

theorem lpbFourthOrderMain_def (M₀ : PosReal) (Φ : SmoothPosPotential) (x : ℝ) :
    lpbFourthOrderMain M₀ Φ x =
      let ε := (reducedSlowRollZero M₀ Φ : ℝ → ℝ) x
      let η := (reducedSlowRollOne M₀ Φ : ℝ → ℝ) x
      let xiSq := (reducedSlowRollXiSq M₀ Φ : ℝ → ℝ) x
      let zetaCube := (reducedSlowRollZetaCube M₀ Φ : ℝ → ℝ) x
      1 + ε / 3 - ε ^ 2 / 3 + (25 / 27 : ℝ) * ε ^ 3 - (109 / 27 : ℝ) * ε ^ 4 +
        (2 / 9 : ℝ) * ε * η - (26 / 27 : ℝ) * ε ^ 2 * η + (460 / 81 : ℝ) * ε ^ 3 * η +
        (5 / 27 : ℝ) * ε * η ^ 2 - (172 / 81 : ℝ) * ε ^ 2 * η ^ 2 + (14 / 81 : ℝ) * ε * η ^ 3 +
        (2 / 27 : ℝ) * ε * xiSq - (44 / 81 : ℝ) * ε ^ 2 * xiSq + (2 / 9 : ℝ) * ε * η * xiSq +
        (2 / 81 : ℝ) * ε * zetaCube := by rfl

/-- Explicit `O(M₀^{10})` remainder coefficient of `(V_IR^{(4)} / V₀)^2`. -/
noncomputable def lpbFourthOrderRem (M₀ : PosReal) (Φ : SmoothPosPotential) (x : ℝ) : ℝ :=
  let v : ℕ → ℝ := fun k ↦ vRatFn k (fun j ↦ iteratedDeriv j Φ.1 x)
  2 * v 1 * v 4 + 2 * v 2 * v 3 + (M₀.1 : ℝ) ^ 2 * (v 3 ^ 2 + 2 * v 2 * v 4) +
    2 * (M₀.1 : ℝ) ^ 4 * v 3 * v 4 + (M₀.1 : ℝ) ^ 6 * v 4 ^ 2

theorem lpbFourthOrderRem_def (M₀ : PosReal) (Φ : SmoothPosPotential) (x : ℝ) :
    lpbFourthOrderRem M₀ Φ x =
      let v : ℕ → ℝ := fun k ↦ vRatFn k (fun j ↦ iteratedDeriv j Φ.1 x)
      2 * v 1 * v 4 + 2 * v 2 * v 3 + (M₀.1 : ℝ) ^ 2 * (v 3 ^ 2 + 2 * v 2 * v 4) +
        2 * (M₀.1 : ℝ) ^ 4 * v 3 * v 4 + (M₀.1 : ℝ) ^ 6 * v 4 ^ 2 := by rfl

/-- Corrected fourth-order LPB slow-roll expansion (`single.tex:2959–2966`) for
`(V_IR^{(4)} / V₀)^2`, incorporating `^2` on LHS, `1 +` on RHS, and `ζ³` for `σ³`. -/
theorem lpb_fourth_order_eq (M₀ : PosReal) (Φ : SmoothPosPotential) (x : ℝ) :
    ((irEffPotApprox M₀ Φ 4 : ℝ → ℝ) x / leadingEffPotential (M₀.1 : ℝ) Φ.1 x) ^ 2 =
      lpbFourthOrderMain M₀ Φ x + (M₀.1 : ℝ) ^ 10 * lpbFourthOrderRem M₀ Φ x := by
  have hV_ne : leadingEffPotential (M₀.1 : ℝ) Φ.1 x ≠ 0 := by
    rw [leadingEffPotential_def]
    exact mul_ne_zero (posReal_pos M₀).ne' (Real.sqrt_pos.mpr (by linarith [Φ.2.pos x])).ne'
  let v : ℕ → ℝ := fun k ↦ vRatFn k (fun j ↦ iteratedDeriv j Φ.1 x)
  have hrat : (irEffPotApprox M₀ Φ 4 : ℝ → ℝ) x / leadingEffPotential (M₀.1 : ℝ) Φ.1 x =
      1 + (M₀.1 : ℝ) ^ 2 * v 1 + (M₀.1 : ℝ) ^ 4 * v 2 + (M₀.1 : ℝ) ^ 6 * v 3 +
        (M₀.1 : ℝ) ^ 8 * v 4 := by
    rw [irEffPotApprox_apply, mul_div_cancel_left₀ _ hV_ne]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, vRatFn_zero]
    ring
  have hs : ∀ k : ℕ, 1 ≤ k → (M₀.1 : ℝ) ^ (2 * k) * v k =
        MvPolynomial.eval (fun j ↦ (potSlowRoll M₀ Φ j : ℝ → ℝ) x)
          (MvPolynomial.map (algebraMap ℚ ℝ) (slowRollPoly k)) := fun k hk ↦ by
    rw [vRatFn_eq_eval_slowRollPoly hk (M₀.1 : ℝ) _
      (by rw [iteratedDeriv_zero]; exact Φ.2.ne_zero x)]
    simp_rw [potSlowRoll_apply]
  have hβ0 : (potSlowRoll M₀ Φ 0 : ℝ → ℝ) x =
      (4 / 3 : ℝ) * (reducedSlowRollZero M₀ Φ : ℝ → ℝ) x := by
    rw [reducedSlowRollZero_apply]; ring
  have hβ1 : (potSlowRoll M₀ Φ 1 : ℝ → ℝ) x =
      (2 / 3 : ℝ) * (reducedSlowRollOne M₀ Φ : ℝ → ℝ) x := by
    rw [reducedSlowRollOne_apply]; ring
  have hβ2 : (potSlowRoll M₀ Φ 2 : ℝ → ℝ) x =
      (4 / 9 : ℝ) * (reducedSlowRollXiSq M₀ Φ : ℝ → ℝ) x := by
    rw [reducedSlowRollXiSq_apply]; ring
  have hβ3 : (potSlowRoll M₀ Φ 3 : ℝ → ℝ) x =
      (8 / 27 : ℝ) * (reducedSlowRollZetaCube M₀ Φ : ℝ → ℝ) x := by
    rw [reducedSlowRollZetaCube_apply]; ring
  have hs1 := hs 1 (by omega)
  rw [slowRollPoly_one, eval_map_rat_eq, show (2 : ℕ) * 1 = 2 from rfl] at hs1
  simp only [map_mul, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', map_div₀, map_one,
    map_ofNat, hβ0] at hs1
  have hs2 := hs 2 (by omega)
  rw [slowRollPoly_two, eval_map_rat_eq, show (2 : ℕ) * 2 = 4 from rfl] at hs2
  simp only [map_add, map_mul, map_pow, map_neg, MvPolynomial.eval₂Hom_C,
    MvPolynomial.eval₂Hom_X', map_div₀, map_one, map_ofNat, hβ0, hβ1] at hs2
  have hs3 := hs 3 (by omega)
  rw [slowRollPoly_three, eval_map_rat_eq, show (2 : ℕ) * 3 = 6 from rfl] at hs3
  simp only [map_add, map_sub, map_mul, map_pow, MvPolynomial.eval₂Hom_C,
    MvPolynomial.eval₂Hom_X', map_div₀, map_one, map_ofNat, hβ0, hβ1, hβ2] at hs3
  have hs4 := hs 4 (by omega)
  rw [slowRollPoly_four, eval_map_rat_eq, show (2 : ℕ) * 4 = 8 from rfl] at hs4
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, MvPolynomial.eval₂Hom_C,
    MvPolynomial.eval₂Hom_X', map_div₀, map_one, map_ofNat, hβ0, hβ1, hβ2, hβ3] at hs4
  rw [hrat]
  have hsq_alg : (1 + (M₀.1 : ℝ) ^ 2 * v 1 + (M₀.1 : ℝ) ^ 4 * v 2 + (M₀.1 : ℝ) ^ 6 * v 3 +
        (M₀.1 : ℝ) ^ 8 * v 4) ^ 2 =
      (1 + 2 * ((M₀.1 : ℝ) ^ 2 * v 1) + (2 * ((M₀.1 : ℝ) ^ 4 * v 2) + ((M₀.1 : ℝ) ^ 2 * v 1) ^ 2) +
          (2 * ((M₀.1 : ℝ) ^ 6 * v 3) + 2 * ((M₀.1 : ℝ) ^ 2 * v 1) * ((M₀.1 : ℝ) ^ 4 * v 2)) +
          (2 * ((M₀.1 : ℝ) ^ 8 * v 4) + 2 * ((M₀.1 : ℝ) ^ 2 * v 1) * ((M₀.1 : ℝ) ^ 6 * v 3) +
            ((M₀.1 : ℝ) ^ 4 * v 2) ^ 2)) +
        (2 * ((M₀.1 : ℝ) ^ 2 * v 1) * ((M₀.1 : ℝ) ^ 8 * v 4) +
          2 * ((M₀.1 : ℝ) ^ 4 * v 2) * ((M₀.1 : ℝ) ^ 6 * v 3) +
          ((M₀.1 : ℝ) ^ 6 * v 3) ^ 2 + 2 * ((M₀.1 : ℝ) ^ 4 * v 2) * ((M₀.1 : ℝ) ^ 8 * v 4) +
          2 * ((M₀.1 : ℝ) ^ 6 * v 3) * ((M₀.1 : ℝ) ^ 8 * v 4) + ((M₀.1 : ℝ) ^ 8 * v 4) ^ 2) := by
    ring
  rw [hsq_alg]
  congr 1
  · rw [hs1, hs2, hs3, hs4]; dsimp only [lpbFourthOrderMain]; ring
  · dsimp only [lpbFourthOrderRem, v]; ring

private lemma abs_add5_le (a b c d e : ℝ) :
    |a + b + c + d + e| ≤ |a| + |b| + |c| + |d| + |e| := by
  linarith [abs_add_le (a + b + c + d) e, abs_add_le (a + b + c) d,
    abs_add_le (a + b) c, abs_add_le a b]

/-- Uniform `O(M₀^{10})` remainder bound for the corrected LPB fourth-order expansion on
`0 < M₀ ≤ 1`. -/
theorem lpb_fourth_order_bound (Φ : SmoothPosPotential) (x : ℝ) :
    let v : ℕ → ℝ := fun k ↦ vRatFn k (fun j ↦ iteratedDeriv j Φ.1 x)
    let C : ℝ := (|v 3| + |v 4|) ^ 2 + 2 * (|v 1| + |v 2|) * |v 4| + 2 * |v 2| * |v 3|
    0 ≤ C ∧ ∀ M₀ : PosReal, (M₀.1 : ℝ) ≤ 1 →
      |((irEffPotApprox M₀ Φ 4 : ℝ → ℝ) x / leadingEffPotential (M₀.1 : ℝ) Φ.1 x) ^ 2 -
        lpbFourthOrderMain M₀ Φ x| ≤ C * (M₀.1 : ℝ) ^ 10 := by
  dsimp only; refine ⟨by positivity, fun M₀ hM₀ ↦ ?_⟩
  rw [lpb_fourth_order_eq, add_sub_cancel_left, abs_mul, abs_pow, abs_of_pos (posReal_pos M₀),
    mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (posReal_pos M₀).le 10)
  rw [lpbFourthOrderRem_def]
  set v : ℕ → ℝ := fun k ↦ vRatFn k (fun j ↦ iteratedDeriv j Φ.1 x)
  have hm2 : (M₀.1 : ℝ) ^ 2 ≤ 1 := pow_le_one₀ (posReal_pos M₀).le hM₀
  have hm4 : (M₀.1 : ℝ) ^ 4 ≤ 1 := pow_le_one₀ (posReal_pos M₀).le hM₀
  have hm6 : (M₀.1 : ℝ) ^ 6 ≤ 1 := pow_le_one₀ (posReal_pos M₀).le hM₀
  have h0 := abs_add5_le (2 * v 1 * v 4) (2 * v 2 * v 3)
    ((M₀.1 : ℝ) ^ 2 * (v 3 ^ 2 + 2 * v 2 * v 4))
    (2 * (M₀.1 : ℝ) ^ 4 * v 3 * v 4) ((M₀.1 : ℝ) ^ 6 * v 4 ^ 2)
  have ha := abs_add_le (v 3 ^ 2) (2 * v 2 * v 4)
  simp only [abs_mul, abs_pow, abs_of_pos (posReal_pos M₀),
    show |(2 : ℝ)| = 2 by norm_num] at h0 ha
  have htri : |2 * v 1 * v 4 + 2 * v 2 * v 3 + (M₀.1 : ℝ) ^ 2 * (v 3 ^ 2 + 2 * v 2 * v 4) +
      2 * (M₀.1 : ℝ) ^ 4 * v 3 * v 4 + (M₀.1 : ℝ) ^ 6 * v 4 ^ 2| ≤
      2 * |v 1| * |v 4| + 2 * |v 2| * |v 3| + (M₀.1 : ℝ) ^ 2 * (|v 3| ^ 2 + 2 * |v 2| * |v 4|) +
        2 * (M₀.1 : ℝ) ^ 4 * |v 3| * |v 4| + (M₀.1 : ℝ) ^ 6 * |v 4| ^ 2 := by
    nlinarith [pow_nonneg (posReal_pos M₀).le 2]
  calc _ ≤ 2 * |v 1| * |v 4| + 2 * |v 2| * |v 3| +
          (M₀.1 : ℝ) ^ 2 * (|v 3| ^ 2 + 2 * |v 2| * |v 4|) +
          2 * (M₀.1 : ℝ) ^ 4 * |v 3| * |v 4| + (M₀.1 : ℝ) ^ 6 * |v 4| ^ 2 := htri
    _ ≤ 2 * |v 1| * |v 4| + 2 * |v 2| * |v 3| + 1 * (|v 3| ^ 2 + 2 * |v 2| * |v 4|) +
          2 * 1 * |v 3| * |v 4| + 1 * |v 4| ^ 2 := by gcongr
    _ = (|v 3| + |v 4|) ^ 2 + 2 * (|v 1| + |v 2|) * |v 4| + 2 * |v 2| * |v 3| := by ring

private lemma not_exists_bound_mul_pow_ten {f : PosReal → ℝ} {c : ℝ} (hc : 0 < c) {k : ℕ}
    (hk : k < 10) (hf : ∀ (m : ℝ) (hm : 0 < m), m ≤ 1 → c * m ^ k ≤ |f (mkPosReal m hm)|) :
    ¬ ∃ C : ℝ, ∀ M₀ : PosReal, (M₀.1 : ℝ) ≤ 1 → |f M₀| ≤ C * (M₀.1 : ℝ) ^ 10 := by
  rintro ⟨C, hC⟩
  let m : ℝ := min 1 (c / (2 * max C 1 + 1))
  have hm_pos : 0 < m := lt_min one_pos (by positivity)
  have hm_le : m ≤ 1 := min_le_left _ _
  have h := hC (mkPosReal m hm_pos) (by simpa [mkPosReal_val] using hm_le)
  rw [mkPosReal_val] at h
  have hlow := hf m hm_pos hm_le
  have hpow : m ^ (10 - k) ≤ m := by
    calc m ^ (10 - k) = m ^ (10 - k - 1) * m := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ 10 - k)]
      _ ≤ 1 * m := mul_le_mul_of_nonneg_right (pow_le_one₀ hm_pos.le hm_le) hm_pos.le
      _ = m := one_mul m
  have hcm : C * m ^ 10 ≤ (max C 1 * m) * m ^ k := by
    rw [show m ^ 10 = m ^ (10 - k) * m ^ k by rw [← pow_add, Nat.sub_add_cancel hk.le]]
    calc C * (m ^ (10 - k) * m ^ k) ≤ max C 1 * (m ^ (10 - k) * m ^ k) :=
          mul_le_mul_of_nonneg_right (le_max_left C 1) (by positivity)
      _ = (max C 1 * m ^ (10 - k)) * m ^ k := by ring
      _ ≤ (max C 1 * m) * m ^ k := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow
          (le_trans zero_le_one (le_max_right C 1))) (by positivity)
  have hlt : max C 1 * m < c := by
    have hd : 0 < 2 * max C 1 + 1 := by positivity
    calc max C 1 * m ≤ max C 1 * (c / (2 * max C 1 + 1)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (le_trans zero_le_one (le_max_right C 1))
      _ < c := by rw [mul_div_assoc', div_lt_iff₀ hd]; nlinarith [le_max_right C 1]
  have hlt2 : (max C 1 * m) * m ^ k < c * m ^ k := mul_lt_mul_of_pos_right hlt (pow_pos hm_pos k)
  linarith

/-- Concrete smooth positive potential `Φ(x) = exp x`. -/
noncomputable def expSmoothPosPotential : SmoothPosPotential :=
  ⟨Real.exp, (isSmoothPosPotential_def Real.exp).mpr ⟨Real.contDiff_exp, Real.exp_pos⟩⟩

/-- Erratum #3 counterexamples (`single.tex:2959–2966`) on `Φ(x) = exp x` at `x = 0`:
both at `M₀ = 1` and asymptotically as `M₀ → 0⁺`, the un-squared ratio `V_IR / V₀` fails to
match either the literal RHS (missing `1 +`) or the offset RHS (with `1 +`) up to `O(M₀^{10})`. -/
theorem erratum_lpb_fourth_order :
    let Φ := expSmoothPosPotential
    ((irEffPotApprox 1 Φ 1 : ℝ → ℝ) 0 / leadingEffPotential 1 Φ.1 0 = (9 / 8 : ℝ) ∧
      (reducedSlowRollZero 1 Φ : ℝ → ℝ) 0 / 3 = (1 / 4 : ℝ) ∧
      (irEffPotApprox 1 Φ 1 : ℝ → ℝ) 0 / leadingEffPotential 1 Φ.1 0 ≠
        (reducedSlowRollZero 1 Φ : ℝ → ℝ) 0 / 3) ∧
      ((irEffPotApprox 1 Φ 4 : ℝ → ℝ) 0 / leadingEffPotential 1 Φ.1 0 = (37827 / 32768 : ℝ) ∧
        lpbFourthOrderMain 1 Φ 0 - 1 = (85 / 256 : ℝ) ∧
        lpbFourthOrderMain 1 Φ 0 = (341 / 256 : ℝ) ∧
        (irEffPotApprox 1 Φ 4 : ℝ → ℝ) 0 / leadingEffPotential 1 Φ.1 0 ≠
          lpbFourthOrderMain 1 Φ 0 - 1 ∧
        (irEffPotApprox 1 Φ 4 : ℝ → ℝ) 0 / leadingEffPotential 1 Φ.1 0 ≠
          lpbFourthOrderMain 1 Φ 0) ∧
      (¬ ∃ C : ℝ, ∀ M₀ : PosReal, (M₀.1 : ℝ) ≤ 1 →
        |((irEffPotApprox M₀ Φ 4 : ℝ → ℝ) 0 / leadingEffPotential (M₀.1 : ℝ) Φ.1 0) -
          (lpbFourthOrderMain M₀ Φ 0 - 1)| ≤ C * (M₀.1 : ℝ) ^ 10) ∧
      (¬ ∃ C : ℝ, ∀ M₀ : PosReal, (M₀.1 : ℝ) ≤ 1 →
        |((irEffPotApprox M₀ Φ 4 : ℝ → ℝ) 0 / leadingEffPotential (M₀.1 : ℝ) Φ.1 0) -
          lpbFourthOrderMain M₀ Φ 0| ≤ C * (M₀.1 : ℝ) ^ 10) := by
  let Φ := expSmoothPosPotential
  have hjet : ∀ k : ℕ, iteratedDeriv k Φ.1 0 = 1 := fun k ↦ by
    change iteratedDeriv k Real.exp 0 = 1
    rw [iteratedDeriv_eq_iterate, Real.iter_deriv_exp, Real.exp_zero]
  have hV_ne : ∀ M₀ : PosReal, leadingEffPotential (M₀.1 : ℝ) Φ.1 0 ≠ 0 := fun M₀ ↦ by
    rw [leadingEffPotential_def]
    exact mul_ne_zero (posReal_pos M₀).ne' (Real.sqrt_pos.mpr (by linarith [Φ.2.pos 0])).ne'
  have hv1 : vRatFn 1 (fun j ↦ iteratedDeriv j Φ.1 0) = (1 / 8 : ℝ) := by
    rw [vRatFn_one, hjet 0, hjet 1]; norm_num
  have hv2 : vRatFn 2 (fun j ↦ iteratedDeriv j Φ.1 0) = (3 / 128 : ℝ) := by
    rw [vRatFn_two, hjet 0, hjet 1, hjet 2]; norm_num
  have hv3 : vRatFn 3 (fun j ↦ iteratedDeriv j Φ.1 0) = (5 / 1024 : ℝ) := by
    rw [vRatFn_three, hjet 0, hjet 1, hjet 2, hjet 3]; norm_num
  have hv4 : vRatFn 4 (fun j ↦ iteratedDeriv j Φ.1 0) = (35 / 32768 : ℝ) := by
    rw [vRatFn_four, hjet 0, hjet 1, hjet 2, hjet 3, hjet 4]; norm_num
  have hR1 : ∀ M₀ : PosReal,
      (irEffPotApprox M₀ Φ 1 : ℝ → ℝ) 0 / leadingEffPotential (M₀.1 : ℝ) Φ.1 0 =
        1 + (1 / 8 : ℝ) * (M₀.1 : ℝ) ^ 2 := fun M₀ ↦ by
    rw [irEffPotApprox_apply, mul_div_cancel_left₀ _ (hV_ne M₀),
      show Finset.range 2 = {0, 1} from rfl, Finset.sum_pair (by decide), vRatFn_zero, hv1]; ring
  have hR4 : ∀ M₀ : PosReal,
      (irEffPotApprox M₀ Φ 4 : ℝ → ℝ) 0 / leadingEffPotential (M₀.1 : ℝ) Φ.1 0 =
        1 + (1 / 8 : ℝ) * (M₀.1 : ℝ) ^ 2 + (3 / 128 : ℝ) * (M₀.1 : ℝ) ^ 4 +
          (5 / 1024 : ℝ) * (M₀.1 : ℝ) ^ 6 + (35 / 32768 : ℝ) * (M₀.1 : ℝ) ^ 8 := fun M₀ ↦ by
    rw [irEffPotApprox_apply, mul_div_cancel_left₀ _ (hV_ne M₀)]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      vRatFn_zero, hv1, hv2, hv3, hv4]; ring
  have hM : ∀ M₀ : PosReal, lpbFourthOrderMain M₀ Φ 0 =
      1 + (1 / 4 : ℝ) * (M₀.1 : ℝ) ^ 2 + (1 / 16 : ℝ) * (M₀.1 : ℝ) ^ 4 +
        (1 / 64 : ℝ) * (M₀.1 : ℝ) ^ 6 + (1 / 256 : ℝ) * (M₀.1 : ℝ) ^ 8 := fun M₀ ↦ by
    rw [lpbFourthOrderMain_def, reducedSlowRollZero_apply, reducedSlowRollOne_apply,
      reducedSlowRollXiSq_apply, reducedSlowRollZetaCube_apply, potSlowRoll_apply,
      potSlowRoll_apply, potSlowRoll_apply, potSlowRoll_apply, betaRatFn_zero, betaRatFn_succ,
      betaRatFn_succ, betaRatFn_succ, hjet 0, hjet 1, hjet 2, hjet 3, hjet 4]; ring
  have heps1 : (reducedSlowRollZero 1 Φ : ℝ → ℝ) 0 = (3 / 4 : ℝ) := by
    rw [reducedSlowRollZero_apply, potSlowRoll_apply, betaRatFn_zero, hjet 0, hjet 1,
      posReal_one_val]; norm_num
  have hr1_one : (irEffPotApprox 1 Φ 1 : ℝ → ℝ) 0 / leadingEffPotential 1 Φ.1 0 =
      (9 / 8 : ℝ) := by
    have h := hR1 1; rw [posReal_one_val] at h; linarith
  have hr4_one : (irEffPotApprox 1 Φ 4 : ℝ → ℝ) 0 / leadingEffPotential 1 Φ.1 0 =
      (37827 / 32768 : ℝ) := by
    have h := hR4 1; rw [posReal_one_val] at h; linarith
  have hm_one : lpbFourthOrderMain 1 Φ 0 = (341 / 256 : ℝ) := by
    have h := hM 1; rw [posReal_one_val] at h; linarith
  refine ⟨⟨hr1_one, by rw [heps1]; norm_num, by rw [hr1_one, heps1]; norm_num⟩,
    ⟨hr4_one, by rw [hm_one]; norm_num, hm_one, by rw [hr4_one, hm_one]; norm_num,
      by rw [hr4_one, hm_one]; norm_num⟩, ?_, ?_⟩
  · refine not_exists_bound_mul_pow_ten (c := 1 / 2) (by norm_num) (k := 0) (by omega)
      fun m hm0 hm1 ↦ ?_
    rw [hR4 (mkPosReal m hm0), hM (mkPosReal m hm0), mkPosReal_val]
    have hge : (1 / 2 : ℝ) * m ^ 0 ≤
        (1 + (1 / 8 : ℝ) * m ^ 2 + (3 / 128 : ℝ) * m ^ 4 + (5 / 1024 : ℝ) * m ^ 6 +
          (35 / 32768 : ℝ) * m ^ 8) -
        (1 + (1 / 4 : ℝ) * m ^ 2 + (1 / 16 : ℝ) * m ^ 4 + (1 / 64 : ℝ) * m ^ 6 +
          (1 / 256 : ℝ) * m ^ 8 - 1) := by
      norm_num
      linarith [show m ^ 2 ≤ 1 from pow_le_one₀ hm0.le hm1,
        show m ^ 4 ≤ 1 from pow_le_one₀ hm0.le hm1,
        show m ^ 6 ≤ 1 from pow_le_one₀ hm0.le hm1,
        show m ^ 8 ≤ 1 from pow_le_one₀ hm0.le hm1]
    exact le_trans hge (le_abs_self _)
  · refine not_exists_bound_mul_pow_ten (c := 1 / 8) (by norm_num) (k := 2) (by omega)
      fun m hm0 _ ↦ ?_
    rw [hR4 (mkPosReal m hm0), hM (mkPosReal m hm0), mkPosReal_val]
    have hge : (1 / 8 : ℝ) * m ^ 2 ≤
        -((1 + (1 / 8 : ℝ) * m ^ 2 + (3 / 128 : ℝ) * m ^ 4 + (5 / 1024 : ℝ) * m ^ 6 +
            (35 / 32768 : ℝ) * m ^ 8) -
          (1 + (1 / 4 : ℝ) * m ^ 2 + (1 / 16 : ℝ) * m ^ 4 + (1 / 64 : ℝ) * m ^ 6 +
            (1 / 256 : ℝ) * m ^ 8)) := by
      linarith [pow_nonneg hm0.le 4, pow_nonneg hm0.le 6, pow_nonneg hm0.le 8]
    exact le_trans hge (neg_le_abs _)

end Papers.arxiv_2211_10610
