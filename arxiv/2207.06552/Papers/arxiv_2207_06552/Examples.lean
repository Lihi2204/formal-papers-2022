module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aditya Akula, Ghaith Hiary, "New Formulas
   for the Riemann Zeta Function", arXiv:2207.06552, https://arxiv.org/abs/2207.06552v1. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.LSeries.DirichletEta.Series
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Span.Defs
public import Papers.arxiv_2207_06552.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2207_06552.Convergence
import Papers.arxiv_2207_06552.MatrixSingularity

/-!
# Concrete Examples and Numerical Cases for the Akula--Hiary Zeta Series

This module formalizes the concrete examples from Akula--Hiary (`arXiv:2207.06552`), covering:
1. The `m = 2` Dirichlet eta function (`\eqref{eta}`), which satisfies the series identity on
   `\mathrm{Re}(s) > 0` by odd-even pairing while falling outside the matrix-singularity
   method since `det(A_2) = 1 ≠ 0`.
2. The `m = 6` case (`\eqref{m6example}`), including the explicit two-dimensional kernel basis
   of `B_6`, the divisor coefficient vector `a = [1, -5, 5, -1]`, the analyticity of `Z_6(s)` on
   `\mathrm{Re}(s) > -2`, and non-vanishing on the critical line at `s = 1 / 2` and at `s = 2`.
3. The `m = 24` case (Section 3), including the concrete `8 × 8` matrix `A_24`, its exact row
   reduction via an explicit invertible left multiplier, the `(2, 6)` RREF sign counterexample,
   the kernel vector `a = [56, -407, 792, -517, 77, 0, -1, 0]`, the entry `b_16 = -868`, all
   24 periodic weights, and the series formula on `\mathrm{Re}(s) > -6`.
4. The `m = 60` case (Section 4), including the kernel vector of length 12, all 60 periodic
   weights of `Z_60(s)`, the divisor Dirichlet polynomial, and the series formula on
   `\mathrm{Re}(s) > -10`.

## Main declarations

* `Papers.arxiv_2207_06552.card_divisors_two`, `Papers.arxiv_2207_06552.a2Vec`,
  `Papers.arxiv_2207_06552.akulaHiarySeries_two_eta_eq`,
  `Papers.arxiv_2207_06552.akulaHiarySeries_two_eta_one`, and
  `Papers.arxiv_2207_06552.akulaHiaryMatrix_two_det`: the Dirichlet eta bridge and
  nonsingularity of `A_2`.
* `Papers.arxiv_2207_06552.card_divisors_six`, `Papers.arxiv_2207_06552.b6Basis1`,
  `Papers.arxiv_2207_06552.b6Basis2`, `Papers.arxiv_2207_06552.ker_vanishingMatrix_six_eq`,
  `Papers.arxiv_2207_06552.a6Vec`, `Papers.arxiv_2207_06552.akulaHiarySeries_six_eq`, and
  `Papers.arxiv_2207_06552.divisorDirichletPoly_six_a6Vec_half_ne_zero`: complete `m = 6`
  analysis and critical-line non-vacuity.
* `Papers.arxiv_2207_06552.card_divisors_twentyFour`,
  `Papers.arxiv_2207_06552.akulaHiaryMatrix24`, `Papers.arxiv_2207_06552.rref24Paper`,
  `Papers.arxiv_2207_06552.rref24Exact`, `Papers.arxiv_2207_06552.rref24LeftMultiplier`,
  `Papers.arxiv_2207_06552.rref24LeftMultiplierInv`,
  `Papers.arxiv_2207_06552.rref24LeftMultiplier_mul_akulaHiaryMatrix24`,
  `Papers.arxiv_2207_06552.w24Erratum`,
  `Papers.arxiv_2207_06552.not_exists_isUnit_mul_akulaHiaryMatrix24_eq_rref24Paper`,
  `Papers.arxiv_2207_06552.a24Vec`, and
  `Papers.arxiv_2207_06552.divisorWeightsVec_twentyFour_a24Vec`: Section 3 RREF verification,
  erratum witness, and `Z_24(s)`.
* `Papers.arxiv_2207_06552.card_divisors_sixty`, `Papers.arxiv_2207_06552.a60Vec`,
  `Papers.arxiv_2207_06552.divisorWeightsVec_sixty_a60Vec`, and
  `Papers.arxiv_2207_06552.akulaHiarySeries_sixty_eq`: Section 4 `m = 60` weights and formula.

## Source correspondence

* `\eqref{eta}` (`arXiv:2207.06552`, Sections 1, 2.4, and 4): `a2Vec`,
  `innerBlockSum_two_eta_eq_dirichletEtaPairTerm`, `akulaHiarySeries_two_eta_eq`,
  `riemannZeta_two_eta_eq_div`, `akulaHiarySeries_two_eta_one`, and `akulaHiaryMatrix_two_det`.
* `\eqref{m6example}` (`arXiv:2207.06552`, Sections 2.1, 2.3, and 4): `b6Basis1`, `b6Basis2`,
  `ker_vanishingMatrix_six_eq`, `a6Vec`, `divisorWeightsVec_six_a6Vec`, `akulaHiarySeries_six_eq`,
  and `riemannZeta_six_eq_div`.
* Section 3 (`arXiv:2207.06552`): `akulaHiaryMatrix24`, `rref24Exact`, `rref24LeftMultiplier`,
  `a24Vec`, `b16_twentyFour_eq`, `divisorWeightsVec_twentyFour_a24Vec`, and
  `akulaHiarySeries_twentyFour_eq`.
* Section 4 (`arXiv:2207.06552`): `a60Vec`, `divisorWeightsVec_sixty_a60Vec`, and
  `akulaHiarySeries_sixty_eq`.

## Formalization notes

* Section 3 of `arXiv:2207.06552` displays `+91/4` instead of `-91/4` in the `(2, 6)` entry
  (1-indexed) of the row-reduced echelon form of `A_24`. The exact RREF is `rref24Exact`, and
  `w24Erratum = [-3, -91/4, -47, 67/2, -29/4, 1, 0, 0]^T` witnesses that the displayed matrix
  `rref24Paper` is not row-equivalent to `A_24`.
-/

@[expose] public section

namespace Papers.arxiv_2207_06552

open PaperLib.DirichletEta
open scoped BigOperators Matrix

/-! ### Private list-reduction helpers for concrete finite computations -/

private lemma sum_fin_divisors_eq {M : Type*} [AddCommMonoid M] {m d : ℕ}
    (hcard : (Nat.divisors m).card = d) (f : Fin (Nat.divisors m).card → M) :
    ∑ j : Fin (Nat.divisors m).card, f j = ∑ i : Fin d, f (finCongr hcard.symm i) :=
  (Equiv.sum_comp (finCongr hcard.symm) f).symm

private lemma sum_Icc_one_eq_list_sum {M : Type*} [AddCommMonoid M] (N : ℕ) (f : ℕ → M) :
    ∑ n ∈ Finset.Icc 1 N, f n = ((List.range N).map fun t ↦ f (t + 1)).sum := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos N), ih, List.range_succ, List.map_append,
      List.map_singleton, List.sum_append, List.sum_singleton]

private lemma sum_fin_eq_list_sum {M : Type*} [AddCommMonoid M] (d : ℕ) (f : Fin d → M) :
    ∑ i : Fin d, f i = ((List.finRange d).map f).sum := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.sum_univ_succ, ih (fun i ↦ f i.succ), List.finRange_succ, List.map_cons,
      List.sum_cons, List.map_map]
    rfl

private lemma forall_fin_of_list_all {d : ℕ} (p : Fin d → Bool)
    (h : (List.finRange d).all p = true) (i : Fin d) : p i = true :=
  List.all_eq_true.mp h i (List.mem_finRange i)

private lemma akulaHiaryMatrix_int_entry_eq {m d : ℕ} (hcard : (Nat.divisors m).card = d)
    (dVec : Fin d → ℕ)
    (hd : ∀ j : Fin d, divisorAt m (finCongr hcard.symm j) = dVec j) (i j : Fin d) :
    akulaHiaryMatrix ℤ m (finCongr hcard.symm i) (finCongr hcard.symm j) =
      ((List.range (m / dVec j)).map fun t ↦ ((dVec j * (t + 1) : ℕ) : ℤ) ^ i.1).sum := by
  rw [akulaHiaryMatrix_apply, hd j]
  simpa using sum_Icc_one_eq_list_sum (m / dVec j) (fun n ↦ ((dVec j * n : ℕ) : ℤ) ^ i.1)

private lemma divisorWeightsVec_int_entry_eq {m d : ℕ} (hcard : (Nat.divisors m).card = d)
    (dVec : Fin d → ℕ)
    (hd : ∀ j : Fin d, divisorAt m (finCongr hcard.symm j) = dVec j)
    (a : Fin (Nat.divisors m).card → ℤ) (v : Fin d → ℤ)
    (ha : ∀ i : Fin d, a (finCongr hcard.symm i) = v i) (k : Fin m) :
    divisorWeightsVec m a k =
      ((List.finRange d).map fun i ↦ if dVec i ∣ k.1 + 1 then v i else 0).sum := by
  rw [divisorWeightsVec_apply, divisorSumWeights_def, sum_fin_divisors_eq hcard,
    sum_fin_eq_list_sum]
  congr 1
  refine List.map_congr_left fun i _ ↦ ?_
  rw [hd i, ha i]

private lemma map_mulVec_ringHom {m n R S : Type*} [Fintype n] [Semiring R] [Semiring S]
    (f : R →+* S) (M : Matrix m n R) (v : n → R) :
    M.map f *ᵥ (f ∘ v) = f ∘ (M *ᵥ v) := by
  ext i
  simp [Matrix.mulVec, dotProduct, map_sum, map_mul]

/-! ### Example 1: `m = 2` (Dirichlet eta bridge, `\eqref{eta}`) -/

/-- The integer `m = 2` has `2` positive divisors. -/
theorem card_divisors_two : (Nat.divisors 2).card = 2 := by
  decide

/-- Enumeration of the positive divisors `[1, 2]` of `2`. -/
theorem divisorAt_two_eq (j : Fin (Nat.divisors 2).card) :
    divisorAt 2 j = ([1, 2] : List ℕ)[j.1]'(j.2.trans_eq card_divisors_two) :=
  divisorAt_eq_of_sorted_toFinset (by decide) (by decide) card_divisors_two j

/-- The divisor coefficient vector `[1, -2]` for the Dirichlet eta formula at `m = 2`. -/
def a2Vec : Fin (Nat.divisors 2).card → ℂ :=
  fun j ↦ if j.1 = 0 then 1 else -2

/-- Definitional unfolding of `a2Vec`. -/
theorem a2Vec_def : a2Vec = fun j : Fin (Nat.divisors 2).card ↦ if j.1 = 0 then 1 else -2 :=
  rfl

private lemma a2Vec_finCongr (j : Fin 2) :
    a2Vec (finCongr card_divisors_two.symm j) = ![(1 : ℂ), -2] j := by
  fin_cases j <;> simp [a2Vec_def]

private lemma divisorAt_two_vec (j : Fin 2) :
    divisorAt 2 (finCongr card_divisors_two.symm j) = ![1, 2] j := by
  rw [divisorAt_two_eq]
  fin_cases j <;> rfl

/-- Evaluation of the divisor Dirichlet polynomial for `m = 2` and `a2Vec`. -/
theorem divisorDirichletPoly_two_eta (s : ℂ) :
    divisorDirichletPoly 2 a2Vec s = 1 - 2 / (2 : ℂ) ^ s := by
  rw [divisorDirichletPoly_def, sum_fin_divisors_eq card_divisors_two]
  simp_rw [a2Vec_finCongr, divisorAt_two_vec, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_one, Nat.cast_ofNat,
    Complex.one_cpow, div_one]
  ring

/-- The periodic weights `divisorWeightsVec 2 a2Vec` equal `[1, -1]`. -/
theorem divisorWeightsVec_two_eta : divisorWeightsVec 2 a2Vec = ![1, -1] := by
  ext k
  rw [divisorWeightsVec_apply, divisorSumWeights_def, sum_fin_divisors_eq card_divisors_two]
  simp_rw [a2Vec_finCongr, divisorAt_two_vec, Fin.sum_univ_two]
  fin_cases k <;> norm_num

/-- Each inner block sum of `Z_2(s)` with weights `[1, -1]` equals `dirichletEtaPairTerm s n`. -/
theorem innerBlockSum_two_eta_eq_dirichletEtaPairTerm (s : ℂ) (n : ℕ) :
    innerBlockSum 2 (divisorWeightsVec 2 a2Vec) s n = dirichletEtaPairTerm s n := by
  rw [innerBlockSum_def, divisorWeightsVec_two_eta, Fin.sum_univ_two, dirichletEtaPairTerm_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero, Fin.val_one]
  have h1 : ((2 * n + (0 + 1) : ℕ) : ℂ) = (2 * (n : ℂ) + 1) := by push_cast; ring
  have h2 : ((2 * n + (1 + 1) : ℕ) : ℂ) = (2 * (n : ℂ) + 2) := by push_cast; ring
  rw [h1, h2]
  ring

/-- The paired Dirichlet eta block series converges for `0 < s.re`. -/
theorem summable_innerBlockSum_two_eta {s : ℂ} (hs : 0 < s.re) :
    Summable (fun n : ℕ ↦ innerBlockSum 2 (divisorWeightsVec 2 a2Vec) s n) := by
  simp_rw [innerBlockSum_two_eta_eq_dirichletEtaPairTerm]
  exact summable_dirichletEtaPairTerm hs

private lemma one_sub_two_div_two_cpow (s : ℂ) :
    1 - 2 / (2 : ℂ) ^ s = 1 - (2 : ℂ) ^ (1 - s) := by
  have hpow : (2 : ℂ) ^ (1 - s) = 2 / (2 : ℂ) ^ s := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ two_ne_zero, Complex.cpow_one, Complex.cpow_neg,
      div_eq_mul_inv]
  rw [hpow]

/-- The Dirichlet eta series identity `ζ(s) * (1 - 2 / 2^s) = Z_2(s)` for `0 < s.re` and
`s ≠ 1`. -/
theorem akulaHiarySeries_two_eta_eq {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s * (1 - 2 / (2 : ℂ) ^ s) = akulaHiarySeries 2 (divisorWeightsVec 2 a2Vec) s := by
  rw [akulaHiarySeries_def]
  simp_rw [innerBlockSum_two_eta_eq_dirichletEtaPairTerm]
  rw [tsum_dirichletEtaPairTerm_eq_one_sub_two_cpow_mul_riemannZeta hs hs1,
    one_sub_two_div_two_cpow, mul_comm]

/-- Division formula for `ζ(s)` via the `m = 2` Dirichlet eta series when `0 < s.re` and
`1 - 2 / 2^s ≠ 0`. -/
theorem riemannZeta_two_eta_eq_div {s : ℂ} (hs : 0 < s.re)
    (hden : 1 - 2 / (2 : ℂ) ^ s ≠ 0) :
    riemannZeta s =
      akulaHiarySeries 2 (divisorWeightsVec 2 a2Vec) s / (1 - 2 / (2 : ℂ) ^ s) := by
  have hs1 : s ≠ 1 := by
    rintro rfl
    simp at hden
  exact eq_div_of_mul_eq hden (akulaHiarySeries_two_eta_eq hs hs1)

/-- At `s = 1`, the paired `m = 2` series equals `Real.log 2`. -/
theorem akulaHiarySeries_two_eta_one :
    akulaHiarySeries 2 (divisorWeightsVec 2 a2Vec) 1 = Real.log 2 := by
  rw [akulaHiarySeries_def]
  simp_rw [innerBlockSum_two_eta_eq_dirichletEtaPairTerm]
  exact tsum_dirichletEtaPairTerm_one

/-- The `2 × 2` Akula--Hiary matrix for `m = 2` has determinant `1`. -/
theorem akulaHiaryMatrix_two_det : (akulaHiaryMatrix ℚ 2).det = 1 := by
  rw [akulaHiaryMatrix_prime_det ℚ Nat.prime_two]
  norm_num

/-- The `2 × 2` Akula--Hiary matrix for `m = 2` is nonsingular. -/
theorem akulaHiaryMatrix_two_det_ne_zero : (akulaHiaryMatrix ℚ 2).det ≠ 0 := by
  rw [akulaHiaryMatrix_two_det]
  exact one_ne_zero

/-- The coefficient vector `a2Vec` is not in the kernel of `akulaHiaryMatrix ℂ 2`, showing that
the Dirichlet eta formula falls outside the matrix-singularity method. -/
theorem akulaHiaryMatrix_two_mulVec_a2Vec_ne_zero :
    akulaHiaryMatrix ℂ 2 *ᵥ a2Vec ≠ 0 := by
  intro hzero
  have h1 : 1 < (Nat.divisors 2).card := by rw [card_divisors_two]; norm_num
  have hrow := congrFun hzero ⟨1, h1⟩
  rw [Pi.zero_apply, Matrix.mulVec, dotProduct, sum_fin_divisors_eq card_divisors_two] at hrow
  simp_rw [akulaHiaryMatrix_apply, a2Vec_finCongr, divisorAt_two_vec, Fin.sum_univ_two] at hrow
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hrow
  change (∑ n ∈ Finset.Icc 1 (2 / 1), ((1 * n : ℕ) : ℂ) ^ 1) * 1 +
      (∑ n ∈ Finset.Icc 1 (2 / 2), ((2 * n : ℕ) : ℂ) ^ 1) * (-2) = 0 at hrow
  rw [show Finset.Icc 1 (2 / 1) = {1, 2} by decide,
    show Finset.Icc 1 (2 / 2) = {1} by decide] at hrow
  simp at hrow
  norm_num at hrow

/-! ### Example 2: `m = 6` (`\eqref{m6example}`, `ker B_6` basis, and critical-line non-vacuity) -/

/-- The integer `m = 6` has `4` positive divisors. -/
theorem card_divisors_six : (Nat.divisors 6).card = 4 := by
  decide

/-- Enumeration of the positive divisors `[1, 2, 3, 6]` of `6`. -/
theorem divisorAt_six_eq (j : Fin (Nat.divisors 6).card) :
    divisorAt 6 j = ([1, 2, 3, 6] : List ℕ)[j.1]'(j.2.trans_eq card_divisors_six) :=
  divisorAt_eq_of_sorted_toFinset (by decide) (by decide) card_divisors_six j

/-- First basis vector `[4, -15, 20, -10, 0, 1]` of the right kernel of `vanishingMatrix ℚ 6`. -/
def b6Basis1 : Fin 6 → ℚ :=
  ![4, -15, 20, -10, 0, 1]

/-- Definitional unfolding of `b6Basis1`. -/
theorem b6Basis1_def : b6Basis1 = ![4, -15, 20, -10, 0, 1] :=
  rfl

/-- Second basis vector `[1, -4, 6, -4, 1, 0]` of the right kernel of `vanishingMatrix ℚ 6`. -/
def b6Basis2 : Fin 6 → ℚ :=
  ![1, -4, 6, -4, 1, 0]

/-- Definitional unfolding of `b6Basis2`. -/
theorem b6Basis2_def : b6Basis2 = ![1, -4, 6, -4, 1, 0] :=
  rfl

/-- `b6Basis1` lies in the right kernel of `vanishingMatrix ℚ 6`. -/
theorem vanishingMatrix_six_mulVec_b6Basis1 : vanishingMatrix ℚ 6 *ᵥ b6Basis1 = 0 := by
  ext i
  rw [vanishingMatrix_mulVec, Pi.zero_apply]
  fin_cases i <;> simp [b6Basis1_def, Fin.sum_univ_six] <;> norm_num

/-- `b6Basis2` lies in the right kernel of `vanishingMatrix ℚ 6`. -/
theorem vanishingMatrix_six_mulVec_b6Basis2 : vanishingMatrix ℚ 6 *ᵥ b6Basis2 = 0 := by
  ext i
  rw [vanishingMatrix_mulVec, Pi.zero_apply]
  fin_cases i <;> simp [b6Basis2_def, Fin.sum_univ_six] <;> norm_num

/-- The two kernel vectors `b6Basis1` and `b6Basis2` are linearly independent over `ℚ`. -/
theorem linearIndependent_b6Basis : LinearIndependent ℚ ![b6Basis1, b6Basis2] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h4 := congrFun hc 4
  have h5 := congrFun hc 5
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at h4 h5
  have h14 : b6Basis1 4 = 0 := by decide
  have h15 : b6Basis1 5 = 1 := by decide
  have h24 : b6Basis2 4 = 1 := by decide
  have h25 : b6Basis2 5 = 0 := by decide
  change c 0 * b6Basis1 4 + c 1 * b6Basis2 4 = 0 at h4
  change c 0 * b6Basis1 5 + c 1 * b6Basis2 5 = 0 at h5
  rw [h14, h24] at h4
  rw [h15, h25] at h5
  norm_num at h4 h5
  fin_cases i <;> assumption

/-- Explicit kernel characterization for `vanishingMatrix ℚ 6`: every solution to `B_6 *ᵥ b = 0`
is `(b 5) • b6Basis1 + (b 4) • b6Basis2`. -/
theorem ker_vanishingMatrix_six_eq :
    ∀ b : Fin 6 → ℚ, vanishingMatrix ℚ 6 *ᵥ b = 0 →
      b = (b 5) • b6Basis1 + (b 4) • b6Basis2 := by
  intro b hb
  let v : Fin 6 → ℚ := b - (b 5) • b6Basis1 - (b 4) • b6Basis2
  have hv_mul : vanishingMatrix ℚ 6 *ᵥ v = 0 := by
    simp only [v, Matrix.mulVec_sub, Matrix.mulVec_smul, hb, vanishingMatrix_six_mulVec_b6Basis1,
      vanishingMatrix_six_mulVec_b6Basis2, smul_zero, sub_zero]
  have h14 : b6Basis1 4 = 0 := by decide
  have h15 : b6Basis1 5 = 1 := by decide
  have h24 : b6Basis2 4 = 1 := by decide
  have h25 : b6Basis2 5 = 0 := by decide
  have hv4 : v 4 = 0 := by
    change b 4 - b 5 * b6Basis1 4 - b 4 * b6Basis2 4 = 0
    rw [h14, h24]
    ring
  have hv5 : v 5 = 0 := by
    change b 5 - b 5 * b6Basis1 5 - b 4 * b6Basis2 5 = 0
    rw [h15, h25]
    ring
  have hr0 := congrFun hv_mul ⟨0, by rw [card_divisors_six]; norm_num⟩
  have hr1 := congrFun hv_mul ⟨1, by rw [card_divisors_six]; norm_num⟩
  have hr2 := congrFun hv_mul ⟨2, by rw [card_divisors_six]; norm_num⟩
  have hr3 := congrFun hv_mul ⟨3, by rw [card_divisors_six]; norm_num⟩
  simp only [vanishingMatrix_mulVec, Fin.sum_univ_six, Pi.zero_apply, hv4, hv5] at hr0 hr1 hr2 hr3
  norm_num at hr0 hr1 hr2 hr3
  have hv0 : v 0 = 0 := by linarith
  have hv1 : v 1 = 0 := by linarith
  have hv2 : v 2 = 0 := by linarith
  have hv3 : v 3 = 0 := by linarith
  ext k
  have hvk : v k = 0 := by
    fin_cases k <;> assumption
  simp only [v, Pi.sub_apply, Pi.smul_apply, Pi.add_apply] at hvk ⊢
  linarith

/-- The kernel of `Matrix.mulVecLin (vanishingMatrix ℚ 6)` equals `Submodule.span ℚ
{b6Basis1, b6Basis2}`. -/
theorem ker_mulVecLin_vanishingMatrix_six_eq :
    LinearMap.ker (Matrix.mulVecLin (vanishingMatrix ℚ 6)) =
      Submodule.span ℚ {b6Basis1, b6Basis2} := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · intro b hb
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hb
    rw [ker_vanishingMatrix_six_eq b hb]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
  · intro b hb
    rcases hb with rfl | rfl
    · exact vanishingMatrix_six_mulVec_b6Basis1
    · exact vanishingMatrix_six_mulVec_b6Basis2

/-- The divisor coefficient vector `[1, -5, 5, -1]` for `m = 6`. -/
def a6Vec : Fin (Nat.divisors 6).card → ℂ :=
  fun j ↦ if j.1 = 0 then 1 else if j.1 = 1 then -5 else if j.1 = 2 then 5 else -1

/-- Definitional unfolding of `a6Vec`. -/
theorem a6Vec_def :
    a6Vec = fun j : Fin (Nat.divisors 6).card ↦
      if j.1 = 0 then 1 else if j.1 = 1 then -5 else if j.1 = 2 then 5 else -1 :=
  rfl

/-- `a6Vec` is nonzero. -/
theorem a6Vec_ne_zero : a6Vec ≠ 0 := by
  intro h
  have h0 := congrFun h ⟨0, by rw [card_divisors_six]; norm_num⟩
  simp [a6Vec_def] at h0

private lemma a6Vec_finCongr (j : Fin 4) :
    a6Vec (finCongr card_divisors_six.symm j) = ![(1 : ℂ), -5, 5, -1] j := by
  fin_cases j <;> simp [a6Vec_def]

private lemma divisorAt_six_vec (j : Fin 4) :
    divisorAt 6 (finCongr card_divisors_six.symm j) = ![1, 2, 3, 6] j := by
  rw [divisorAt_six_eq]
  fin_cases j <;> rfl

/-- The periodic weights induced by `a6Vec` equal `[1, -4, 6, -4, 1, 0]`. -/
theorem divisorWeightsVec_six_a6Vec : divisorWeightsVec 6 a6Vec = ![1, -4, 6, -4, 1, 0] := by
  ext k
  rw [divisorWeightsVec_apply, divisorSumWeights_def, sum_fin_divisors_eq card_divisors_six]
  simp_rw [a6Vec_finCongr, divisorAt_six_vec, Fin.sum_univ_four]
  fin_cases k <;> norm_num

/-- The periodic weight vector `divisorWeightsVec 6 a6Vec` is nonzero. -/
theorem divisorWeightsVec_six_a6Vec_ne_zero : divisorWeightsVec 6 a6Vec ≠ 0 :=
  divisorWeightsVec_ne_zero (by norm_num) a6Vec_ne_zero

/-- `a6Vec` lies in the right kernel of `akulaHiaryMatrix ℂ 6`. -/
theorem akulaHiaryMatrix_six_mulVec_a6Vec : akulaHiaryMatrix ℂ 6 *ᵥ a6Vec = 0 := by
  rw [← vanishingMatrix_mulVec_divisorWeightsVec, divisorWeightsVec_six_a6Vec]
  let b6Int : Fin 6 → ℤ := ![1, -4, 6, -4, 1, 0]
  have hb_eq : (Int.castRingHom ℂ) ∘ b6Int = ![1, -4, 6, -4, 1, 0] := by
    ext k
    fin_cases k <;> norm_num [b6Int]
  have hvan : vanishingMatrix ℤ 6 *ᵥ b6Int = 0 := by
    ext i
    rw [vanishingMatrix_mulVec, Pi.zero_apply]
    fin_cases i <;> simp [b6Int, Fin.sum_univ_six]
  rw [← hb_eq, ← vanishingMatrix_map (Int.castRingHom ℂ) 6, map_mulVec_ringHom, hvan]
  ext i
  simp

/-- Closed-form evaluation of `divisorDirichletPoly 6 a6Vec s`. -/
theorem divisorDirichletPoly_six_a6Vec (s : ℂ) :
    divisorDirichletPoly 6 a6Vec s =
      1 - 5 / (2 : ℂ) ^ s + 5 / (3 : ℂ) ^ s - 1 / (6 : ℂ) ^ s := by
  rw [divisorDirichletPoly_def, sum_fin_divisors_eq card_divisors_six]
  simp_rw [a6Vec_finCongr, divisorAt_six_vec, Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Nat.cast_one, Nat.cast_ofNat, Complex.one_cpow, div_one]
  ring

/-- `akulaHiarySeries 6 (divisorWeightsVec 6 a6Vec)` is analytic on `{s : ℂ | -2 < s.re}`. -/
theorem analyticOnNhd_akulaHiarySeries_six :
    AnalyticOnNhd ℂ (akulaHiarySeries 6 (divisorWeightsVec 6 a6Vec)) {s : ℂ | -2 < s.re} := by
  have hb :=
    vanishesLowMoments_divisorWeightsVec_of_mulVec_eq_zero akulaHiaryMatrix_six_mulVec_a6Vec
  have han := analyticOnNhd_akulaHiarySeries (by norm_num : 1 ≤ 6) hb
  have hset : {s : ℂ | 2 - ((Nat.divisors 6).card : ℝ) < s.re} = {s : ℂ | -2 < s.re} := by
    rw [card_divisors_six]
    norm_num
  rwa [hset] at han

/-- Analytic continuation identity `ζ(s) * (1 - 5/2^s + 5/3^s - 1/6^s) = Z_6(s)` on
`{s : ℂ | -2 < s.re} \ {1}`. -/
theorem akulaHiarySeries_six_eq {s : ℂ} (hs : -2 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s * (1 - 5 / (2 : ℂ) ^ s + 5 / (3 : ℂ) ^ s - 1 / (6 : ℂ) ^ s) =
      akulaHiarySeries 6 (divisorWeightsVec 6 a6Vec) s := by
  have hs' : 2 - ((Nat.divisors 6).card : ℝ) < s.re := by
    rw [card_divisors_six]
    norm_num
    linarith
  rw [← divisorDirichletPoly_six_a6Vec s]
  exact akulaHiarySeries_eq_riemannZeta_mul_divisorDirichletPoly (by norm_num)
    akulaHiaryMatrix_six_mulVec_a6Vec hs' hs1

/-- Division formula for `ζ(s)` using `m = 6` on `-2 < s.re` away from denominator zeros. -/
theorem riemannZeta_six_eq_div {s : ℂ} (hs : -2 < s.re)
    (hden : 1 - 5 / (2 : ℂ) ^ s + 5 / (3 : ℂ) ^ s - 1 / (6 : ℂ) ^ s ≠ 0) :
    riemannZeta s =
      akulaHiarySeries 6 (divisorWeightsVec 6 a6Vec) s /
        (1 - 5 / (2 : ℂ) ^ s + 5 / (3 : ℂ) ^ s - 1 / (6 : ℂ) ^ s) := by
  have hs1 : s ≠ 1 := by
    rintro rfl
    norm_num at hden
  exact eq_div_of_mul_eq hden (akulaHiarySeries_six_eq hs hs1)

/-- At `s = 2`, `divisorDirichletPoly 6 a6Vec 2 = 5 / 18`. -/
theorem divisorDirichletPoly_six_a6Vec_two : divisorDirichletPoly 6 a6Vec 2 = 5 / 18 := by
  rw [divisorDirichletPoly_six_a6Vec]
  norm_num

/-- At `s = 2`, `divisorDirichletPoly 6 a6Vec 2 ≠ 0`. -/
theorem divisorDirichletPoly_six_a6Vec_two_ne_zero : divisorDirichletPoly 6 a6Vec 2 ≠ 0 := by
  rw [divisorDirichletPoly_six_a6Vec_two]
  norm_num

private lemma ofNat_cpow_half (n : ℕ) :
    ((n : ℂ) ^ (1 / 2 : ℂ)) = (Real.sqrt n : ℂ) := by
  rw [← Complex.ofReal_natCast, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_cpow (Nat.cast_nonneg n), Real.sqrt_eq_rpow]

/-- On the critical line at `s = 1 / 2`, `divisorDirichletPoly 6 a6Vec (1 / 2)` is nonzero. -/
theorem divisorDirichletPoly_six_a6Vec_half_ne_zero :
    divisorDirichletPoly 6 a6Vec (1 / 2 : ℂ) ≠ 0 := by
  rw [divisorDirichletPoly_six_a6Vec]
  have h2 : (2 : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt 2 : ℂ) := ofNat_cpow_half 2
  have h3 : (3 : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt 3 : ℂ) := ofNat_cpow_half 3
  have h6 : (6 : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt 6 : ℂ) := ofNat_cpow_half 6
  rw [h2, h3, h6]
  have hr : (1 : ℝ) - 5 / Real.sqrt 2 + 5 / Real.sqrt 3 - 1 / Real.sqrt 6 ≠ 0 := by
    have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hs6_pos : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
    have hs6_eq : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
      rw [← Real.sqrt_mul (by norm_num)]
      norm_num
    have hs12_eq : Real.sqrt 6 * Real.sqrt 2 = 2 * Real.sqrt 3 := by
      rw [hs6_eq, mul_comm (Real.sqrt 2), mul_assoc, Real.mul_self_sqrt (by norm_num), mul_comm]
    have hs3_lt : Real.sqrt 3 < 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hsq_lt : (Real.sqrt 6 + 5 * Real.sqrt 2) ^ 2 < (5 * Real.sqrt 3 + 1) ^ 2 := by
      have h6' : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
      have h2' : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have h3' : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      nlinarith
    have hnum_lt : Real.sqrt 6 + 5 * Real.sqrt 2 < 5 * Real.sqrt 3 + 1 := by
      nlinarith
    have hnum_ne : Real.sqrt 6 - 5 * Real.sqrt 3 + 5 * Real.sqrt 2 - 1 ≠ 0 := by linarith
    have hid :
        1 - 5 / Real.sqrt 2 + 5 / Real.sqrt 3 - 1 / Real.sqrt 6 =
          (Real.sqrt 6 - 5 * Real.sqrt 3 + 5 * Real.sqrt 2 - 1) / Real.sqrt 6 := by
      rw [hs6_eq]
      field_simp [hs2_pos.ne', hs3_pos.ne']
    rw [hid]
    exact div_ne_zero hnum_ne hs6_pos.ne'
  intro hc
  apply hr
  have hcast :
      (((1 : ℝ) - 5 / Real.sqrt 2 + 5 / Real.sqrt 3 - 1 / Real.sqrt 6 : ℝ) : ℂ) = 0 := by
    simpa using hc
  exact Complex.ofReal_eq_zero.mp hcast

/-- Critical-line identity `ζ(1 / 2) = Z_6(1 / 2) / P_6(1 / 2)`. -/
theorem riemannZeta_six_half_eq_div :
    riemannZeta (1 / 2) =
      akulaHiarySeries 6 (divisorWeightsVec 6 a6Vec) (1 / 2) /
        divisorDirichletPoly 6 a6Vec (1 / 2) := by
  rw [divisorDirichletPoly_six_a6Vec]
  refine riemannZeta_six_eq_div (by norm_num) ?_
  rw [← divisorDirichletPoly_six_a6Vec]
  exact divisorDirichletPoly_six_a6Vec_half_ne_zero

/-- Exact pole-cancellation value `Z_6(1) = (8 / 3) * log 2 - (3 / 2) * log 3`. -/
theorem akulaHiarySeries_six_one_eq :
    akulaHiarySeries 6 (divisorWeightsVec 6 a6Vec) 1 =
      (8 / 3 : ℂ) * Real.log 2 - (3 / 2 : ℂ) * Real.log 3 := by
  have hd : 2 ≤ (Nat.divisors 6).card := by
    rw [card_divisors_six]
    norm_num
  rw [akulaHiarySeries_one_eq (by norm_num) hd akulaHiaryMatrix_six_mulVec_a6Vec,
    sum_fin_divisors_eq card_divisors_six]
  simp_rw [a6Vec_finCongr, divisorAt_six_vec, Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Nat.cast_one, Nat.cast_ofNat, Real.log_one]
  have hlog6 : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  rw [hlog6]
  push_cast
  ring

/-- At `s = 1`, `Z_6(1) = (8 / 3) * log 2 - (3 / 2) * log 3` is nonzero. -/
theorem akulaHiarySeries_six_one_ne_zero :
    akulaHiarySeries 6 (divisorWeightsVec 6 a6Vec) 1 ≠ 0 := by
  rw [akulaHiarySeries_six_one_eq]
  have hlt : Real.log ((3 : ℝ) ^ 9) < Real.log ((2 : ℝ) ^ 16) :=
    Real.log_lt_log (by positivity) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at hlt
  have hreal : (8 / 3 : ℝ) * Real.log 2 - (3 / 2 : ℝ) * Real.log 3 ≠ 0 := by
    push_cast at hlt
    linarith
  intro hc
  apply hreal
  have hcast :
      (((8 / 3 : ℝ) * Real.log 2 - (3 / 2 : ℝ) * Real.log 3 : ℝ) : ℂ) = 0 := by
    simpa using hc
  exact Complex.ofReal_eq_zero.mp hcast

/-- Critical-line truncation-error scaling exponent `1 / (d(6) - 1 / 2) = 2 / 7` from
Section 4.1. -/
theorem scalingExponent_six : 1 / (((Nat.divisors 6).card : ℝ) - 1 / 2) = 2 / 7 := by
  rw [card_divisors_six]
  norm_num

/-! ### Example 3: `m = 24` (Section 3, RREF verification, `(2, 6)` erratum, and `Z_{24}`) -/

/-- The integer `m = 24` has `8` positive divisors. -/
theorem card_divisors_twentyFour : (Nat.divisors 24).card = 8 := by
  decide

/-- Enumeration of the positive divisors `[1, 2, 3, 4, 6, 8, 12, 24]` of `24`. -/
theorem divisorAt_twentyFour_eq (j : Fin (Nat.divisors 24).card) :
    divisorAt 24 j =
      ([1, 2, 3, 4, 6, 8, 12, 24] : List ℕ)[j.1]'(j.2.trans_eq card_divisors_twentyFour) :=
  divisorAt_eq_of_sorted_toFinset (by decide) (by decide) card_divisors_twentyFour j

private lemma divisorAt_twentyFour_vec (j : Fin 8) :
    divisorAt 24 (finCongr card_divisors_twentyFour.symm j) =
      (![1, 2, 3, 4, 6, 8, 12, 24] : Fin 8 → ℕ) j := by
  rw [divisorAt_twentyFour_eq]
  fin_cases j <;> rfl

private def a24IntMat : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of
    ![![24, 12, 8, 6, 4, 3, 2, 1],
      ![300, 156, 108, 84, 60, 48, 36, 24],
      ![4900, 2600, 1836, 1456, 1080, 896, 720, 576],
      ![90000, 48672, 34992, 28224, 21600, 18432, 15552, 13824],
      ![1763020, 971360, 710532, 582400, 458784, 401408, 352512, 331776],
      ![35970000, 20182656, 15011568, 12493824, 10108800, 9043968, 8211456, 7962624],
      ![754740700, 431100800, 325836756, 275132416, 228147840, 208142336,
        194088960, 191102976],
      ![16164030000, 9395123712, 7211536272, 6172852224, 5234803200, 4857004032,
        4622303232, 4586471424]]

/-- Explicit `8 × 8` rational Akula--Hiary matrix for `m = 24`. -/
def akulaHiaryMatrix24 : Matrix (Fin 8) (Fin 8) ℚ :=
  Matrix.of
    ![![24, 12, 8, 6, 4, 3, 2, 1],
      ![300, 156, 108, 84, 60, 48, 36, 24],
      ![4900, 2600, 1836, 1456, 1080, 896, 720, 576],
      ![90000, 48672, 34992, 28224, 21600, 18432, 15552, 13824],
      ![1763020, 971360, 710532, 582400, 458784, 401408, 352512, 331776],
      ![35970000, 20182656, 15011568, 12493824, 10108800, 9043968, 8211456, 7962624],
      ![754740700, 431100800, 325836756, 275132416, 228147840, 208142336,
        194088960, 191102976],
      ![16164030000, 9395123712, 7211536272, 6172852224, 5234803200, 4857004032,
        4622303232, 4586471424]]

private lemma akulaHiaryMatrix_twentyFour_submatrix_int :
    (akulaHiaryMatrix ℤ 24).submatrix (finCongr card_divisors_twentyFour.symm)
        (finCongr card_divisors_twentyFour.symm) = a24IntMat := by
  ext i j
  rw [Matrix.submatrix_apply, akulaHiaryMatrix_int_entry_eq card_divisors_twentyFour
    ![1, 2, 3, 4, 6, 8, 12, 24] divisorAt_twentyFour_vec i j]
  have hAll : ((List.finRange 8).all fun a ↦ (List.finRange 8).all fun b ↦
      decide (((List.range (24 / (![1, 2, 3, 4, 6, 8, 12, 24] : Fin 8 → ℕ) b)).map
        fun t ↦ (((![1, 2, 3, 4, 6, 8, 12, 24] : Fin 8 → ℕ) b * (t + 1) : ℕ) : ℤ) ^ a.1).sum =
        a24IntMat a b)) = true := by
    decide
  exact of_decide_eq_true (forall_fin_of_list_all _ (forall_fin_of_list_all _ hAll i) j)

/-- Explicit `8 × 8` rational matrix identification for `akulaHiaryMatrix ℚ 24`. -/
theorem akulaHiaryMatrix_twentyFour_submatrix_eq :
    (akulaHiaryMatrix ℚ 24).submatrix (finCongr card_divisors_twentyFour.symm)
        (finCongr card_divisors_twentyFour.symm) = akulaHiaryMatrix24 := by
  have hrat : a24IntMat.map (Int.castRingHom ℚ) = akulaHiaryMatrix24 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [a24IntMat, akulaHiaryMatrix24]
  rw [← akulaHiaryMatrix_map (Int.castRingHom ℚ) 24, Matrix.submatrix_map,
    akulaHiaryMatrix_twentyFour_submatrix_int, hrat]

/-- Explicit values of row `0` of `akulaHiaryMatrix ℚ 24`. -/
theorem akulaHiaryMatrix_twentyFour_row_zero :
    (fun j : Fin 8 ↦ akulaHiaryMatrix ℚ 24 (finCongr card_divisors_twentyFour.symm 0)
        (finCongr card_divisors_twentyFour.symm j)) =
      ![24, 12, 8, 6, 4, 3, 2, 1] := by
  ext j
  have h := congrFun (congrFun akulaHiaryMatrix_twentyFour_submatrix_eq 0) j
  rw [Matrix.submatrix_apply] at h
  rw [h]
  fin_cases j <;> norm_num [akulaHiaryMatrix24]

/-- Explicit values of row `1` of `akulaHiaryMatrix ℚ 24`. -/
theorem akulaHiaryMatrix_twentyFour_row_one :
    (fun j : Fin 8 ↦ akulaHiaryMatrix ℚ 24 (finCongr card_divisors_twentyFour.symm 1)
        (finCongr card_divisors_twentyFour.symm j)) =
      ![300, 156, 108, 84, 60, 48, 36, 24] := by
  ext j
  have h := congrFun (congrFun akulaHiaryMatrix_twentyFour_submatrix_eq 1) j
  rw [Matrix.submatrix_apply] at h
  rw [h]
  fin_cases j <;> norm_num [akulaHiaryMatrix24]

/-- Explicit values of row `2` of `akulaHiaryMatrix ℚ 24`. -/
theorem akulaHiaryMatrix_twentyFour_row_two :
    (fun j : Fin 8 ↦ akulaHiaryMatrix ℚ 24 (finCongr card_divisors_twentyFour.symm 2)
        (finCongr card_divisors_twentyFour.symm j)) =
      ![4900, 2600, 1836, 1456, 1080, 896, 720, 576] := by
  ext j
  have h := congrFun (congrFun akulaHiaryMatrix_twentyFour_submatrix_eq 2) j
  rw [Matrix.submatrix_apply] at h
  rw [h]
  fin_cases j <;> norm_num [akulaHiaryMatrix24]

/-- The `8 × 8` RREF matrix displayed in Section 3 of the paper, with `+91 / 4` at `(1, 5)`. -/
def rref24Paper : Matrix (Fin 8) (Fin 8) ℚ :=
  Matrix.of
    ![![1, 0, 0, 0, 0, 3, 56, 2761],
      ![0, 1, 0, 0, 0, 91 / 4, -407, -78085 / 4],
      ![0, 0, 1, 0, 0, 47, 792, 36685],
      ![0, 0, 0, 1, 0, -67 / 2, -517, -45793 / 2],
      ![0, 0, 0, 0, 1, 29 / 4, 77, 11891 / 4],
      ![0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0]]

/-- The exact `8 × 8` RREF matrix of `akulaHiaryMatrix ℚ 24`, with `-91 / 4` at `(1, 5)`. -/
def rref24Exact : Matrix (Fin 8) (Fin 8) ℚ :=
  Matrix.of
    ![![1, 0, 0, 0, 0, 3, 56, 2761],
      ![0, 1, 0, 0, 0, -91 / 4, -407, -78085 / 4],
      ![0, 0, 1, 0, 0, 47, 792, 36685],
      ![0, 0, 0, 1, 0, -67 / 2, -517, -45793 / 2],
      ![0, 0, 0, 0, 1, 29 / 4, 77, 11891 / 4],
      ![0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0]]

/-- Explicit invertible left multiplier reducing `akulaHiaryMatrix ℚ 24` to `rref24Exact`. -/
def rref24LeftMultiplier : Matrix (Fin 8) (Fin 8) ℚ :=
  Matrix.of
    ![![2769, -16068, 564871 / 360, 0, -565 / 288, 0, 1 / 1440, 0],
      ![-78225 / 4, 902013 / 8, -7925129 / 720, 0, 3961 / 288, 0, -7 / 1440, 0],
      ![36725, -629980 / 3, 7377283 / 360, 0, -7369 / 288, 0, 13 / 1440, 0],
      ![-45825 / 2, 129660, -2276509 / 180, 0, 142 / 9, 0, -1 / 180, 0],
      ![11895 / 4, -392405 / 24, 1146857 / 720, 0, -571 / 288, 0, 1 / 1440, 0],
      ![0, -331776, 34560, 0, -60, 1, 0, 0],
      ![0, 288, -36, 1, 0, 0, 0, 0],
      ![0, 812187648, -83607552, 0, 120960, 0, -84, 1]]

/-- Explicit integer inverse of `rref24LeftMultiplier`. -/
def rref24LeftMultiplierInv : Matrix (Fin 8) (Fin 8) ℚ :=
  Matrix.of
    ![![24, 12, 8, 6, 4, 0, 0, 0],
      ![300, 156, 108, 84, 60, 0, 0, 0],
      ![4900, 2600, 1836, 1456, 1080, 0, 0, 0],
      ![90000, 48672, 34992, 28224, 21600, 0, 1, 0],
      ![1763020, 971360, 710532, 582400, 458784, 0, 0, 0],
      ![35970000, 20182656, 15011568, 12493824, 10108800, 1, 0, 0],
      ![754740700, 431100800, 325836756, 275132416, 228147840, 0, 0, 0],
      ![16164030000, 9395123712, 7211536272, 6172852224, 5234803200, 0, 0, 1]]

/-- Right-inverse verification `rref24LeftMultiplier * rref24LeftMultiplierInv = 1`. -/
theorem rref24LeftMultiplier_mul_inv :
    rref24LeftMultiplier * rref24LeftMultiplierInv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, rref24LeftMultiplier, rref24LeftMultiplierInv, Fin.sum_univ_eight] <;>
    norm_num

/-- Left-inverse verification `rref24LeftMultiplierInv * rref24LeftMultiplier = 1`. -/
theorem rref24LeftMultiplier_inv_mul :
    rref24LeftMultiplierInv * rref24LeftMultiplier = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, rref24LeftMultiplier, rref24LeftMultiplierInv, Fin.sum_univ_eight] <;>
    norm_num

/-- `rref24LeftMultiplier` is a unit (invertible matrix) over `ℚ`. -/
theorem isUnit_rref24LeftMultiplier : IsUnit rref24LeftMultiplier :=
  ⟨⟨rref24LeftMultiplier, rref24LeftMultiplierInv,
    rref24LeftMultiplier_mul_inv, rref24LeftMultiplier_inv_mul⟩, rfl⟩

/-- Exact row-reduction identity `rref24LeftMultiplier * A_24 = rref24Exact`. -/
theorem rref24LeftMultiplier_mul_akulaHiaryMatrix24 :
    rref24LeftMultiplier *
        (akulaHiaryMatrix ℚ 24).submatrix (finCongr card_divisors_twentyFour.symm)
          (finCongr card_divisors_twentyFour.symm) =
      rref24Exact := by
  rw [akulaHiaryMatrix_twentyFour_submatrix_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, rref24LeftMultiplier, akulaHiaryMatrix24, rref24Exact,
      Fin.sum_univ_eight] <;>
    norm_num

/-- Counterexample vector witnessing the `(2, 6)` sign discrepancy in `rref24Paper`. -/
def w24Erratum : Fin 8 → ℚ :=
  ![-3, -91 / 4, -47, 67 / 2, -29 / 4, 1, 0, 0]

/-- `w24Erratum` lies in the right kernel of the displayed matrix `rref24Paper`. -/
theorem rref24Paper_mulVec_w24Erratum : rref24Paper *ᵥ w24Erratum = 0 := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, rref24Paper, w24Erratum, Fin.sum_univ_eight] <;>
    norm_num

/-- `w24Erratum` does not lie in the right kernel of `rref24Exact`. -/
theorem rref24Exact_mulVec_w24Erratum_ne_zero : rref24Exact *ᵥ w24Erratum ≠ 0 := by
  intro h
  have h1 := congrFun h 1
  simp [Matrix.mulVec, dotProduct, rref24Exact, w24Erratum, Fin.sum_univ_eight] at h1

/-- `w24Erratum` (reindexed to `Fin (Nat.divisors 24).card`) does not lie in the right kernel of
`akulaHiaryMatrix ℚ 24`. -/
theorem akulaHiaryMatrix_twentyFour_mulVec_w24Erratum_ne_zero :
    akulaHiaryMatrix ℚ 24 *ᵥ (w24Erratum ∘ finCongr card_divisors_twentyFour) ≠ 0 := by
  intro h
  have h0 := congrFun h (finCongr card_divisors_twentyFour.symm 0)
  rw [Pi.zero_apply, Matrix.mulVec, dotProduct, sum_fin_divisors_eq card_divisors_twentyFour] at h0
  have hrow0 : ∀ j : Fin 8,
      akulaHiaryMatrix ℚ 24 (finCongr card_divisors_twentyFour.symm 0)
          (finCongr card_divisors_twentyFour.symm j) *
        (w24Erratum ∘ finCongr card_divisors_twentyFour)
          (finCongr card_divisors_twentyFour.symm j) =
      ![24, 12, 8, 6, 4, 3, 2, 1] j * w24Erratum j := fun j ↦ by
    have hj := congrFun akulaHiaryMatrix_twentyFour_row_zero j
    have hfin : finCongr card_divisors_twentyFour (finCongr card_divisors_twentyFour.symm j) = j :=
      Fin.ext rfl
    dsimp only [Function.comp_apply]
    rw [hj, hfin]
  simp_rw [hrow0] at h0
  simp only [Fin.sum_univ_eight, w24Erratum] at h0
  norm_num at h0

/-- No invertible left multiplier `E` over `ℚ` can transform `A_24` into `rref24Paper`. -/
theorem not_exists_isUnit_mul_akulaHiaryMatrix24_eq_rref24Paper :
    ∀ E : Matrix (Fin 8) (Fin 8) ℚ, IsUnit E →
      E * ((akulaHiaryMatrix ℚ 24).submatrix (finCongr card_divisors_twentyFour.symm)
        (finCongr card_divisors_twentyFour.symm)) ≠ rref24Paper := by
  intro E hE hmul
  rcases hE with ⟨u, rfl⟩
  have hmulVec :
      ((u : Matrix (Fin 8) (Fin 8) ℚ) *
        ((akulaHiaryMatrix ℚ 24).submatrix (finCongr card_divisors_twentyFour.symm)
          (finCongr card_divisors_twentyFour.symm))) *ᵥ w24Erratum = 0 := by
    rw [hmul, rref24Paper_mulVec_w24Erratum]
  have hsub_zero :
      ((akulaHiaryMatrix ℚ 24).submatrix (finCongr card_divisors_twentyFour.symm)
        (finCongr card_divisors_twentyFour.symm)) *ᵥ w24Erratum = 0 := by
    calc
      ((akulaHiaryMatrix ℚ 24).submatrix (finCongr card_divisors_twentyFour.symm)
          (finCongr card_divisors_twentyFour.symm)) *ᵥ w24Erratum
          = (1 : Matrix (Fin 8) (Fin 8) ℚ) *ᵥ
              (((akulaHiaryMatrix ℚ 24).submatrix (finCongr card_divisors_twentyFour.symm)
                (finCongr card_divisors_twentyFour.symm)) *ᵥ w24Erratum) := by
            rw [Matrix.one_mulVec]
      _ = ((↑u⁻¹ : Matrix (Fin 8) (Fin 8) ℚ) * (u : Matrix (Fin 8) (Fin 8) ℚ)) *ᵥ
            (((akulaHiaryMatrix ℚ 24).submatrix (finCongr card_divisors_twentyFour.symm)
              (finCongr card_divisors_twentyFour.symm)) *ᵥ w24Erratum) := by
            rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      _ = (↑u⁻¹ : Matrix (Fin 8) (Fin 8) ℚ) *ᵥ
            ((((u : Matrix (Fin 8) (Fin 8) ℚ) *
              ((akulaHiaryMatrix ℚ 24).submatrix (finCongr card_divisors_twentyFour.symm)
                (finCongr card_divisors_twentyFour.symm))) *ᵥ w24Erratum)) := by
            rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = 0 := by rw [hmulVec, Matrix.mulVec_zero]
  have hprod :
      rref24Exact *ᵥ w24Erratum = 0 := by
    rw [← rref24LeftMultiplier_mul_akulaHiaryMatrix24, ← Matrix.mulVec_mulVec, hsub_zero,
      Matrix.mulVec_zero]
  exact rref24Exact_mulVec_w24Erratum_ne_zero hprod

/-- The kernel vector `[56, -407, 792, -517, 77, 0, -1, 0]` for `m = 24`. -/
def a24Vec : Fin (Nat.divisors 24).card → ℂ :=
  fun j ↦
    ![(56 : ℂ), -407, 792, -517, 77, 0, -1, 0] ⟨j.1, j.2.trans_eq card_divisors_twentyFour⟩

/-- `a24Vec` is nonzero. -/
theorem a24Vec_ne_zero : a24Vec ≠ 0 := by
  intro h
  have h0 := congrFun h ⟨0, by rw [card_divisors_twentyFour]; norm_num⟩
  simp [a24Vec] at h0

/-- `a24Vec` lies in the right kernel of `akulaHiaryMatrix ℂ 24`. -/
theorem akulaHiaryMatrix_twentyFour_mulVec_a24Vec : akulaHiaryMatrix ℂ 24 *ᵥ a24Vec = 0 := by
  let a24Int : Fin 8 → ℤ := ![56, -407, 792, -517, 77, 0, -1, 0]
  let a24Div : Fin (Nat.divisors 24).card → ℤ :=
    fun j ↦ a24Int ⟨j.1, j.2.trans_eq card_divisors_twentyFour⟩
  have hAll : ((List.finRange 8).all fun a ↦
      decide (((List.finRange 8).map fun b ↦ a24IntMat a b * a24Int b).sum = 0)) = true := by
    decide
  have hInt : akulaHiaryMatrix ℤ 24 *ᵥ a24Div = 0 := by
    ext i
    rw [Pi.zero_apply, Matrix.mulVec, dotProduct, sum_fin_divisors_eq card_divisors_twentyFour]
    let i8 : Fin 8 := finCongr card_divisors_twentyFour i
    have hi_eq : i = finCongr card_divisors_twentyFour.symm i8 := by ext; rfl
    rw [hi_eq]
    have hterm : ∀ j : Fin 8,
        akulaHiaryMatrix ℤ 24 (finCongr card_divisors_twentyFour.symm i8)
            (finCongr card_divisors_twentyFour.symm j) *
          a24Div (finCongr card_divisors_twentyFour.symm j) = a24IntMat i8 j * a24Int j := by
      intro j
      have h := congrFun (congrFun akulaHiaryMatrix_twentyFour_submatrix_int i8) j
      rw [Matrix.submatrix_apply] at h
      rw [h]
      rfl
    simp_rw [hterm, sum_fin_eq_list_sum]
    exact of_decide_eq_true (forall_fin_of_list_all _ hAll i8)
  have hcast : (Int.castRingHom ℂ) ∘ a24Div = a24Vec := by
    ext j
    fin_cases j <;> norm_num [a24Vec, a24Div, a24Int]
  rw [← hcast, ← akulaHiaryMatrix_map (Int.castRingHom ℂ) 24, map_mulVec_ringHom, hInt]
  ext i
  simp

/-- The periodic weights `divisorWeightsVec 24 a24Vec` match all 24 entries from Section 3. -/
theorem divisorWeightsVec_twentyFour_a24Vec :
    divisorWeightsVec 24 a24Vec =
      ![56, -351, 848, -868, 56, 518, 56, -868, 848, -351, 56, 0,
        56, -351, 848, -868, 56, 518, 56, -868, 848, -351, 56, 0] := by
  let a24Int : Fin 8 → ℤ := ![56, -407, 792, -517, 77, 0, -1, 0]
  let a24Div : Fin (Nat.divisors 24).card → ℤ :=
    fun j ↦ a24Int ⟨j.1, j.2.trans_eq card_divisors_twentyFour⟩
  let b24Int : Fin 24 → ℤ :=
    ![56, -351, 848, -868, 56, 518, 56, -868, 848, -351, 56, 0,
      56, -351, 848, -868, 56, 518, 56, -868, 848, -351, 56, 0]
  have hAll : ((List.finRange 24).all fun k ↦
      decide (((List.finRange 8).map fun i ↦
        if (![1, 2, 3, 4, 6, 8, 12, 24] : Fin 8 → ℕ) i ∣ k.1 + 1 then a24Int i else 0).sum =
        b24Int k)) = true := by
    decide
  have hInt : divisorWeightsVec 24 a24Div = b24Int := by
    ext k
    rw [divisorWeightsVec_int_entry_eq card_divisors_twentyFour
      ![1, 2, 3, 4, 6, 8, 12, 24] divisorAt_twentyFour_vec a24Div a24Int (fun _ ↦ rfl) k]
    exact of_decide_eq_true (forall_fin_of_list_all _ hAll k)
  have hcast : (Int.castRingHom ℂ).toAddMonoidHom ∘ a24Div = a24Vec := by
    ext j
    fin_cases j <;> norm_num [a24Vec, a24Div, a24Int]
  have hcomp : divisorWeightsVec 24 a24Vec = (Int.castRingHom ℂ).toAddMonoidHom ∘ b24Int := by
    rw [← hcast, ← divisorWeightsVec_map, hInt]
  rw [hcomp]
  ext k
  fin_cases k <;> norm_num [b24Int]

/-- The periodic weight vector `divisorWeightsVec 24 a24Vec` is nonzero. -/
theorem divisorWeightsVec_twentyFour_a24Vec_ne_zero : divisorWeightsVec 24 a24Vec ≠ 0 :=
  divisorWeightsVec_ne_zero (by norm_num) a24Vec_ne_zero

/-- Explicit verification of the `k = 16` weight `b_16 = -868` (index `15` in `Fin 24`). -/
theorem b16_twentyFour_eq : divisorWeightsVec 24 a24Vec 15 = -868 := by
  rw [divisorWeightsVec_twentyFour_a24Vec]
  rfl

/-- Explicit verification of `divisorSumWeights 24 a24Vec 16 = -868`. -/
theorem divisorSumWeights_twentyFour_a24Vec_sixteen :
    divisorSumWeights 24 a24Vec 16 = -868 := by
  simpa [divisorWeightsVec_apply] using b16_twentyFour_eq

/-- Closed-form evaluation of `divisorDirichletPoly 24 a24Vec s`. -/
theorem divisorDirichletPoly_twentyFour_a24Vec (s : ℂ) :
    divisorDirichletPoly 24 a24Vec s =
      56 - 407 / (2 : ℂ) ^ s + 792 / (3 : ℂ) ^ s - 517 / (4 : ℂ) ^ s +
        77 / (6 : ℂ) ^ s - 1 / (12 : ℂ) ^ s := by
  rw [divisorDirichletPoly_def, sum_fin_divisors_eq card_divisors_twentyFour]
  have ha : ∀ j : Fin 8, a24Vec (finCongr card_divisors_twentyFour.symm j) =
      ![(56 : ℂ), -407, 792, -517, 77, 0, -1, 0] j := fun j ↦ by
    fin_cases j <;> rfl
  simp_rw [ha, divisorAt_twentyFour_vec]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Nat.cast_one, Nat.cast_ofNat, Complex.one_cpow, div_one, zero_div]
  ring

/-- `akulaHiarySeries 24 (divisorWeightsVec 24 a24Vec)` is analytic on `{s : ℂ | -6 < s.re}`. -/
theorem analyticOnNhd_akulaHiarySeries_twentyFour :
    AnalyticOnNhd ℂ (akulaHiarySeries 24 (divisorWeightsVec 24 a24Vec)) {s : ℂ | -6 < s.re} := by
  have hb :=
    vanishesLowMoments_divisorWeightsVec_of_mulVec_eq_zero akulaHiaryMatrix_twentyFour_mulVec_a24Vec
  have han := analyticOnNhd_akulaHiarySeries (by norm_num : 1 ≤ 24) hb
  have hset : {s : ℂ | 2 - ((Nat.divisors 24).card : ℝ) < s.re} = {s : ℂ | -6 < s.re} := by
    rw [card_divisors_twentyFour]
    norm_num
  rwa [hset] at han

/-- Analytic continuation identity for `m = 24` on `{s : ℂ | -6 < s.re} \ {1}`. -/
theorem akulaHiarySeries_twentyFour_eq {s : ℂ} (hs : -6 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s *
        (56 - 407 / (2 : ℂ) ^ s + 792 / (3 : ℂ) ^ s - 517 / (4 : ℂ) ^ s +
          77 / (6 : ℂ) ^ s - 1 / (12 : ℂ) ^ s) =
      akulaHiarySeries 24 (divisorWeightsVec 24 a24Vec) s := by
  have hs' : 2 - ((Nat.divisors 24).card : ℝ) < s.re := by
    rw [card_divisors_twentyFour]
    norm_num
    linarith
  rw [← divisorDirichletPoly_twentyFour_a24Vec s]
  exact akulaHiarySeries_eq_riemannZeta_mul_divisorDirichletPoly (by norm_num)
    akulaHiaryMatrix_twentyFour_mulVec_a24Vec hs' hs1

/-- Division formula for `ζ(s)` using `m = 24` on `-6 < s.re` away from denominator zeros. -/
theorem riemannZeta_twentyFour_eq_div {s : ℂ} (hs : -6 < s.re)
    (hden : 56 - 407 / (2 : ℂ) ^ s + 792 / (3 : ℂ) ^ s - 517 / (4 : ℂ) ^ s +
      77 / (6 : ℂ) ^ s - 1 / (12 : ℂ) ^ s ≠ 0) :
    riemannZeta s =
      akulaHiarySeries 24 (divisorWeightsVec 24 a24Vec) s /
        (56 - 407 / (2 : ℂ) ^ s + 792 / (3 : ℂ) ^ s - 517 / (4 : ℂ) ^ s +
          77 / (6 : ℂ) ^ s - 1 / (12 : ℂ) ^ s) := by
  have hs1 : s ≠ 1 := by
    rintro rfl
    norm_num at hden
  exact eq_div_of_mul_eq hden (akulaHiarySeries_twentyFour_eq hs hs1)

/-- At `s = 2`, `divisorDirichletPoly 24 a24Vec 2 = 869 / 72` (and hence is nonzero). -/
theorem divisorDirichletPoly_twentyFour_a24Vec_two :
    divisorDirichletPoly 24 a24Vec 2 = 869 / 72 := by
  rw [divisorDirichletPoly_twentyFour_a24Vec]
  norm_num

/-- Critical-line truncation-error scaling exponent `1 / (d(24) - 1 / 2) = 2 / 15` from
Section 4.1. -/
theorem scalingExponent_twentyFour :
    1 / (((Nat.divisors 24).card : ℝ) - 1 / 2) = 2 / 15 := by
  rw [card_divisors_twentyFour]
  norm_num

/-! ### Example 4: `m = 60` (Section 4) -/

/-- The integer `m = 60` has `12` positive divisors. -/
theorem card_divisors_sixty : (Nat.divisors 60).card = 12 := by
  decide

/-- Enumeration of the positive divisors `[1, 2, 3, 4, 5, 6, 10, 12, 15, 20, 30, 60]` of `60`. -/
theorem divisorAt_sixty_eq (j : Fin (Nat.divisors 60).card) :
    divisorAt 60 j =
      ([1, 2, 3, 4, 5, 6, 10, 12, 15, 20, 30, 60] : List ℕ)[j.1]'(j.2.trans_eq
        card_divisors_sixty) :=
  divisorAt_eq_of_sorted_toFinset (by decide) (by decide) card_divisors_sixty j

private lemma divisorAt_sixty_vec (j : Fin 12) :
    divisorAt 60 (finCongr card_divisors_sixty.symm j) =
      (![1, 2, 3, 4, 5, 6, 10, 12, 15, 20, 30, 60] : Fin 12 → ℕ) j := by
  rw [divisorAt_sixty_eq]
  fin_cases j <;> rfl

/-- The kernel vector `[61768, -567996, 1595836, -2051621, 1292980, -334789, 4415, -593, 0, 0,
0, 0]` for `m = 60`. -/
def a60Vec : Fin (Nat.divisors 60).card → ℂ :=
  fun j ↦
    ![(61768 : ℂ), -567996, 1595836, -2051621, 1292980, -334789, 4415, -593, 0, 0, 0, 0]
      ⟨j.1, j.2.trans_eq card_divisors_sixty⟩

/-- `a60Vec` is nonzero. -/
theorem a60Vec_ne_zero : a60Vec ≠ 0 := by
  intro h
  have h0 := congrFun h ⟨0, by rw [card_divisors_sixty]; norm_num⟩
  simp [a60Vec] at h0

/-- `a60Vec` lies in the right kernel of `akulaHiaryMatrix ℂ 60`. -/
theorem akulaHiaryMatrix_sixty_mulVec_a60Vec : akulaHiaryMatrix ℂ 60 *ᵥ a60Vec = 0 := by
  let divs60 : Fin 12 → ℕ := ![1, 2, 3, 4, 5, 6, 10, 12, 15, 20, 30, 60]
  let a60Int : Fin 12 → ℤ :=
    ![61768, -567996, 1595836, -2051621, 1292980, -334789, 4415, -593, 0, 0, 0, 0]
  let a60Div : Fin (Nat.divisors 60).card → ℤ :=
    fun j ↦ a60Int ⟨j.1, j.2.trans_eq card_divisors_sixty⟩
  have hAll : ((List.finRange 12).all fun a ↦
      decide (((List.finRange 12).map fun b ↦
        ((List.range (60 / divs60 b)).map fun t ↦ ((divs60 b * (t + 1) : ℕ) : ℤ) ^ a.1).sum *
          a60Int b).sum = 0)) = true := by
    decide
  have hInt : akulaHiaryMatrix ℤ 60 *ᵥ a60Div = 0 := by
    ext i
    rw [Pi.zero_apply, Matrix.mulVec, dotProduct, sum_fin_divisors_eq card_divisors_sixty]
    let i12 : Fin 12 := finCongr card_divisors_sixty i
    have hi_eq : i = finCongr card_divisors_sixty.symm i12 := by ext; rfl
    rw [hi_eq]
    have hterm : ∀ j : Fin 12,
        akulaHiaryMatrix ℤ 60 (finCongr card_divisors_sixty.symm i12)
            (finCongr card_divisors_sixty.symm j) *
          a60Div (finCongr card_divisors_sixty.symm j) =
        ((List.range (60 / divs60 j)).map
          fun t ↦ ((divs60 j * (t + 1) : ℕ) : ℤ) ^ i12.1).sum * a60Int j := fun j ↦ by
      rw [akulaHiaryMatrix_int_entry_eq card_divisors_sixty divs60 divisorAt_sixty_vec i12 j]
      rfl
    simp_rw [hterm, sum_fin_eq_list_sum]
    exact of_decide_eq_true (forall_fin_of_list_all _ hAll i12)
  have hcast : (Int.castRingHom ℂ) ∘ a60Div = a60Vec := by
    ext j
    fin_cases j <;> norm_num [a60Vec, a60Div, a60Int]
  rw [← hcast, ← akulaHiaryMatrix_map (Int.castRingHom ℂ) 60, map_mulVec_ringHom, hInt]
  ext i
  simp

/-- The periodic weights `divisorWeightsVec 60 a60Vec` match all 60 entries from Section 4. -/
theorem divisorWeightsVec_sixty_a60Vec :
    divisorWeightsVec 60 a60Vec =
      ![61768, -506228, 1657604, -2557849, 1354748, 754819, 61768, -2557849, 1657604, 791167,
        61768, -1297395, 61768, -506228, 2950584, -2557849, 61768, 754819, 61768, -1260454,
        1657604, -506228, 61768, -1297395, 1354748, -506228, 1657604, -2557849, 61768, 2052214,
        61768, -2557849, 1657604, -506228, 1354748, -1297395, 61768, -506228, 1657604, -1260454,
        61768, 754819, 61768, -2557849, 2950584, -506228, 61768, -1297395, 61768, 791167,
        1657604, -2557849, 61768, 754819, 1354748, -2557849, 1657604, -506228, 61768, 0] := by
  let a60Int : Fin 12 → ℤ :=
    ![61768, -567996, 1595836, -2051621, 1292980, -334789, 4415, -593, 0, 0, 0, 0]
  let a60Div : Fin (Nat.divisors 60).card → ℤ :=
    fun j ↦ a60Int ⟨j.1, j.2.trans_eq card_divisors_sixty⟩
  let b60Int : Fin 60 → ℤ :=
    ![61768, -506228, 1657604, -2557849, 1354748, 754819, 61768, -2557849, 1657604, 791167,
      61768, -1297395, 61768, -506228, 2950584, -2557849, 61768, 754819, 61768, -1260454,
      1657604, -506228, 61768, -1297395, 1354748, -506228, 1657604, -2557849, 61768, 2052214,
      61768, -2557849, 1657604, -506228, 1354748, -1297395, 61768, -506228, 1657604, -1260454,
      61768, 754819, 61768, -2557849, 2950584, -506228, 61768, -1297395, 61768, 791167,
      1657604, -2557849, 61768, 754819, 1354748, -2557849, 1657604, -506228, 61768, 0]
  have hAll : ((List.finRange 60).all fun k ↦
      decide (((List.finRange 12).map fun i ↦
        if (![1, 2, 3, 4, 5, 6, 10, 12, 15, 20, 30, 60] : Fin 12 → ℕ) i ∣ k.1 + 1
        then a60Int i else 0).sum = b60Int k)) = true := by
    decide
  have hInt : divisorWeightsVec 60 a60Div = b60Int := by
    ext k
    rw [divisorWeightsVec_int_entry_eq card_divisors_sixty
      ![1, 2, 3, 4, 5, 6, 10, 12, 15, 20, 30, 60] divisorAt_sixty_vec a60Div a60Int
      (fun _ ↦ rfl) k]
    exact of_decide_eq_true (forall_fin_of_list_all _ hAll k)
  have hcast : (Int.castRingHom ℂ).toAddMonoidHom ∘ a60Div = a60Vec := by
    ext j
    fin_cases j <;> norm_num [a60Vec, a60Div, a60Int]
  have hcomp : divisorWeightsVec 60 a60Vec = (Int.castRingHom ℂ).toAddMonoidHom ∘ b60Int := by
    rw [← hcast, ← divisorWeightsVec_map, hInt]
  rw [hcomp]
  ext k
  fin_cases k <;> norm_num [b60Int]

/-- The periodic weight vector `divisorWeightsVec 60 a60Vec` is nonzero. -/
theorem divisorWeightsVec_sixty_a60Vec_ne_zero : divisorWeightsVec 60 a60Vec ≠ 0 :=
  divisorWeightsVec_ne_zero (by norm_num) a60Vec_ne_zero

/-- Closed-form evaluation of `divisorDirichletPoly 60 a60Vec s`. -/
theorem divisorDirichletPoly_sixty_a60Vec (s : ℂ) :
    divisorDirichletPoly 60 a60Vec s =
      61768 - 567996 / (2 : ℂ) ^ s + 1595836 / (3 : ℂ) ^ s - 2051621 / (4 : ℂ) ^ s +
        1292980 / (5 : ℂ) ^ s - 334789 / (6 : ℂ) ^ s + 4415 / (10 : ℂ) ^ s -
        593 / (12 : ℂ) ^ s := by
  rw [divisorDirichletPoly_def, sum_fin_divisors_eq card_divisors_sixty]
  have ha : ∀ j : Fin 12, a60Vec (finCongr card_divisors_sixty.symm j) =
      ![(61768 : ℂ), -567996, 1595836, -2051621, 1292980, -334789,
        4415, -593, 0, 0, 0, 0] j := fun j ↦ by
    fin_cases j <;> rfl
  simp_rw [ha, divisorAt_sixty_vec]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Nat.cast_one, Nat.cast_ofNat, Complex.one_cpow, div_one, zero_div]
  ring

/-- `akulaHiarySeries 60 (divisorWeightsVec 60 a60Vec)` is analytic on `{s : ℂ | -10 < s.re}`. -/
theorem analyticOnNhd_akulaHiarySeries_sixty :
    AnalyticOnNhd ℂ (akulaHiarySeries 60 (divisorWeightsVec 60 a60Vec)) {s : ℂ | -10 < s.re} := by
  have hb :=
    vanishesLowMoments_divisorWeightsVec_of_mulVec_eq_zero akulaHiaryMatrix_sixty_mulVec_a60Vec
  have han := analyticOnNhd_akulaHiarySeries (by norm_num : 1 ≤ 60) hb
  have hset : {s : ℂ | 2 - ((Nat.divisors 60).card : ℝ) < s.re} = {s : ℂ | -10 < s.re} := by
    rw [card_divisors_sixty]
    norm_num
  rwa [hset] at han

/-- Analytic continuation identity for `m = 60` on `{s : ℂ | -10 < s.re} \ {1}`. -/
theorem akulaHiarySeries_sixty_eq {s : ℂ} (hs : -10 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s *
        (61768 - 567996 / (2 : ℂ) ^ s + 1595836 / (3 : ℂ) ^ s - 2051621 / (4 : ℂ) ^ s +
          1292980 / (5 : ℂ) ^ s - 334789 / (6 : ℂ) ^ s + 4415 / (10 : ℂ) ^ s -
          593 / (12 : ℂ) ^ s) =
      akulaHiarySeries 60 (divisorWeightsVec 60 a60Vec) s := by
  have hs' : 2 - ((Nat.divisors 60).card : ℝ) < s.re := by
    rw [card_divisors_sixty]
    norm_num
    linarith
  rw [← divisorDirichletPoly_sixty_a60Vec s]
  exact akulaHiarySeries_eq_riemannZeta_mul_divisorDirichletPoly (by norm_num)
    akulaHiaryMatrix_sixty_mulVec_a60Vec hs' hs1

/-- Division formula for `ζ(s)` using `m = 60` on `-10 < s.re` away from denominator zeros. -/
theorem riemannZeta_sixty_eq_div {s : ℂ} (hs : -10 < s.re)
    (hden : 61768 - 567996 / (2 : ℂ) ^ s + 1595836 / (3 : ℂ) ^ s - 2051621 / (4 : ℂ) ^ s +
      1292980 / (5 : ℂ) ^ s - 334789 / (6 : ℂ) ^ s + 4415 / (10 : ℂ) ^ s -
      593 / (12 : ℂ) ^ s ≠ 0) :
    riemannZeta s =
      akulaHiarySeries 60 (divisorWeightsVec 60 a60Vec) s /
        (61768 - 567996 / (2 : ℂ) ^ s + 1595836 / (3 : ℂ) ^ s - 2051621 / (4 : ℂ) ^ s +
          1292980 / (5 : ℂ) ^ s - 334789 / (6 : ℂ) ^ s + 4415 / (10 : ℂ) ^ s -
          593 / (12 : ℂ) ^ s) := by
  have hs1 : s ≠ 1 := by
    rintro rfl
    norm_num at hden
  exact eq_div_of_mul_eq hden (akulaHiarySeries_sixty_eq hs hs1)

/-- At `s = 2`, `divisorDirichletPoly 60 a60Vec 2 = 4074241 / 360` (and hence is nonzero). -/
theorem divisorDirichletPoly_sixty_a60Vec_two :
    divisorDirichletPoly 60 a60Vec 2 = 4074241 / 360 := by
  rw [divisorDirichletPoly_sixty_a60Vec]
  norm_num

/-- Critical-line truncation-error scaling exponent `1 / (d(60) - 1 / 2) = 2 / 23` from
Section 4.1. -/
theorem scalingExponent_sixty : 1 / (((Nat.divisors 60).card : ℝ) - 1 / 2) = 2 / 23 := by
  rw [card_divisors_sixty]
  norm_num

/-! ### Unconditional Critical-Line Non-Vacuity Witness -/

/-- Unconditional non-vacuity witness on the critical line (`m = 6`, `s = 1 / 2`, `N = 3`):
all joint hypotheses of the convergence, analytic continuation, division, pole cancellation,
and leading-term truncation error theorems hold simultaneously on a concrete non-degenerate
example. -/
theorem nonvacuous_akulaHiary_critical_line_witness :
    ∃ (m N : ℕ) (a : Fin (Nat.divisors m).card → ℂ) (s : ℂ),
      1 ≤ m ∧ 4 ≤ (Nat.divisors m).card ∧ 3 ≤ N ∧
      a ≠ 0 ∧ divisorWeightsVec m a ≠ 0 ∧
      akulaHiaryMatrix ℂ m *ᵥ a = 0 ∧
      VanishesLowMoments m (divisorWeightsVec m a) ∧
      2 - ((Nat.divisors m).card : ℝ) < s.re ∧ s.re = 1 / 2 ∧ s ≠ 1 ∧
      divisorDirichletPoly m a s ≠ 0 ∧
      (∑ k : Fin m,
        divisorWeightsVec m a k * ((k.1 + 1 : ℕ) : ℂ) ^ (Nat.divisors m).card) ≠ 0 := by
  refine ⟨6, 3, a6Vec, 1 / 2, by norm_num, ?_, by norm_num, a6Vec_ne_zero,
    divisorWeightsVec_six_a6Vec_ne_zero, akulaHiaryMatrix_six_mulVec_a6Vec,
    vanishesLowMoments_divisorWeightsVec_of_mulVec_eq_zero akulaHiaryMatrix_six_mulVec_a6Vec,
    ?_, by norm_num, by norm_num, divisorDirichletPoly_six_a6Vec_half_ne_zero, ?_⟩
  · rw [card_divisors_six]
  · rw [card_divisors_six]
    norm_num
  · rw [card_divisors_six, divisorWeightsVec_six_a6Vec, Fin.sum_univ_six]
    norm_num

end Papers.arxiv_2207_06552
