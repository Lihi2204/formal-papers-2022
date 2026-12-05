module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ho V. N. Phuong, Quang Hoa Tran, "A new
   proof of Stanley's theorem on the strong Lefschetz property", arXiv:2211.13548,
   https://arxiv.org/abs/2211.13548. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Combinatorics.Colex
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Order.Sum.Order
public import Papers.arxiv_2211_13548.BlockRank
public import Papers.arxiv_2211_13548.Defs

import Mathlib.Algebra.CharP.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Hom.Set
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Artinian Quadratic Monomial Complete Intersection Algebras

This module formalizes under standard Lean axioms Section 2 of Ho V. N. Phuong and
Quang Hoa Tran, *A new proof of Stanley's theorem on the strong Lefschetz property*
(`arXiv:2211.13548`), establishing the strong Lefschetz property of Artinian quadratic monomial
complete intersection algebras `k[x_1, ..., x_n] / (x_1^2, ..., x_n^2)` when `char(k) = 0` or
`char(k) > n` via colexicographically ordered square-free monomial bases and `2 × 2` block matrix
recursions.

## Main declarations

* `Papers.arxiv_2211_13548.monomialBoxTwoEquivFinset`,
  `Papers.arxiv_2211_13548.quadraticSquarefreeBasis`, `Papers.arxiv_2211_13548.lemma_3_2`,
  `Papers.arxiv_2211_13548.QuadraticColexIdx`, `Papers.arxiv_2211_13548.card_quadraticColexIdx`,
  `Papers.arxiv_2211_13548.quadraticColexOrderIsoFin`,
  `Papers.arxiv_2211_13548.quadraticColexBasis`, `Papers.arxiv_2211_13548.quadraticFinBasis`:
  square-free and colexicographically ordered homogeneous bases.
* `Papers.arxiv_2211_13548.hilbertFunction_quadratic`,
  `Papers.arxiv_2211_13548.hilbertFunction_quadratic_eq_zero_of_gt`,
  `Papers.arxiv_2211_13548.hilbertFunction_quadratic_symm`,
  `Papers.arxiv_2211_13548.isSocleDegree_quadratic`,
  `Papers.arxiv_2211_13548.socleDegree_quadratic`,
  `Papers.arxiv_2211_13548.hVector_quadratic_apply`,
  `Papers.arxiv_2211_13548.isSymmetricFinSeq_hVector_quadratic`,
  `Papers.arxiv_2211_13548.isUnimodalFinSeq_hVector_quadratic`: Hilbert function `n.choose j`,
  socle degree `n`, symmetry, and unimodality of the `h`-vector over arbitrary fields.
* `Papers.arxiv_2211_13548.quadraticLinearForm`,
  `Papers.arxiv_2211_13548.quadraticLinearFormClass`,
  `Papers.arxiv_2211_13548.quadraticLinearFormClass_pow_top`,
  `Papers.arxiv_2211_13548.quadraticMulPowMatrix`,
  `Papers.arxiv_2211_13548.quadraticMulPowFinMatrix`,
  `Papers.arxiv_2211_13548.quadraticMulPowMatrix_mul`,
  `Papers.arxiv_2211_13548.proposition_3_3`, `Papers.arxiv_2211_13548.proposition_3_3_general`:
  general linear forms `∑ a_j x_j`, top-power expansion, multiplication matrices `M_i^t`, and
  maximal-rank characterizations of the strong Lefschetz property.
* `Papers.arxiv_2211_13548.quadraticColexSplitEquiv`,
  `Papers.arxiv_2211_13548.quadraticColexSplitOrderIso`,
  `Papers.arxiv_2211_13548.quadraticMulPowMatrix_split`, `Papers.arxiv_2211_13548.lemma_3_4`:
  colexicographic basis splitting and the `2 × 2` block matrix recursion for `M_i^t`.
* `Papers.arxiv_2211_13548.quadraticExampleMatrix`,
  `Papers.arxiv_2211_13548.example_2_5_matrix`, `Papers.arxiv_2211_13548.example_2_5_det`,
  `Papers.arxiv_2211_13548.example_2_5_det_rat_ne_paper_value`,
  `Papers.arxiv_2211_13548.example_2_5_bijective`: explicit `4 × 4` matrix `M_1^2`, determinant
  `-2^4 * 3 = -48`, and bijectivity when `char(k) = 0` or `char(k) > 4`.
* `Papers.arxiv_2211_13548.natCast_ne_zero_of_pos_of_ringChar`,
  `Papers.arxiv_2211_13548.factorial_ne_zero_of_ringChar`,
  `Papers.arxiv_2211_13548.theorem_3_7_isStrongLefschetzElement`,
  `Papers.arxiv_2211_13548.theorem_3_7`,
  `Papers.arxiv_2211_13548.theorem_3_7_hasStrongLefschetzProperty`,
  `Papers.arxiv_2211_13548.not_hasStrongLefschetzProperty_quadratic_zmod2`: strong Lefschetz
  theorem when `char(k) = 0` or `char(k) > n` and sharpness over `ZMod 2` at `n = 2`.

## Source correspondence

* Section 2, lines 118–142: `quadraticSquarefreeBasis`, `lemma_3_2`,
  `QuadraticColexIdx`, `quadraticColexBasis`, `quadraticFinBasis`, `hilbertFunction_quadratic`,
  `isSocleDegree_quadratic`, `isSymmetricFinSeq_hVector_quadratic`,
  `isUnimodalFinSeq_hVector_quadratic`.
* Section 2, Proposition 2.3, lines 146–158: `quadraticLinearForm`,
  `quadraticLinearFormClass`, `quadraticMulPowMatrix`, `proposition_3_3`, `proposition_3_3_general`.
* Section 2, Equation (2.1) and Lemma 2.4, lines 159–184: `quadraticColexSplitOrderIso`,
  `quadraticMulPowMatrix_split`, `lemma_3_4`.
* Section 2, Example 2.5, lines 185–193: `quadraticExampleMatrix`, `example_2_5_matrix`,
  `example_2_5_det`, `example_2_5_det_rat_ne_paper_value`, `example_2_5_bijective`.
* Section 2, Theorem 2.7, lines 210–234:
  `theorem_3_7_isStrongLefschetzElement`, `theorem_3_7`, `theorem_3_7_hasStrongLefschetzProperty`,
  `not_hasStrongLefschetzProperty_quadratic_zmod2`.

## Formalization Notes

* Section 2, Example 2.5 (`main.tex`, line 192): for `M_1^2 = [[2, 2, 2, 0], [2, 2, 0, 2],
  [2, 0, 2, 2], [0, 2, 2, 2]]`, line 192 writes `\det(M_1^2) = -2^4 \cdot 3^2 \neq 0` (`= -144`),
  whereas direct evaluation gives `\det(M_1^2) = -2^4 \cdot 3 = -48` (`example_2_5_det`,
  `example_2_5_det_rat_ne_paper_value`). Under `\mathrm{char}(\Bbbk) = 0` or
  `\mathrm{char}(\Bbbk) > 4`, `-2^4 \cdot 3` remains nonzero, so bijectivity of
  `\times \ell^2 : A_1 \to A_3` (`example_2_5_bijective`) and all theorems are unaffected.
-/

@[expose] public section

namespace Papers.arxiv_2211_13548

/-! ### 1. Square-free and colexicographic bases, Hilbert function, and `h`-vector -/

section BasesAndHilbert

/-- Bijection between `{0, 1}`-exponent vectors in `MonomialBox (fun _ : Fin n ↦ 2)` and subsets of
`Fin n`, sending `e` to `{i : Fin n | e.1 i = 1}`. -/
noncomputable def monomialBoxTwoEquivFinset (n : ℕ) :
    MonomialBox (fun _ : Fin n ↦ 2) ≃ Finset (Fin n) where
  toFun e := Finset.univ.filter fun i : Fin n ↦ e.1 i = 1
  invFun s := ⟨Finsupp.equivFunOnFinite.symm fun i : Fin n ↦ if i ∈ s then 1 else 0, fun i ↦ by
    change (if i ∈ s then 1 else 0) < 2; split_ifs <;> omega⟩
  left_inv e := Subtype.ext <| Finsupp.ext fun i ↦ by
    change (if i ∈ Finset.univ.filter (fun j : Fin n ↦ e.1 j = 1) then 1 else 0) = e.1 i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hlt : e.1 i < 2 := e.2 i; split_ifs with hi <;> omega
  right_inv s := Finset.ext fun i ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change (if i ∈ s then 1 else 0) = 1 ↔ i ∈ s; split_ifs with hi <;> simp [hi]

@[simp]
theorem mem_monomialBoxTwoEquivFinset_iff {n : ℕ} (e : MonomialBox (fun _ : Fin n ↦ 2))
    (i : Fin n) : i ∈ monomialBoxTwoEquivFinset n e ↔ e.1 i = 1 := by
  change i ∈ Finset.univ.filter (fun j : Fin n ↦ e.1 j = 1) ↔ e.1 i = 1; simp
@[simp]
theorem monomialBoxTwoEquivFinset_symm_val_apply {n : ℕ} (s : Finset (Fin n)) (i : Fin n) :
    ((monomialBoxTwoEquivFinset n).symm s).1 i = if i ∈ s then 1 else 0 := rfl
@[simp]
theorem degree_monomialBoxTwoEquivFinset_symm {n : ℕ} (s : Finset (Fin n)) :
    ((monomialBoxTwoEquivFinset n).symm s).1.degree = s.card := by
  rw [Finsupp.degree_eq_sum]; simp [monomialBoxTwoEquivFinset_symm_val_apply]

/-- For `s : Finset (Fin n)`, the monomial corresponding to `(monomialBoxTwoEquivFinset n).symm s`
is the square-free product `∏ i ∈ s, X_i`. -/
theorem monomial_monomialBoxTwoEquivFinset_symm (k : Type*) [CommSemiring k] {n : ℕ}
    (s : Finset (Fin n)) :
    MvPolynomial.monomial ((monomialBoxTwoEquivFinset n).symm s).1 (1 : k) =
      ∏ i ∈ s, MvPolynomial.X i := by
  induction s using Finset.induction_on with
  | empty =>
    have h0 : ((monomialBoxTwoEquivFinset n).symm ∅).1 = 0 := by ext i; simp
    simp [h0]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, ← ih, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
    apply congrArg (fun e ↦ MvPolynomial.monomial e (1 : k)); ext i
    simp only [monomialBoxTwoEquivFinset_symm_val_apply, Finset.mem_insert, Finsupp.coe_add,
      Pi.add_apply, Finsupp.single_apply]
    by_cases hia : i = a
    · subst hia; simp [ha]
    · simp [hia, Ne.symm hia]

/-- Every `{0, 1}`-exponent monomial in `MonomialBox (fun _ : Fin n ↦ 2)` equals the product of
variables over `monomialBoxTwoEquivFinset n e`. -/
theorem monomial_eq_prod_X_of_monomialBoxTwo (k : Type*) [CommSemiring k] {n : ℕ}
    (e : MonomialBox (fun _ : Fin n ↦ 2)) :
    MvPolynomial.monomial e.1 (1 : k) =
      ∏ i ∈ monomialBoxTwoEquivFinset n e, MvPolynomial.X i := by
  simpa using monomial_monomialBoxTwoEquivFinset_symm k (monomialBoxTwoEquivFinset n e)

/-- The `k`-basis of `QuadraticCIQuotient k n` given by residue classes of square-free monomials
`∏ i ∈ s, X_i` indexed by `s : Finset (Fin n)`. -/
noncomputable def quadraticSquarefreeBasis (k : Type*) [CommRing k] (n : ℕ) :
    Module.Basis (Finset (Fin n)) k (QuadraticCIQuotient k n) :=
  (monomialCIBasis k (fun _ : Fin n ↦ 2)).reindex (monomialBoxTwoEquivFinset n)
@[simp]
theorem quadraticSquarefreeBasis_apply (k : Type*) [CommRing k] (n : ℕ) (s : Finset (Fin n)) :
    quadraticSquarefreeBasis k n s =
      Ideal.Quotient.mk (quadraticIdeal k n) (∏ i ∈ s, MvPolynomial.X i) := by
  rw [quadraticSquarefreeBasis, Module.Basis.reindex_apply, monomialCIBasis_apply,
    monomial_monomialBoxTwoEquivFinset_symm]

/-- The residue classes of square-free monomials `∏ i ∈ s, X_i` (`s : Finset (Fin n)`) are linearly
independent over `k` and span `QuadraticCIQuotient k n`. -/
theorem lemma_3_2 (k : Type*) [CommRing k] (n : ℕ) :
    LinearIndependent k (fun s : Finset (Fin n) ↦
      Ideal.Quotient.mk (quadraticIdeal k n) (∏ i ∈ s, MvPolynomial.X i)) ∧
    Submodule.span k (Set.range fun s : Finset (Fin n) ↦
      Ideal.Quotient.mk (quadraticIdeal k n) (∏ i ∈ s, MvPolynomial.X i)) = ⊤ := by
  have hfun : (fun s : Finset (Fin n) ↦
      Ideal.Quotient.mk (quadraticIdeal k n) (∏ i ∈ s, MvPolynomial.X i)) =
      quadraticSquarefreeBasis k n := funext fun s ↦ (quadraticSquarefreeBasis_apply k n s).symm
  rw [hfun]
  exact ⟨(quadraticSquarefreeBasis k n).linearIndependent, (quadraticSquarefreeBasis k n).span_eq⟩

/-- The colexicographically ordered index type of square-free monomials of degree `t` in `n`
variables, consisting of `t`-element subsets of `Fin n` under the colexicographic order. -/
def QuadraticColexIdx (n t : ℕ) : Type := {s : Colex (Finset (Fin n)) // (ofColex s).card = t}
/-- Linear order on `QuadraticColexIdx n t` induced by `Colex (Finset (Fin n))`. -/
instance instLinearOrderQuadraticColexIdx (n t : ℕ) : LinearOrder (QuadraticColexIdx n t) :=
  inferInstanceAs (LinearOrder {s : Colex (Finset (Fin n)) // (ofColex s).card = t})
/-- Decidable equality on `QuadraticColexIdx n t`. -/
instance instDecidableEqQuadraticColexIdx (n t : ℕ) : DecidableEq (QuadraticColexIdx n t) :=
  inferInstanceAs (DecidableEq {s : Colex (Finset (Fin n)) // (ofColex s).card = t})

/-- Bijection between `QuadraticColexIdx n t` and `Finset.univ.powersetCard t`. -/
def quadraticColexIdxEquivPowersetCard (n t : ℕ) :
    QuadraticColexIdx n t ≃ (Finset.univ : Finset (Fin n)).powersetCard t where
  toFun s := ⟨ofColex s.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, s.2⟩⟩
  invFun s := ⟨toColex s.1, (Finset.mem_powersetCard.mp s.2).2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
/-- Finite-type instance on `QuadraticColexIdx n t`. -/
instance instFintypeQuadraticColexIdx (n t : ℕ) : Fintype (QuadraticColexIdx n t) :=
  Fintype.ofEquiv _ (quadraticColexIdxEquivPowersetCard n t).symm
/-- The number of degree-`t` square-free monomials in `n` variables is `n.choose t`. -/
@[simp]
theorem card_quadraticColexIdx (n t : ℕ) : Fintype.card (QuadraticColexIdx n t) = n.choose t := by
  rw [Fintype.card_congr (quadraticColexIdxEquivPowersetCard n t), Fintype.card_coe,
    Finset.card_powersetCard, Finset.card_fin]
/-- Order isomorphism `Fin (n.choose t) ≃o QuadraticColexIdx n t` enumerating degree-`t` square-free
monomials in colexicographic order. -/
def quadraticColexOrderIsoFin (n t : ℕ) : Fin (n.choose t) ≃o QuadraticColexIdx n t :=
  Fintype.orderIsoFinOfCardEq (QuadraticColexIdx n t) (card_quadraticColexIdx n t)
/-- Order isomorphism between `QuadraticColexIdx n t₁` and `QuadraticColexIdx n t₂` along `t₁ = t₂`.
-/
def quadraticColexIdxCongr {n t₁ t₂ : ℕ} (h : t₁ = t₂) :
    QuadraticColexIdx n t₁ ≃o QuadraticColexIdx n t₂ where
  toFun s := ⟨s.1, h ▸ s.2⟩
  invFun s := ⟨s.1, h.symm ▸ s.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_rel_iff' := Iff.rfl

/-- Bijection between degree-`t` `{0, 1}`-exponent vectors and `QuadraticColexIdx n t`. -/
noncomputable def monomialBoxGradeTwoEquivColex (n t : ℕ) :
    {e : MonomialBox (fun _ : Fin n ↦ 2) // e.1.degree = t} ≃ QuadraticColexIdx n t where
  toFun e := ⟨toColex (monomialBoxTwoEquivFinset n e.1), by
    rw [ofColex_toColex, ← degree_monomialBoxTwoEquivFinset_symm, Equiv.symm_apply_apply, e.2]⟩
  invFun s := ⟨(monomialBoxTwoEquivFinset n).symm (ofColex s.1), by
    rw [degree_monomialBoxTwoEquivFinset_symm, s.2]⟩
  left_inv e := Subtype.ext ((monomialBoxTwoEquivFinset n).symm_apply_apply e.1)
  right_inv s := Subtype.ext <| by
    change toColex (monomialBoxTwoEquivFinset n
      ((monomialBoxTwoEquivFinset n).symm (ofColex s.1))) = s.1
    rw [(monomialBoxTwoEquivFinset n).apply_symm_apply, toColex_ofColex]

/-- The colexicographically ordered square-free monomial `k`-basis of `quadraticGrading k n t`. -/
noncomputable def quadraticColexBasis (k : Type*) [CommRing k] (n t : ℕ) :
    Module.Basis (QuadraticColexIdx n t) k (quadraticGrading k n t) :=
  (monomialCIGradeBasis k (fun _ : Fin n ↦ 2) t).reindex (monomialBoxGradeTwoEquivColex n t)
@[simp]
theorem quadraticColexBasis_apply (k : Type*) [CommRing k] (n t : ℕ) (s : QuadraticColexIdx n t) :
    (quadraticColexBasis k n t s : QuadraticCIQuotient k n) =
      Ideal.Quotient.mk (quadraticIdeal k n) (∏ i ∈ ofColex s.1, MvPolynomial.X i) := by
  rw [quadraticColexBasis, Module.Basis.reindex_apply, monomialCIGradeBasis_apply]
  exact congrArg (Ideal.Quotient.mk (quadraticIdeal k n))
    (monomial_monomialBoxTwoEquivFinset_symm k (ofColex s.1))

/-- The `Fin (n.choose t)`-indexed square-free monomial `k`-basis of `quadraticGrading k n t` in
colexicographic order. -/
noncomputable def quadraticFinBasis (k : Type*) [CommRing k] (n t : ℕ) :
    Module.Basis (Fin (n.choose t)) k (quadraticGrading k n t) :=
  (quadraticColexBasis k n t).reindex (quadraticColexOrderIsoFin n t).symm.toEquiv
@[simp]
theorem quadraticFinBasis_apply (k : Type*) [CommRing k] (n t : ℕ) (r : Fin (n.choose t)) :
    quadraticFinBasis k n t r = quadraticColexBasis k n t (quadraticColexOrderIsoFin n t r) := by
  simp [quadraticFinBasis]

/-- Above degree `n`, every homogeneous component of `QuadraticCIQuotient k n` vanishes. -/
theorem quadraticGrading_eq_bot_of_gt {k : Type*} [CommRing k] {n j : ℕ} (hj : n < j) :
    quadraticGrading k n j = ⊥ := by
  apply monomialCIGrading_eq_bot_of_gt (fun _ ↦ by omega)
  have hsum : (∑ _i : Fin n, 2) - n = n := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; omega
  omega
/-- The Hilbert function of `QuadraticCIQuotient k n` in degree `j` equals `n.choose j`. -/
theorem hilbertFunction_quadratic (k : Type*) [Field k] (n j : ℕ) :
    hilbertFunction k (quadraticGrading k n) j = n.choose j := by
  rw [hilbertFunction_def, Module.finrank_eq_card_basis (quadraticColexBasis k n j),
    card_quadraticColexIdx]
/-- The Hilbert function of `QuadraticCIQuotient k n` vanishes in degrees `j > n`. -/
theorem hilbertFunction_quadratic_eq_zero_of_gt (k : Type*) [Field k] {n j : ℕ} (hj : n < j) :
    hilbertFunction k (quadraticGrading k n) j = 0 := by
  rw [hilbertFunction_quadratic]; exact Nat.choose_eq_zero_of_lt hj
/-- Symmetry of the Hilbert function of `QuadraticCIQuotient k n`: `h_A(j) = h_A(n - j)` for
`j ≤ n`. -/
theorem hilbertFunction_quadratic_symm (k : Type*) [Field k] {n j : ℕ} (hj : j ≤ n) :
    hilbertFunction k (quadraticGrading k n) j =
      hilbertFunction k (quadraticGrading k n) (n - j) := by
  rw [hilbertFunction_quadratic, hilbertFunction_quadratic, Nat.choose_symm hj]
/-- `QuadraticCIQuotient k n` has socle degree `n` over any field `k`. -/
theorem isSocleDegree_quadratic (k : Type*) [Field k] (n : ℕ) :
    IsSocleDegree k (quadraticGrading k n) n := by
  rw [isSocleDegree_def]; refine ⟨fun i hi ↦ ?_, fun j hj ↦ quadraticGrading_eq_bot_of_gt hj⟩
  rw [hilbertFunction_quadratic]; exact Nat.choose_pos hi
/-- Formula for `socleDegree` of `QuadraticCIQuotient k n` over any field `k`. -/
theorem socleDegree_quadratic (k : Type*) [Field k] (n : ℕ) :
    socleDegree k (quadraticGrading k n) = n := (isSocleDegree_quadratic k n).socleDegree_eq
/-- Entrywise formula for the `h`-vector of `QuadraticCIQuotient k n`: `h_j = n.choose j`. -/
theorem hVector_quadratic_apply (k : Type*) [Field k] (n : ℕ) (j : Fin (n + 1)) :
    hVector k (quadraticGrading k n) n j = n.choose j.1 := by
  rw [hVector_apply, hilbertFunction_quadratic]
/-- The `h`-vector of `QuadraticCIQuotient k n` is symmetric over every field `k`. -/
theorem isSymmetricFinSeq_hVector_quadratic (k : Type*) [Field k] (n : ℕ) :
    IsSymmetricFinSeq (hVector k (quadraticGrading k n) n) := by
  rw [isSymmetricFinSeq_def]; intro j
  simp only [hVector_quadratic_apply, Fin.val_rev, Nat.succ_sub_succ_eq_sub]
  exact Nat.choose_symm (Nat.le_of_lt_succ j.2)
private theorem choose_le_succ_of_two_mul_lt {n r : ℕ} (h : 2 * r < n) :
    n.choose r ≤ n.choose (r + 1) := by
  by_cases hr : r < n / 2
  · exact Nat.choose_le_succ_of_lt_half_left hr
  · have hn : n = 2 * r + 1 := by omega
    have hle : r ≤ 2 * r + 1 := by omega
    have hsym := (Nat.choose_symm hle).symm
    rw [show 2 * r + 1 - r = r + 1 by omega] at hsym; rw [hn]; exact hsym.le
private theorem choose_le_of_le_of_two_mul_le_succ {n a b : ℕ} (hab : a ≤ b)
    (hb : 2 * b ≤ n + 1) : n.choose a ≤ n.choose b := by
  induction hab with
  | refl => exact le_rfl
  | @step m _ ih => exact (ih (by omega)).trans (choose_le_succ_of_two_mul_lt (by omega))

/-- The `h`-vector of `QuadraticCIQuotient k n` is unimodal over every field `k` (independent of
characteristic). -/
theorem isUnimodalFinSeq_hVector_quadratic (k : Type*) [Field k] (n : ℕ) :
    IsUnimodalFinSeq (hVector k (quadraticGrading k n) n) := by
  rw [isUnimodalFinSeq_def]
  refine ⟨⟨n / 2, by omega⟩, fun i j hij hjt ↦ ?_, fun i j hti hij ↦ ?_⟩
  · simp only [hVector_quadratic_apply]
    have hij' : i.1 ≤ j.1 := Fin.le_iff_val_le_val.mp hij
    have hjt' : j.1 ≤ n / 2 := Fin.le_iff_val_le_val.mp hjt
    exact choose_le_of_le_of_two_mul_le_succ hij' (by omega)
  · simp only [hVector_quadratic_apply]
    have hti' : n / 2 ≤ i.1 := Fin.le_iff_val_le_val.mp hti
    have hij' : i.1 ≤ j.1 := Fin.le_iff_val_le_val.mp hij
    rw [← Nat.choose_symm (Nat.le_of_lt_succ j.2), ← Nat.choose_symm (Nat.le_of_lt_succ i.2)]
    exact choose_le_of_le_of_two_mul_le_succ (by omega) (by omega)

end BasesAndHilbert

/-! ### 2. General linear forms, multiplication matrices `M_i^t`, and maximal-rank criteria -/

section LinearFormsAndMatrices

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The general homogeneous linear form `∑_{j=1}^n a_j x_j` in `MvPolynomial (Fin n) k`. -/
noncomputable def quadraticLinearForm {k : Type*} [CommSemiring k] {n : ℕ} (a : Fin n → k) :
    MvPolynomial (Fin n) k := ∑ j : Fin n, MvPolynomial.C (a j) * MvPolynomial.X j
/-- Definitional formula for `quadraticLinearForm`. -/
theorem quadraticLinearForm_def {k : Type*} [CommSemiring k] {n : ℕ} (a : Fin n → k) :
    quadraticLinearForm a = ∑ j : Fin n, MvPolynomial.C (a j) * MvPolynomial.X j := rfl
/-- `quadraticLinearForm a` is homogeneous of degree `1`. -/
theorem isHomogeneous_quadraticLinearForm {k : Type*} [CommSemiring k] {n : ℕ} (a : Fin n → k) :
    (quadraticLinearForm a).IsHomogeneous 1 :=
  MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ ↦ (MvPolynomial.isHomogeneous_X k j).C_mul (a j)
/-- With all coefficients equal to `1`, `quadraticLinearForm` equals `sumLinearForm k n`. -/
theorem quadraticLinearForm_one (k : Type*) [CommSemiring k] (n : ℕ) :
    quadraticLinearForm (fun _ : Fin n ↦ (1 : k)) = sumLinearForm k n := by
  rw [quadraticLinearForm_def, sumLinearForm_def]; simp
/-- The residue class of `quadraticLinearForm a` in `QuadraticCIQuotient k n`. -/
noncomputable def quadraticLinearFormClass {k : Type*} [CommRing k] {n : ℕ} (a : Fin n → k) :
    QuadraticCIQuotient k n := Ideal.Quotient.mk (quadraticIdeal k n) (quadraticLinearForm a)
/-- Definitional formula for `quadraticLinearFormClass`. -/
theorem quadraticLinearFormClass_def {k : Type*} [CommRing k] {n : ℕ} (a : Fin n → k) :
    quadraticLinearFormClass a = Ideal.Quotient.mk (quadraticIdeal k n) (quadraticLinearForm a) :=
  rfl
/-- `quadraticLinearFormClass a` belongs to the degree-`1` piece `quadraticGrading k n 1`. -/
theorem quadraticLinearFormClass_mem_one {k : Type*} [CommRing k] {n : ℕ} (a : Fin n → k) :
    quadraticLinearFormClass a ∈ quadraticGrading k n 1 :=
  TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _ (isHomogeneous_quadraticLinearForm a)
/-- With all coefficients equal to `1`, `quadraticLinearFormClass` is `quadraticLefschetzElem k n`.
-/
@[simp]
theorem quadraticLinearFormClass_one (k : Type*) [CommRing k] (n : ℕ) :
    quadraticLinearFormClass (fun _ : Fin n ↦ (1 : k)) = quadraticLefschetzElem k n := by
  rw [quadraticLinearFormClass_def, quadraticLinearForm_one]
  exact (monomialCILefschetzElem_def k (fun _ : Fin n ↦ 2)).symm

private theorem mk_X_sq_eq_zero (k : Type*) [CommRing k] {n : ℕ} (j : Fin n) :
    (Ideal.Quotient.mk (quadraticIdeal k n) (MvPolynomial.X j)) ^ 2 = 0 := by
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact X_pow_mem_monomialCIIdeal k (fun _ : Fin n ↦ 2) j
private theorem add_pow_succ_of_sq_eq_zero {R : Type*} [CommRing R] (u z : R) (hz : z ^ 2 = 0)
    (r : ℕ) : (u + z) ^ (r + 1) = u ^ (r + 1) + (r + 1) • (u ^ r * z) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have huz : z * z = 0 := by simpa [sq] using hz
    calc
      (u + z) ^ (r + 2) = (u + z) ^ (r + 1) * (u + z) := pow_succ (u + z) (r + 1)
      _ = (u ^ (r + 1) + (r + 1 : ℕ) • (u ^ r * z)) * (u + z) := by rw [ih]
      _ = u ^ (r + 2) + ((r + 2 : ℕ) : R) * (u ^ (r + 1) * z) +
            ((r + 1 : ℕ) : R) * u ^ r * (z * z) := by
          simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]; ring
      _ = u ^ (r + 2) + (r + 2) • (u ^ (r + 1) * z) := by rw [huz, mul_zero, add_zero, nsmul_eq_mul]
private theorem sum_subset_linearForm_pow_eq_zero_of_lt {k : Type*} [CommRing k] {n : ℕ}
    (b : Fin n → k) :
    ∀ (s : Finset (Fin n)) {r : ℕ}, s.card < r →
      (∑ j ∈ s, Ideal.Quotient.mk (quadraticIdeal k n)
        (MvPolynomial.C (b j) * MvPolynomial.X j)) ^ r = 0 := by
  intro s; induction s using Finset.induction_on with
  | empty =>
    intro r hr; obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0); simp
  | @insert j₀ s hj₀ ih =>
    intro r hr; rw [Finset.card_insert_of_notMem hj₀] at hr
    obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    have hz : (Ideal.Quotient.mk (quadraticIdeal k n)
        (MvPolynomial.C (b j₀) * MvPolynomial.X j₀)) ^ 2 = 0 := by
      rw [map_mul, mul_pow, mk_X_sq_eq_zero, mul_zero]
    rw [Finset.sum_insert hj₀, add_comm, add_pow_succ_of_sq_eq_zero _ _ hz,
      ih (by omega : s.card < r' + 1), ih (by omega : s.card < r'), zero_mul, smul_zero, add_zero]
private theorem sum_subset_linearForm_pow_card {k : Type*} [CommRing k] {n : ℕ}
    (b : Fin n → k) (s : Finset (Fin n)) :
    (∑ j ∈ s, Ideal.Quotient.mk (quadraticIdeal k n)
        (MvPolynomial.C (b j) * MvPolynomial.X j)) ^ s.card =
      (s.card.factorial : k) • (∏ j ∈ s, b j) •
        Ideal.Quotient.mk (quadraticIdeal k n) (∏ j ∈ s, MvPolynomial.X j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j₀ s hj₀ ih =>
    rw [Finset.card_insert_of_notMem hj₀, Finset.sum_insert hj₀, add_comm]
    have hz : (Ideal.Quotient.mk (quadraticIdeal k n)
        (MvPolynomial.C (b j₀) * MvPolynomial.X j₀)) ^ 2 = 0 := by
      rw [map_mul, mul_pow, mk_X_sq_eq_zero, mul_zero]
    rw [add_pow_succ_of_sq_eq_zero _ _ hz,
      sum_subset_linearForm_pow_eq_zero_of_lt b s (Nat.lt_succ_self s.card), zero_add, ih]
    have hbj₀ : Ideal.Quotient.mk (quadraticIdeal k n)
        (MvPolynomial.C (b j₀) * MvPolynomial.X j₀) =
        b j₀ • Ideal.Quotient.mk (quadraticIdeal k n) (MvPolynomial.X j₀) := by
      rw [← MvPolynomial.smul_eq_C_mul, ← Ideal.Quotient.mkₐ_eq_mk k, map_smul,
        Ideal.Quotient.mkₐ_eq_mk]
    rw [hbj₀, Finset.prod_insert hj₀, Finset.prod_insert hj₀, map_mul, Nat.factorial_succ,
      nsmul_eq_mul]
    simp only [Algebra.smul_def, map_mul, map_add, map_one, map_natCast, Nat.cast_add,
      Nat.cast_mul, Nat.cast_one]; ring

/-- Top-power expansion of a general linear form in `QuadraticCIQuotient k n`:
`(∑_{j=1}^n b_j x_j)^n = n! (∏_{j=1}^n b_j) x_1 ⋯ x_n` modulo `(x_1^2, ..., x_n^2)`. -/
theorem quadraticLinearFormClass_pow_top {k : Type*} [CommRing k] {n : ℕ} (b : Fin n → k) :
    quadraticLinearFormClass b ^ n =
      (n.factorial : k) • (∏ j : Fin n, b j) •
        Ideal.Quotient.mk (quadraticIdeal k n) (∏ j : Fin n, MvPolynomial.X j) := by
  have h := sum_subset_linearForm_pow_card b (Finset.univ : Finset (Fin n))
  rwa [Finset.card_fin n, ← map_sum, ← quadraticLinearForm_def, ← quadraticLinearFormClass_def] at h

/-- Matrix `M_i^t` of multiplication by `(∑ a_j x_j)^t : A_i →ₗ[k] A_{i+t}` in
`QuadraticCIQuotient k n` with respect to `quadraticColexBasis`. -/
noncomputable def quadraticMulPowMatrix (k : Type*) [Field k] {n : ℕ} (a : Fin n → k) (i t : ℕ) :
    Matrix (QuadraticColexIdx n (i + t)) (QuadraticColexIdx n i) k :=
  LinearMap.toMatrix (quadraticColexBasis k n i) (quadraticColexBasis k n (i + t))
    (GradedAlgebra.mulPowLinearMap (quadraticGrading k n) (quadraticLinearFormClass_mem_one a) i t)
/-- Definitional formula for `quadraticMulPowMatrix`. -/
theorem quadraticMulPowMatrix_def (k : Type*) [Field k] {n : ℕ} (a : Fin n → k) (i t : ℕ) :
    quadraticMulPowMatrix k a i t =
      LinearMap.toMatrix (quadraticColexBasis k n i) (quadraticColexBasis k n (i + t))
        (GradedAlgebra.mulPowLinearMap (quadraticGrading k n)
          (quadraticLinearFormClass_mem_one a) i t) := rfl
/-- `Fin`-indexed matrix of multiplication by `(∑ a_j x_j)^t : A_i →ₗ[k] A_{i+t}` with respect to
`quadraticFinBasis`. -/
noncomputable def quadraticMulPowFinMatrix (k : Type*) [Field k] {n : ℕ} (a : Fin n → k)
    (i t : ℕ) : Matrix (Fin (n.choose (i + t))) (Fin (n.choose i)) k :=
  LinearMap.toMatrix (quadraticFinBasis k n i) (quadraticFinBasis k n (i + t))
    (GradedAlgebra.mulPowLinearMap (quadraticGrading k n) (quadraticLinearFormClass_mem_one a) i t)
/-- Definitional formula for `quadraticMulPowFinMatrix`. -/
theorem quadraticMulPowFinMatrix_def (k : Type*) [Field k] {n : ℕ} (a : Fin n → k) (i t : ℕ) :
    quadraticMulPowFinMatrix k a i t =
      LinearMap.toMatrix (quadraticFinBasis k n i) (quadraticFinBasis k n (i + t))
        (GradedAlgebra.mulPowLinearMap (quadraticGrading k n)
          (quadraticLinearFormClass_mem_one a) i t) := rfl
private theorem matrix_reindex_reindex {m₁ m₂ m₃ n₁ n₂ n₃ α : Type*}
    (e₁ : m₁ ≃ m₂) (e₂ : m₂ ≃ m₃) (f₁ : n₁ ≃ n₂) (f₂ : n₂ ≃ n₃) (M : Matrix m₁ n₁ α) :
    (M.reindex e₁ f₁).reindex e₂ f₂ = M.reindex (e₁.trans e₂) (f₁.trans f₂) := by ext; simp
private theorem toMatrix_reindex_bases {V W m₁ m₁' m₂ m₂' k : Type*} [Field k]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    [Fintype m₁] [Fintype m₁'] [Finite m₂] [Finite m₂'] [DecidableEq m₁] [DecidableEq m₁']
    (b₁ : Module.Basis m₁ k V) (b₂ : Module.Basis m₂ k W)
    (e₁ : m₁ ≃ m₁') (e₂ : m₂ ≃ m₂') (f : V →ₗ[k] W) :
    LinearMap.toMatrix (b₁.reindex e₁) (b₂.reindex e₂) f =
      (LinearMap.toMatrix b₁ b₂ f).reindex e₂ e₁ := by ext; simp [LinearMap.toMatrix_apply]
/-- `quadraticMulPowFinMatrix` is obtained from `quadraticMulPowMatrix` by reindexing rows and
columns along `quadraticColexOrderIsoFin`. -/
theorem quadraticMulPowFinMatrix_eq_reindex (k : Type*) [Field k] {n : ℕ} (a : Fin n → k)
    (i t : ℕ) :
    quadraticMulPowFinMatrix k a i t =
      (quadraticMulPowMatrix k a i t).reindex
        (quadraticColexOrderIsoFin n (i + t)).symm.toEquiv
        (quadraticColexOrderIsoFin n i).symm.toEquiv :=
  toMatrix_reindex_bases (quadraticColexBasis k n i) (quadraticColexBasis k n (i + t)) _ _ _
/-- When `t = 0`, `quadraticMulPowMatrix k a i 0` is the identity matrix. -/
@[simp]
theorem quadraticMulPowMatrix_zero (k : Type*) [Field k] {n : ℕ} (a : Fin n → k) (i : ℕ) :
    quadraticMulPowMatrix k a i 0 = 1 := by
  rw [quadraticMulPowMatrix_def, GradedAlgebra.mulPowLinearMap_zero]
  exact LinearMap.toMatrix_id (quadraticColexBasis k n i)
private theorem toMatrix_eq_iff_coe_apply_eq_sum {m₁ m₂ k : Type*} [Field k]
    [Fintype m₁] [DecidableEq m₁] [Fintype m₂] {n d₁ d₂ : ℕ}
    (b₁ : Module.Basis m₁ k (quadraticGrading k n d₁))
    (b₂ : Module.Basis m₂ k (quadraticGrading k n d₂))
    (f : quadraticGrading k n d₁ →ₗ[k] quadraticGrading k n d₂) (M : Matrix m₂ m₁ k) :
    LinearMap.toMatrix b₁ b₂ f = M ↔
      ∀ j : m₁, (f (b₁ j) : QuadraticCIQuotient k n) =
        ∑ r : m₂, M r j • (b₂ r : QuadraticCIQuotient k n) := by
  refine ⟨fun h j ↦ ?_, fun h ↦ ?_⟩
  · have hf : f (b₁ j) = Matrix.toLin b₁ b₂ M (b₁ j) := by rw [← h, Matrix.toLin_toMatrix]
    rw [Subtype.ext_iff, Matrix.toLin_self, AddSubmonoidClass.coe_finsetSum] at hf
    simpa only [SetLike.val_smul] using hf
  · rw [← LinearMap.toMatrix_toLin b₁ b₂ M]; congr 1
    exact b₁.ext fun j ↦ Subtype.ext <| by
      rw [h j, Matrix.toLin_self, AddSubmonoidClass.coe_finsetSum]; simp only [SetLike.val_smul]

/-- Composition law for multiplication matrices: `M_{i+s}^t * M_i^s` equals `M_i^{s+t}` after
reindexing rows along `i + s + t = i + (s + t)`. -/
theorem quadraticMulPowMatrix_mul (k : Type*) [Field k] {n : ℕ} (a : Fin n → k) (i s t : ℕ) :
    (quadraticMulPowMatrix k a (i + s) t * quadraticMulPowMatrix k a i s).reindex
      (quadraticColexIdxCongr (Nat.add_assoc i s t)).toEquiv (Equiv.refl _) =
    quadraticMulPowMatrix k a i (s + t) := by
  symm; rw [quadraticMulPowMatrix_def, toMatrix_eq_iff_coe_apply_eq_sum]; intro j
  have hcomp : quadraticMulPowMatrix k a (i + s) t * quadraticMulPowMatrix k a i s =
      LinearMap.toMatrix (quadraticColexBasis k n i) (quadraticColexBasis k n (i + s + t))
        ((GradedAlgebra.mulPowLinearMap (quadraticGrading k n)
            (quadraticLinearFormClass_mem_one a) (i + s) t).comp
          (GradedAlgebra.mulPowLinearMap (quadraticGrading k n)
            (quadraticLinearFormClass_mem_one a) i s)) := by
    rw [LinearMap.toMatrix_comp (quadraticColexBasis k n i) (quadraticColexBasis k n (i + s))
      (quadraticColexBasis k n (i + s + t)), ← quadraticMulPowMatrix_def,
      ← quadraticMulPowMatrix_def]
  have hj := (toMatrix_eq_iff_coe_apply_eq_sum (quadraticColexBasis k n i)
    (quadraticColexBasis k n (i + s + t)) _ _).mp hcomp.symm j
  rw [LinearMap.comp_apply, GradedAlgebra.coe_mulPowLinearMap_mulPowLinearMap] at hj
  let ec := (quadraticColexIdxCongr (n := n) (Nat.add_assoc i s t)).toEquiv
  rw [hj, ← ec.sum_comp]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hrr : ec.symm (ec r) = r := ec.symm_apply_apply r
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm, Equiv.refl_apply, hrr]
  congr 1; rw [quadraticColexBasis_apply, quadraticColexBasis_apply]; rfl

/-- Per-element maximal-rank characterization: for any linear form `ℓ = ∑ a_j x_j` in
`QuadraticCIQuotient k n`, `ℓ` is a strong Lefschetz element if and only if `M_i^t` has maximal rank
for all `0 ≤ i ≤ n` and `0 ≤ t ≤ n - i`, if and only if the symmetric middle matrices `M_i^{n - 2i}`
have maximal rank for all `2 * i < n`. -/
theorem proposition_3_3 {k : Type*} [Field k] {n : ℕ} (a : Fin n → k) :
    (IsStrongLefschetzElem k (quadraticGrading k n) (quadraticLinearFormClass a) ↔
      ∀ i ≤ n, ∀ t ≤ n - i, HasMaximalMatrixRank (quadraticMulPowMatrix k a i t)) ∧
    ((∀ i ≤ n, ∀ t ≤ n - i, HasMaximalMatrixRank (quadraticMulPowMatrix k a i t)) ↔
      ∀ i, 2 * i < n → HasMaximalMatrixRank (quadraticMulPowMatrix k a i (n - 2 * i))) := by
  have h12 : IsStrongLefschetzElem k (quadraticGrading k n) (quadraticLinearFormClass a) →
      ∀ i ≤ n, ∀ t ≤ n - i, HasMaximalMatrixRank (quadraticMulPowMatrix k a i t) := by
    rw [isStrongLefschetzElem_def]; rintro ⟨hℓ, hmax⟩ i _ t _
    rw [quadraticMulPowMatrix_def, hasMaximalMatrixRank_toMatrix_iff]; exact hmax i t
  have h23 : (∀ i ≤ n, ∀ t ≤ n - i, HasMaximalMatrixRank (quadraticMulPowMatrix k a i t)) →
      ∀ i, 2 * i < n → HasMaximalMatrixRank (quadraticMulPowMatrix k a i (n - 2 * i)) :=
    fun h i hi ↦ h i (by omega) (n - 2 * i) (by omega)
  have h31 : (∀ i, 2 * i < n → HasMaximalMatrixRank (quadraticMulPowMatrix k a i (n - 2 * i))) →
      IsStrongLefschetzElem k (quadraticGrading k n) (quadraticLinearFormClass a) := fun hmid ↦ by
    refine isStrongLefschetzElem_of_symm_maximalRank (quadraticGrading k n) n
      (fun j hj ↦ quadraticGrading_eq_bot_of_gt hj)
      (fun j hj ↦ ?_) (quadraticLinearFormClass_mem_one a) (fun i hi ↦ ?_)
    · rw [← hilbertFunction_def, ← hilbertFunction_def]; exact hilbertFunction_quadratic_symm k hj
    · rw [hasMaximalRank_iff_hasMaximalMatrixRank_toMatrix (quadraticColexBasis k n i)
        (quadraticColexBasis k n (i + (n - 2 * i))), ← quadraticMulPowMatrix_def]
      exact hmid i hi
  exact ⟨⟨h12, fun h2 ↦ h31 (h23 h2)⟩, ⟨h23, fun h3 ↦ h12 (h31 h3)⟩⟩

private theorem exists_quadraticLinearFormClass_of_mem_one {k : Type*} [Field k] {n : ℕ}
    {ℓ : QuadraticCIQuotient k n} (hℓ : ℓ ∈ quadraticGrading k n 1) :
    ∃ b : Fin n → k, ℓ = quadraticLinearFormClass b := by
  let v : quadraticGrading k n 1 := ⟨ℓ, hℓ⟩
  let sSingle (j : Fin n) : QuadraticColexIdx n 1 := ⟨toColex {j}, Finset.card_singleton j⟩
  refine ⟨fun j ↦ (quadraticColexBasis k n 1).repr v (sSingle j), ?_⟩
  have hv := congrArg Subtype.val ((quadraticColexBasis k n 1).sum_repr v).symm
  change ℓ = _ at hv
  rw [hv, AddSubmonoidClass.coe_finsetSum, quadraticLinearFormClass_def, quadraticLinearForm_def,
    map_sum]
  let hequiv : Fin n ≃ QuadraticColexIdx n 1 :=
    { toFun := sSingle
      invFun := fun s ↦ ((Finset.card_eq_one.mp s.2).choose : Fin n)
      left_inv := fun j ↦
        Finset.singleton_injective (Finset.card_eq_one.mp (sSingle j).2).choose_spec.symm
      right_inv := fun s ↦ Subtype.ext <| by
        rw [← ofColex_inj]; exact (Finset.card_eq_one.mp s.2).choose_spec.symm }
  rw [← hequiv.sum_comp]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have happ : hequiv j = sSingle j := rfl
  rw [SetLike.val_smul, happ, quadraticColexBasis_apply]
  change ((quadraticColexBasis k n 1).repr v (sSingle j)) •
      Ideal.Quotient.mk (quadraticIdeal k n) (∏ i ∈ ({j} : Finset (Fin n)), MvPolynomial.X i) = _
  rw [Finset.prod_singleton, ← MvPolynomial.smul_eq_C_mul, ← Ideal.Quotient.mkₐ_eq_mk k,
    map_smul, Ideal.Quotient.mkₐ_eq_mk]

private theorem pow_top_ne_zero_of_isStrongLefschetzElem {k : Type*} [Field k] {n : ℕ}
    {b : Fin n → k}
    (hb : IsStrongLefschetzElem k (quadraticGrading k n) (quadraticLinearFormClass b)) :
    quadraticLinearFormClass b ^ n ≠ 0 := by
  rw [isStrongLefschetzElem_def] at hb; obtain ⟨hℓ, hmax⟩ := hb
  have hfin0 : Module.finrank k (quadraticGrading k n 0) = 1 := by
    rw [← hilbertFunction_def, hilbertFunction_quadratic, Nat.choose_zero_right]
  have hfinn : Module.finrank k (quadraticGrading k n (0 + n)) = 1 := by
    rw [Nat.zero_add, ← hilbertFunction_def, hilbertFunction_quadratic, Nat.choose_self]
  have h0n := (LinearMap.hasMaximalRank_iff_injective_or_surjective _).mp (hmax 0 n)
  have hinj : Function.Injective (GradedAlgebra.mulPowLinearMap (quadraticGrading k n) hℓ 0 n) :=
    h0n.elim id fun hsurj ↦
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hfin0.trans hfinn.symm)).mpr hsurj
  have _ : Nontrivial (QuadraticCIQuotient k n) :=
    nontrivial_monomialCIQuotient (fun _ : Fin n ↦ (by omega : 1 ≤ 2))
  let one0 : quadraticGrading k n 0 := ⟨1, SetLike.one_mem_graded (quadraticGrading k n)⟩
  have hone_ne : one0 ≠ 0 := fun h0 ↦ one_ne_zero (congrArg Subtype.val h0)
  exact fun hpow0 ↦ hone_ne (hinj (Subtype.ext (by simp [one0, hpow0])))

private noncomputable def scalePolyHom {k : Type*} [CommRing k] {n : ℕ} (c : Fin n → k) :
    MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k :=
  MvPolynomial.aeval fun j ↦ MvPolynomial.C (c j) * MvPolynomial.X j
private theorem scalePolyHom_comp {k : Type*} [CommRing k] {n : ℕ} (c₁ c₂ : Fin n → k) :
    (scalePolyHom c₁).comp (scalePolyHom c₂) = scalePolyHom (fun j ↦ c₁ j * c₂ j) := by
  apply MvPolynomial.algHom_ext; intro j
  simp only [AlgHom.coe_comp, Function.comp_apply, scalePolyHom, map_mul, MvPolynomial.aeval_X,
    MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]; ring
private theorem scalePolyHom_one {k : Type*} [CommRing k] {n : ℕ} :
    scalePolyHom (fun _ : Fin n ↦ (1 : k)) = AlgHom.id k (MvPolynomial (Fin n) k) := by
  apply MvPolynomial.algHom_ext; intro j; simp [scalePolyHom]
private theorem isHomogeneous_scalePolyHom {k : Type*} [CommRing k] {n d : ℕ} (c : Fin n → k)
    {f : MvPolynomial (Fin n) k} (hf : f.IsHomogeneous d) :
    (scalePolyHom c f).IsHomogeneous d := by
  classical
  have hmem : f ∈ AddMonoidAlgebra.supported k k {m : Fin n →₀ ℕ | m.degree = d} := by
    rw [← MvPolynomial.homogeneousSubmodule_eq_finsupp_supported]; exact hf
  rw [f.as_sum, map_sum]; refine MvPolynomial.IsHomogeneous.sum _ _ _ fun m hm ↦ ?_
  have hdeg : m.degree = d := (AddMonoidAlgebra.mem_supported.mp hmem) hm
  have hmon : scalePolyHom c (MvPolynomial.monomial m (f.coeff m)) =
      MvPolynomial.monomial m (f.coeff m * ∏ j ∈ m.support, c j ^ m j) := by
    simp only [scalePolyHom, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
    rw [Finsupp.prod, Finset.prod_congr rfl fun j _ ↦ mul_pow (MvPolynomial.C (c j))
      (MvPolynomial.X j) (m j), Finset.prod_mul_distrib,
      Finset.prod_congr rfl fun j _ ↦ (map_pow MvPolynomial.C (c j) (m j)).symm,
      ← map_prod MvPolynomial.C, ← mul_assoc, ← MvPolynomial.C_mul,
      MvPolynomial.prod_X_pow, MvPolynomial.C_mul_monomial, mul_one]
    apply congrArg (fun e ↦ MvPolynomial.monomial e _); ext j
    by_cases hj : j ∈ m.support
    · exact Finsupp.indicator_of_mem hj _
    · rw [Finsupp.indicator_of_notMem hj]; exact (Finsupp.notMem_support_iff.mp hj).symm
  rw [hmon]; exact MvPolynomial.isHomogeneous_monomial _ hdeg
private theorem map_quadraticIdeal_le_scalePolyHom {k : Type*} [CommRing k] {n : ℕ}
    (c : Fin n → k) :
    Ideal.map (scalePolyHom c).toRingHom (quadraticIdeal k n) ≤ quadraticIdeal k n := by
  change Ideal.map (scalePolyHom c).toRingHom (monomialCIIdeal k (fun _ : Fin n ↦ 2)) ≤ _
  rw [monomialCIIdeal_def, Ideal.map_span, Ideal.span_le]; rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
  change scalePolyHom c (MvPolynomial.X j ^ 2) ∈ quadraticIdeal k n
  simp only [scalePolyHom, map_pow, MvPolynomial.aeval_X, mul_pow]
  exact Ideal.mul_mem_left _ _ (X_pow_mem_monomialCIIdeal k (fun _ : Fin n ↦ 2) j)
private noncomputable def scaleQuotHom {k : Type*} [CommRing k] {n : ℕ} (c : Fin n → k) :
    QuadraticCIQuotient k n →ₐ[k] QuadraticCIQuotient k n :=
  Ideal.Quotient.liftₐ (quadraticIdeal k n)
    ((Ideal.Quotient.mkₐ k (quadraticIdeal k n)).comp (scalePolyHom c)) fun f hf ↦ by
      rw [AlgHom.coe_comp, Function.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
        Ideal.Quotient.eq_zero_iff_mem]
      exact map_quadraticIdeal_le_scalePolyHom c (Ideal.mem_map_of_mem _ hf)
private theorem scaleQuotHom_mk {k : Type*} [CommRing k] {n : ℕ} (c : Fin n → k)
    (f : MvPolynomial (Fin n) k) :
    scaleQuotHom c (Ideal.Quotient.mk (quadraticIdeal k n) f) =
      Ideal.Quotient.mk (quadraticIdeal k n) (scalePolyHom c f) := rfl
private theorem scaleQuotHom_comp {k : Type*} [CommRing k] {n : ℕ} (c₁ c₂ : Fin n → k) :
    (scaleQuotHom c₁).comp (scaleQuotHom c₂) = scaleQuotHom (fun j ↦ c₁ j * c₂ j) := by
  ext x; obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  change scaleQuotHom c₁ (scaleQuotHom c₂ (Ideal.Quotient.mk (quadraticIdeal k n) f)) = _
  rw [scaleQuotHom_mk, scaleQuotHom_mk, scaleQuotHom_mk, ← AlgHom.comp_apply, scalePolyHom_comp]
private theorem scaleQuotHom_mem_grade {k : Type*} [CommRing k] {n d : ℕ} (c : Fin n → k)
    {x : QuadraticCIQuotient k n} (hx : x ∈ quadraticGrading k n d) :
    scaleQuotHom c x ∈ quadraticGrading k n d := by
  obtain ⟨f, hf, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff
    (MvPolynomial.homogeneousSubmodule (Fin n) k) (quadraticIdeal k n)).mp hx
  rw [MvPolynomial.mem_homogeneousSubmodule] at hf; rw [scaleQuotHom_mk]
  exact TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _ (isHomogeneous_scalePolyHom c hf)
private noncomputable def scaleGradeLinearEquiv {k : Type*} [Field k] {n : ℕ} {c : Fin n → k}
    (hc : ∀ j : Fin n, c j ≠ 0) (d : ℕ) :
    quadraticGrading k n d ≃ₗ[k] quadraticGrading k n d where
  toFun x := ⟨scaleQuotHom c x.1, scaleQuotHom_mem_grade c x.2⟩
  map_add' x y := Subtype.ext (map_add (scaleQuotHom c) x.1 y.1)
  map_smul' r x := Subtype.ext (map_smul (scaleQuotHom c) r x.1)
  invFun x := ⟨scaleQuotHom (fun j ↦ (c j)⁻¹) x.1, scaleQuotHom_mem_grade _ x.2⟩
  left_inv x := by
    ext1; change ((scaleQuotHom fun j ↦ (c j)⁻¹).comp (scaleQuotHom c)) x.1 = x.1
    rw [scaleQuotHom_comp, show (fun j : Fin n ↦ (c j)⁻¹ * c j) = fun _ ↦ 1 from
      funext fun j ↦ inv_mul_cancel₀ (hc j)]
    obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective x.1
    rw [← hf, scaleQuotHom_mk, scalePolyHom_one, AlgHom.id_apply]
  right_inv x := by
    ext1; change ((scaleQuotHom c).comp (scaleQuotHom fun j ↦ (c j)⁻¹)) x.1 = x.1
    rw [scaleQuotHom_comp, show (fun j : Fin n ↦ c j * (c j)⁻¹) = fun _ ↦ 1 from
      funext fun j ↦ mul_inv_cancel₀ (hc j)]
    obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective x.1
    rw [← hf, scaleQuotHom_mk, scalePolyHom_one, AlgHom.id_apply]

private theorem isStrongLefschetzElem_of_scale {k : Type*} [Field k] {n : ℕ}
    {a b : Fin n → k} (ha : ∀ j : Fin n, a j ≠ 0)
    (hb : IsStrongLefschetzElem k (quadraticGrading k n) (quadraticLinearFormClass b)) :
    IsStrongLefschetzElem k (quadraticGrading k n) (quadraticLinearFormClass a) := by
  have hpow_ne := pow_top_ne_zero_of_isStrongLefschetzElem hb
  have hprod_ne : ∏ j : Fin n, b j ≠ 0 := fun h0 ↦
    hpow_ne (by rw [quadraticLinearFormClass_pow_top, h0, zero_smul, smul_zero])
  have hb_ne : ∀ j : Fin n, b j ≠ 0 := fun j hj0 ↦
    hprod_ne (Finset.prod_eq_zero (Finset.mem_univ j) hj0)
  let c : Fin n → k := fun j ↦ a j * (b j)⁻¹
  have hc : ∀ j : Fin n, c j ≠ 0 := fun j ↦ mul_ne_zero (ha j) (inv_ne_zero (hb_ne j))
  have hmap_b : scaleQuotHom c (quadraticLinearFormClass b) = quadraticLinearFormClass a := by
    rw [quadraticLinearFormClass_def, quadraticLinearFormClass_def, scaleQuotHom_mk,
      quadraticLinearForm_def, quadraticLinearForm_def, map_sum]
    refine congrArg (Ideal.Quotient.mk (quadraticIdeal k n)) (Finset.sum_congr rfl fun j _ ↦ ?_)
    simp only [scalePolyHom, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      MvPolynomial.algebraMap_eq]
    rw [← mul_assoc, ← MvPolynomial.C_mul, show b j * c j = a j by
      dsimp [c]; rw [mul_comm, mul_assoc, inv_mul_cancel₀ (hb_ne j), mul_one]]
  rw [isStrongLefschetzElem_iff_injective_or_surjective] at hb ⊢; obtain ⟨hℓb, hmaxb⟩ := hb
  refine ⟨quadraticLinearFormClass_mem_one a, fun i s ↦ ?_⟩
  let e_i := scaleGradeLinearEquiv hc i; let e_is := scaleGradeLinearEquiv hc (i + s)
  have hconj : GradedAlgebra.mulPowLinearMap (quadraticGrading k n)
        (quadraticLinearFormClass_mem_one a) i s =
      e_is.toLinearMap.comp ((GradedAlgebra.mulPowLinearMap (quadraticGrading k n) hℓb i s).comp
        e_i.symm.toLinearMap) := by
    ext x; simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      GradedAlgebra.coe_mulPowLinearMap]
    change quadraticLinearFormClass a ^ s * x.1 =
      scaleQuotHom c (quadraticLinearFormClass b ^ s * (e_i.symm x).1)
    have hex : scaleQuotHom c (e_i.symm x).1 = x.1 := congrArg Subtype.val (e_i.apply_symm_apply x)
    rw [map_mul, map_pow, hmap_b, hex]
  rw [hconj]
  exact (hmaxb i s).imp (fun h ↦ e_is.injective.comp (h.comp e_i.symm.injective))
    (fun h ↦ e_is.surjective.comp (h.comp e_i.symm.surjective))

/-- General-linear-form maximal-rank characterization: for any linear form `ℓ = ∑ a_j x_j` with
all coefficients `a_j ≠ 0`, `QuadraticCIQuotient k n` has the strong Lefschetz property if and only
if `M_i^t` has maximal rank for all `0 ≤ i ≤ n` and `0 ≤ t ≤ n - i`, if and only if `M_i^{n - 2i}`
has maximal rank for all `2 * i < n`. -/
theorem proposition_3_3_general {k : Type*} [Field k] {n : ℕ} {a : Fin n → k}
    (ha : ∀ j : Fin n, a j ≠ 0) :
    (HasStrongLefschetzProperty k (quadraticGrading k n) ↔
      ∀ i ≤ n, ∀ t ≤ n - i, HasMaximalMatrixRank (quadraticMulPowMatrix k a i t)) ∧
    ((∀ i ≤ n, ∀ t ≤ n - i, HasMaximalMatrixRank (quadraticMulPowMatrix k a i t)) ↔
      ∀ i, 2 * i < n → HasMaximalMatrixRank (quadraticMulPowMatrix k a i (n - 2 * i))) := by
  have hprop := proposition_3_3 a
  refine ⟨?_, hprop.2⟩
  rw [← hprop.1, hasStrongLefschetzProperty_def]
  refine ⟨?_, fun h ↦ ⟨quadraticLinearFormClass a, h⟩⟩
  rintro ⟨ℓ, hℓ⟩
  have hℓ1 : ℓ ∈ quadraticGrading k n 1 := by rw [isStrongLefschetzElem_def] at hℓ; exact hℓ.1
  obtain ⟨b, rfl⟩ := exists_quadraticLinearFormClass_of_mem_one hℓ1
  exact isStrongLefschetzElem_of_scale ha hℓ

end LinearFormsAndMatrices

/-! ### 3. Basis decomposition and the `2 × 2` block recursion for `M_i^t` -/

section BlockRecursion

private theorem last_notMem_image_castSucc {m : ℕ} (s : Finset (Fin m)) :
    Fin.last m ∉ s.image Fin.castSucc := by
  simp only [Finset.mem_image, not_exists, not_and]
  exact fun x _ hx ↦ (Fin.castSucc_lt_last x).ne hx
private theorem filter_castSucc_image_castSucc {m : ℕ} (s : Finset (Fin m)) :
    (Finset.univ.filter fun x : Fin m ↦ x.castSucc ∈ s.image Fin.castSucc) = s := by
  ext x; simp [Fin.castSucc_inj]
private theorem filter_castSucc_insert_last {m : ℕ} (s : Finset (Fin m)) :
    (Finset.univ.filter fun x : Fin m ↦
      x.castSucc ∈ insert (Fin.last m) (s.image Fin.castSucc)) = s := by
  ext x; simp [Fin.castSucc_inj]
private theorem image_castSucc_filter_of_last_notMem {m : ℕ} {t : Finset (Fin (m + 1))}
    (ht : Fin.last m ∉ t) :
    (Finset.univ.filter fun x : Fin m ↦ x.castSucc ∈ t).image Fin.castSucc = t := by
  ext y; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hx, fun hy ↦ ?_⟩
  have hne : y ≠ Fin.last m := fun h ↦ ht (h ▸ hy)
  exact ⟨y.castPred hne, by simpa using hy, Fin.castSucc_castPred y hne⟩
private theorem image_castSucc_filter_of_last_mem {m : ℕ} {t : Finset (Fin (m + 1))} :
    (Finset.univ.filter fun x : Fin m ↦ x.castSucc ∈ t).image Fin.castSucc =
      t.erase (Fin.last m) := by
  ext y
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨hxy ▸ (Fin.castSucc_lt_last x).ne, hxy ▸ hx⟩, fun ⟨hne, hy⟩ ↦
    ⟨y.castPred hne, by simpa using hy, Fin.castSucc_castPred y hne⟩⟩

/-- Bijection splitting `QuadraticColexIdx (m + 1) (r + 1)` into degree-`(r + 1)` subsets of
`Fin m` (not containing `Fin.last m`) and degree-`r` subsets of `Fin m` with `Fin.last m` adjoined.
-/
def quadraticColexSplitEquiv (m r : ℕ) :
    QuadraticColexIdx m (r + 1) ⊕ QuadraticColexIdx m r ≃
      QuadraticColexIdx (m + 1) (r + 1) where
  toFun
    | Sum.inl s => ⟨toColex ((ofColex s.1).image Fin.castSucc), by
        rw [ofColex_toColex, Finset.card_image_of_injective _ (Fin.castSucc_injective m), s.2]⟩
    | Sum.inr s => ⟨toColex (insert (Fin.last m) ((ofColex s.1).image Fin.castSucc)), by
        rw [ofColex_toColex, Finset.card_insert_of_notMem (last_notMem_image_castSucc _),
          Finset.card_image_of_injective _ (Fin.castSucc_injective m), s.2]⟩
  invFun u :=
    if h : Fin.last m ∈ ofColex u.1 then
      Sum.inr ⟨toColex (Finset.univ.filter fun x : Fin m ↦ x.castSucc ∈ ofColex u.1), by
        have hcard := congrArg Finset.card (image_castSucc_filter_of_last_mem (t := ofColex u.1))
        rw [Finset.card_image_of_injective _ (Fin.castSucc_injective m),
          Finset.card_erase_of_mem h, u.2] at hcard; simpa using hcard⟩
    else
      Sum.inl ⟨toColex (Finset.univ.filter fun x : Fin m ↦ x.castSucc ∈ ofColex u.1), by
        have hcard := congrArg Finset.card (image_castSucc_filter_of_last_notMem h)
        rw [Finset.card_image_of_injective _ (Fin.castSucc_injective m), u.2] at hcard
        simpa using hcard⟩
  left_inv
    | Sum.inl s => by
      dsimp only; split_ifs with h
      · exact absurd (by simpa only [ofColex_toColex] using h)
          (last_notMem_image_castSucc (ofColex s.1))
      · congr 1; apply Subtype.ext; change toColex _ = s.1
        rw [← ofColex_inj, ofColex_toColex, ofColex_toColex, filter_castSucc_image_castSucc]
    | Sum.inr s => by
      dsimp only; split_ifs with h
      · congr 1; apply Subtype.ext; change toColex _ = s.1
        rw [← ofColex_inj, ofColex_toColex, ofColex_toColex, filter_castSucc_insert_last]
      · exact absurd (Finset.mem_insert_self _ _) (by simpa only [ofColex_toColex] using h)
  right_inv u := by
    by_cases h : Fin.last m ∈ ofColex u.1 <;> simp only [h, ↓reduceDIte] <;> apply Subtype.ext
    · rw [← ofColex_inj, ofColex_toColex, ofColex_toColex, image_castSucc_filter_of_last_mem,
        Finset.insert_erase h]
    · rw [← ofColex_inj, ofColex_toColex, ofColex_toColex, image_castSucc_filter_of_last_notMem h]
@[simp]
private theorem quadraticColexSplitEquiv_inl {m r : ℕ} (s : QuadraticColexIdx m (r + 1)) :
    ofColex (quadraticColexSplitEquiv m r (Sum.inl s)).1 = (ofColex s.1).image Fin.castSucc := rfl
@[simp]
private theorem quadraticColexSplitEquiv_inr {m r : ℕ} (s : QuadraticColexIdx m r) :
    ofColex (quadraticColexSplitEquiv m r (Sum.inr s)).1 =
      insert (Fin.last m) ((ofColex s.1).image Fin.castSucc) := rfl
private theorem colex_image_castSucc_lt_insert_last {m : ℕ} (s₁ s₂ : Finset (Fin m)) :
    toColex (s₁.image Fin.castSucc) < toColex (insert (Fin.last m) (s₂.image Fin.castSucc)) := by
  rw [Finset.Colex.toColex_lt_toColex_iff_exists_forall_lt]
  refine ⟨Fin.last m, Finset.mem_insert_self _ _, last_notMem_image_castSucc _, fun b hb _ ↦ ?_⟩
  obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hb; exact Fin.castSucc_lt_last z

/-- Order isomorphism `QuadraticColexIdx m (r + 1) ⊕ₗ QuadraticColexIdx m r ≃o
QuadraticColexIdx (m + 1) (r + 1)` showing that the colexicographic order lists all subsets without
`Fin.last m` before all subsets containing `Fin.last m`. -/
def quadraticColexSplitOrderIso (m r : ℕ) :
    QuadraticColexIdx m (r + 1) ⊕ₗ QuadraticColexIdx m r ≃o
      QuadraticColexIdx (m + 1) (r + 1) where
  toEquiv := ofLex.trans (quadraticColexSplitEquiv m r)
  map_rel_iff' := by
    have hcs : StrictMono (Fin.castSucc (n := m)) := fun _ _ h ↦ h
    intro x y; induction x with | h x => induction y with | h y =>
    rcases x with s₁ | s₁ <;> rcases y with s₂ | s₂
    · rw [Sum.Lex.inl_le_inl_iff]
      change toColex ((ofColex s₁.1).image Fin.castSucc) ≤
        toColex ((ofColex s₂.1).image Fin.castSucc) ↔ s₁.1 ≤ s₂.1
      rw [Finset.Colex.toColex_image_le_toColex_image hcs, toColex_ofColex, toColex_ofColex]
    · exact ⟨fun _ ↦ Sum.Lex.inl_le_inr s₁ s₂, fun _ ↦
        (colex_image_castSucc_lt_insert_last (ofColex s₁.1) (ofColex s₂.1)).le⟩
    · exact ⟨fun hle ↦ absurd hle
        (not_le_of_gt (colex_image_castSucc_lt_insert_last (ofColex s₂.1) (ofColex s₁.1))),
        fun h ↦ absurd h Sum.Lex.not_inr_le_inl⟩
    · rw [Sum.Lex.inr_le_inr_iff]
      change toColex (insert (Fin.last m) ((ofColex s₁.1).image Fin.castSucc)) ≤
        toColex (insert (Fin.last m) ((ofColex s₂.1).image Fin.castSucc)) ↔ s₁.1 ≤ s₂.1
      have hu₁ : ({Fin.last m} : Finset (Fin (m + 1))) ⊆
          insert (Fin.last m) ((ofColex s₁.1).image Fin.castSucc) :=
        Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)
      have hu₂ : ({Fin.last m} : Finset (Fin (m + 1))) ⊆
          insert (Fin.last m) ((ofColex s₂.1).image Fin.castSucc) :=
        Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)
      rw [← Finset.Colex.toColex_sdiff_le_toColex_sdiff hu₁ hu₂,
        Finset.sdiff_singleton_eq_erase, Finset.sdiff_singleton_eq_erase,
        Finset.erase_insert (last_notMem_image_castSucc _),
        Finset.erase_insert (last_notMem_image_castSucc _),
        Finset.Colex.toColex_image_le_toColex_image hcs, toColex_ofColex, toColex_ofColex]

private noncomputable def castSuccQuotAlgHom (k : Type*) [CommRing k] (m : ℕ) :
    QuadraticCIQuotient k m →ₐ[k] QuadraticCIQuotient k (m + 1) :=
  Ideal.Quotient.liftₐ (quadraticIdeal k m)
    ((Ideal.Quotient.mkₐ k (quadraticIdeal k (m + 1))).comp (MvPolynomial.rename Fin.castSucc))
    fun f hf ↦ by
      rw [AlgHom.coe_comp, Function.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
        Ideal.Quotient.eq_zero_iff_mem]
      have hle : Ideal.map (MvPolynomial.rename (Fin.castSucc (n := m))).toRingHom
          (monomialCIIdeal k (fun _ : Fin m ↦ 2)) ≤ quadraticIdeal k (m + 1) := by
        rw [monomialCIIdeal_def, Ideal.map_span, Ideal.span_le]; rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
        change (MvPolynomial.rename Fin.castSucc) (MvPolynomial.X j ^ 2) ∈ quadraticIdeal k (m + 1)
        rw [map_pow, MvPolynomial.rename_X]
        exact X_pow_mem_monomialCIIdeal k (fun _ : Fin (m + 1) ↦ 2) j.castSucc
      exact hle (Ideal.mem_map_of_mem _ hf)
private theorem castSuccQuotAlgHom_mk {k : Type*} [CommRing k] {m : ℕ}
    (f : MvPolynomial (Fin m) k) :
    castSuccQuotAlgHom k m (Ideal.Quotient.mk (quadraticIdeal k m) f) =
      Ideal.Quotient.mk (quadraticIdeal k (m + 1)) (MvPolynomial.rename Fin.castSucc f) := rfl
private theorem castSuccQuotAlgHom_basis {k : Type*} [CommRing k] {m r : ℕ}
    (s : QuadraticColexIdx m r) :
    castSuccQuotAlgHom k m (quadraticColexBasis k m r s : QuadraticCIQuotient k m) =
      Ideal.Quotient.mk (quadraticIdeal k (m + 1))
        (∏ j ∈ (ofColex s.1).image Fin.castSucc, MvPolynomial.X j) := by
  rw [quadraticColexBasis_apply, castSuccQuotAlgHom_mk, map_prod,
    Finset.prod_image fun _ _ _ _ h ↦ Fin.castSucc_injective m h]; simp only [MvPolynomial.rename_X]
private theorem quadraticLinearFormClass_succ_pow {k : Type*} [CommRing k] {m : ℕ}
    (a : Fin (m + 1) → k) (t : ℕ) :
    quadraticLinearFormClass a ^ (t + 1) =
      castSuccQuotAlgHom k m (quadraticLinearFormClass (a ∘ Fin.castSucc)) ^ (t + 1) +
        (a (Fin.last m) * ((t + 1 : ℕ) : k)) •
          (castSuccQuotAlgHom k m (quadraticLinearFormClass (a ∘ Fin.castSucc)) ^ t *
            Ideal.Quotient.mk (quadraticIdeal k (m + 1)) (MvPolynomial.X (Fin.last m))) := by
  have hsplit : quadraticLinearFormClass a =
      castSuccQuotAlgHom k m (quadraticLinearFormClass (a ∘ Fin.castSucc)) +
        a (Fin.last m) •
          Ideal.Quotient.mk (quadraticIdeal k (m + 1)) (MvPolynomial.X (Fin.last m)) := by
    rw [quadraticLinearFormClass_def, quadraticLinearFormClass_def, castSuccQuotAlgHom_mk,
      quadraticLinearForm_def, quadraticLinearForm_def, Fin.sum_univ_castSucc, map_add, map_sum,
      map_sum, map_sum]; congr 1
    · exact Finset.sum_congr rfl fun j _ ↦ by simp
    · rw [← MvPolynomial.smul_eq_C_mul, ← Ideal.Quotient.mkₐ_eq_mk k, map_smul,
        Ideal.Quotient.mkₐ_eq_mk]
  have hz : (a (Fin.last m) •
      Ideal.Quotient.mk (quadraticIdeal k (m + 1)) (MvPolynomial.X (Fin.last m))) ^ 2 = 0 := by
    rw [Algebra.smul_def, mul_pow, mk_X_sq_eq_zero, mul_zero]
  rw [hsplit, add_pow_succ_of_sq_eq_zero _ _ hz, nsmul_eq_mul]; congr 1
  simp only [Algebra.smul_def, map_mul, map_add, map_one, map_natCast, Nat.cast_add, Nat.cast_one]
  ring

/-- Additive-index `2 × 2` block recursion for `M_{i+1}^{t+1}` along `quadraticColexSplitEquiv`. -/
theorem quadraticMulPowMatrix_split {k : Type*} [Field k] {m : ℕ} (a : Fin (m + 1) → k)
    (i t : ℕ) :
    (quadraticMulPowMatrix k a (i + 1) (t + 1)).reindex
        (quadraticColexSplitEquiv m ((i + 1) + t)).symm
        (quadraticColexSplitEquiv m i).symm =
      Matrix.fromBlocks
        (quadraticMulPowMatrix k (a ∘ Fin.castSucc) (i + 1) (t + 1))
        0
        ((a (Fin.last m) * ((t + 1 : ℕ) : k)) •
          quadraticMulPowMatrix k (a ∘ Fin.castSucc) (i + 1) t)
        ((quadraticMulPowMatrix k (a ∘ Fin.castSucc) i (t + 1)).reindex
          (quadraticColexIdxCongr (Nat.add_right_comm i t 1)).toEquiv (Equiv.refl _)) := by
  let bCol := (quadraticColexBasis k (m + 1) (i + 1)).reindex (quadraticColexSplitEquiv m i).symm
  let bRow := (quadraticColexBasis k (m + 1) ((i + 1) + (t + 1))).reindex
    (quadraticColexSplitEquiv m ((i + 1) + t)).symm
  rw [quadraticMulPowMatrix_def,
    ← toMatrix_reindex_bases (quadraticColexBasis k (m + 1) (i + 1))
      (quadraticColexBasis k (m + 1) ((i + 1) + (t + 1))),
    toMatrix_eq_iff_coe_apply_eq_sum bCol bRow]
  let b : Fin m → k := a ∘ Fin.castSucc
  let xLast : QuadraticCIQuotient k (m + 1) :=
    Ideal.Quotient.mk (quadraticIdeal k (m + 1)) (MvPolynomial.X (Fin.last m))
  have hxLast_sq : xLast ^ 2 = 0 := mk_X_sq_eq_zero k (Fin.last m)
  have hb_inl (d : ℕ) (r : QuadraticColexIdx m (d + 1)) :
      (((quadraticColexBasis k (m + 1) (d + 1)).reindex (quadraticColexSplitEquiv m d).symm)
          (Sum.inl r) : QuadraticCIQuotient k (m + 1)) =
        castSuccQuotAlgHom k m (quadraticColexBasis k m (d + 1) r : QuadraticCIQuotient k m) := by
    rw [Module.Basis.reindex_apply, Equiv.symm_symm, quadraticColexBasis_apply,
      quadraticColexSplitEquiv_inl, ← castSuccQuotAlgHom_basis]
  have hb_inr (d : ℕ) (r : QuadraticColexIdx m d) :
      (((quadraticColexBasis k (m + 1) (d + 1)).reindex (quadraticColexSplitEquiv m d).symm)
          (Sum.inr r) : QuadraticCIQuotient k (m + 1)) =
        castSuccQuotAlgHom k m (quadraticColexBasis k m d r : QuadraticCIQuotient k m) * xLast := by
    rw [Module.Basis.reindex_apply, Equiv.symm_symm, quadraticColexBasis_apply,
      quadraticColexSplitEquiv_inr, Finset.prod_insert (last_notMem_image_castSucc _),
      map_mul, ← castSuccQuotAlgHom_basis, mul_comm]
  have hbRow_inl (r : QuadraticColexIdx m ((i + 1) + (t + 1))) :
      (bRow (Sum.inl r) : QuadraticCIQuotient k (m + 1)) =
        castSuccQuotAlgHom k m
          (quadraticColexBasis k m ((i + 1) + (t + 1)) r : QuadraticCIQuotient k m) :=
    hb_inl ((i + 1) + t) r
  have hbRow_inr (r : QuadraticColexIdx m ((i + 1) + t)) :
      (bRow (Sum.inr r) : QuadraticCIQuotient k (m + 1)) =
        castSuccQuotAlgHom k m
          (quadraticColexBasis k m ((i + 1) + t) r : QuadraticCIQuotient k m) * xLast :=
    hb_inr ((i + 1) + t) r
  have hmul_sub (d p : ℕ) (s : QuadraticColexIdx m d) :
      castSuccQuotAlgHom k m (quadraticLinearFormClass b) ^ p *
          castSuccQuotAlgHom k m (quadraticColexBasis k m d s : QuadraticCIQuotient k m) =
        ∑ r : QuadraticColexIdx m (d + p),
          quadraticMulPowMatrix k b d p r s •
            castSuccQuotAlgHom k m
              (quadraticColexBasis k m (d + p) r : QuadraticCIQuotient k m) := by
    have hs := (toMatrix_eq_iff_coe_apply_eq_sum (quadraticColexBasis k m d)
      (quadraticColexBasis k m (d + p)) _ (quadraticMulPowMatrix k b d p)).mp
      (quadraticMulPowMatrix_def k b d p).symm s
    rw [GradedAlgebra.coe_mulPowLinearMap] at hs
    simpa only [map_mul, map_pow, map_sum, map_smul] using congrArg (castSuccQuotAlgHom k m) hs
  rintro (s | s)
  · rw [GradedAlgebra.coe_mulPowLinearMap, hb_inl i s, quadraticLinearFormClass_succ_pow,
      Fintype.sum_sum_type]
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, hbRow_inl, hbRow_inr,
      Matrix.smul_apply, smul_eq_mul]
    rw [add_mul, hmul_sub (i + 1) (t + 1) s]; congr 1
    have hcomm :
        (a (Fin.last m) * ((t + 1 : ℕ) : k)) •
            (castSuccQuotAlgHom k m (quadraticLinearFormClass b) ^ t * xLast) *
          castSuccQuotAlgHom k m (quadraticColexBasis k m (i + 1) s : QuadraticCIQuotient k m) =
        (a (Fin.last m) * ((t + 1 : ℕ) : k)) •
          ((castSuccQuotAlgHom k m (quadraticLinearFormClass b) ^ t *
            castSuccQuotAlgHom k m (quadraticColexBasis k m (i + 1) s : QuadraticCIQuotient k m)) *
            xLast) := by simp only [Algebra.smul_def]; ring
    rw [hcomm, hmul_sub (i + 1) t s, Finset.sum_mul, Finset.smul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [smul_mul_assoc, smul_smul]
  · rw [GradedAlgebra.coe_mulPowLinearMap, hb_inr i s, quadraticLinearFormClass_succ_pow,
      Fintype.sum_sum_type]
    simp only [Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
      zero_smul, Finset.sum_const_zero, zero_add, hbRow_inr]
    have hkill : (a (Fin.last m) * ((t + 1 : ℕ) : k)) •
        (castSuccQuotAlgHom k m (quadraticLinearFormClass b) ^ t * xLast) *
          (castSuccQuotAlgHom k m (quadraticColexBasis k m i s : QuadraticCIQuotient k m) * xLast) =
        0 := by
      rw [Algebra.smul_def]
      calc
        _ = algebraMap k _ (a (Fin.last m) * ((t + 1 : ℕ) : k)) *
              castSuccQuotAlgHom k m (quadraticLinearFormClass b) ^ t *
              castSuccQuotAlgHom k m (quadraticColexBasis k m i s : QuadraticCIQuotient k m) *
              (xLast ^ 2) := by ring
        _ = 0 := by rw [hxLast_sq, mul_zero]
    rw [add_mul, hkill, add_zero, ← mul_assoc, hmul_sub i (t + 1) s, Finset.sum_mul]
    let ec := (quadraticColexIdxCongr (n := m) (Nat.add_right_comm i t 1)).toEquiv
    rw [← ec.sum_comp]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hrr : ec.symm (ec r) = r := ec.symm_apply_apply r
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm, Equiv.refl_apply, hrr,
      smul_mul_assoc]
    congr 2; rw [castSuccQuotAlgHom_basis, castSuccQuotAlgHom_basis]; rfl

/-- **`2 × 2` block recursion for `M_i^t`**: for `1 ≤ i` and `1 ≤ t` (in particular for
`1 ≤ i ≤ m` and `1 ≤ t ≤ m + 1 - i`), reindexing `quadraticMulPowMatrix k a i t` along the
colexicographic basis splitting yields `[[M̄_i^t, 0], [a_{m+1} t M̄_i^{t-1}, M̄_{i-1}^t]]`. -/
theorem lemma_3_4 {k : Type*} [Field k] {m i t : ℕ} (hi1 : 1 ≤ i) (ht1 : 1 ≤ t)
    (a : Fin (m + 1) → k) :
    (quadraticMulPowMatrix k a i t).reindex
        ((quadraticColexIdxCongr (Nat.sub_add_cancel (by omega : 1 ≤ i + t)).symm).toEquiv.trans
          (quadraticColexSplitEquiv m (i + t - 1)).symm)
        ((quadraticColexIdxCongr (Nat.sub_add_cancel hi1).symm).toEquiv.trans
          (quadraticColexSplitEquiv m (i - 1)).symm) =
      Matrix.fromBlocks
        ((quadraticMulPowMatrix k (a ∘ Fin.castSucc) i t).reindex
          (quadraticColexIdxCongr (Nat.sub_add_cancel (by omega : 1 ≤ i + t)).symm).toEquiv
          (quadraticColexIdxCongr (Nat.sub_add_cancel hi1).symm).toEquiv)
        0
        ((a (Fin.last m) * (t : k)) •
          (quadraticMulPowMatrix k (a ∘ Fin.castSucc) i (t - 1)).reindex
            (quadraticColexIdxCongr (by omega : i + (t - 1) = i + t - 1)).toEquiv
            (quadraticColexIdxCongr (Nat.sub_add_cancel hi1).symm).toEquiv)
        ((quadraticMulPowMatrix k (a ∘ Fin.castSucc) (i - 1) t).reindex
          (quadraticColexIdxCongr (by omega : (i - 1) + t = i + t - 1)).toEquiv
          (Equiv.refl _)) := by
  rcases i with _ | i'
  · omega
  rcases t with _ | t'
  · omega
  ext x y; exact congrFun (congrFun (quadraticMulPowMatrix_split a i' t') x) y

end BlockRecursion

/-! ### 4. Four-variable quadratic example and verified determinant formula -/

section FourVariableExample

/-- The `4 × 4` matrix `M_1^2` of multiplication by `(x_1 + x_2 + x_3 + x_4)^2 : A_1 →ₗ[k] A_3` in
`k[x_1, x_2, x_3, x_4] / (x_1^2, x_2^2, x_3^2, x_4^2)` with respect to the colexicographically
ordered square-free bases. -/
noncomputable def quadraticExampleMatrix (k : Type*) [Field k] : Matrix (Fin 4) (Fin 4) k :=
  (quadraticMulPowFinMatrix k (fun _ : Fin 4 ↦ (1 : k)) 1 2).reindex
    (finCongr (by decide : Nat.choose 4 (1 + 2) = 4))
    (finCongr (by decide : Nat.choose 4 1 = 4))
/-- Definitional formula for `quadraticExampleMatrix`. -/
theorem quadraticExampleMatrix_def (k : Type*) [Field k] :
    quadraticExampleMatrix k =
      (quadraticMulPowFinMatrix k (fun _ : Fin 4 ↦ (1 : k)) 1 2).reindex
        (finCongr (by decide : Nat.choose 4 (1 + 2) = 4))
        (finCongr (by decide : Nat.choose 4 1 = 4)) := rfl

private def colexFourOneFun : Fin 4 → QuadraticColexIdx 4 1 :=
  ![⟨toColex {0}, by decide⟩, ⟨toColex {1}, by decide⟩,
    ⟨toColex {2}, by decide⟩, ⟨toColex {3}, by decide⟩]
private noncomputable def colexFourOneOrderIso : Fin 4 ≃o QuadraticColexIdx 4 1 := by
  have hf : StrictMono colexFourOneFun := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | decide
  have hsurj : Function.Surjective colexFourOneFun :=
    ((Fintype.bijective_iff_injective_and_card colexFourOneFun).mpr
      ⟨hf.injective, by rw [Fintype.card_fin, card_quadraticColexIdx]; decide⟩).2
  exact OrderIso.ofSurjective (OrderEmbedding.ofStrictMono colexFourOneFun hf) hsurj
private def colexFourThreeFun : Fin 4 → QuadraticColexIdx 4 3 :=
  ![⟨toColex {0, 1, 2}, by decide⟩, ⟨toColex {0, 1, 3}, by decide⟩,
    ⟨toColex {0, 2, 3}, by decide⟩, ⟨toColex {1, 2, 3}, by decide⟩]
private noncomputable def colexFourThreeOrderIso : Fin 4 ≃o QuadraticColexIdx 4 3 := by
  have hf : StrictMono colexFourThreeFun := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | decide
  have hsurj : Function.Surjective colexFourThreeFun :=
    ((Fintype.bijective_iff_injective_and_card colexFourThreeFun).mpr
      ⟨hf.injective, by rw [Fintype.card_fin, card_quadraticColexIdx]; decide⟩).2
  exact OrderIso.ofSurjective (OrderEmbedding.ofStrictMono colexFourThreeFun hf) hsurj

/-- Explicit entries of the `4 × 4` matrix `M_1^2` of `× (x_1 + x_2 + x_3 + x_4)^2 : A_1 → A_3`:
`[[2, 2, 2, 0], [2, 2, 0, 2], [2, 0, 2, 2], [0, 2, 2, 2]]`. -/
theorem example_2_5_matrix (k : Type*) [Field k] :
    quadraticExampleMatrix k =
      Matrix.of ![![(2 : k), 2, 2, 0], ![2, 2, 0, 2], ![2, 0, 2, 2], ![0, 2, 2, 2]] := by
  have he1 : (Fin.castOrderIso (by decide : 4 = Nat.choose 4 1)).trans
      (quadraticColexOrderIsoFin 4 1) = colexFourOneOrderIso := Subsingleton.elim _ _
  have he3 : (Fin.castOrderIso (by decide : 4 = Nat.choose 4 (1 + 2))).trans
      (quadraticColexOrderIsoFin 4 (1 + 2)) = colexFourThreeOrderIso := Subsingleton.elim _ _
  have hmat : quadraticExampleMatrix k =
      LinearMap.toMatrix
        ((quadraticColexBasis k 4 1).reindex colexFourOneOrderIso.symm.toEquiv)
        ((quadraticColexBasis k 4 (1 + 2)).reindex colexFourThreeOrderIso.symm.toEquiv)
        (GradedAlgebra.mulPowLinearMap (quadraticGrading k 4)
          (quadraticLinearFormClass_mem_one (fun _ : Fin 4 ↦ (1 : k))) 1 2) := by
    rw [quadraticExampleMatrix_def, quadraticMulPowFinMatrix_eq_reindex, matrix_reindex_reindex,
      toMatrix_reindex_bases, ← quadraticMulPowMatrix_def]
    refine congrArg₂ (fun e₁ e₂ ↦ Matrix.reindex e₁ e₂ _) (Equiv.ext fun x ↦ ?_)
      (Equiv.ext fun x ↦ ?_)
    · exact DFunLike.congr_fun (congrArg OrderIso.symm he3) x
    · exact DFunLike.congr_fun (congrArg OrderIso.symm he1) x
  rw [hmat, toMatrix_eq_iff_coe_apply_eq_sum]
  let y (j : Fin 4) : QuadraticCIQuotient k 4 :=
    Ideal.Quotient.mk (quadraticIdeal k 4) (MvPolynomial.X j)
  have hy0 : y 0 ^ 2 = 0 := mk_X_sq_eq_zero k 0; have hy1 : y 1 ^ 2 = 0 := mk_X_sq_eq_zero k 1
  have hy2 : y 2 ^ 2 = 0 := mk_X_sq_eq_zero k 2; have hy3 : y 3 ^ 2 = 0 := mk_X_sq_eq_zero k 3
  have hℓ : quadraticLinearFormClass (fun _ : Fin 4 ↦ (1 : k)) = y 0 + y 1 + y 2 + y 3 := by
    rw [quadraticLinearFormClass_def, quadraticLinearForm_def, Fin.sum_univ_four]
    simp only [map_one, one_mul, map_add, y]
  have hb1 (j : Fin 4) :
      (((quadraticColexBasis k 4 1).reindex colexFourOneOrderIso.symm.toEquiv) j :
        QuadraticCIQuotient k 4) = y j := by
    rw [Module.Basis.reindex_apply]
    change (quadraticColexBasis k 4 1 (colexFourOneFun j) : QuadraticCIQuotient k 4) = y j
    rw [quadraticColexBasis_apply]; fin_cases j <;> simp [colexFourOneFun, y]
  have hb3 (r : Fin 4) :
      (((quadraticColexBasis k 4 3).reindex colexFourThreeOrderIso.symm.toEquiv) r :
        QuadraticCIQuotient k 4) =
        ![y 0 * y 1 * y 2, y 0 * y 1 * y 3, y 0 * y 2 * y 3, y 1 * y 2 * y 3] r := by
    rw [Module.Basis.reindex_apply]
    change (quadraticColexBasis k 4 3 (colexFourThreeFun r) : QuadraticCIQuotient k 4) = _
    rw [quadraticColexBasis_apply]
    fin_cases r <;>
      (simp only [colexFourThreeFun, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ofColex_toColex]
       rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
         map_mul, map_mul, ← mul_assoc])
  intro j
  rw [GradedAlgebra.coe_mulPowLinearMap, hℓ, hb1, Fin.sum_univ_four, hb3 0, hb3 1, hb3 2, hb3 3]
  fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Algebra.smul_def, map_ofNat, map_zero]
    linear_combination (y 0 + 2 * y 1 + 2 * y 2 + 2 * y 3) * hy0 + y 0 * hy1 + y 0 * hy2 + y 0 * hy3
  · simp only [Fin.mk_one, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Algebra.smul_def, map_ofNat, map_zero]
    linear_combination y 1 * hy0 + (2 * y 0 + y 1 + 2 * y 2 + 2 * y 3) * hy1 + y 1 * hy2 + y 1 * hy3
  · simp only [Fin.reduceFinMk, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Algebra.smul_def, map_ofNat, map_zero]
    linear_combination y 2 * hy0 + y 2 * hy1 + (2 * y 0 + 2 * y 1 + y 2 + 2 * y 3) * hy2 + y 2 * hy3
  · simp only [Fin.reduceFinMk, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Algebra.smul_def, map_ofNat, map_zero]
    linear_combination y 3 * hy0 + y 3 * hy1 + y 3 * hy2 + (2 * y 0 + 2 * y 1 + 2 * y 2 + y 3) * hy3

/-- Determinant of the `4 × 4` matrix `M_1^2`: `\det(M_1^2) = -2^4 \cdot 3 = -48` over any field
`k`. -/
theorem example_2_5_det (k : Type*) [Field k] :
    (quadraticExampleMatrix k).det = -(2 ^ 4 * 3 : k) := by
  let Mz : Matrix (Fin 4) (Fin 4) ℤ :=
    Matrix.of ![![2, 2, 2, 0], ![2, 2, 0, 2], ![2, 0, 2, 2], ![0, 2, 2, 2]]
  have hdet_z : Mz.det = -48 := by decide
  have hmap : quadraticExampleMatrix k = (Int.castRingHom k).mapMatrix Mz := by
    rw [example_2_5_matrix, RingHom.mapMatrix_apply]
    ext r c; fin_cases r <;> fin_cases c <;> simp [Mz]
  rw [hmap, ← RingHom.map_det, hdet_z]; norm_num
/-- Over `ℚ` (characteristic zero), `\det(M_1^2) = -48 ≠ -2^4 \cdot 3^2 = -144`. -/
theorem example_2_5_det_rat_ne_paper_value :
    (quadraticExampleMatrix ℚ).det ≠ -(2 ^ 4 * 3 ^ 2 : ℚ) := by
  rw [example_2_5_det]; norm_num

/-! ### 5. Strong Lefschetz theorem for quadratic monomial complete intersections -/

/-- Any positive natural number `m ≤ n` casts to a nonzero element of a field `k` whose
characteristic is `0` or strictly greater than `n`. -/
theorem natCast_ne_zero_of_pos_of_ringChar {k : Type*} [Field k] {m n : ℕ}
    (hm0 : 0 < m) (hmn : m ≤ n) (hchar : ringChar k = 0 ∨ n < ringChar k) : (m : k) ≠ 0 := by
  intro hm; have hdvd : ringChar k ∣ m := ringChar.dvd hm
  rcases hchar with h0 | hgt
  · rw [h0, zero_dvd_iff] at hdvd; omega
  · have hle : ringChar k ≤ m := Nat.le_of_dvd hm0 hdvd; omega
/-- `n!` casts to a nonzero element of a field `k` when `ringChar k = 0` or `n < ringChar k`. -/
theorem factorial_ne_zero_of_ringChar {k : Type*} [Field k] {n : ℕ}
    (hchar : ringChar k = 0 ∨ n < ringChar k) : (n.factorial : k) ≠ 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, Nat.cast_mul]
    exact mul_ne_zero (natCast_ne_zero_of_pos_of_ringChar (Nat.succ_pos n) le_rfl hchar)
      (ih (hchar.imp id fun h ↦ by omega))
/-- When `ringChar k = 0` or `4 < ringChar k`, multiplication by `(x_1 + x_2 + x_3 + x_4)^2` from
`A_1` to `A_3` in `QuadraticCIQuotient k 4` is bijective. -/
theorem example_2_5_bijective {k : Type*} [Field k] (hchar : ringChar k = 0 ∨ 4 < ringChar k) :
    Function.Bijective (GradedAlgebra.mulPowLinearMap (quadraticGrading k 4)
      (monomialCILefschetzElem_mem_one k (fun _ : Fin 4 ↦ 2)) 1 2) := by
  have h2 : (2 : k) ≠ 0 :=
    natCast_ne_zero_of_pos_of_ringChar (m := 2) (n := 4) (by omega) (by omega) hchar
  have h3 : (3 : k) ≠ 0 :=
    natCast_ne_zero_of_pos_of_ringChar (m := 3) (n := 4) (by omega) (by omega) hchar
  have hdet : (quadraticExampleMatrix k).det ≠ 0 := by
    rw [example_2_5_det]; exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 4 h2) h3)
  have hmax : HasMaximalMatrixRank (quadraticMulPowFinMatrix k (fun _ : Fin 4 ↦ (1 : k)) 1 2) := by
    rw [← hasMaximalMatrixRank_reindex (finCongr (by decide : Nat.choose 4 (1 + 2) = 4))
      (finCongr (by decide : Nat.choose 4 1 = 4)),
      ← quadraticExampleMatrix_def, hasMaximalMatrixRank_iff_det_ne_zero]; exact hdet
  have hmap_eq : GradedAlgebra.mulPowLinearMap (quadraticGrading k 4)
        (monomialCILefschetzElem_mem_one k (fun _ : Fin 4 ↦ 2)) 1 2 =
      GradedAlgebra.mulPowLinearMap (quadraticGrading k 4)
        (quadraticLinearFormClass_mem_one (fun _ : Fin 4 ↦ (1 : k))) 1 2 := by
    ext x; simp [GradedAlgebra.coe_mulPowLinearMap, quadraticLinearFormClass_one]
  rw [hmap_eq, bijective_iff_hasMaximalMatrixRank_toMatrix_of_card_eq
    (quadraticFinBasis k 4 1) (quadraticFinBasis k 4 (1 + 2)) _ (by decide),
    ← quadraticMulPowFinMatrix_def]; exact hmax

end FourVariableExample

section MainTheorem

private theorem rank_fromBlocks_of_card_eq_smul {m₁ m₂ n₁ n₂ k : Type*} [Field k]
    [Finite m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
    (A₁ : Matrix m₁ m₂ k) (B₁ : Matrix n₁ n₂ k) (P : Matrix m₂ n₁ k)
    (hcard : Fintype.card m₂ = Fintype.card n₁)
    (hP : HasMaximalMatrixRank P) {c : k} (hc : c ≠ 0) :
    (Matrix.fromBlocks (A₁ * P) (0 : Matrix m₁ n₂ k) (c • P) (P * B₁)).rank =
      Fintype.card n₁ + (A₁ * P * B₁).rank := by
  classical
  cases nonempty_fintype m₁
  let e : m₂ ≃ n₁ := Fintype.equivOfCardEq hcard
  let P' : Matrix n₁ n₁ k := P.reindex e (Equiv.refl n₁)
  let A₀ : Matrix m₁ n₁ k := A₁.reindex (Equiv.refl m₁) e
  have hP' : IsUnit P' := (hasMaximalMatrixRank_of_card_eq_iff_isUnit e P).mp hP
  have hAP : A₀ * P' = A₁ * P := by
    ext r s; simp only [A₀, P', Matrix.mul_apply, Matrix.reindex_apply, Equiv.refl_symm]
    exact e.symm.sum_comp fun x ↦ A₁ r x * P x s
  have hPB : (P * B₁).reindex e (Equiv.refl n₂) = P' * B₁ := by ext r s; simp [P', Matrix.mul_apply]
  have hre : (Matrix.fromBlocks (A₁ * P) (0 : Matrix m₁ n₂ k) (c • P) (P * B₁)).reindex
        (Equiv.sumCongr (Equiv.refl m₁) e) (Equiv.refl (n₁ ⊕ n₂)) =
      Matrix.fromBlocks (A₀ * P') (0 : Matrix m₁ n₂ k) (c • P') (P' * B₁) := by
    ext (r | r) (s | s)
    · simp [hAP]
    · rfl
    · simp [P']
    · exact congrFun (congrFun hPB r) s
  calc
    (Matrix.fromBlocks (A₁ * P) (0 : Matrix m₁ n₂ k) (c • P) (P * B₁)).rank
      = (Matrix.fromBlocks (A₀ * P') (0 : Matrix m₁ n₂ k) (c • P') (P' * B₁)).rank := by
          rw [← hre, Matrix.rank_reindex]
    _ = Fintype.card n₁ + (A₀ * P' * B₁).rank := rank_fromBlocks_of_smul_isUnit A₀ B₁ hP' hc
    _ = Fintype.card n₁ + (A₁ * P * B₁).rank := by rw [hAP]
private theorem hasMaximalMatrixRank_zero_top {k : Type*} [Field k] (n : ℕ)
    (hchar : ringChar k = 0 ∨ n < ringChar k) :
    HasMaximalMatrixRank (quadraticMulPowMatrix k (fun _ : Fin n ↦ (1 : k)) 0 n) := by
  have heq : quadraticMulPowMatrix k (fun _ : Fin n ↦ (1 : k)) 0 n =
      Matrix.of fun _ _ ↦ (n.factorial : k) := by
    rw [quadraticMulPowMatrix_def, toMatrix_eq_iff_coe_apply_eq_sum]; intro j
    have hj_empty : ofColex j.1 = ∅ := Finset.card_eq_zero.mp j.2
    have hbj : (quadraticColexBasis k n 0 j : QuadraticCIQuotient k n) = 1 := by
      rw [quadraticColexBasis_apply, hj_empty, Finset.prod_empty, map_one]
    let topIdx : QuadraticColexIdx n (0 + n) := ⟨toColex Finset.univ, by simp⟩
    have huniq : ∀ r : QuadraticColexIdx n (0 + n), r = topIdx := fun r ↦ Subtype.ext <| by
      rw [← ofColex_inj, ofColex_toColex]
      exact Finset.eq_univ_of_card (ofColex r.1) (by simpa using r.2)
    rw [GradedAlgebra.coe_mulPowLinearMap, hbj, mul_one, quadraticLinearFormClass_pow_top,
      Finset.prod_const_one, one_smul, Finset.sum_eq_single topIdx
        (fun r _ hr ↦ absurd (huniq r) hr) (fun hnot ↦ absurd (Finset.mem_univ topIdx) hnot),
      Matrix.of_apply, quadraticColexBasis_apply]; rfl
  let e0 : QuadraticColexIdx n 0 ≃ Fin 1 :=
    Fintype.equivFinOfCardEq (by rw [card_quadraticColexIdx, Nat.choose_zero_right])
  let en : QuadraticColexIdx n (0 + n) ≃ Fin 1 :=
    Fintype.equivFinOfCardEq (by rw [Nat.zero_add, card_quadraticColexIdx, Nat.choose_self])
  rw [← hasMaximalMatrixRank_reindex en e0, heq, hasMaximalMatrixRank_iff_det_ne_zero,
    Matrix.det_unique]; simpa using factorial_ne_zero_of_ringChar hchar
private theorem quadraticMulPowMatrix_congr {k : Type*} [Field k] {n d₁ d₂ p₁ p₂ : ℕ}
    (a : Fin n → k) (hd : d₁ = d₂) (hp : p₁ = p₂) :
    (quadraticMulPowMatrix k a d₁ p₁).reindex
        (quadraticColexIdxCongr (by omega : d₁ + p₁ = d₂ + p₂)).toEquiv
        (quadraticColexIdxCongr hd).toEquiv =
      quadraticMulPowMatrix k a d₂ p₂ := by subst hd; subst hp; ext; rfl

/-- **Strong Lefschetz theorem for Artinian quadratic monomial complete intersections** (narrow
form): if `char(k) = 0` or `n < char(k)`, then `x_1 + x_2 + ... + x_n` is a strong Lefschetz
element of top degree `n` in `k[x_1, ..., x_n] / (x_1^2, ..., x_n^2)`. -/
theorem theorem_3_7_isStrongLefschetzElement {k : Type*} [Field k] (n : ℕ)
    (hchar : ringChar k = 0 ∨ n < ringChar k) :
    GradedAlgebra.IsStrongLefschetzElement k (quadraticGrading k n) n
      (quadraticLefschetzElem k n) := by
  suffices hmain : ∀ m : ℕ, (ringChar k = 0 ∨ m < ringChar k) →
      IsStrongLefschetzElem k (quadraticGrading k m)
        (quadraticLinearFormClass (fun _ : Fin m ↦ (1 : k))) by
    have hn := hmain n hchar
    rw [quadraticLinearFormClass_one, isStrongLefschetzElem_def] at hn; obtain ⟨hℓ, hmax⟩ := hn
    exact ⟨inferInstance, fun j hj ↦ quadraticGrading_eq_bot_of_gt hj, hℓ, hmax, fun j hj ↦ by
      rw [← hilbertFunction_def, ← hilbertFunction_def]; exact hilbertFunction_quadratic_symm k hj⟩
  intro m; induction m with
  | zero =>
    exact fun _ ↦ (proposition_3_3 (fun _ : Fin 0 ↦ (1 : k))).1.mpr
      ((proposition_3_3 (fun _ : Fin 0 ↦ (1 : k))).2.mpr fun i hi ↦ by omega)
  | succ m ih =>
    intro hchar_succ
    have hSLP_m : ∀ j ≤ m, ∀ s ≤ m - j,
        HasMaximalMatrixRank (quadraticMulPowMatrix k (fun _ : Fin m ↦ (1 : k)) j s) :=
      (proposition_3_3 (fun _ : Fin m ↦ (1 : k))).1.mp (ih (hchar_succ.imp id fun h ↦ by omega))
    refine (proposition_3_3 (fun _ : Fin (m + 1) ↦ (1 : k))).1.mpr
      ((proposition_3_3 (fun _ : Fin (m + 1) ↦ (1 : k))).2.mpr fun i hi ↦ ?_)
    rcases Nat.eq_zero_or_pos i with rfl | hi_pos
    · simpa using hasMaximalMatrixRank_zero_top (m + 1) hchar_succ
    · obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
      obtain ⟨t', ht'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m + 1 - 2 * (i' + 1) ≠ 0)
      rw [ht']
      let b : Fin m → k := fun _ ↦ 1
      have hb_eq : ((fun _ : Fin (m + 1) ↦ (1 : k)) ∘ Fin.castSucc) = b := rfl
      let P := quadraticMulPowMatrix k b (i' + 1) t'
      let A₁ := quadraticMulPowMatrix k b ((i' + 1) + t') 1
      let B₁ := quadraticMulPowMatrix k b i' 1
      have hm_eq : m = 2 * i' + t' + 2 := by omega
      have hle_i : i' + 1 ≤ m := by omega
      have hP : HasMaximalMatrixRank P := hSLP_m (i' + 1) hle_i t' (by omega)
      have hcard_P : Fintype.card (QuadraticColexIdx m ((i' + 1) + t')) =
          Fintype.card (QuadraticColexIdx m (i' + 1)) := by
        rw [card_quadraticColexIdx, card_quadraticColexIdx,
          show (i' + 1) + t' = m - (i' + 1) by omega]; exact Nat.choose_symm hle_i
      have hAP : A₁ * P = quadraticMulPowMatrix k b (i' + 1) (t' + 1) :=
        (show (A₁ * P).reindex (Equiv.refl _) (Equiv.refl _) = _ from
          quadraticMulPowMatrix_mul k b (i' + 1) t' 1)
      have hPB : (quadraticMulPowMatrix k b i' (t' + 1)).reindex
            (quadraticColexIdxCongr (Nat.add_right_comm i' t' 1)).toEquiv (Equiv.refl _) =
          P * B₁ := by
        have h1 := quadraticMulPowMatrix_mul k b i' 1 t'
        have h2 := quadraticMulPowMatrix_congr b (rfl : i' = i') (add_comm 1 t')
        ext r c
        have hr1 := congrFun (congrFun h1 ⟨r.1, by have := r.2; omega⟩) c
        have hr2 := congrFun (congrFun h2 ⟨r.1, by have := r.2; omega⟩) c
        exact hr2.symm.trans hr1.symm
      have hc : (1 * ((t' + 1 : ℕ) : k)) ≠ 0 := by
        rw [one_mul]; exact natCast_ne_zero_of_pos_of_ringChar (m := t' + 1) (n := m + 1)
          (Nat.succ_pos t') (by omega) hchar_succ
      have hsplit := quadraticMulPowMatrix_split (fun _ : Fin (m + 1) ↦ (1 : k)) i' t'
      rw [hb_eq, ← hAP, hPB] at hsplit
      have hrank_eq :
          (quadraticMulPowMatrix k (fun _ : Fin (m + 1) ↦ (1 : k)) (i' + 1) (t' + 1)).rank =
            Fintype.card (QuadraticColexIdx m (i' + 1)) + (A₁ * P * B₁).rank := by
        rw [← Matrix.rank_reindex
          (quadraticColexSplitEquiv m ((i' + 1) + t')).symm (quadraticColexSplitEquiv m i').symm,
          hsplit]; exact rank_fromBlocks_of_card_eq_smul A₁ B₁ P hcard_P hP hc
      have hAPB_re : (A₁ * P * B₁).reindex
            (quadraticColexIdxCongr (by omega : ((i' + 1) + t') + 1 = i' + (t' + 2))).toEquiv
            (Equiv.refl _) = quadraticMulPowMatrix k b i' (t' + 2) := by
        rw [hAP]; have h1 := quadraticMulPowMatrix_mul k b i' 1 (t' + 1)
        have h2 := quadraticMulPowMatrix_congr b (rfl : i' = i') (by omega : 1 + (t' + 1) = t' + 2)
        ext r c
        exact (congrFun (congrFun h1 ⟨r.1, by have := r.2; omega⟩) c).trans
          (congrFun (congrFun h2 r) c)
      have hle_i' : i' ≤ m := by omega
      have hAPB_max : HasMaximalMatrixRank (quadraticMulPowMatrix k b i' (t' + 2)) :=
        hSLP_m i' hle_i' (t' + 2) (by omega)
      have hch1 : m.choose (i' + (t' + 2)) = m.choose i' := by
        rw [show i' + (t' + 2) = m - i' by omega]; exact Nat.choose_symm hle_i'
      rw [hasMaximalMatrixRank_def, card_quadraticColexIdx, card_quadraticColexIdx, hch1,
        min_self] at hAPB_max
      have hAPB_rank : (A₁ * P * B₁).rank = m.choose i' := by
        rw [← Matrix.rank_reindex
          (quadraticColexIdxCongr (by omega : ((i' + 1) + t') + 1 = i' + (t' + 2))).toEquiv
          (Equiv.refl _), hAPB_re]; exact hAPB_max
      have hle_succ : i' + 1 ≤ m + 1 := by omega
      have hch2 : (m + 1).choose ((i' + 1) + (t' + 1)) = (m + 1).choose (i' + 1) := by
        rw [show (i' + 1) + (t' + 1) = (m + 1) - (i' + 1) by omega]; exact Nat.choose_symm hle_succ
      rw [hasMaximalMatrixRank_def, hrank_eq, card_quadraticColexIdx, hAPB_rank,
        card_quadraticColexIdx, card_quadraticColexIdx, hch2, min_self,
        Nat.choose_succ_succ, add_comm]

/-- **Strong Lefschetz theorem for Artinian quadratic monomial complete intersections**: if
`char(k) = 0` or `n < char(k)`, then `x_1 + x_2 + ... + x_n` is a strong Lefschetz element of
`k[x_1, ..., x_n] / (x_1^2, ..., x_n^2)`. -/
theorem theorem_3_7 {k : Type*} [Field k] (n : ℕ) (hchar : ringChar k = 0 ∨ n < ringChar k) :
    IsStrongLefschetzElem k (quadraticGrading k n) (quadraticLefschetzElem k n) :=
  isStrongLefschetzElem_of_isStrongLefschetzElement (theorem_3_7_isStrongLefschetzElement n hchar)

/-- When `char(k) = 0` or `n < char(k)`, the Artinian quadratic monomial complete intersection
`k[x_1, ..., x_n] / (x_1^2, ..., x_n^2)` has the strong Lefschetz property. -/
theorem theorem_3_7_hasStrongLefschetzProperty {k : Type*} [Field k] (n : ℕ)
    (hchar : ringChar k = 0 ∨ n < ringChar k) :
    HasStrongLefschetzProperty k (quadraticGrading k n) :=
  (theorem_3_7 n hchar).hasStrongLefschetzProperty

/-- Sharpness of the characteristic bound `n < char(k)` in positive characteristic: over `ZMod 2`
(`char(ZMod 2) = 2`), the two-variable quadratic monomial complete intersection
`(ZMod 2)[x_1, x_2] / (x_1^2, x_2^2)` fails to have the strong Lefschetz property because every
linear form squares to `0`. -/
theorem not_hasStrongLefschetzProperty_quadratic_zmod2 :
    ¬ HasStrongLefschetzProperty (ZMod 2) (quadraticGrading (ZMod 2) 2) := by
  rw [hasStrongLefschetzProperty_def]
  rintro ⟨ℓ, hℓ⟩
  have hℓ1 : ℓ ∈ quadraticGrading (ZMod 2) 2 1 := by
    rw [isStrongLefschetzElem_def] at hℓ; exact hℓ.1
  obtain ⟨b, rfl⟩ := exists_quadraticLinearFormClass_of_mem_one hℓ1
  apply pow_top_ne_zero_of_isStrongLefschetzElem hℓ
  rw [quadraticLinearFormClass_pow_top]
  have h2 : ((2 : ℕ).factorial : ZMod 2) = 0 := by decide
  rw [h2, zero_smul]

end MainTheorem

end Papers.arxiv_2211_13548
