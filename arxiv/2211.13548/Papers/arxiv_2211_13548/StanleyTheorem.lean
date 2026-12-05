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
public import Mathlib.Data.Nat.Prime.Defs
public import Papers.arxiv_2211_13548.Defs

import Mathlib.Tactic.Ring
import Papers.arxiv_2211_13548.MonomialEmbedding
import Papers.arxiv_2211_13548.QuadraticSLP

/-!
# Proof of Stanley's Theorem on the Strong Lefschetz Property

This module formalizes under standard Lean axioms Section 3 and the characteristic-zero headline
statement from Section 1 of Ho V. N. Phuong and Quang Hoa Tran, *A new proof of Stanley's theorem
on the strong Lefschetz property* (`arXiv:2211.13548`). Combining the strong Lefschetz theorem for
Artinian quadratic monomial complete intersections (`theorem_3_7_isStrongLefschetzElement`) with
the socle-preserving graded algebra embedding into a quadratic monomial complete intersection
(`bijective_mulPowLinearMap_monomial_of_injective_quadratic`), we prove that every monomial
complete intersection `k[x_1, ..., x_n] / (x_1^{d_1}, ..., x_n^{d_n})` has the strong Lefschetz
property with `x_1 + ... + x_n` as a strong Lefschetz element whenever `char(k) = 0` or
`d_1 + ... + d_n - n < char(k)`.

We also instantiate the main results jointly on the non-quadratic three-variable Artinian monomial
complete intersection `k[x_1, x_2, x_3] / (x_1^2, x_2^3, x_3^4)` over both `ℚ` and `ZMod 7`, and
prove sharpness of the positive-characteristic bound at equality on `(ZMod 3)[x_1, x_2] /
(x_1^2, x_2^3)` (socle degree `3 = char(ZMod 3)`).

## Main declarations

- `Papers.arxiv_2211_13548.theorem_3_1_isStrongLefschetzElement`,
  `Papers.arxiv_2211_13548.theorem_3_1_artinian_elem`,
  `Papers.arxiv_2211_13548.theorem_3_1_artinian`,
  `Papers.arxiv_2211_13548.theorem_3_1_hasStrongLefschetzNarrow`,
  `Papers.arxiv_2211_13548.isUnimodalFinSeq_hVector_monomialCI`: the narrow and graded strong
  Lefschetz theorems and `h`-vector unimodality for Artinian monomial complete intersections when
  `1 ≤ d i` and `char(k) = 0` or `(∑ i, d i) - n < char(k)`.
- `Papers.arxiv_2211_13548.theorem_3_1_elem`, `Papers.arxiv_2211_13548.theorem_3_1`: the
  unconstrained strong Lefschetz theorem for arbitrary exponent tuples `d : Fin n → ℕ` when
  `char(k) = 0` or `(∑ i, (d i : ℤ)) - (n : ℤ) < (ringChar k : ℤ)`.
- `Papers.arxiv_2211_13548.stanley_theorem_elem`, `Papers.arxiv_2211_13548.stanley_theorem`,
  `Papers.arxiv_2211_13548.stanley_theorem_isStrongLefschetzElement`,
  `Papers.arxiv_2211_13548.stanley_theorem_unimodal`: Stanley's theorem on the strong Lefschetz
  property and `h`-vector unimodality of monomial complete intersections in characteristic zero.
- `Papers.arxiv_2211_13548.witness_monomialCI_234_rat`,
  `Papers.arxiv_2211_13548.witness_monomialCI_234_zmod7`: concrete non-quadratic three-variable
  Artinian witnesses `k[x_1, x_2, x_3] / (x_1^2, x_2^3, x_3^4)` over `ℚ` and `ZMod 7`.
- `Papers.arxiv_2211_13548.socleDegree_zmod3_23`,
  `Papers.arxiv_2211_13548.not_hasStrongLefschetzProperty_zmod3_23`: sharpness of the bound
  `(∑ i, d i) - n < ringChar k` on `(ZMod 3)[x_1, x_2] / (x_1^2, x_2^3)`.

## Source correspondence

- Section 1, unnumbered theorem (`main.tex`, lines 90–94): `stanley_theorem_elem`,
  `stanley_theorem`, `stanley_theorem_isStrongLefschetzElement`, `stanley_theorem_unimodal`.
- Section 3, Theorem 3.1 (`\label{Theorem3.1}`, `main.tex`, lines 237–272):
  `theorem_3_1_isStrongLefschetzElement`, `theorem_3_1_artinian_elem`, `theorem_3_1_artinian`,
  `theorem_3_1_hasStrongLefschetzNarrow`, `isUnimodalFinSeq_hVector_monomialCI`,
  `theorem_3_1_elem`, `theorem_3_1`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2211_13548

/-! ### 1. Strong Lefschetz theorem for Artinian monomial complete intersections -/

section MonomialCIStrongLefschetz

private theorem isStrongLefschetzElement_monomialCI_succ {k : Type*} [Field k] {n : ℕ}
    (a : Fin n → ℕ) (hchar : ringChar k = 0 ∨ (∑ i : Fin n, a i) < ringChar k) :
    GradedAlgebra.IsStrongLefschetzElement k (monomialCIGrading k (fun i ↦ a i + 1))
      (∑ i : Fin n, a i) (monomialCILefschetzElem k (fun i ↦ a i + 1)) := by
  have hd : ∀ i : Fin n, 1 ≤ a i + 1 := fun i ↦ Nat.le_add_left 1 (a i)
  have hm_eq : (∑ i : Fin n, (a i + 1)) - n = ∑ i : Fin n, a i := by
    have hsub := sum_sub_one_eq_sum_sub_n hd
    simpa only [Nat.add_sub_cancel] using hsub.symm
  have hB := theorem_3_7_isStrongLefschetzElement (∑ i : Fin n, a i) hchar
  refine isStrongLefschetzElement_of_symm_bijective
    (monomialCIGrading k (fun i ↦ a i + 1)) (∑ i : Fin n, a i)
    (fun j hj ↦ monomialCIGrading_eq_bot_of_gt hd (by rw [hm_eq]; exact hj))
    (fun j hj ↦ ?_)
    (monomialCILefschetzElem_mem_one k (fun i ↦ a i + 1))
    (fun i hi ↦ ?_)
  · rw [← hilbertFunction_def, ← hilbertFunction_def, ← hm_eq]
    exact hilbertFunction_monomialCI_symm hd (by rw [hm_eq]; exact hj)
  · exact bijective_mulPowLinearMap_monomial_of_injective_quadratic a hchar (by omega)
      (hB.bijective_mulPowLinearMap_symm (by omega)).1

/-- **Strong Lefschetz theorem for Artinian monomial complete intersections** (narrow form): if
`1 ≤ d i` for all `i` and `char(k) = 0` or `(∑ i, d i) - n < char(k)`, then `x_1 + ... + x_n` is a
strong Lefschetz element of top degree `(∑ i, d i) - n` in
`k[x_1, ..., x_n] / (x_1^{d_1}, ..., x_n^{d_n})`. -/
theorem theorem_3_1_isStrongLefschetzElement {k : Type*} [Field k] {n : ℕ} {d : Fin n → ℕ}
    (hd : ∀ i : Fin n, 1 ≤ d i)
    (hchar : ringChar k = 0 ∨ (∑ i : Fin n, d i) - n < ringChar k) :
    GradedAlgebra.IsStrongLefschetzElement k (monomialCIGrading k d) ((∑ i : Fin n, d i) - n)
      (monomialCILefschetzElem k d) := by
  let a : Fin n → ℕ := fun i ↦ d i - 1
  have hd_eq : (fun i : Fin n ↦ a i + 1) = d := funext fun i ↦ Nat.sub_add_cancel (hd i)
  have hm_eq : ∑ i : Fin n, a i = (∑ i : Fin n, d i) - n := sum_sub_one_eq_sum_sub_n hd
  have hchar' : ringChar k = 0 ∨ (∑ i : Fin n, a i) < ringChar k := by rwa [hm_eq]
  rw [← hm_eq, ← hd_eq]
  exact isStrongLefschetzElement_monomialCI_succ a hchar'

/-- In any Artinian monomial complete intersection `k[x_1, ..., x_n] / (x_1^{d_1}, ..., x_n^{d_n})`
with `1 ≤ d i` for all `i`, the linear form `x_1 + ... + x_n` is a strong Lefschetz element
whenever `char(k) = 0` or `(∑ i, d i) - n < char(k)`. -/
theorem theorem_3_1_artinian_elem {k : Type*} [Field k] {n : ℕ} {d : Fin n → ℕ}
    (hd : ∀ i : Fin n, 1 ≤ d i)
    (hchar : ringChar k = 0 ∨ (∑ i : Fin n, d i) - n < ringChar k) :
    IsStrongLefschetzElem k (monomialCIGrading k d) (monomialCILefschetzElem k d) :=
  isStrongLefschetzElem_of_isStrongLefschetzElement
    (theorem_3_1_isStrongLefschetzElement hd hchar)

/-- Every Artinian monomial complete intersection `k[x_1, ..., x_n] / (x_1^{d_1}, ..., x_n^{d_n})`
with `1 ≤ d i` for all `i` has the strong Lefschetz property whenever `char(k) = 0` or
`(∑ i, d i) - n < char(k)`. -/
theorem theorem_3_1_artinian {k : Type*} [Field k] {n : ℕ} {d : Fin n → ℕ}
    (hd : ∀ i : Fin n, 1 ≤ d i)
    (hchar : ringChar k = 0 ∨ (∑ i : Fin n, d i) - n < ringChar k) :
    HasStrongLefschetzProperty k (monomialCIGrading k d) :=
  (theorem_3_1_artinian_elem hd hchar).hasStrongLefschetzProperty

/-- Every Artinian monomial complete intersection `k[x_1, ..., x_n] / (x_1^{d_1}, ..., x_n^{d_n})`
with `1 ≤ d i` for all `i` has the narrow strong Lefschetz property of top degree
`(∑ i, d i) - n` whenever `char(k) = 0` or `(∑ i, d i) - n < char(k)`. -/
theorem theorem_3_1_hasStrongLefschetzNarrow {k : Type*} [Field k] {n : ℕ} {d : Fin n → ℕ}
    (hd : ∀ i : Fin n, 1 ≤ d i)
    (hchar : ringChar k = 0 ∨ (∑ i : Fin n, d i) - n < ringChar k) :
    GradedAlgebra.HasStrongLefschetzNarrow k (monomialCIGrading k d)
      ((∑ i : Fin n, d i) - n) :=
  (GradedAlgebra.hasStrongLefschetzNarrow_def k (monomialCIGrading k d)
    ((∑ i : Fin n, d i) - n)).mpr
    ⟨monomialCILefschetzElem k d, theorem_3_1_isStrongLefschetzElement hd hchar⟩

/-- Unimodality of the `h`-vector of `k[x_1, ..., x_n] / (x_1^{d_1}, ..., x_n^{d_n})` up to its
socle degree `(∑ i, d i) - n` when `1 ≤ d i` for all `i` and `char(k) = 0` or
`(∑ i, d i) - n < char(k)`. -/
theorem isUnimodalFinSeq_hVector_monomialCI {k : Type*} [Field k] {n : ℕ} {d : Fin n → ℕ}
    (hd : ∀ i : Fin n, 1 ≤ d i)
    (hchar : ringChar k = 0 ∨ (∑ i : Fin n, d i) - n < ringChar k) :
    IsUnimodalFinSeq (hVector k (monomialCIGrading k d) ((∑ i : Fin n, d i) - n)) :=
  isUnimodalFinSeq_hVector_of_isStrongLefschetzElement
    (theorem_3_1_isStrongLefschetzElement hd hchar)

/-- **Strong Lefschetz element theorem for monomial complete intersections**: for any exponent
tuple `d : Fin n → ℕ`, the linear form `x_1 + ... + x_n` is a strong Lefschetz element of
`k[x_1, ..., x_n] / (x_1^{d_1}, ..., x_n^{d_n})` whenever `char(k) = 0` or
`(∑ i, (d i : ℤ)) - (n : ℤ) < (ringChar k : ℤ)`. -/
theorem theorem_3_1_elem {k : Type*} [Field k] {n : ℕ} (d : Fin n → ℕ)
    (hchar : ringChar k = 0 ∨ (∑ i : Fin n, (d i : ℤ)) - (n : ℤ) < (ringChar k : ℤ)) :
    IsStrongLefschetzElem k (monomialCIGrading k d) (monomialCILefschetzElem k d) := by
  by_cases h0 : ∃ i : Fin n, d i = 0
  · have htop : monomialCIIdeal k d = ⊤ := monomialCIIdeal_eq_top_of_exists_eq_zero h0
    have : Subsingleton (MonomialCIQuotient k d) := Ideal.Quotient.subsingleton_iff.mpr htop
    exact isStrongLefschetzElem_of_subsingleton k (monomialCIGrading k d)
      (monomialCILefschetzElem_mem_one k d)
  · push Not at h0
    have hd : ∀ i : Fin n, 1 ≤ d i := fun i ↦ Nat.one_le_iff_ne_zero.mpr (h0 i)
    have hle : n ≤ ∑ i : Fin n, d i := sum_ge_n_of_one_le hd
    refine theorem_3_1_artinian_elem hd (hchar.imp id fun hlt ↦ ?_)
    have hcast : (((∑ i : Fin n, d i) - n : ℕ) : ℤ) = (∑ i : Fin n, (d i : ℤ)) - (n : ℤ) := by
      rw [Int.ofNat_sub hle, Nat.cast_sum]
    omega

/-- **Strong Lefschetz theorem for monomial complete intersections**: for any field `k` and any
exponent tuple `d : Fin n → ℕ`, the quotient algebra
`k[x_1, ..., x_n] / (x_1^{d_1}, ..., x_n^{d_n})` has the strong Lefschetz property whenever
`char(k) = 0` or `(∑ i, (d i : ℤ)) - (n : ℤ) < (ringChar k : ℤ)`. -/
theorem theorem_3_1 {k : Type*} [Field k] {n : ℕ} (d : Fin n → ℕ)
    (hchar : ringChar k = 0 ∨ (∑ i : Fin n, (d i : ℤ)) - (n : ℤ) < (ringChar k : ℤ)) :
    HasStrongLefschetzProperty k (monomialCIGrading k d) :=
  (theorem_3_1_elem d hchar).hasStrongLefschetzProperty

end MonomialCIStrongLefschetz

/-! ### 2. Stanley's theorem in characteristic zero -/

section StanleyTheoremCharZero

/-- **Stanley's theorem** (strong Lefschetz element form): over a field `k` of characteristic zero,
`x_1 + ... + x_n` is a strong Lefschetz element of every monomial complete intersection algebra
`k[x_1, ..., x_n] / (x_1^{a_1}, ..., x_n^{a_n})`. -/
theorem stanley_theorem_elem {k : Type*} [Field k] [CharZero k] {n : ℕ} (a : Fin n → ℕ) :
    IsStrongLefschetzElem k (monomialCIGrading k a) (monomialCILefschetzElem k a) :=
  theorem_3_1_elem a (Or.inl (ringChar.eq_zero))

/-- **Stanley's theorem**: over a field `k` of characteristic zero, every monomial complete
intersection algebra `k[x_1, ..., x_n] / (x_1^{a_1}, ..., x_n^{a_n})` has the strong Lefschetz
property. -/
theorem stanley_theorem {k : Type*} [Field k] [CharZero k] {n : ℕ} (a : Fin n → ℕ) :
    HasStrongLefschetzProperty k (monomialCIGrading k a) :=
  (stanley_theorem_elem a).hasStrongLefschetzProperty

/-- **Stanley's theorem** (narrow graded form): over a field `k` of characteristic zero, for any
exponent tuple `a : Fin n → ℕ` with `1 ≤ a i` for all `i`, `x_1 + ... + x_n` is a narrow strong
Lefschetz element of top degree `(∑ i, a i) - n` in
`k[x_1, ..., x_n] / (x_1^{a_1}, ..., x_n^{a_n})`. -/
theorem stanley_theorem_isStrongLefschetzElement {k : Type*} [Field k] [CharZero k] {n : ℕ}
    {a : Fin n → ℕ} (ha : ∀ i : Fin n, 1 ≤ a i) :
    GradedAlgebra.IsStrongLefschetzElement k (monomialCIGrading k a) ((∑ i : Fin n, a i) - n)
      (monomialCILefschetzElem k a) :=
  theorem_3_1_isStrongLefschetzElement ha (Or.inl (ringChar.eq_zero))

/-- Over a field `k` of characteristic zero, the `h`-vector of every Artinian monomial complete
intersection `k[x_1, ..., x_n] / (x_1^{a_1}, ..., x_n^{a_n})` (`1 ≤ a i` for all `i`) up to its
socle degree `(∑ i, a i) - n` is unimodal. -/
theorem stanley_theorem_unimodal {k : Type*} [Field k] [CharZero k] {n : ℕ} {a : Fin n → ℕ}
    (ha : ∀ i : Fin n, 1 ≤ a i) :
    IsUnimodalFinSeq (hVector k (monomialCIGrading k a) ((∑ i : Fin n, a i) - n)) :=
  isUnimodalFinSeq_hVector_monomialCI ha (Or.inl (ringChar.eq_zero))

end StanleyTheoremCharZero

/-! ### 3. Non-degenerate Artinian witnesses and positive-characteristic sharpness -/

section WitnessesAndSharpness

private theorem finrank_monomialCIQuotient (k : Type*) [Field k] {n : ℕ} (d : Fin n → ℕ) :
    Module.finrank k (MonomialCIQuotient k d) = ∏ i : Fin n, d i := by
  rw [Module.finrank_eq_card_basis (monomialCIBasis k d),
    Fintype.card_congr (monomialBoxEquivPiFin d), Fintype.card_pi]
  simp

private theorem witness_monomialCI_234_of_ringChar {k : Type*} [Field k]
    (hchar : ringChar k = 0 ∨ 6 < ringChar k) :
    Nontrivial (MonomialCIQuotient k ![2, 3, 4]) ∧
      Module.finrank k (MonomialCIQuotient k ![2, 3, 4]) = 24 ∧
      socleDegree k (monomialCIGrading k ![2, 3, 4]) = 6 ∧
      GradedAlgebra.IsStrongLefschetzElement k (monomialCIGrading k ![2, 3, 4]) 6
        (monomialCILefschetzElem k ![2, 3, 4]) ∧
      IsStrongLefschetzElem k (monomialCIGrading k ![2, 3, 4])
        (monomialCILefschetzElem k ![2, 3, 4]) ∧
      HasStrongLefschetzProperty k (monomialCIGrading k ![2, 3, 4]) ∧
      IsUnimodalFinSeq (hVector k (monomialCIGrading k ![2, 3, 4]) 6) ∧
      IsSymmetricFinSeq (hVector k (monomialCIGrading k ![2, 3, 4]) 6) := by
  have hd : ∀ i : Fin 3, 1 ≤ (![2, 3, 4] : Fin 3 → ℕ) i := by decide
  have hsum : (∑ i : Fin 3, (![2, 3, 4] : Fin 3 → ℕ) i) - 3 = 6 := by decide
  have hprod : (∏ i : Fin 3, (![2, 3, 4] : Fin 3 → ℕ) i) = 24 := by decide
  have hchar' : ringChar k = 0 ∨ (∑ i : Fin 3, (![2, 3, 4] : Fin 3 → ℕ) i) - 3 < ringChar k := by
    rwa [hsum]
  refine ⟨nontrivial_monomialCIQuotient hd, ?_, ?_, ?_,
    theorem_3_1_artinian_elem hd hchar', theorem_3_1_artinian hd hchar', ?_, ?_⟩
  · rw [finrank_monomialCIQuotient, hprod]
  · rw [socleDegree_monomialCI hd, hsum]
  · simpa only [hsum] using theorem_3_1_isStrongLefschetzElement hd hchar'
  · rw [← hsum]
    exact isUnimodalFinSeq_hVector_monomialCI hd hchar'
  · rw [← hsum]
    exact isSymmetricFinSeq_hVector_monomialCI (k := k) hd

/-- Concrete characteristic-zero non-quadratic Artinian witness:
`ℚ[x_1, x_2, x_3] / (x_1^2, x_2^3, x_3^4)` is nontrivial of vector-space dimension `24` and socle
degree `6`, satisfies the narrow and graded strong Lefschetz properties with Lefschetz element
`x_1 + x_2 + x_3`, and has unimodal symmetric `h`-vector. -/
theorem witness_monomialCI_234_rat :
    Nontrivial (MonomialCIQuotient ℚ ![2, 3, 4]) ∧
      Module.finrank ℚ (MonomialCIQuotient ℚ ![2, 3, 4]) = 24 ∧
      socleDegree ℚ (monomialCIGrading ℚ ![2, 3, 4]) = 6 ∧
      GradedAlgebra.IsStrongLefschetzElement ℚ (monomialCIGrading ℚ ![2, 3, 4]) 6
        (monomialCILefschetzElem ℚ ![2, 3, 4]) ∧
      IsStrongLefschetzElem ℚ (monomialCIGrading ℚ ![2, 3, 4])
        (monomialCILefschetzElem ℚ ![2, 3, 4]) ∧
      HasStrongLefschetzProperty ℚ (monomialCIGrading ℚ ![2, 3, 4]) ∧
      IsUnimodalFinSeq (hVector ℚ (monomialCIGrading ℚ ![2, 3, 4]) 6) ∧
      IsSymmetricFinSeq (hVector ℚ (monomialCIGrading ℚ ![2, 3, 4]) 6) :=
  witness_monomialCI_234_of_ringChar (Or.inl (ringChar.eq_zero))

/-- Local primality witness `Fact (Nat.Prime 7)` used to form the `Field (ZMod 7)` instance for
`witness_monomialCI_234_zmod7`. -/
local instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Concrete positive-characteristic non-quadratic Artinian witness over `ZMod 7` (`7 > 6`):
`(ZMod 7)[x_1, x_2, x_3] / (x_1^2, x_2^3, x_3^4)` is nontrivial of dimension `24` and socle degree
`6`, satisfies the narrow and graded strong Lefschetz properties with Lefschetz element
`x_1 + x_2 + x_3`, and has unimodal symmetric `h`-vector. -/
theorem witness_monomialCI_234_zmod7 :
    Nontrivial (MonomialCIQuotient (ZMod 7) ![2, 3, 4]) ∧
      Module.finrank (ZMod 7) (MonomialCIQuotient (ZMod 7) ![2, 3, 4]) = 24 ∧
      socleDegree (ZMod 7) (monomialCIGrading (ZMod 7) ![2, 3, 4]) = 6 ∧
      GradedAlgebra.IsStrongLefschetzElement (ZMod 7) (monomialCIGrading (ZMod 7) ![2, 3, 4]) 6
        (monomialCILefschetzElem (ZMod 7) ![2, 3, 4]) ∧
      IsStrongLefschetzElem (ZMod 7) (monomialCIGrading (ZMod 7) ![2, 3, 4])
        (monomialCILefschetzElem (ZMod 7) ![2, 3, 4]) ∧
      HasStrongLefschetzProperty (ZMod 7) (monomialCIGrading (ZMod 7) ![2, 3, 4]) ∧
      IsUnimodalFinSeq (hVector (ZMod 7) (monomialCIGrading (ZMod 7) ![2, 3, 4]) 6) ∧
      IsSymmetricFinSeq (hVector (ZMod 7) (monomialCIGrading (ZMod 7) ![2, 3, 4]) 6) :=
  witness_monomialCI_234_of_ringChar
    (Or.inr (by rw [ZMod.ringChar_zmod_n]; decide))

private theorem pow_socle_ne_zero_of_isStrongLefschetzElem {k : Type*} [Field k] {n : ℕ}
    {d : Fin n → ℕ} (hd : ∀ i : Fin n, 1 ≤ d i) {ℓ : MonomialCIQuotient k d}
    (hℓ : IsStrongLefschetzElem k (monomialCIGrading k d) ℓ) :
    ℓ ^ ((∑ i : Fin n, d i) - n) ≠ 0 := by
  rw [isStrongLefschetzElem_def] at hℓ
  obtain ⟨hℓ1, hmax⟩ := hℓ
  set m := (∑ i : Fin n, d i) - n
  intro hpow
  have hf_zero : ∀ x : monomialCIGrading k d 0,
      GradedAlgebra.mulPowLinearMap (monomialCIGrading k d) hℓ1 0 m x = 0 := fun x ↦
    Subtype.ext (by rw [GradedAlgebra.coe_mulPowLinearMap, hpow, zero_mul, ZeroMemClass.coe_zero])
  rcases (LinearMap.hasMaximalRank_iff_injective_or_surjective _).mp (hmax 0 m) with hinj | hsurj
  · have : Nontrivial (MonomialCIQuotient k d) := nontrivial_monomialCIQuotient hd
    let one0 : monomialCIGrading k d 0 := ⟨1, SetLike.one_mem_graded (monomialCIGrading k d)⟩
    have hone_ne : one0 ≠ 0 := fun h0 ↦ one_ne_zero (congrArg Subtype.val h0)
    exact hone_ne (hinj ((hf_zero one0).trans (map_zero _).symm))
  · have hbot : monomialCIGrading k d (0 + m) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro y hy
      obtain ⟨x, hx⟩ := hsurj ⟨y, hy⟩
      exact congrArg Subtype.val (hx.symm.trans (hf_zero x))
    have h0 := hilbertFunction_eq_zero_of_eq_bot (k := k) hbot
    rw [Nat.zero_add] at h0
    have hpos := (isSocleDegree_monomialCI (k := k) hd).pos_last
    change 0 < hilbertFunction k (monomialCIGrading k d) m at hpos
    omega

private theorem add_pow_three_of_zmod3 {A : Type*} [CommRing A] [Algebra (ZMod 3) A]
    (x y : A) : (x + y) ^ 3 = x ^ 3 + y ^ 3 := by
  have h3 : (3 : A) = 0 := by
    rw [← map_ofNat (algebraMap (ZMod 3) A) 3, show (3 : ZMod 3) = 0 by decide, map_zero]
  calc
    (x + y) ^ 3 = x ^ 3 + y ^ 3 + 3 * (x ^ 2 * y + x * y ^ 2) := by ring
    _ = x ^ 3 + y ^ 3 := by rw [h3, zero_mul, add_zero]

private theorem sum_pow_three_of_zmod3 {ι A : Type*} [CommRing A] [Algebra (ZMod 3) A]
    (s : Finset ι) (f : ι → A) : (∑ i ∈ s, f i) ^ 3 = ∑ i ∈ s, f i ^ 3 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_pow_three_of_zmod3, ih]

attribute [local instance] MvPolynomial.gradedAlgebra

private theorem pow_three_eq_zero_of_mem_one_zmod3_23
    {ℓ : MonomialCIQuotient (ZMod 3) ![2, 3]}
    (hℓ : ℓ ∈ monomialCIGrading (ZMod 3) ![2, 3] 1) : ℓ ^ 3 = 0 := by
  rw [monomialCIGrading_def] at hℓ
  obtain ⟨f, hf, rfl⟩ :=
    (TauCeti.GradedAlgebra.mem_quotientPiece_iff
      (MvPolynomial.homogeneousSubmodule (Fin 2) (ZMod 3))
      (monomialCIIdeal (ZMod 3) ![2, 3])).mp hℓ
  have hsupp : f ∈ AddMonoidAlgebra.supported (ZMod 3) (ZMod 3)
      {e : Fin 2 →₀ ℕ | e.degree = 1} := by
    rwa [← MvPolynomial.homogeneousSubmodule_eq_finsupp_supported]
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  have hf3 : f ^ 3 = ∑ m ∈ f.support, MvPolynomial.monomial m (f.coeff m) ^ 3 := by
    conv_lhs => rw [f.as_sum]
    exact sum_pow_three_of_zmod3 _ _
  rw [hf3]
  refine Submodule.sum_mem _ fun m hm ↦ ?_
  rw [MvPolynomial.monomial_pow, mem_monomialCIIdeal_iff]
  intro m' hm'
  have hm_eq : m' = 3 • m :=
    Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm')
  subst hm_eq
  have hdeg : m 0 + m 1 = 1 := by
    have h1 : m.degree = 1 := (AddMonoidAlgebra.mem_supported.mp hsupp) hm
    rwa [Finsupp.degree_eq_sum, Fin.sum_univ_two] at h1
  by_cases h0 : 1 ≤ m 0
  · refine ⟨0, ?_⟩
    change 2 ≤ 3 * m 0
    omega
  · refine ⟨1, ?_⟩
    change 3 ≤ 3 * m 1
    omega

/-- The two-variable non-quadratic Artinian monomial complete intersection
`(ZMod 3)[x_1, x_2] / (x_1^2, x_2^3)` has socle degree `3 = ringChar (ZMod 3)`. -/
theorem socleDegree_zmod3_23 :
    socleDegree (ZMod 3) (monomialCIGrading (ZMod 3) ![2, 3]) = 3 := by
  have hd : ∀ i : Fin 2, 1 ≤ (![2, 3] : Fin 2 → ℕ) i := by decide
  rw [socleDegree_monomialCI hd]
  decide

/-- Sharpness of the positive-characteristic bound `(∑ i, d i) - n < ringChar k`: at equality
`ringChar (ZMod 3) = 3 = (2 + 3) - 2`, the two-variable non-quadratic Artinian monomial complete
intersection `(ZMod 3)[x_1, x_2] / (x_1^2, x_2^3)` fails to have the strong Lefschetz property
because every degree-`1` element cubes to `0` while the degree-`3` socle is nontrivial. -/
theorem not_hasStrongLefschetzProperty_zmod3_23 :
    ¬ HasStrongLefschetzProperty (ZMod 3) (monomialCIGrading (ZMod 3) ![2, 3]) := by
  rw [hasStrongLefschetzProperty_def]
  rintro ⟨ℓ, hℓ⟩
  have hd : ∀ i : Fin 2, 1 ≤ (![2, 3] : Fin 2 → ℕ) i := by decide
  have hsum : (∑ i : Fin 2, (![2, 3] : Fin 2 → ℕ) i) - 2 = 3 := by decide
  have hℓ1 : ℓ ∈ monomialCIGrading (ZMod 3) ![2, 3] 1 := by
    rw [isStrongLefschetzElem_def] at hℓ
    exact hℓ.1
  have hne := pow_socle_ne_zero_of_isStrongLefschetzElem hd hℓ
  rw [hsum] at hne
  exact hne (pow_three_eq_zero_of_mem_one_zmod3_23 hℓ1)

end WitnessesAndSharpness

end Papers.arxiv_2211_13548
