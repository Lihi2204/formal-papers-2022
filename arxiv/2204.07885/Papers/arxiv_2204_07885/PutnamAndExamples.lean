module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darij Grinberg, "On the principal minors of
   the powers of a matrix", arXiv:2204.07885, https://arxiv.org/abs/2204.07885. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Data.ZMod.Defs
public import TauCeti.LinearAlgebra.Matrix.Minor

import PaperLib.LinearAlgebra.Matrix.VanishingPrincipalMinor
import Mathlib.Algebra.Field.ZMod

/-!
# Putnam 2021 Problem B5, the Hartfiel–Loewy Pair, and Commutative-Ring Generalizations

For a square matrix `A` over a commutative ring `R`, this module formalizes the Putnam 2021
Problem B5 parity theorem on principal minors of powers of integer matrices, the Hartfiel–Loewy
`4 × 4` family showing that the principal minors of `A` do not uniquely determine those of `A ^ 2`,
and the commutative-ring question asking when unit principal minors of `A` force unit principal
minors of every power `A ^ m` (the Footnote 3 polynomial-quotient counterexample lives in
`Papers.arxiv_2204_07885.Counterexample`):

1. **Hartfiel–Loewy `4 × 4` pair**: `Papers.arxiv_2204_07885.hartfielLoewyLeft` and
   `Papers.arxiv_2204_07885.hartfielLoewyRight` have identical principal minors across all `16`
   index subsets `S : Finset (Fin 4)`, whereas the `{1, 2}`-principal minors of their squares
   satisfy
   `((hartfielLoewyLeft a b c d p q r s) ^ 2).principalMinor {1, 2} -
     ((hartfielLoewyRight a b c d p q r s) ^ 2).principalMinor {1, 2} = (q - r) * (b - c)`.
2. **Unit-principal-minor preservation and rings with no zero divisors**:
   `Papers.arxiv_2204_07885.PreservesUnitPrincipalMinors R` holds if and only if unit principal
   minors are preserved by all matrix powers over `R`. Over any commutative ring, all principal
   minors of `A` equal `1` if and only if all nonempty principal minors of `A - 1` vanish
   (`Papers.arxiv_2204_07885.forall_principalMinor_eq_one_iff_sub_one_eq_zero`). Combining this
   shift with strict lower triangularization proves
   `Papers.arxiv_2204_07885.principalMinor_pow_eq_one_of_noZeroDivisors` over any commutative
   ring with no zero divisors (in particular any integral domain, and `ZMod 2`), along with
   closure under arbitrary products (`Papers.arxiv_2204_07885.preservesUnitPrincipalMinors_pi`).
3. **Modular equivalences and Putnam 2021 Problem B5**:
   `Papers.arxiv_2204_07885.preservesUnitPrincipalMinors_zmod_iff` characterizes
   `PreservesUnitPrincipalMinors` over `ZMod k` by congruence of integer principal minors to `1`
   modulo `k` (specializing at `k = 4` and `k = 2`), yielding
   `Papers.arxiv_2204_07885.odd_principalMinor_pow` and a dense `3 × 3` integer witness
   `Papers.arxiv_2204_07885.odd_principalMinor_pow_fin_three_int_witness`.

## Main declarations

* `Papers.arxiv_2204_07885.hartfielLoewyLeft`,
  `Papers.arxiv_2204_07885.hartfielLoewyRight`,
  `Papers.arxiv_2204_07885.principalMinor_hartfielLoewyLeft_eq`,
  `Papers.arxiv_2204_07885.principalMinor_sq_hartfielLoewy_sub`,
  `Papers.arxiv_2204_07885.principalMinor_sq_hartfielLoewy_ne_iff`,
  `Papers.arxiv_2204_07885.exists_matrix_fin_four_principalMinor_eq_and_sq_principalMinor_ne`
* `Papers.arxiv_2204_07885.PreservesUnitPrincipalMinors`,
  `Papers.arxiv_2204_07885.principalMinor_one_add`,
  `Papers.arxiv_2204_07885.forall_principalMinor_eq_one_iff_sub_one_eq_zero`,
  `Papers.arxiv_2204_07885.principalMinor_pow_eq_one_of_noZeroDivisors`,
  `Papers.arxiv_2204_07885.preservesUnitPrincipalMinors_of_noZeroDivisors`,
  `Papers.arxiv_2204_07885.preservesUnitPrincipalMinors_of_isDomain`,
  `Papers.arxiv_2204_07885.preservesUnitPrincipalMinors_pi`,
  `Papers.arxiv_2204_07885.preservesUnitPrincipalMinors_prod`,
  `Papers.arxiv_2204_07885.preservesUnitPrincipalMinors_pi_of_isDomain`
* `Papers.arxiv_2204_07885.preservesUnitPrincipalMinors_zmod_iff`,
  `Papers.arxiv_2204_07885.preservesUnitPrincipalMinors_zmod_four_iff`,
  `Papers.arxiv_2204_07885.preservesUnitPrincipalMinors_zmod_two`,
  `Papers.arxiv_2204_07885.odd_principalMinor_pow`,
  `Papers.arxiv_2204_07885.odd_principalMinor_pow_fin_three_int_witness`

## Source correspondence

* `main.tex` (`arXiv:2204.07885`):
  -  (Section 1, Putnam 2021 Problem B5) ->
    `Papers.arxiv_2204_07885.odd_principalMinor_pow`,
    `Papers.arxiv_2204_07885.odd_principalMinor_pow_fin_three_int_witness`
  -  (Section 1, Hartfiel–Loewy example) ->
    `Papers.arxiv_2204_07885.hartfielLoewyLeft`,
    `Papers.arxiv_2204_07885.hartfielLoewyRight`,
    `Papers.arxiv_2204_07885.principalMinor_hartfielLoewyLeft_eq`,
    `Papers.arxiv_2204_07885.principalMinor_sq_hartfielLoewy_sub`,
    `Papers.arxiv_2204_07885.principalMinor_sq_hartfielLoewy_ne_iff`,
    `Papers.arxiv_2204_07885.exists_matrix_fin_four_principalMinor_eq_and_sq_principalMinor_ne`
  -  and Section 6 positive answers / modular reductions ->
    `Papers.arxiv_2204_07885.PreservesUnitPrincipalMinors`,
    `Papers.arxiv_2204_07885.forall_principalMinor_eq_one_iff_sub_one_eq_zero`,
    `Papers.arxiv_2204_07885.principalMinor_pow_eq_one_of_noZeroDivisors`,
    `Papers.arxiv_2204_07885.preservesUnitPrincipalMinors_of_noZeroDivisors`,
    `Papers.arxiv_2204_07885.preservesUnitPrincipalMinors_of_isDomain`,
    `Papers.arxiv_2204_07885.preservesUnitPrincipalMinors_pi`,
    `Papers.arxiv_2204_07885.preservesUnitPrincipalMinors_prod`,
    `Papers.arxiv_2204_07885.preservesUnitPrincipalMinors_pi_of_isDomain`,
    `Papers.arxiv_2204_07885.preservesUnitPrincipalMinors_zmod_iff`,
    `Papers.arxiv_2204_07885.preservesUnitPrincipalMinors_zmod_four_iff`,
    `Papers.arxiv_2204_07885.preservesUnitPrincipalMinors_zmod_two`
  - Section 6 Footnote 3 (`k[x, y]` quotient counterexample and finite `ZMod 2` specialization) ->
    see `Papers.arxiv_2204_07885.Counterexample`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_07885

open Matrix

/-! ### Private two-element principal minor and `4 × 4` determinant helpers -/

section MinorPairHelpers

private lemma vec2_zero {α : Type*} (a b : α) : ![a, b] 0 = a := rfl
private lemma vec2_one {α : Type*} (a b : α) : ![a, b] 1 = b := rfl

private lemma vec4_zero {α : Type*} (a b c d : α) : ![a, b, c, d] 0 = a := rfl
private lemma vec4_one {α : Type*} (a b c d : α) : ![a, b, c, d] 1 = b := rfl
private lemma vec4_two {α : Type*} (a b c d : α) : ![a, b, c, d] 2 = c := by
  rw [cons_val_two, tail_cons, head_cons]
private lemma vec4_three {α : Type*} (a b c d : α) : ![a, b, c, d] 3 = d := by
  rw [cons_val_three, tail_cons, tail_cons, head_cons]

variable {ι R : Type*} [DecidableEq ι] [CommRing R]

private lemma principalMinor_pair (M : Matrix ι ι R) {i j : ι} (hij : i ≠ j) :
    M.principalMinor {i, j} = M i i * M j j - M i j * M j i := by
  let e : Fin 2 ↪ ι :=
    ⟨![i, j], fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> simp [hij, hij.symm] at hab ⊢⟩
  have hmap : (Finset.univ : Finset (Fin 2)).map e = {i, j} := by
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Fin.exists_fin_two,
      Finset.mem_insert, Finset.mem_singleton]
    change (![i, j] 0 = x ∨ ![i, j] 1 = x) ↔ (x = i ∨ x = j)
    rw [vec2_zero, vec2_one]
    tauto
  rw [← hmap, ← principalMinor_submatrix, principalMinor_univ, det_fin_two]
  change M (![i, j] 0) (![i, j] 0) * M (![i, j] 1) (![i, j] 1) -
      M (![i, j] 0) (![i, j] 1) * M (![i, j] 1) (![i, j] 0) = _
  rw [vec2_zero, vec2_one]

private lemma det_fin_four (M : Matrix (Fin 4) (Fin 4) R) :
    M.det =
      M 0 0 * (M 1 1 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
        M 1 2 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) +
        M 1 3 * (M 2 1 * M 3 2 - M 2 2 * M 3 1)) -
      M 0 1 * (M 1 0 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
        M 1 2 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
        M 1 3 * (M 2 0 * M 3 2 - M 2 2 * M 3 0)) +
      M 0 2 * (M 1 0 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) -
        M 1 1 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
        M 1 3 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) -
      M 0 3 * (M 1 0 * (M 2 1 * M 3 2 - M 2 2 * M 3 1) -
        M 1 1 * (M 2 0 * M 3 2 - M 2 2 * M 3 0) +
        M 1 2 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) := by
  rw [det_succ_row_zero, Fin.sum_univ_four, det_fin_three, det_fin_three, det_fin_three,
    det_fin_three]
  have hs0 : Fin.succAbove (0 : Fin 4) 0 = 1 ∧ Fin.succAbove (0 : Fin 4) 1 = 2 ∧
      Fin.succAbove (0 : Fin 4) 2 = 3 := by decide
  have hs1 : Fin.succAbove (1 : Fin 4) 0 = 0 ∧ Fin.succAbove (1 : Fin 4) 1 = 2 ∧
      Fin.succAbove (1 : Fin 4) 2 = 3 := by decide
  have hs2 : Fin.succAbove (2 : Fin 4) 0 = 0 ∧ Fin.succAbove (2 : Fin 4) 1 = 1 ∧
      Fin.succAbove (2 : Fin 4) 2 = 3 := by decide
  have hs3 : Fin.succAbove (3 : Fin 4) 0 = 0 ∧ Fin.succAbove (3 : Fin 4) 1 = 1 ∧
      Fin.succAbove (3 : Fin 4) 2 = 2 := by decide
  have hsucc0 : Fin.succ (0 : Fin 3) = 1 := rfl
  have hsucc1 : Fin.succ (1 : Fin 3) = 2 := rfl
  have hsucc2 : Fin.succ (2 : Fin 3) = 3 := rfl
  have hv3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  simp only [submatrix_apply, hs0.1, hs0.2.1, hs0.2.2, hs1.1, hs1.2.1, hs1.2.2, hs2.1, hs2.2.1,
    hs2.2.2, hs3.1, hs3.2.1, hs3.2.2, hsucc0, hsucc1, hsucc2, Fin.val_zero, Fin.val_one,
    Fin.val_two, hv3]
  ring

end MinorPairHelpers

/-! ### 1. Hartfiel–Loewy `4 × 4` pair -/

section HartfielLoewy

/-- Left matrix `C` of the Hartfiel–Loewy `4 × 4` pair with top-left block `[[a, b], [c, d]]`,
bottom-right block `[[p, q], [r, s]]`, and all-ones off-diagonal `2 × 2` blocks. -/
def hartfielLoewyLeft {R : Type*} [One R] (a b c d p q r s : R) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of ![![a, b, 1, 1], ![c, d, 1, 1], ![1, 1, p, q], ![1, 1, r, s]]

/-- Definitional expansion of `Papers.arxiv_2204_07885.hartfielLoewyLeft`. -/
theorem hartfielLoewyLeft_def {R : Type*} [One R] (a b c d p q r s : R) :
    hartfielLoewyLeft a b c d p q r s =
      Matrix.of ![![a, b, 1, 1], ![c, d, 1, 1], ![1, 1, p, q], ![1, 1, r, s]] := by
  rfl

/-- Right matrix `D` of the Hartfiel–Loewy `4 × 4` pair obtained from
`Papers.arxiv_2204_07885.hartfielLoewyLeft` by transposing the bottom-right `2 × 2` block
`[[p, q], [r, s]]` to `[[p, r], [q, s]]`. -/
def hartfielLoewyRight {R : Type*} [One R] (a b c d p q r s : R) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of ![![a, b, 1, 1], ![c, d, 1, 1], ![1, 1, p, r], ![1, 1, q, s]]

/-- Definitional expansion of `Papers.arxiv_2204_07885.hartfielLoewyRight`. -/
theorem hartfielLoewyRight_def {R : Type*} [One R] (a b c d p q r s : R) :
    hartfielLoewyRight a b c d p q r s =
      Matrix.of ![![a, b, 1, 1], ![c, d, 1, 1], ![1, 1, p, r], ![1, 1, q, s]] := by
  rfl

/-- Over any commutative ring `R`, `Papers.arxiv_2204_07885.hartfielLoewyLeft` and
`Papers.arxiv_2204_07885.hartfielLoewyRight` have identical principal minors for every index
subset `S : Finset (Fin 4)`. -/
theorem principalMinor_hartfielLoewyLeft_eq {R : Type*} [CommRing R] (a b c d p q r s : R)
    (S : Finset (Fin 4)) :
    (hartfielLoewyLeft a b c d p q r s).principalMinor S =
      (hartfielLoewyRight a b c d p q r s).principalMinor S := by
  by_cases h23 : (2 : Fin 4) ∈ S ∧ (3 : Fin 4) ∈ S
  · by_cases h01 : (0 : Fin 4) ∈ S ∧ (1 : Fin 4) ∈ S
    · have hS : S = Finset.univ := by
        ext x
        fin_cases x <;> simp [h01.1, h01.2, h23.1, h23.2]
      rw [hS, principalMinor_univ, principalMinor_univ, det_fin_four, det_fin_four]
      simp only [hartfielLoewyLeft_def, hartfielLoewyRight_def, Matrix.of_apply,
        vec4_zero, vec4_one, vec4_two, vec4_three]
      ring
    · rw [← principalMinor_transpose (hartfielLoewyLeft a b c d p q r s), principalMinor_def,
        principalMinor_def]
      congr 1
      ext ⟨i, hi⟩ ⟨j, hj⟩
      fin_cases i <;> fin_cases j <;>
        try (simp [hartfielLoewyLeft_def, hartfielLoewyRight_def, vec4_two, vec4_three]; done)
      · exact (h01 ⟨hi, hj⟩).elim
      · exact (h01 ⟨hj, hi⟩).elim
  · rw [principalMinor_def, principalMinor_def]
    congr 1
    ext ⟨i, hi⟩ ⟨j, hj⟩
    fin_cases i <;> fin_cases j <;>
      try (simp [hartfielLoewyLeft_def, hartfielLoewyRight_def, vec4_two, vec4_three]; done)
    · exact (h23 ⟨hi, hj⟩).elim
    · exact (h23 ⟨hj, hi⟩).elim

/-- The difference between the `{1, 2}`-principal minors (`0`-indexed, i.e. removing the first and
fourth rows and columns) of the squares of `Papers.arxiv_2204_07885.hartfielLoewyLeft` and
`Papers.arxiv_2204_07885.hartfielLoewyRight` equals `(q - r) * (b - c)`. -/
theorem principalMinor_sq_hartfielLoewy_sub {R : Type*} [CommRing R] (a b c d p q r s : R) :
    ((hartfielLoewyLeft a b c d p q r s) ^ 2).principalMinor {1, 2} -
      ((hartfielLoewyRight a b c d p q r s) ^ 2).principalMinor {1, 2} =
        (q - r) * (b - c) := by
  have h12 : (1 : Fin 4) ≠ 2 := by decide
  rw [principalMinor_pair _ h12, principalMinor_pair _ h12, sq, sq]
  simp only [Matrix.mul_apply, Fin.sum_univ_four, hartfielLoewyLeft_def, hartfielLoewyRight_def,
    Matrix.of_apply, vec4_zero, vec4_one, vec4_two, vec4_three]
  ring

/-- The `{1, 2}`-principal minors of `(hartfielLoewyLeft a b c d p q r s) ^ 2` and
`(hartfielLoewyRight a b c d p q r s) ^ 2` differ if and only if `(q - r) * (b - c) ≠ 0`. -/
theorem principalMinor_sq_hartfielLoewy_ne_iff {R : Type*} [CommRing R] (a b c d p q r s : R) :
    ((hartfielLoewyLeft a b c d p q r s) ^ 2).principalMinor {1, 2} ≠
      ((hartfielLoewyRight a b c d p q r s) ^ 2).principalMinor {1, 2} ↔
        (q - r) * (b - c) ≠ 0 := by
  rw [← sub_ne_zero, principalMinor_sq_hartfielLoewy_sub]

/-- Concrete `4 × 4` integer witness showing that the principal minors of `A ^ 2` are not uniquely
determined by the principal minors of `A`. -/
theorem exists_matrix_fin_four_principalMinor_eq_and_sq_principalMinor_ne :
    ∃ C D : Matrix (Fin 4) (Fin 4) ℤ,
      (∀ S : Finset (Fin 4), C.principalMinor S = D.principalMinor S) ∧
      (C ^ 2).principalMinor {1, 2} ≠ (D ^ 2).principalMinor {1, 2} := by
  refine ⟨hartfielLoewyLeft 0 1 0 0 0 1 0 0, hartfielLoewyRight 0 1 0 0 0 1 0 0,
    principalMinor_hartfielLoewyLeft_eq 0 1 0 0 0 1 0 0, ?_⟩
  rw [principalMinor_sq_hartfielLoewy_ne_iff]
  norm_num

end HartfielLoewy

/-! ### 2. Unit-principal-minor preservation and rings with no zero divisors -/

section UnitPrincipalMinors

/-- A commutative ring `R` satisfies `Papers.arxiv_2204_07885.PreservesUnitPrincipalMinors R` if
for every finite dimension `n`, exponent `m : ℕ`, and `A : Matrix (Fin n) (Fin n) R` whose
principal minors all equal `1`, every principal minor of `A ^ m` also equals `1`. -/
def PreservesUnitPrincipalMinors (R : Type*) [CommRing R] : Prop :=
  ∀ (n m : ℕ) (A : Matrix (Fin n) (Fin n) R),
    (∀ s : Finset (Fin n), A.principalMinor s = 1) →
      ∀ s : Finset (Fin n), (A ^ m).principalMinor s = 1

/-- Definitional expansion of `Papers.arxiv_2204_07885.PreservesUnitPrincipalMinors`. -/
theorem preservesUnitPrincipalMinors_def (R : Type*) [CommRing R] :
    PreservesUnitPrincipalMinors R ↔
      ∀ (n m : ℕ) (A : Matrix (Fin n) (Fin n) R),
        (∀ s : Finset (Fin n), A.principalMinor s = 1) →
          ∀ s : Finset (Fin n), (A ^ m).principalMinor s = 1 :=
  Iff.rfl

/-- Characterization of `Papers.arxiv_2204_07885.PreservesUnitPrincipalMinors` for rewriting. -/
@[simp, grind =]
theorem preservesUnitPrincipalMinors_iff {R : Type*} [CommRing R] :
    PreservesUnitPrincipalMinors R ↔
      ∀ (n m : ℕ) (A : Matrix (Fin n) (Fin n) R),
        (∀ s : Finset (Fin n), A.principalMinor s = 1) →
          ∀ s : Finset (Fin n), (A ^ m).principalMinor s = 1 :=
  Iff.rfl

/-- Subset-sum expansion of `(1 + B).principalMinor s` over `t ∈ s.powerset` for any square matrix
`B : Matrix ι ι R` over a commutative ring `R`. -/
theorem principalMinor_one_add {ι R : Type*} [DecidableEq ι] [CommRing R] (B : Matrix ι ι R)
    (s : Finset ι) :
    (1 + B).principalMinor s = ∑ t ∈ s.powerset, B.principalMinor t := by
  have hsub : (1 + B).submatrix (Subtype.val : s → ι) Subtype.val =
      diagonal (fun _ : s ↦ (1 : R)) + B.submatrix Subtype.val Subtype.val := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · have hval : (i : ι) ≠ (j : ι) := fun h ↦ hij (Subtype.ext h)
      simp [hij, hval]
  rw [principalMinor_def, hsub, det_diagonal_add]
  let emb : s ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
  have hterm (u : Finset s) :
      (∏ _i ∈ u, (1 : R)) * (B.submatrix (Subtype.val : s → ι) Subtype.val).principalMinor uᶜ =
        B.principalMinor (uᶜ.map emb) := by
    rw [Finset.prod_const_one, one_mul, ← principalMinor_submatrix B emb uᶜ]
    rfl
  simp_rw [hterm]
  refine Finset.sum_bij (fun u _ ↦ uᶜ.map emb) (fun u _ ↦ ?_) (fun u₁ _ u₂ _ h ↦ ?_)
    (fun t ht ↦ ?_) (fun _ _ ↦ rfl)
  · rw [Finset.mem_powerset]
    intro x hx
    rcases Finset.mem_map.mp hx with ⟨y, _, rfl⟩
    exact y.2
  · have hmap := Finset.map_inj.mp h
    simpa using congrArg Compl.compl hmap
  · let v : Finset s := Finset.univ.filter fun y : s ↦ (y : ι) ∈ t
    refine ⟨vᶜ, Finset.mem_univ _, ?_⟩
    rw [compl_compl]
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, emb,
      Function.Embedding.coeFn_mk, v]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy,
      fun hxt ↦ ⟨⟨x, Finset.mem_powerset.mp ht hxt⟩, hxt, rfl⟩⟩

/-- Over any commutative ring `R`, every principal minor of `A : Matrix ι ι R` equals `1` if and
only if every nonempty principal minor of `A - 1` equals `0`. -/
theorem forall_principalMinor_eq_one_iff_sub_one_eq_zero {ι R : Type*} [DecidableEq ι]
    [CommRing R] (A : Matrix ι ι R) :
    (∀ s : Finset ι, A.principalMinor s = 1) ↔
      (∀ s : Finset ι, s.Nonempty → (A - 1).principalMinor s = 0) := by
  have hshift (s : Finset ι) :
      A.principalMinor s = ∑ t ∈ s.powerset, (A - 1).principalMinor t := by
    conv_lhs => rw [← add_sub_cancel 1 A]
    exact principalMinor_one_add (A - 1) s
  constructor
  · intro hA
    have hind : ∀ n : ℕ, ∀ s : Finset ι, s.card = n → s.Nonempty →
        (A - 1).principalMinor s = 0 := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro s hcard hs
        have h1 := (hA s).symm.trans (hshift s)
        have hmem_s : s ∈ s.powerset := Finset.mem_powerset_self s
        have hmem_empty : (∅ : Finset ι) ∈ s.powerset.erase s :=
          Finset.mem_erase.mpr ⟨hs.ne_empty.symm, Finset.empty_mem_powerset s⟩
        rw [← Finset.add_sum_erase _ _ hmem_s, ← Finset.add_sum_erase _ _ hmem_empty,
          principalMinor_empty] at h1
        have hrest : ∑ t ∈ (s.powerset.erase s).erase ∅, (A - 1).principalMinor t = 0 := by
          refine Finset.sum_eq_zero fun t ht ↦ ?_
          rcases Finset.mem_erase.mp ht with ⟨ht_ne_empty, ht'⟩
          rcases Finset.mem_erase.mp ht' with ⟨ht_ne_s, ht_sub⟩
          have hlt : t.card < n := by
            rw [← hcard]
            exact Finset.card_lt_card
              (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp ht_sub, ht_ne_s⟩)
          exact ih t.card hlt t rfl (Finset.nonempty_iff_ne_empty.mpr ht_ne_empty)
        rw [hrest, add_zero] at h1
        linear_combination -h1
    exact fun s hs ↦ hind s.card s rfl hs
  · intro h0 s
    rw [hshift s, Finset.sum_eq_single ∅]
    · exact principalMinor_empty _
    · intro t _ ht
      exact h0 t (Finset.nonempty_iff_ne_empty.mpr ht)
    · intro hmem
      exact (hmem (Finset.empty_mem_powerset s)).elim

private lemma submatrix_equiv_pow {ι κ R : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] [CommRing R] (A : Matrix ι ι R) (e : κ ≃ ι) :
    ∀ m : ℕ, (A ^ m).submatrix e e = (A.submatrix e e) ^ m
  | 0 => by
    ext i j
    simp [Matrix.one_apply, e.injective.eq_iff]
  | m + 1 => by
    rw [pow_succ, pow_succ, ← submatrix_equiv_pow A e m]
    ext i j
    simp only [submatrix_apply, Matrix.mul_apply]
    exact (e.sum_comp fun x ↦ (A ^ m) (e i) x * A x (e j)).symm

private lemma strictLowerTriangular_one_add_pow_sub_one {k : ℕ} {R : Type*} [CommRing R]
    {N : Matrix (Fin k) (Fin k) R} (hN : ∀ i j : Fin k, i ≤ j → N i j = 0) :
    ∀ m : ℕ, ∀ i j : Fin k, i ≤ j → (((1 + N) ^ m) - 1) i j = 0
  | 0, i, j, _ => by simp
  | m + 1, i, j, hij => by
    have hstep : (1 + N) ^ (m + 1) - 1 =
        N + ((1 + N) ^ m - 1) + ((1 + N) ^ m - 1) * N := by
      rw [pow_succ, mul_add, mul_one, sub_mul, one_mul]
      abel
    rw [hstep]
    simp only [Matrix.add_apply, Matrix.mul_apply]
    have hMN : ∑ x : Fin k, (((1 + N) ^ m) - 1) i x * N x j = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      by_cases hix : i ≤ x
      · rw [strictLowerTriangular_one_add_pow_sub_one hN m i x hix, zero_mul]
      · have hxj : x ≤ j := le_trans (le_of_lt (not_le.mp hix)) hij
        rw [hN x j hxj, mul_zero]
    rw [hN i j hij, strictLowerTriangular_one_add_pow_sub_one hN m i j hij, hMN, add_zero,
      add_zero]

/-- **Dobrinskaya / Masuda–Panov unit-principal-minor power theorem**: over any commutative ring
`R` with no zero divisors, if every principal minor of a finite square matrix `A : Matrix ι ι R`
equals `1`, then every principal minor of `A ^ m` equals `1` for every `m : ℕ`. -/
theorem principalMinor_pow_eq_one_of_noZeroDivisors {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [NoZeroDivisors R] {A : Matrix ι ι R}
    (hA : ∀ s : Finset ι, A.principalMinor s = 1) (m : ℕ) (s : Finset ι) :
    (A ^ m).principalMinor s = 1 := by
  have hA0 := (forall_principalMinor_eq_one_iff_sub_one_eq_zero A).mp hA
  obtain ⟨e, he⟩ := (forall_principalMinor_eq_zero_iff_exists_strictLowerTriangular (A - 1)).mp hA0
  let N : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) R := (A - 1).submatrix e e
  have hsubA : A.submatrix e e = 1 + N := by
    ext i j
    simp [N, Matrix.one_apply, e.injective.eq_iff]
  have hpow_tri : ∀ i j : Fin (Fintype.card ι), i ≤ j → (A ^ m - 1) (e i) (e j) = 0 := by
    intro i j hij
    have hentry : (A ^ m - 1) (e i) (e j) = (((1 + N) ^ m) - 1) i j := by
      have hpow := congrFun (congrFun (submatrix_equiv_pow A e m) i) j
      rw [hsubA] at hpow
      simp only [submatrix_apply] at hpow
      simp only [Matrix.sub_apply, Matrix.one_apply, e.injective.eq_iff, hpow]
    rw [hentry]
    exact strictLowerTriangular_one_add_pow_sub_one he m i j hij
  have hpow0 :=
    (forall_principalMinor_eq_zero_iff_exists_strictLowerTriangular (A ^ m - 1)).mpr ⟨e, hpow_tri⟩
  exact (forall_principalMinor_eq_one_iff_sub_one_eq_zero (A ^ m)).mpr hpow0 s

/-- Every commutative ring with no zero divisors satisfies
`Papers.arxiv_2204_07885.PreservesUnitPrincipalMinors`. -/
theorem preservesUnitPrincipalMinors_of_noZeroDivisors {R : Type*} [CommRing R]
    [NoZeroDivisors R] : PreservesUnitPrincipalMinors R :=
  preservesUnitPrincipalMinors_iff.mpr
    fun _ m _ hA s ↦ principalMinor_pow_eq_one_of_noZeroDivisors hA m s

/-- Every integral domain satisfies `Papers.arxiv_2204_07885.PreservesUnitPrincipalMinors`. -/
theorem preservesUnitPrincipalMinors_of_isDomain {R : Type*} [CommRing R] [IsDomain R] :
    PreservesUnitPrincipalMinors R :=
  preservesUnitPrincipalMinors_of_noZeroDivisors

private lemma map_pow_eq {ι R S : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [CommRing S]
    (φ : R →+* S) (A : Matrix ι ι R) (m : ℕ) :
    (A ^ m).map φ = (A.map φ) ^ m := by
  simpa only [RingHom.mapMatrix_apply] using map_pow (RingHom.mapMatrix φ) A m

/-- Arbitrary indexed products of commutative rings preserve
`Papers.arxiv_2204_07885.PreservesUnitPrincipalMinors`. -/
theorem preservesUnitPrincipalMinors_pi {α : Type*} {R : α → Type*} [∀ i, CommRing (R i)]
    (h : ∀ i, PreservesUnitPrincipalMinors (R i)) :
    PreservesUnitPrincipalMinors (∀ i, R i) := by
  rw [preservesUnitPrincipalMinors_iff]
  intro n m A hA s
  ext i
  let π : (∀ j, R j) →+* R i := Pi.evalRingHom R i
  have hAi : ∀ t : Finset (Fin n), (A.map π).principalMinor t = 1 := by
    intro t
    rw [principalMinor_map, hA t, map_one]
  have hpow := (preservesUnitPrincipalMinors_iff.mp (h i)) n m (A.map π) hAi s
  rw [← map_pow_eq π A m, principalMinor_map] at hpow
  exact hpow

/-- Binary products of commutative rings preserve
`Papers.arxiv_2204_07885.PreservesUnitPrincipalMinors`. -/
theorem preservesUnitPrincipalMinors_prod {R S : Type*} [CommRing R] [CommRing S]
    (hR : PreservesUnitPrincipalMinors R) (hS : PreservesUnitPrincipalMinors S) :
    PreservesUnitPrincipalMinors (R × S) := by
  rw [preservesUnitPrincipalMinors_iff]
  intro n m A hA s
  ext
  · let π₁ : R × S →+* R := RingHom.fst R S
    have hA₁ : ∀ t : Finset (Fin n), (A.map π₁).principalMinor t = 1 := by
      intro t; rw [principalMinor_map, hA t, map_one]
    have h₁ := (preservesUnitPrincipalMinors_iff.mp hR) n m (A.map π₁) hA₁ s
    rw [← map_pow_eq π₁ A m, principalMinor_map] at h₁
    exact h₁
  · let π₂ : R × S →+* S := RingHom.snd R S
    have hA₂ : ∀ t : Finset (Fin n), (A.map π₂).principalMinor t = 1 := by
      intro t; rw [principalMinor_map, hA t, map_one]
    have h₂ := (preservesUnitPrincipalMinors_iff.mp hS) n m (A.map π₂) hA₂ s
    rw [← map_pow_eq π₂ A m, principalMinor_map] at h₂
    exact h₂

/-- Every indexed product of integral domains satisfies
`Papers.arxiv_2204_07885.PreservesUnitPrincipalMinors`. -/
theorem preservesUnitPrincipalMinors_pi_of_isDomain {α : Type*} {R : α → Type*}
    [∀ i, CommRing (R i)] [∀ i, IsDomain (R i)] :
    PreservesUnitPrincipalMinors (∀ i, R i) :=
  preservesUnitPrincipalMinors_pi fun _ ↦ preservesUnitPrincipalMinors_of_isDomain

end UnitPrincipalMinors

/-! ### 3. Modular equivalences and Putnam 2021 Problem B5 -/

section PutnamAndModular

/-- For every `k : ℕ`, `Papers.arxiv_2204_07885.PreservesUnitPrincipalMinors (ZMod k)` is
equivalent to the congruence statement that for every integer matrix `A` whose principal minors
are all congruent to `1` modulo `k`, all principal minors of every power `A ^ m` are congruent to
`1` modulo `k`. -/
theorem preservesUnitPrincipalMinors_zmod_iff (k : ℕ) :
    PreservesUnitPrincipalMinors (ZMod k) ↔
      ∀ (n m : ℕ) (A : Matrix (Fin n) (Fin n) ℤ),
        (∀ s : Finset (Fin n), A.principalMinor s ≡ 1 [ZMOD k]) →
          ∀ s : Finset (Fin n), (A ^ m).principalMinor s ≡ 1 [ZMOD k] := by
  rw [preservesUnitPrincipalMinors_iff]
  let φ : ℤ →+* ZMod k := Int.castRingHom (ZMod k)
  constructor
  · intro hk n m A hA s
    rw [← ZMod.intCast_eq_intCast_iff, Int.cast_one]
    have hA_mod : ∀ t : Finset (Fin n), (A.map φ).principalMinor t = 1 := by
      intro t
      rw [principalMinor_map]
      simpa only [φ, Int.coe_castRingHom, Int.cast_one] using
        (ZMod.intCast_eq_intCast_iff _ 1 k).mpr (hA t)
    have hpow := hk n m (A.map φ) hA_mod s
    rw [← map_pow_eq φ A m, principalMinor_map] at hpow
    simpa only [φ, Int.coe_castRingHom] using hpow
  · intro hmod n m B hB s
    let A : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j ↦ (ZMod.cast (B i j) : ℤ)
    have hmapA : A.map φ = B := by
      ext i j
      simp [A, φ]
    have hA_mod : ∀ t : Finset (Fin n), A.principalMinor t ≡ 1 [ZMOD k] := by
      intro t
      rw [← ZMod.intCast_eq_intCast_iff, Int.cast_one]
      have ht := congrArg (fun M ↦ M.principalMinor t) hmapA
      rw [principalMinor_map, hB t] at ht
      simpa only [φ, Int.coe_castRingHom] using ht
    have hpow := (ZMod.intCast_eq_intCast_iff _ 1 k).mpr (hmod n m A hA_mod s)
    rw [Int.cast_one] at hpow
    have hpow_map := congrArg (fun M ↦ M.principalMinor s) (map_pow_eq φ A m)
    rw [principalMinor_map, hmapA] at hpow_map
    have hpow_map' : ((A ^ m).principalMinor s : ZMod k) = (B ^ m).principalMinor s := by
      simpa only [φ, Int.coe_castRingHom] using hpow_map
    exact hpow_map'.symm.trans hpow

/-- Specialization of `Papers.arxiv_2204_07885.preservesUnitPrincipalMinors_zmod_iff` at
`k = 4`: `Papers.arxiv_2204_07885.PreservesUnitPrincipalMinors (ZMod 4)` holds if and only if
principal minors congruent to `1` modulo `4` are preserved by all matrix powers over `ℤ`. -/
theorem preservesUnitPrincipalMinors_zmod_four_iff :
    PreservesUnitPrincipalMinors (ZMod 4) ↔
      ∀ (n m : ℕ) (A : Matrix (Fin n) (Fin n) ℤ),
        (∀ s : Finset (Fin n), A.principalMinor s ≡ 1 [ZMOD 4]) →
          ∀ s : Finset (Fin n), (A ^ m).principalMinor s ≡ 1 [ZMOD 4] :=
  preservesUnitPrincipalMinors_zmod_iff 4

/-- `ZMod 2` satisfies `Papers.arxiv_2204_07885.PreservesUnitPrincipalMinors`. -/
theorem preservesUnitPrincipalMinors_zmod_two : PreservesUnitPrincipalMinors (ZMod 2) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact preservesUnitPrincipalMinors_of_isDomain

/-- **Putnam 2021 Problem B5**: if every principal minor of an `n × n` integer matrix `A` is odd,
then every principal minor of `A ^ m` is odd for every nonnegative integer `m`. -/
theorem odd_principalMinor_pow {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : ∀ s : Finset (Fin n), Odd (A.principalMinor s)) (m : ℕ) (s : Finset (Fin n)) :
    Odd ((A ^ m).principalMinor s) := by
  have hodd_mod (x : ℤ) : Odd x ↔ x ≡ 1 [ZMOD (2 : ℕ)] := by
    rw [← ZMod.intCast_eq_one_iff_odd, ← Int.cast_one, ZMod.intCast_eq_intCast_iff]
  rw [hodd_mod]
  exact (preservesUnitPrincipalMinors_zmod_iff 2).mp preservesUnitPrincipalMinors_zmod_two
    n m A (fun t ↦ (hodd_mod _).mp (hA t)) s

/-- Concrete dense `3 × 3` integer witness for `Papers.arxiv_2204_07885.odd_principalMinor_pow`:
`A = Matrix.of ![![1, 2, 2], ![2, 1, 2], ![2, 2, 1]]` has every entry nonzero (hence no
permutation triangularizes `A` over `ℤ`), has principal minors not equal to `1` (`-3` and `5`),
satisfies `Odd (A.principalMinor s)` for all `s`, and therefore satisfies
`Odd ((A ^ m).principalMinor s)` for all `m : ℕ` and `s : Finset (Fin 3)`. -/
theorem odd_principalMinor_pow_fin_three_int_witness :
    let A : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of ![![1, 2, 2], ![2, 1, 2], ![2, 2, 1]]
    (∀ i j : Fin 3, A i j ≠ 0) ∧
    A.principalMinor {0, 1} = -3 ∧
    A.det = 5 ∧
    (∀ s : Finset (Fin 3), Odd (A.principalMinor s)) ∧
    (∀ (m : ℕ) (s : Finset (Fin 3)), Odd ((A ^ m).principalMinor s)) := by
  let A : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of ![![1, 2, 2], ![2, 1, 2], ![2, 2, 1]]
  have hnz : ∀ i j : Fin 3, A i j ≠ 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  have h01 : A.principalMinor {0, 1} = -3 := by
    rw [principalMinor_pair A (by decide)]
    norm_num [A]
  have hdet : A.det = 5 := by
    rw [det_fin_three]
    norm_num [A]
  have hodd : ∀ s : Finset (Fin 3), Odd (A.principalMinor s) := by
    have hmap : A.map (Int.castRingHom (ZMod 2)) = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> decide
    intro s
    rw [← ZMod.intCast_eq_one_iff_odd]
    have hs := congrArg (fun M ↦ M.principalMinor s) hmap
    rw [principalMinor_map] at hs
    have hs' : (A.principalMinor s : ZMod 2) =
        (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)).principalMinor s := by
      simpa only [Int.coe_castRingHom] using hs
    have hone : (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)).principalMinor s = 1 := by
      rw [principalMinor_def]
      have hsub : (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)).submatrix
          (Subtype.val : s → Fin 3) Subtype.val = (1 : Matrix s s (ZMod 2)) := by
        ext i j
        by_cases hij : i = j
        · subst hij; simp
        · have hne : (i : Fin 3) ≠ (j : Fin 3) := fun h ↦ hij (Subtype.ext h)
          simp [hij, hne]
      rw [hsub, det_one]
    exact hs'.trans hone
  exact ⟨hnz, h01, hdet, hodd, fun m s ↦ odd_principalMinor_pow hodd m s⟩

end PutnamAndModular

end Papers.arxiv_2204_07885
