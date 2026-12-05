module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessio Moscariello, "On the boundedness of
   the type of an almost Gorenstein monomial curve in $\mathbb{A}^5$", arXiv:2208.14100,
   https://arxiv.org/abs/2208.14100, DOI: https://doi.org/10.1080/00927872.2022.2131803.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.NumericalSemigroup.AlmostSymmetric
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Multiset.Basic

/-!
# Definitions for Almost Symmetric Numerical Semigroups and RF-Matrices

This module defines the paper-specific objects used in Alessio Moscariello,
*"On the boundedness of the type of an almost Gorenstein monomial curve in $\mathbb{A}^5$"*
(`arXiv:2208.14100`):

1. Row-factorization matrices (`IsRFMatrix`) and $0$-configurations (`HasSameZeroConfig`,
   `zeroConfig`, `IsValidZeroConfig5`).
2. The extremal non-membership exponents `lambdaVal`, elements `bigLambdaVal`, and multiset
   `lambdaMultiset`.
3. Good and bad pseudo-Frobenius numbers (`IsGoodPF`, `goodPF`, `badPF`) and matrix properties
   `(a)` and `(b)` (`HasPropA`, `HasTwoPosTwoZeroLines`, `HasPropB`).

## Source correspondence

- `main.tex` lines 115–189:
  `IsRFMatrix`, `lambdaVal`, `bigLambdaVal`, `lambdaMultiset`, `IsGoodPF`, `goodPF`, `badPF`,
  `HasPropA`, `HasTwoPosTwoZeroLines`, `HasPropB`, `HasSameZeroConfig`, `zeroConfig`,
  `IsValidZeroConfig5`.

## Formalization Notes

- On `main.tex:139`, the claimed inequality $\lambda_{ij} \ge 2$ fails in general (for example,
  $\lambda_{0,3} = 1$ in $\langle 5, 6, 7, 8, 9 \rangle$); `lambdaVal` defines the exact supremum
  without forcing `2 ≤ lambdaVal`. See `RFMatrix.lean` and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2208_14100

section RFMatrixAndLambda

/-- A square integer matrix `A` of order `e` is a *row-factorization (RF-)matrix* for `f : ℤ`
with respect to a generator tuple `g : Fin e → ℕ` of `S` if for every row `i`,
`f - A i i * g i ∈ S`, `f - (A i i + 1) * g i ∉ S`, `0 ≤ A i j` for `j ≠ i`, and
`∑ j, A i j * g j = f`. -/
def IsRFMatrix (S : AddSubmonoid ℕ) {e : ℕ} (g : Fin e → ℕ) (f : ℤ)
    (A : Matrix (Fin e) (Fin e) ℤ) : Prop :=
  ∀ i : Fin e,
    (∃ s ∈ S, (s : ℤ) = f - A i i * (g i : ℤ)) ∧
    (∀ s ∈ S, (s : ℤ) ≠ f - (A i i + 1) * (g i : ℤ)) ∧
    (∀ j : Fin e, j ≠ i → 0 ≤ A i j) ∧
    ∑ j : Fin e, A i j * (g j : ℤ) = f

/-- Definitional unfolding of `IsRFMatrix`. -/
theorem isRFMatrix_def (S : AddSubmonoid ℕ) {e : ℕ} (g : Fin e → ℕ) (f : ℤ)
    (A : Matrix (Fin e) (Fin e) ℤ) :
    IsRFMatrix S g f A =
      (∀ i : Fin e,
        (∃ s ∈ S, (s : ℤ) = f - A i i * (g i : ℤ)) ∧
        (∀ s ∈ S, (s : ℤ) ≠ f - (A i i + 1) * (g i : ℤ)) ∧
        (∀ j : Fin e, j ≠ i → 0 ≤ A i j) ∧
        ∑ j : Fin e, A i j * (g j : ℤ) = f) := by
  rfl

/-- Logical characterization of `IsRFMatrix`. -/
@[simp, grind =]
theorem isRFMatrix_iff {S : AddSubmonoid ℕ} {e : ℕ} {g : Fin e → ℕ} {f : ℤ}
    {A : Matrix (Fin e) (Fin e) ℤ} :
    IsRFMatrix S g f A ↔
      ∀ i : Fin e,
        (∃ s ∈ S, (s : ℤ) = f - A i i * (g i : ℤ)) ∧
        (∀ s ∈ S, (s : ℤ) ≠ f - (A i i + 1) * (g i : ℤ)) ∧
        (∀ j : Fin e, j ≠ i → 0 ≤ A i j) ∧
        ∑ j : Fin e, A i j * (g j : ℤ) = f :=
  Iff.rfl

/-- Row-wise semigroup membership projection from `IsRFMatrix`. -/
theorem IsRFMatrix.sub_diag_mem {S : AddSubmonoid ℕ} {e : ℕ} {g : Fin e → ℕ} {f : ℤ}
    {A : Matrix (Fin e) (Fin e) ℤ} (hA : IsRFMatrix S g f A) (i : Fin e) :
    ∃ s ∈ S, (s : ℤ) = f - A i i * (g i : ℤ) :=
  (hA i).1

/-- Row-wise shifted non-membership projection from `IsRFMatrix`. -/
theorem IsRFMatrix.sub_diag_succ_notMem {S : AddSubmonoid ℕ} {e : ℕ} {g : Fin e → ℕ} {f : ℤ}
    {A : Matrix (Fin e) (Fin e) ℤ} (hA : IsRFMatrix S g f A) (i : Fin e) :
    ∀ s ∈ S, (s : ℤ) ≠ f - (A i i + 1) * (g i : ℤ) :=
  (hA i).2.1

/-- Row-wise off-diagonal nonnegativity from `IsRFMatrix`. -/
theorem IsRFMatrix.nonneg_of_ne {S : AddSubmonoid ℕ} {e : ℕ} {g : Fin e → ℕ} {f : ℤ}
    {A : Matrix (Fin e) (Fin e) ℤ} (hA : IsRFMatrix S g f A) {i j : Fin e} (hji : j ≠ i) :
    0 ≤ A i j :=
  (hA i).2.2.1 j hji

/-- Row-wise factorization sum equation from `IsRFMatrix`. -/
theorem IsRFMatrix.row_sum_eq {S : AddSubmonoid ℕ} {e : ℕ} {g : Fin e → ℕ} {f : ℤ}
    {A : Matrix (Fin e) (Fin e) ℤ} (hA : IsRFMatrix S g f A) (i : Fin e) :
    ∑ j : Fin e, A i j * (g j : ℤ) = f :=
  (hA i).2.2.2

/-- The maximal `k : ℕ` with `k * g j - g i ∉ S` (denoted `\lambda_{ij}`). -/
noncomputable def lambdaVal (S : AddSubmonoid ℕ) {e : ℕ} (g : Fin e → ℕ) (i j : Fin e) : ℕ :=
  sSup {k : ℕ | ∀ s ∈ S, (s : ℤ) ≠ (k : ℤ) * (g j : ℤ) - (g i : ℤ)}

/-- Definitional unfolding of `lambdaVal`. -/
theorem lambdaVal_def (S : AddSubmonoid ℕ) {e : ℕ} (g : Fin e → ℕ) (i j : Fin e) :
    lambdaVal S g i j = sSup {k : ℕ | ∀ s ∈ S, (s : ℤ) ≠ (k : ℤ) * (g j : ℤ) - (g i : ℤ)} := by
  rfl

/-- The extremal gap-like difference `\Lambda_{ij} = \lambda_{ij} * g j - g i`. -/
noncomputable def bigLambdaVal (S : AddSubmonoid ℕ) {e : ℕ} (g : Fin e → ℕ) (i j : Fin e) : ℤ :=
  (lambdaVal S g i j : ℤ) * (g j : ℤ) - (g i : ℤ)

/-- Definitional unfolding of `bigLambdaVal`. -/
theorem bigLambdaVal_def (S : AddSubmonoid ℕ) {e : ℕ} (g : Fin e → ℕ) (i j : Fin e) :
    bigLambdaVal S g i j = (lambdaVal S g i j : ℤ) * (g j : ℤ) - (g i : ℤ) := by
  rfl

/-- The multiset `\Lambda = \{ \Lambda_{ij} \mid i \neq j \}` of cardinality `e * (e - 1)`. -/
noncomputable def lambdaMultiset (S : AddSubmonoid ℕ) {e : ℕ} (g : Fin e → ℕ) : Multiset ℤ :=
  (Finset.univ.filter (fun p : Fin e × Fin e ↦ p.1 ≠ p.2)).val.map
    (fun p ↦ bigLambdaVal S g p.1 p.2)

/-- Definitional unfolding of `lambdaMultiset`. -/
theorem lambdaMultiset_def (S : AddSubmonoid ℕ) {e : ℕ} (g : Fin e → ℕ) :
    lambdaMultiset S g =
      (Finset.univ.filter (fun p : Fin e × Fin e ↦ p.1 ≠ p.2)).val.map
        (fun p ↦ bigLambdaVal S g p.1 p.2) := by
  rfl

end RFMatrixAndLambda

section GoodBadAndZeroConfig

/-- A pseudo-Frobenius number `f ∈ PF(S) \ {F(S)}` is *good* (`IsGoodPF`) if either `f` or
`F(S) - f` has the form `k * g j - g i` for some `i ≠ j` and `0 < k`. -/
def IsGoodPF (S : AddSubmonoid ℕ) {e : ℕ} (g : Fin e → ℕ) (f : ℤ) : Prop :=
  f ∈ S.pseudoFrobeniusSet ∧ f ≠ S.numericalFrobenius ∧
    ∃ i j : Fin e, i ≠ j ∧ ∃ k : ℕ, 0 < k ∧
      (f = (k : ℤ) * (g j : ℤ) - (g i : ℤ) ∨
        S.numericalFrobenius - f = (k : ℤ) * (g j : ℤ) - (g i : ℤ))

/-- Definitional unfolding of `IsGoodPF`. -/
theorem isGoodPF_def (S : AddSubmonoid ℕ) {e : ℕ} (g : Fin e → ℕ) (f : ℤ) :
    IsGoodPF S g f =
      (f ∈ S.pseudoFrobeniusSet ∧ f ≠ S.numericalFrobenius ∧
        ∃ i j : Fin e, i ≠ j ∧ ∃ k : ℕ, 0 < k ∧
          (f = (k : ℤ) * (g j : ℤ) - (g i : ℤ) ∨
            S.numericalFrobenius - f = (k : ℤ) * (g j : ℤ) - (g i : ℤ))) := by
  rfl

/-- Logical characterization of `IsGoodPF`. -/
@[simp, grind =]
theorem isGoodPF_iff {S : AddSubmonoid ℕ} {e : ℕ} {g : Fin e → ℕ} {f : ℤ} :
    IsGoodPF S g f ↔
      f ∈ S.pseudoFrobeniusSet ∧ f ≠ S.numericalFrobenius ∧
        ∃ i j : Fin e, i ≠ j ∧ ∃ k : ℕ, 0 < k ∧
          (f = (k : ℤ) * (g j : ℤ) - (g i : ℤ) ∨
            S.numericalFrobenius - f = (k : ℤ) * (g j : ℤ) - (g i : ℤ)) :=
  Iff.rfl

/-- The set `PF_g(S)` of good pseudo-Frobenius numbers of `S` with respect to `g`. -/
def goodPF (S : AddSubmonoid ℕ) {e : ℕ} (g : Fin e → ℕ) : Set ℤ :=
  {f : ℤ | IsGoodPF S g f}

/-- Membership characterization for `goodPF`. -/
@[simp, grind =]
theorem mem_goodPF_iff {S : AddSubmonoid ℕ} {e : ℕ} {g : Fin e → ℕ} {f : ℤ} :
    f ∈ goodPF S g ↔ IsGoodPF S g f :=
  Iff.rfl

/-- The set `PF_b(S)` of bad pseudo-Frobenius numbers: elements of `PF(S) \ {F(S)}` that are
not good. -/
def badPF (S : AddSubmonoid ℕ) {e : ℕ} (g : Fin e → ℕ) : Set ℤ :=
  {f : ℤ | f ∈ S.pseudoFrobeniusSet ∧ f ≠ S.numericalFrobenius ∧ ¬ IsGoodPF S g f}

/-- Membership characterization for `badPF`. -/
@[simp, grind =]
theorem mem_badPF_iff {S : AddSubmonoid ℕ} {e : ℕ} {g : Fin e → ℕ} {f : ℤ} :
    f ∈ badPF S g ↔ f ∈ S.pseudoFrobeniusSet ∧ f ≠ S.numericalFrobenius ∧ ¬ IsGoodPF S g f :=
  Iff.rfl

/-- Property `(a)` for a pair of `e × e` matrices `A, B`: there are `e * (e - 1)` total zero
entries across `A` and `B`, and for every `i ≠ j` exactly one of `A i j` and `B j i` is `0`. -/
def HasPropA {e : ℕ} (A B : Matrix (Fin e) (Fin e) ℤ) : Prop :=
  (Finset.univ.filter fun p : Fin e × Fin e ↦ A p.1 p.2 = 0).card +
      (Finset.univ.filter fun p : Fin e × Fin e ↦ B p.1 p.2 = 0).card =
    e * (e - 1) ∧
    ∀ i j : Fin e, i ≠ j → (A i j = 0 ↔ B j i ≠ 0)

/-- Logical characterization of `HasPropA`. -/
@[simp, grind =]
theorem hasPropA_iff {e : ℕ} {A B : Matrix (Fin e) (Fin e) ℤ} :
    HasPropA A B ↔
      (Finset.univ.filter fun p : Fin e × Fin e ↦ A p.1 p.2 = 0).card +
          (Finset.univ.filter fun p : Fin e × Fin e ↦ B p.1 p.2 = 0).card =
        e * (e - 1) ∧
        ∀ i j : Fin e, i ≠ j → (A i j = 0 ↔ B j i ≠ 0) :=
  Iff.rfl

/-- Line condition for a `5 × 5` matrix: every row and every column has exactly two strictly
positive entries and exactly two zero entries. -/
def HasTwoPosTwoZeroLines (A : Matrix (Fin 5) (Fin 5) ℤ) : Prop :=
  (∀ i : Fin 5,
      (Finset.univ.filter fun j : Fin 5 ↦ 0 < A i j).card = 2 ∧
        (Finset.univ.filter fun j : Fin 5 ↦ A i j = 0).card = 2) ∧
    (∀ j : Fin 5,
      (Finset.univ.filter fun i : Fin 5 ↦ 0 < A i j).card = 2 ∧
        (Finset.univ.filter fun i : Fin 5 ↦ A i j = 0).card = 2)

/-- Logical characterization of `HasTwoPosTwoZeroLines`. -/
@[simp, grind =]
theorem hasTwoPosTwoZeroLines_iff {A : Matrix (Fin 5) (Fin 5) ℤ} :
    HasTwoPosTwoZeroLines A ↔
      (∀ i : Fin 5,
          (Finset.univ.filter fun j : Fin 5 ↦ 0 < A i j).card = 2 ∧
            (Finset.univ.filter fun j : Fin 5 ↦ A i j = 0).card = 2) ∧
        (∀ j : Fin 5,
          (Finset.univ.filter fun i : Fin 5 ↦ 0 < A i j).card = 2 ∧
            (Finset.univ.filter fun i : Fin 5 ↦ A i j = 0).card = 2) :=
  Iff.rfl

/-- Property `(b)` for a pair of `5 × 5` matrices `A, B`: each row and column of both `A` and
`B` contains exactly two positive entries and two zeroes. -/
def HasPropB (A B : Matrix (Fin 5) (Fin 5) ℤ) : Prop :=
  HasTwoPosTwoZeroLines A ∧ HasTwoPosTwoZeroLines B

/-- Logical characterization of `HasPropB`. -/
@[simp, grind =]
theorem hasPropB_iff {A B : Matrix (Fin 5) (Fin 5) ℤ} :
    HasPropB A B ↔ HasTwoPosTwoZeroLines A ∧ HasTwoPosTwoZeroLines B :=
  Iff.rfl

/-- Two square matrices `M, M'` of order `n` have the *same $0$-configuration* if `M i j = 0 ↔
M' i j = 0` for all `i, j`. -/
def HasSameZeroConfig {α : Type*} [Zero α] {n : ℕ} (M M' : Matrix (Fin n) (Fin n) α) : Prop :=
  ∀ i j : Fin n, M i j = 0 ↔ M' i j = 0

/-- Logical characterization of `HasSameZeroConfig`. -/
@[simp, grind =]
theorem hasSameZeroConfig_iff {α : Type*} [Zero α] {n : ℕ}
    {M M' : Matrix (Fin n) (Fin n) α} :
    HasSameZeroConfig M M' ↔ ∀ i j : Fin n, M i j = 0 ↔ M' i j = 0 :=
  Iff.rfl

/-- Reflexivity of `HasSameZeroConfig`. -/
theorem HasSameZeroConfig.refl {α : Type*} [Zero α] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) α) : HasSameZeroConfig M M :=
  fun _ _ ↦ Iff.rfl

/-- Symmetry of `HasSameZeroConfig`. -/
theorem HasSameZeroConfig.symm {α : Type*} [Zero α] {n : ℕ}
    {M M' : Matrix (Fin n) (Fin n) α} (h : HasSameZeroConfig M M') :
    HasSameZeroConfig M' M :=
  fun i j ↦ (h i j).symm

/-- Transitivity of `HasSameZeroConfig`. -/
theorem HasSameZeroConfig.trans {α : Type*} [Zero α] {n : ℕ}
    {M₁ M₂ M₃ : Matrix (Fin n) (Fin n) α}
    (h₁₂ : HasSameZeroConfig M₁ M₂) (h₂₃ : HasSameZeroConfig M₂ M₃) :
    HasSameZeroConfig M₁ M₃ :=
  fun i j ↦ (h₁₂ i j).trans (h₂₃ i j)

/-- The Boolean $0$-configuration matrix of an integer matrix `A`, recording
`decide (A i j = 0)`. -/
def zeroConfig {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) Bool :=
  Matrix.of fun i j ↦ decide (A i j = 0)

/-- Evaluation of `zeroConfig`. -/
@[simp, grind =]
theorem zeroConfig_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) :
    zeroConfig A i j = decide (A i j = 0) := by
  rfl

/-- `zeroConfig A = zeroConfig B` if and only if `HasSameZeroConfig A B`. -/
theorem zeroConfig_eq_iff_hasSameZeroConfig {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℤ) :
    zeroConfig A = zeroConfig B ↔ HasSameZeroConfig A B := by
  refine ⟨fun h i j ↦ ?_, fun h ↦ ?_⟩
  · have hij := congrFun (congrFun h i) j
    simpa [zeroConfig_apply] using hij
  · ext i j
    simp [zeroConfig_apply, h i j]

/-- Predicate characterizing valid $0$-configurations of `5 × 5` matrices satisfying property `(b)`
with nonzero diagonal (`a_{ii} = -1`, two zeroes and two positive entries in every row and column,
encoded as `true` at zero entries). -/
def IsValidZeroConfig5 (C : Matrix (Fin 5) (Fin 5) Bool) : Prop :=
  (∀ i : Fin 5, C i i = false) ∧
    (∀ i : Fin 5, (Finset.univ.filter fun j : Fin 5 ↦ C i j = true).card = 2) ∧
    (∀ j : Fin 5, (Finset.univ.filter fun i : Fin 5 ↦ C i j = true).card = 2)

/-- Logical characterization of `IsValidZeroConfig5`. -/
@[simp, grind =]
theorem isValidZeroConfig5_iff {C : Matrix (Fin 5) (Fin 5) Bool} :
    IsValidZeroConfig5 C ↔
      (∀ i : Fin 5, C i i = false) ∧
        (∀ i : Fin 5, (Finset.univ.filter fun j : Fin 5 ↦ C i j = true).card = 2) ∧
        (∀ j : Fin 5, (Finset.univ.filter fun i : Fin 5 ↦ C i j = true).card = 2) :=
  Iff.rfl

/-- Decidability of `IsValidZeroConfig5`. -/
instance instDecidablePredIsValidZeroConfig5 : DecidablePred IsValidZeroConfig5 :=
  fun _ ↦ decidable_of_iff _ isValidZeroConfig5_iff.symm

end GoodBadAndZeroConfig

end Papers.arxiv_2208_14100
