module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darij Grinberg, "On the principal minors of
   the powers of a matrix", arXiv:2204.07885, https://arxiv.org/abs/2204.07885. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.LinearAlgebra.Matrix.Minor

import PaperLib.LinearAlgebra.Matrix.VanishingPrincipalMinor
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Ordered Submatrices, Minor Substructures, and Resolvent Matrix Power Series

This module develops the submatrix, determinantal-perturbation, algebraic-substructure, and formal
power series foundations used in Darij Grinberg's *On the principal minors of the powers of a
matrix* (`arXiv:2204.07885v2`):

1. **Ordered submatrices and deleted-row/column bridges**:
   `orderedSubmatrix` ($\mathrm{sub}_I^J B$) and `orderedSquareSubmatrix` on `Fin`-indexed
   matrices via `Finset.orderEmbOfFin`, scalar/map compatibility, the diagonal identity
   `(orderedSquareSubmatrix B I I rfl).det = B.principalMinor I`, and the row/column-deletion
   reindexing identity `principalMinor_submatrix_succAbove`.
2. **Determinant perturbation identities**:
   `det_add_diagonal_compl` expanding `(C + diagonal d).det` over principal minors and
   complementary diagonal products, together with the scalar identity specialization
   `det_add_smul_one_eq_sum_principalMinor`.
3. **Principal-minor subring and quasiprincipal-minor $\mathbb{Z}$-submodule**:
   `principalMinorSubring` ($\mathcal{P}$), ring-homomorphism functoriality
   `principalMinorSubring_map`, the four-clause index relation `IsQuasiprincipalMinorPair` with its
   common-superset characterization `isQuasiprincipalMinorPair_iff_exists_erase` and the $n \ge 7$
   example `isQuasiprincipalMinorPair_fin_add_seven`, `quasiprincipalMinors`, and
   `quasiprincipalMinorSubmodule` ($\mathcal{K}_{i,j}$).
4. **Matrix formal power series isomorphism and resolvent identities**:
   `powerSeriesEquiv : Matrix ι ι (PowerSeries R) ≃+* PowerSeries (Matrix ι ι R)` over any
   semiring `R`, the resolvent matrix `resolventPowerSeries` ($I - t A$) and geometric power
   series matrix `geomPowerSeries` ($\sum_{m \ge 0} t^m A^m$), their two-sided inverse identities
   over any ring `R`, the adjugate-inverse entry formula, the principal-minor expansion of
   `(resolventPowerSeries A).det`, and closure of both `(resolventPowerSeries A).det` and its
   power-series inverse under `principalMinorSubring`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2204_07885`:

* `orderedSubmatrix`, `orderedSquareSubmatrix`, `det_orderedSquareSubmatrix_self`,
  `principalMinor_submatrix_succAbove`, `det_orderedSquareSubmatrix_compl_singleton`
* `det_add_diagonal_compl`, `det_add_smul_one_eq_sum_principalMinor`
* `principalMinorSubring`, `principalMinor_mem_principalMinorSubring`,
  `principalMinorSubring_map`
* `IsQuasiprincipalMinorPair`, `isQuasiprincipalMinorPair_iff_exists_erase`,
  `isQuasiprincipalMinorPair_fin_add_seven`, `quasiprincipalMinors`,
  `apply_mem_quasiprincipalMinors`, `quasiprincipalMinorSubmodule`
* `powerSeriesEquiv`, `resolventPowerSeries`, `geomPowerSeries`,
  `resolventPowerSeries_mul_geomPowerSeries`, `geomPowerSeries_mul_resolventPowerSeries`,
  `inv_resolventPowerSeries`, `coeff_inv_resolventPowerSeries`,
  `inv_resolventPowerSeries_apply_eq_ringInverse_det_mul_adjugate`
* `det_resolventPowerSeries`, `constantCoeff_det_resolventPowerSeries`,
  `coeff_det_resolventPowerSeries_mem_principalMinorSubring`,
  `coeff_ringInverse_det_resolventPowerSeries_mem_principalMinorSubring`

## Source correspondence

* Section 2 (`main.tex`, lines 263–267 & 307–320):
  `principalMinorSubring`, `principalMinor_mem_principalMinorSubring`,
  `principalMinorSubring_map`.
* Section 3 (lines 387–415 & Equation , lines 439–442):
  `orderedSubmatrix`, `orderedSquareSubmatrix`, `det_orderedSquareSubmatrix_self`,
  `det_orderedSquareSubmatrix_compl_singleton`, `det_add_smul_one_eq_sum_principalMinor`.
* Section 4 (lines 468–569 & 606–626, Equations , ,
  , ):
  `powerSeriesEquiv`, `resolventPowerSeries`, `geomPowerSeries`,
  `resolventPowerSeries_mul_geomPowerSeries`, `geomPowerSeries_mul_resolventPowerSeries`,
  `isUnit_resolventPowerSeries`, `isUnit_det_resolventPowerSeries`, `inv_resolventPowerSeries`,
  `coeff_inv_resolventPowerSeries`,
  `inv_resolventPowerSeries_apply_eq_ringInverse_det_mul_adjugate`,
  `det_resolventPowerSeries`, `constantCoeff_det_resolventPowerSeries`,
  `coeff_det_resolventPowerSeries_mem_principalMinorSubring`,
  `coeff_ringInverse_det_resolventPowerSeries_mem_principalMinorSubring`,
  `principalMinor_submatrix_succAbove`.
* Section 5 (lines 669–683 & 744–751, Theorem 5.1 /  definitions and
  diagonal perturbation expansion):
  `IsQuasiprincipalMinorPair`, `isQuasiprincipalMinorPair_iff_exists_erase`,
  `isQuasiprincipalMinorPair_fin_add_seven`, `quasiprincipalMinors`,
  `det_orderedSquareSubmatrix_mem_quasiprincipalMinors`, `apply_mem_quasiprincipalMinors`,
  `quasiprincipalMinorSubmodule`, `det_add_diagonal_compl`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_07885

open Matrix

/-! ### Ordered submatrices and deleted-row/column bridges -/

section OrderedSubmatrix

/-- The submatrix $\mathrm{sub}_I^J B$ of a `Fin u × Fin v` matrix `B` extracted along the
strictly increasing enumerations of `I : Finset (Fin u)` and `J : Finset (Fin v)`. -/
def orderedSubmatrix {u v : ℕ} {R : Type*} (B : Matrix (Fin u) (Fin v) R)
    (I : Finset (Fin u)) (J : Finset (Fin v)) : Matrix (Fin I.card) (Fin J.card) R :=
  B.submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin rfl)

/-- Definitional expansion of `orderedSubmatrix`. -/
theorem orderedSubmatrix_def {u v : ℕ} {R : Type*} (B : Matrix (Fin u) (Fin v) R)
    (I : Finset (Fin u)) (J : Finset (Fin v)) :
    orderedSubmatrix B I J = B.submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin rfl) := by
  rfl

@[simp, grind =]
theorem orderedSubmatrix_apply {u v : ℕ} {R : Type*} (B : Matrix (Fin u) (Fin v) R)
    (I : Finset (Fin u)) (J : Finset (Fin v)) (x : Fin I.card) (y : Fin J.card) :
    orderedSubmatrix B I J x y = B (I.orderEmbOfFin rfl x) (J.orderEmbOfFin rfl y) := by
  rfl

/-- The square submatrix $\mathrm{sub}_I^J B$ of size `I.card × I.card` extracted from a square
matrix `B : Matrix (Fin n) (Fin n) R` along subsets `I, J : Finset (Fin n)` of equal cardinality. -/
def orderedSquareSubmatrix {n : ℕ} {R : Type*} (B : Matrix (Fin n) (Fin n) R)
    (I J : Finset (Fin n)) (h : I.card = J.card) : Matrix (Fin I.card) (Fin I.card) R :=
  B.submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin h.symm)

/-- Definitional expansion of `orderedSquareSubmatrix`. -/
theorem orderedSquareSubmatrix_def {n : ℕ} {R : Type*} (B : Matrix (Fin n) (Fin n) R)
    (I J : Finset (Fin n)) (h : I.card = J.card) :
    orderedSquareSubmatrix B I J h =
      B.submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin h.symm) := by
  rfl

@[simp, grind =]
theorem orderedSquareSubmatrix_apply {n : ℕ} {R : Type*} (B : Matrix (Fin n) (Fin n) R)
    (I J : Finset (Fin n)) (h : I.card = J.card) (x y : Fin I.card) :
    orderedSquareSubmatrix B I J h x y = B (I.orderEmbOfFin rfl x) (J.orderEmbOfFin h.symm y) := by
  rfl

/-- Compatibility of `orderedSquareSubmatrix` with entrywise scalar multiplication. -/
@[simp, grind =]
theorem orderedSquareSubmatrix_smul {n : ℕ} {S R : Type*} [SMul S R] (c : S)
    (B : Matrix (Fin n) (Fin n) R) (I J : Finset (Fin n)) (h : I.card = J.card) :
    orderedSquareSubmatrix (c • B) I J h = c • orderedSquareSubmatrix B I J h := by
  rfl

/-- Compatibility of `orderedSquareSubmatrix` with entrywise function application. -/
@[simp, grind =]
theorem orderedSquareSubmatrix_map {n : ℕ} {R S : Type*} (B : Matrix (Fin n) (Fin n) R)
    (f : R → S) (I J : Finset (Fin n)) (h : I.card = J.card) :
    orderedSquareSubmatrix (B.map f) I J h = (orderedSquareSubmatrix B I J h).map f := by
  rfl

/-- On equal row and column index sets `I = J`, the determinant of
`orderedSquareSubmatrix B I I rfl` agrees with the principal minor `B.principalMinor I`. -/
@[simp, grind =]
theorem det_orderedSquareSubmatrix_self {n : ℕ} {R : Type*} [CommRing R]
    (B : Matrix (Fin n) (Fin n) R) (I : Finset (Fin n)) :
    (orderedSquareSubmatrix B I I rfl).det = B.principalMinor I := by
  rw [principalMinor_def, orderedSquareSubmatrix_def]
  let e : Fin I.card ≃ I := (I.orderIsoOfFin rfl).toEquiv
  have hsub : (B.submatrix (Subtype.val : I → Fin n) Subtype.val).submatrix e e =
      B.submatrix (I.orderEmbOfFin rfl) (I.orderEmbOfFin rfl) := by
    ext x y
    simp [e]
  rw [← hsub, det_submatrix_equiv_self]

/-- Deleting row `i` and column `j` via `({i}ᶜ)` and `({j}ᶜ)` in `orderedSquareSubmatrix` has the
same determinant as `B.submatrix i.succAbove j.succAbove`. -/
theorem det_orderedSquareSubmatrix_compl_singleton {n : ℕ} {R : Type*} [CommRing R]
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (i j : Fin (n + 1))
    (h : ({i}ᶜ : Finset (Fin (n + 1))).card = ({j}ᶜ : Finset (Fin (n + 1))).card) :
    (orderedSquareSubmatrix B ({i}ᶜ) ({j}ᶜ) h).det =
      (B.submatrix i.succAbove j.succAbove).det := by
  have hi_card : ({i}ᶜ : Finset (Fin (n + 1))).card = n := by simp [Finset.card_compl]
  let e : Fin n ≃ Fin ({i}ᶜ : Finset (Fin (n + 1))).card := finCongr hi_card.symm
  have hsub : (orderedSquareSubmatrix B ({i}ᶜ) ({j}ᶜ) h).submatrix e e =
      B.submatrix i.succAbove j.succAbove := by
    ext x y
    simp [e, orderedSquareSubmatrix_apply, Finset.orderEmbOfFin_compl_singleton_apply]
  rw [← hsub, det_submatrix_equiv_self]

/-- The `P`-principal minor of the principal `(n × n)` submatrix obtained from
`A : Matrix (Fin (n + 1)) (Fin (n + 1)) R` by deleting row and column `i` equals the principal
minor of `A` on `P.map ⟨i.succAbove, Fin.succAbove_right_injective⟩`. -/
theorem principalMinor_submatrix_succAbove {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (i : Fin (n + 1)) (P : Finset (Fin n)) :
    (A.submatrix i.succAbove i.succAbove).principalMinor P =
      A.principalMinor (P.map ⟨i.succAbove, Fin.succAbove_right_injective⟩) :=
  principalMinor_submatrix A ⟨i.succAbove, Fin.succAbove_right_injective⟩ P

end OrderedSubmatrix

/-! ### Determinant perturbation identities -/

section DetPerturbation

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- Determinant expansion of a matrix perturbed by a diagonal matrix, indexed by the subset `P` of
columns selected from `C`:
`(C + diagonal d).det = ∑ P : Finset ι, C.principalMinor P * ∏ k ∈ Pᶜ, d k`. -/
theorem det_add_diagonal_compl (C : Matrix ι ι R) (d : ι → R) :
    (C + diagonal d).det = ∑ P : Finset ι, C.principalMinor P * ∏ k ∈ Pᶜ, d k := by
  rw [add_comm, det_diagonal_add]
  let e : Finset ι ≃ Finset ι := ⟨Compl.compl, Compl.compl, compl_compl, compl_compl⟩
  refine Fintype.sum_equiv e _ _ fun s ↦ ?_
  simp [e, mul_comm]

/-- Determinant expansion of `B + x • 1` as a sum over all principal minors of `B`:
`(B + x • 1).det = ∑ P : Finset ι, B.principalMinor P * x ^ (Fintype.card ι - P.card)`. -/
theorem det_add_smul_one_eq_sum_principalMinor (B : Matrix ι ι R) (x : R) :
    (B + x • (1 : Matrix ι ι R)).det =
      ∑ P : Finset ι, B.principalMinor P * x ^ (Fintype.card ι - P.card) := by
  have hsmul : x • (1 : Matrix ι ι R) = diagonal (fun _ : ι ↦ x) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [hsmul, det_add_diagonal_compl]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  rw [Finset.prod_const, Finset.card_compl]

end DetPerturbation

/-! ### Principal-minor subring and quasiprincipal-minor submodule -/

section PrincipalMinorSubring

/-- The subring of `R` generated by all principal minors of a square matrix `A : Matrix ι ι R`. -/
def principalMinorSubring {ι R : Type*} [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) : Subring R :=
  Subring.closure (Set.range A.principalMinor)

/-- Definitional expansion of `principalMinorSubring`. -/
theorem principalMinorSubring_def {ι R : Type*} [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) :
    principalMinorSubring A = Subring.closure (Set.range A.principalMinor) := by
  rfl

/-- Every principal minor `A.principalMinor s` belongs to `principalMinorSubring A`. -/
theorem principalMinor_mem_principalMinorSubring {ι R : Type*} [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) (s : Finset ι) :
    A.principalMinor s ∈ principalMinorSubring A :=
  Subring.subset_closure ⟨s, rfl⟩

/-- Entrywise application of a ring homomorphism `f : R →+* S` maps `principalMinorSubring A` onto
`principalMinorSubring (A.map f)`. -/
theorem principalMinorSubring_map {ι R S : Type*} [DecidableEq ι] [CommRing R] [CommRing S]
    (A : Matrix ι ι R) (f : R →+* S) :
    principalMinorSubring (A.map f) = (principalMinorSubring A).map f := by
  rw [principalMinorSubring_def, principalMinorSubring_def]
  refine le_antisymm (Subring.closure_le.mpr ?_)
    (Subring.map_le_iff_le_comap.mpr (Subring.closure_le.mpr ?_))
  · rintro _ ⟨s, rfl⟩
    exact ⟨A.principalMinor s, Subring.subset_closure ⟨s, rfl⟩, (principalMinor_map f A s).symm⟩
  · rintro _ ⟨s, rfl⟩
    rw [SetLike.mem_coe, Subring.mem_comap, ← principalMinor_map]
    exact Subring.subset_closure ⟨s, rfl⟩

end PrincipalMinorSubring

section QuasiprincipalMinors

/-- A pair `(I, J)` of index subsets of `Fin n` is an `(i, j)`-quasiprincipal minor index pair if
`i ∈ I`, `j ∈ J`, `I.card = J.card`, and `J = insert j (I.erase i)`. -/
@[expose] def IsQuasiprincipalMinorPair {n : ℕ} (i j : Fin n) (I J : Finset (Fin n)) : Prop :=
  i ∈ I ∧ j ∈ J ∧ I.card = J.card ∧ J = insert j (I.erase i)

/-- Definitional expansion of `IsQuasiprincipalMinorPair`. -/
theorem isQuasiprincipalMinorPair_def {n : ℕ} (i j : Fin n) (I J : Finset (Fin n)) :
    IsQuasiprincipalMinorPair i j I J =
      (i ∈ I ∧ j ∈ J ∧ I.card = J.card ∧ J = insert j (I.erase i)) :=
  rfl

@[simp, grind =]
theorem isQuasiprincipalMinorPair_iff {n : ℕ} (i j : Fin n) (I J : Finset (Fin n)) :
    IsQuasiprincipalMinorPair i j I J ↔
      i ∈ I ∧ j ∈ J ∧ I.card = J.card ∧ J = insert j (I.erase i) :=
  Iff.rfl

/-- For distinct indices `i ≠ j`, `(I, J)` is an `(i, j)`-quasiprincipal minor pair if and only if
there exists a common superset `P` containing both `i` and `j` such that `I = P.erase j` and
`J = P.erase i`. -/
theorem isQuasiprincipalMinorPair_iff_exists_erase {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (I J : Finset (Fin n)) :
    IsQuasiprincipalMinorPair i j I J ↔
      ∃ P : Finset (Fin n), i ∈ P ∧ j ∈ P ∧ I = P.erase j ∧ J = P.erase i := by
  rw [isQuasiprincipalMinorPair_iff]
  constructor
  · rintro ⟨hi, _, hcard, hJ⟩
    have hjI : j ∉ I := by
      intro hj_mem
      have hj_er : j ∈ I.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj_mem⟩
      rw [hJ, Finset.insert_eq_of_mem hj_er, Finset.card_erase_of_mem hi] at hcard
      have hpos : 1 ≤ I.card := Finset.one_le_card.mpr ⟨i, hi⟩
      omega
    refine ⟨insert j I, Finset.mem_insert_of_mem hi, Finset.mem_insert_self j I,
      (Finset.erase_insert hjI).symm, ?_⟩
    ext x
    simp only [hJ, Finset.mem_erase, Finset.mem_insert]
    constructor
    · rintro (rfl | ⟨hxi, hxI⟩)
      · exact ⟨hij.symm, Or.inl rfl⟩
      · exact ⟨hxi, Or.inr hxI⟩
    · rintro ⟨hxi, rfl | hxI⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hxi, hxI⟩
  · rintro ⟨P, hiP, hjP, rfl, rfl⟩
    refine ⟨Finset.mem_erase.mpr ⟨hij, hiP⟩, Finset.mem_erase.mpr ⟨hij.symm, hjP⟩, ?_, ?_⟩
    · rw [Finset.card_erase_of_mem hjP, Finset.card_erase_of_mem hiP]
    · rw [Finset.erase_right_comm, Finset.insert_erase (Finset.mem_erase.mpr ⟨hij.symm, hjP⟩)]

/-- Concrete benchmark on `Fin (n + 7)`: the index subsets `{0, 1, 6}` and `{1, 4, 6}` form a
`(0, 4)`-quasiprincipal minor pair (corresponding in 1-based indexing to `{1, 2, 7}` and
`{2, 5, 7}` for `(1, 5)`). -/
theorem isQuasiprincipalMinorPair_fin_add_seven (n : ℕ) :
    IsQuasiprincipalMinorPair (⟨0, by omega⟩ : Fin (n + 7)) ⟨4, by omega⟩
      {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨6, by omega⟩}
      {⟨1, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩} := by
  rw [isQuasiprincipalMinorPair_iff]
  refine ⟨by simp, by simp, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem (by simp [Fin.ext_iff]),
      Finset.card_insert_of_notMem (by simp [Fin.ext_iff]), Finset.card_singleton,
      Finset.card_insert_of_notMem (by simp [Fin.ext_iff]),
      Finset.card_insert_of_notMem (by simp [Fin.ext_iff]), Finset.card_singleton]
  · rw [Finset.erase_insert (by simp [Fin.ext_iff])]
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto

/-- The set of all `(i, j)`-quasiprincipal minors of `A : Matrix (Fin n) (Fin n) R`. -/
def quasiprincipalMinors {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) : Set R :=
  {x : R | ∃ (I J : Finset (Fin n)) (hIJ : IsQuasiprincipalMinorPair i j I J),
    x = (orderedSquareSubmatrix A I J hIJ.2.2.1).det}

/-- Definitional expansion of `quasiprincipalMinors`. -/
theorem quasiprincipalMinors_def {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    quasiprincipalMinors A i j =
      {x : R | ∃ (I J : Finset (Fin n)) (hIJ : IsQuasiprincipalMinorPair i j I J),
        x = (orderedSquareSubmatrix A I J hIJ.2.2.1).det} := by
  rfl

/-- Every determinant `(orderedSquareSubmatrix A I J hIJ.2.2.1).det` for an `(i, j)`-quasiprincipal
minor pair `(I, J)` belongs to `quasiprincipalMinors A i j`. -/
theorem det_orderedSquareSubmatrix_mem_quasiprincipalMinors {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) {i j : Fin n} {I J : Finset (Fin n)}
    (hIJ : IsQuasiprincipalMinorPair i j I J) :
    (orderedSquareSubmatrix A I J hIJ.2.2.1).det ∈ quasiprincipalMinors A i j :=
  ⟨I, J, hIJ, rfl⟩

/-- Every matrix entry `A i j` is an `(i, j)`-quasiprincipal minor of `A`, witnessed by the
singleton index sets `I = {i}` and `J = {j}`. -/
theorem apply_mem_quasiprincipalMinors {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    A i j ∈ quasiprincipalMinors A i j := by
  have hIJ : IsQuasiprincipalMinorPair i j {i} {j} := by simp
  refine ⟨{i}, {j}, hIJ, ?_⟩
  let x₀ : Fin ({i} : Finset (Fin n)).card := ⟨0, by simp⟩
  have hsub : Subsingleton (Fin ({i} : Finset (Fin n)).card) := by
    rw [Finset.card_singleton]
    infer_instance
  rw [det_eq_elem_of_subsingleton _ x₀, orderedSquareSubmatrix_apply]
  have hx : ({i} : Finset (Fin n)).orderEmbOfFin rfl x₀ = i := by
    have hmem := Finset.orderEmbOfFin_mem ({i} : Finset (Fin n)) rfl x₀
    exact Finset.mem_singleton.mp hmem
  have hy : ({j} : Finset (Fin n)).orderEmbOfFin hIJ.2.2.1.symm x₀ = j := by
    have hmem := Finset.orderEmbOfFin_mem ({j} : Finset (Fin n)) hIJ.2.2.1.symm x₀
    exact Finset.mem_singleton.mp hmem
  rw [hx, hy]

/-- The `ℤ`-submodule of `R` spanned by all `(i, j)`-quasiprincipal minors of `A`. -/
def quasiprincipalMinorSubmodule {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) : Submodule ℤ R :=
  Submodule.span ℤ (quasiprincipalMinors A i j)

/-- Definitional expansion of `quasiprincipalMinorSubmodule`. -/
theorem quasiprincipalMinorSubmodule_def {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    quasiprincipalMinorSubmodule A i j = Submodule.span ℤ (quasiprincipalMinors A i j) := by
  rfl

/-- Every `(i, j)`-quasiprincipal minor belongs to `quasiprincipalMinorSubmodule A i j`. -/
theorem subset_quasiprincipalMinorSubmodule {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    quasiprincipalMinors A i j ⊆ (quasiprincipalMinorSubmodule A i j : Set R) :=
  Submodule.subset_span

/-- Every `(i, j)`-quasiprincipal minor determinant belongs to
`quasiprincipalMinorSubmodule A i j`. -/
theorem det_orderedSquareSubmatrix_mem_quasiprincipalMinorSubmodule {n : ℕ} {R : Type*}
    [CommRing R] (A : Matrix (Fin n) (Fin n) R) {i j : Fin n} {I J : Finset (Fin n)}
    (hIJ : IsQuasiprincipalMinorPair i j I J) :
    (orderedSquareSubmatrix A I J hIJ.2.2.1).det ∈ quasiprincipalMinorSubmodule A i j :=
  subset_quasiprincipalMinorSubmodule A i j
    (det_orderedSquareSubmatrix_mem_quasiprincipalMinors A hIJ)

end QuasiprincipalMinors

/-! ### Matrix formal power series isomorphism and resolvent identities -/

section PowerSeriesEquiv

/-- Canonical ring isomorphism between matrices of formal power series `Matrix ι ι (PowerSeries R)`
and formal power series with matrix coefficients `PowerSeries (Matrix ι ι R)` over any semiring
`R`. -/
noncomputable def powerSeriesEquiv {ι R : Type*} [Fintype ι] [DecidableEq ι] [Semiring R] :
    Matrix ι ι (PowerSeries R) ≃+* PowerSeries (Matrix ι ι R) where
  toFun M := PowerSeries.mk fun k ↦ Matrix.of fun i j ↦ PowerSeries.coeff k (M i j)
  invFun F := Matrix.of fun i j ↦ PowerSeries.mk fun k ↦ PowerSeries.coeff k F i j
  left_inv M := by
    ext i j k
    simp
  right_inv F := by
    ext k i j
    simp
  map_add' M N := by
    ext k i j
    simp
  map_mul' M N := by
    ext k i j
    simp only [PowerSeries.coeff_mk, of_apply, Matrix.mul_apply, map_sum, PowerSeries.coeff_mul,
      Matrix.sum_apply]
    exact Finset.sum_comm

/-- Definitional expansion of `powerSeriesEquiv`. -/
theorem powerSeriesEquiv_def {ι R : Type*} [Fintype ι] [DecidableEq ι] [Semiring R]
    (M : Matrix ι ι (PowerSeries R)) :
    powerSeriesEquiv M =
      PowerSeries.mk fun k ↦ Matrix.of fun i j ↦ PowerSeries.coeff k (M i j) := by
  rfl

@[simp, grind =]
theorem coeff_powerSeriesEquiv_apply {ι R : Type*} [Fintype ι] [DecidableEq ι] [Semiring R]
    (M : Matrix ι ι (PowerSeries R)) (k : ℕ) (i j : ι) :
    PowerSeries.coeff k (powerSeriesEquiv M) i j = PowerSeries.coeff k (M i j) := by
  simp [powerSeriesEquiv_def]

@[simp, grind =]
theorem powerSeriesEquiv_symm_apply {ι R : Type*} [Fintype ι] [DecidableEq ι] [Semiring R]
    (F : PowerSeries (Matrix ι ι R)) (i j : ι) :
    powerSeriesEquiv.symm F i j = PowerSeries.mk fun k ↦ PowerSeries.coeff k F i j := by
  rfl

/-- The geometric formal power series matrix $\sum_{m \ge 0} X^m A^m$ over a semiring `R`, whose
`(i, j)`-th entry has `m`-th coefficient `(A ^ m) i j`. -/
noncomputable def geomPowerSeries {ι R : Type*} [Fintype ι] [DecidableEq ι] [Semiring R]
    (A : Matrix ι ι R) : Matrix ι ι (PowerSeries R) :=
  Matrix.of fun i j ↦ PowerSeries.mk fun m ↦ (A ^ m) i j

/-- Definitional expansion of `geomPowerSeries`. -/
theorem geomPowerSeries_def {ι R : Type*} [Fintype ι] [DecidableEq ι] [Semiring R]
    (A : Matrix ι ι R) :
    geomPowerSeries A = Matrix.of fun i j ↦ PowerSeries.mk fun m ↦ (A ^ m) i j := by
  rfl

@[simp, grind =]
theorem coeff_geomPowerSeries_apply {ι R : Type*} [Fintype ι] [DecidableEq ι] [Semiring R]
    (A : Matrix ι ι R) (m : ℕ) (i j : ι) :
    PowerSeries.coeff m (geomPowerSeries A i j) = (A ^ m) i j := by
  simp [geomPowerSeries_def]

/-- Under `powerSeriesEquiv`, `geomPowerSeries A` corresponds to the matrix power series
`PowerSeries.mk (fun m ↦ A ^ m)`. -/
theorem powerSeriesEquiv_geomPowerSeries {ι R : Type*} [Fintype ι] [DecidableEq ι] [Semiring R]
    (A : Matrix ι ι R) :
    powerSeriesEquiv (geomPowerSeries A) = PowerSeries.mk fun m ↦ A ^ m := by
  ext m i j
  simp

end PowerSeriesEquiv

section ResolventRing

/-- The resolvent matrix `1 - X • A` in `Matrix ι ι (PowerSeries R)` over any ring `R`, defined
entrywise by `(1 : Matrix ι ι (PowerSeries R)) - A.map (fun a ↦ PowerSeries.C a * PowerSeries.X)`.
-/
noncomputable def resolventPowerSeries {ι R : Type*} [DecidableEq ι] [Ring R]
    (A : Matrix ι ι R) : Matrix ι ι (PowerSeries R) :=
  1 - A.map fun a ↦ PowerSeries.C a * PowerSeries.X

/-- Definitional expansion of `resolventPowerSeries`. -/
theorem resolventPowerSeries_def {ι R : Type*} [DecidableEq ι] [Ring R]
    (A : Matrix ι ι R) :
    resolventPowerSeries A = 1 - A.map fun a ↦ PowerSeries.C a * PowerSeries.X := by
  rfl

@[simp, grind =]
theorem resolventPowerSeries_apply {ι R : Type*} [DecidableEq ι] [Ring R]
    (A : Matrix ι ι R) (i j : ι) :
    resolventPowerSeries A i j =
      (1 : Matrix ι ι (PowerSeries R)) i j - PowerSeries.C (A i j) * PowerSeries.X := by
  rfl

/-- Under `powerSeriesEquiv`, `resolventPowerSeries A` corresponds to
`1 - PowerSeries.C A * PowerSeries.X` in `PowerSeries (Matrix ι ι R)`. -/
theorem powerSeriesEquiv_resolventPowerSeries {ι R : Type*} [Fintype ι] [DecidableEq ι] [Ring R]
    (A : Matrix ι ι R) :
    powerSeriesEquiv (resolventPowerSeries A) = 1 - PowerSeries.C A * PowerSeries.X := by
  ext k i j
  rcases k with _ | k
  · by_cases hij : i = j <;> simp [hij]
  · by_cases hk : k = 0 <;> by_cases hij : i = j <;>
      simp [hk, hij, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_C]

/-- Right-inverse identity `(1 - X A) (∑_{m ≥ 0} X^m A^m) = 1` in `Matrix ι ι (PowerSeries R)` over
any ring `R`. -/
theorem resolventPowerSeries_mul_geomPowerSeries {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [Ring R] (A : Matrix ι ι R) :
    resolventPowerSeries A * geomPowerSeries A = 1 := by
  apply powerSeriesEquiv.injective
  rw [map_mul, map_one, powerSeriesEquiv_resolventPowerSeries, powerSeriesEquiv_geomPowerSeries]
  ext k
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_mk]
  rcases k with _ | k
  · simp
  · rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk,
      ← pow_succ', sub_self, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero k)]

/-- Left-inverse identity `(∑_{m ≥ 0} X^m A^m) (1 - X A) = 1` in `Matrix ι ι (PowerSeries R)` over
any ring `R`. -/
theorem geomPowerSeries_mul_resolventPowerSeries {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [Ring R] (A : Matrix ι ι R) :
    geomPowerSeries A * resolventPowerSeries A = 1 := by
  apply powerSeriesEquiv.injective
  rw [map_mul, map_one, powerSeriesEquiv_resolventPowerSeries, powerSeriesEquiv_geomPowerSeries]
  ext k
  rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mk]
  rcases k with _ | k
  · simp
  · rw [← mul_assoc, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mul_C, PowerSeries.coeff_mk,
      ← pow_succ, sub_self, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero k)]

/-- `resolventPowerSeries A` is a unit in the matrix ring `Matrix ι ι (PowerSeries R)` over any
ring `R`. -/
theorem isUnit_resolventPowerSeries {ι R : Type*} [Fintype ι] [DecidableEq ι] [Ring R]
    (A : Matrix ι ι R) :
    IsUnit (resolventPowerSeries A) :=
  ⟨⟨resolventPowerSeries A, geomPowerSeries A,
    resolventPowerSeries_mul_geomPowerSeries A,
    geomPowerSeries_mul_resolventPowerSeries A⟩, rfl⟩

end ResolventRing

section ResolventCommRing

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- Over a commutative ring `R`, the determinant of `resolventPowerSeries A` is a unit in
`PowerSeries R`. -/
theorem isUnit_det_resolventPowerSeries (A : Matrix ι ι R) :
    IsUnit (resolventPowerSeries A).det :=
  (isUnit_iff_isUnit_det (resolventPowerSeries A)).mp (isUnit_resolventPowerSeries A)

/-- Over a commutative ring `R`, the nonsingular inverse of `resolventPowerSeries A` equals
`geomPowerSeries A`. -/
theorem inv_resolventPowerSeries (A : Matrix ι ι R) :
    (resolventPowerSeries A)⁻¹ = geomPowerSeries A := by
  have hmul := geomPowerSeries_mul_resolventPowerSeries A
  have hinv := (resolventPowerSeries A).mul_nonsing_inv (isUnit_det_resolventPowerSeries A)
  calc (resolventPowerSeries A)⁻¹
      = (geomPowerSeries A * resolventPowerSeries A) * (resolventPowerSeries A)⁻¹ := by
          rw [hmul, Matrix.one_mul]
    _ = geomPowerSeries A * (resolventPowerSeries A * (resolventPowerSeries A)⁻¹) := by
          rw [Matrix.mul_assoc]
    _ = geomPowerSeries A := by rw [hinv, Matrix.mul_one]

/-- The `m`-th formal power series coefficient of the `(i, j)`-th entry of
`(resolventPowerSeries A)⁻¹` equals `(A ^ m) i j`. -/
@[simp, grind =]
theorem coeff_inv_resolventPowerSeries (A : Matrix ι ι R) (m : ℕ) (i j : ι) :
    PowerSeries.coeff m ((resolventPowerSeries A)⁻¹ i j) = (A ^ m) i j := by
  rw [inv_resolventPowerSeries, coeff_geomPowerSeries_apply]

/-- Adjugate formula for the `(i, j)`-th entry of `(resolventPowerSeries A)⁻¹`. -/
theorem inv_resolventPowerSeries_apply_eq_ringInverse_det_mul_adjugate
    (A : Matrix ι ι R) (i j : ι) :
    (resolventPowerSeries A)⁻¹ i j =
      Ring.inverse (resolventPowerSeries A).det * (resolventPowerSeries A).adjugate i j := by
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul]

/-- Expansion of `(resolventPowerSeries A).det` in `PowerSeries R` over all principal minors of
`A`: `(resolventPowerSeries A).det = ∑ P : Finset ι, (-X) ^ P.card * C (A.principalMinor P)`. -/
theorem det_resolventPowerSeries (A : Matrix ι ι R) :
    (resolventPowerSeries A).det =
      ∑ P : Finset ι, (-PowerSeries.X) ^ P.card * PowerSeries.C (A.principalMinor P) := by
  have hdecomp : resolventPowerSeries A =
      (-PowerSeries.X : PowerSeries R) • A.map PowerSeries.C +
        (1 : PowerSeries R) • (1 : Matrix ι ι (PowerSeries R)) := by
    refine Matrix.ext fun i j ↦ ?_
    simp only [resolventPowerSeries_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
      one_smul, smul_eq_mul]
    ring
  rw [hdecomp, det_add_smul_one_eq_sum_principalMinor]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  rw [one_pow, mul_one, principalMinor_smul, principalMinor_map]

/-- The constant coefficient of `(resolventPowerSeries A).det` equals `1`. -/
@[simp, grind =]
theorem constantCoeff_det_resolventPowerSeries (A : Matrix ι ι R) :
    PowerSeries.constantCoeff (resolventPowerSeries A).det = 1 := by
  rw [det_resolventPowerSeries, map_sum, Finset.sum_eq_single ∅]
  · simp
  · intro P _ hP
    have hcard : P.card ≠ 0 := Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hP)
    simp [zero_pow hcard]
  · intro hmem
    exact (hmem (Finset.mem_univ ∅)).elim

/-- Every formal power series coefficient of `(resolventPowerSeries A).det` belongs to
`principalMinorSubring A`. -/
theorem coeff_det_resolventPowerSeries_mem_principalMinorSubring (A : Matrix ι ι R) (k : ℕ) :
    PowerSeries.coeff k (resolventPowerSeries A).det ∈ principalMinorSubring A := by
  rw [det_resolventPowerSeries, map_sum]
  refine (principalMinorSubring A).sum_mem fun P _ ↦ ?_
  have hterm : (-PowerSeries.X : PowerSeries R) ^ P.card * PowerSeries.C (A.principalMinor P) =
      PowerSeries.C ((-1 : R) ^ P.card * A.principalMinor P) * PowerSeries.X ^ P.card := by
    rw [map_mul, map_pow, map_neg, map_one]
    ring
  rw [hterm, PowerSeries.coeff_C_mul_X_pow]
  split_ifs
  · exact (principalMinorSubring A).mul_mem
      ((principalMinorSubring A).pow_mem ((principalMinorSubring A).neg_mem
        (principalMinorSubring A).one_mem) P.card)
      (principalMinor_mem_principalMinorSubring A P)
  · exact (principalMinorSubring A).zero_mem

/-- Every formal power series coefficient of the multiplicative inverse
`Ring.inverse (resolventPowerSeries A).det` in `PowerSeries R` belongs to
`principalMinorSubring A`. -/
theorem coeff_ringInverse_det_resolventPowerSeries_mem_principalMinorSubring
    (A : Matrix ι ι R) (k : ℕ) :
    PowerSeries.coeff k (Ring.inverse (resolventPowerSeries A).det) ∈ principalMinorSubring A := by
  let g : PowerSeries (principalMinorSubring A) :=
    (resolventPowerSeries A).det.toSubring (principalMinorSubring A)
      (coeff_det_resolventPowerSeries_mem_principalMinorSubring A)
  have hg_const : PowerSeries.constantCoeff g = 1 := by
    apply Subtype.ext
    simp [g]
  have hg_unit : IsUnit g := PowerSeries.isUnit_iff_constantCoeff.mpr (hg_const ▸ isUnit_one)
  let u : (PowerSeries (principalMinorSubring A))ˣ := hg_unit.unit
  let φ : PowerSeries (principalMinorSubring A) →+* PowerSeries R :=
    PowerSeries.map (principalMinorSubring A).subtype
  have hmap_u :
      (Units.map φ.toMonoidHom u : PowerSeries R) = (resolventPowerSeries A).det := by
    change φ (u : PowerSeries (principalMinorSubring A)) = (resolventPowerSeries A).det
    rw [IsUnit.unit_spec]
    exact (resolventPowerSeries A).det.map_toSubring (principalMinorSubring A)
      (coeff_det_resolventPowerSeries_mem_principalMinorSubring A)
  rw [← hmap_u, Ring.inverse_unit]
  change PowerSeries.coeff k (φ (↑u⁻¹ : PowerSeries (principalMinorSubring A))) ∈
    principalMinorSubring A
  rw [PowerSeries.coeff_map]
  exact (PowerSeries.coeff k (↑u⁻¹ : PowerSeries (principalMinorSubring A))).2

end ResolventCommRing

end Papers.arxiv_2204_07885
