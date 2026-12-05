module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farrukh Mukhamedov, Otabek Khakimov, Izzat
   Qaralleh, "On $\exp(Der(E))$ of nilpotent evolution algebras", arXiv:2207.02684,
   https://arxiv.org/abs/2207.02684. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.EvolutionAlgebra.Structure
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Tactic.Ring

/-!
# Preliminaries on Nilpotent Evolution Algebras

Formalization of the Section 2 and early Section 3 preliminaries from
*On $\exp(\mathrm{Der}(E))$ of nilpotent evolution algebras* (`arXiv:2207.02684`) by Farrukh
Mukhamedov, Otabek Khakimov, and Izzat Qaralleh, over an arbitrary field `K` in Lean with
standard axioms.

## Main declarations

- **Lower power half-sum formula**: `mulSubmodule_comm`, `lowerPower_eq_iSup_half`
- **Rank of the square submodule and nilpotent triangularization**:
  `finrank_squareSubmodule_eq_rank_structureMatrix`,
  `isNilpotent_iff_exists_strictlyUpperTriangular_fin`
- **Upper-triangular maximal-rank matrices, normalization, and index `2^{n - 1} + 1`**:
  `IsUpperMaxNilpMatrix`, `isUpperMaxNilpMatrix_def`, `isUpperMaxNilpMatrix_iff`,
  `IsNormalizedMaxNilpMatrix`, `isNormalizedMaxNilpMatrix_def`, `isNormalizedMaxNilpMatrix_iff`,
  `IsNormalizedMaxNilpMatrix.toIsUpperMaxNilpMatrix`,
  `rank_le_sub_one_of_strictlyUpperTriangular`, `rank_eq_sub_one_iff_of_strictlyUpperTriangular`,
  `isUpperMaxNilpMatrix_iff_strictlyUpperTriangular_and_rank`,
  `exists_upperMaxNilp_basis_of_isNilpotent_of_finrank_square`,
  `exists_normalizedMaxNilp_basis_of_isNilpotent_of_finrank_square`,
  `isNilpotentOfIndex_two_pow_iff_finrank_square`, `structureMatrix_ne_zero_of_rank_eq`
- **Row-matrix convention and arithmetic invariants `I_A`, `η`**:
  `rowMatrix`, `rowMatrix_def`, `rowMatrix_apply`, `rowMatrix_basis`, `rowMatrix_zero`,
  `rowMatrix_add`, `rowMatrix_sub`, `rowMatrix_neg`, `rowMatrix_smul`, `rowMatrix_one`,
  `rowMatrix_id`, `rowMatrix_comp`, `rowMatrix_pow`, `rowMatrix_injective`,
  `offSuperdiagSupport`, `offSuperdiagSupport_def`, `mem_offSuperdiagSupport_iff`,
  `etaGcd`, `etaGcd_def`, `etaGcd_eq_gcd`, `etaGcd_dvd`, `etaGcd_pos`

## Source correspondence

- `main.tex` (`arXiv:2207.02684`, Section 2 and Section 3):
  - `\eqref{E^k}` (half-sum formula for `E^k`): `lowerPower_eq_iSup_half`.
  - Section 2 (`\mathrm{rank}(A) = \dim(E^2)`): `finrank_squareSubmodule_eq_rank_structureMatrix`.
  - Theorem `\label{thm_ro}`: `isNilpotent_iff_exists_strictlyUpperTriangular_fin`.
  - Equation `\eqref{evolalg}` and maximal-nilindex characterization:
    `IsUpperMaxNilpMatrix`, `IsNormalizedMaxNilpMatrix`,
    `rank_eq_sub_one_iff_of_strictlyUpperTriangular`,
    `exists_upperMaxNilp_basis_of_isNilpotent_of_finrank_square`,
    `exists_normalizedMaxNilp_basis_of_isNilpotent_of_finrank_square`,
    `isNilpotentOfIndex_two_pow_iff_finrank_square`.
  - Section 3 matrix convention and `\eqref{A_a_ijneq0}`, `\eqref{eta}`:
    `rowMatrix`, `offSuperdiagSupport`, `etaGcd`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2207_02684

/-! ### 1. Lower power half-sum formula -/

section LowerPowerHalf

/-- For a commutative multiplication, the product submodule operation is symmetric:
`I * J = J * I`. -/
theorem mulSubmodule_comm {R A : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring A]
    [Module R A] (hcomm : ∀ x y : A, x * y = y * x) (I J : Submodule R A) :
    NonAssocAlgebra.mulSubmodule R I J = NonAssocAlgebra.mulSubmodule R J I := by
  refine le_antisymm ?_ ?_ <;> rw [NonAssocAlgebra.mulSubmodule_le_iff] <;>
    intro x hx y hy <;> rw [hcomm] <;> exact NonAssocAlgebra.mul_mem_mulSubmodule hy hx

/-- Half-sum formula for the lower powers of a commutative non-associative algebra: for `k ≥ 2`,
`E^k = ⨆ i ∈ Finset.Icc 1 (k / 2), E^i * E^{k - i}`. -/
theorem lowerPower_eq_iSup_half {K E : Type*} [Field K] [NonUnitalNonAssocRing E] [Module K E]
    (hcomm : ∀ x y : E, x * y = y * x) {k : ℕ} (hk : 2 ≤ k) :
    NonAssocAlgebra.lowerPower K E k =
      ⨆ i ∈ Finset.Icc 1 (k / 2),
        NonAssocAlgebra.mulSubmodule K (NonAssocAlgebra.lowerPower K E i)
          (NonAssocAlgebra.lowerPower K E (k - i)) := by
  rw [NonAssocAlgebra.lowerPower_eq_iSup K E hk]
  refine le_antisymm (iSup₂_le fun i hi ↦ ?_) (iSup₂_le fun i hi ↦ ?_)
  · simp only [Finset.mem_Ico] at hi
    by_cases hhalf : i ≤ k / 2
    · exact le_iSup₂ (f := fun j _ ↦
        NonAssocAlgebra.mulSubmodule K (NonAssocAlgebra.lowerPower K E j)
          (NonAssocAlgebra.lowerPower K E (k - j))) i (Finset.mem_Icc.mpr ⟨hi.1, hhalf⟩)
    · have hci : k - i ∈ Finset.Icc 1 (k / 2) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hsub : NonAssocAlgebra.mulSubmodule K (NonAssocAlgebra.lowerPower K E i)
            (NonAssocAlgebra.lowerPower K E (k - i)) =
          NonAssocAlgebra.mulSubmodule K (NonAssocAlgebra.lowerPower K E (k - i))
            (NonAssocAlgebra.lowerPower K E (k - (k - i))) := by
        rw [mulSubmodule_comm hcomm, show k - (k - i) = i by omega]
      rw [hsub]
      exact le_iSup₂ (f := fun j _ ↦
        NonAssocAlgebra.mulSubmodule K (NonAssocAlgebra.lowerPower K E j)
          (NonAssocAlgebra.lowerPower K E (k - j))) (k - i) hci
  · simp only [Finset.mem_Icc] at hi
    exact le_iSup₂ (f := fun j _ ↦
      NonAssocAlgebra.mulSubmodule K (NonAssocAlgebra.lowerPower K E j)
        (NonAssocAlgebra.lowerPower K E (k - j))) i (Finset.mem_Ico.mpr ⟨hi.1, by omega⟩)

end LowerPowerHalf

/-! ### 2. Rank of the square submodule and nilpotent triangularization -/

section RankAndTriangularization

/-- For a finite-dimensional evolution algebra with natural basis `b : Module.Basis (Fin n) K E`,
`dim(E²) = rank (structureMatrix b)`. -/
theorem finrank_squareSubmodule_eq_rank_structureMatrix {n : ℕ} {K E : Type*} [Field K]
    [NonUnitalNonAssocRing E] [Module K E] [IsScalarTower K E E] [SMulCommClass K E E]
    (b : Module.Basis (Fin n) K E) (hb : EvolutionAlgebra.IsNaturalBasis b) :
    Module.finrank K (NonAssocAlgebra.squareSubmodule K E) =
      (EvolutionAlgebra.structureMatrix b).rank := by
  rw [← Matrix.rank_transpose, ← EvolutionAlgebra.toMatrix_evolutionOp b,
    Matrix.rank_eq_finrank_range_toLin _ b b, Matrix.toLin_toMatrix,
    EvolutionAlgebra.range_evolutionOp_eq_squareSubmodule b hb]

/-- An `n`-dimensional evolution algebra with natural basis `b : Module.Basis (Fin n) K E` is
nilpotent if and only if it admits a natural basis `c` whose structure matrix is strictly upper
triangular (`∀ i j, j ≤ i → structureMatrix c i j = 0`). -/
theorem isNilpotent_iff_exists_strictlyUpperTriangular_fin {n : ℕ} {K E : Type*} [Field K]
    [NonUnitalNonAssocRing E] [Module K E] [IsScalarTower K E E] [SMulCommClass K E E]
    (b : Module.Basis (Fin n) K E) (hb : EvolutionAlgebra.IsNaturalBasis b) :
    NonAssocAlgebra.IsNilpotent K E ↔
      ∃ (c : Module.Basis (Fin n) K E), EvolutionAlgebra.IsNaturalBasis c ∧
        ∀ i j : Fin n, j ≤ i → EvolutionAlgebra.structureMatrix c i j = 0 := by
  constructor
  · intro hnil
    obtain ⟨e, he⟩ := (EvolutionAlgebra.isNilpotent_iff_exists_strictlyUpperTriangular b hb).mp hnil
    let e' : Fin n ≃ Fin n := e.trans (finCongr (Fintype.card_fin n))
    let c : Module.Basis (Fin n) K E := b.reindex e'
    have hc : EvolutionAlgebra.IsNaturalBasis c := fun i j hij ↦ by
      simp only [c, Module.Basis.reindex_apply]
      exact hb _ _ (e'.symm.injective.ne hij)
    refine ⟨c, hc, fun i j hji ↦ ?_⟩
    by_contra hne
    have hmat : EvolutionAlgebra.structureMatrix b (e'.symm i) (e'.symm j) ≠ 0 := by
      simpa [c, EvolutionAlgebra.structureMatrix_apply, Module.Basis.repr_reindex_apply] using hne
    have hlt : e (e'.symm i) < e (e'.symm j) := he _ _ hmat
    have hlt' : i < j := by
      simpa [e'] using hlt
    exact (not_le_of_gt hlt') hji
  · rintro ⟨c, hc, hup⟩
    refine (EvolutionAlgebra.isNilpotent_iff_exists_strictlyUpperTriangular c hc).mpr
      ⟨finCongr (Fintype.card_fin n).symm, fun i j hij ↦ ?_⟩
    have hlt : i < j := lt_of_not_ge fun hji ↦ hij (hup i j hji)
    exact Fin.lt_def.mpr (by simpa using hlt)

end RankAndTriangularization

/-! ### 3. Maximal-rank strictly upper triangular matrices and basis normalization -/

section MaximalNilpotentMatrices

/-- Predicate characterizing strictly upper triangular `n × n` matrices whose first superdiagonal
entries are all nonzero (corresponding to nilpotent evolution algebras with `rank A = n - 1`). -/
def IsUpperMaxNilpMatrix {n : ℕ} {K : Type*} [Zero K] (A : Matrix (Fin n) (Fin n) K) : Prop :=
  (∀ i j : Fin n, j ≤ i → A i j = 0) ∧
    (∀ i : Fin n, (h : i.val + 1 < n) → A i ⟨i.val + 1, h⟩ ≠ 0)

/-- Definitional unfolding of `IsUpperMaxNilpMatrix`. -/
theorem isUpperMaxNilpMatrix_def {n : ℕ} {K : Type*} [Zero K] (A : Matrix (Fin n) (Fin n) K) :
    IsUpperMaxNilpMatrix A =
      ((∀ i j : Fin n, j ≤ i → A i j = 0) ∧
        (∀ i : Fin n, (h : i.val + 1 < n) → A i ⟨i.val + 1, h⟩ ≠ 0)) := rfl

/-- Characterization of `IsUpperMaxNilpMatrix`. -/
@[simp, grind =] theorem isUpperMaxNilpMatrix_iff {n : ℕ} {K : Type*} [Zero K]
    (A : Matrix (Fin n) (Fin n) K) :
    IsUpperMaxNilpMatrix A ↔
      (∀ i j : Fin n, j ≤ i → A i j = 0) ∧
        (∀ i : Fin n, (h : i.val + 1 < n) → A i ⟨i.val + 1, h⟩ ≠ 0) := Iff.rfl

/-- Predicate characterizing strictly upper triangular `n × n` matrices whose first superdiagonal
entries are all `1`. -/
def IsNormalizedMaxNilpMatrix {n : ℕ} {K : Type*} [Zero K] [One K]
    (A : Matrix (Fin n) (Fin n) K) : Prop :=
  (∀ i j : Fin n, j ≤ i → A i j = 0) ∧
    (∀ i : Fin n, (h : i.val + 1 < n) → A i ⟨i.val + 1, h⟩ = 1)

/-- Definitional unfolding of `IsNormalizedMaxNilpMatrix`. -/
theorem isNormalizedMaxNilpMatrix_def {n : ℕ} {K : Type*} [Zero K] [One K]
    (A : Matrix (Fin n) (Fin n) K) :
    IsNormalizedMaxNilpMatrix A =
      ((∀ i j : Fin n, j ≤ i → A i j = 0) ∧
        (∀ i : Fin n, (h : i.val + 1 < n) → A i ⟨i.val + 1, h⟩ = 1)) := rfl

/-- Characterization of `IsNormalizedMaxNilpMatrix`. -/
@[simp, grind =] theorem isNormalizedMaxNilpMatrix_iff {n : ℕ} {K : Type*} [Zero K] [One K]
    (A : Matrix (Fin n) (Fin n) K) :
    IsNormalizedMaxNilpMatrix A ↔
      (∀ i j : Fin n, j ≤ i → A i j = 0) ∧
        (∀ i : Fin n, (h : i.val + 1 < n) → A i ⟨i.val + 1, h⟩ = 1) := Iff.rfl

/-- Over a nontrivial semiring (in particular any field), every `IsNormalizedMaxNilpMatrix` is an
`IsUpperMaxNilpMatrix`. -/
theorem IsNormalizedMaxNilpMatrix.toIsUpperMaxNilpMatrix {n : ℕ} {K : Type*} [Semiring K]
    [Nontrivial K] {A : Matrix (Fin n) (Fin n) K} (hA : IsNormalizedMaxNilpMatrix A) :
    IsUpperMaxNilpMatrix A :=
  ⟨hA.1, fun i hi ↦ by rw [hA.2 i hi]; exact one_ne_zero⟩

private lemma rank_strictlyUpperTriangular_eq_submatrix {m : ℕ} {K : Type*} [Field K]
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) K}
    (hup : ∀ i j : Fin (m + 1), j ≤ i → A i j = 0) :
    A.rank = (Matrix.of fun i j : Fin m ↦ A i.castSucc j.succ).rank := by
  let B : Matrix (Fin m) (Fin m) K := Matrix.of fun i j : Fin m ↦ A i.castSucc j.succ
  let ι : (Fin m → K) →ₗ[K] (Fin (m + 1) → K) :=
    { toFun := fun w ↦ Fin.snoc w 0
      map_add' := fun u v ↦ funext fun i ↦ by
        cases i using Fin.lastCases with
        | last => simp
        | cast k => simp
      map_smul' := fun c u ↦ funext fun i ↦ by
        cases i using Fin.lastCases with
        | last => simp
        | cast k => simp }
  have hι_inj : Function.Injective ι := fun u v huv ↦ funext fun k ↦ by
    have hk := congrFun huv k.castSucc
    simpa [ι] using hk
  have hmul : ∀ v : Fin (m + 1) → K, A.mulVecLin v = ι (B.mulVecLin (v ∘ Fin.succ)) := by
    intro v
    ext i
    cases i using Fin.lastCases with
    | last =>
      simp only [ι, LinearMap.coe_mk, AddHom.coe_mk, Fin.snoc_last, Matrix.mulVecLin_apply,
        Matrix.mulVec, dotProduct]
      exact Finset.sum_eq_zero fun j _ ↦ by
        rw [hup (Fin.last m) j (Fin.le_last j), zero_mul]
    | cast k =>
      simp only [ι, LinearMap.coe_mk, AddHom.coe_mk, Fin.snoc_castSucc, Matrix.mulVecLin_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_succ, B, Matrix.of_apply, Function.comp_apply]
      rw [hup k.castSucc 0 (Fin.zero_le _), zero_mul, zero_add]
  have hrange : LinearMap.range A.mulVecLin = Submodule.map ι (LinearMap.range B.mulVecLin) := by
    ext y
    simp only [LinearMap.mem_range, Submodule.mem_map]
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨B.mulVecLin (v ∘ Fin.succ), ⟨v ∘ Fin.succ, rfl⟩, (hmul v).symm⟩
    · rintro ⟨w, ⟨u, rfl⟩, rfl⟩
      refine ⟨Fin.cons 0 u, ?_⟩
      have hcomp : Fin.cons 0 u ∘ Fin.succ = u := funext fun j ↦ by simp
      rw [hmul (Fin.cons 0 u), hcomp]
  rw [Matrix.rank, Matrix.rank, hrange, (Submodule.equivMapOfInjective ι hι_inj _).finrank_eq]

/-- Any strictly upper triangular `(n × n)` matrix (`1 ≤ n`) has rank at most `n - 1`. -/
theorem rank_le_sub_one_of_strictlyUpperTriangular {n : ℕ} {K : Type*} [Field K] (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) K} (hup : ∀ i j : Fin n, j ≤ i → A i j = 0) :
    A.rank ≤ n - 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel, rank_strictlyUpperTriangular_eq_submatrix hup]
  exact Matrix.rank_le_width _

/-- For `1 ≤ n` and a strictly upper triangular matrix `A : Matrix (Fin n) (Fin n) K`,
`A.rank = n - 1` if and only if every first superdiagonal entry `A i (i + 1)` is nonzero. -/
theorem rank_eq_sub_one_iff_of_strictlyUpperTriangular {n : ℕ} {K : Type*} [Field K]
    (hn : 1 ≤ n) {A : Matrix (Fin n) (Fin n) K} (hup : ∀ i j : Fin n, j ≤ i → A i j = 0) :
    A.rank = n - 1 ↔ ∀ i : Fin n, (h : i.val + 1 < n) → A i ⟨i.val + 1, h⟩ ≠ 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel, rank_strictlyUpperTriangular_eq_submatrix hup]
  let B : Matrix (Fin m) (Fin m) K := Matrix.of fun i j : Fin m ↦ A i.castSucc j.succ
  have hB_up : B.IsUpperTriangular := fun i j hji ↦ by
    change A i.castSucc j.succ = 0
    have hlt : j.val < i.val := Fin.lt_def.mp hji
    exact hup i.castSucc j.succ (Fin.le_def.mpr (by simp; omega))
  have hdet_rank : B.rank = m ↔ B.det ≠ 0 := by
    constructor
    · intro hr
      have hsurj : B.mulVec.Surjective :=
        Matrix.mulVec_surjective_iff_rank_eq_card.mpr (by simpa [Fintype.card_fin] using hr)
      choose c hc using fun j : Fin m ↦ hsurj (Pi.single j 1)
      let C : Matrix (Fin m) (Fin m) K := Matrix.of fun i j ↦ c j i
      have hBC : B * C = 1 := by
        ext i j
        rw [Matrix.mul_apply, Matrix.one_apply]
        have hi := congrFun (hc j) i
        simpa [Matrix.mulVec, dotProduct, C, Pi.single_apply, eq_comm] using hi
      exact Matrix.det_ne_zero_of_right_inverse hBC
    · intro hdet
      simpa [Fintype.card_fin] using Matrix.rank_of_det_ne_zero hdet
  rw [hdet_rank, hB_up.det_ne_zero_iff]
  constructor
  · intro hdiag i hi
    let k : Fin m := ⟨i.val, by omega⟩
    have heq : A i ⟨i.val + 1, hi⟩ = B k k := by
      simp [B, k]
    rw [heq]
    exact hdiag k
  · intro hsup k
    exact hsup k.castSucc (by simp)

/-- A square matrix `A` (`1 ≤ n`) satisfies `IsUpperMaxNilpMatrix A` if and only if `A` is
strictly upper triangular of rank `n - 1`. -/
theorem isUpperMaxNilpMatrix_iff_strictlyUpperTriangular_and_rank {n : ℕ} {K : Type*} [Field K]
    (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) K) :
    IsUpperMaxNilpMatrix A ↔ (∀ i j : Fin n, j ≤ i → A i j = 0) ∧ A.rank = n - 1 :=
  ⟨fun h ↦ ⟨h.1, (rank_eq_sub_one_iff_of_strictlyUpperTriangular hn h.1).mpr h.2⟩,
    fun ⟨hup, hr⟩ ↦ ⟨hup, (rank_eq_sub_one_iff_of_strictlyUpperTriangular hn hup).mp hr⟩⟩

/-- Any `n`-dimensional nilpotent evolution algebra (`1 ≤ n`) with `dim(E²) = n - 1` admits a
natural basis whose structure matrix satisfies `IsUpperMaxNilpMatrix`. -/
theorem exists_upperMaxNilp_basis_of_isNilpotent_of_finrank_square {n : ℕ} {K E : Type*}
    [Field K] [NonUnitalNonAssocRing E] [Module K E] [IsScalarTower K E E] [SMulCommClass K E E]
    (hn : 1 ≤ n) (b : Module.Basis (Fin n) K E) (hb : EvolutionAlgebra.IsNaturalBasis b)
    (hnil : NonAssocAlgebra.IsNilpotent K E)
    (hrank : Module.finrank K (NonAssocAlgebra.squareSubmodule K E) = n - 1) :
    ∃ c : Module.Basis (Fin n) K E,
      EvolutionAlgebra.IsNaturalBasis c ∧
        IsUpperMaxNilpMatrix (EvolutionAlgebra.structureMatrix c) := by
  obtain ⟨c, hc, hup⟩ := (isNilpotent_iff_exists_strictlyUpperTriangular_fin b hb).mp hnil
  have hcrank : (EvolutionAlgebra.structureMatrix c).rank = n - 1 := by
    rw [← finrank_squareSubmodule_eq_rank_structureMatrix c hc, hrank]
  exact ⟨c, hc, (isUpperMaxNilpMatrix_iff_strictlyUpperTriangular_and_rank hn _).mpr ⟨hup, hcrank⟩⟩

private noncomputable def scaleFactor {n : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin n) (Fin n) K)
    (hsup : ∀ i : Fin n, (h : i.val + 1 < n) → A i ⟨i.val + 1, h⟩ ≠ 0) : ℕ → Kˣ
  | 0 => 1
  | k + 1 =>
    let step : Kˣ :=
      if h : k + 1 < n then Units.mk0 (A ⟨k, Nat.lt_of_succ_lt h⟩ ⟨k + 1, h⟩)
        (hsup ⟨k, Nat.lt_of_succ_lt h⟩ h)
      else 1
    (scaleFactor A hsup k) ^ 2 * step

/-- Any `n`-dimensional nilpotent evolution algebra (`1 ≤ n`) with `dim(E²) = n - 1` admits a
normalized natural basis whose structure matrix satisfies `IsNormalizedMaxNilpMatrix`. -/
theorem exists_normalizedMaxNilp_basis_of_isNilpotent_of_finrank_square {n : ℕ} {K E : Type*}
    [Field K] [NonUnitalNonAssocRing E] [Module K E] [IsScalarTower K E E] [SMulCommClass K E E]
    (hn : 1 ≤ n) (b : Module.Basis (Fin n) K E) (hb : EvolutionAlgebra.IsNaturalBasis b)
    (hnil : NonAssocAlgebra.IsNilpotent K E)
    (hrank : Module.finrank K (NonAssocAlgebra.squareSubmodule K E) = n - 1) :
    ∃ d : Module.Basis (Fin n) K E,
      EvolutionAlgebra.IsNaturalBasis d ∧
        IsNormalizedMaxNilpMatrix (EvolutionAlgebra.structureMatrix d) := by
  obtain ⟨c, hc, hup, hsup⟩ :=
    exists_upperMaxNilp_basis_of_isNilpotent_of_finrank_square hn b hb hnil hrank
  let s : Fin n → Kˣ := fun i ↦ scaleFactor (EvolutionAlgebra.structureMatrix c) hsup i.val
  let d : Module.Basis (Fin n) K E := c.unitsSMul s
  have hd : EvolutionAlgebra.IsNaturalBasis d := fun i j hij ↦ by
    simp only [d, Module.Basis.unitsSMul_apply, Units.smul_def, smul_mul_assoc, mul_smul_comm,
      hc i j hij, smul_zero]
  have hstruct : ∀ i j : Fin n, EvolutionAlgebra.structureMatrix d i j =
      ((s j)⁻¹ : Kˣ) * ((s i : K) ^ 2 * EvolutionAlgebra.structureMatrix c i j) := by
    intro i j
    rw [EvolutionAlgebra.structureMatrix_apply]
    simp only [d, Module.Basis.unitsSMul_apply, Module.Basis.repr_unitsSMul, Units.smul_def,
      smul_mul_assoc, mul_smul_comm, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      ← EvolutionAlgebra.structureMatrix_apply, sq]
    ring
  refine ⟨d, hd, fun i j hji ↦ ?_, fun i hi ↦ ?_⟩
  · rw [hstruct i j, hup i j hji, mul_zero, mul_zero]
  · rw [hstruct i ⟨i.val + 1, hi⟩]
    have hs : (s ⟨i.val + 1, hi⟩ : K) =
        (s i : K) ^ 2 * EvolutionAlgebra.structureMatrix c i ⟨i.val + 1, hi⟩ := by
      simp [s, scaleFactor, hi]
    rw [← hs]
    exact Units.inv_mul _

private noncomputable def lvlTailSubmodule {n m : ℕ} {K E : Type*} [CommRing K]
    [AddCommGroup E] [Module K E] (b : Module.Basis (Fin n) K E) (lvl : Fin n → Fin m)
    (r : ℕ) : Submodule K E :=
  Submodule.span K (b '' {i : Fin n | r ≤ (lvl i).val})

private theorem mem_span_image_fin_iff {n : ℕ} {K E : Type*} [CommRing K] [AddCommGroup E]
    [Module K E] (b : Module.Basis (Fin n) K E) (S : Set (Fin n)) (x : E) :
    x ∈ Submodule.span K (b '' S) ↔ ∀ i : Fin n, b.repr x i ≠ 0 → i ∈ S := by
  refine ⟨fun hx ↦ Submodule.span_induction (p := fun y _ ↦ ∀ i : Fin n, b.repr y i ≠ 0 → i ∈ S)
      (by rintro _ ⟨j, hj, rfl⟩ i hi
          by_cases hij : i = j
          exacts [hij ▸ hj, by simp [b.repr_self, hij] at hi])
      (fun _ hi ↦ by simp at hi)
      (fun y z _ _ hy hz i hi ↦ by_contra fun hni ↦
        hi (by simp [by_contra fun h ↦ hni (hy i h), by_contra fun h ↦ hni (hz i h)]))
      (fun r y _ hy i hi ↦ by_contra fun hni ↦ hi (by simp [by_contra fun h ↦ hni (hy i h)])) hx,
    fun hx ↦ ?_⟩
  rw [← b.sum_repr x]
  exact Submodule.sum_mem _ fun i _ ↦ by
    by_cases h0 : b.repr x i = 0
    · simp [h0]
    · exact Submodule.smul_mem _ _ <| Submodule.subset_span ⟨i, hx i h0, rfl⟩

private theorem finsupp_sum_fin_apply {n : ℕ} {α M : Type*} [AddCommMonoid M]
    (s : Finset α) (f : α → Fin n →₀ M) (a : Fin n) :
    (∑ x ∈ s, f x) a = ∑ x ∈ s, f x a := by
  change Finsupp.applyAddHom a (∑ x ∈ s, f x) = ∑ x ∈ s, Finsupp.applyAddHom a (f x)
  exact map_sum (Finsupp.applyAddHom a) f s

private theorem mul_mem_lvlTailSubmodule {n m : ℕ} {K E : Type*} [CommRing K]
    [NonUnitalNonAssocRing E] [Module K E] [IsScalarTower K E E] [SMulCommClass K E E]
    (b : Module.Basis (Fin n) K E) (hb : EvolutionAlgebra.IsNaturalBasis b)
    (lvl : Fin n → Fin m)
    (hlvl : ∀ i j : Fin n, EvolutionAlgebra.structureMatrix b i j ≠ 0 → lvl i < lvl j)
    {r : ℕ} {x y : E} (hx : x ∈ lvlTailSubmodule b lvl r) :
    x * y ∈ lvlTailSubmodule b lvl (r + 1) := by
  rw [lvlTailSubmodule, mem_span_image_fin_iff] at hx ⊢
  intro j hj
  rw [hb.mul_eq_sum_repr, map_sum, finsupp_sum_fin_apply] at hj
  have hex : ∃ i ∈ (b.repr x).support,
      b.repr ((b.repr x i * b.repr y i) • (b i * b i)) j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hj (Finset.sum_eq_zero fun i hi ↦ hall i hi)
  obtain ⟨i, hi, hij⟩ := hex
  have hmat : EvolutionAlgebra.structureMatrix b i j ≠ 0 := by
    intro h0
    apply hij
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, ← EvolutionAlgebra.structureMatrix_apply, h0,
      mul_zero]
  have hri : r ≤ (lvl i).val := hx i (Finsupp.mem_support_iff.mp hi)
  have hlt : (lvl i).val < (lvl j).val := Fin.lt_def.mp (hlvl i j hmat)
  exact show r + 1 ≤ (lvl j).val by omega

private theorem lowerPower_le_lvlTailSubmodule {n m : ℕ} {K E : Type*} [Field K]
    [NonUnitalNonAssocRing E] [Module K E] [IsScalarTower K E E] [SMulCommClass K E E]
    (b : Module.Basis (Fin n) K E) (hb : EvolutionAlgebra.IsNaturalBasis b)
    (lvl : Fin n → Fin m)
    (hlvl : ∀ i j : Fin n, EvolutionAlgebra.structureMatrix b i j ≠ 0 → lvl i < lvl j) :
    ∀ r k : ℕ, 2 ^ r < k →
      NonAssocAlgebra.lowerPower K E k ≤ lvlTailSubmodule b lvl (r + 1) := by
  intro r
  induction r with
  | zero =>
    intro k hk
    refine le_trans (NonAssocAlgebra.lowerPower_antitone K E (by omega)
      (show 2 ≤ k by simp at hk; omega)) ?_
    rw [NonAssocAlgebra.lowerPower_two, NonAssocAlgebra.squareSubmodule_def,
      NonAssocAlgebra.mulSubmodule_le_iff]
    exact fun x _ y _ ↦ mul_mem_lvlTailSubmodule b hb lvl hlvl
      ((mem_span_image_fin_iff b _ x).mpr fun _ _ ↦ Nat.zero_le _)
  | succ r ih =>
    intro k hk
    have hk2 : 2 ≤ k := by
      have := Nat.one_le_pow (r + 1) 2 (by omega)
      omega
    rw [NonAssocAlgebra.lowerPower_eq_iSup K E hk2]
    refine iSup₂_le fun i hi ↦ ?_
    simp only [Finset.mem_Ico] at hi
    rw [NonAssocAlgebra.mulSubmodule_le_iff]
    intro x hx y hy
    have hpow : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by ring
    by_cases hgt : 2 ^ r < i
    · exact mul_mem_lvlTailSubmodule b hb lvl hlvl (ih i hgt hx)
    · rw [hb.comm]
      exact mul_mem_lvlTailSubmodule b hb lvl hlvl (ih (k - i) (by omega) hy)

private theorem lowerPower_eq_bot_of_lvl {n m : ℕ} {K E : Type*} [Field K]
    [NonUnitalNonAssocRing E] [Module K E] [IsScalarTower K E E] [SMulCommClass K E E]
    (b : Module.Basis (Fin n) K E) (hb : EvolutionAlgebra.IsNaturalBasis b)
    (lvl : Fin n → Fin m)
    (hlvl : ∀ i j : Fin n, EvolutionAlgebra.structureMatrix b i j ≠ 0 → lvl i < lvl j)
    (hm : 1 ≤ m) :
    NonAssocAlgebra.lowerPower K E (2 ^ (m - 1) + 1) = ⊥ := by
  refine le_bot_iff.mp (le_trans (lowerPower_le_lvlTailSubmodule b hb lvl hlvl (m - 1)
    (2 ^ (m - 1) + 1) (by omega)) fun x hx ↦ (Submodule.mem_bot K).mpr ?_)
  rw [lvlTailSubmodule, mem_span_image_fin_iff] at hx
  apply b.repr.injective
  ext i
  rw [map_zero, Finsupp.zero_apply]
  by_contra hxi
  have hle : m - 1 + 1 ≤ (lvl i).val := hx i hxi
  have hlt := (lvl i).isLt
  omega

/-- An `n`-dimensional evolution algebra (`1 ≤ n`) is nilpotent with `dim(E²) = n - 1` if and only
if it has maximal nilpotency index `2 ^ (n - 1) + 1`. -/
theorem isNilpotentOfIndex_two_pow_iff_finrank_square {n : ℕ} {K E : Type*} [Field K]
    [NonUnitalNonAssocRing E] [Module K E] [IsScalarTower K E E] [SMulCommClass K E E]
    (hn : 1 ≤ n) (b : Module.Basis (Fin n) K E) (hb : EvolutionAlgebra.IsNaturalBasis b) :
    (NonAssocAlgebra.IsNilpotent K E ∧
        Module.finrank K (NonAssocAlgebra.squareSubmodule K E) = n - 1) ↔
      NonAssocAlgebra.IsNilpotentOfIndex K E (2 ^ (n - 1) + 1) := by
  constructor
  · rintro ⟨hnil, hrank⟩
    have hpow_pos : 1 ≤ 2 ^ (n - 1) := Nat.one_le_pow (n - 1) 2 (by omega)
    have hbot : NonAssocAlgebra.lowerPower K E (2 ^ (n - 1) + 1) = ⊥ := by
      have h := EvolutionAlgebra.lowerPower_eq_bot_of_isNilpotent b hb hnil
        (by simpa [Fintype.card_fin] using hn)
      simpa [Fintype.card_fin] using h
    obtain ⟨d, hd, hup, hsup⟩ :=
      exists_normalizedMaxNilp_basis_of_isNilpotent_of_finrank_square hn b hb hnil hrank
    have hmem : ∀ r k : ℕ, r ≤ k → (hk : k < n) →
        d ⟨k, hk⟩ ∈ NonAssocAlgebra.lowerPower K E (2 ^ r) := by
      intro r
      induction r with
      | zero =>
        intro k _ hk
        simp
      | succ r ih =>
        have hind : ∀ t k : ℕ, r + 1 ≤ k → (hk : k < n) → n - 1 - k ≤ t →
            d ⟨k, hk⟩ ∈ NonAssocAlgebra.lowerPower K E (2 ^ (r + 1)) := by
          intro t
          induction t with
          | zero =>
            intro k hrk hk ht
            have hkn : k = n - 1 := by omega
            subst hkn
            have hm_lt : n - 1 - 1 < n := by omega
            have hprev : d ⟨n - 1 - 1, hm_lt⟩ ∈ NonAssocAlgebra.lowerPower K E (2 ^ r) :=
              ih (n - 1 - 1) (by omega) hm_lt
            have hmul : d ⟨n - 1 - 1, hm_lt⟩ * d ⟨n - 1 - 1, hm_lt⟩ ∈
                NonAssocAlgebra.lowerPower K E (2 ^ (r + 1)) := by
              rw [show 2 ^ (r + 1) = 2 ^ r + 2 ^ r by ring]
              exact NonAssocAlgebra.mul_mem_lowerPower (Nat.one_le_pow _ _ (by omega))
                (Nat.one_le_pow _ _ (by omega)) hprev hprev
            have hsq : d ⟨n - 1 - 1, hm_lt⟩ * d ⟨n - 1 - 1, hm_lt⟩ = d ⟨n - 1, hk⟩ := by
              rw [EvolutionAlgebra.mul_self_eq_sum_structureMatrix d ⟨n - 1 - 1, hm_lt⟩,
                Finset.sum_eq_single ⟨n - 1, hk⟩]
              · have hs1 : EvolutionAlgebra.structureMatrix d ⟨n - 1 - 1, hm_lt⟩ ⟨n - 1, hk⟩ = 1 :=
                  by simpa [show n - 1 - 1 + 1 = n - 1 by omega] using
                    hsup ⟨n - 1 - 1, hm_lt⟩ (by simp; omega)
                rw [hs1, one_smul]
              · intro j _ hjne
                have hjle : j ≤ ⟨n - 1 - 1, hm_lt⟩ := Fin.le_def.mpr (by
                  have hjne' : j.val ≠ n - 1 := fun h ↦ hjne (Fin.ext h)
                  have hjlt : j.val < n := j.isLt
                  dsimp only
                  omega)
                rw [hup ⟨n - 1 - 1, hm_lt⟩ j hjle, zero_smul]
              · intro hnot
                exact (hnot (Finset.mem_univ _)).elim
            rwa [hsq] at hmul
          | succ t ih_t =>
            intro k hrk hk ht
            have hm_lt : k - 1 < n := by omega
            have hprev : d ⟨k - 1, hm_lt⟩ ∈ NonAssocAlgebra.lowerPower K E (2 ^ r) :=
              ih (k - 1) (by omega) hm_lt
            have hmul : d ⟨k - 1, hm_lt⟩ * d ⟨k - 1, hm_lt⟩ ∈
                NonAssocAlgebra.lowerPower K E (2 ^ (r + 1)) := by
              rw [show 2 ^ (r + 1) = 2 ^ r + 2 ^ r by ring]
              exact NonAssocAlgebra.mul_mem_lowerPower (Nat.one_le_pow _ _ (by omega))
                (Nat.one_le_pow _ _ (by omega)) hprev hprev
            rw [EvolutionAlgebra.mul_self_eq_sum_structureMatrix d ⟨k - 1, hm_lt⟩,
              ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨k, hk⟩)] at hmul
            have hs1 : EvolutionAlgebra.structureMatrix d ⟨k - 1, hm_lt⟩ ⟨k, hk⟩ = 1 := by
              simpa [show k - 1 + 1 = k by omega] using
                hsup ⟨k - 1, hm_lt⟩ (by simp; omega)
            rw [hs1, one_smul] at hmul
            have hrest : (∑ j ∈ Finset.univ.erase ⟨k, hk⟩,
                EvolutionAlgebra.structureMatrix d ⟨k - 1, hm_lt⟩ j • d j) ∈
                NonAssocAlgebra.lowerPower K E (2 ^ (r + 1)) := by
              refine Submodule.sum_mem _ fun j hj ↦ ?_
              have hjne : j ≠ ⟨k, hk⟩ := (Finset.mem_erase.mp hj).1
              by_cases hjle : j ≤ ⟨k - 1, hm_lt⟩
              · rw [hup ⟨k - 1, hm_lt⟩ j hjle, zero_smul]
                exact (NonAssocAlgebra.lowerPower K E (2 ^ (r + 1))).zero_mem
              · have hjgt : k < j.val := by
                  have : ¬ j.val ≤ k - 1 := fun h ↦ hjle (Fin.le_def.mpr h)
                  have hjne' : j.val ≠ k := fun h ↦ hjne (Fin.ext h)
                  omega
                have hdj : d j ∈ NonAssocAlgebra.lowerPower K E (2 ^ (r + 1)) :=
                  ih_t j.val (by omega) j.isLt (by omega)
                exact Submodule.smul_mem _ _ hdj
            exact (Submodule.add_mem_iff_left _ hrest).mp hmul
        intro k hrk hk
        exact hind (n - 1 - k) k hrk hk le_rfl
    refine ⟨by omega, hbot, fun hbot' ↦ ?_⟩
    rw [Nat.add_sub_cancel] at hbot'
    exact d.ne_zero ⟨n - 1, by omega⟩
      ((Submodule.mem_bot K).mp (hbot' ▸ hmem (n - 1) (n - 1) le_rfl (by omega)))
  · rintro ⟨_, hbot, hne⟩
    have hnil : NonAssocAlgebra.IsNilpotent K E := ⟨2 ^ (n - 1) + 1, by omega, hbot⟩
    refine ⟨hnil, ?_⟩
    obtain ⟨c, hc, hup⟩ := (isNilpotent_iff_exists_strictlyUpperTriangular_fin b hb).mp hnil
    have hle : Module.finrank K (NonAssocAlgebra.squareSubmodule K E) ≤ n - 1 := by
      rw [finrank_squareSubmodule_eq_rank_structureMatrix c hc]
      exact rank_le_sub_one_of_strictlyUpperTriangular hn hup
    by_contra hneq
    have hlt : (EvolutionAlgebra.structureMatrix c).rank < n - 1 := by
      rw [← finrank_squareSubmodule_eq_rank_structureMatrix c hc]
      omega
    have hnot : ¬ ∀ i : Fin n, (h : i.val + 1 < n) →
        EvolutionAlgebra.structureMatrix c i ⟨i.val + 1, h⟩ ≠ 0 := by
      rw [← rank_eq_sub_one_iff_of_strictlyUpperTriangular hn hup]
      omega
    push Not at hnot
    obtain ⟨i₀, hi₀, hz⟩ := hnot
    have hn2 : 2 ≤ n := by omega
    let lvl : Fin n → Fin (n - 1) := fun j ↦
      ⟨if j.val ≤ i₀.val then j.val else j.val - 1, by split_ifs <;> omega⟩
    have hlvl : ∀ i j : Fin n, EvolutionAlgebra.structureMatrix c i j ≠ 0 → lvl i < lvl j := by
      intro i j hij
      have hij_lt : i.val < j.val := by
        by_contra hle'
        exact hij (hup i j (Fin.le_def.mpr (by omega)))
      refine Fin.lt_def.mpr ?_
      dsimp only [lvl]
      split_ifs with hi_le hj_le hj_le
      · exact hij_lt
      · by_cases hi_eq : i.val = i₀.val
        · have hjne : j.val ≠ i₀.val + 1 := by
            intro hj1
            apply hij
            have hi_eq' : i = i₀ := Fin.ext hi_eq
            have hj_eq' : j = ⟨i₀.val + 1, hi₀⟩ := Fin.ext hj1
            rw [hi_eq', hj_eq']
            exact hz
          omega
        · omega
      · omega
      · omega
    have hbot_lvl := lowerPower_eq_bot_of_lvl c hc lvl hlvl (by omega : 1 ≤ n - 1)
    have hle_pow : 2 ^ (n - 1 - 1) + 1 ≤ 2 ^ (n - 1) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn2
      have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
      rw [show m + 2 - 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, pow_succ]
      omega
    have hbot_prev : NonAssocAlgebra.lowerPower K E (2 ^ (n - 1)) = ⊥ :=
      le_bot_iff.mp <| le_trans
        (NonAssocAlgebra.lowerPower_antitone K E (Nat.succ_le_succ (Nat.zero_le _)) hle_pow)
        hbot_lvl.le
    rw [Nat.add_sub_cancel] at hne
    exact hne hbot_prev

/-- If `2 ≤ n` and the structure matrix of `b : Module.Basis (Fin n) K E` has rank `n - 1`, then
`structureMatrix b ≠ 0`. -/
theorem structureMatrix_ne_zero_of_rank_eq {n : ℕ} {K E : Type*} [Field K]
    [NonUnitalNonAssocRing E] [Module K E] (b : Module.Basis (Fin n) K E)
    (hn : 2 ≤ n) (hrank : (EvolutionAlgebra.structureMatrix b).rank = n - 1) :
    EvolutionAlgebra.structureMatrix b ≠ 0 := by
  intro h0
  rw [h0, Matrix.rank_zero] at hrank
  omega

end MaximalNilpotentMatrices

/-! ### 4. Row-matrix convention and the invariants `I_A`, `η` -/

section RowMatrixAndEta

/-- Row-convention matrix representation of a linear endomorphism `f : E →ₗ[K] E` in a basis
`b : Module.Basis (Fin n) K E`, defined as `(LinearMap.toMatrix b b f).transpose` so that the
`i`-th row records the coordinates of `f (b i)`. -/
noncomputable def rowMatrix {n : ℕ} {K E : Type*} [CommRing K] [AddCommGroup E] [Module K E]
    (b : Module.Basis (Fin n) K E) (f : E →ₗ[K] E) : Matrix (Fin n) (Fin n) K :=
  (LinearMap.toMatrix b b f).transpose

/-- Definitional unfolding of `rowMatrix`. -/
theorem rowMatrix_def {n : ℕ} {K E : Type*} [CommRing K] [AddCommGroup E] [Module K E]
    (b : Module.Basis (Fin n) K E) (f : E →ₗ[K] E) :
    rowMatrix b f = (LinearMap.toMatrix b b f).transpose := rfl

/-- The `(i, j)`-entry of `rowMatrix b f` is the `j`-th coordinate `b.repr (f (b i)) j`. -/
@[simp, grind =] theorem rowMatrix_apply {n : ℕ} {K E : Type*} [CommRing K] [AddCommGroup E]
    [Module K E] (b : Module.Basis (Fin n) K E) (f : E →ₗ[K] E) (i j : Fin n) :
    rowMatrix b f i j = b.repr (f (b i)) j := by
  simp [rowMatrix, LinearMap.toMatrix_apply]

/-- Expansion of `f (b i)` along the `i`-th row of `rowMatrix b f`. -/
theorem rowMatrix_basis {n : ℕ} {K E : Type*} [CommRing K] [AddCommGroup E] [Module K E]
    (b : Module.Basis (Fin n) K E) (f : E →ₗ[K] E) (i : Fin n) :
    f (b i) = ∑ j : Fin n, rowMatrix b f i j • b j := by
  conv_lhs => rw [← b.sum_repr (f (b i))]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [rowMatrix_apply]

/-- The row matrix of `0` is `0`. -/
@[simp] theorem rowMatrix_zero {n : ℕ} {K E : Type*} [CommRing K] [AddCommGroup E] [Module K E]
    (b : Module.Basis (Fin n) K E) : rowMatrix b 0 = 0 := by
  ext i j
  simp

/-- `rowMatrix b` preserves addition. -/
@[simp] theorem rowMatrix_add {n : ℕ} {K E : Type*} [CommRing K] [AddCommGroup E] [Module K E]
    (b : Module.Basis (Fin n) K E) (f g : E →ₗ[K] E) :
    rowMatrix b (f + g) = rowMatrix b f + rowMatrix b g := by
  ext i j
  simp

/-- `rowMatrix b` preserves subtraction. -/
@[simp] theorem rowMatrix_sub {n : ℕ} {K E : Type*} [CommRing K] [AddCommGroup E] [Module K E]
    (b : Module.Basis (Fin n) K E) (f g : E →ₗ[K] E) :
    rowMatrix b (f - g) = rowMatrix b f - rowMatrix b g := by
  ext i j
  simp

/-- `rowMatrix b` preserves negation. -/
@[simp] theorem rowMatrix_neg {n : ℕ} {K E : Type*} [CommRing K] [AddCommGroup E] [Module K E]
    (b : Module.Basis (Fin n) K E) (f : E →ₗ[K] E) :
    rowMatrix b (-f) = -rowMatrix b f := by
  ext i j
  simp

/-- `rowMatrix b` preserves scalar multiplication. -/
@[simp] theorem rowMatrix_smul {n : ℕ} {K E : Type*} [CommRing K] [AddCommGroup E] [Module K E]
    (b : Module.Basis (Fin n) K E) (c : K) (f : E →ₗ[K] E) :
    rowMatrix b (c • f) = c • rowMatrix b f := by
  ext i j
  simp

/-- The row matrix of the identity endomorphism `(1 : Module.End K E)` is `1`. -/
@[simp] theorem rowMatrix_one {n : ℕ} {K E : Type*} [CommRing K] [AddCommGroup E] [Module K E]
    (b : Module.Basis (Fin n) K E) : rowMatrix b (1 : Module.End K E) = 1 := by
  rw [rowMatrix_def, LinearMap.toMatrix_one, Matrix.transpose_one]

/-- The row matrix of `LinearMap.id` is `1`. -/
theorem rowMatrix_id {n : ℕ} {K E : Type*} [CommRing K] [AddCommGroup E] [Module K E]
    (b : Module.Basis (Fin n) K E) : rowMatrix b (LinearMap.id : E →ₗ[K] E) = 1 :=
  rowMatrix_one b

/-- Row-matrix composition reverses matrix multiplication order:
`rowMatrix b (f ∘ₗ g) = rowMatrix b g * rowMatrix b f`. -/
theorem rowMatrix_comp {n : ℕ} {K E : Type*} [CommRing K] [AddCommGroup E] [Module K E]
    (b : Module.Basis (Fin n) K E) (f g : E →ₗ[K] E) :
    rowMatrix b (f ∘ₗ g) = rowMatrix b g * rowMatrix b f := by
  rw [rowMatrix_def, LinearMap.toMatrix_comp b b b f g, Matrix.transpose_mul]
  rfl

/-- Row-matrix representation commutes with powers of an endomorphism:
`rowMatrix b (f ^ m) = (rowMatrix b f) ^ m`. -/
theorem rowMatrix_pow {n : ℕ} {K E : Type*} [CommRing K] [AddCommGroup E] [Module K E]
    (b : Module.Basis (Fin n) K E) (f : Module.End K E) (m : ℕ) :
    rowMatrix b (f ^ m) = (rowMatrix b f) ^ m := by
  induction m with
  | zero => simp [rowMatrix_one]
  | succ m ih =>
    rw [pow_succ, Module.End.mul_eq_comp, rowMatrix_comp, ih, pow_succ']

/-- `rowMatrix b` is injective on `E →ₗ[K] E`. -/
theorem rowMatrix_injective {n : ℕ} {K E : Type*} [CommRing K] [AddCommGroup E] [Module K E]
    (b : Module.Basis (Fin n) K E) : Function.Injective (rowMatrix b) := fun f g hfg ↦ by
  apply (LinearMap.toMatrix b b).injective
  exact Matrix.transpose_injective hfg

/-- The support set `I_A = { (i, j) | i + 1 < j ∧ j + 1 < n ∧ A i j ≠ 0 }` of strictly
off-superdiagonal nonzero entries before the last column of `A : Matrix (Fin n) (Fin n) K`. -/
noncomputable def offSuperdiagSupport {n : ℕ} {K : Type*} [Zero K]
    (A : Matrix (Fin n) (Fin n) K) : Finset (Fin n × Fin n) := by
  classical
  exact Finset.univ.filter fun p : Fin n × Fin n ↦
    p.1.val + 1 < p.2.val ∧ p.2.val + 1 < n ∧ A p.1 p.2 ≠ 0

/-- Definitional unfolding of `offSuperdiagSupport`. -/
theorem offSuperdiagSupport_def {n : ℕ} {K : Type*} [Zero K] (A : Matrix (Fin n) (Fin n) K) :
    (offSuperdiagSupport A : Set (Fin n × Fin n)) =
      {p : Fin n × Fin n | p.1.val + 1 < p.2.val ∧ p.2.val + 1 < n ∧ A p.1 p.2 ≠ 0} := by
  classical
  ext p
  simp [offSuperdiagSupport]

/-- Membership characterization for `offSuperdiagSupport A`. -/
@[simp, grind =] theorem mem_offSuperdiagSupport_iff {n : ℕ} {K : Type*} [Zero K]
    {A : Matrix (Fin n) (Fin n) K} {p : Fin n × Fin n} :
    p ∈ offSuperdiagSupport A ↔
      p.1.val + 1 < p.2.val ∧ p.2.val + 1 < n ∧ A p.1 p.2 ≠ 0 := by
  classical
  simp [offSuperdiagSupport]

/-- The arithmetic invariant `η = gcd_{(i, j) ∈ I_A} (2 ^ j - 2 ^ (i + 1))` attached to `A`. -/
noncomputable def etaGcd {n : ℕ} {K : Type*} [Zero K] (A : Matrix (Fin n) (Fin n) K) : ℕ :=
  (offSuperdiagSupport A).gcd fun p ↦ 2 ^ p.2.val - 2 ^ (p.1.val + 1)

/-- Definitional unfolding of `etaGcd`. -/
theorem etaGcd_def {n : ℕ} {K : Type*} [Zero K] (A : Matrix (Fin n) (Fin n) K) :
    etaGcd A = (offSuperdiagSupport A).gcd fun p ↦ 2 ^ p.2.val - 2 ^ (p.1.val + 1) := rfl

/-- Explicit `Finset.gcd` formula for `etaGcd`. -/
theorem etaGcd_eq_gcd {n : ℕ} {K : Type*} [Zero K] (A : Matrix (Fin n) (Fin n) K) :
    etaGcd A = (offSuperdiagSupport A).gcd fun p ↦ 2 ^ p.2.val - 2 ^ (p.1.val + 1) := rfl

/-- `etaGcd A` divides `2 ^ p.2.val - 2 ^ (p.1.val + 1)` for every `p ∈ offSuperdiagSupport A`. -/
theorem etaGcd_dvd {n : ℕ} {K : Type*} [Zero K] {A : Matrix (Fin n) (Fin n) K}
    {p : Fin n × Fin n} (hp : p ∈ offSuperdiagSupport A) :
    etaGcd A ∣ 2 ^ p.2.val - 2 ^ (p.1.val + 1) :=
  Finset.gcd_dvd hp

/-- Whenever `offSuperdiagSupport A` is nonempty, `0 < etaGcd A`. -/
theorem etaGcd_pos {n : ℕ} {K : Type*} [Zero K] {A : Matrix (Fin n) (Fin n) K}
    (hne : (offSuperdiagSupport A).Nonempty) : 0 < etaGcd A := by
  obtain ⟨p, hp⟩ := hne
  have hlt : p.1.val + 1 < p.2.val := ((mem_offSuperdiagSupport_iff).mp hp).1
  have hpow_lt : 2 ^ (p.1.val + 1) < 2 ^ p.2.val :=
    Nat.pow_lt_pow_right (by omega) hlt
  have hdiff_ne : 2 ^ p.2.val - 2 ^ (p.1.val + 1) ≠ 0 := by omega
  exact Nat.pos_of_ne_zero fun h0 ↦ hdiff_ne <| by
    simpa [h0] using etaGcd_dvd hp

end RowMatrixAndEta

end Papers.arxiv_2207_02684
