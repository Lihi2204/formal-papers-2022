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

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2207_02684.Preliminaries
public import TauCeti.Algebra.Lie.Derivation.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Derivations of Maximal-Index Nilpotent Evolution Algebras

Formalization of the Section 3 characterization of the derivation Lie algebra `Der(E)` for
`n`-dimensional nilpotent evolution algebras of maximal nilpotency index (`rank A = n - 1`, `2 ≤ n`)
from *On $\exp(\mathrm{Der}(E))$ of nilpotent evolution algebras* (`arXiv:2207.02684`) by Farrukh
Mukhamedov, Otabek Khakimov, and Izzat Qaralleh, in Lean with standard axioms.

## Main declarations

- **Derivation normal forms**: `derMatCaseOne`, `derMatCaseOne_def`, `derMatCaseOne_apply`,
  `derMatCaseOne_zero`, `derMatCaseOne_add`, `derMatCaseOne_smul`, `derMatCaseOne_sq_eq_zero`,
  `derMatCaseTwo`, `derMatCaseTwo_def`, `derMatCaseTwo_apply`, `derMatCaseTwo_diag`,
  `derMatCaseTwo_topRight`, `derMatCaseTwo_lastCol`, `derMatCaseTwo_zero`, `derMatCaseTwo_add`,
  `derMatCaseTwo_smul`
- **Characterization of `Der(E)` and normalization counterexample**:
  `mem_derivationLieAlgebra_iff_caseOne`, `derivationEquivCaseOne`,
  `rowMatrix_derivationEquivCaseOne`, `mem_derivationLieAlgebra_iff_caseTwo`,
  `derivationEquivCaseTwo`, `rowMatrix_derivationEquivCaseTwo`, `der_coeff_lastCol_general`,
  `not_mem_derivationLieAlgebra_derMatCaseTwo_nonNormalized`

## Source correspondence

- `main.tex` (`arXiv:2207.02684`, Section 3):
  - Theorem `\label{thm_der}`: `derMatCaseOne`, `derMatCaseTwo`,
    `mem_derivationLieAlgebra_iff_caseOne`, `derivationEquivCaseOne`,
    `mem_derivationLieAlgebra_iff_caseTwo`, `derivationEquivCaseTwo`.

## Formalization Notes

- **Theorem 3.1(ii) (`\label{thm_der}`, `main.tex:381–419`)**: Theorem 3.1(ii) omits the
  superdiagonal normalization `a_{i,i+1} = 1` (equation `\eqref{evolalg}` only assumes
  `a_{i,i+1} ≠ 0`), whereas Case (i) holds for any `IsUpperMaxNilpMatrix`
  (`mem_derivationLieAlgebra_iff_caseOne`), the general Case (ii) relation is
  `der_coeff_lastCol_general`, and normalization is necessary for `derMatCaseTwo`
  (`not_mem_derivationLieAlgebra_derMatCaseTwo_nonNormalized`).
-/

@[expose] public section

namespace Papers.arxiv_2207_02684


section SharedHelpers
open EvolutionAlgebra

private lemma finsupp_sum_fin_apply' {n : ℕ} {α M : Type*} [AddCommMonoid M]
    (s : Finset α) (f : α → Fin n →₀ M) (a : Fin n) : (∑ x ∈ s, f x) a = ∑ x ∈ s, f x a :=
  map_sum (Finsupp.applyAddHom a) f s

private theorem mul_basis_eq_smul_mul_self' {n : ℕ} {K E : Type*} [CommRing K]
    [NonUnitalNonAssocRing E] [Module K E] [IsScalarTower K E E] [SMulCommClass K E E]
    {b : Module.Basis (Fin n) K E} (hb : IsNaturalBasis b) (x : E) (j : Fin n) :
    x * b j = b.repr x j • (b j * b j) := by
  rw [hb.mul_eq_sum_repr]; by_cases hj : j ∈ (b.repr x).support
  · rw [Finset.sum_eq_single j]
    · simp [b.repr_self]
    · intro k _ hkj; simp [b.repr_self, hkj]
    · intro hnj; exact (hnj hj).elim
  · rw [show b.repr x j = 0 by simpa [Finsupp.mem_support_iff] using hj, zero_smul]
    exact Finset.sum_eq_zero fun k hk ↦ by simp [b.repr_self, show k ≠ j from fun h ↦ hj (h ▸ hk)]

private theorem basis_mul_eq_smul_mul_self' {n : ℕ} {K E : Type*} [CommRing K]
    [NonUnitalNonAssocRing E] [Module K E] [IsScalarTower K E E] [SMulCommClass K E E]
    {b : Module.Basis (Fin n) K E} (hb : IsNaturalBasis b) (i : Fin n) (y : E) :
    b i * y = b.repr y i • (b i * b i) := by rw [hb.comm]; exact mul_basis_eq_smul_mul_self' hb y i

private theorem mul_eq_sum_repr_univ {n : ℕ} {K E : Type*} [CommRing K]
    [NonUnitalNonAssocRing E] [Module K E] [IsScalarTower K E E] [SMulCommClass K E E]
    {b : Module.Basis (Fin n) K E} (hb : IsNaturalBasis b) (x y : E) :
    x * y = ∑ l : Fin n, (b.repr x l * b.repr y l) • (b l * b l) := by
  rw [hb.mul_eq_sum_repr]; refine Finset.sum_subset (Finset.subset_univ _) fun l _ hnl ↦ ?_
  simp [show b.repr x l = 0 by simpa [Finsupp.mem_support_iff] using hnl]

private theorem eq_zero_of_sum_smul_mul_self_eq_zero {n : ℕ} {K E : Type*} [Field K]
    [NonUnitalNonAssocRing E] [Module K E]
    {b : Module.Basis (Fin n) K E} (hA : IsUpperMaxNilpMatrix (structureMatrix b))
    {c : Fin n → K} (hsum : (∑ i : Fin n, c i • (b i * b i)) = 0) :
    ∀ i : Fin n, i.val + 1 < n → c i = 0 := by
  have hind : ∀ k : ℕ, ∀ i : Fin n, i.val = k → i.val + 1 < n → c i = 0 := fun k ↦ by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rintro i rfl hi
      have hcoord := congrArg (fun z ↦ b.repr z ⟨i.val + 1, hi⟩) hsum
      rw [map_sum, finsupp_sum_fin_apply', map_zero, Finsupp.zero_apply] at hcoord
      have hsingle : (∑ j : Fin n, b.repr (c j • (b j * b j)) ⟨i.val + 1, hi⟩) =
          c i * structureMatrix b i ⟨i.val + 1, hi⟩ := by
        rw [Finset.sum_eq_single i]
        · rw [map_smul, Finsupp.smul_apply, smul_eq_mul, structureMatrix_apply]
        · intro j _ hji; rw [map_smul, Finsupp.smul_apply, smul_eq_mul, ← structureMatrix_apply]
          by_cases hjlt : j.val < i.val
          · rw [ih j.val hjlt j rfl (by omega), zero_mul]
          · have hjne : j.val ≠ i.val := fun h ↦ hji (Fin.ext h)
            rw [hA.1 j ⟨i.val + 1, hi⟩ (Fin.le_def.mpr (by dsimp; omega)), mul_zero]
        · intro hnot; exact (hnot (Finset.mem_univ i)).elim
      rw [hsingle, mul_eq_zero] at hcoord; exact hcoord.resolve_right (hA.2 i hi)
  intro i hi; exact hind i.val i rfl hi

private theorem mul_self_last_eq_zero {n : ℕ} {K E : Type*} [CommRing K]
    [NonUnitalNonAssocRing E] [Module K E] (hn : 1 ≤ n) (b : Module.Basis (Fin n) K E)
    (hup : ∀ i j : Fin n, j ≤ i → structureMatrix b i j = 0) :
    b ⟨n - 1, by omega⟩ * b ⟨n - 1, by omega⟩ = 0 := by
  apply b.repr.injective; ext j; rw [map_zero, Finsupp.zero_apply, ← structureMatrix_apply]
  exact hup ⟨n - 1, by omega⟩ j (Fin.le_def.mpr (by have := j.isLt; dsimp; omega))

private theorem entry_eq_zero_of_offSuperdiagSupport_empty {n : ℕ} {K : Type*} [CommRing K]
    {A : Matrix (Fin n) (Fin n) K} (hemp : offSuperdiagSupport A = ∅)
    {i j : Fin n} (hij : i.val + 1 < j.val) (hj : j.val + 1 < n) : A i j = 0 := by
  have hnot : (i, j) ∉ offSuperdiagSupport A := by rw [hemp]; exact Finset.notMem_empty _
  rw [mem_offSuperdiagSupport_iff] at hnot; by_contra hnz; exact hnot ⟨hij, hj, hnz⟩

private theorem sum_upper_col_le {n : ℕ} {K : Type*} [CommRing K]
    (A M : Matrix (Fin n) (Fin n) K) (hup : ∀ i j : Fin n, j ≤ i → A i j = 0)
    (hM : ∀ u v : Fin n, u ≠ v → v.val + 1 < n → M u v = 0) {i j : Fin n} (hji : j ≤ i) :
    (∑ m : Fin n, A i m * M m j) = 0 := Finset.sum_eq_zero fun m _ ↦ by
  by_cases hmi : m ≤ i
  · rw [hup i m hmi, zero_mul]
  · have h1 : ¬ m.val ≤ i.val := fun h ↦ hmi (Fin.le_def.mpr h)
    have h2 : j.val ≤ i.val := Fin.le_def.mp hji
    have := m.isLt; rw [hM m j (fun h ↦ hmi (h ▸ hji)) (by omega), mul_zero]

private theorem sum_upper_col_lt {n : ℕ} {K : Type*} [CommRing K]
    (A M : Matrix (Fin n) (Fin n) K) (hM : ∀ u v : Fin n, u ≠ v → v.val + 1 < n → M u v = 0)
    (i j : Fin n) (hj : j.val + 1 < n) : (∑ m : Fin n, A i m * M m j) = A i j * M j j := by
  rw [Finset.sum_eq_single j]
  · intro m _ hmj; rw [hM m j hmj hj, mul_zero]
  · intro hnot; exact (hnot (Finset.mem_univ j)).elim

private theorem sum_upper_col_pen {n : ℕ} {K : Type*} [CommRing K] (hn : 1 ≤ n)
    (A M : Matrix (Fin n) (Fin n) K) (hup : ∀ i j : Fin n, j ≤ i → A i j = 0)
    {i : Fin n} (hi_pen : i.val + 1 = n - 1) :
    (∑ m : Fin n, A i m * M m ⟨n - 1, by omega⟩) =
      A i ⟨n - 1, by omega⟩ * M ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ := by
  rw [Finset.sum_eq_single ⟨n - 1, by omega⟩]
  · intro m _ hmne; have h1 : m.val ≠ n - 1 := fun h ↦ hmne (Fin.ext h)
    have := m.isLt; rw [hup i m (Fin.le_def.mpr (by omega)), zero_mul]
  · intro hnot; exact (hnot (Finset.mem_univ _)).elim

private theorem sum_upper_succ_col {n : ℕ} {K : Type*} [CommRing K]
    (A M : Matrix (Fin n) (Fin n) K) (hup : ∀ i j : Fin n, j ≤ i → A i j = 0)
    (hM : ∀ u v : Fin n, u ≠ v → v.val + 1 < n → M u v = 0) (k : Fin n) (hk : k.val + 1 < n) :
    (∑ m : Fin n, A k m * M m ⟨k.val + 1, hk⟩) =
      A k ⟨k.val + 1, hk⟩ * M ⟨k.val + 1, hk⟩ ⟨k.val + 1, hk⟩ := by
  by_cases hpen : k.val + 1 = n - 1
  · have hlast : (⟨k.val + 1, hk⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hlast]; exact sum_upper_col_pen (by omega) A M hup hpen
  · exact sum_upper_col_lt A M hM k ⟨k.val + 1, hk⟩ (by dsimp; omega)

private theorem sum_erase_succ_last_eq_zero {n : ℕ} {K : Type*} [CommRing K] (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) K} (hup : ∀ i j : Fin n, j ≤ i → A i j = 0)
    (hemp : offSuperdiagSupport A = ∅) {i : Fin n} (hi1 : i.val + 1 < n) (f : Fin n → K) :
    (∑ m ∈ (Finset.univ.erase ⟨i.val + 1, hi1⟩).erase ⟨n - 1, by omega⟩, A i m * f m) = 0 := by
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  have h1 : m.val ≠ n - 1 := fun h ↦ (Finset.mem_erase.mp hm).1 (Fin.ext h)
  have h2 : m.val ≠ i.val + 1 := fun h ↦
    (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1 (Fin.ext h)
  by_cases hmi : m ≤ i
  · rw [hup i m hmi, zero_mul]
  · have h3 : ¬ m.val ≤ i.val := fun h ↦ hmi (Fin.le_def.mpr h)
    have := m.isLt; rw [entry_eq_zero_of_offSuperdiagSupport_empty hemp (by omega) (by omega),
      zero_mul]

private lemma lt_pred_of_not_lastCol {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (h0n : ¬ (i.val = 0 ∧ j.val = n - 1))
    (hlast : ¬ (1 ≤ i.val ∧ i.val + 1 < n ∧ j.val = n - 1)) : j.val + 1 < n := by
  by_contra hjge; have hjn : j.val = n - 1 := by have := j.isLt; omega
  by_cases hi0 : i.val = 0
  · exact h0n ⟨hi0, hjn⟩
  · by_cases hin : i.val + 1 < n
    · exact hlast ⟨by omega, hin, hjn⟩
    · exact hij (Fin.ext (by have := i.isLt; omega))

private theorem rowMatrix_toLin_transpose {n : ℕ} {K E : Type*} [CommRing K]
    [AddCommGroup E] [Module K E] (b : Module.Basis (Fin n) K E) (M : Matrix (Fin n) (Fin n) K) :
    rowMatrix b (Matrix.toLin b b M.transpose) = M := by
  rw [rowMatrix_def, LinearMap.toMatrix_toLin, Matrix.transpose_transpose]

private theorem repr_toLin_mul_self {n : ℕ} {K E : Type*} [CommRing K]
    [NonUnitalNonAssocRing E] [Module K E] (b : Module.Basis (Fin n) K E)
    (M : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    b.repr (Matrix.toLin b b M.transpose (b i * b i)) j =
      ∑ m : Fin n, structureMatrix b i m * M m j := by
  rw [mul_self_eq_sum_structureMatrix b i, map_sum, map_sum, finsupp_sum_fin_apply']
  exact Finset.sum_congr rfl fun m _ ↦ by
    rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, ← rowMatrix_apply,
      rowMatrix_toLin_transpose]

end SharedHelpers



section Derivations

/-- Normal-form matrix of a derivation in Case (i) (`I_A ≠ ∅`): only entry `(0, n - 1)` is
nonzero, equal to `β`. -/
noncomputable def derMatCaseOne (n : ℕ) {K : Type*} [Zero K] (β : K) :
    Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j ↦ if i.val = 0 ∧ j.val = n - 1 then β else 0

/-- Definitional unfolding of `derMatCaseOne`. -/
theorem derMatCaseOne_def (n : ℕ) {K : Type*} [Zero K] (β : K) :
    derMatCaseOne n β = Matrix.of fun i j ↦ if i.val = 0 ∧ j.val = n - 1 then β else 0 := rfl

/-- Entrywise evaluation of `derMatCaseOne`. -/
@[simp, grind =] theorem derMatCaseOne_apply (n : ℕ) {K : Type*} [Zero K] (β : K)
    (i j : Fin n) : derMatCaseOne n β i j = if i.val = 0 ∧ j.val = n - 1 then β else 0 := rfl

/-- `derMatCaseOne n 0` is the zero matrix. -/
@[simp] theorem derMatCaseOne_zero (n : ℕ) {K : Type*} [Zero K] :
    derMatCaseOne n (0 : K) = 0 := by ext i j; simp

/-- Additivity of `derMatCaseOne` in `β`. -/
theorem derMatCaseOne_add {n : ℕ} {K : Type*} [AddZeroClass K] (β₁ β₂ : K) :
    derMatCaseOne n β₁ + derMatCaseOne n β₂ = derMatCaseOne n (β₁ + β₂) := by
  ext i j; simp only [Matrix.add_apply, derMatCaseOne_apply]; split_ifs <;> simp

/-- Scalar-multiplication compatibility of `derMatCaseOne` in `β`. -/
theorem derMatCaseOne_smul {n : ℕ} {R K : Type*} [Zero K] [SMulZeroClass R K]
    (c : R) (β : K) : c • derMatCaseOne n β = derMatCaseOne n (c • β) := by
  ext i j; simp only [Matrix.smul_apply, derMatCaseOne_apply]; split_ifs <;> simp

/-- Every Case (i) derivation matrix has square zero whenever `2 ≤ n`. -/
theorem derMatCaseOne_sq_eq_zero {n : ℕ} {K : Type*} [NonUnitalNonAssocSemiring K]
    (hn : 2 ≤ n) (β : K) : derMatCaseOne n β * derMatCaseOne n β = 0 := by
  ext i j; rw [Matrix.mul_apply, Matrix.zero_apply]; refine Finset.sum_eq_zero fun k _ ↦ ?_
  simp only [derMatCaseOne_apply]; split_ifs <;> [omega; exact mul_zero _; exact zero_mul _;
    exact zero_mul _]

/-- Normal-form matrix of a derivation in Case (ii) (`I_A = ∅`) attached to a structure matrix
`A : Matrix (Fin n) (Fin n) K` and parameters `α β : K`. -/
noncomputable def derMatCaseTwo {n : ℕ} {K : Type*} [CommRing K]
    (A : Matrix (Fin n) (Fin n) K) (α β : K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j ↦
    if i = j then (2 ^ i.val : K) * α else if i.val = 0 ∧ j.val = n - 1 then β
    else if h : 1 ≤ i.val ∧ i.val + 1 < n ∧ j.val = n - 1 then
      ((2 ^ i.val : K) - (2 ^ (n - 1) : K)) * α * A ⟨i.val - 1, by omega⟩ ⟨n - 1, by omega⟩
    else 0

/-- Definitional unfolding of `derMatCaseTwo`. -/
theorem derMatCaseTwo_def {n : ℕ} {K : Type*} [CommRing K] (A : Matrix (Fin n) (Fin n) K)
    (α β : K) :
    derMatCaseTwo A α β = Matrix.of fun i j ↦
      if i = j then (2 ^ i.val : K) * α else if i.val = 0 ∧ j.val = n - 1 then β
      else if h : 1 ≤ i.val ∧ i.val + 1 < n ∧ j.val = n - 1 then
        ((2 ^ i.val : K) - (2 ^ (n - 1) : K)) * α * A ⟨i.val - 1, by omega⟩ ⟨n - 1, by omega⟩
      else 0 := rfl

/-- Entrywise evaluation of `derMatCaseTwo`. -/
@[simp, grind =] theorem derMatCaseTwo_apply {n : ℕ} {K : Type*} [CommRing K]
    (A : Matrix (Fin n) (Fin n) K) (α β : K) (i j : Fin n) :
    derMatCaseTwo A α β i j =
      if i = j then (2 ^ i.val : K) * α else if i.val = 0 ∧ j.val = n - 1 then β
      else if h : 1 ≤ i.val ∧ i.val + 1 < n ∧ j.val = n - 1 then
        ((2 ^ i.val : K) - (2 ^ (n - 1) : K)) * α * A ⟨i.val - 1, by omega⟩ ⟨n - 1, by omega⟩
      else 0 := rfl

/-- Diagonal entry of `derMatCaseTwo`. -/
theorem derMatCaseTwo_diag {n : ℕ} {K : Type*} [CommRing K] (A : Matrix (Fin n) (Fin n) K)
    (α β : K) (i : Fin n) : derMatCaseTwo A α β i i = (2 ^ i.val : K) * α := by
  simp [derMatCaseTwo_apply]

/-- Top-right entry `(0, n - 1)` of `derMatCaseTwo` for `2 ≤ n`. -/
theorem derMatCaseTwo_topRight {n : ℕ} {K : Type*} [CommRing K] (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) K) (α β : K) :
    derMatCaseTwo A α β ⟨0, by omega⟩ ⟨n - 1, by omega⟩ = β := by
  have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h; dsimp at this; omega
  simp [derMatCaseTwo_apply, hne]

/-- Last-column entry `(i, n - 1)` of `derMatCaseTwo` for `1 ≤ i.val` and `i.val + 1 < n`. -/
theorem derMatCaseTwo_lastCol {n : ℕ} {K : Type*} [CommRing K] (A : Matrix (Fin n) (Fin n) K)
    (α β : K) {i : Fin n} (hi1 : 1 ≤ i.val) (hi2 : i.val + 1 < n) :
    derMatCaseTwo A α β i ⟨n - 1, by omega⟩ =
      ((2 ^ i.val : K) - (2 ^ (n - 1) : K)) * α * A ⟨i.val - 1, by omega⟩ ⟨n - 1, by omega⟩ := by
  have hne : i ≠ ⟨n - 1, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h; dsimp at this; omega
  simp [derMatCaseTwo_apply, hne, show i.val ≠ 0 by omega, hi1, hi2]

/-- `derMatCaseTwo A 0 0` is the zero matrix. -/
@[simp] theorem derMatCaseTwo_zero {n : ℕ} {K : Type*} [CommRing K]
    (A : Matrix (Fin n) (Fin n) K) : derMatCaseTwo A 0 0 = 0 := by
  ext i j; simp only [derMatCaseTwo_apply, Matrix.zero_apply]; split_ifs <;> simp

/-- Additivity of `derMatCaseTwo` in `(α, β)`. -/
theorem derMatCaseTwo_add {n : ℕ} {K : Type*} [CommRing K] (A : Matrix (Fin n) (Fin n) K)
    (α₁ β₁ α₂ β₂ : K) :
    derMatCaseTwo A α₁ β₁ + derMatCaseTwo A α₂ β₂ = derMatCaseTwo A (α₁ + α₂) (β₁ + β₂) := by
  ext i j; simp only [Matrix.add_apply, derMatCaseTwo_apply]; split_ifs <;> ring

/-- Scalar-multiplication compatibility of `derMatCaseTwo` in `(α, β)`. -/
theorem derMatCaseTwo_smul {n : ℕ} {K : Type*} [CommRing K] (A : Matrix (Fin n) (Fin n) K)
    (c α β : K) : c • derMatCaseTwo A α β = derMatCaseTwo A (c * α) (c * β) := by
  ext i j; simp only [Matrix.smul_apply, derMatCaseTwo_apply, smul_eq_mul]; split_ifs <;> ring

section DerProofs
open EvolutionAlgebra
variable {n : ℕ} {K E : Type*}

private theorem mem_derivationLieAlgebra_iff_basis [CommRing K] [NonUnitalNonAssocRing E]
    [Module K E] [IsScalarTower K E E] [SMulCommClass K E E]
    (b : Module.Basis (Fin n) K E) (hb : IsNaturalBasis b) (D : Module.End K E) :
    D ∈ TauCeti.derivationLieAlgebra K E ↔
      (∀ i j : Fin n, i ≠ j → D (b i) * b j + b i * D (b j) = 0) ∧
        (∀ i : Fin n, D (b i * b i) = (2 : K) • (b i * D (b i))) := by
  rw [TauCeti.mem_derivationLieAlgebra]; constructor
  · intro hD; exact ⟨fun i j hij ↦ by simpa [hb i j hij] using (hD (b i) (b j)).symm,
      fun i ↦ by rw [hD (b i) (b i), hb.comm (D (b i)) (b i), two_smul]⟩
  · rintro ⟨hoff, hdiag⟩ x y
    have hleft : ∀ i : Fin n, D (b i * y) = D (b i) * y + b i * D y := fun i ↦ by
      conv_lhs => rw [← b.sum_repr y, Finset.mul_sum, map_sum]
      conv_rhs =>
        rw [← b.sum_repr y, Finset.mul_sum, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; simp only [mul_smul_comm, map_smul, ← smul_add]
      by_cases hij : i = j
      · subst hij; rw [hdiag i, two_smul, hb.comm (D (b i)) (b i)]
      · simp [hb i j hij, hoff i j hij]
    conv_lhs => rw [← b.sum_repr x, Finset.sum_mul, map_sum]
    conv_rhs =>
      rw [← b.sum_repr x, map_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [smul_mul_assoc, map_smul, ← smul_add, hleft i]

private theorem der_offDiag_eq_zero [Field K] [NonUnitalNonAssocRing E] [Module K E]
    [IsScalarTower K E E] [SMulCommClass K E E] (b : Module.Basis (Fin n) K E)
    (hb : IsNaturalBasis b) (hA : IsUpperMaxNilpMatrix (structureMatrix b))
    {D : Module.End K E} (hD : D ∈ TauCeti.derivationLieAlgebra K E)
    {i j : Fin n} (hij : i ≠ j) (hj : j.val + 1 < n) : rowMatrix b D i j = 0 := by
  have hoff := ((mem_derivationLieAlgebra_iff_basis b hb D).mp hD).1 i j hij
  rw [mul_basis_eq_smul_mul_self' hb (D (b i)) j,
    basis_mul_eq_smul_mul_self' hb i (D (b j)), ← rowMatrix_apply, ← rowMatrix_apply] at hoff
  let c : Fin n → K := fun k ↦
    if k = j then rowMatrix b D i j else if k = i then rowMatrix b D j i else 0
  have hsum : (∑ k : Fin n, c k • (b k * b k)) = 0 := by
    rw [(Finset.insert_erase (Finset.mem_univ j)).symm,
      Finset.sum_insert (Finset.notMem_erase j _), Finset.sum_eq_single i]
    · simpa [c, hij] using hoff
    · intro k hk hki; simp [c, (Finset.mem_erase.mp hk).1, hki]
    · intro hnot; exact (hnot (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)).elim
  simpa [c] using eq_zero_of_sum_smul_mul_self_eq_zero hA hsum j hj

private theorem der_leibniz_coord [Field K] [NonUnitalNonAssocRing E] [Module K E]
    [IsScalarTower K E E] [SMulCommClass K E E] (b : Module.Basis (Fin n) K E)
    (hb : IsNaturalBasis b) {D : Module.End K E} (hD : D ∈ TauCeti.derivationLieAlgebra K E)
    (k j : Fin n) : (∑ m : Fin n, structureMatrix b k m * rowMatrix b D m j) =
      (2 : K) * rowMatrix b D k k * structureMatrix b k j := by
  have hcoord := congrArg (fun z ↦ b.repr z j)
    (((mem_derivationLieAlgebra_iff_basis b hb D).mp hD).2 k)
  rw [mul_self_eq_sum_structureMatrix b k, map_sum, map_sum, finsupp_sum_fin_apply'] at hcoord
  have hlhs : (∑ m : Fin n, b.repr (D (structureMatrix b k m • b m)) j) =
      ∑ m : Fin n, structureMatrix b k m * rowMatrix b D m j := Finset.sum_congr rfl fun m _ ↦ by
    rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, rowMatrix_apply]
  have hrhs : b.repr ((2 : K) • (b k * D (b k))) j =
      (2 : K) * rowMatrix b D k k * structureMatrix b k j := by
    rw [basis_mul_eq_smul_mul_self' hb k (D (b k)), map_smul, map_smul, Finsupp.smul_apply,
      Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, ← rowMatrix_apply, ← structureMatrix_apply]
    ring
  rw [hlhs, hrhs] at hcoord; exact hcoord

private theorem der_diag_eq [Field K] [NonUnitalNonAssocRing E] [Module K E]
    [IsScalarTower K E E] [SMulCommClass K E E] (hn : 1 ≤ n) (b : Module.Basis (Fin n) K E)
    (hb : IsNaturalBasis b) (hA : IsUpperMaxNilpMatrix (structureMatrix b))
    {D : Module.End K E} (hD : D ∈ TauCeti.derivationLieAlgebra K E) :
    ∀ i : Fin n, rowMatrix b D i i =
      (2 ^ i.val : K) * rowMatrix b D ⟨0, by omega⟩ ⟨0, by omega⟩ := by
  have hstep : ∀ k : Fin n, (hk : k.val + 1 < n) →
      rowMatrix b D ⟨k.val + 1, hk⟩ ⟨k.val + 1, hk⟩ = (2 : K) * rowMatrix b D k k := fun k hk ↦ by
    have hcoord := der_leibniz_coord b hb hD k ⟨k.val + 1, hk⟩
    rw [sum_upper_succ_col (structureMatrix b) (rowMatrix b D) hA.1
      (fun u v huv hv ↦ der_offDiag_eq_zero b hb hA hD huv hv) k hk] at hcoord
    exact mul_left_cancel₀ (hA.2 k hk) (by rw [hcoord]; ring)
  have hind : ∀ r : ℕ, (hr : r < n) → rowMatrix b D ⟨r, hr⟩ ⟨r, hr⟩ =
      (2 ^ r : K) * rowMatrix b D ⟨0, by omega⟩ ⟨0, by omega⟩ := fun r ↦ by
    induction r with
    | zero => intro hr; simp
    | succ r ih => intro hr; rw [hstep ⟨r, by omega⟩ hr, ih (by omega), pow_succ']; ring
  intro i; simpa using hind i.val i.isLt

private theorem der_diag_eq_zero_of_nonempty [Field K] [CharZero K] [NonUnitalNonAssocRing E]
    [Module K E] [IsScalarTower K E E] [SMulCommClass K E E] (hn : 1 ≤ n)
    (b : Module.Basis (Fin n) K E) (hb : IsNaturalBasis b)
    (hA : IsUpperMaxNilpMatrix (structureMatrix b))
    (hne : (offSuperdiagSupport (structureMatrix b)).Nonempty)
    {D : Module.End K E} (hD : D ∈ TauCeti.derivationLieAlgebra K E) (i : Fin n) :
    rowMatrix b D i i = 0 := by
  obtain ⟨p, hp⟩ := hne; obtain ⟨h1, h2, hnz⟩ := (mem_offSuperdiagSupport_iff).mp hp
  have hcoord := der_leibniz_coord b hb hD p.1 p.2
  rw [sum_upper_col_lt (structureMatrix b) (rowMatrix b D)
    (fun u v huv hv ↦ der_offDiag_eq_zero b hb hA hD huv hv) p.1 p.2 h2,
    der_diag_eq hn b hb hA hD p.2, der_diag_eq hn b hb hA hD p.1] at hcoord
  have hzero : structureMatrix b p.1 p.2 * ((2 ^ p.2.val : K) - (2 ^ (p.1.val + 1) : K)) *
      rowMatrix b D ⟨0, by omega⟩ ⟨0, by omega⟩ = 0 := by rw [pow_succ']; linear_combination hcoord
  have hpow_ne : (2 ^ p.2.val : K) - (2 ^ (p.1.val + 1) : K) ≠ 0 := fun heq ↦ by
    have hnat : 2 ^ p.2.val = 2 ^ (p.1.val + 1) := Nat.cast_injective
      (by simpa using sub_eq_zero.mp heq : ((2 ^ p.2.val : ℕ) : K) = ((2 ^ (p.1.val + 1) : ℕ) : K))
    have hlt := Nat.pow_lt_pow_right (by omega : 1 < 2) h1; omega
  rw [der_diag_eq hn b hb hA hD i,
    (mul_eq_zero.mp hzero).resolve_left (mul_ne_zero hnz hpow_ne), mul_zero]

private theorem der_lastCol_eq_zero_of_nonempty [Field K] [CharZero K] [NonUnitalNonAssocRing E]
    [Module K E] [IsScalarTower K E E] [SMulCommClass K E E] (hn : 2 ≤ n)
    (b : Module.Basis (Fin n) K E) (hb : IsNaturalBasis b)
    (hA : IsUpperMaxNilpMatrix (structureMatrix b))
    (hne : (offSuperdiagSupport (structureMatrix b)).Nonempty)
    {D : Module.End K E} (hD : D ∈ TauCeti.derivationLieAlgebra K E) :
    ∀ i : Fin n, 1 ≤ i.val → i.val + 1 < n → rowMatrix b D i ⟨n - 1, by omega⟩ = 0 := by
  have hind : ∀ r : ℕ, ∀ i : Fin n, 1 ≤ i.val → i.val + 1 < n → n - 2 - i.val = r →
      rowMatrix b D i ⟨n - 1, by omega⟩ = 0 := fun r ↦ by
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro i hi1 hi2 hr
      have hk1 : (⟨i.val - 1, by omega⟩ : Fin n).val + 1 < n := by dsimp; omega
      have hk_eq : (⟨(⟨i.val - 1, by omega⟩ : Fin n).val + 1, hk1⟩ : Fin n) = i :=
        Fin.ext (by dsimp; omega)
      have hcoord := der_leibniz_coord b hb hD ⟨i.val - 1, by omega⟩ ⟨n - 1, by omega⟩
      rw [der_diag_eq_zero_of_nonempty (by omega) b hb hA hne hD ⟨i.val - 1, by omega⟩,
        mul_zero, zero_mul] at hcoord
      have hlhs : (∑ m : Fin n, structureMatrix b ⟨i.val - 1, by omega⟩ m *
            rowMatrix b D m ⟨n - 1, by omega⟩) =
          structureMatrix b ⟨i.val - 1, by omega⟩ i * rowMatrix b D i ⟨n - 1, by omega⟩ := by
        rw [Finset.sum_eq_single i]
        · intro m _ hmi; by_cases hmk : m ≤ ⟨i.val - 1, by omega⟩
          · rw [hA.1 ⟨i.val - 1, by omega⟩ m hmk, zero_mul]
          · have h1 : ¬ m.val ≤ i.val - 1 := fun h ↦ hmk (Fin.le_def.mpr (by dsimp; omega))
            have h2 : m.val ≠ i.val := fun h ↦ hmi (Fin.ext h)
            by_cases hm_last : m.val + 1 < n
            · rw [ih (n - 2 - m.val) (by omega) m (by omega) hm_last rfl, mul_zero]
            · rw [show m = ⟨n - 1, by omega⟩ from Fin.ext (by have := m.isLt; dsimp; omega),
                der_diag_eq_zero_of_nonempty (by omega) b hb hA hne hD _, mul_zero]
        · intro hnot; exact (hnot (Finset.mem_univ i)).elim
      have hnz := hA.2 ⟨i.val - 1, by omega⟩ hk1
      rw [hk_eq] at hnz; rw [hlhs] at hcoord; exact (mul_eq_zero.mp hcoord).resolve_left hnz
  intro i hi1 hi2; exact hind (n - 2 - i.val) i hi1 hi2 rfl

private theorem derMatCaseOne_mem_derivationLieAlgebra [CommRing K] [NonUnitalNonAssocRing E]
    [Module K E] [IsScalarTower K E E] [SMulCommClass K E E] (hn : 2 ≤ n)
    (b : Module.Basis (Fin n) K E) (hb : IsNaturalBasis b)
    (hup : ∀ i j : Fin n, j ≤ i → structureMatrix b i j = 0) (β : K) :
    Matrix.toLin b b (derMatCaseOne n β).transpose ∈ TauCeti.derivationLieAlgebra K E := by
  have hD_basis : ∀ i : Fin n, Matrix.toLin b b (derMatCaseOne n β).transpose (b i) =
      if i.val = 0 then β • b ⟨n - 1, by omega⟩ else 0 := fun i ↦ by
    rw [rowMatrix_basis b _ i, rowMatrix_toLin_transpose]; split_ifs with hi0
    · rw [Finset.sum_eq_single ⟨n - 1, by omega⟩]
      · simp [hi0]
      · intro j _ hjne; simp [show j.val ≠ n - 1 from fun h ↦ hjne (Fin.ext h)]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    · exact Finset.sum_eq_zero fun j _ ↦ by simp [hi0]
  rw [mem_derivationLieAlgebra_iff_basis b hb]; refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · have hterm : ∀ u v : Fin n, u ≠ v →
        Matrix.toLin b b (derMatCaseOne n β).transpose (b u) * b v = 0 := fun u v huv ↦ by
      rw [hD_basis u]; split_ifs
      · rw [smul_mul_assoc]; by_cases hv : v = ⟨n - 1, by omega⟩
        · subst hv; rw [mul_self_last_eq_zero (by omega) b hup, smul_zero]
        · rw [hb ⟨n - 1, by omega⟩ v (Ne.symm hv), smul_zero]
      · exact zero_mul _
    rw [hterm i j hij, hb.comm (b i), hterm j i hij.symm, add_zero]
  · have h0_ne_last : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    have hlhs : Matrix.toLin b b (derMatCaseOne n β).transpose (b i * b i) = 0 := by
      rw [mul_self_eq_sum_structureMatrix b i, map_sum]
      refine Finset.sum_eq_zero fun j _ ↦ ?_; rw [map_smul, hD_basis j]; split_ifs
      · rw [hup i j (Fin.le_def.mpr (by omega)), zero_smul]
      · exact smul_zero _
    have hrhs : (2 : K) • (b i * Matrix.toLin b b (derMatCaseOne n β).transpose (b i)) = 0 := by
      rw [hD_basis i]; split_ifs with hi0
      · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0, mul_smul_comm, hb _ _ h0_ne_last,
          smul_zero, smul_zero]
      · rw [mul_zero, smul_zero]
    rw [hlhs, hrhs]

end DerProofs

/-- Characterization of `Der(E)` when `I_A ≠ ∅`: `D : Module.End K E` is a derivation if and
only if `rowMatrix b D = derMatCaseOne n β` for some `β : K`. -/
theorem mem_derivationLieAlgebra_iff_caseOne {n : ℕ} {K E : Type*} [Field K] [CharZero K]
    [NonUnitalNonAssocRing E] [Module K E] [IsScalarTower K E E] [SMulCommClass K E E]
    (hn : 2 ≤ n) (b : Module.Basis (Fin n) K E) (hb : EvolutionAlgebra.IsNaturalBasis b)
    (hA : IsNormalizedMaxNilpMatrix (EvolutionAlgebra.structureMatrix b))
    (hne : (offSuperdiagSupport (EvolutionAlgebra.structureMatrix b)).Nonempty)
    (D : Module.End K E) :
    D ∈ TauCeti.derivationLieAlgebra K E ↔ ∃ β : K, rowMatrix b D = derMatCaseOne n β := by
  constructor
  · intro hD; refine ⟨rowMatrix b D ⟨0, by omega⟩ ⟨n - 1, by omega⟩, ?_⟩
    ext i j; rw [derMatCaseOne_apply]; split_ifs with h0n
    · rw [show i = ⟨0, by omega⟩ from Fin.ext h0n.1, show j = ⟨n - 1, by omega⟩ from Fin.ext h0n.2]
    · by_cases hij : i = j
      · subst hij
        exact der_diag_eq_zero_of_nonempty (by omega) b hb hA.toIsUpperMaxNilpMatrix hne hD i
      · by_cases hj : j.val + 1 < n
        · exact der_offDiag_eq_zero b hb hA.toIsUpperMaxNilpMatrix hD hij hj
        · have hj_last : j = ⟨n - 1, by omega⟩ := Fin.ext (by have := j.isLt; dsimp; omega)
          have hjn : j.val = n - 1 := congrArg Fin.val hj_last
          have hi1 : 1 ≤ i.val := by by_contra hi0; exact h0n ⟨by omega, hjn⟩
          have hi2 : i.val + 1 < n := by
            by_contra hil; exact hij (Fin.ext (by have := i.isLt; have := j.isLt; omega))
          rw [hj_last]
          exact der_lastCol_eq_zero_of_nonempty hn b hb hA.toIsUpperMaxNilpMatrix hne hD i hi1 hi2
  · rintro ⟨β, hrow⟩
    have hD : D = Matrix.toLin b b (derMatCaseOne n β).transpose :=
      rowMatrix_injective b (by rw [hrow, rowMatrix_toLin_transpose])
    rw [hD]; exact derMatCaseOne_mem_derivationLieAlgebra hn b hb hA.1 β

/-- Linear equivalence `K ≃ₗ[K] Der(E)` in Case (i) (`I_A ≠ ∅`), mapping `β` to the derivation
whose row matrix is `derMatCaseOne n β`. -/
noncomputable def derivationEquivCaseOne {n : ℕ} {K E : Type*} [Field K] [CharZero K]
    [NonUnitalNonAssocRing E] [Module K E] [IsScalarTower K E E] [SMulCommClass K E E]
    (hn : 2 ≤ n) (b : Module.Basis (Fin n) K E) (hb : EvolutionAlgebra.IsNaturalBasis b)
    (hA : IsNormalizedMaxNilpMatrix (EvolutionAlgebra.structureMatrix b))
    (hne : (offSuperdiagSupport (EvolutionAlgebra.structureMatrix b)).Nonempty) :
    K ≃ₗ[K] TauCeti.derivationLieAlgebra K E where
  toFun β := ⟨Matrix.toLin b b (derMatCaseOne n β).transpose,
    by exact derMatCaseOne_mem_derivationLieAlgebra hn b hb hA.1 β⟩
  invFun D := rowMatrix b (D : Module.End K E) ⟨0, by omega⟩ ⟨n - 1, by omega⟩
  map_add' β₁ β₂ := Subtype.ext <| rowMatrix_injective b <| by
    change rowMatrix b _ = rowMatrix b (_ + _)
    rw [rowMatrix_add]; simp [rowMatrix_toLin_transpose, derMatCaseOne_add]
  map_smul' c β := Subtype.ext <| rowMatrix_injective b <| by
    change rowMatrix b _ = rowMatrix b (_ • _)
    rw [rowMatrix_smul]; simp [rowMatrix_toLin_transpose, derMatCaseOne_smul]
  left_inv β := by
    change rowMatrix b _ ⟨0, by omega⟩ ⟨n - 1, by omega⟩ = β
    rw [rowMatrix_toLin_transpose, derMatCaseOne_apply]; simp
  right_inv D := by
    obtain ⟨β, hβ⟩ :=
      (mem_derivationLieAlgebra_iff_caseOne hn b hb hA hne (D : Module.End K E)).mp D.2
    have hβ_eq : rowMatrix b (D : Module.End K E) ⟨0, by omega⟩ ⟨n - 1, by omega⟩ = β := by
      rw [hβ]; simp
    refine Subtype.ext <| rowMatrix_injective b ?_
    change rowMatrix b (Matrix.toLin b b
      (derMatCaseOne n
        (rowMatrix b (D : Module.End K E) ⟨0, by omega⟩ ⟨n - 1, by omega⟩)).transpose) =
      rowMatrix b (D : Module.End K E)
    rw [rowMatrix_toLin_transpose, hβ_eq, hβ]

/-- Row matrix of `derivationEquivCaseOne` is `derMatCaseOne`. -/
@[simp] theorem rowMatrix_derivationEquivCaseOne {n : ℕ} {K E : Type*} [Field K] [CharZero K]
    [NonUnitalNonAssocRing E] [Module K E] [IsScalarTower K E E] [SMulCommClass K E E]
    (hn : 2 ≤ n) (b : Module.Basis (Fin n) K E) (hb : EvolutionAlgebra.IsNaturalBasis b)
    (hA : IsNormalizedMaxNilpMatrix (EvolutionAlgebra.structureMatrix b))
    (hne : (offSuperdiagSupport (EvolutionAlgebra.structureMatrix b)).Nonempty) (β : K) :
    rowMatrix b ((derivationEquivCaseOne hn b hb hA hne β :
      TauCeti.derivationLieAlgebra K E) : Module.End K E) = derMatCaseOne n β := by
  change rowMatrix b (Matrix.toLin b b (derMatCaseOne n β).transpose) = derMatCaseOne n β
  exact rowMatrix_toLin_transpose b (derMatCaseOne n β)

/-- General last-column derivation relation when `I_A = ∅` and `A` satisfies
`IsUpperMaxNilpMatrix` (without assuming `a_{i-1, i} = 1`), showing that
`a_{i-1, i} * d_{i, n-1} = (2^i - 2^{n-1}) * d_{0,0} * a_{i-1, n-1}`. -/
theorem der_coeff_lastCol_general {n : ℕ} {K E : Type*} [Field K]
    [NonUnitalNonAssocRing E] [Module K E] [IsScalarTower K E E] [SMulCommClass K E E]
    (hn : 2 ≤ n) (b : Module.Basis (Fin n) K E) (hb : EvolutionAlgebra.IsNaturalBasis b)
    (hA : IsUpperMaxNilpMatrix (EvolutionAlgebra.structureMatrix b))
    (hemp : offSuperdiagSupport (EvolutionAlgebra.structureMatrix b) = ∅)
    {D : Module.End K E} (hD : D ∈ TauCeti.derivationLieAlgebra K E)
    {i : Fin n} (hi1 : 1 ≤ i.val) (hi2 : i.val + 1 < n) :
    EvolutionAlgebra.structureMatrix b ⟨i.val - 1, by omega⟩ i *
        rowMatrix b D i ⟨n - 1, by omega⟩ =
      ((2 ^ i.val : K) - (2 ^ (n - 1) : K)) *
        rowMatrix b D ⟨0, by omega⟩ ⟨0, by omega⟩ *
        EvolutionAlgebra.structureMatrix b ⟨i.val - 1, by omega⟩ ⟨n - 1, by omega⟩ := by
  have hcoord := der_leibniz_coord b hb hD ⟨i.val - 1, by omega⟩ ⟨n - 1, by omega⟩
  have hlhs : (∑ m : Fin n, EvolutionAlgebra.structureMatrix b ⟨i.val - 1, by omega⟩ m *
        rowMatrix b D m ⟨n - 1, by omega⟩) =
      EvolutionAlgebra.structureMatrix b ⟨i.val - 1, by omega⟩ i *
          rowMatrix b D i ⟨n - 1, by omega⟩ +
        EvolutionAlgebra.structureMatrix b ⟨i.val - 1, by omega⟩ ⟨n - 1, by omega⟩ *
          rowMatrix b D ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ := by
    have hi_ne_last : i ≠ ⟨n - 1, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    have hk_eq : (⟨(⟨i.val - 1, by omega⟩ : Fin n).val + 1, by dsimp; omega⟩ : Fin n) = i :=
      Fin.ext (by dsimp; omega)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi_ne_last.symm, Finset.mem_univ _⟩)]
    have hrest := sum_erase_succ_last_eq_zero hn hA.1 hemp (i := ⟨i.val - 1, by omega⟩)
      (by dsimp; omega) (fun m ↦ rowMatrix b D m ⟨n - 1, by omega⟩)
    rw [hk_eq] at hrest; rw [hrest, add_zero, add_comm]
  rw [hlhs, der_diag_eq (by omega) b hb hA hD ⟨i.val - 1, by omega⟩,
    der_diag_eq (by omega) b hb hA hD ⟨n - 1, by omega⟩] at hcoord
  have h2pow : (2 : K) * (2 ^ (⟨i.val - 1, by omega⟩ : Fin n).val : K) = (2 ^ i.val : K) := by
    dsimp; rw [← pow_succ', show i.val - 1 + 1 = i.val by omega]
  linear_combination hcoord +
    EvolutionAlgebra.structureMatrix b ⟨i.val - 1, by omega⟩ ⟨n - 1, by omega⟩ *
      rowMatrix b D ⟨0, by omega⟩ ⟨0, by omega⟩ * h2pow

private theorem derMatCaseTwo_mem_derivationLieAlgebra {n : ℕ} {K E : Type*} [Field K]
    [NonUnitalNonAssocRing E] [Module K E] [IsScalarTower K E E] [SMulCommClass K E E]
    (hn : 2 ≤ n) (b : Module.Basis (Fin n) K E) (hb : EvolutionAlgebra.IsNaturalBasis b)
    (hA : IsNormalizedMaxNilpMatrix (EvolutionAlgebra.structureMatrix b))
    (hemp : offSuperdiagSupport (EvolutionAlgebra.structureMatrix b) = ∅) (α β : K) :
    Matrix.toLin b b (derMatCaseTwo (EvolutionAlgebra.structureMatrix b) α β).transpose ∈
      TauCeti.derivationLieAlgebra K E := by
  have hrow : rowMatrix b (Matrix.toLin b b
      (derMatCaseTwo (EvolutionAlgebra.structureMatrix b) α β).transpose) =
      derMatCaseTwo (EvolutionAlgebra.structureMatrix b) α β := rowMatrix_toLin_transpose b _
  have hM_off : ∀ u v : Fin n, u ≠ v → v.val + 1 < n →
      derMatCaseTwo (EvolutionAlgebra.structureMatrix b) α β u v = 0 := fun u v huv hv ↦ by
    simp [derMatCaseTwo_apply, huv, show v.val ≠ n - 1 by omega]
  rw [mem_derivationLieAlgebra_iff_basis b hb]; refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · rw [mul_basis_eq_smul_mul_self' hb _ j, basis_mul_eq_smul_mul_self' hb i _,
      ← rowMatrix_apply, ← rowMatrix_apply, hrow]
    have hterm : ∀ u v : Fin n, u ≠ v →
        derMatCaseTwo (EvolutionAlgebra.structureMatrix b) α β u v • (b v * b v) = 0 :=
      fun u v huv ↦ by
        by_cases hv : v.val + 1 < n
        · rw [hM_off u v huv hv, zero_smul]
        · rw [show v = ⟨n - 1, by omega⟩ from Fin.ext (by have := v.isLt; dsimp; omega),
            mul_self_last_eq_zero (by omega) b hA.1, smul_zero]
    rw [hterm i j hij, hterm j i hij.symm, add_zero]
  · apply b.repr.injective; ext j
    have hrhs : b.repr ((2 : K) • (b i * Matrix.toLin b b
        (derMatCaseTwo (EvolutionAlgebra.structureMatrix b) α β).transpose (b i))) j =
        (2 ^ (i.val + 1) : K) * α * EvolutionAlgebra.structureMatrix b i j := by
      rw [basis_mul_eq_smul_mul_self' hb i _, map_smul, map_smul, Finsupp.smul_apply,
        Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, ← rowMatrix_apply, hrow,
        ← EvolutionAlgebra.structureMatrix_apply, derMatCaseTwo_diag, pow_succ']; ring
    rw [repr_toLin_mul_self, hrhs]
    by_cases hji : j ≤ i
    · rw [hA.1 i j hji, mul_zero, sum_upper_col_le _ _ hA.1 hM_off hji]
    · have hij : i.val < j.val := by
        have : ¬ j.val ≤ i.val := fun h ↦ hji (Fin.le_def.mpr h); omega
      by_cases hj_last : j.val + 1 < n
      · rw [sum_upper_col_lt _ _ hM_off i j hj_last, derMatCaseTwo_diag]
        by_cases hj_succ : j.val = i.val + 1
        · rw [hj_succ]; ring
        · rw [entry_eq_zero_of_offSuperdiagSupport_empty hemp (by omega) hj_last,
            zero_mul, mul_zero]
      · rw [show j = ⟨n - 1, by omega⟩ from Fin.ext (by have := j.isLt; dsimp; omega)]
        have hi1 : i.val + 1 < n := by omega
        by_cases hi_pen : i.val + 1 = n - 1
        · rw [sum_upper_col_pen (by omega) _ _ hA.1 hi_pen, derMatCaseTwo_diag,
            show (⟨n - 1, by omega⟩ : Fin n).val = i.val + 1 by dsimp; omega]; ring
        · have hi2 : i.val + 1 + 1 < n := by omega
          have hne_idx : (⟨i.val + 1, hi1⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := fun h ↦ by
            have := congrArg Fin.val h; dsimp at this; omega
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨i.val + 1, hi1⟩),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_idx.symm, Finset.mem_univ _⟩),
            sum_erase_succ_last_eq_zero hn hA.1 hemp hi1 _, add_zero, hA.2 i hi1, one_mul,
            derMatCaseTwo_lastCol _ α β (i := ⟨i.val + 1, hi1⟩) (by dsimp; omega) hi2,
            derMatCaseTwo_diag]; dsimp; ring

/-- Characterization of `Der(E)` when `I_A = ∅`: `D : Module.End K E` is a derivation if and
only if `rowMatrix b D = derMatCaseTwo (EvolutionAlgebra.structureMatrix b) α β` for some
`α β : K`. -/
theorem mem_derivationLieAlgebra_iff_caseTwo {n : ℕ} {K E : Type*} [Field K]
    [NonUnitalNonAssocRing E] [Module K E] [IsScalarTower K E E] [SMulCommClass K E E]
    (hn : 2 ≤ n) (b : Module.Basis (Fin n) K E) (hb : EvolutionAlgebra.IsNaturalBasis b)
    (hA : IsNormalizedMaxNilpMatrix (EvolutionAlgebra.structureMatrix b))
    (hemp : offSuperdiagSupport (EvolutionAlgebra.structureMatrix b) = ∅)
    (D : Module.End K E) :
    D ∈ TauCeti.derivationLieAlgebra K E ↔
      ∃ α β : K, rowMatrix b D = derMatCaseTwo (EvolutionAlgebra.structureMatrix b) α β := by
  constructor
  · intro hD; refine ⟨rowMatrix b D ⟨0, by omega⟩ ⟨0, by omega⟩,
      rowMatrix b D ⟨0, by omega⟩ ⟨n - 1, by omega⟩, ?_⟩
    ext i j; rw [derMatCaseTwo_apply]; split_ifs with hij h0n hlast
    · subst hij; exact der_diag_eq (by omega) b hb hA.toIsUpperMaxNilpMatrix hD i
    · rw [show i = ⟨0, by omega⟩ from Fin.ext h0n.1, show j = ⟨n - 1, by omega⟩ from Fin.ext h0n.2]
    · have hjn : j = ⟨n - 1, by omega⟩ := Fin.ext hlast.2.2
      have hgen := der_coeff_lastCol_general hn b hb hA.toIsUpperMaxNilpMatrix hemp hD
        hlast.1 hlast.2.1
      have hnorm : EvolutionAlgebra.structureMatrix b ⟨i.val - 1, by omega⟩ i = 1 := by
        have hi_eq : (⟨(⟨i.val - 1, by omega⟩ : Fin n).val + 1, by dsimp; omega⟩ : Fin n) = i :=
          Fin.ext (by dsimp; omega)
        simpa [hi_eq] using hA.2 ⟨i.val - 1, by omega⟩ (by dsimp; omega)
      rw [hnorm, one_mul] at hgen; exact hjn ▸ hgen
    · exact der_offDiag_eq_zero b hb hA.toIsUpperMaxNilpMatrix hD hij
        (lt_pred_of_not_lastCol hij h0n hlast)
  · rintro ⟨α, β, hrow⟩
    have hD : D = Matrix.toLin b b
        (derMatCaseTwo (EvolutionAlgebra.structureMatrix b) α β).transpose :=
      rowMatrix_injective b (by rw [hrow, rowMatrix_toLin_transpose])
    rw [hD]; exact derMatCaseTwo_mem_derivationLieAlgebra hn b hb hA hemp α β

/-- Linear equivalence `(K × K) ≃ₗ[K] Der(E)` in Case (ii) (`I_A = ∅`), mapping `(α, β)` to the
derivation whose row matrix is `derMatCaseTwo (structureMatrix b) α β`. -/
noncomputable def derivationEquivCaseTwo {n : ℕ} {K E : Type*} [Field K]
    [NonUnitalNonAssocRing E] [Module K E] [IsScalarTower K E E] [SMulCommClass K E E]
    (hn : 2 ≤ n) (b : Module.Basis (Fin n) K E) (hb : EvolutionAlgebra.IsNaturalBasis b)
    (hA : IsNormalizedMaxNilpMatrix (EvolutionAlgebra.structureMatrix b))
    (hemp : offSuperdiagSupport (EvolutionAlgebra.structureMatrix b) = ∅) :
    (K × K) ≃ₗ[K] TauCeti.derivationLieAlgebra K E where
  toFun p := ⟨Matrix.toLin b b
      (derMatCaseTwo (EvolutionAlgebra.structureMatrix b) p.1 p.2).transpose,
    by exact derMatCaseTwo_mem_derivationLieAlgebra hn b hb hA hemp p.1 p.2⟩
  invFun D := (rowMatrix b (D : Module.End K E) ⟨0, by omega⟩ ⟨0, by omega⟩,
    rowMatrix b (D : Module.End K E) ⟨0, by omega⟩ ⟨n - 1, by omega⟩)
  map_add' p₁ p₂ := Subtype.ext <| rowMatrix_injective b <| by
    change rowMatrix b _ = rowMatrix b (_ + _)
    rw [rowMatrix_add]; simp [rowMatrix_toLin_transpose, derMatCaseTwo_add]
  map_smul' c p := Subtype.ext <| rowMatrix_injective b <| by
    change rowMatrix b _ = rowMatrix b (_ • _)
    rw [rowMatrix_smul]; simp [rowMatrix_toLin_transpose, derMatCaseTwo_smul]
  left_inv p := by
    ext
    · change rowMatrix b _ ⟨0, by omega⟩ ⟨0, by omega⟩ = p.1
      rw [rowMatrix_toLin_transpose, derMatCaseTwo_diag]; simp
    · change rowMatrix b _ ⟨0, by omega⟩ ⟨n - 1, by omega⟩ = p.2
      rw [rowMatrix_toLin_transpose, derMatCaseTwo_topRight hn]
  right_inv D := by
    obtain ⟨α, β, hαβ⟩ :=
      (mem_derivationLieAlgebra_iff_caseTwo hn b hb hA hemp (D : Module.End K E)).mp D.2
    have hα_eq : rowMatrix b (D : Module.End K E) ⟨0, by omega⟩ ⟨0, by omega⟩ = α := by
      rw [hαβ, derMatCaseTwo_diag]; simp
    have hβ_eq : rowMatrix b (D : Module.End K E) ⟨0, by omega⟩ ⟨n - 1, by omega⟩ = β := by
      rw [hαβ, derMatCaseTwo_topRight hn]
    refine Subtype.ext <| rowMatrix_injective b ?_
    change rowMatrix b (Matrix.toLin b b
      (derMatCaseTwo (EvolutionAlgebra.structureMatrix b)
        (rowMatrix b (D : Module.End K E) ⟨0, by omega⟩ ⟨0, by omega⟩)
        (rowMatrix b (D : Module.End K E) ⟨0, by omega⟩ ⟨n - 1, by omega⟩)).transpose) =
      rowMatrix b (D : Module.End K E)
    rw [rowMatrix_toLin_transpose, hα_eq, hβ_eq, hαβ]

/-- Row matrix of `derivationEquivCaseTwo` is `derMatCaseTwo`. -/
@[simp] theorem rowMatrix_derivationEquivCaseTwo {n : ℕ} {K E : Type*} [Field K]
    [NonUnitalNonAssocRing E] [Module K E] [IsScalarTower K E E] [SMulCommClass K E E]
    (hn : 2 ≤ n) (b : Module.Basis (Fin n) K E) (hb : EvolutionAlgebra.IsNaturalBasis b)
    (hA : IsNormalizedMaxNilpMatrix (EvolutionAlgebra.structureMatrix b))
    (hemp : offSuperdiagSupport (EvolutionAlgebra.structureMatrix b) = ∅) (p : K × K) :
    rowMatrix b ((derivationEquivCaseTwo hn b hb hA hemp p :
      TauCeti.derivationLieAlgebra K E) : Module.End K E) =
      derMatCaseTwo (EvolutionAlgebra.structureMatrix b) p.1 p.2 := by
  change rowMatrix b (Matrix.toLin b b
    (derMatCaseTwo (EvolutionAlgebra.structureMatrix b) p.1 p.2).transpose) = _
  exact rowMatrix_toLin_transpose b _

/-- Necessity of normalizing the first superdiagonal: for the non-normalized 3-dimensional maximal-
rank nilpotent evolution algebra `A₃` (`A₃ 0 1 = 2`, `A₃ 0 2 = A₃ 1 2 = 1`, `I_{A₃} = ∅`), the
linear map with row matrix `derMatCaseTwo A₃ 1 0` is not a derivation. -/
theorem not_mem_derivationLieAlgebra_derMatCaseTwo_nonNormalized :
    let A₃ : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i j ↦
        if i.val = 0 ∧ j.val = 1 then 2
        else if (i.val = 0 ∧ j.val = 2) ∨ (i.val = 1 ∧ j.val = 2) then 1
        else 0
    let D : Module.End ℝ (EvolutionAlgebra.OfMatrix A₃) :=
      Matrix.toLin (EvolutionAlgebra.stdBasis A₃) (EvolutionAlgebra.stdBasis A₃)
        (derMatCaseTwo A₃ 1 0).transpose
    IsUpperMaxNilpMatrix A₃ ∧ offSuperdiagSupport A₃ = ∅ ∧
      rowMatrix (EvolutionAlgebra.stdBasis A₃) D = derMatCaseTwo A₃ 1 0 ∧
      D ∉ TauCeti.derivationLieAlgebra ℝ (EvolutionAlgebra.OfMatrix A₃) := by
  intro A₃ D
  have hupper : IsUpperMaxNilpMatrix A₃ :=
    ⟨fun i j _ ↦ by fin_cases i <;> fin_cases j <;> simp_all [A₃],
      fun i hi ↦ by fin_cases i <;> [simp [A₃]; simp [A₃]; exact absurd hi (by decide)]⟩
  have hemp : offSuperdiagSupport A₃ = ∅ := by
    ext ⟨i, j⟩; simp only [mem_offSuperdiagSupport_iff, Finset.notMem_empty, iff_false]
    fin_cases i <;> fin_cases j <;> simp [A₃]
  have hrow : rowMatrix (EvolutionAlgebra.stdBasis A₃) D = derMatCaseTwo A₃ 1 0 :=
    rowMatrix_toLin_transpose _ _
  refine ⟨hupper, hemp, hrow, fun hD ↦ ?_⟩
  have hgen := der_coeff_lastCol_general (by omega) (EvolutionAlgebra.stdBasis A₃)
    (EvolutionAlgebra.isNaturalBasis_stdBasis A₃)
    (by simpa [EvolutionAlgebra.structureMatrix_stdBasis] using hupper)
    (by simpa [EvolutionAlgebra.structureMatrix_stdBasis] using hemp) hD (i := (1 : Fin 3))
    (by simp) (by simp)
  rw [EvolutionAlgebra.structureMatrix_stdBasis, hrow] at hgen
  have hM12 : derMatCaseTwo A₃ 1 0 1 2 = ((2 ^ 1 : ℝ) - (2 ^ 2 : ℝ)) * 1 * A₃ 0 2 :=
    derMatCaseTwo_lastCol A₃ 1 0 (by simp) (by simp)
  change A₃ 0 1 * derMatCaseTwo A₃ 1 0 1 2 =
    ((2 ^ 1 : ℝ) - (2 ^ 2 : ℝ)) * derMatCaseTwo A₃ 1 0 0 0 * A₃ 0 2 at hgen
  rw [hM12, show A₃ 0 1 = 2 by simp [A₃], show derMatCaseTwo A₃ 1 0 0 0 = 1 by simp,
    show A₃ 0 2 = 1 by simp [A₃]] at hgen; norm_num at hgen

end Derivations


end Papers.arxiv_2207_02684
