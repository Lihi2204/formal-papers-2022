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

import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Automorphisms of Maximal-Index Nilpotent Evolution Algebras

Formalization of the Section 3 characterization of the automorphism group `Aut(E)` for
`n`-dimensional nilpotent evolution algebras of maximal nilpotency index (`rank A = n - 1`, `2 ≤ n`)
from *On $\exp(\mathrm{Der}(E))$ of nilpotent evolution algebras* (`arXiv:2207.02684`) by Farrukh
Mukhamedov, Otabek Khakimov, and Izzat Qaralleh, in Lean with standard axioms.

## Main declarations

- **Automorphism row matrices and recurrence**: `autRowMatrix`, `autRowMatrix_def`,
  `autRowMatrix_apply`, `autRowMatrix_one`, `autRowMatrix_mul`, `autRowMatrix_injective`,
  `autoPhi`, `autoPhi_eq`, `autoPhi_one`, `autoPhi_eq_of_offSuperdiagSupport_empty`,
  `autoMatCaseOne`, `autoMatCaseOne_def`, `autoMatCaseOne_apply`, `autoMatCaseTwo`,
  `autoMatCaseTwo_def`, `autoMatCaseTwo_apply`, `autoMatCaseOne_eq_autoMatCaseTwo`
- **Characterization of `Aut(E)` and normalization counterexample**: `autOfCaseOne`,
  `autRowMatrix_autOfCaseOne`, `aut_iff_caseOne`, `autOfCaseTwo`, `autRowMatrix_autOfCaseTwo`,
  `aut_iff_caseTwo`, `not_aut_autoMatCaseTwo_nonNormalized`

## Source correspondence

- `main.tex` (`arXiv:2207.02684`, Section 3):
  - Theorem `\label{thm_auto}`: `autRowMatrix`, `autoPhi`, `autoMatCaseOne`, `autoMatCaseTwo`,
    `autOfCaseOne`, `aut_iff_caseOne`, `autOfCaseTwo`, `aut_iff_caseTwo`.

## Formalization Notes

- Theorem 3.2 (`\label{thm_auto}`, `main.tex:434–475`) omits the superdiagonal normalization
  `a_{i,i+1} = 1` (equation `\eqref{evolalg}` only assumes `a_{i,i+1} ≠ 0`), which is necessary
  for the explicit last-column normal forms `autoPhi` and `autoMatCaseTwo`
  (`not_aut_autoMatCaseTwo_nonNormalized`).
-/

@[expose] public section

open scoped NonUnitalAlgEquiv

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

@[simp] private theorem rowMatrix_toLin_transpose {n : ℕ} {K E : Type*} [CommRing K]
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



section Automorphisms

/-- Row-convention matrix representation of a non-unital algebra automorphism `φ : E ≃ₙₐ[K] E` in
a basis `b : Module.Basis (Fin n) K E`. -/
noncomputable def autRowMatrix {n : ℕ} {K E : Type*} [CommRing K] [NonUnitalNonAssocRing E]
    [Module K E] (b : Module.Basis (Fin n) K E) (φ : E ≃ₙₐ[K] E) :
    Matrix (Fin n) (Fin n) K :=
  rowMatrix b (NonAssocAlgebra.toLinearEquiv φ).toLinearMap

/-- Definitional unfolding of `autRowMatrix`. -/
theorem autRowMatrix_def {n : ℕ} {K E : Type*} [CommRing K] [NonUnitalNonAssocRing E]
    [Module K E] (b : Module.Basis (Fin n) K E) (φ : E ≃ₙₐ[K] E) :
    autRowMatrix b φ = rowMatrix b (NonAssocAlgebra.toLinearEquiv φ).toLinearMap := rfl

/-- Entrywise evaluation of `autRowMatrix`. -/
@[simp, grind =] theorem autRowMatrix_apply {n : ℕ} {K E : Type*} [CommRing K]
    [NonUnitalNonAssocRing E] [Module K E] (b : Module.Basis (Fin n) K E) (φ : E ≃ₙₐ[K] E)
    (i j : Fin n) : autRowMatrix b φ i j = b.repr (φ (b i)) j := by simp [autRowMatrix]

/-- The row matrix of the identity automorphism `(1 : E ≃ₙₐ[K] E)` is `1`. -/
@[simp] theorem autRowMatrix_one {n : ℕ} {K E : Type*} [CommRing K] [NonUnitalNonAssocRing E]
    [Module K E] (b : Module.Basis (Fin n) K E) : autRowMatrix b (1 : E ≃ₙₐ[K] E) = 1 := by
  change rowMatrix b (1 : Module.End K E) = 1; exact rowMatrix_one b

/-- Row-matrix composition reverses automorphism multiplication:
`autRowMatrix b (φ * ψ) = autRowMatrix b ψ * autRowMatrix b φ`. -/
theorem autRowMatrix_mul {n : ℕ} {K E : Type*} [CommRing K] [NonUnitalNonAssocRing E]
    [Module K E] (b : Module.Basis (Fin n) K E) (φ ψ : E ≃ₙₐ[K] E) :
    autRowMatrix b (φ * ψ) = autRowMatrix b ψ * autRowMatrix b φ := by
  have hcomp : (NonAssocAlgebra.toLinearEquiv (φ * ψ)).toLinearMap =
      (NonAssocAlgebra.toLinearEquiv φ).toLinearMap ∘ₗ
        (NonAssocAlgebra.toLinearEquiv ψ).toLinearMap :=
    LinearMap.ext fun x ↦ NonUnitalAlgEquiv.mul_apply φ ψ x
  rw [autRowMatrix_def, hcomp, rowMatrix_comp, ← autRowMatrix_def, ← autRowMatrix_def]

/-- `autRowMatrix b` is injective on `E ≃ₙₐ[K] E`. -/
theorem autRowMatrix_injective {n : ℕ} {K E : Type*} [CommRing K] [NonUnitalNonAssocRing E]
    [Module K E] (b : Module.Basis (Fin n) K E) : Function.Injective (autRowMatrix b) :=
  fun φ ψ h ↦ by ext x; exact congrArg (fun f : E →ₗ[K] E ↦ f x) (rowMatrix_injective b h)

/-- Recursive sequence `φ_{n-r, n}` (`autoPhi A α r`) computing the last-column entries of an
automorphism row matrix in Case (i) (`I_A ≠ ∅`), indexed by `r = n - 1 - i`. -/
noncomputable def autoPhi {n : ℕ} {K : Type*} [CommRing K]
    (A : Matrix (Fin n) (Fin n) K) (α : K) (r : ℕ) : K :=
  if hr : 1 ≤ r ∧ r + 1 < n then
    A ⟨n - 2 - r, by omega⟩ ⟨n - 1, by omega⟩ * (α ^ (2 ^ (n - 1 - r)) - α ^ (2 ^ (n - 1))) -
      ∑ k ∈ (Finset.Ico 1 r).attach, A ⟨n - 2 - r, by omega⟩ ⟨n - 1 - k.1, by
        have hk := Finset.mem_Ico.mp k.2; omega⟩ * autoPhi A α k.1
  else 0
termination_by r
decreasing_by have hk := Finset.mem_Ico.mp k.2; omega

/-- Unfolding recurrence for `autoPhi` when `1 ≤ r` and `r + 1 < n`. -/
theorem autoPhi_eq {n : ℕ} {K : Type*} [CommRing K] (A : Matrix (Fin n) (Fin n) K)
    (α : K) {r : ℕ} (hr : 1 ≤ r ∧ r + 1 < n) :
    autoPhi A α r =
      A ⟨n - 2 - r, by omega⟩ ⟨n - 1, by omega⟩ * (α ^ (2 ^ (n - 1 - r)) - α ^ (2 ^ (n - 1))) -
        ∑ k ∈ Finset.Ico 1 r, A ⟨n - 2 - r, by omega⟩ ⟨n - 1 - k, by omega⟩ * autoPhi A α k := by
  rw [autoPhi]; simp only [hr, and_self, ↓reduceDIte]; congr 1
  rw [← Finset.sum_attach (Finset.Ico 1 r)
    (fun k ↦ A ⟨n - 2 - r, by omega⟩ ⟨n - 1 - k, by omega⟩ * autoPhi A α k)]

/-- Base step `r = 1` of `autoPhi` for `3 ≤ n`. -/
theorem autoPhi_one {n : ℕ} {K : Type*} [CommRing K] (hn : 3 ≤ n)
    (A : Matrix (Fin n) (Fin n) K) (α : K) :
    autoPhi A α 1 =
      A ⟨n - 3, by omega⟩ ⟨n - 1, by omega⟩ * (α ^ (2 ^ (n - 2)) - α ^ (2 ^ (n - 1))) := by
  rw [autoPhi_eq A α (by omega)]
  simp [show n - 2 - 1 = n - 3 by omega, show n - 1 - 1 = n - 2 by omega]

/-- When `offSuperdiagSupport A = ∅`, `autoPhi` reduces to a closed-form single term. -/
theorem autoPhi_eq_of_offSuperdiagSupport_empty {n : ℕ} {K : Type*} [CommRing K]
    {A : Matrix (Fin n) (Fin n) K} (hemp : offSuperdiagSupport A = ∅)
    (α : K) {r : ℕ} (hr : 1 ≤ r ∧ r + 1 < n) :
    autoPhi A α r =
      A ⟨n - 2 - r, by omega⟩ ⟨n - 1, by omega⟩ * (α ^ (2 ^ (n - 1 - r)) - α ^ (2 ^ (n - 1))) := by
  rw [autoPhi_eq A α hr]
  suffices hzero : (∑ k ∈ Finset.Ico 1 r,
      A ⟨n - 2 - r, by omega⟩ ⟨n - 1 - k, by omega⟩ * autoPhi A α k) = 0 by rw [hzero, sub_zero]
  refine Finset.sum_eq_zero fun k hk ↦ ?_; rw [Finset.mem_Ico] at hk
  rw [entry_eq_zero_of_offSuperdiagSupport_empty hemp (by dsimp; omega) (by dsimp; omega),
    zero_mul]

/-- Normal-form automorphism row matrix in Case (i) (`I_A ≠ ∅`) attached to `A` and parameters
`α β : K`. -/
noncomputable def autoMatCaseOne {n : ℕ} {K : Type*} [CommRing K]
    (A : Matrix (Fin n) (Fin n) K) (α β : K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j ↦
    if i = j then α ^ (2 ^ i.val) else if i.val = 0 ∧ j.val = n - 1 then β
    else if 1 ≤ i.val ∧ i.val + 1 < n ∧ j.val = n - 1 then autoPhi A α (n - 1 - i.val) else 0

/-- Definitional unfolding of `autoMatCaseOne`. -/
theorem autoMatCaseOne_def {n : ℕ} {K : Type*} [CommRing K]
    (A : Matrix (Fin n) (Fin n) K) (α β : K) :
    autoMatCaseOne A α β = Matrix.of fun i j ↦
      if i = j then α ^ (2 ^ i.val) else if i.val = 0 ∧ j.val = n - 1 then β
      else if 1 ≤ i.val ∧ i.val + 1 < n ∧ j.val = n - 1 then autoPhi A α (n - 1 - i.val)
      else 0 := rfl

/-- Entrywise evaluation of `autoMatCaseOne`. -/
@[simp, grind =] theorem autoMatCaseOne_apply {n : ℕ} {K : Type*} [CommRing K]
    (A : Matrix (Fin n) (Fin n) K) (α β : K) (i j : Fin n) :
    autoMatCaseOne A α β i j =
      if i = j then α ^ (2 ^ i.val) else if i.val = 0 ∧ j.val = n - 1 then β
      else if 1 ≤ i.val ∧ i.val + 1 < n ∧ j.val = n - 1 then autoPhi A α (n - 1 - i.val)
      else 0 := rfl

/-- Normal-form automorphism row matrix in Case (ii) (`I_A = ∅`) attached to `A` and parameters
`α β : K`. -/
noncomputable def autoMatCaseTwo {n : ℕ} {K : Type*} [CommRing K]
    (A : Matrix (Fin n) (Fin n) K) (α β : K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j ↦
    if i = j then α ^ (2 ^ i.val) else if i.val = 0 ∧ j.val = n - 1 then β
    else if h : 1 ≤ i.val ∧ i.val + 1 < n ∧ j.val = n - 1 then
      A ⟨i.val - 1, by omega⟩ ⟨n - 1, by omega⟩ * (α ^ (2 ^ i.val) - α ^ (2 ^ (n - 1)))
    else 0

/-- Definitional unfolding of `autoMatCaseTwo`. -/
theorem autoMatCaseTwo_def {n : ℕ} {K : Type*} [CommRing K]
    (A : Matrix (Fin n) (Fin n) K) (α β : K) :
    autoMatCaseTwo A α β = Matrix.of fun i j ↦
      if i = j then α ^ (2 ^ i.val) else if i.val = 0 ∧ j.val = n - 1 then β
      else if h : 1 ≤ i.val ∧ i.val + 1 < n ∧ j.val = n - 1 then
        A ⟨i.val - 1, by omega⟩ ⟨n - 1, by omega⟩ * (α ^ (2 ^ i.val) - α ^ (2 ^ (n - 1)))
      else 0 := rfl

/-- Entrywise evaluation of `autoMatCaseTwo`. -/
@[simp, grind =] theorem autoMatCaseTwo_apply {n : ℕ} {K : Type*} [CommRing K]
    (A : Matrix (Fin n) (Fin n) K) (α β : K) (i j : Fin n) :
    autoMatCaseTwo A α β i j =
      if i = j then α ^ (2 ^ i.val) else if i.val = 0 ∧ j.val = n - 1 then β
      else if h : 1 ≤ i.val ∧ i.val + 1 < n ∧ j.val = n - 1 then
        A ⟨i.val - 1, by omega⟩ ⟨n - 1, by omega⟩ * (α ^ (2 ^ i.val) - α ^ (2 ^ (n - 1)))
      else 0 := rfl

/-- When `offSuperdiagSupport A = ∅`, `autoMatCaseOne A α β = autoMatCaseTwo A α β`. -/
theorem autoMatCaseOne_eq_autoMatCaseTwo {n : ℕ} {K : Type*} [CommRing K]
    {A : Matrix (Fin n) (Fin n) K} (hemp : offSuperdiagSupport A = ∅) (α β : K) :
    autoMatCaseOne A α β = autoMatCaseTwo A α β := by
  ext i j; simp only [autoMatCaseOne_apply, autoMatCaseTwo_apply]; split_ifs with hij h0 h1
  · rfl
  · rfl
  · rw [autoPhi_eq_of_offSuperdiagSupport_empty hemp α ⟨by omega, by omega⟩,
      show (⟨n - 2 - (n - 1 - i.val), by omega⟩ : Fin n) = ⟨i.val - 1, by omega⟩ from
        Fin.ext (by dsimp; omega), show n - 1 - (n - 1 - i.val) = i.val by omega]
  · rfl

section AutProofs
open EvolutionAlgebra
variable {n : ℕ} {K E : Type*}

private theorem aut_row_last_eq_zero [Field K] [NonUnitalNonAssocRing E] [Module K E]
    [IsScalarTower K E E] [SMulCommClass K E E] (hn : 2 ≤ n) (b : Module.Basis (Fin n) K E)
    (hb : IsNaturalBasis b) (hA : IsUpperMaxNilpMatrix (structureMatrix b))
    (φ : E ≃ₙₐ[K] E) {l : Fin n} (hl : l.val + 1 < n) :
    autRowMatrix b φ ⟨n - 1, by omega⟩ l = 0 := by
  have hmul : φ (b ⟨n - 1, by omega⟩) * φ (b ⟨n - 1, by omega⟩) = 0 := by
    rw [← map_mul φ, mul_self_last_eq_zero (by omega) b hA.1, map_zero]
  rw [mul_eq_sum_repr_univ hb] at hmul
  exact mul_self_eq_zero.mp (by
    simpa [autRowMatrix_apply] using eq_zero_of_sum_smul_mul_self_eq_zero hA hmul l hl)

private theorem aut_col_mul_eq_zero [Field K] [NonUnitalNonAssocRing E] [Module K E]
    [IsScalarTower K E E] [SMulCommClass K E E] (b : Module.Basis (Fin n) K E)
    (hb : IsNaturalBasis b) (hA : IsUpperMaxNilpMatrix (structureMatrix b))
    (φ : E ≃ₙₐ[K] E) {i j l : Fin n} (hij : i ≠ j) (hl : l.val + 1 < n) :
    autRowMatrix b φ i l * autRowMatrix b φ j l = 0 := by
  have hmul : φ (b i) * φ (b j) = 0 := by rw [← map_mul φ, hb i j hij, map_zero]
  rw [mul_eq_sum_repr_univ hb] at hmul
  simpa [autRowMatrix_apply] using eq_zero_of_sum_smul_mul_self_eq_zero hA hmul l hl

private theorem aut_apply_of_cols_zero [CommRing K] [NonUnitalNonAssocRing E] [Module K E]
    (hn : 2 ≤ n) (b : Module.Basis (Fin n) K E) (φ : E ≃ₙₐ[K] E) (i σ : Fin n)
    (hzero : ∀ l : Fin n, l.val + 1 < n → l ≠ σ → autRowMatrix b φ i l = 0) :
    φ (b i) = if σ.val + 1 < n then
        autRowMatrix b φ i σ • b σ + autRowMatrix b φ i ⟨n - 1, by omega⟩ • b ⟨n - 1, by omega⟩
      else autRowMatrix b φ i ⟨n - 1, by omega⟩ • b ⟨n - 1, by omega⟩ := by
  have hsum : φ (b i) = ∑ l : Fin n, autRowMatrix b φ i l • b l := by
    rw [show φ (b i) = (NonAssocAlgebra.toLinearEquiv φ).toLinearMap (b i) from rfl,
      rowMatrix_basis]; rfl
  rw [hsum]; split_ifs with hσ
  · have hσ_ne_last : σ ≠ ⟨n - 1, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ σ),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hσ_ne_last.symm, Finset.mem_univ _⟩)]
    have hrest : (∑ l ∈ (Finset.univ.erase σ).erase ⟨n - 1, by omega⟩,
        autRowMatrix b φ i l • b l) = 0 := Finset.sum_eq_zero fun l hl ↦ by
      have h1 : l.val ≠ n - 1 := fun h ↦ (Finset.mem_erase.mp hl).1 (Fin.ext h)
      have := l.isLt
      rw [hzero l (by omega) (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1, zero_smul]
    rw [hrest, add_zero, add_comm]
  · rw [Finset.sum_eq_single ⟨n - 1, by omega⟩]
    · intro l _ hlne; have h1 : l.val ≠ n - 1 := fun h ↦ hlne (Fin.ext h)
      have := l.isLt; rw [hzero l (by omega) (fun h ↦ hσ (h ▸ by omega)), zero_smul]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim

private theorem aut_last_last_ne_zero [Field K] [NonUnitalNonAssocRing E] [Module K E]
    [IsScalarTower K E E] [SMulCommClass K E E] (hn : 2 ≤ n) (b : Module.Basis (Fin n) K E)
    (hb : IsNaturalBasis b) (hA : IsUpperMaxNilpMatrix (structureMatrix b))
    (φ : E ≃ₙₐ[K] E) : autRowMatrix b φ ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ ≠ 0 := fun h0 ↦ by
  have h1 := aut_apply_of_cols_zero hn b φ ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩
    fun l hl _ ↦ aut_row_last_eq_zero hn b hb hA φ hl
  rw [ite_eq_right_iff.mpr (fun h ↦ by dsimp at h; omega), h0, zero_smul] at h1
  exact b.ne_zero ⟨n - 1, by omega⟩ (φ.injective (h1.trans (map_zero φ).symm))

private theorem aut_exists_unique_col [Field K] [NonUnitalNonAssocRing E] [Module K E]
    [IsScalarTower K E E] [SMulCommClass K E E] (hn : 2 ≤ n) (b : Module.Basis (Fin n) K E)
    (hb : IsNaturalBasis b) (hA : IsUpperMaxNilpMatrix (structureMatrix b)) (φ : E ≃ₙₐ[K] E) :
    ∀ i : Fin n, i.val + 1 < n → ∃ σ : Fin n, σ.val + 1 < n ∧ autRowMatrix b φ i σ ≠ 0 ∧
      ∀ l : Fin n, l.val + 1 < n → l ≠ σ → autRowMatrix b φ i l = 0 := by
  have hNM : autRowMatrix b φ⁻¹ * autRowMatrix b φ = 1 := by
    rw [← autRowMatrix_mul, mul_inv_cancel, autRowMatrix_one]
  have hcol_ne : ∀ l : Fin n, l.val + 1 < n →
      ∃ r : {i : Fin n // i.val + 1 < n}, autRowMatrix b φ r.1 l ≠ 0 := fun l hl ↦ by
    have hentry := congrFun (congrFun hNM l) l; rw [Matrix.mul_apply, Matrix.one_apply_eq] at hentry
    have hex : ∃ r : Fin n, autRowMatrix b φ⁻¹ l r * autRowMatrix b φ r l ≠ 0 := by
      by_contra hall; push Not at hall
      rw [Finset.sum_eq_zero fun r _ ↦ hall r] at hentry; exact zero_ne_one hentry
    obtain ⟨r, hr⟩ := hex; have hMr := right_ne_zero_of_mul hr
    exact ⟨⟨r, by by_contra hge; exact hMr ((Fin.ext (by have := r.isLt; dsimp; omega) :
      r = ⟨n - 1, by omega⟩) ▸ aut_row_last_eq_zero hn b hb hA φ hl)⟩, hMr⟩
  let colToRow : {l : Fin n // l.val + 1 < n} → {i : Fin n // i.val + 1 < n} :=
    fun l ↦ (hcol_ne l.1 l.2).choose
  have hspec : ∀ l, autRowMatrix b φ (colToRow l).1 l.1 ≠ 0 := fun l ↦ (hcol_ne l.1 l.2).choose_spec
  have hlast_ne := aut_last_last_ne_zero hn b hb hA φ
  have hsurj : Function.Surjective colToRow := by
    intro i₀; by_contra hnot
    have hi₀_zero : ∀ l : Fin n, l.val + 1 < n → autRowMatrix b φ i₀.1 l = 0 := fun l hl ↦
      (mul_eq_zero.mp (aut_col_mul_eq_zero b hb hA φ
        (fun h ↦ hnot ⟨⟨l, hl⟩, Subtype.ext h⟩) hl)).resolve_left (hspec ⟨l, hl⟩)
    have hφi₀ := aut_apply_of_cols_zero hn b φ i₀.1 ⟨n - 1, by omega⟩ fun l hl _ ↦ hi₀_zero l hl
    rw [ite_eq_right_iff.mpr (fun h ↦ by dsimp at h; omega)] at hφi₀
    have hφlast := aut_apply_of_cols_zero hn b φ ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩
      fun l hl _ ↦ aut_row_last_eq_zero hn b hb hA φ hl
    rw [ite_eq_right_iff.mpr (fun h ↦ by dsimp at h; omega)] at hφlast
    have hlin : φ (autRowMatrix b φ ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ • b i₀.1 -
        autRowMatrix b φ i₀.1 ⟨n - 1, by omega⟩ • b ⟨n - 1, by omega⟩) = φ 0 := by
      rw [map_sub, map_smul, map_smul, hφi₀, hφlast, smul_smul, smul_smul, mul_comm, sub_self,
        map_zero]
    have hcoord := congrArg (fun z ↦ b.repr z i₀.1) (φ.injective hlin)
    have hi₀_ne_last : i₀.1 ≠ ⟨n - 1, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; have := i₀.2; omega
    simp only [map_sub, map_smul, map_zero, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul,
      Finsupp.zero_apply, b.repr_self, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne hi₀_ne_last, mul_one, mul_zero, sub_zero] at hcoord
    exact hlast_ne hcoord
  have hinj := Finite.injective_iff_surjective.mpr hsurj
  intro i hi; obtain ⟨σ, hσ⟩ := hsurj ⟨i, hi⟩
  refine ⟨σ.1, σ.2, by simpa [hσ] using hspec σ, fun l hl hne ↦ ?_⟩; by_contra hMil
  have hcol_eq : colToRow ⟨l, hl⟩ = ⟨i, hi⟩ := by
    by_contra hne_row
    exact hspec ⟨l, hl⟩ ((mul_eq_zero.mp
      (aut_col_mul_eq_zero b hb hA φ (fun h ↦ hne_row (Subtype.ext h)) hl)).resolve_right hMil)
  exact hne (congrArg Subtype.val (hinj (hcol_eq.trans hσ.symm)))

private theorem aut_basis_sq_eq [CommRing K] [NonUnitalNonAssocRing E] [Module K E]
    [IsScalarTower K E E] [SMulCommClass K E E] (hn : 2 ≤ n) (b : Module.Basis (Fin n) K E)
    (hb : IsNaturalBasis b) (hup : ∀ i j : Fin n, j ≤ i → structureMatrix b i j = 0)
    (φ : E ≃ₙₐ[K] E) {i σ : Fin n} (hσ : σ.val + 1 < n)
    (hunique : ∀ l : Fin n, l.val + 1 < n → l ≠ σ → autRowMatrix b φ i l = 0) :
    φ (b i) * φ (b i) = (autRowMatrix b φ i σ ^ 2) • (b σ * b σ) := by
  have hφi := aut_apply_of_cols_zero hn b φ i σ hunique
  rw [ite_eq_left_iff.mpr (fun h ↦ (h hσ).elim)] at hφi
  have hσ_ne_last : σ ≠ ⟨n - 1, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h; dsimp at this; omega
  rw [hφi]; simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hb σ _ hσ_ne_last,
    hb _ σ hσ_ne_last.symm, mul_self_last_eq_zero (by omega) b hup, smul_zero, add_zero,
    smul_smul, sq]

private theorem aut_offDiag_eq_zero [Field K] [NonUnitalNonAssocRing E] [Module K E]
    [IsScalarTower K E E] [SMulCommClass K E E] (hn : 2 ≤ n) (b : Module.Basis (Fin n) K E)
    (hb : IsNaturalBasis b) (hA : IsUpperMaxNilpMatrix (structureMatrix b)) (φ : E ≃ₙₐ[K] E) :
    (∀ i j : Fin n, i ≠ j → j.val + 1 < n → autRowMatrix b φ i j = 0) ∧
      (∀ i : Fin n, autRowMatrix b φ i i ≠ 0) := by
  have hlast_ne := aut_last_last_ne_zero hn b hb hA φ
  have hind : ∀ t : ℕ, ∀ i : Fin n, i.val + 1 < n → n - 2 - i.val = t →
      (∀ l : Fin n, l.val + 1 < n → l ≠ i → autRowMatrix b φ i l = 0) ∧
        autRowMatrix b φ i i ≠ 0 := fun t ↦ by
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro i hi ht; obtain ⟨σ, hσ, hMiσ, hunique⟩ := aut_exists_unique_col hn b hb hA φ i hi
      have hφi_sq := aut_basis_sq_eq hn b hb hA.1 φ hσ hunique
      have hmul_eq : φ (b i) * φ (b i) = φ (b i * b i) := (map_mul φ (b i) (b i)).symm
      have hcoord_lhs := congrArg (fun z ↦ b.repr z ⟨σ.val + 1, hσ⟩) hmul_eq
      rw [hφi_sq, map_smul, Finsupp.smul_apply, smul_eq_mul, ← structureMatrix_apply] at hcoord_lhs
      have hex_j : ∃ j : Fin n, structureMatrix b i j *
          autRowMatrix b φ j ⟨σ.val + 1, hσ⟩ ≠ 0 := by
        rw [mul_self_eq_sum_structureMatrix b i, map_sum, map_sum,
          finsupp_sum_fin_apply'] at hcoord_lhs
        by_contra hall; push Not at hall
        apply mul_ne_zero (pow_ne_zero 2 hMiσ) (hA.2 σ hσ); rw [hcoord_lhs]
        exact Finset.sum_eq_zero fun j _ ↦ by
          rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, ← autRowMatrix_apply]
          exact hall j
      obtain ⟨j, hj_ne⟩ := hex_j
      have hij_lt : i.val < j.val := by
        by_contra hle'; exact left_ne_zero_of_mul hj_ne (hA.1 i j (Fin.le_def.mpr (by omega)))
      have hi_le_σ : i.val ≤ σ.val := by
        by_cases hj_last : j.val + 1 < n
        · have hIH := (ih (n - 2 - j.val) (by omega) j hj_last rfl).1
          by_cases hσ_last : σ.val + 1 + 1 < n
          · by_contra hlt_σ
            exact right_ne_zero_of_mul hj_ne (hIH ⟨σ.val + 1, hσ⟩ hσ_last fun h ↦ by
              have := congrArg Fin.val h; dsimp at this; omega)
          · have := i.isLt; omega
        · have hj_eq : j = ⟨n - 1, by omega⟩ := Fin.ext (by have := j.isLt; dsimp; omega)
          have hσ_eq : σ.val + 1 = n - 1 := by
            by_contra hne_last; exact right_ne_zero_of_mul hj_ne (hj_eq ▸
              aut_row_last_eq_zero hn b hb hA φ (l := ⟨σ.val + 1, hσ⟩) (by dsimp; omega))
          have := i.isLt; omega
      have hcoord_rhs := congrArg (fun z ↦ b.repr z ⟨i.val + 1, hi⟩) hmul_eq
      rw [hφi_sq, map_smul, Finsupp.smul_apply, smul_eq_mul, ← structureMatrix_apply] at hcoord_rhs
      have hnext_ne : autRowMatrix b φ ⟨i.val + 1, hi⟩ ⟨i.val + 1, hi⟩ ≠ 0 := by
        by_cases hi1_lt : i.val + 1 + 1 < n
        · exact (ih (n - 2 - (i.val + 1)) (by omega) ⟨i.val + 1, hi⟩ hi1_lt rfl).2
        · exact (Fin.ext (by dsimp; omega) : (⟨i.val + 1, hi⟩ : Fin n) = ⟨n - 1, by omega⟩) ▸
            hlast_ne
      have hφbi2 : b.repr (φ (b i * b i)) ⟨i.val + 1, hi⟩ =
          structureMatrix b i ⟨i.val + 1, hi⟩ *
            autRowMatrix b φ ⟨i.val + 1, hi⟩ ⟨i.val + 1, hi⟩ := by
        rw [mul_self_eq_sum_structureMatrix b i, map_sum, map_sum, finsupp_sum_fin_apply',
          Finset.sum_eq_single ⟨i.val + 1, hi⟩]
        · rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, ← autRowMatrix_apply]
        · intro j' _ hjne
          rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, ← autRowMatrix_apply]
          by_cases hji : j' ≤ i
          · rw [hA.1 i j' hji, zero_mul]
          · have h1 : ¬ j'.val ≤ i.val := fun h ↦ hji (Fin.le_def.mpr h)
            have h2 : j'.val ≠ i.val + 1 := fun h ↦ hjne (Fin.ext h)
            by_cases hj'_last : j'.val + 1 < n
            · rw [(ih (n - 2 - j'.val) (by omega) j' hj'_last rfl).1 ⟨i.val + 1, hi⟩
                (by dsimp; omega) hjne.symm, mul_zero]
            · have hj'_eq : j' = ⟨n - 1, by omega⟩ := Fin.ext (by have := j'.isLt; dsimp; omega)
              rw [hj'_eq, aut_row_last_eq_zero hn b hb hA φ
                (by have := congrArg Fin.val hj'_eq; omega), mul_zero]
        · intro hnot; exact (hnot (Finset.mem_univ _)).elim
      rw [hφbi2] at hcoord_rhs
      have hAσ_ne : structureMatrix b σ ⟨i.val + 1, hi⟩ ≠ 0 := fun h0 ↦
        mul_ne_zero (hA.2 i hi) hnext_ne (by rw [← hcoord_rhs, h0, mul_zero])
      have hσ_lt : σ.val < i.val + 1 := by
        by_contra hle'; exact hAσ_ne (hA.1 σ ⟨i.val + 1, hi⟩ (Fin.le_def.mpr (by dsimp; omega)))
      have hσ_eq : σ = i := Fin.ext (by omega); subst hσ_eq; exact ⟨hunique, hMiσ⟩
  refine ⟨fun i j hij hj ↦ ?_, fun i ↦ ?_⟩ <;> by_cases hi_last : i.val + 1 < n
  · exact (hind (n - 2 - i.val) i hi_last rfl).1 j hj hij.symm
  · exact (Fin.ext (by have := i.isLt; dsimp; omega) : i = ⟨n - 1, by omega⟩) ▸
      aut_row_last_eq_zero hn b hb hA φ hj
  · exact (hind (n - 2 - i.val) i hi_last rfl).2
  · exact (Fin.ext (by have := i.isLt; dsimp; omega) : i = ⟨n - 1, by omega⟩) ▸ hlast_ne

private theorem aut_sq_coord [Field K] [NonUnitalNonAssocRing E] [Module K E]
    [IsScalarTower K E E] [SMulCommClass K E E] (hn : 2 ≤ n) (b : Module.Basis (Fin n) K E)
    (hb : IsNaturalBasis b) (hA : IsUpperMaxNilpMatrix (structureMatrix b)) (φ : E ≃ₙₐ[K] E)
    {i : Fin n} (hi : i.val + 1 < n) (k : Fin n) :
    autRowMatrix b φ i i ^ 2 * structureMatrix b i k =
      ∑ m : Fin n, structureMatrix b i m * autRowMatrix b φ m k := by
  have hφi_sq := aut_basis_sq_eq hn b hb hA.1 φ hi fun l hl hne ↦
    (aut_offDiag_eq_zero hn b hb hA φ).1 i l hne.symm hl
  have hcoord := congrArg (fun z ↦ b.repr z k) (map_mul φ (b i) (b i)).symm
  rw [hφi_sq, map_smul, Finsupp.smul_apply, smul_eq_mul, ← structureMatrix_apply,
    mul_self_eq_sum_structureMatrix b i, map_sum, map_sum, finsupp_sum_fin_apply'] at hcoord
  rw [hcoord]; exact Finset.sum_congr rfl fun m _ ↦ by
    rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, ← autRowMatrix_apply]

private theorem aut_diag_eq [Field K] [NonUnitalNonAssocRing E] [Module K E]
    [IsScalarTower K E E] [SMulCommClass K E E] (hn : 2 ≤ n) (b : Module.Basis (Fin n) K E)
    (hb : IsNaturalBasis b) (hA : IsUpperMaxNilpMatrix (structureMatrix b)) (φ : E ≃ₙₐ[K] E) :
    ∀ i : Fin n, autRowMatrix b φ i i =
      autRowMatrix b φ ⟨0, by omega⟩ ⟨0, by omega⟩ ^ (2 ^ i.val) := by
  have hoff := (aut_offDiag_eq_zero hn b hb hA φ).1
  have hstep : ∀ k : Fin n, (hk : k.val + 1 < n) →
      autRowMatrix b φ ⟨k.val + 1, hk⟩ ⟨k.val + 1, hk⟩ = autRowMatrix b φ k k ^ 2 := fun k hk ↦ by
    have hcoord := aut_sq_coord hn b hb hA φ hk ⟨k.val + 1, hk⟩
    rw [sum_upper_succ_col (structureMatrix b) (autRowMatrix b φ) hA.1 hoff k hk,
      mul_comm (autRowMatrix b φ k k ^ 2)] at hcoord
    exact (mul_left_cancel₀ (hA.2 k hk) hcoord).symm
  have hind : ∀ r : ℕ, (hr : r < n) → autRowMatrix b φ ⟨r, hr⟩ ⟨r, hr⟩ =
      autRowMatrix b φ ⟨0, by omega⟩ ⟨0, by omega⟩ ^ (2 ^ r) := fun r ↦ by
    induction r with
    | zero => intro hr; simp
    | succ r ih => intro hr; rw [hstep ⟨r, by omega⟩ hr, ih (by omega), ← pow_mul, pow_succ]
  intro i; simpa using hind i.val i.isLt

private theorem aut_eta_pow_eq_one [Field K] [NonUnitalNonAssocRing E] [Module K E]
    [IsScalarTower K E E] [SMulCommClass K E E] (hn : 2 ≤ n) (b : Module.Basis (Fin n) K E)
    (hb : IsNaturalBasis b) (hA : IsUpperMaxNilpMatrix (structureMatrix b)) (φ : E ≃ₙₐ[K] E) :
    autRowMatrix b φ ⟨0, by omega⟩ ⟨0, by omega⟩ ^ etaGcd (structureMatrix b) = 1 := by
  let u : Kˣ := Units.mk0 (autRowMatrix b φ ⟨0, by omega⟩ ⟨0, by omega⟩)
    ((aut_offDiag_eq_zero hn b hb hA φ).2 ⟨0, by omega⟩)
  have hdvd : ∀ p ∈ offSuperdiagSupport (structureMatrix b),
      orderOf u ∣ 2 ^ p.2.val - 2 ^ (p.1.val + 1) := by
    intro p hp; obtain ⟨h1, h2, hnz⟩ := (mem_offSuperdiagSupport_iff).mp hp
    have hcoord := aut_sq_coord hn b hb hA φ (by omega : p.1.val + 1 < n) p.2
    rw [sum_upper_col_lt (structureMatrix b) (autRowMatrix b φ)
        (aut_offDiag_eq_zero hn b hb hA φ).1 p.1 p.2 h2,
      aut_diag_eq hn b hb hA φ p.1, aut_diag_eq hn b hb hA φ p.2, ← pow_mul, ← pow_succ,
      mul_comm (autRowMatrix b φ ⟨0, by omega⟩ ⟨0, by omega⟩ ^ (2 ^ (p.1.val + 1)))] at hcoord
    have hu_eq : u ^ (2 ^ p.2.val) = u ^ (2 ^ (p.1.val + 1)) := by
      ext; exact (mul_left_cancel₀ hnz hcoord).symm
    have hsub_add : 2 ^ p.2.val = (2 ^ p.2.val - 2 ^ (p.1.val + 1)) + 2 ^ (p.1.val + 1) := by
      have := Nat.pow_le_pow_right (by omega : 0 < 2) (Nat.le_of_lt h1); omega
    exact orderOf_dvd_iff_pow_eq_one.mpr <| by
      have := congrArg (· * (u ^ (2 ^ (p.1.val + 1)))⁻¹) hu_eq
      rw [hsub_add, pow_add] at this; simpa [mul_assoc] using this
  exact congrArg Units.val (orderOf_dvd_iff_pow_eq_one.mp (Finset.dvd_gcd hdvd))

private theorem sum_fin_range_eq_Ico [CommRing K] (i : ℕ) (hi2 : i + 2 < n) (f : ℕ → K) :
    (∑ m : Fin n, if i + 1 < m.val ∧ m.val + 1 < n then f m.val else 0) =
      ∑ k ∈ Finset.Ico 1 (n - 2 - i), f (n - 1 - k) := by
  have hsum_fin : (∑ m : Fin n, if i + 1 < m.val ∧ m.val + 1 < n then f m.val else 0) =
      ∑ m ∈ Finset.Ico (i + 2) (n - 1), f m := by
    rw [← Finset.sum_filter]; refine Finset.sum_bij (fun m _ ↦ m.val)
      (fun m hm ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
                     exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun m hm ↦ by rw [Finset.mem_Ico] at hm; exact ⟨⟨m, by omega⟩, by simp; omega, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hsum_fin]; refine Finset.sum_bij (fun m _ ↦ n - 1 - m)
    (fun m hm ↦ by rw [Finset.mem_Ico] at hm; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    (fun _ hm₁ _ hm₂ h ↦ by rw [Finset.mem_Ico] at hm₁ hm₂; omega)
    (fun k hk ↦ by rw [Finset.mem_Ico] at hk
                   exact ⟨n - 1 - k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
    (fun m hm ↦ by rw [Finset.mem_Ico] at hm; rw [show n - 1 - (n - 1 - m) = m by omega])

private theorem sum_lastCol_split [CommRing K] (A : Matrix (Fin n) (Fin n) K)
    (hup : ∀ i j : Fin n, j ≤ i → A i j = 0) {i : Fin n} (hi2 : i.val + 2 < n) (f : Fin n → K) :
    (∑ m : Fin n, A i m * f m) = A i ⟨i.val + 1, by omega⟩ * f ⟨i.val + 1, by omega⟩ +
      A i ⟨n - 1, by omega⟩ * f ⟨n - 1, by omega⟩ +
      ∑ m : Fin n, (if i.val + 1 < m.val ∧ m.val + 1 < n then A i m * f m else 0) := by
  have hi1 : i.val + 1 < n := by omega
  have hne_idx : (⟨i.val + 1, hi1⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h; dsimp at this; omega
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨i.val + 1, hi1⟩),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_idx.symm, Finset.mem_univ _⟩)]
  let g : Fin n → K := fun m ↦ if i.val + 1 < m.val ∧ m.val + 1 < n then A i m * f m else 0
  have hcongr : (∑ m ∈ (Finset.univ.erase ⟨i.val + 1, hi1⟩).erase ⟨n - 1, by omega⟩, A i m * f m) =
      ∑ m ∈ (Finset.univ.erase ⟨i.val + 1, hi1⟩).erase ⟨n - 1, by omega⟩, g m := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have h1 : m.val ≠ n - 1 := fun h ↦ (Finset.mem_erase.mp hm).1 (Fin.ext h)
    have h2 : m.val ≠ i.val + 1 := fun h ↦
      (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1 (Fin.ext h)
    dsimp only [g]; split_ifs
    · rfl
    · have := m.isLt; rw [hup i m (Fin.le_def.mpr (by omega)), zero_mul]
  have hg1 : g ⟨i.val + 1, hi1⟩ = 0 := ite_eq_right_iff.mpr (fun h ↦ by dsimp at h; omega)
  have hg2 : g ⟨n - 1, by omega⟩ = 0 := ite_eq_right_iff.mpr (fun h ↦ by dsimp at h; omega)
  have hadd2 := Finset.add_sum_erase (Finset.univ.erase ⟨i.val + 1, hi1⟩) g
    (Finset.mem_erase.mpr ⟨hne_idx.symm, Finset.mem_univ _⟩)
  have hadd1 := Finset.add_sum_erase Finset.univ g (Finset.mem_univ ⟨i.val + 1, hi1⟩)
  rw [hg2, zero_add] at hadd2; rw [hg1, zero_add] at hadd1; rw [hcongr, hadd2, hadd1]; ring

private theorem tail_sum_eq_Ico_autoPhi [CommRing K] (A : Matrix (Fin n) (Fin n) K)
    (f : Fin n → K) (α : K) (i : Fin n) (hi2 : i.val + 2 < n)
    (hf : ∀ k (hk : k ∈ Finset.Ico 1 (n - 2 - i.val)),
      f ⟨n - 1 - k, by have := Finset.mem_Ico.mp hk; omega⟩ = autoPhi A α k) :
    (∑ m : Fin n, if i.val + 1 < m.val ∧ m.val + 1 < n then A i m * f m else 0) =
      ∑ k ∈ Finset.Ico 1 (n - 2 - i.val), A i ⟨n - 1 - k, by omega⟩ * autoPhi A α k := by
  have hbij := sum_fin_range_eq_Ico (K := K) i.val hi2
    (fun m ↦ if hm : m < n then A i ⟨m, hm⟩ * f ⟨m, hm⟩ else 0)
  have hleft : (∑ m : Fin n, if i.val + 1 < m.val ∧ m.val + 1 < n then A i m * f m else 0) =
      ∑ m : Fin n, if i.val + 1 < m.val ∧ m.val + 1 < n then
        (if hm : m.val < n then A i ⟨m.val, hm⟩ * f ⟨m.val, hm⟩ else 0) else 0 :=
    Finset.sum_congr rfl fun m _ ↦ by
      split_ifs with _ hlt; exacts [rfl, (hlt m.isLt).elim, rfl]
  rw [hleft, hbij]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' := Finset.mem_Ico.mp hk; simp only [show n - 1 - k < n by omega, ↓reduceDIte, hf k hk]

private theorem aut_lastCol_eq_autoPhi [Field K] [NonUnitalNonAssocRing E] [Module K E]
    [IsScalarTower K E E] [SMulCommClass K E E] (hn : 2 ≤ n) (b : Module.Basis (Fin n) K E)
    (hb : IsNaturalBasis b) (hA : IsNormalizedMaxNilpMatrix (structureMatrix b))
    (φ : E ≃ₙₐ[K] E) : ∀ r : ℕ, 1 ≤ r → r + 1 < n →
      autRowMatrix b φ ⟨n - 1 - r, by omega⟩ ⟨n - 1, by omega⟩ =
        autoPhi (structureMatrix b) (autRowMatrix b φ ⟨0, by omega⟩ ⟨0, by omega⟩) r := by
  intro r; induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro hr1 hr2; let i : Fin n := ⟨n - 2 - r, by omega⟩
    have hi_lt : i.val + 1 < n := by dsimp [i]; omega
    have hi2 : i.val + 2 < n := by dsimp [i]; omega
    have hcoord := aut_sq_coord hn b hb hA.toIsUpperMaxNilpMatrix φ hi_lt ⟨n - 1, by omega⟩
    rw [aut_diag_eq hn b hb hA.toIsUpperMaxNilpMatrix φ i, ← pow_mul, ← pow_succ,
      sum_lastCol_split (structureMatrix b) hA.1 hi2
        (fun m ↦ autRowMatrix b φ m ⟨n - 1, by omega⟩), hA.2 i hi_lt, one_mul,
      aut_diag_eq hn b hb hA.toIsUpperMaxNilpMatrix φ ⟨n - 1, by omega⟩] at hcoord
    have htail := tail_sum_eq_Ico_autoPhi (structureMatrix b)
      (fun m ↦ autRowMatrix b φ m ⟨n - 1, by omega⟩)
      (autRowMatrix b φ ⟨0, by omega⟩ ⟨0, by omega⟩) i hi2 (fun k hk ↦ by
        have hk' := Finset.mem_Ico.mp hk
        exact ih k (by dsimp [i] at hk'; omega) hk'.1 (by dsimp [i] at hk'; omega))
    rw [show n - 2 - i.val = r by dsimp [i]; omega] at htail
    rw [htail, show (⟨i.val + 1, hi_lt⟩ : Fin n) = ⟨n - 1 - r, by omega⟩ from
        Fin.ext (by dsimp [i]; omega),
      show i.val + 1 = n - 1 - r by dsimp [i]; omega] at hcoord
    rw [autoPhi_eq (structureMatrix b) _ ⟨hr1, hr2⟩]
    change autRowMatrix b φ ⟨n - 1 - r, by omega⟩ ⟨n - 1, by omega⟩ = _
    linear_combination -hcoord

private theorem autRowMatrix_eq_autoMatCaseOne [Field K] [NonUnitalNonAssocRing E] [Module K E]
    [IsScalarTower K E E] [SMulCommClass K E E] (hn : 2 ≤ n) (b : Module.Basis (Fin n) K E)
    (hb : IsNaturalBasis b) (hA : IsNormalizedMaxNilpMatrix (structureMatrix b))
    (φ : E ≃ₙₐ[K] E) :
    autRowMatrix b φ = autoMatCaseOne (structureMatrix b)
      (autRowMatrix b φ ⟨0, by omega⟩ ⟨0, by omega⟩)
      (autRowMatrix b φ ⟨0, by omega⟩ ⟨n - 1, by omega⟩) := by
  have hoff := (aut_offDiag_eq_zero hn b hb hA.toIsUpperMaxNilpMatrix φ).1
  ext i j; rw [autoMatCaseOne_apply]; split_ifs with hij h0n hlast
  · subst hij; exact aut_diag_eq hn b hb hA.toIsUpperMaxNilpMatrix φ i
  · rw [show i = ⟨0, by omega⟩ from Fin.ext h0n.1, show j = ⟨n - 1, by omega⟩ from Fin.ext h0n.2]
  · have hjn : j = ⟨n - 1, by omega⟩ := Fin.ext hlast.2.2
    have hi_eq : (⟨n - 1 - (n - 1 - i.val), by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
    rw [hjn]; simpa [hi_eq] using
      aut_lastCol_eq_autoPhi hn b hb hA φ (n - 1 - i.val) (by omega) (by omega)
  · exact hoff i j hij (lt_pred_of_not_lastCol hij h0n hlast)

private theorem autOfParams_bijective [Field K] [NonUnitalNonAssocRing E] [Module K E]
    (b : Module.Basis (Fin n) K E) (A : Matrix (Fin n) (Fin n) K) (α β : K) (hα : α ≠ 0) :
    Function.Bijective (Matrix.toLin b b (autoMatCaseOne A α β).transpose) := by
  have htri : (autoMatCaseOne A α β).IsUpperTriangular := fun i j hji ↦ by
    have hij : i ≠ j := ne_of_gt hji; have hj_lt : j.val < i.val := Fin.lt_def.mp hji
    have := i.isLt; simp [autoMatCaseOne_apply, hij, show j.val ≠ n - 1 by omega]
  have hdet : (autoMatCaseOne A α β).det ≠ 0 := htri.det_ne_zero_iff.mpr fun i ↦ by
    simp only [Matrix.diag_apply, autoMatCaseOne_apply, ↓reduceIte]; exact pow_ne_zero _ hα
  have hunit_t : IsUnit (autoMatCaseOne A α β).transpose := (Matrix.isUnit_iff_isUnit_det _).mpr
    (by rw [Matrix.det_transpose]; exact isUnit_iff_ne_zero.mpr hdet)
  exact (Module.End.isUnit_iff _).mp
    ((LinearMap.isUnit_toMatrix_iff b).mp (by rwa [LinearMap.toMatrix_toLin]))

private theorem autOfParams_map_mul [Field K] [NonUnitalNonAssocRing E] [Module K E]
    [IsScalarTower K E E] [SMulCommClass K E E] (hn : 2 ≤ n) (b : Module.Basis (Fin n) K E)
    (hb : IsNaturalBasis b) (hA : IsNormalizedMaxNilpMatrix (structureMatrix b)) (α β : K)
    (hI : ∀ p ∈ offSuperdiagSupport (structureMatrix b),
      α ^ (2 ^ p.2.val - 2 ^ (p.1.val + 1)) = 1) (x y : E) :
    Matrix.toLin b b (autoMatCaseOne (structureMatrix b) α β).transpose (x * y) =
      Matrix.toLin b b (autoMatCaseOne (structureMatrix b) α β).transpose x *
        Matrix.toLin b b (autoMatCaseOne (structureMatrix b) α β).transpose y := by
  have hrow : rowMatrix b (Matrix.toLin b b (autoMatCaseOne (structureMatrix b) α β).transpose) =
      autoMatCaseOne (structureMatrix b) α β := rowMatrix_toLin_transpose b _
  have hM_off : ∀ u v : Fin n, u ≠ v → v.val + 1 < n →
      autoMatCaseOne (structureMatrix b) α β u v = 0 := fun u v huv hv ↦ by
    simp [autoMatCaseOne_apply, huv, show v.val ≠ n - 1 by omega]
  have hM_diag : ∀ u : Fin n, autoMatCaseOne (structureMatrix b) α β u u = α ^ (2 ^ u.val) :=
    fun u ↦ by simp [autoMatCaseOne_apply]
  have hbasis_mul : ∀ i j : Fin n,
      Matrix.toLin b b (autoMatCaseOne (structureMatrix b) α β).transpose (b i * b j) =
      Matrix.toLin b b (autoMatCaseOne (structureMatrix b) α β).transpose (b i) *
        Matrix.toLin b b (autoMatCaseOne (structureMatrix b) α β).transpose (b j) := by
    intro i j
    have hfx_mul : Matrix.toLin b b (autoMatCaseOne (structureMatrix b) α β).transpose (b i) *
          Matrix.toLin b b (autoMatCaseOne (structureMatrix b) α β).transpose (b j) =
        ∑ l : Fin n, (autoMatCaseOne (structureMatrix b) α β i l *
          autoMatCaseOne (structureMatrix b) α β j l) • (b l * b l) := by
      rw [mul_eq_sum_repr_univ hb]; refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [← rowMatrix_apply, ← rowMatrix_apply, hrow]
    by_cases hij : i = j
    · subst hij; by_cases hi : i.val + 1 < n
      · have hrhs : Matrix.toLin b b (autoMatCaseOne (structureMatrix b) α β).transpose (b i) *
            Matrix.toLin b b (autoMatCaseOne (structureMatrix b) α β).transpose (b i) =
            (α ^ (2 ^ (i.val + 1))) • (b i * b i) := by
          rw [hfx_mul, Finset.sum_eq_single i]
          · rw [hM_diag, ← pow_add, ← two_mul, mul_comm 2, pow_succ]
          · intro l _ hli; by_cases hl : l.val + 1 < n
            · rw [hM_off i l hli.symm hl, zero_mul, zero_smul]
            · rw [show l = ⟨n - 1, by omega⟩ from Fin.ext (by have := l.isLt; dsimp; omega),
                mul_self_last_eq_zero (by omega) b hA.1, smul_zero]
          · intro hnot; exact (hnot (Finset.mem_univ i)).elim
        rw [hrhs]; apply b.repr.injective; ext k
        have hrhs_k : b.repr ((α ^ (2 ^ (i.val + 1))) • (b i * b i)) k =
            α ^ (2 ^ (i.val + 1)) * structureMatrix b i k := by
          rw [map_smul, Finsupp.smul_apply, smul_eq_mul, ← structureMatrix_apply]
        rw [repr_toLin_mul_self, hrhs_k]
        by_cases hk_le : k ≤ i
        · rw [hA.1 i k hk_le, mul_zero, sum_upper_col_le _ _ hA.1 hM_off hk_le]
        · have hik : i.val < k.val := by
            have : ¬ k.val ≤ i.val := fun h ↦ hk_le (Fin.le_def.mpr h); omega
          by_cases hk_lt : k.val + 1 < n
          · rw [sum_upper_col_lt _ _ hM_off i k hk_lt, hM_diag]
            by_cases hks : k.val = i.val + 1
            · rw [hks, mul_comm]
            · by_cases hAik : structureMatrix b i k = 0
              · rw [hAik, zero_mul, mul_zero]
              · have hp : (i, k) ∈ offSuperdiagSupport (structureMatrix b) :=
                  (mem_offSuperdiagSupport_iff).mpr ⟨by dsimp; omega, hk_lt, hAik⟩
                have hadd : 2 ^ k.val = (2 ^ k.val - 2 ^ (i.val + 1)) + 2 ^ (i.val + 1) := by
                  have := Nat.pow_le_pow_right (by omega : 0 < 2)
                    (show i.val + 1 ≤ k.val by omega); omega
                rw [hadd, pow_add, hI (i, k) hp, one_mul, mul_comm]
          · rw [show k = ⟨n - 1, by omega⟩ from Fin.ext (by have := k.isLt; dsimp; omega)]
            by_cases hi_pen : i.val + 1 = n - 1
            · rw [sum_upper_col_pen (by omega) _ _ hA.1 hi_pen, hM_diag,
                show (⟨n - 1, by omega⟩ : Fin n).val = i.val + 1 by dsimp; omega, mul_comm]
            · have hi2 : i.val + 2 < n := by omega
              rw [sum_lastCol_split (structureMatrix b) hA.1 hi2
                  (fun m ↦ autoMatCaseOne (structureMatrix b) α β m ⟨n - 1, by omega⟩),
                hA.2 i hi, one_mul, hM_diag]
              have hM_succ : autoMatCaseOne (structureMatrix b) α β ⟨i.val + 1, hi⟩
                  ⟨n - 1, by omega⟩ = autoPhi (structureMatrix b) α (n - 2 - i.val) := by
                have hne_last : (⟨i.val + 1, hi⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := fun h ↦ by
                  have := congrArg Fin.val h; dsimp at this; omega
                simp [autoMatCaseOne_apply, hne_last, hi2]; congr 1; omega
              have htail := tail_sum_eq_Ico_autoPhi (structureMatrix b)
                (fun m ↦ autoMatCaseOne (structureMatrix b) α β m ⟨n - 1, by omega⟩) α i hi2
                (fun t ht ↦ by
                  have ht' := Finset.mem_Ico.mp ht
                  have hne_last : (⟨n - 1 - t, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := fun h ↦ by
                    have := congrArg Fin.val h; dsimp at this; omega
                  simp [autoMatCaseOne_apply, hne_last, show n - 1 - t ≠ 0 by omega,
                    show 1 ≤ n - 1 - t by omega, show n - 1 - t + 1 < n by omega]
                  congr 1; omega)
              rw [hM_succ, htail, autoPhi_eq _ α ⟨by omega, by omega⟩,
                show (⟨n - 2 - (n - 2 - i.val), by omega⟩ : Fin n) = i from
                  Fin.ext (by dsimp; omega),
                show n - 1 - (n - 2 - i.val) = i.val + 1 by omega]; ring
      · have hi_eq : i = ⟨n - 1, by omega⟩ := Fin.ext (by have := i.isLt; dsimp; omega)
        rw [hi_eq, mul_self_last_eq_zero (by omega) b hA.1, map_zero, ← hi_eq, hfx_mul]
        symm; refine Finset.sum_eq_zero fun l _ ↦ ?_; by_cases hl : l.val + 1 < n
        · rw [hM_off i l (fun h ↦ by subst h; exact hi hl) hl, zero_mul, zero_smul]
        · rw [show l = ⟨n - 1, by omega⟩ from Fin.ext (by have := l.isLt; dsimp; omega),
            mul_self_last_eq_zero (by omega) b hA.1, smul_zero]
    · rw [hb i j hij, map_zero, hfx_mul]; symm; refine Finset.sum_eq_zero fun l _ ↦ ?_
      by_cases hl : l.val + 1 < n
      · by_cases hli : l = i
        · subst hli; rw [hM_off j l (Ne.symm hij) hl, mul_zero, zero_smul]
        · rw [hM_off i l (Ne.symm hli) hl, zero_mul, zero_smul]
      · rw [show l = ⟨n - 1, by omega⟩ from Fin.ext (by have := l.isLt; dsimp; omega),
          mul_self_last_eq_zero (by omega) b hA.1, smul_zero]
  have hleft : ∀ i : Fin n,
      Matrix.toLin b b (autoMatCaseOne (structureMatrix b) α β).transpose (b i * y) =
      Matrix.toLin b b (autoMatCaseOne (structureMatrix b) α β).transpose (b i) *
        Matrix.toLin b b (autoMatCaseOne (structureMatrix b) α β).transpose y := fun i ↦ by
    conv_lhs => rw [← b.sum_repr y, Finset.mul_sum, map_sum]
    conv_rhs => rw [← b.sum_repr y, map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [mul_smul_comm, map_smul, hbasis_mul i j]
  conv_lhs => rw [← b.sum_repr x, Finset.sum_mul, map_sum]
  conv_rhs => rw [← b.sum_repr x, map_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by simp only [smul_mul_assoc, map_smul, hleft i]

end AutProofs

/-- Automorphism of `E` in Case (i) (`I_A ≠ ∅`) with row matrix `autoMatCaseOne A α β` for any
`α β : K` satisfying `α ^ etaGcd A = 1`. -/
noncomputable def autOfCaseOne {n : ℕ} {K E : Type*} [Field K]
    [NonUnitalNonAssocRing E] [Module K E] [IsScalarTower K E E] [SMulCommClass K E E]
    (hn : 2 ≤ n) (b : Module.Basis (Fin n) K E) (hb : EvolutionAlgebra.IsNaturalBasis b)
    (hA : IsNormalizedMaxNilpMatrix (EvolutionAlgebra.structureMatrix b))
    (hne : (offSuperdiagSupport (EvolutionAlgebra.structureMatrix b)).Nonempty)
    (α β : K) (hα : α ^ etaGcd (EvolutionAlgebra.structureMatrix b) = 1) : E ≃ₙₐ[K] E :=
  let e : E ≃ₗ[K] E := LinearEquiv.ofBijective
    (Matrix.toLin b b (autoMatCaseOne (EvolutionAlgebra.structureMatrix b) α β).transpose)
    (by exact autOfParams_bijective b (EvolutionAlgebra.structureMatrix b) α β (fun h0 ↦ by
      rw [h0, zero_pow (Nat.ne_of_gt (etaGcd_pos hne))] at hα; exact zero_ne_one hα))
  { toFun := e, invFun := e.symm, left_inv := e.left_inv, right_inv := e.right_inv,
    map_add' := e.map_add, map_smul' := e.map_smul,
    map_mul' := by
      exact autOfParams_map_mul hn b hb hA α β fun p hp ↦ by
        obtain ⟨m, hm⟩ := etaGcd_dvd hp; rw [hm, pow_mul, hα, one_pow] }

/-- Row matrix of `autOfCaseOne` equals `autoMatCaseOne`. -/
@[simp] theorem autRowMatrix_autOfCaseOne {n : ℕ} {K E : Type*} [Field K]
    [NonUnitalNonAssocRing E] [Module K E] [IsScalarTower K E E] [SMulCommClass K E E]
    (hn : 2 ≤ n) (b : Module.Basis (Fin n) K E) (hb : EvolutionAlgebra.IsNaturalBasis b)
    (hA : IsNormalizedMaxNilpMatrix (EvolutionAlgebra.structureMatrix b))
    (hne : (offSuperdiagSupport (EvolutionAlgebra.structureMatrix b)).Nonempty)
    (α β : K) (hα : α ^ etaGcd (EvolutionAlgebra.structureMatrix b) = 1) :
    autRowMatrix b (autOfCaseOne hn b hb hA hne α β hα) =
      autoMatCaseOne (EvolutionAlgebra.structureMatrix b) α β := by
  ext i j; rw [autRowMatrix_apply]
  change b.repr (Matrix.toLin b b _ (b i)) j = _
  rw [← rowMatrix_apply, rowMatrix_toLin_transpose]

/-- **Characterization of `Aut(E)` in Case (i) (`I_A ≠ ∅`)**: every automorphism has row matrix
`autoMatCaseOne A α β` with `α ^ etaGcd A = 1`, and conversely every such pair `(α, β)` defines
an automorphism. -/
theorem aut_iff_caseOne {n : ℕ} {K E : Type*} [Field K]
    [NonUnitalNonAssocRing E] [Module K E] [IsScalarTower K E E] [SMulCommClass K E E]
    (hn : 2 ≤ n) (b : Module.Basis (Fin n) K E) (hb : EvolutionAlgebra.IsNaturalBasis b)
    (hA : IsNormalizedMaxNilpMatrix (EvolutionAlgebra.structureMatrix b))
    (hne : (offSuperdiagSupport (EvolutionAlgebra.structureMatrix b)).Nonempty) :
    (∀ φ : E ≃ₙₐ[K] E, ∃ α β : K,
        α ^ etaGcd (EvolutionAlgebra.structureMatrix b) = 1 ∧
        autRowMatrix b φ = autoMatCaseOne (EvolutionAlgebra.structureMatrix b) α β) ∧
      (∀ α β : K, α ^ etaGcd (EvolutionAlgebra.structureMatrix b) = 1 →
        ∃ φ : E ≃ₙₐ[K] E,
          autRowMatrix b φ = autoMatCaseOne (EvolutionAlgebra.structureMatrix b) α β) :=
  ⟨fun φ ↦ ⟨autRowMatrix b φ ⟨0, by omega⟩ ⟨0, by omega⟩,
      autRowMatrix b φ ⟨0, by omega⟩ ⟨n - 1, by omega⟩,
      aut_eta_pow_eq_one hn b hb hA.toIsUpperMaxNilpMatrix φ,
      autRowMatrix_eq_autoMatCaseOne hn b hb hA φ⟩,
    fun α β hα ↦ ⟨autOfCaseOne hn b hb hA hne α β hα,
      autRowMatrix_autOfCaseOne hn b hb hA hne α β hα⟩⟩

/-- Automorphism of `E` in Case (ii) (`I_A = ∅`) with row matrix `autoMatCaseTwo A α β` for any
`α β : K` with `α ≠ 0`. -/
noncomputable def autOfCaseTwo {n : ℕ} {K E : Type*} [Field K]
    [NonUnitalNonAssocRing E] [Module K E] [IsScalarTower K E E] [SMulCommClass K E E]
    (hn : 2 ≤ n) (b : Module.Basis (Fin n) K E) (hb : EvolutionAlgebra.IsNaturalBasis b)
    (hA : IsNormalizedMaxNilpMatrix (EvolutionAlgebra.structureMatrix b))
    (hemp : offSuperdiagSupport (EvolutionAlgebra.structureMatrix b) = ∅)
    (α β : K) (hα : α ≠ 0) : E ≃ₙₐ[K] E :=
  let e : E ≃ₗ[K] E := LinearEquiv.ofBijective
    (Matrix.toLin b b (autoMatCaseOne (EvolutionAlgebra.structureMatrix b) α β).transpose)
    (by exact autOfParams_bijective b (EvolutionAlgebra.structureMatrix b) α β hα)
  { toFun := e, invFun := e.symm, left_inv := e.left_inv, right_inv := e.right_inv,
    map_add' := e.map_add, map_smul' := e.map_smul,
    map_mul' := by
      exact autOfParams_map_mul hn b hb hA α β fun p hp ↦ by
        rw [hemp] at hp; exact (Finset.notMem_empty p hp).elim }

/-- Row matrix of `autOfCaseTwo` equals `autoMatCaseTwo`. -/
@[simp] theorem autRowMatrix_autOfCaseTwo {n : ℕ} {K E : Type*} [Field K]
    [NonUnitalNonAssocRing E] [Module K E] [IsScalarTower K E E] [SMulCommClass K E E]
    (hn : 2 ≤ n) (b : Module.Basis (Fin n) K E) (hb : EvolutionAlgebra.IsNaturalBasis b)
    (hA : IsNormalizedMaxNilpMatrix (EvolutionAlgebra.structureMatrix b))
    (hemp : offSuperdiagSupport (EvolutionAlgebra.structureMatrix b) = ∅)
    (α β : K) (hα : α ≠ 0) :
    autRowMatrix b (autOfCaseTwo hn b hb hA hemp α β hα) =
      autoMatCaseTwo (EvolutionAlgebra.structureMatrix b) α β := by
  rw [← autoMatCaseOne_eq_autoMatCaseTwo hemp]; ext i j; rw [autRowMatrix_apply]
  change b.repr (Matrix.toLin b b _ (b i)) j = _
  rw [← rowMatrix_apply, rowMatrix_toLin_transpose]

/-- **Characterization of `Aut(E)` in Case (ii) (`I_A = ∅`)**: every automorphism has row matrix
`autoMatCaseTwo A α β` with `α ≠ 0`, and conversely every such pair `(α, β)` defines an
automorphism. -/
theorem aut_iff_caseTwo {n : ℕ} {K E : Type*} [Field K]
    [NonUnitalNonAssocRing E] [Module K E] [IsScalarTower K E E] [SMulCommClass K E E]
    (hn : 2 ≤ n) (b : Module.Basis (Fin n) K E) (hb : EvolutionAlgebra.IsNaturalBasis b)
    (hA : IsNormalizedMaxNilpMatrix (EvolutionAlgebra.structureMatrix b))
    (hemp : offSuperdiagSupport (EvolutionAlgebra.structureMatrix b) = ∅) :
    (∀ φ : E ≃ₙₐ[K] E, ∃ α β : K, α ≠ 0 ∧
        autRowMatrix b φ = autoMatCaseTwo (EvolutionAlgebra.structureMatrix b) α β) ∧
      (∀ α β : K, α ≠ 0 → ∃ φ : E ≃ₙₐ[K] E,
        autRowMatrix b φ = autoMatCaseTwo (EvolutionAlgebra.structureMatrix b) α β) :=
  ⟨fun φ ↦ ⟨autRowMatrix b φ ⟨0, by omega⟩ ⟨0, by omega⟩,
      autRowMatrix b φ ⟨0, by omega⟩ ⟨n - 1, by omega⟩,
      (aut_offDiag_eq_zero hn b hb hA.toIsUpperMaxNilpMatrix φ).2 ⟨0, by omega⟩,
      (autRowMatrix_eq_autoMatCaseOne hn b hb hA φ).trans
        (autoMatCaseOne_eq_autoMatCaseTwo hemp _ _)⟩,
    fun α β hα ↦ ⟨autOfCaseTwo hn b hb hA hemp α β hα,
      autRowMatrix_autOfCaseTwo hn b hb hA hemp α β hα⟩⟩

/-- Necessity of normalizing the first superdiagonal for automorphisms: for the non-normalized
3-dimensional algebra `A₃` (`A₃ 0 1 = 2`, `A₃ 0 2 = A₃ 1 2 = 1`, `I_{A₃} = ∅`),
`autoMatCaseTwo A₃ 2 0` is not the row matrix of any automorphism of `OfMatrix A₃`. -/
theorem not_aut_autoMatCaseTwo_nonNormalized :
    let A₃ : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i j ↦
        if i.val = 0 ∧ j.val = 1 then 2
        else if (i.val = 0 ∧ j.val = 2) ∨ (i.val = 1 ∧ j.val = 2) then 1
        else 0
    ¬ ∃ φ : EvolutionAlgebra.OfMatrix A₃ ≃ₙₐ[ℝ] EvolutionAlgebra.OfMatrix A₃,
        autRowMatrix (EvolutionAlgebra.stdBasis A₃) φ = autoMatCaseTwo A₃ 2 0 := by
  intro A₃ ⟨φ, hφ⟩
  have hmul : (EvolutionAlgebra.stdBasis A₃).repr
      (φ (EvolutionAlgebra.stdBasis A₃ 0) * φ (EvolutionAlgebra.stdBasis A₃ 0)) 2 =
      (EvolutionAlgebra.stdBasis A₃).repr
        (φ (EvolutionAlgebra.stdBasis A₃ 0 * EvolutionAlgebra.stdBasis A₃ 0)) 2 :=
    congrArg (fun z ↦ (EvolutionAlgebra.stdBasis A₃).repr z 2)
      (map_mul φ (EvolutionAlgebra.stdBasis A₃ 0) (EvolutionAlgebra.stdBasis A₃ 0)).symm
  have hφ0 : φ (EvolutionAlgebra.stdBasis A₃ 0) = (2 : ℝ) • EvolutionAlgebra.stdBasis A₃ 0 := by
    have hbas : φ (EvolutionAlgebra.stdBasis A₃ 0) = ∑ j : Fin 3,
        autRowMatrix (EvolutionAlgebra.stdBasis A₃) φ 0 j • EvolutionAlgebra.stdBasis A₃ j := by
      rw [show φ (EvolutionAlgebra.stdBasis A₃ 0) =
        (NonAssocAlgebra.toLinearEquiv φ).toLinearMap (EvolutionAlgebra.stdBasis A₃ 0) from rfl,
        rowMatrix_basis]; rfl
    rw [hbas, hφ, Fin.sum_univ_three]; simp [A₃, autoMatCaseTwo_apply]
  have hlhs : (EvolutionAlgebra.stdBasis A₃).repr
      (φ (EvolutionAlgebra.stdBasis A₃ 0) * φ (EvolutionAlgebra.stdBasis A₃ 0)) 2 = 4 := by
    rw [hφ0, smul_mul_assoc, mul_smul_comm, smul_smul, map_smul, Finsupp.smul_apply,
      smul_eq_mul, ← EvolutionAlgebra.structureMatrix_apply,
      EvolutionAlgebra.structureMatrix_stdBasis, show A₃ 0 2 = 1 by simp [A₃]]; norm_num
  have hrhs : (EvolutionAlgebra.stdBasis A₃).repr
      (φ (EvolutionAlgebra.stdBasis A₃ 0 * EvolutionAlgebra.stdBasis A₃ 0)) 2 = -8 := by
    rw [EvolutionAlgebra.mul_self_eq_sum_structureMatrix (EvolutionAlgebra.stdBasis A₃) 0,
      EvolutionAlgebra.structureMatrix_stdBasis, Fin.sum_univ_three]
    simp only [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
      ← autRowMatrix_apply]
    rw [hφ, show autoMatCaseTwo A₃ 2 0 1 2 = A₃ 0 2 * ((2 : ℝ) ^ 2 - (2 : ℝ) ^ 4) by
        simp [autoMatCaseTwo_apply],
      show autoMatCaseTwo A₃ 2 0 2 2 = (2 : ℝ) ^ 4 by simp [autoMatCaseTwo_apply],
      show A₃ 0 0 = 0 by simp [A₃], show A₃ 0 1 = 2 by simp [A₃], show A₃ 0 2 = 1 by simp [A₃]]
    norm_num
  rw [hlhs, hrhs] at hmul; norm_num at hmul

end Automorphisms


end Papers.arxiv_2207_02684
