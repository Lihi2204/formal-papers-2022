module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Franz Achleitner, Anton Arnold, Volker
   Mehrmann, "Hypocoercivity and hypocontractivity concepts for linear dynamical systems",
   arXiv:2204.13033 (v2), https://arxiv.org/abs/2204.13033, DOI:
   https://doi.org/10.13001/ela.2023.7531. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_13033.StaircaseForms
public import TauCeti.Analysis.Matrix.Sqrt

import Papers.arxiv_2204_13033.PolarDecomposition
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Discrete-Time Staircase Form and Hypocontractivity Index

Unitary off-diagonal and power-filtration identities, discrete-time `(U, Q)` staircase form,
compiled-source discrepancy counterexamples,
and exact hypocontractivity index characterizations for right and left polar decompositions from
Appendix A of `arXiv:2204.13033v2` (`AAM-2022-HCIndex_rev.tex`), proved
under standard Lean axioms.

## Main declarations

- Unitary block-partition and filtration equivalences: `unitary_partition_offDiag_zero_iff`,
  `unitary_pow_filtration_iff`.
- Discrete-time staircase form and hypocontractivity index: `IsUQStaircaseForm`,
  `IsUQStaircaseForm.rank_subdiagonal`, `IsUQStaircaseForm.cases`,
  `isUQStaircaseForm_one_of_isContractive`, `counterexample_lem_sfqu_identity`,
  `counterexample_lem_sfqu_indefinite`, `counterexample_lem_sfqu_invariant`, `lem_staircase_uq`,
  `isHypocontractive_and_index_of_isUQStaircaseForm`, `isHypocontractive_iff_of_isUQStaircaseForm`,
  `hypocontractivityIndex_eq_of_isUQStaircaseForm`,
  `isHypocontractive_and_index_of_isUPStaircaseForm`.

## Source correspondence

- `arXiv:2204.13033v2`, `\eqref{matrices:staircase:HU}`, L2535–2537: `IsUQStaircaseForm`,
  `counterexample_lem_sfqu_identity`, `counterexample_lem_sfqu_indefinite`,
  `counterexample_lem_sfqu_invariant`, `lem_staircase_uq`,
  `isHypocontractive_and_index_of_isUQStaircaseForm`, `isHypocontractive_iff_of_isUQStaircaseForm`,
  `hypocontractivityIndex_eq_of_isUQStaircaseForm`,
  `isHypocontractive_and_index_of_isUPStaircaseForm`.

## Formalization Notes

- `\label{lem:SFQU}` (`arXiv:2204.13033v2`): `Q = 1` admits no contractive top-left block `Q₁`
  (`counterexample_lem_sfqu_identity`), indefinite semi-contractive Hermitian `Q` with eigenvalue
  `-1` admits no `diag(Q₁, I)` block form (`counterexample_lem_sfqu_indefinite`), and
  positive-semidefinite non-contractive `Q ≠ 1` with `U`-invariant `ker (1 - Q)` terminates at
  `s = 2` with `n₂ > 0` rather than `s ≥ 3` (`counterexample_lem_sfqu_invariant`,
  `lem_staircase_uq`).
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2204_13033

open Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace ComplexOrder MatrixOrder

/-! ### 1. Unitary Block-Partition and Power-Filtration Equivalences -/

section UnitaryBlockEquivalences

private lemma toBlocks₂₁_eq_zero_of_toBlocks₁₂_eq_zero_of_mem_unitaryGroup {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {W : Matrix (α ⊕ β) (α ⊕ β) ℂ} (hW : W ∈ unitaryGroup (α ⊕ β) ℂ)
    (h12 : W.toBlocks₁₂ = 0) : W.toBlocks₂₁ = 0 := by
  have hmul : Wᴴ * W = fromBlocks 1 0 0 1 := by
    rw [fromBlocks_one, ← star_eq_conjTranspose]; exact mem_unitaryGroup_iff'.mp hW
  rw [← W.fromBlocks_toBlocks, h12, fromBlocks_conjTranspose, conjTranspose_zero,
    fromBlocks_multiply] at hmul
  have h22 : W.toBlocks₂₂ᴴ * W.toBlocks₂₂ = 1 := by
    ext i j; simpa using congrFun (congrFun hmul (Sum.inr i)) (Sum.inr j)
  have hD : W.toBlocks₂₂ * W.toBlocks₂₂ᴴ = 1 := mul_eq_one_comm.mp h22
  have h12' : W.toBlocks₂₁ᴴ * W.toBlocks₂₂ = 0 := by
    ext i j; simpa using congrFun (congrFun hmul (Sum.inl i)) (Sum.inr j)
  exact conjTranspose_eq_zero.mp <| by
    calc W.toBlocks₂₁ᴴ = W.toBlocks₂₁ᴴ * (W.toBlocks₂₂ * W.toBlocks₂₂ᴴ) := by
          rw [hD, Matrix.mul_one]
      _ = (W.toBlocks₂₁ᴴ * W.toBlocks₂₂) * W.toBlocks₂₂ᴴ := (Matrix.mul_assoc _ _ _).symm
      _ = 0 := by rw [h12', Matrix.zero_mul]

private lemma toBlocks₁₂_eq_zero_iff_toBlocks₂₁_eq_zero_of_mem_unitaryGroup {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {U : Matrix (α ⊕ β) (α ⊕ β) ℂ} (hU : U ∈ unitaryGroup (α ⊕ β) ℂ) :
    U.toBlocks₁₂ = 0 ↔ U.toBlocks₂₁ = 0 := by
  refine ⟨toBlocks₂₁_eq_zero_of_toBlocks₁₂_eq_zero_of_mem_unitaryGroup hU, fun h21 ↦ ?_⟩
  have hstar : Uᴴ ∈ unitaryGroup (α ⊕ β) ℂ := by
    rw [← star_eq_conjTranspose]; exact Unitary.star_mem hU
  have h12_star : (Uᴴ).toBlocks₁₂ = 0 := by
    ext i j
    have hij : U (Sum.inr j) (Sum.inl i) = 0 := congrFun (congrFun h21 j) i
    simp [toBlocks₁₂, conjTranspose_apply, hij]
  have h21_star := toBlocks₂₁_eq_zero_of_toBlocks₁₂_eq_zero_of_mem_unitaryGroup hstar h12_star
  ext i j
  simpa [toBlocks₁₂, toBlocks₂₁, conjTranspose_apply] using congrFun (congrFun h21_star j) i

/-- For a unitary matrix `M` conjugated by unitary `V` under a block partition `e`, the off-diagonal
blocks from `P` to `¬ P` vanish if and only if the off-diagonal blocks from `¬ P` to `P` vanish. -/
theorem unitary_partition_offDiag_zero_iff {s : ℕ} {blk : Fin s → ℕ} {n : Type*}
    [Fintype n] [DecidableEq n] (e : (Σ k : Fin s, Fin (blk k)) ≃ n)
    {V M : Matrix n n ℂ} (hV : V ∈ unitaryGroup n ℂ) (hM : M ∈ unitaryGroup n ℂ)
    (P : Fin s → Prop) :
    (∀ i j : Fin s, P i → ¬ P j → staircaseBlock e V M i j = 0) ↔
      (∀ i j : Fin s, ¬ P i → P j → staircaseBlock e V M i j = 0) := by
  classical
  let α := Σ k : {k : Fin s // P k}, Fin (blk k.1)
  let β := Σ k : {k : Fin s // ¬ P k}, Fin (blk k.1)
  let e_split : α ⊕ β ≃ (Σ k : Fin s, Fin (blk k)) :=
    { toFun | Sum.inl ⟨⟨k, _⟩, r⟩ => ⟨k, r⟩ | Sum.inr ⟨⟨k, _⟩, r⟩ => ⟨k, r⟩
      invFun := fun ⟨k, r⟩ ↦ if hk : P k then Sum.inl ⟨⟨k, hk⟩, r⟩ else Sum.inr ⟨⟨k, hk⟩, r⟩
      left_inv | Sum.inl ⟨⟨k, hk⟩, _⟩ => by simp [hk] | Sum.inr ⟨⟨k, hk⟩, _⟩ => by simp [hk]
      right_inv := fun ⟨k, _⟩ ↦ by by_cases hk : P k <;> simp [hk] }
  have hVstar : Vᴴ ∈ unitaryGroup n ℂ := by rw [← star_eq_conjTranspose]; exact Unitary.star_mem hV
  let W : Matrix (α ⊕ β) (α ⊕ β) ℂ := (V * M * Vᴴ).submatrix (e_split.trans e) (e_split.trans e)
  have hW : W ∈ unitaryGroup (α ⊕ β) ℂ := submatrix_equiv_mem_unitaryGroup (e_split.trans e)
    (Submonoid.mul_mem _ (Submonoid.mul_mem _ hV hM) hVstar)
  have h12 : W.toBlocks₁₂ = 0 ↔ ∀ i j : Fin s, P i → ¬ P j → staircaseBlock e V M i j = 0 :=
    ⟨fun h i j hi hj ↦ Matrix.ext fun r c ↦ congrFun (congrFun h ⟨⟨i, hi⟩, r⟩) ⟨⟨j, hj⟩, c⟩,
     fun h ↦ Matrix.ext fun ⟨⟨i, hi⟩, r⟩ ⟨⟨j, hj⟩, c⟩ ↦ congrFun (congrFun (h i j hi hj) r) c⟩
  have h21 : W.toBlocks₂₁ = 0 ↔ ∀ i j : Fin s, ¬ P i → P j → staircaseBlock e V M i j = 0 :=
    ⟨fun h i j hi hj ↦ Matrix.ext fun r c ↦ congrFun (congrFun h ⟨⟨i, hi⟩, r⟩) ⟨⟨j, hj⟩, c⟩,
     fun h ↦ Matrix.ext fun ⟨⟨i, hi⟩, r⟩ ⟨⟨j, hj⟩, c⟩ ↦ congrFun (congrFun (h i j hi hj) r) c⟩
  rw [← h12, ← h21]
  exact toBlocks₁₂_eq_zero_iff_toBlocks₂₁_eq_zero_of_mem_unitaryGroup hW

/-- For a unitary matrix `U`, triviality of the finite-horizon `D`-kernel filtration along `U ^ j`
is equivalent to triviality along `(Uᴴ) ^ i`. -/
theorem unitary_pow_filtration_iff {n : Type*} [Fintype n] [DecidableEq n]
    {U D : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) (m : ℕ) :
    (∀ v : n → ℂ, (∀ j ≤ m, D *ᵥ ((U ^ j) *ᵥ v) = 0) → v = 0) ↔
      (∀ z : n → ℂ, (∀ i ≤ m, D *ᵥ (((Uᴴ) ^ i) *ᵥ z) = 0) → z = 0) := by
  have hUUH : U * Uᴴ = 1 := by rw [← star_eq_conjTranspose]; exact mem_unitaryGroup_iff.mp hU
  have hUHU : Uᴴ * U = 1 := by rw [← star_eq_conjTranspose]; exact mem_unitaryGroup_iff'.mp hU
  have hpow_mul (a b : ℕ) : U ^ a * (Uᴴ) ^ (a + b) = (Uᴴ) ^ b := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [Nat.succ_add, pow_succ U a, pow_succ' (Uᴴ) (a + b), Matrix.mul_assoc,
        ← Matrix.mul_assoc U, hUUH, Matrix.one_mul, ih]
  have hpow_mul' (a b : ℕ) : (Uᴴ) ^ a * U ^ (a + b) = U ^ b := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [Nat.succ_add, pow_succ (Uᴴ) a, pow_succ' U (a + b), Matrix.mul_assoc,
        ← Matrix.mul_assoc (Uᴴ), hUHU, Matrix.one_mul, ih]
  refine ⟨fun h z hz ↦ ?_, fun h v hv ↦ ?_⟩
  · have hv0 : (Uᴴ) ^ m *ᵥ z = 0 := h ((Uᴴ) ^ m *ᵥ z) fun j hj ↦ by
      have hstep : U ^ j *ᵥ ((Uᴴ) ^ m *ᵥ z) = (Uᴴ) ^ (m - j) *ᵥ z := by
        rw [mulVec_mulVec]; conv_lhs => rw [← Nat.add_sub_of_le hj]
        rw [hpow_mul]
      rw [hstep]; exact hz (m - j) (Nat.sub_le m j)
    exact mulVec_injective_of_isUnit ((isUnit_iff_exists_inv.mpr ⟨U, hUHU⟩).pow m)
      (by rw [hv0, mulVec_zero])
  · have hz0 : U ^ m *ᵥ v = 0 := h (U ^ m *ᵥ v) fun i hi ↦ by
      have hstep : (Uᴴ) ^ i *ᵥ (U ^ m *ᵥ v) = U ^ (m - i) *ᵥ v := by
        rw [mulVec_mulVec]; conv_lhs => rw [← Nat.add_sub_of_le hi]
        rw [hpow_mul']
      rw [hstep]; exact hv (m - i) (Nat.sub_le m i)
    exact mulVec_injective_of_isUnit ((isUnit_iff_exists_inv.mpr ⟨Uᴴ, hUUH⟩).pow m)
      (by rw [hz0, mulVec_zero])

end UnitaryBlockEquivalences

/-! ### 2. Discrete-Time Staircase Form and Hypocontractivity Index -/

section DiscreteTimeStaircase

/-- Block upper-Hessenberg staircase form for a unitary matrix `U` and a Hermitian semi-contractive
matrix `Q` under unitary congruence by `V` with block sizes `blk : Fin s → ℕ` (`2 ≤ s`) and index
partition `e : (Σ k : Fin s, Fin (blk k)) ≃ n`. -/
def IsUQStaircaseForm {s : ℕ} (hs : 2 ≤ s) (blk : Fin s → ℕ) {n : Type*} [Fintype n]
    (e : (Σ k : Fin s, Fin (blk k)) ≃ n) (V U Q : Matrix n n ℂ) : Prop :=
  (∀ i j : Fin s, i ≤ j → j.1 + 1 < s → blk j ≤ blk i) ∧
  (∀ i : Fin s, i.1 + 1 < s → 0 < blk i) ∧
  (staircaseBlock e V Q ⟨0, by omega⟩ ⟨0, by omega⟩).IsHermitian ∧
  IsContractive (staircaseBlock e V Q ⟨0, by omega⟩ ⟨0, by omega⟩) ∧
  (∀ i : Fin s, 0 < i.1 → staircaseBlock e V Q i i = 1) ∧
  (∀ i j : Fin s, i ≠ j → staircaseBlock e V Q i j = 0) ∧
  (∀ i j : Fin s, j.1 + 1 < i.1 → staircaseBlock e V U i j = 0) ∧
  (∀ i : Fin s, i.1 + 1 < s → staircaseBlock e V U i ⟨s - 1, by omega⟩ = 0 ∧
    staircaseBlock e V U ⟨s - 1, by omega⟩ i = 0) ∧
  (∀ (k : ℕ) (_hk : k + 2 < s) (h_le : blk ⟨k + 1, by omega⟩ ≤ blk ⟨k, by omega⟩),
    IsUnit ((staircaseBlock e V U ⟨k + 1, by omega⟩ ⟨k, by omega⟩).submatrix id (Fin.castLE h_le)) ∧
    ∀ (r : Fin (blk ⟨k + 1, by omega⟩)) (c : Fin (blk ⟨k, by omega⟩)), blk ⟨k + 1, by omega⟩ ≤ c.1 →
      staircaseBlock e V U ⟨k + 1, by omega⟩ ⟨k, by omega⟩ r c = 0) ∧
  (∀ (_hs3 : 3 ≤ s) (h_le : blk ⟨s - 2, by omega⟩ ≤ blk ⟨s - 3, by omega⟩),
    ∃ d : Fin (blk ⟨s - 2, by omega⟩) → ℝ, (∀ r, 0 < d r) ∧
      (staircaseBlock e V U ⟨s - 2, by omega⟩ ⟨s - 3, by omega⟩).submatrix id (Fin.castLE h_le) =
        diagonal (fun r ↦ (d r : ℂ)))

theorem isUQStaircaseForm_def {s : ℕ} (hs : 2 ≤ s) (blk : Fin s → ℕ) {n : Type*} [Fintype n]
    (e : (Σ k : Fin s, Fin (blk k)) ≃ n) (V U Q : Matrix n n ℂ) :
    IsUQStaircaseForm hs blk e V U Q =
      ((∀ i j : Fin s, i ≤ j → j.1 + 1 < s → blk j ≤ blk i) ∧
      (∀ i : Fin s, i.1 + 1 < s → 0 < blk i) ∧
      (staircaseBlock e V Q ⟨0, by omega⟩ ⟨0, by omega⟩).IsHermitian ∧
      IsContractive (staircaseBlock e V Q ⟨0, by omega⟩ ⟨0, by omega⟩) ∧
      (∀ i : Fin s, 0 < i.1 → staircaseBlock e V Q i i = 1) ∧
      (∀ i j : Fin s, i ≠ j → staircaseBlock e V Q i j = 0) ∧
      (∀ i j : Fin s, j.1 + 1 < i.1 → staircaseBlock e V U i j = 0) ∧
      (∀ i : Fin s, i.1 + 1 < s → staircaseBlock e V U i ⟨s - 1, by omega⟩ = 0 ∧
        staircaseBlock e V U ⟨s - 1, by omega⟩ i = 0) ∧
      (∀ (k : ℕ) (_hk : k + 2 < s) (h_le : blk ⟨k + 1, by omega⟩ ≤ blk ⟨k, by omega⟩),
        IsUnit ((staircaseBlock e V U ⟨k + 1, by omega⟩ ⟨k, by omega⟩).submatrix
          id (Fin.castLE h_le)) ∧
        ∀ (r : Fin (blk ⟨k + 1, by omega⟩)) (c : Fin (blk ⟨k, by omega⟩)),
          blk ⟨k + 1, by omega⟩ ≤ c.1 →
            staircaseBlock e V U ⟨k + 1, by omega⟩ ⟨k, by omega⟩ r c = 0) ∧
      (∀ (_hs3 : 3 ≤ s) (h_le : blk ⟨s - 2, by omega⟩ ≤ blk ⟨s - 3, by omega⟩),
        ∃ d : Fin (blk ⟨s - 2, by omega⟩) → ℝ, (∀ r, 0 < d r) ∧
          (staircaseBlock e V U ⟨s - 2, by omega⟩ ⟨s - 3, by omega⟩).submatrix
            id (Fin.castLE h_le) = diagonal (fun r ↦ (d r : ℂ)))) := rfl

@[simp, grind =] theorem isUQStaircaseForm_iff {s : ℕ} {hs : 2 ≤ s} {blk : Fin s → ℕ}
    {n : Type*} [Fintype n] {e : (Σ k : Fin s, Fin (blk k)) ≃ n} {V U Q : Matrix n n ℂ} :
    IsUQStaircaseForm hs blk e V U Q ↔
      (∀ i j : Fin s, i ≤ j → j.1 + 1 < s → blk j ≤ blk i) ∧
      (∀ i : Fin s, i.1 + 1 < s → 0 < blk i) ∧
      (staircaseBlock e V Q ⟨0, by omega⟩ ⟨0, by omega⟩).IsHermitian ∧
      IsContractive (staircaseBlock e V Q ⟨0, by omega⟩ ⟨0, by omega⟩) ∧
      (∀ i : Fin s, 0 < i.1 → staircaseBlock e V Q i i = 1) ∧
      (∀ i j : Fin s, i ≠ j → staircaseBlock e V Q i j = 0) ∧
      (∀ i j : Fin s, j.1 + 1 < i.1 → staircaseBlock e V U i j = 0) ∧
      (∀ i : Fin s, i.1 + 1 < s → staircaseBlock e V U i ⟨s - 1, by omega⟩ = 0 ∧
        staircaseBlock e V U ⟨s - 1, by omega⟩ i = 0) ∧
      (∀ (k : ℕ) (_hk : k + 2 < s) (h_le : blk ⟨k + 1, by omega⟩ ≤ blk ⟨k, by omega⟩),
        IsUnit ((staircaseBlock e V U ⟨k + 1, by omega⟩ ⟨k, by omega⟩).submatrix
          id (Fin.castLE h_le)) ∧
        ∀ (r : Fin (blk ⟨k + 1, by omega⟩)) (c : Fin (blk ⟨k, by omega⟩)),
          blk ⟨k + 1, by omega⟩ ≤ c.1 →
            staircaseBlock e V U ⟨k + 1, by omega⟩ ⟨k, by omega⟩ r c = 0) ∧
      (∀ (_hs3 : 3 ≤ s) (h_le : blk ⟨s - 2, by omega⟩ ≤ blk ⟨s - 3, by omega⟩),
        ∃ d : Fin (blk ⟨s - 2, by omega⟩) → ℝ, (∀ r, 0 < d r) ∧
          (staircaseBlock e V U ⟨s - 2, by omega⟩ ⟨s - 3, by omega⟩).submatrix
            id (Fin.castLE h_le) = diagonal (fun r ↦ (d r : ℂ))) := Iff.rfl

/-- Every active subdiagonal block `U_{k+1, k}` (`k + 2 < s`) in a `(U, Q)` staircase form has full
row rank `blk ⟨k + 1, _⟩`. -/
theorem IsUQStaircaseForm.rank_subdiagonal {s : ℕ} {hs : 2 ≤ s} {blk : Fin s → ℕ}
    {n : Type*} [Fintype n] {e : (Σ k : Fin s, Fin (blk k)) ≃ n} {V U Q : Matrix n n ℂ}
    (hSF : IsUQStaircaseForm hs blk e V U Q) {k : ℕ} (hk : k + 2 < s) :
    (staircaseBlock e V U ⟨k + 1, by omega⟩ ⟨k, by omega⟩).rank = blk ⟨k + 1, by omega⟩ := by
  have h_le := hSF.1 ⟨k, by omega⟩ ⟨k + 1, by omega⟩
    (by rw [Fin.le_iff_val_le_val]; dsimp; omega) (by dsimp; omega)
  exact rank_eq_of_isUnit_left_subblock h_le (hSF.2.2.2.2.2.2.2.2.1 k hk h_le).1

private lemma staircaseBlock_one_sub {s : ℕ} {blk : Fin s → ℕ} {n : Type*}
    [Fintype n] [DecidableEq n] (e : (Σ k : Fin s, Fin (blk k)) ≃ n)
    {V Q : Matrix n n ℂ} (hV : V ∈ unitaryGroup n ℂ) (i j : Fin s) :
    staircaseBlock e V (1 - Q) i j =
      (if h : i = j then h ▸ (1 : Matrix (Fin (blk i)) (Fin (blk i)) ℂ) else 0) -
        staircaseBlock e V Q i j := by
  have hVVH : V * Vᴴ = 1 := by rw [← star_eq_conjTranspose]; exact mem_unitaryGroup_iff.mp hV
  have h1 : V * (1 - Q) * Vᴴ = 1 - V * Q * Vᴴ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hVVH]
  ext r c
  rw [staircaseBlock_apply, h1, Matrix.sub_apply, Matrix.sub_apply, staircaseBlock_apply]
  split_ifs with h
  · subst h; simp [Matrix.one_apply, e.injective.eq_iff]
  · have hne : e ⟨i, r⟩ ≠ e ⟨j, c⟩ := fun heq ↦ h (congrArg Sigma.fst (e.injective heq))
    simp [Matrix.one_apply_ne hne]

private lemma isUnit_one_sub_of_isContractive {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℂ} (hA : IsContractive A) : IsUnit (1 - A) := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv_ne, hv0⟩ := exists_mulVec_eq_zero_iff.mpr hdet
  have hAv : A *ᵥ v = v := by rw [sub_mulVec, one_mulVec, sub_eq_zero] at hv0; exact hv0.symm
  have hlt := hA.isHypocontractive 1
    (mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv_ne, by simpa using hAv⟩)
  simp at hlt

private lemma ker_one_sub_eq_zero_block_of_isUQStaircaseForm {s : ℕ} {hs : 2 ≤ s}
    {blk : Fin s → ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    {e : (Σ k : Fin s, Fin (blk k)) ≃ n} {V U Q : Matrix n n ℂ}
    (hV : V ∈ unitaryGroup n ℂ) (hSF : IsUQStaircaseForm hs blk e V U Q) (w : n → ℂ) :
    (1 - Q) *ᵥ w = 0 ↔ ∀ r : Fin (blk ⟨0, by omega⟩), (V *ᵥ w) (e ⟨⟨0, by omega⟩, r⟩) = 0 := by
  obtain ⟨_, _, _, hQ00_c, hQ_diag, hQ_off, _⟩ := hSF
  have hD00 : IsUnit (staircaseBlock e V (1 - Q) ⟨0, by omega⟩ ⟨0, by omega⟩) := by
    rw [staircaseBlock_one_sub e hV ⟨0, by omega⟩ ⟨0, by omega⟩]; simp only [↓reduceDIte]
    exact isUnit_one_sub_of_isContractive hQ00_c
  refine ker_eq_zero_block_of_isUnit_topLeft (by omega) e hV hD00 (fun i j hj ↦ ?_) w
  rw [staircaseBlock_one_sub e hV i j]; split_ifs with heq
  · subst heq; simp [hQ_diag i (Nat.pos_of_ne_zero hj)]
  · simp [hQ_off i j heq]

private lemma ker_one_sub_sq_eq_zero_block_of_isUQStaircaseForm {s : ℕ} {hs : 2 ≤ s}
    {blk : Fin s → ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    {e : (Σ k : Fin s, Fin (blk k)) ≃ n} {V U Q : Matrix n n ℂ}
    (hV : V ∈ unitaryGroup n ℂ) (hQ : Q.PosSemidef)
    (hSF : IsUQStaircaseForm hs blk e V U Q) (w : n → ℂ) :
    (1 - Q ^ 2) *ᵥ w = 0 ↔ ∀ r : Fin (blk ⟨0, by omega⟩), (V *ᵥ w) (e ⟨⟨0, by omega⟩, r⟩) = 0 := by
  have hfac : 1 - Q ^ 2 = (1 + Q) * (1 - Q) := by
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, sq]; abel
  have hunit : IsUnit (1 + Q) := (PosDef.one.add_posSemidef hQ).isUnit
  rw [hfac, ← mulVec_mulVec]
  exact ⟨fun h ↦ (ker_one_sub_eq_zero_block_of_isUQStaircaseForm hV hSF w).mp
      (mulVec_injective_of_isUnit hunit (by simpa using h)),
    fun h ↦ by rw [(ker_one_sub_eq_zero_block_of_isUQStaircaseForm hV hSF w).mpr h, mulVec_zero]⟩

/-- Sharp three-way structural classification for any `(U, Q)` staircase form of a unitary matrix
`U` and a Hermitian matrix `Q`:
1. If `Q` is contractive, then `s = 2` and `blk 1 = 0`.
2. If `Q` is not contractive and `ker (1 - Q)` is `U`-invariant, then `s = 2` and `0 < blk 1`.
3. If `Q` is not contractive and `ker (1 - Q)` is not `U`-invariant, then `3 ≤ s`. -/
theorem IsUQStaircaseForm.cases {s : ℕ} {hs : 2 ≤ s} {blk : Fin s → ℕ}
    {n : Type*} [Fintype n] [DecidableEq n] {e : (Σ k : Fin s, Fin (blk k)) ≃ n}
    {V U Q : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) (hV : V ∈ unitaryGroup n ℂ)
    (hSF : IsUQStaircaseForm hs blk e V U Q) :
    (IsContractive Q → s = 2 ∧ blk ⟨1, by omega⟩ = 0) ∧
    (¬ IsContractive Q → (∀ x, (1 - Q) *ᵥ x = 0 → (1 - Q) *ᵥ (U *ᵥ x) = 0) →
      s = 2 ∧ 0 < blk ⟨1, by omega⟩) ∧
    (¬ IsContractive Q → (∃ x, (1 - Q) *ᵥ x = 0 ∧ (1 - Q) *ᵥ (U *ᵥ x) ≠ 0) → 3 ≤ s) := by
  have hker := ker_one_sub_eq_zero_block_of_isUQStaircaseForm hV hSF
  have hVHV : Vᴴ * V = 1 := by rw [← star_eq_conjTranspose]; exact mem_unitaryGroup_iff'.mp hV
  refine ⟨fun hQc ↦ ?_, fun hQn hinv ↦ ?_, fun _ ⟨x, hx0, hUx⟩ ↦ ?_⟩
  · have h1Q_unit : IsUnit (1 - Q) := isUnit_one_sub_of_isContractive hQc
    have hzero_pos (k : Fin s) (hk0 : k.1 ≠ 0) : blk k = 0 := Nat.eq_zero_of_not_pos fun hpos ↦ by
      obtain ⟨w, hw_ne, hVw, _⟩ := exists_mulVec_eq_single e hV k ⟨0, hpos⟩
      have hw0 : (1 - Q) *ᵥ w = 0 := (hker w).mpr fun r ↦ by
        have hne : (⟨⟨0, by omega⟩, r⟩ : Σ i, Fin (blk i)) ≠ ⟨k, ⟨0, hpos⟩⟩ := fun heq ↦
          hk0 (congrArg (fun z ↦ z.1.1) heq).symm
        rw [hVw, Pi.single_eq_of_ne (e.injective.ne hne)]
      exact hw_ne (mulVec_injective_of_isUnit h1Q_unit (by rw [hw0, mulVec_zero]))
    have hs2 : s = 2 := by
      by_contra hne2
      have hpos := hSF.2.1 ⟨1, by omega⟩ (by dsimp; omega)
      have hz := hzero_pos ⟨1, by omega⟩ (by dsimp; omega); omega
    exact ⟨hs2, hzero_pos ⟨1, by omega⟩ (by dsimp; omega)⟩
  · have hs2 : s = 2 := by
      by_contra hne2
      have hU_0p : ∀ i j : Fin s, i.1 = 0 → j.1 ≠ 0 → staircaseBlock e V U i j = 0 := by
        intro i j hi0 hj0
        have hi_eq : i = ⟨0, Nat.zero_lt_of_lt hs⟩ := Fin.ext hi0; subst hi_eq; ext r c
        obtain ⟨x, _, hVx, hVXx⟩ := exists_mulVec_eq_single e hV j c
        have hx_ker : (1 - Q) *ᵥ x = 0 := (hker x).mpr fun r' ↦ by
          have hne : (⟨⟨0, by omega⟩, r'⟩ : Σ k, Fin (blk k)) ≠ ⟨j, c⟩ := fun heq ↦
            hj0 (congrArg (fun z ↦ z.1.1) heq).symm
          rw [hVx, Pi.single_eq_of_ne (e.injective.ne hne)]
        have h0 : (V *ᵥ (U *ᵥ x)) (e ⟨⟨0, by omega⟩, r⟩) = 0 := (hker (U *ᵥ x)).mp (hinv x hx_ker) r
        simpa [mulVec_single] using (congrFun (hVXx U ⟨0, by omega⟩) r).symm.trans h0
      have hU10 : staircaseBlock e V U ⟨1, by omega⟩ ⟨0, by omega⟩ = 0 :=
        (unitary_partition_offDiag_zero_iff e hV hU (fun k ↦ k.1 = 0)).mp hU_0p
          ⟨1, by omega⟩ ⟨0, by omega⟩ (by dsimp; omega) rfl
      have hrank := hSF.rank_subdiagonal (k := 0) (by omega)
      have hpos := hSF.2.1 ⟨1, by omega⟩ (by dsimp; omega)
      dsimp at hrank; rw [hU10, rank_zero] at hrank; omega
    refine ⟨hs2, Nat.pos_of_ne_zero fun hblk1_0 ↦ hQn ?_⟩
    rw [isContractive_iff_posDef_one_sub_conjTranspose_mul_self]
    let k0 : Fin s := ⟨0, by omega⟩
    let e0_sig : Fin (blk k0) ≃ (Σ k : Fin s, Fin (blk k)) :=
      { toFun := fun r ↦ ⟨k0, r⟩
        invFun := fun ⟨k, r⟩ ↦ if hk : k = k0 then hk ▸ r else
          have hk1 : k = ⟨1, by omega⟩ := by
            ext; have : k.1 ≠ 0 := fun h0 ↦ hk (Fin.ext h0); dsimp; omega
          have hbk0 : blk k = 0 := (congrArg blk hk1).trans hblk1_0
          absurd r.2 (by omega)
        left_inv := fun _ ↦ by simp
        right_inv := fun ⟨k, r⟩ ↦ by
          by_cases hk : k = k0
          · subst hk; simp
          · have hk1 : k = ⟨1, by omega⟩ := by
              ext; have : k.1 ≠ 0 := fun h0 ↦ hk (Fin.ext h0); dsimp; omega
            have hbk0 : blk k = 0 := (congrArg blk hk1).trans hblk1_0
            exact absurd r.2 (by omega) }
    let e0 : Fin (blk k0) ≃ n := e0_sig.trans e
    have hVQ_sub : (V * Q * Vᴴ).submatrix e0 e0 = staircaseBlock e V Q k0 k0 := by
      rw [staircaseBlock_def]; rfl
    have hpd0 : (1 - (staircaseBlock e V Q k0 k0)ᴴ * staircaseBlock e V Q k0 k0).PosDef :=
      isContractive_iff_posDef_one_sub_conjTranspose_mul_self.mp hSF.2.2.2.1
    have hpd_conj : (V * (1 - Qᴴ * Q) * Vᴴ).PosDef := by
      have hVVH : V * Vᴴ = 1 := by rw [← star_eq_conjTranspose]; exact mem_unitaryGroup_iff.mp hV
      have h1 : V * (1 - Qᴴ * Q) * Vᴴ = 1 - (V * Q * Vᴴ)ᴴ * (V * Q * Vᴴ) := by
        calc V * (1 - Qᴴ * Q) * Vᴴ = V * Vᴴ - V * Qᴴ * (Vᴴ * V) * Q * Vᴴ := by
              rw [hVHV, Matrix.mul_one, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
          _ = 1 - (V * Q * Vᴴ)ᴴ * (V * Q * Vᴴ) := by
              rw [hVVH]; simp only [conjTranspose_mul, conjTranspose_conjTranspose,
                Matrix.mul_assoc]
      have hsub : (V * (1 - Qᴴ * Q) * Vᴴ).submatrix e0 e0 =
          1 - (staircaseBlock e V Q k0 k0)ᴴ * staircaseBlock e V Q k0 k0 := by
        rw [h1, ← hVQ_sub]; ext r c
        rw [submatrix_apply, Matrix.sub_apply, Matrix.sub_apply, conjTranspose_submatrix,
          submatrix_mul_equiv (V * Q * Vᴴ)ᴴ (V * Q * Vᴴ) e0 e0 e0]
        simp [Matrix.one_apply, e0.injective.eq_iff]
      rw [show V * (1 - Qᴴ * Q) * Vᴴ =
          ((V * (1 - Qᴴ * Q) * Vᴴ).submatrix e0 e0).submatrix e0.symm e0.symm by ext i j; simp,
        hsub]
      exact hpd0.submatrix e0.symm.injective
    have hback : 1 - Qᴴ * Q = Vᴴ * (V * (1 - Qᴴ * Q) * Vᴴ) * V := by
      calc 1 - Qᴴ * Q = (Vᴴ * V) * (1 - Qᴴ * Q) * (Vᴴ * V) := by
            rw [hVHV, Matrix.one_mul, Matrix.mul_one]
        _ = Vᴴ * (V * (1 - Qᴴ * Q) * Vᴴ) * V := by simp only [Matrix.mul_assoc]
    rw [hback]
    exact hpd_conj.conjTranspose_mul_mul_same fun x y hxy ↦ by
      have h := congrArg (Vᴴ *ᵥ ·) hxy
      rwa [mulVec_mulVec, mulVec_mulVec, hVHV, one_mulVec, one_mulVec] at h
  · by_contra hlt3; apply hUx; refine (hker (U *ᵥ x)).mpr fun r ↦ ?_
    rw [staircaseBlock_mulVec_eq_sum e hV U x ⟨0, by omega⟩ r, Finset.sum_apply]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    rcases eq_or_ne p.1 0 with hp0 | hp_ne0
    · have hp_eq : p = ⟨0, Nat.zero_lt_of_lt hs⟩ := Fin.ext hp0; subst hp_eq
      have hz : (fun c ↦ (V *ᵥ x) (e ⟨⟨0, by omega⟩, c⟩)) = 0 := funext ((hker x).mp hx0)
      rw [hz, mulVec_zero]; rfl
    · rw [show p = ⟨s - 1, by omega⟩ by ext; dsimp; omega,
        (hSF.2.2.2.2.2.2.2.1 ⟨0, by omega⟩ (by dsimp; omega)).1, zero_mulVec]; rfl

/-- When `Q` is Hermitian, contractive, and `Q ≠ 1`, `V = 1` with `s = 2` and
`blk = ![Fintype.card n, 0]` gives an admissible `(U, Q)` staircase form. -/
theorem isUQStaircaseForm_one_of_isContractive {n : Type*} [Fintype n] [DecidableEq n]
    {U Q : Matrix n n ℂ} (hQ : Q.IsHermitian) (hQc : IsContractive Q) (hQ_ne : Q ≠ 1) :
    ∃ e : (Σ k : Fin 2, Fin (![Fintype.card n, 0] k)) ≃ n,
      IsUQStaircaseForm (le_rfl : 2 ≤ 2) ![Fintype.card n, 0] e 1 U Q := by
  have hcard_pos : 0 < Fintype.card n := Nat.pos_of_ne_zero fun hc ↦ by
    have : IsEmpty n := Fintype.card_eq_zero_iff.mp hc; exact hQ_ne (Subsingleton.elim Q 1)
  let σ : Fin (Fintype.card n) ≃ n := (Fintype.equivFin n).symm
  let e_sig : (Σ k : Fin 2, Fin (![Fintype.card n, 0] k)) ≃ Fin (Fintype.card n) :=
    { toFun | ⟨⟨0, _⟩, r⟩ => r | ⟨⟨1, _⟩, r⟩ => absurd r.2 (Nat.not_lt_zero _)
      invFun := fun r ↦ ⟨0, r⟩
      left_inv | ⟨⟨0, _⟩, _⟩ => rfl | ⟨⟨1, _⟩, r⟩ => absurd r.2 (Nat.not_lt_zero _)
      right_inv := fun _ ↦ rfl }
  have h1Q : (1 : Matrix n n ℂ) * Q * (1 : Matrix n n ℂ)ᴴ = Q := by simp
  refine ⟨e_sig.trans σ, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ _ ↦ by omega, ?_,
    fun _ _ ↦ by omega, fun _ ↦ by omega⟩
  · intro i j _ hj
    rw [show i = 0 by ext; dsimp at hj ⊢; omega, show j = 0 by ext; dsimp at hj ⊢; omega]
  · intro i hi; rw [show i = 0 by ext; dsimp at hi ⊢; omega]; simpa using hcard_pos
  · rw [show (⟨0, by omega⟩ : Fin 2) = 0 from rfl, staircaseBlock_def, h1Q]
    change (Q.submatrix σ σ).IsHermitian; rw [IsHermitian, conjTranspose_submatrix, hQ.eq]
  · rw [show (⟨0, by omega⟩ : Fin 2) = 0 from rfl, staircaseBlock_def, h1Q]
    change IsContractive (Q.submatrix σ σ)
    rw [isContractive_iff_posDef_one_sub_conjTranspose_mul_self]
    have hsub : 1 - (Q.submatrix σ σ)ᴴ * Q.submatrix σ σ = (1 - Qᴴ * Q).submatrix σ σ := by
      ext r c
      rw [Matrix.sub_apply, submatrix_apply, Matrix.sub_apply, conjTranspose_submatrix,
        submatrix_mul_equiv Qᴴ Q σ σ σ]
      simp [Matrix.one_apply, σ.injective.eq_iff]
    rw [hsub]
    exact (isContractive_iff_posDef_one_sub_conjTranspose_mul_self.mp hQc).submatrix σ.injective
  · intro i hi; rw [show i = 1 by ext; omega]; ext r _; exact absurd r.2 (Nat.not_lt_zero _)
  · intro i j hij; fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · ext _ c; exact absurd c.2 (Nat.not_lt_zero _)
    · ext r _; exact absurd r.2 (Nat.not_lt_zero _)
    · exact absurd rfl hij
  · intro _ _; exact ⟨by ext _ c; exact absurd c.2 (Nat.not_lt_zero _),
      by ext r _; exact absurd r.2 (Nat.not_lt_zero _)⟩

/-- Counterexample showing that `Q = 1` admits no staircase form with a contractive top-left block
`Q₁` of positive size `blk 0 > 0`. -/
theorem counterexample_lem_sfqu_identity :
    let U : Matrix (Fin 2) (Fin 2) ℂ := 1
    let Q : Matrix (Fin 2) (Fin 2) ℂ := 1
    U ∈ unitaryGroup (Fin 2) ℂ ∧ Q.PosSemidef ∧ Q ≠ 0 ∧ IsSemiContractive Q ∧
      ¬ ∃ (s : ℕ) (hs : 2 ≤ s) (blk : Fin s → ℕ) (e : (Σ k : Fin s, Fin (blk k)) ≃ Fin 2)
          (V : Matrix (Fin 2) (Fin 2) ℂ),
          V ∈ unitaryGroup (Fin 2) ℂ ∧ 0 < blk ⟨0, by omega⟩ ∧
          IsContractive (staircaseBlock e V Q ⟨0, by omega⟩ ⟨0, by omega⟩) := by
  dsimp only
  have hQ0 : (1 : Matrix (Fin 2) (Fin 2) ℂ) ≠ 0 := fun h0 ↦ by
    have := congrFun (congrFun h0 0) 0; simp at this
  have hQsc : IsSemiContractive (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [isSemiContractive_iff_posSemidef_one_sub_conjTranspose_mul_self]; simp [PosSemidef.zero]
  refine ⟨Submonoid.one_mem _, PosSemidef.one, hQ0, hQsc, ?_⟩
  rintro ⟨s, hs, blk, e, V, hV, hpos, hcontr⟩
  let k0 : Fin s := ⟨0, by omega⟩
  have hVVH : V * Vᴴ = 1 := by rw [← star_eq_conjTranspose]; exact mem_unitaryGroup_iff.mp hV
  have hQ00 : staircaseBlock e V 1 k0 k0 = 1 := by
    ext r c; rw [staircaseBlock_apply, Matrix.mul_one, hVVH]
    simp [Matrix.one_apply, e.injective.eq_iff]
  have hmem : (1 : ℂ) ∈ spectrum ℂ (staircaseBlock e V 1 k0 k0) := by
    rw [hQ00]; exact mem_spectrum_iff_exists_mulVec_eq_smul.mpr
      ⟨Pi.single ⟨0, hpos⟩ 1, fun h ↦ by have := congrFun h ⟨0, hpos⟩; simp at this,
        by rw [one_mulVec, one_smul]⟩
  have hlt := hcontr.isHypocontractive 1 hmem; simp at hlt

/-- Counterexample showing that an indefinite semi-contractive Hermitian matrix `Q ≠ 0, 1` with
eigenvalue `-1` admits no unitary congruence to `diag(Q₁, I)` with contractive `Q₁`. -/
theorem counterexample_lem_sfqu_indefinite :
    let U : Matrix (Fin 2) (Fin 2) ℂ := 1
    let Q : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![(0 : ℂ), -1]
    U ∈ unitaryGroup (Fin 2) ℂ ∧ Q.IsHermitian ∧ Q ≠ 0 ∧ Q ≠ 1 ∧ IsSemiContractive Q ∧
      ¬ ∃ (s : ℕ) (hs : 2 ≤ s) (blk : Fin s → ℕ) (e : (Σ k : Fin s, Fin (blk k)) ≃ Fin 2)
          (V : Matrix (Fin 2) (Fin 2) ℂ),
          V ∈ unitaryGroup (Fin 2) ℂ ∧ IsUQStaircaseForm hs blk e V U Q := by
  dsimp only
  let Q : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![(0 : ℂ), -1]
  have hQh : Q.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Q, conjTranspose_apply]
  have hQ0 : Q ≠ 0 := fun h ↦ by have := congrFun (congrFun h 1) 1; simp [Q] at this
  have hQ1 : Q ≠ 1 := fun h ↦ by have := congrFun (congrFun h 0) 0; simp [Q] at this
  have hQsc : IsSemiContractive Q := by
    rw [isSemiContractive_iff_posSemidef_one_sub_conjTranspose_mul_self,
      show 1 - Qᴴ * Q = diagonal ![(1 : ℂ), 0] by ext i j; fin_cases i <;> fin_cases j <;> simp [Q]]
    exact PosSemidef.diagonal fun i ↦ by fin_cases i <;> simp
  refine ⟨Submonoid.one_mem _, hQh, hQ0, hQ1, hQsc, ?_⟩
  rintro ⟨s, hs, blk, e, V, hV, hSF⟩
  let k0 : Fin s := ⟨0, by omega⟩
  have hVHV : Vᴴ * V = 1 := by rw [← star_eq_conjTranspose]; exact mem_unitaryGroup_iff'.mp hV
  let w : Fin 2 → ℂ := Pi.single 1 1
  have hw_ne : w ≠ 0 := fun h ↦ by have := congrFun h 1; simp [w] at this
  have hQw : Q *ᵥ w = (-1 : ℂ) • w := by ext i; fin_cases i <;> simp [Q, w, mulVec, dotProduct]
  have hV_nonzero (k : Fin s) (hk : 0 < k.1) (r : Fin (blk k)) : (V *ᵥ w) (e ⟨k, r⟩) = 0 := by
    have hrow : (V *ᵥ (Q *ᵥ w)) (e ⟨k, r⟩) = (V *ᵥ w) (e ⟨k, r⟩) := by
      rw [staircaseBlock_mulVec_eq_sum e hV Q w k r, Finset.sum_apply,
        Finset.sum_eq_single k (fun p _ hp_ne ↦ ?_) (by simp)]
      · rw [hSF.2.2.2.2.1 k hk, one_mulVec]
      · rw [hSF.2.2.2.2.2.1 k p hp_ne.symm, zero_mulVec]; rfl
    have hneg : (V *ᵥ (Q *ᵥ w)) (e ⟨k, r⟩) = -((V *ᵥ w) (e ⟨k, r⟩)) := by
      rw [hQw, mulVec_smul]; simp
    exact (mul_eq_zero.mp (by linear_combination hneg - hrow : (2 : ℂ) * _ = 0)).resolve_left
      two_ne_zero
  let u : Fin (blk k0) → ℂ := fun r ↦ (V *ᵥ w) (e ⟨k0, r⟩)
  have hu_ne : u ≠ 0 := fun hu0 ↦ hw_ne <| by
    have hVw0 : V *ᵥ w = 0 := by
      ext idx; obtain ⟨⟨k, r⟩, rfl⟩ := e.surjective idx
      rcases eq_or_ne k.1 0 with hk0 | hk_ne0
      · have hk_eq : k = k0 := Fin.ext hk0; subst hk_eq; exact congrFun hu0 r
      · exact hV_nonzero k (Nat.pos_of_ne_zero hk_ne0) r
    calc w = (Vᴴ * V) *ᵥ w := by rw [hVHV, one_mulVec]
      _ = Vᴴ *ᵥ (V *ᵥ w) := (mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hVw0, mulVec_zero]
  have hQ00_u : staircaseBlock e V Q k0 k0 *ᵥ u = (-1 : ℂ) • u := by
    ext r
    have h1 : (V *ᵥ (Q *ᵥ w)) (e ⟨k0, r⟩) = -u r := by rw [hQw, mulVec_smul]; simp [u]
    have h2 : (V *ᵥ (Q *ᵥ w)) (e ⟨k0, r⟩) = (staircaseBlock e V Q k0 k0 *ᵥ u) r := by
      rw [staircaseBlock_mulVec_eq_sum e hV Q w k0 r, Finset.sum_apply,
        Finset.sum_eq_single k0 (fun p _ hp_ne ↦ ?_) (by simp)]
      rw [hSF.2.2.2.2.2.1 k0 p hp_ne.symm, zero_mulVec]; rfl
    simpa using h2.symm.trans h1
  have hlt := hSF.2.2.2.1.isHypocontractive (-1)
    (mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨u, hu_ne, hQ00_u⟩)
  simp at hlt

/-- Counterexample showing that for positive-semidefinite non-contractive `Q ≠ 1` with `U`-invariant
`ker (1 - Q)`, no `s ≥ 3` staircase form with full-row-rank `U_{1, 0}` exists. -/
theorem counterexample_lem_sfqu_invariant :
    let U : Matrix (Fin 2) (Fin 2) ℂ := 1
    let Q : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![(0 : ℂ), 1]
    U ∈ unitaryGroup (Fin 2) ℂ ∧ Q.PosSemidef ∧ Q ≠ 0 ∧ Q ≠ 1 ∧ IsSemiContractive Q ∧
      ¬ IsContractive Q ∧
      ¬ ∃ (s : ℕ) (hs : 3 ≤ s) (blk : Fin s → ℕ) (e : (Σ k : Fin s, Fin (blk k)) ≃ Fin 2)
          (V : Matrix (Fin 2) (Fin 2) ℂ),
          V ∈ unitaryGroup (Fin 2) ℂ ∧ IsUQStaircaseForm (by omega : 2 ≤ s) blk e V U Q := by
  dsimp only
  let U : Matrix (Fin 2) (Fin 2) ℂ := 1
  let Q : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![(0 : ℂ), 1]
  have hQpsd : Q.PosSemidef := PosSemidef.diagonal fun i ↦ by fin_cases i <;> simp
  have hQ0 : Q ≠ 0 := fun h ↦ by have := congrFun (congrFun h 1) 1; simp [Q] at this
  have hQ1 : Q ≠ 1 := fun h ↦ by have := congrFun (congrFun h 0) 0; simp [Q] at this
  have hQsc : IsSemiContractive Q := by
    rw [isSemiContractive_iff_posSemidef_one_sub_conjTranspose_mul_self,
      show 1 - Qᴴ * Q = diagonal ![(1 : ℂ), 0] by ext i j; fin_cases i <;> fin_cases j <;> simp [Q]]
    exact PosSemidef.diagonal fun i ↦ by fin_cases i <;> simp
  have hQnc : ¬ IsContractive Q := fun hc ↦ by
    have hlt := hc.isHypocontractive 1 (mem_spectrum_iff_exists_mulVec_eq_smul.mpr
      ⟨Pi.single 1 1, fun h ↦ by have := congrFun h 1; simp at this,
        by ext i; fin_cases i <;> simp [Q, mulVec, dotProduct]⟩)
    simp at hlt
  refine ⟨Submonoid.one_mem _, hQpsd, hQ0, hQ1, hQsc, hQnc, ?_⟩
  rintro ⟨s, hs, blk, e, V, hV, hSF⟩
  have hs2 := (hSF.cases (Submonoid.one_mem _) hV).2.1 hQnc (fun x hx ↦ by simpa [U] using hx)
  omega

/-- Sharp discrete-time staircase form for a unitary matrix `U` and a positive-semidefinite
semi-contractive matrix `Q ≠ 1`, with three-way classification distinguishing contractive `Q`,
non-contractive `Q` with `U`-invariant `ker (1 - Q)`, and non-contractive `Q` with non-`U`-invariant
`ker (1 - Q)`. -/
theorem lem_staircase_uq {n : Type*} [Fintype n] [DecidableEq n]
    {U Q : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) (hQ : Q.PosSemidef)
    (hQ_sc : IsSemiContractive Q) (hQ_ne_one : Q ≠ 1) :
    ∃ (s : ℕ) (hs : 2 ≤ s) (blk : Fin s → ℕ)
      (e : (Σ k : Fin s, Fin (blk k)) ≃ n) (V : Matrix n n ℂ),
      V ∈ unitaryGroup n ℂ ∧ IsUQStaircaseForm hs blk e V U Q ∧
      (IsContractive Q → s = 2 ∧ blk ⟨1, by omega⟩ = 0 ∧ V = 1) ∧
      (¬ IsContractive Q → (∀ x, (1 - Q) *ᵥ x = 0 → (1 - Q) *ᵥ (U *ᵥ x) = 0) →
        s = 2 ∧ 0 < blk ⟨1, by omega⟩) ∧
      (¬ IsContractive Q → (∃ x, (1 - Q) *ᵥ x = 0 ∧ (1 - Q) *ᵥ (U *ᵥ x) ≠ 0) → 3 ≤ s) := by
  by_cases hQc : IsContractive Q
  · obtain ⟨e, hSF⟩ := isUQStaircaseForm_one_of_isContractive (U := U) hQ.isHermitian hQc hQ_ne_one
    have hV1 : (1 : Matrix n n ℂ) ∈ unitaryGroup n ℂ := Submonoid.one_mem _
    obtain ⟨hc1, hc2, hc3⟩ := hSF.cases hU hV1
    exact ⟨2, le_rfl, ![Fintype.card n, 0], e, 1, hV1, hSF,
      fun h ↦ ⟨(hc1 h).1, (hc1 h).2, rfl⟩, hc2, hc3⟩
  · obtain ⟨q, p, e₀, V₀, d₀, hq, hV₀, hd₀, hQ_split⟩ :=
      exists_hermitian_eigensplit hQ.isHermitian 1 (by simpa using hQ_ne_one)
    obtain ⟨s, hs, blk, e, V, hV, hmono, hpos, _, h00_herm, h00_contr, hQ_diag, hQ_neq,
      hU_lower, hU_bot, hU_sub, hU_diag⟩ :=
        exists_assembled_staircase (M := U) hq e₀ hV₀ 1 hQ_split
    have hspec_Icc : spectrum ℝ Q ⊆ Set.Icc 0 1 :=
      (isSemiContractive_iff_spectrum_real_polar_subset_Icc hQ (Submonoid.one_mem _)
        (Matrix.one_mul Q).symm).mp hQ_sc
    have hN₀_herm : (diagonal fun i : Fin q ↦ (d₀ i : ℂ)).IsHermitian := by
      ext i j; by_cases hij : i = j
      · subst hij; simp [conjTranspose_apply]
      · simp [hij, Ne.symm hij, conjTranspose_apply]
    have hN₀_contr : IsContractive (diagonal fun i : Fin q ↦ (d₀ i : ℂ)) := by
      rw [isContractive_iff_posDef_one_sub_conjTranspose_mul_self]
      have hdiag : 1 - (diagonal fun i : Fin q ↦ (d₀ i : ℂ))ᴴ *
          diagonal (fun i : Fin q ↦ (d₀ i : ℂ)) =
          diagonal (fun i : Fin q ↦ ((1 - d₀ i ^ 2 : ℝ) : ℂ)) := by
        ext i j; by_cases hij : i = j <;> simp [hij, diagonal_mul_diagonal, sq]
      rw [hdiag]; refine PosDef.diagonal fun i ↦ ?_
      have hmem : d₀ i ∈ Set.Icc (0 : ℝ) 1 :=
        hspec_Icc (hQ.isHermitian.spectrum_real_eq_range_eigenvalues ▸ (hd₀ i).1)
      have hlt1 : d₀ i < 1 := lt_of_le_of_ne hmem.2 (hd₀ i).2
      exact_mod_cast (by nlinarith [hmem.1] : 0 < 1 - d₀ i ^ 2)
    have hU_top : ∀ i : Fin s, i.1 + 1 < s → staircaseBlock e V U i ⟨s - 1, by omega⟩ = 0 := by
      have hbot_all : ∀ i j : Fin s, ¬ (i.1 + 1 < s) → j.1 + 1 < s → staircaseBlock e V U i j = 0 :=
        fun i j hi hj ↦ by rw [show i = ⟨s - 1, by omega⟩ by ext; dsimp; omega]; exact hU_bot j hj
      intro i hi
      exact (unitary_partition_offDiag_zero_iff e hV hU (fun k : Fin s ↦ k.1 + 1 < s)).mpr
        hbot_all i ⟨s - 1, by omega⟩ hi (by dsimp; omega)
    have hSF : IsUQStaircaseForm hs blk e V U Q :=
      ⟨hmono, hpos, h00_herm hN₀_herm, h00_contr hN₀_contr,
        fun i hi ↦ by simpa using hQ_diag i hi, hQ_neq, hU_lower,
        fun i hi ↦ ⟨hU_top i hi, hU_bot i hi⟩, hU_sub, hU_diag⟩
    obtain ⟨_, hc2, hc3⟩ := hSF.cases hU hV
    exact ⟨s, hs, blk, e, V, hV, hSF, fun hc ↦ absurd hc hQc, hc2, hc3⟩

private lemma uq_filtration_of_isUQStaircaseForm {s : ℕ} {hs : 2 ≤ s} {blk : Fin s → ℕ}
    {n : Type*} [Fintype n] [DecidableEq n] {e : (Σ k : Fin s, Fin (blk k)) ≃ n}
    {V U Q : Matrix n n ℂ} (hV : V ∈ unitaryGroup n ℂ) (hQ : Q.PosSemidef)
    (hSF : IsUQStaircaseForm hs blk e V U Q) :
    (0 < blk ⟨s - 1, by omega⟩ →
      ∃ v : n → ℂ, v ≠ 0 ∧ ∀ j : ℕ, (1 - Q ^ 2) *ᵥ (((Uᴴ) ^ j) *ᵥ v) = 0) ∧
    (blk ⟨s - 1, by omega⟩ = 0 →
      ∀ v : n → ℂ, (∀ j ≤ s - 2, (1 - Q ^ 2) *ᵥ (((Uᴴ) ^ j) *ᵥ v) = 0) → v = 0) ∧
    (3 ≤ s → ∃ v : n → ℂ, v ≠ 0 ∧ ∀ j ≤ s - 3, (1 - Q ^ 2) *ᵥ (((Uᴴ) ^ j) *ᵥ v) = 0) := by
  have hXH_hess (i p : Fin s) (hip : i.1 + 1 < p.1) : staircaseBlock e V Uᴴ i p = 0 := by
    rw [← conjTranspose_staircaseBlock, hSF.2.2.2.2.2.2.1 p i hip, conjTranspose_zero]
  have hXH_tail (i : Fin s) (hi : i.1 + 1 < s) :
      staircaseBlock e V Uᴴ i ⟨s - 1, by omega⟩ = 0 := by
    rw [← conjTranspose_staircaseBlock, (hSF.2.2.2.2.2.2.2.1 i hi).2, conjTranspose_zero]
  have hXH_inj : ∀ (k : ℕ) (_hk : k + 2 < s) (u : Fin (blk ⟨k + 1, by omega⟩) → ℂ),
      staircaseBlock e V Uᴴ ⟨k, by omega⟩ ⟨k + 1, by omega⟩ *ᵥ u = 0 → u = 0 := by
    intro k hk u hu
    have h_le := hSF.1 ⟨k, by omega⟩ ⟨k + 1, by omega⟩
      (by rw [Fin.le_iff_val_le_val]; dsimp; omega) (by dsimp; omega)
    rw [← conjTranspose_staircaseBlock] at hu
    exact conjTranspose_mulVec_injective_of_isUnit_left_subblock h_le
      (hSF.2.2.2.2.2.2.2.2.1 k hk h_le).1 u hu
  exact lower_hessenberg_filtration hs e hV
    (ker_one_sub_sq_eq_zero_block_of_isUQStaircaseForm hV hQ hSF) hSF.2.1 hXH_hess hXH_tail hXH_inj

/-- Hypocontractivity and exact hypocontractivity index characterization from any `(U, Q)` staircase
form of a polar decomposition `Ad = U * Q` (`Q = CFC.sqrt (Adᴴ * Ad)`) of a semi-contractive matrix
`Ad`: `Ad` is hypocontractive iff the decoupled tail block size `blk (s - 1)` vanishes, in which
case `hypocontractivityIndex Ad = s - 2`. -/
theorem isHypocontractive_and_index_of_isUQStaircaseForm {s : ℕ} {hs : 2 ≤ s} {blk : Fin s → ℕ}
    {n : Type*} [Fintype n] [DecidableEq n] {e : (Σ k : Fin s, Fin (blk k)) ≃ n}
    {V Ad U Q : Matrix n n ℂ} (hAd : IsSemiContractive Ad) (hU : U ∈ unitaryGroup n ℂ)
    (hQ : Q = CFC.sqrt (Adᴴ * Ad)) (hUQ : Ad = U * Q) (hV : V ∈ unitaryGroup n ℂ)
    (hSF : IsUQStaircaseForm hs blk e V U Q) :
    (IsHypocontractive Ad ↔ blk ⟨s - 1, by omega⟩ = 0) ∧
      (blk ⟨s - 1, by omega⟩ = 0 → hypocontractivityIndex Ad = s - 2) := by
  have hQ_psd : Q.PosSemidef := by
    rw [hQ]; exact Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hD_psd : (1 - Q ^ 2).PosSemidef := by
    have h1 : Adᴴ * Ad = Q ^ 2 := by
      rw [hUQ, conjTranspose_mul, hQ_psd.isHermitian.eq, sq]
      calc (Q * Uᴴ) * (U * Q) = Q * (Uᴴ * U) * Q := by simp only [Matrix.mul_assoc]
        _ = Q * Q := by rw [← star_eq_conjTranspose, mem_unitaryGroup_iff'.mp hU, Matrix.mul_one]
    have h2 := isSemiContractive_iff_posSemidef_one_sub_conjTranspose_mul_self.mp hAd
    rwa [h1] at h2
  obtain ⟨hfilt_pos, hfilt_zero, hfilt_sub⟩ := uq_filtration_of_isUQStaircaseForm hV hQ_psd hSF
  have hgram_iff (m : ℕ) : (hypocontractivityGram Ad m).PosDef ↔
      ∀ z : n → ℂ, (∀ i ≤ m, (1 - Q ^ 2) *ᵥ (((Uᴴ) ^ i) *ᵥ z) = 0) → z = 0 := by
    rw [← posDef_kalmanGramianSum_polar_iff hAd hU hQ_psd hUQ m,
      posDef_kalmanGramianSum_iff_forall_mulVec_eq_zero hD_psd, conjTranspose_conjTranspose,
      unitary_pow_filtration_iff hU m]
  have hHC_iff : IsHypocontractive Ad ↔ ∃ m : ℕ, (hypocontractivityGram Ad m).PosDef :=
    (lem_mdhc_equivalence hAd).1.out 1 3
  have hposDef_s2 (hz : blk ⟨s - 1, by omega⟩ = 0) : (hypocontractivityGram Ad (s - 2)).PosDef :=
    (hgram_iff (s - 2)).mpr (hfilt_zero hz)
  refine ⟨⟨fun hHC ↦ Nat.eq_zero_of_not_pos fun hpos ↦ ?_,
      fun hz ↦ hHC_iff.mpr ⟨s - 2, hposDef_s2 hz⟩⟩, fun hz ↦ ?_⟩
  · obtain ⟨m, hm⟩ := hHC_iff.mp hHC
    obtain ⟨v, hv_ne, hv_ker⟩ := hfilt_pos hpos
    exact hv_ne ((hgram_iff m).mp hm v fun i _ ↦ hv_ker i)
  · rw [hypocontractivityIndex_eq_iff ⟨s - 2, hposDef_s2 hz⟩]
    refine ⟨hposDef_s2 hz, fun j hj hpd ↦ ?_⟩
    obtain ⟨v, hv_ne, hv_ker⟩ := hfilt_sub (by omega)
    exact hv_ne ((hgram_iff j).mp hpd v fun i hi ↦ hv_ker i (by omega))

/-- Equivalence `IsHypocontractive Ad ↔ blk (s - 1) = 0` for any `(U, Q)` staircase form of a polar
decomposition `Ad = U * Q` of a semi-contractive matrix `Ad`. -/
theorem isHypocontractive_iff_of_isUQStaircaseForm {s : ℕ} {hs : 2 ≤ s} {blk : Fin s → ℕ}
    {n : Type*} [Fintype n] [DecidableEq n] {e : (Σ k : Fin s, Fin (blk k)) ≃ n}
    {V Ad U Q : Matrix n n ℂ} (hAd : IsSemiContractive Ad) (hU : U ∈ unitaryGroup n ℂ)
    (hQ : Q = CFC.sqrt (Adᴴ * Ad)) (hUQ : Ad = U * Q) (hV : V ∈ unitaryGroup n ℂ)
    (hSF : IsUQStaircaseForm hs blk e V U Q) :
    IsHypocontractive Ad ↔ blk ⟨s - 1, by omega⟩ = 0 :=
  (isHypocontractive_and_index_of_isUQStaircaseForm hAd hU hQ hUQ hV hSF).1

/-- Exact formula `hypocontractivityIndex Ad = s - 2` when `blk (s - 1) = 0` in any `(U, Q)`
staircase form of a polar decomposition `Ad = U * Q` of a semi-contractive matrix `Ad`. -/
theorem hypocontractivityIndex_eq_of_isUQStaircaseForm {s : ℕ} {hs : 2 ≤ s} {blk : Fin s → ℕ}
    {n : Type*} [Fintype n] [DecidableEq n] {e : (Σ k : Fin s, Fin (blk k)) ≃ n}
    {V Ad U Q : Matrix n n ℂ} (hAd : IsSemiContractive Ad) (hU : U ∈ unitaryGroup n ℂ)
    (hQ : Q = CFC.sqrt (Adᴴ * Ad)) (hUQ : Ad = U * Q) (hV : V ∈ unitaryGroup n ℂ)
    (hSF : IsUQStaircaseForm hs blk e V U Q) (hz : blk ⟨s - 1, by omega⟩ = 0) :
    hypocontractivityIndex Ad = s - 2 :=
  (isHypocontractive_and_index_of_isUQStaircaseForm hAd hU hQ hUQ hV hSF).2 hz

/-- Left polar decomposition counterpart: for any `(U, P)` staircase form of `Ad = P * U`
(`P = CFC.sqrt (Ad * Adᴴ)`) of a semi-contractive matrix `Ad`, `Ad` is hypocontractive iff
`blk (s - 1) = 0`, in which case `hypocontractivityIndex Ad = s - 2`. -/
theorem isHypocontractive_and_index_of_isUPStaircaseForm {s : ℕ} {hs : 2 ≤ s} {blk : Fin s → ℕ}
    {n : Type*} [Fintype n] [DecidableEq n] {e : (Σ k : Fin s, Fin (blk k)) ≃ n}
    {V Ad U P : Matrix n n ℂ} (hAd : IsSemiContractive Ad) (hU : U ∈ unitaryGroup n ℂ)
    (hP : P = CFC.sqrt (Ad * Adᴴ)) (hPU : Ad = P * U) (hV : V ∈ unitaryGroup n ℂ)
    (hSF : IsUQStaircaseForm hs blk e V U P) :
    (IsHypocontractive Ad ↔ blk ⟨s - 1, by omega⟩ = 0) ∧
      (blk ⟨s - 1, by omega⟩ = 0 → hypocontractivityIndex Ad = s - 2) := by
  have hP_psd : P.PosSemidef := by
    rw [hP]; exact Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hAdH : IsSemiContractive Adᴴ := by
    rw [isSemiContractive_iff_l2_opNorm_le_one, ← star_eq_conjTranspose, norm_star]
    exact isSemiContractive_iff_l2_opNorm_le_one.mp hAd
  have hUH : Uᴴ ∈ unitaryGroup n ℂ := by
    rw [← star_eq_conjTranspose]; exact Unitary.star_mem hU
  have hAdH_eq : Adᴴ = Uᴴ * P := by rw [hPU, conjTranspose_mul, hP_psd.isHermitian.eq]
  have hD_psd : (1 - P ^ 2).PosSemidef := by
    have h1 : (Adᴴ)ᴴ * Adᴴ = P ^ 2 := by
      rw [hAdH_eq, conjTranspose_mul, conjTranspose_conjTranspose, hP_psd.isHermitian.eq, sq]
      calc (P * U) * (Uᴴ * P) = P * (U * Uᴴ) * P := by simp only [Matrix.mul_assoc]
        _ = P * P := by rw [← star_eq_conjTranspose, mem_unitaryGroup_iff.mp hU, Matrix.mul_one]
    have h2 := isSemiContractive_iff_posSemidef_one_sub_conjTranspose_mul_self.mp hAdH
    rwa [h1] at h2
  obtain ⟨hfilt_pos, hfilt_zero, hfilt_sub⟩ := uq_filtration_of_isUQStaircaseForm hV hP_psd hSF
  have hgram_iff (m : ℕ) : (hypocontractivityGram Ad m).PosDef ↔
      ∀ z : n → ℂ, (∀ i ≤ m, (1 - P ^ 2) *ᵥ (((Uᴴ) ^ i) *ᵥ z) = 0) → z = 0 := by
    have hstar : (hypocontractivityGram Ad m).PosDef ↔ (hypocontractivityGram Adᴴ m).PosDef := by
      rw [posDef_hypocontractivityGram_iff_isContractive_pow,
        posDef_hypocontractivityGram_iff_isContractive_pow, isContractive_iff_l2_opNorm_lt_one,
        isContractive_iff_l2_opNorm_lt_one, ← conjTranspose_pow, ← star_eq_conjTranspose, norm_star]
    have hkal := posDef_kalmanGramianSum_polar_iff hAdH hUH hP_psd hAdH_eq m
    rw [conjTranspose_conjTranspose] at hkal
    rw [hstar, ← hkal, posDef_kalmanGramianSum_iff_forall_mulVec_eq_zero hD_psd]
  have hHC_iff : IsHypocontractive Ad ↔ ∃ m : ℕ, (hypocontractivityGram Ad m).PosDef :=
    (lem_mdhc_equivalence hAd).1.out 1 3
  have hposDef_s2 (hz : blk ⟨s - 1, by omega⟩ = 0) : (hypocontractivityGram Ad (s - 2)).PosDef :=
    (hgram_iff (s - 2)).mpr (hfilt_zero hz)
  refine ⟨⟨fun hHC ↦ Nat.eq_zero_of_not_pos fun hpos ↦ ?_,
      fun hz ↦ hHC_iff.mpr ⟨s - 2, hposDef_s2 hz⟩⟩, fun hz ↦ ?_⟩
  · obtain ⟨m, hm⟩ := hHC_iff.mp hHC
    obtain ⟨v, hv_ne, hv_ker⟩ := hfilt_pos hpos
    exact hv_ne ((hgram_iff m).mp hm v fun i _ ↦ hv_ker i)
  · rw [hypocontractivityIndex_eq_iff ⟨s - 2, hposDef_s2 hz⟩]
    refine ⟨hposDef_s2 hz, fun j hj hpd ↦ ?_⟩
    obtain ⟨v, hv_ne, hv_ker⟩ := hfilt_sub (by omega)
    exact hv_ne ((hgram_iff j).mp hpd v fun i hi ↦ hv_ker i (by omega))

end DiscreteTimeStaircase

end Papers.arxiv_2204_13033

end
