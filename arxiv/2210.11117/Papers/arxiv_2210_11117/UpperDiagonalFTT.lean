module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Chen, Sebastian Ohlig, "Associated
   Permutations of Complete Non-Ambiguous Trees", arXiv:2210.11117v2,
   https://arxiv.org/abs/2210.11117, DOI: https://doi.org/10.46298/dmtcs.11169. Original paper
   copyright (c) 2022-2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_11117.AttachMaxLeaf

/-!
# Lehmer-Code Bijection and Enumeration of Upper-Diagonal FTTs

This module constructs the explicit recursive Lehmer-code bijection between upper-diagonal
fully-tiered trees of size `n` (`0 < n`) and permutations of `Fin (n - 1)`, and deduces the
`(n - 1)!` enumeration formula.

## Main declarations

- `Papers.arxiv_2210_11117.instUniqueUpperDiagonalFTTOne`: uniqueness of the `1`-vertex
  upper-diagonal FTT.
- `Papers.arxiv_2210_11117.lehmerStepEquiv`: factoradic decomposition step
  `Equiv.Perm (Fin (k + 1)) ≃ Fin (k + 1) × Equiv.Perm (Fin k)`.
- `Papers.arxiv_2210_11117.upperDiagonalFTTSuccEquivPerm`,
  `Papers.arxiv_2210_11117.upperDiagonalFTTEquivPerm`: explicit bijection
  `UpperDiagonalFTT n ≃ Equiv.Perm (Fin (n - 1))` for `0 < n`.
- `Papers.arxiv_2210_11117.card_upperDiagonalFTT`: exact cardinality
  `Fintype.card (UpperDiagonalFTT n) = (n - 1)!` for `0 < n`.

## Source correspondence

- Lehmer-code bijection from upper-diagonal FTTs to `S_{n - 1}` and
  enumeration: Chen and Ohlig, `arXiv:2210.11117v2`, Section 4.1.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2210_11117

open SimpleGraph

public section

/-! ### Explicit Lehmer-code bijection to permutations and cardinality (`thm:permbij`) -/

section PermBijection

/-- The unique upper-diagonal FTT on `1` vertex. -/
instance instUniqueUpperDiagonalFTTOne : Unique (UpperDiagonalFTT 1) where
  default :=
    ⟨⟨⊥, SimpleGraph.IsTree.of_subsingleton, 1, fun _ _ h _ ↦ False.elim h⟩,
      (FullyTieredTree.isUpperDiagonal_def _).mpr ⟨FullyTieredTree.weight_one _, rfl⟩⟩
  uniq T := by
    ext u v
    · rw [Subsingleton.elim u v]
      simp
    · have ht := (T.1.isUpperDiagonal_iff.mp T.2).2
      simp [ht]

/-- Lehmer-code / factoradic step equivalence `Perm (Fin (k + 1)) ≃ Fin (k + 1) × Perm (Fin k)`
matching `Equiv.Perm.decomposeFin'`. -/
noncomputable def lehmerStepEquiv :
    ∀ k : ℕ, Equiv.Perm (Fin (k + 1)) ≃ Fin (k + 1) × Equiv.Perm (Fin k)
  | 0 =>
    { toFun := fun _ ↦ (0, 1)
      invFun := fun _ ↦ 1
      left_inv := fun σ ↦ by ext i; exact Fin.val_eq_of_eq (Subsingleton.elim (α := Fin 1) _ _)
      right_inv := fun ⟨i, σ⟩ ↦ Prod.ext (Subsingleton.elim (α := Fin 1) 0 i)
        (by ext j; exact Fin.elim0 j) }
  | k + 1 => Equiv.Perm.decomposeFin' (n := k)

/-- Explicit Lehmer-code bijection `UpperDiagonalFTT (k + 1) ≃ Equiv.Perm (Fin k)` constructed
recursively by peeling off the maximum-label leaf (`upperDiagonalFTTSuccEquiv`) and mapping the
resulting factoradic sequence `(a_k, …, a_1)` to a permutation via `lehmerStepEquiv`. -/
noncomputable def upperDiagonalFTTSuccEquivPerm :
    ∀ k : ℕ, UpperDiagonalFTT (k + 1) ≃ Equiv.Perm (Fin k)
  | 0 =>
    { toFun := fun _ ↦ 1
      invFun := fun _ ↦ (default : UpperDiagonalFTT 1)
      left_inv := fun T ↦ (Unique.uniq (self := instUniqueUpperDiagonalFTTOne) T).symm
      right_inv := fun σ ↦ by ext j; exact Fin.elim0 j }
  | k + 1 =>
    (upperDiagonalFTTSuccEquiv (k + 1) (Nat.succ_pos k)).trans <|
      (Equiv.prodComm (UpperDiagonalFTT (k + 1)) (Fin (k + 1))).trans <|
        (Equiv.prodCongr (Equiv.refl (Fin (k + 1))) (upperDiagonalFTTSuccEquivPerm k)).trans <|
          (lehmerStepEquiv k).symm

/-- Explicit Lehmer-code bijection between upper-diagonal FTTs of size `n` (`0 < n`) and
permutations of `Fin (n - 1)`. -/
noncomputable def upperDiagonalFTTEquivPerm (n : ℕ) (hn : 0 < n) :
    UpperDiagonalFTT n ≃ Equiv.Perm (Fin (n - 1)) :=
  match n, hn with
  | k + 1, _ => upperDiagonalFTTSuccEquivPerm k

/-- The number of upper-diagonal FTTs of size `n` (`0 < n`) is `(n - 1)!`. -/
theorem card_upperDiagonalFTT (n : ℕ) (hn : 0 < n) :
    Fintype.card (UpperDiagonalFTT n) = (n - 1).factorial := by
  rw [Fintype.card_congr (upperDiagonalFTTEquivPerm n hn), Fintype.card_perm, Fintype.card_fin]

end PermBijection

end

end Papers.arxiv_2210_11117
