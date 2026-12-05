module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolay Kolomeec, Denis Bykov, "On the
   image of an affine subspace under the inverse function within a finite field",
   arXiv:2206.14980 (v1), https://arxiv.org/abs/2206.14980. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_14980.AesField
public import Papers.arxiv_2206_14980.InvariantSubspaces

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Invariant Affine Subspaces of the AES Rijndael S-Box (`arXiv:2206.14980v1`)

This module formalizes the Section 4 analysis (*S-box of AES*, `main.tex:464-485`) of
Nikolay Kolomeec and Denis Bykov, *On the image of an affine subspace under the inverse function
within a finite field* (`arXiv:2206.14980v1`) on canonical `AffineSubspace (ZMod 2) AesField`,
`Set.MapsTo`, and `AffineSubspace.IsFlatOfDim`:

1. **Absence of nontrivial invariant affine subspaces ($2 < |U| < 256$)**:
   verification that $S(b) = x^7 + x^6 + x^5 + x^4 + x^3 + x + 1 = \mathtt{0xFB}$ (`aesSbox_aesB`),
   $t = b^{-1} S(b) = x^7 + x^6 + x^3 = \mathtt{0xC8}$ (`inv_aesB_mul_aesSbox_aesB`), and the
   Frobenius power inequalities $t^2 \neq t$, $t^{2^2} \neq t$, and $t^{2^4} \neq t$,
   establishing $t \in \mathcal{S}(\mathbb{F}_{2^8})$ (`aesT_mem_properSubfieldCompl`) and the
   absence of invariant `U : AffineSubspace (ZMod 2) AesField` with $2 < |U| < 256$
   (`aesSbox_no_nontrivial_invariant_affineSubspace`,
   `aesSbox_no_nontrivial_invariant_affineSubspace_256`).
2. **Absence of fixed points and $0$-dimensional invariant affine subspaces**:
   verification that $S(z) \neq z$ for all $z \in \mathbb{F}_{2^8}$ (`aesSbox_ne_self`), so $S$
   has no invariant `IsFlatOfDim 0` affine subspace
   (`aesSbox_no_dim_zero_invariant_affineSubspace`).
3. **The $1$-dimensional invariant affine subspace $\{\mathtt{0x73}, \mathtt{0x8F}\}$**:
   verification that $S(\mathtt{0x73}) = \mathtt{0x8F}$ and $S(\mathtt{0x8F}) = \mathtt{0x73}$
   (`aesSbox_aes0x73`, `aesSbox_aes0x8F`), showing that
   `aesInvariantPair = affineSpan (ZMod 2) {aes0x73, aes0x8F}` is a $1$-dimensional invariant
   affine subspace (`isFlatOfDim_aesInvariantPair`, `mapsTo_aesSbox_aesInvariantPair`,
   `natCard_aesInvariantPair`), and that every nonempty proper invariant affine
   $\mathbb{F}_2$-subspace of $S$ has dimension $1$ and cardinality $2$
   (`isFlatOfDim_one_of_mapsTo_aesSbox_of_ne_top`,
   `natCard_eq_two_of_mapsTo_aesSbox_of_ne_top`).

## Main declarations

* `Papers.arxiv_2206_14980.aesSb`, `Papers.arxiv_2206_14980.aesT`,
  `Papers.arxiv_2206_14980.aesSbox_aesB`, `Papers.arxiv_2206_14980.inv_aesB_mul_aesSbox_aesB`,
  `Papers.arxiv_2206_14980.aesT_sq`, `Papers.arxiv_2206_14980.aesT_pow_four`,
  `Papers.arxiv_2206_14980.aesT_pow_sixteen`,
  `Papers.arxiv_2206_14980.aesT_mem_properSubfieldCompl`,
  `Papers.arxiv_2206_14980.aesSbox_no_nontrivial_invariant_affineSubspace`: verification of
  $t = b^{-1} S(b) \in \mathcal{S}(\mathbb{F}_{2^8})$ and absence of nontrivial invariant affine
  subspaces ($2 < |U| < 256$).
* `Papers.arxiv_2206_14980.aesSbox_ne_self`,
  `Papers.arxiv_2206_14980.aesSbox_no_dim_zero_invariant_affineSubspace`: absence of fixed points
  and $0$-dimensional invariant affine subspaces.
* `Papers.arxiv_2206_14980.aes0x73`, `Papers.arxiv_2206_14980.aes0x8F`,
  `Papers.arxiv_2206_14980.aesSbox_aes0x73`, `Papers.arxiv_2206_14980.aesSbox_aes0x8F`,
  `Papers.arxiv_2206_14980.aesInvariantPair`,
  `Papers.arxiv_2206_14980.isFlatOfDim_aesInvariantPair`,
  `Papers.arxiv_2206_14980.mapsTo_aesSbox_aesInvariantPair`,
  `Papers.arxiv_2206_14980.isFlatOfDim_one_of_mapsTo_aesSbox_of_ne_top`: the
  $1$-dimensional invariant affine subspace $\{\mathtt{0x73}, \mathtt{0x8F}\}$ and complete
  classification of proper invariant affine subspaces of $S$.

## Source correspondence

* `main.tex` (`arXiv:2206.14980v1`, Section 4, lines 464–485):
  * First bullet — Nontrivial affine subspaces (lines 465–473): `aesSb`, `aesT`, `aesSbox_aesB`,
    `inv_aesB_mul_aesSbox_aesB`, `aesT_sq`, `aesT_sq_ne_aesT`, `aesT_pow_four`,
    `aesT_pow_four_ne_aesT`, `aesT_pow_sixteen`, `aesT_pow_sixteen_ne_aesT`,
    `aesT_mem_properSubfieldCompl`, `aesSbox_no_nontrivial_invariant_affineSubspace`,
    `aesSbox_no_nontrivial_invariant_affineSubspace_256`
  * Second bullet — Fixed points and $0$-dimensional subspaces (line 474): `aesSbox_ne_self`,
    `aesSbox_no_dim_zero_invariant_affineSubspace`
  * Third bullet and conclusion — $1$-dimensional invariant affine subspace
    $\{\mathtt{0x73}, \mathtt{0x8F}\}$ (lines 475–485): `aes0x73`, `aes0x8F`,
    `aes0x73_ne_aes0x8F`, `aes0x73_inv`, `aes0x8F_inv`, `aesSbox_aes0x73`, `aesSbox_aes0x8F`,
    `aesInvariantPair`, `coe_aesInvariantPair`, `isFlatOfDim_aesInvariantPair`,
    `mapsTo_aesSbox_aesInvariantPair`, `natCard_aesInvariantPair`,
    `isFlatOfDim_one_of_mapsTo_aesSbox_of_ne_top`, `natCard_eq_two_of_mapsTo_aesSbox_of_ne_top`

## Formalization Notes

None in this module; see `README.md#formalization-notes` for paper-wide notes.
-/

public section

namespace Papers.arxiv_2206_14980

noncomputable section

private lemma two_eq_zero_aesField : (2 : AesField) = 0 := by
  rw [← Nat.cast_two, ← map_natCast (algebraMap (ZMod 2) AesField), ZMod.natCast_self, map_zero]

private lemma three_eq_one_aesField : (3 : AesField) = 1 := by
  linear_combination two_eq_zero_aesField

private lemma four_eq_zero_aesField : (4 : AesField) = 0 := by
  have h : (4 : AesField) = 2 * 2 := by ring
  rw [h, two_eq_zero_aesField, mul_zero]

private lemma five_eq_one_aesField : (5 : AesField) = 1 := by
  linear_combination 2 * two_eq_zero_aesField

private def eb (k : Fin 8) : Fin 8 → ZMod 2 := fun j ↦ if k = j then 1 else 0

/-! ### 1. Nontrivial Affine Subspaces: $t = b^{-1} S(b) \in \mathcal{S}(\mathbb{F}_{2^8})$ -/

/-- The value $S(b) = x^7 + x^6 + x^5 + x^4 + x^3 + x + 1 = \mathtt{0xFB} \in \mathbb{F}_{2^8}$. -/
def aesSb : AesField :=
  aesX ^ 7 + aesX ^ 6 + aesX ^ 5 + aesX ^ 4 + aesX ^ 3 + aesX + 1

/-- Definitional unfolding of `aesSb`. -/
theorem aesSb_def :
    aesSb = aesX ^ 7 + aesX ^ 6 + aesX ^ 5 + aesX ^ 4 + aesX ^ 3 + aesX + 1 := by rfl

/-- The invariant-subspace test element $t = b^{-1} S(b) = x^7 + x^6 + x^3 = \mathtt{0xC8}$. -/
def aesT : AesField :=
  aesX ^ 7 + aesX ^ 6 + aesX ^ 3

/-- Definitional unfolding of `aesT`. -/
theorem aesT_def : aesT = aesX ^ 7 + aesX ^ 6 + aesX ^ 3 := by rfl

/-- Evaluation of the AES S-box at $b = \mathtt{0x63}$:
$S(b) = x^7 + x^6 + x^5 + x^4 + x^3 + x + 1 = \mathtt{0xFB}$. -/
theorem aesSbox_aesB : aesSbox aesB = aesSb := by
  rw [aesSbox_apply, aesB_inv, map_add, map_add, map_add, map_add,
    aesLinearEquiv_aesX_pow_seven, aesLinearEquiv_aesX_pow_six,
    aesLinearEquiv_aesX_pow_four, aesLinearEquiv_aesX, aesLinearEquiv_one,
    aesB_def, aesSb_def]
  ring_nf
  simp only [three_eq_one_aesField, four_eq_zero_aesField,
    five_eq_one_aesField, mul_zero, mul_one, add_zero]

/-- The product $b^{-1} S(b)$ equals $t = x^7 + x^6 + x^3 = \mathtt{0xC8}$. -/
theorem inv_aesB_mul_aesSbox_aesB : aesB⁻¹ * aesSbox aesB = aesT := by
  rw [aesB_inv, aesSbox_aesB]
  have h : (aesX ^ 7 + aesX ^ 6 + aesX ^ 4 + aesX + 1) * aesSb =
      aesT + (aesX ^ 6 + aesX ^ 3 + aesX + 1) * (aesX ^ 8 + aesX ^ 4 + aesX ^ 3 + aesX + 1) := by
    rw [aesSb_def, aesT_def]
    ring_nf
    simp only [two_eq_zero_aesField, three_eq_one_aesField, five_eq_one_aesField,
      mul_zero, mul_one, add_zero]
  rw [h, aesModPoly_aesX_eq_zero, mul_zero, add_zero]

/-- First Frobenius power of $t$: $t^2 = x^6 + x^5 + x^4 + 1$. -/
theorem aesT_sq :
    aesT ^ 2 = aesX ^ 6 + aesX ^ 5 + aesX ^ 4 + 1 := by
  have h : aesT ^ 2 = (aesX ^ 6 + aesX ^ 5 + aesX ^ 4 + 1) +
      (aesX ^ 6 + aesX ^ 4 + aesX ^ 2 + aesX + 1) *
        (aesX ^ 8 + aesX ^ 4 + aesX ^ 3 + aesX + 1) := by
    rw [aesT_def]
    ring_nf
    simp only [two_eq_zero_aesField, three_eq_one_aesField, four_eq_zero_aesField,
      mul_zero, mul_one, add_zero, zero_add]
  rw [h, aesModPoly_aesX_eq_zero, mul_zero, add_zero]

/-- $t^2 \neq t$ in $\mathbb{F}_{2^8}$. -/
theorem aesT_sq_ne_aesT : aesT ^ 2 ≠ aesT := by
  intro h
  have hcoord := congrFun (congrArg aesCoordEquiv h) 0
  rw [aesT_sq, aesT_def] at hcoord
  simp only [map_add, Pi.add_apply, aesCoordEquiv_aesX_pow_seven, aesCoordEquiv_aesX_pow_six,
    aesCoordEquiv_aesX_pow_five, aesCoordEquiv_aesX_pow_four, aesCoordEquiv_aesX_pow_three,
    aesCoordEquiv_one] at hcoord
  revert hcoord
  decide

/-- Second Frobenius power of $t$: $t^{2^2} = x^7 + x^6 + x^4 + x^3 + x^2 + 1$. -/
theorem aesT_pow_four :
    aesT ^ (2 ^ 2) = aesX ^ 7 + aesX ^ 6 + aesX ^ 4 + aesX ^ 3 + aesX ^ 2 + 1 := by
  have hsq : aesT ^ (2 ^ 2) = (aesT ^ 2) ^ 2 := by ring
  have h : (aesT ^ 2) ^ 2 = (aesX ^ 7 + aesX ^ 6 + aesX ^ 4 + aesX ^ 3 + aesX ^ 2 + 1) +
      (aesX ^ 4 + aesX ^ 2) * (aesX ^ 8 + aesX ^ 4 + aesX ^ 3 + aesX + 1) := by
    rw [aesT_sq]
    ring_nf
    simp only [two_eq_zero_aesField, three_eq_one_aesField, mul_zero, mul_one, add_zero]
  rw [hsq, h, aesModPoly_aesX_eq_zero, mul_zero, add_zero]

/-- $t^{2^2} \neq t$ in $\mathbb{F}_{2^8}$. -/
theorem aesT_pow_four_ne_aesT : aesT ^ (2 ^ 2) ≠ aesT := by
  intro h
  have hcoord := congrFun (congrArg aesCoordEquiv h) 0
  rw [aesT_pow_four, aesT_def] at hcoord
  simp only [map_add, Pi.add_apply, aesCoordEquiv_aesX_pow_seven, aesCoordEquiv_aesX_pow_six,
    aesCoordEquiv_aesX_pow_four, aesCoordEquiv_aesX_pow_three, aesCoordEquiv_aesX_pow_two,
    aesCoordEquiv_one] at hcoord
  revert hcoord
  decide

private lemma aesT_pow_eight :
    aesT ^ (2 ^ 3) = aesX ^ 6 + aesX ^ 5 + aesX ^ 4 + aesX ^ 3 + aesX + 1 := by
  have hsq : aesT ^ (2 ^ 3) = (aesT ^ (2 ^ 2)) ^ 2 := by ring
  have h : (aesT ^ (2 ^ 2)) ^ 2 = (aesX ^ 6 + aesX ^ 5 + aesX ^ 4 + aesX ^ 3 + aesX + 1) +
      (aesX ^ 6 + aesX ^ 4 + aesX ^ 2 + aesX) *
        (aesX ^ 8 + aesX ^ 4 + aesX ^ 3 + aesX + 1) := by
    rw [aesT_pow_four]
    ring_nf
    simp only [two_eq_zero_aesField, three_eq_one_aesField, four_eq_zero_aesField,
      five_eq_one_aesField, mul_zero, mul_one, add_zero]
  rw [hsq, h, aesModPoly_aesX_eq_zero, mul_zero, add_zero]

/-- Fourth Frobenius power of $t$: $t^{2^4} = x^7 + x^4 + x^3 + 1$. -/
theorem aesT_pow_sixteen :
    aesT ^ (2 ^ 4) = aesX ^ 7 + aesX ^ 4 + aesX ^ 3 + 1 := by
  have hsq : aesT ^ (2 ^ 4) = (aesT ^ (2 ^ 3)) ^ 2 := by ring
  have h : (aesT ^ (2 ^ 3)) ^ 2 = (aesX ^ 7 + aesX ^ 4 + aesX ^ 3 + 1) +
      (aesX ^ 4 + aesX ^ 2) * (aesX ^ 8 + aesX ^ 4 + aesX ^ 3 + aesX + 1) := by
    rw [aesT_pow_eight]
    ring_nf
    simp only [two_eq_zero_aesField, three_eq_one_aesField, four_eq_zero_aesField,
      five_eq_one_aesField, mul_zero, mul_one, add_zero]
  rw [hsq, h, aesModPoly_aesX_eq_zero, mul_zero, add_zero]

/-- $t^{2^4} \neq t$ in $\mathbb{F}_{2^8}$. -/
theorem aesT_pow_sixteen_ne_aesT : aesT ^ (2 ^ 4) ≠ aesT := by
  intro h
  have hcoord := congrFun (congrArg aesCoordEquiv h) 0
  rw [aesT_pow_sixteen, aesT_def] at hcoord
  simp only [map_add, Pi.add_apply, aesCoordEquiv_aesX_pow_seven, aesCoordEquiv_aesX_pow_six,
    aesCoordEquiv_aesX_pow_four, aesCoordEquiv_aesX_pow_three, aesCoordEquiv_one] at hcoord
  revert hcoord
  decide

/-- The element $t = b^{-1} S(b) = x^7 + x^6 + x^3 = \mathtt{0xC8}$ belongs to the
proper-subfield complement $\mathcal{S}(\mathbb{F}_{2^8})$. -/
theorem aesT_mem_properSubfieldCompl :
    aesT ∈ properSubfieldCompl 2 AesField := by
  rw [mem_properSubfieldCompl_iff_pow_ne_self, finrank_aesField]
  intro k hkd hklt
  have hk_pos : 0 < k := Nat.pos_of_dvd_of_pos hkd (by decide)
  have hk_cases : k = 1 ∨ k = 2 ∨ k = 4 := by
    rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  rcases hk_cases with rfl | rfl | rfl
  · simpa only [pow_one] using aesT_sq_ne_aesT
  · exact aesT_pow_four_ne_aesT
  · exact aesT_pow_sixteen_ne_aesT

/-- **Main AES Invariant-Subspace Theorem**: the AES S-box $S$ has no nontrivial invariant affine
$\mathbb{F}_2$-subspaces ($2 < |U| < |\mathbb{F}_{2^8}|$). -/
theorem aesSbox_no_nontrivial_invariant_affineSubspace
    {U : AffineSubspace (ZMod 2) AesField} (hgt : 2 < Nat.card U)
    (hlt : Nat.card U < Nat.card AesField) :
    ¬ Set.MapsTo aesSbox (U : Set AesField) (U : Set AesField) := by
  rw [aesSbox_def]
  refine th_invatiantSuffCondition_of_sigmaAffine_mem aesLinearEquiv aesB_ne_zero ?_ hgt hlt
  rw [← aesSbox_def, inv_aesB_mul_aesSbox_aesB]
  exact aesT_mem_properSubfieldCompl

/-- Explicit cardinality-$256$ form of `aesSbox_no_nontrivial_invariant_affineSubspace`: the AES
S-box $S$ has no invariant affine $\mathbb{F}_2$-subspace $U$ with $2 < |U| < 256$. -/
theorem aesSbox_no_nontrivial_invariant_affineSubspace_256
    {U : AffineSubspace (ZMod 2) AesField} (hgt : 2 < Nat.card U) (hlt : Nat.card U < 256) :
    ¬ Set.MapsTo aesSbox (U : Set AesField) (U : Set AesField) :=
  aesSbox_no_nontrivial_invariant_affineSubspace hgt (natCard_aesField.symm ▸ hlt)

/-! ### 2. Fixed Points and $0$-Dimensional Invariant Affine Subspaces -/

private def aesPowCoord (m : Fin 15) : Fin 8 → ZMod 2 :=
  if h : m.val < 8 then eb ⟨m.val, h⟩
  else match m.val with
    | 8 => ![1, 1, 0, 1, 1, 0, 0, 0]
    | 9 => ![0, 1, 1, 0, 1, 1, 0, 0]
    | 10 => ![0, 0, 1, 1, 0, 1, 1, 0]
    | 11 => ![0, 0, 0, 1, 1, 0, 1, 1]
    | 12 => ![1, 1, 0, 1, 0, 1, 0, 1]
    | 13 => ![1, 0, 1, 1, 0, 0, 1, 0]
    | _ => ![0, 1, 0, 1, 1, 0, 0, 1]

private lemma aesPowCoord_spec (m : Fin 15) :
    aesCoordEquiv.symm (aesPowCoord m) = aesX ^ (m : ℕ) := by
  by_cases h : m.val < 8
  · have hdef : aesPowCoord m = aesCoordEquiv (aesBasis ⟨m.val, h⟩) := by
      dsimp only [aesPowCoord]
      split_ifs
      ext j
      exact (aesCoordEquiv_aesBasis ⟨m.val, h⟩ j).symm
    rw [hdef, LinearEquiv.symm_apply_apply, aesBasis_apply]
  · rcases (by omega : m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 ∨ m = 13 ∨ m = 14) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [aesCoordEquiv_symm_apply]
      change (1 : ZMod 2) • 1 + (1 : ZMod 2) • aesX + (0 : ZMod 2) • aesX ^ 2 +
          (1 : ZMod 2) • aesX ^ 3 + (1 : ZMod 2) • aesX ^ 4 + (0 : ZMod 2) • aesX ^ 5 +
          (0 : ZMod 2) • aesX ^ 6 + (0 : ZMod 2) • aesX ^ 7 = aesX ^ 8
      simp only [one_smul, zero_smul, add_zero]
      rw [aesX_pow_eight]; ring
    · rw [aesCoordEquiv_symm_apply]
      change (0 : ZMod 2) • 1 + (1 : ZMod 2) • aesX + (1 : ZMod 2) • aesX ^ 2 +
          (0 : ZMod 2) • aesX ^ 3 + (1 : ZMod 2) • aesX ^ 4 + (1 : ZMod 2) • aesX ^ 5 +
          (0 : ZMod 2) • aesX ^ 6 + (0 : ZMod 2) • aesX ^ 7 = aesX ^ 9
      simp only [one_smul, zero_smul, add_zero, zero_add]
      have h9 : aesX ^ 9 = aesX * aesX ^ 8 := by ring
      rw [h9, aesX_pow_eight]; ring
    · rw [aesCoordEquiv_symm_apply]
      change (0 : ZMod 2) • 1 + (0 : ZMod 2) • aesX + (1 : ZMod 2) • aesX ^ 2 +
          (1 : ZMod 2) • aesX ^ 3 + (0 : ZMod 2) • aesX ^ 4 + (1 : ZMod 2) • aesX ^ 5 +
          (1 : ZMod 2) • aesX ^ 6 + (0 : ZMod 2) • aesX ^ 7 = aesX ^ 10
      simp only [one_smul, zero_smul, add_zero, zero_add]
      have h10 : aesX ^ 10 = aesX ^ 2 * aesX ^ 8 := by ring
      rw [h10, aesX_pow_eight]; ring
    · rw [aesCoordEquiv_symm_apply]
      change (0 : ZMod 2) • 1 + (0 : ZMod 2) • aesX + (0 : ZMod 2) • aesX ^ 2 +
          (1 : ZMod 2) • aesX ^ 3 + (1 : ZMod 2) • aesX ^ 4 + (0 : ZMod 2) • aesX ^ 5 +
          (1 : ZMod 2) • aesX ^ 6 + (1 : ZMod 2) • aesX ^ 7 = aesX ^ 11
      simp only [one_smul, zero_smul, add_zero, zero_add]
      have h11 : aesX ^ 11 = aesX ^ 3 * aesX ^ 8 := by ring
      rw [h11, aesX_pow_eight]; ring
    · rw [aesCoordEquiv_symm_apply]
      change (1 : ZMod 2) • 1 + (1 : ZMod 2) • aesX + (0 : ZMod 2) • aesX ^ 2 +
          (1 : ZMod 2) • aesX ^ 3 + (0 : ZMod 2) • aesX ^ 4 + (1 : ZMod 2) • aesX ^ 5 +
          (0 : ZMod 2) • aesX ^ 6 + (1 : ZMod 2) • aesX ^ 7 = aesX ^ 12
      simp only [one_smul, zero_smul, add_zero]
      have h12 : aesX ^ 12 = (aesX ^ 7 + aesX ^ 5 + aesX ^ 3 + aesX + 1) +
          (aesX ^ 4 + 1) * (aesX ^ 8 + aesX ^ 4 + aesX ^ 3 + aesX + 1) := by
        ring_nf
        simp only [two_eq_zero_aesField, mul_zero, add_zero, zero_add]
      rw [h12, aesModPoly_aesX_eq_zero, mul_zero, add_zero]; ring
    · rw [aesCoordEquiv_symm_apply]
      change (1 : ZMod 2) • 1 + (0 : ZMod 2) • aesX + (1 : ZMod 2) • aesX ^ 2 +
          (1 : ZMod 2) • aesX ^ 3 + (0 : ZMod 2) • aesX ^ 4 + (0 : ZMod 2) • aesX ^ 5 +
          (1 : ZMod 2) • aesX ^ 6 + (0 : ZMod 2) • aesX ^ 7 = aesX ^ 13
      simp only [one_smul, zero_smul, add_zero]
      have h13 : aesX ^ 13 = (aesX ^ 6 + aesX ^ 3 + aesX ^ 2 + 1) +
          (aesX ^ 5 + aesX + 1) * (aesX ^ 8 + aesX ^ 4 + aesX ^ 3 + aesX + 1) := by
        ring_nf
        simp only [two_eq_zero_aesField, mul_zero, add_zero, zero_add]
      rw [h13, aesModPoly_aesX_eq_zero, mul_zero, add_zero]; ring
    · rw [aesCoordEquiv_symm_apply]
      change (0 : ZMod 2) • 1 + (1 : ZMod 2) • aesX + (0 : ZMod 2) • aesX ^ 2 +
          (1 : ZMod 2) • aesX ^ 3 + (1 : ZMod 2) • aesX ^ 4 + (0 : ZMod 2) • aesX ^ 5 +
          (0 : ZMod 2) • aesX ^ 6 + (1 : ZMod 2) • aesX ^ 7 = aesX ^ 14
      simp only [one_smul, zero_smul, add_zero, zero_add]
      have h14 : aesX ^ 14 = (aesX ^ 7 + aesX ^ 4 + aesX ^ 3 + aesX) +
          (aesX ^ 6 + aesX ^ 2 + aesX) * (aesX ^ 8 + aesX ^ 4 + aesX ^ 3 + aesX + 1) := by
        ring_nf
        simp only [two_eq_zero_aesField, mul_zero, add_zero, zero_add]
      rw [h14, aesModPoly_aesX_eq_zero, mul_zero, add_zero]; ring

private lemma aesCoordEquiv_aesX_pow (m : Fin 15) :
    aesCoordEquiv (aesX ^ (m : ℕ)) = aesPowCoord m := by
  rw [← aesPowCoord_spec m, LinearEquiv.apply_symm_apply]

private def aesMulVec (u w : Fin 8 → ZMod 2) (k : Fin 8) : ZMod 2 :=
  ∑ i : Fin 8, ∑ j : Fin 8, u i * w j * aesPowCoord ⟨i.val + j.val, by omega⟩ k

private lemma aesCoordEquiv_mul_symm (u w : Fin 8 → ZMod 2) :
    aesCoordEquiv (aesCoordEquiv.symm u * aesCoordEquiv.symm w) = aesMulVec u w := by
  ext k
  have hu : aesCoordEquiv.symm u = ∑ i : Fin 8, u i • aesBasis i :=
    aesCoordEquiv_symm_eq_sum u
  have hw : aesCoordEquiv.symm w = ∑ j : Fin 8, w j • aesBasis j :=
    aesCoordEquiv_symm_eq_sum w
  have hmul : aesCoordEquiv.symm u * aesCoordEquiv.symm w =
      ∑ i : Fin 8, ∑ j : Fin 8, (u i * w j) • (aesBasis i * aesBasis j) := by
    rw [hu, hw, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_mul_smul_comm]
  rw [hmul, map_sum, Finset.sum_apply]
  dsimp only [aesMulVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hpow : aesBasis i * aesBasis j = aesX ^ (⟨i.val + j.val, by omega⟩ : Fin 15).val := by
    rw [aesBasis_apply, aesBasis_apply, ← pow_add]
  rw [map_smul, Pi.smul_apply, smul_eq_mul, hpow, aesCoordEquiv_aesX_pow]

private def aesBVec : Fin 8 → ZMod 2 := ![1, 1, 0, 0, 0, 1, 1, 0]

private lemma aesCoordEquiv_aesB : aesCoordEquiv aesB = aesBVec := by
  have h : aesCoordEquiv.symm aesBVec = aesB := by
    rw [aesCoordEquiv_symm_apply, aesB_def]
    change (1 : ZMod 2) • 1 + (1 : ZMod 2) • aesX + (0 : ZMod 2) • aesX ^ 2 +
        (0 : ZMod 2) • aesX ^ 3 + (0 : ZMod 2) • aesX ^ 4 + (1 : ZMod 2) • aesX ^ 5 +
        (1 : ZMod 2) • aesX ^ 6 + (0 : ZMod 2) • aesX ^ 7 = _
    simp only [one_smul, zero_smul]
    ring
  rw [← h, LinearEquiv.apply_symm_apply]

private lemma aesCoordEquiv_one_eq_eb_zero : aesCoordEquiv 1 = eb 0 := by
  ext j
  exact aesCoordEquiv_one j

private def aesInvVec (v : Fin 8 → ZMod 2) (i : Fin 8) : ZMod 2 :=
  v (i + 2) + v (i + 5) + v (i + 7)

private lemma aesByteLinearInvMap_eq_aesInvVec (v : Fin 8 → ZMod 2) :
    aesByteLinearInvMap v = aesInvVec v := by
  ext i
  rw [aesByteLinearInvMap_apply]
  rfl

private def IsAesFixedVec (v : Fin 8 → ZMod 2) : Prop :=
  aesMulVec v (aesInvVec (v - aesBVec)) = eb 0

private instance decidable_isAesFixedVec (v : Fin 8 → ZMod 2) :
    Decidable (IsAesFixedVec v) :=
  inferInstanceAs (Decidable (aesMulVec v (aesInvVec (v - aesBVec)) = eb 0))

private def extendVec6 (a b : ZMod 2) (u : Fin 6 → ZMod 2) (i : Fin 8) : ZMod 2 :=
  if h : i.val < 6 then u ⟨i.val, h⟩ else if i.val = 6 then a else b

private lemma not_isAesFixedVec_00 :
    ∀ u : Fin 6 → ZMod 2, ¬ IsAesFixedVec (extendVec6 0 0 u) := by decide

private lemma not_isAesFixedVec_01 :
    ∀ u : Fin 6 → ZMod 2, ¬ IsAesFixedVec (extendVec6 0 1 u) := by decide

private lemma not_isAesFixedVec_10 :
    ∀ u : Fin 6 → ZMod 2, ¬ IsAesFixedVec (extendVec6 1 0 u) := by decide

private lemma not_isAesFixedVec_11 :
    ∀ u : Fin 6 → ZMod 2, ¬ IsAesFixedVec (extendVec6 1 1 u) := by decide

private lemma not_isAesFixedVec (v : Fin 8 → ZMod 2) : ¬ IsAesFixedVec v := by
  let u : Fin 6 → ZMod 2 := fun j ↦ v ⟨j.val, by omega⟩
  have hv : v = extendVec6 (v 6) (v 7) u := by
    ext i
    dsimp only [extendVec6]
    fin_cases i <;> rfl
  have h6 : v 6 = 0 ∨ v 6 = 1 := by generalize v 6 = c; revert c; decide
  have h7 : v 7 = 0 ∨ v 7 = 1 := by generalize v 7 = c; revert c; decide
  rw [hv]
  rcases h6 with h6 | h6 <;> rcases h7 with h7 | h7 <;> rw [h6, h7]
  · exact not_isAesFixedVec_00 u
  · exact not_isAesFixedVec_01 u
  · exact not_isAesFixedVec_10 u
  · exact not_isAesFixedVec_11 u

/-- The AES S-box $S$ has no fixed points: $S(z) \neq z$ for every $z \in \mathbb{F}_{2^8}$. -/
theorem aesSbox_ne_self (z : AesField) : aesSbox z ≠ z := by
  by_cases hz0 : z = 0
  · subst hz0
    rw [aesSbox_apply, inv_zero, map_zero, zero_add]
    exact aesB_ne_zero
  · intro hfix
    rw [aesSbox_apply] at hfix
    have hA : aesLinearEquiv z⁻¹ = z - aesB := eq_sub_of_add_eq hfix
    have hzinv : z⁻¹ = aesLinearEquiv.symm (z - aesB) := by
      rw [← hA, LinearEquiv.symm_apply_apply]
    have hmul1 : z * aesLinearEquiv.symm (z - aesB) = 1 := by
      rw [← hzinv, mul_inv_cancel₀ hz0]
    set v : Fin 8 → ZMod 2 := aesCoordEquiv z
    have hz_eq : z = aesCoordEquiv.symm v := (LinearEquiv.symm_apply_apply aesCoordEquiv z).symm
    have hw_eq : aesLinearEquiv.symm (z - aesB) =
        aesCoordEquiv.symm (aesInvVec (v - aesBVec)) := by
      rw [aesLinearEquiv_symm_apply, map_sub, aesCoordEquiv_aesB, aesByteLinearInvMap_eq_aesInvVec]
    rw [hw_eq, hz_eq] at hmul1
    have hcoord := congrArg aesCoordEquiv hmul1
    rw [aesCoordEquiv_mul_symm, aesCoordEquiv_one_eq_eb_zero] at hcoord
    exact not_isAesFixedVec v hcoord

/-- The AES S-box $S$ has no invariant affine $\mathbb{F}_2$-subspaces of dimension $0$
(`U.IsFlatOfDim 0`, cardinality $1$). -/
theorem aesSbox_no_dim_zero_invariant_affineSubspace
    {U : AffineSubspace (ZMod 2) AesField} (hU : U.IsFlatOfDim 0) :
    ¬ Set.MapsTo aesSbox (U : Set AesField) (U : Set AesField) := by
  rw [aesSbox_def, mapsTo_isFlatOfDim_zero_sigmaAffine_iff 2 aesLinearEquiv aesB hU]
  rintro ⟨u, _, hfix⟩
  rw [← aesSbox_def] at hfix
  exact aesSbox_ne_self u hfix

/-! ### 3. The $1$-Dimensional Invariant Affine Subspace $\{\mathtt{0x73}, \mathtt{0x8F}\}$ -/

/-- The field element $\mathtt{0x73} = x^6 + x^5 + x^4 + x + 1 \in \mathbb{F}_{2^8}$. -/
def aes0x73 : AesField :=
  aesX ^ 6 + aesX ^ 5 + aesX ^ 4 + aesX + 1

/-- Definitional unfolding of `aes0x73`. -/
theorem aes0x73_def : aes0x73 = aesX ^ 6 + aesX ^ 5 + aesX ^ 4 + aesX + 1 := by rfl

/-- The field element $\mathtt{0x8F} = x^7 + x^3 + x^2 + x + 1 \in \mathbb{F}_{2^8}$. -/
def aes0x8F : AesField :=
  aesX ^ 7 + aesX ^ 3 + aesX ^ 2 + aesX + 1

/-- Definitional unfolding of `aes0x8F`. -/
theorem aes0x8F_def : aes0x8F = aesX ^ 7 + aesX ^ 3 + aesX ^ 2 + aesX + 1 := by rfl

/-- The elements $\mathtt{0x73}$ and $\mathtt{0x8F}$ are distinct in $\mathbb{F}_{2^8}$. -/
theorem aes0x73_ne_aes0x8F : aes0x73 ≠ aes0x8F := by
  intro h
  have hcoord := congrFun (congrArg aesCoordEquiv h) 7
  rw [aes0x73_def, aes0x8F_def] at hcoord
  simp only [map_add, Pi.add_apply, aesCoordEquiv_aesX_pow_seven, aesCoordEquiv_aesX_pow_six,
    aesCoordEquiv_aesX_pow_five, aesCoordEquiv_aesX_pow_four, aesCoordEquiv_aesX_pow_three,
    aesCoordEquiv_aesX_pow_two, aesCoordEquiv_aesX, aesCoordEquiv_one] at hcoord
  revert hcoord
  decide

/-- The multiplicative inverse of $\mathtt{0x73}$ in $\mathbb{F}_{2^8}$ is
$\mathtt{0x73}^{-1} = x^7 + x^2 + 1 = \mathtt{0x85}$. -/
theorem aes0x73_inv :
    aes0x73⁻¹ = aesX ^ 7 + aesX ^ 2 + 1 := by
  apply inv_eq_of_mul_eq_one_right
  have h : aes0x73 * (aesX ^ 7 + aesX ^ 2 + 1) =
      1 + (aesX ^ 5 + aesX ^ 4 + aesX ^ 3 + aesX) *
        (aesX ^ 8 + aesX ^ 4 + aesX ^ 3 + aesX + 1) := by
    rw [aes0x73_def]
    ring_nf
    simp only [two_eq_zero_aesField, three_eq_one_aesField, mul_zero, mul_one, add_zero]
  rw [h, aesModPoly_aesX_eq_zero, mul_zero, add_zero]

/-- The multiplicative inverse of $\mathtt{0x8F}$ in $\mathbb{F}_{2^8}$ is
$\mathtt{0x8F}^{-1} = x^7 + x^5 + x^2 = \mathtt{0xA4}$. -/
theorem aes0x8F_inv :
    aes0x8F⁻¹ = aesX ^ 7 + aesX ^ 5 + aesX ^ 2 := by
  apply inv_eq_of_mul_eq_one_right
  have h : aes0x8F * (aesX ^ 7 + aesX ^ 5 + aesX ^ 2) =
      1 + (aesX ^ 6 + aesX ^ 4 + aesX + 1) *
        (aesX ^ 8 + aesX ^ 4 + aesX ^ 3 + aesX + 1) := by
    rw [aes0x8F_def]
    ring_nf
    simp only [two_eq_zero_aesField, three_eq_one_aesField, mul_zero, mul_one, add_zero, zero_add]
  rw [h, aesModPoly_aesX_eq_zero, mul_zero, add_zero]

/-- Evaluation of the AES S-box at $\mathtt{0x73}$: $S(\mathtt{0x73}) = \mathtt{0x8F}$. -/
theorem aesSbox_aes0x73 : aesSbox aes0x73 = aes0x8F := by
  rw [aesSbox_apply, aes0x73_inv, map_add, map_add, aesLinearEquiv_aesX_pow_seven,
    aesLinearEquiv_aesX_pow_two, aesLinearEquiv_one, aesB_def, aes0x8F_def]
  ring_nf
  simp only [two_eq_zero_aesField, three_eq_one_aesField, mul_zero, mul_one, add_zero]

/-- Evaluation of the AES S-box at $\mathtt{0x8F}$: $S(\mathtt{0x8F}) = \mathtt{0x73}$. -/
theorem aesSbox_aes0x8F : aesSbox aes0x8F = aes0x73 := by
  rw [aesSbox_apply, aes0x8F_inv, map_add, map_add, aesLinearEquiv_aesX_pow_seven,
    aesLinearEquiv_aesX_pow_five, aesLinearEquiv_aesX_pow_two, aesB_def, aes0x73_def]
  ring_nf
  simp only [two_eq_zero_aesField, three_eq_one_aesField, mul_zero, mul_one, add_zero]

/-- The $1$-dimensional invariant affine subspace
$\{\mathtt{0x73}, \mathtt{0x8F}\} \subseteq \mathbb{F}_{2^8}$ of the AES S-box as an
`AffineSubspace (ZMod 2) AesField`. -/
def aesInvariantPair : AffineSubspace (ZMod 2) AesField :=
  affineSpan (ZMod 2) {aes0x73, aes0x8F}

/-- Definitional unfolding of `aesInvariantPair`. -/
theorem aesInvariantPair_def :
    aesInvariantPair = affineSpan (ZMod 2) {aes0x73, aes0x8F} := by rfl

/-- The underlying point set of `aesInvariantPair` is $\{\mathtt{0x73}, \mathtt{0x8F}\}$. -/
@[simp, grind =]
theorem coe_aesInvariantPair :
    (aesInvariantPair : Set AesField) = {aes0x73, aes0x8F} :=
  (isFlatOfDim_one_pair_char_two aes0x73_ne_aes0x8F).1

/-- The affine subspace `aesInvariantPair` is $1$-dimensional over $\mathbb{F}_2$. -/
theorem isFlatOfDim_aesInvariantPair : aesInvariantPair.IsFlatOfDim 1 :=
  (isFlatOfDim_one_pair_char_two aes0x73_ne_aes0x8F).2

/-- The $1$-dimensional affine subspace `aesInvariantPair` is invariant under `aesSbox`. -/
theorem mapsTo_aesSbox_aesInvariantPair :
    Set.MapsTo aesSbox (aesInvariantPair : Set AesField) (aesInvariantPair : Set AesField) := by
  rw [coe_aesInvariantPair]
  intro z hz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
  rcases hz with rfl | rfl
  · exact Or.inr aesSbox_aes0x73
  · exact Or.inl aesSbox_aes0x8F

/-- The invariant affine $\mathbb{F}_2$-subspace `aesInvariantPair` has cardinality $2$. -/
theorem natCard_aesInvariantPair : Nat.card aesInvariantPair = 2 := by
  rw [AffineSubspace.natCard_eq_pow_finrank_direction isFlatOfDim_aesInvariantPair.nonempty,
    isFlatOfDim_aesInvariantPair.finrank_direction, Nat.card_zmod]
  rfl

/-- Complete dimension classification of proper invariant affine $\mathbb{F}_2$-subspaces of the
AES S-box: every nonempty proper invariant `U : AffineSubspace (ZMod 2) AesField` of $S$ is
$1$-dimensional (`U.IsFlatOfDim 1`). -/
theorem isFlatOfDim_one_of_mapsTo_aesSbox_of_ne_top
    {U : AffineSubspace (ZMod 2) AesField} (hne : (U : Set AesField).Nonempty)
    (hinv : Set.MapsTo aesSbox (U : Set AesField) (U : Set AesField)) (htop : U ≠ ⊤) :
    U.IsFlatOfDim 1 := by
  have hlt : Nat.card U < Nat.card AesField := by
    have hle : Nat.card U ≤ Nat.card AesField :=
      Nat.card_le_card_of_injective (Subtype.val : ↥U → AesField)
        Subtype.coe_injective
    refine lt_of_le_of_ne hle fun heq ↦ htop ?_
    have heq' : Nat.card (U : Set AesField) = Nat.card AesField := heq
    have htop' := (affineSpan_eq_top_of_natCard_eq 2 heq').2
    rwa [AffineSubspace.affineSpan_coe] at htop'
  have hpow := AffineSubspace.natCard_eq_pow_finrank_direction hne
  rw [Nat.card_zmod] at hpow
  have hdim_ne0 : Module.finrank (ZMod 2) U.direction ≠ 0 := by
    intro h0
    exact aesSbox_no_dim_zero_invariant_affineSubspace
      ((AffineSubspace.isFlatOfDim_iff).mpr ⟨hne, h0⟩) hinv
  have hdim_lt2 : Module.finrank (ZMod 2) U.direction < 2 := by
    by_contra hge2
    have hle4 : 4 ≤ 2 ^ Module.finrank (ZMod 2) U.direction := by
      calc
        4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ Module.finrank (ZMod 2) U.direction :=
          Nat.pow_le_pow_right (by decide) (not_lt.mp hge2)
    have hgt2 : 2 < Nat.card U := by omega
    exact aesSbox_no_nontrivial_invariant_affineSubspace hgt2 hlt hinv
  exact (AffineSubspace.isFlatOfDim_iff).mpr ⟨hne, by omega⟩

/-- Every nonempty proper invariant `U : AffineSubspace (ZMod 2) AesField` of the AES S-box has
cardinality $2$. -/
theorem natCard_eq_two_of_mapsTo_aesSbox_of_ne_top
    {U : AffineSubspace (ZMod 2) AesField} (hne : (U : Set AesField).Nonempty)
    (hinv : Set.MapsTo aesSbox (U : Set AesField) (U : Set AesField)) (htop : U ≠ ⊤) :
    Nat.card U = 2 := by
  have h1 := isFlatOfDim_one_of_mapsTo_aesSbox_of_ne_top hne hinv htop
  rw [AffineSubspace.natCard_eq_pow_finrank_direction hne, h1.finrank_direction, Nat.card_zmod]
  rfl

end

end Papers.arxiv_2206_14980
