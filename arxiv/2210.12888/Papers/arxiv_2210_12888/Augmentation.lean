module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nitya Mani, Edward Yu, "Turán problems for
   mixed graphs", arXiv:2210.12888, https://arxiv.org/abs/2210.12888, DOI:
   https://doi.org/10.1016/j.jctb.2024.02.004. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2210_12888.MatrixConvergence

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Matrix Augmentation, Augmentation Lemma, and Sequential Containment

This module formalizes matrix augmentation, the augmentation lemma, and sequential containment of
mixed adjacency matrices from Appendix A.2 of Mani and Yu, *Turán Problems for Mixed Graphs*
(`arXiv:2210.12888`), under standard Lean axioms:

1. **Matrix augmentation and strict density increase**: `MixedAdjMatrix.IsAugmentation` and
   `MixedAdjMatrix.density_lt_of_isAugmentation`.
2. **Augmentation lemma**: `MixedAdjMatrix.maxMatrixGraph_isContained_matrixGraph_const`,
   `MixedAdjMatrix.exists_isAugmentation_and_matrixGraph_isContained`, and
   `MixedAdjMatrix.exists_isAugmentation_and_isContained`.
3. **Sequential containment**: `MixedAdjMatrix.IsContainedInSeq`,
   `MixedAdjMatrix.isContainedInSeq_tfae`, `MixedAdjMatrix.isContainedInSeq_zeroOne`,
   `MixedAdjMatrix.isFamilyFree_of_isContainedInSeq`, and
   `MixedAdjMatrix.isFree_of_isContainedInSeq`.

## Main declarations

All declarations reside in `Papers.arxiv_2210_12888.MixedAdjMatrix`:

- `MixedAdjMatrix.IsAugmentation`, `MixedAdjMatrix.density_lt_of_isAugmentation`
- `MixedAdjMatrix.maxMatrixGraph_isContained_matrixGraph_const`,
  `MixedAdjMatrix.exists_isAugmentation_and_matrixGraph_isContained`,
  `MixedAdjMatrix.exists_isAugmentation_and_isContained`
- `MixedAdjMatrix.IsContainedInSeq`, `MixedAdjMatrix.isContainedInSeq_tfae`,
  `MixedAdjMatrix.isContainedInSeq_iff_exists_strictMono`,
  `MixedAdjMatrix.isContainedInSeq_iff_forall_matrixGraph_const`,
  `MixedAdjMatrix.isContainedInSeq_zeroOne`, `MixedAdjMatrix.isFamilyFree_of_isContainedInSeq`,
  `MixedAdjMatrix.isFree_of_isContainedInSeq`

## Source correspondence

- `arxiv_submission.tex`:
  - `\label{def.mat-augment}`: `MixedAdjMatrix.IsAugmentation`,
    `MixedAdjMatrix.density_lt_of_isAugmentation`.
  - `\label{lem.augmentation}`, `\label{claim.aug-a1}`:
    `MixedAdjMatrix.exists_isAugmentation_and_matrixGraph_isContained`,
    `MixedAdjMatrix.exists_isAugmentation_and_isContained`.
  - `\label{def.contain}`: `MixedAdjMatrix.IsContainedInSeq`,
    `MixedAdjMatrix.isContainedInSeq_tfae`, `MixedAdjMatrix.isContainedInSeq_zeroOne`,
    `MixedAdjMatrix.isFamilyFree_of_isContainedInSeq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_12888

open Combinatorics Combinatorics.MixedGraph Filter Finset Function Matrix Set
open scoped Combinatorics.MixedGraph Topology

namespace MixedAdjMatrix

section AugmentationRelation
variable {r : ℕ}

/-- A mixed adjacency matrix `B` of size `r + 1` is an **augmentation** of `A` with respect to `ρ`
if `B.U (last r) (last r) = 0`, removing the last row and column yields `A`, `A` is condensed with
respect to `ρ`, and the inner product of the new row with `A.optVec ρ` exceeds `A.density ρ`. -/
def IsAugmentation (ρ : ℝ) (A : MixedAdjMatrix r) (B : MixedAdjMatrix (r + 1)) : Prop :=
  B.U (Fin.last r) (Fin.last r) = 0 ∧
    A = B.restrict (Fin.castSuccEmb (n := r)) ∧
    A.IsCondensed ρ ∧
    A.density ρ < ∑ j : Fin r, B.symWeightedMat ρ (Fin.last r) j.castSucc * A.optVec ρ j

lemma isAugmentation_def (ρ : ℝ) (A : MixedAdjMatrix r) (B : MixedAdjMatrix (r + 1)) :
    IsAugmentation ρ A B =
      (B.U (Fin.last r) (Fin.last r) = 0 ∧
        A = B.restrict (Fin.castSuccEmb (n := r)) ∧
        A.IsCondensed ρ ∧
        A.density ρ <
          ∑ j : Fin r, B.symWeightedMat ρ (Fin.last r) j.castSucc * A.optVec ρ j) := rfl

@[grind =] theorem isAugmentation_iff {ρ : ℝ} {A : MixedAdjMatrix r} {B : MixedAdjMatrix (r + 1)} :
    IsAugmentation ρ A B ↔
      B.U (Fin.last r) (Fin.last r) = 0 ∧
        A = B.restrict (Fin.castSuccEmb (n := r)) ∧
        A.IsCondensed ρ ∧
        A.density ρ <
          ∑ j : Fin r, B.symWeightedMat ρ (Fin.last r) j.castSucc * A.optVec ρ j := .rfl

/-- Constructor for `IsAugmentation`. -/
theorem isAugmentation_mk {ρ : ℝ} {A : MixedAdjMatrix r} {B : MixedAdjMatrix (r + 1)}
    (hdiag : B.U (Fin.last r) (Fin.last r) = 0)
    (hres : A = B.restrict (Fin.castSuccEmb (n := r))) (hA : A.IsCondensed ρ)
    (hlt : A.density ρ <
      ∑ j : Fin r, B.symWeightedMat ρ (Fin.last r) j.castSucc * A.optVec ρ j) :
    IsAugmentation ρ A B := ⟨hdiag, hres, hA, hlt⟩

/-- The last diagonal undirected entry of an augmentation vanishes. -/
theorem IsAugmentation.diag_last_eq_zero {ρ : ℝ} {A : MixedAdjMatrix r}
    {B : MixedAdjMatrix (r + 1)} (h : IsAugmentation ρ A B) :
    B.U (Fin.last r) (Fin.last r) = 0 := h.1

/-- Removing the last row and column of an augmentation `B` recovers `A`. -/
theorem IsAugmentation.restrict_eq {ρ : ℝ} {A : MixedAdjMatrix r} {B : MixedAdjMatrix (r + 1)}
    (h : IsAugmentation ρ A B) : A = B.restrict (Fin.castSuccEmb (n := r)) := h.2.1

/-- The base matrix of an augmentation is condensed with respect to `ρ`. -/
theorem IsAugmentation.isCondensed {ρ : ℝ} {A : MixedAdjMatrix r} {B : MixedAdjMatrix (r + 1)}
    (h : IsAugmentation ρ A B) : A.IsCondensed ρ := h.2.2.1

/-- The inner product of the new row with `A.optVec ρ` strictly exceeds `A.density ρ`. -/
theorem IsAugmentation.density_lt_sum {ρ : ℝ} {A : MixedAdjMatrix r} {B : MixedAdjMatrix (r + 1)}
    (h : IsAugmentation ρ A B) :
    A.density ρ < ∑ j : Fin r, B.symWeightedMat ρ (Fin.last r) j.castSucc * A.optVec ρ j := h.2.2.2

/-- The base matrix of an augmentation has positive size. -/
theorem IsAugmentation.pos_size {ρ : ℝ} {A : MixedAdjMatrix r} {B : MixedAdjMatrix (r + 1)}
    (h : IsAugmentation ρ A B) : 0 < r := h.isCondensed.1

/-- **Strict density increase under augmentation**: if `B` is an augmentation of `A` with respect
to `ρ`, then `A.density ρ < B.density ρ`. -/
theorem density_lt_of_isAugmentation {ρ : ℝ} {A : MixedAdjMatrix r} {B : MixedAdjMatrix (r + 1)}
    (h : IsAugmentation ρ A B) : A.density ρ < B.density ρ := by
  let y : Fin r → ℝ := A.optVec ρ
  let S : ℝ := ∑ j : Fin r, B.symWeightedMat ρ (Fin.last r) j.castSucc * y j
  have hA : A.IsCondensed ρ := h.isCondensed
  have hS_gt : A.density ρ < S := h.density_lt_sum
  have hg0 : 0 ≤ A.density ρ := A.density_nonneg ρ
  have hdenom : 0 < 2 * S - A.density ρ := by linarith
  let t : ℝ := (S - A.density ρ) / (2 * S - A.density ρ)
  have ht_pos : 0 < t := div_pos (by linarith) hdenom
  have ht_le : t ≤ 1 := (div_le_one hdenom).mpr (by linarith)
  let z : Fin (r + 1) → ℝ := Fin.snoc (fun j ↦ (1 - t) * y j) t
  have hz0 : ∀ i : Fin (r + 1), 0 ≤ z i := fun i ↦ by
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa [z] using ht_pos.le
    · simpa [z] using mul_nonneg (by linarith) (optVec_nonneg hA j)
  have hzsum : ∑ i : Fin (r + 1), z i = 1 := by
    rw [Fin.sum_univ_castSucc]
    simp only [z, Fin.snoc_castSucc, Fin.snoc_last, ← Finset.mul_sum]
    have hy1 : ∑ j : Fin r, y j = 1 := sum_optVec hA
    rw [hy1]; ring
  have hsym_sub : ∀ i j : Fin r,
      B.symWeightedMat ρ i.castSucc j.castSucc = A.symWeightedMat ρ i j := fun i j ↦ by
    rw [h.restrict_eq, restrict_symWeightedMat_apply]; rfl
  have hq : B.quadForm ρ z = (1 - t) ^ 2 * A.density ρ + 2 * t * (1 - t) * S := by
    rw [B.quadForm_eq_sum, Fin.sum_univ_castSucc]; simp_rw [Fin.sum_univ_castSucc]
    rw [Finset.sum_add_distrib]
    have h1 : ∑ i : Fin r, ∑ j : Fin r,
        z i.castSucc * B.symWeightedMat ρ i.castSucc j.castSucc * z j.castSucc =
        (1 - t) ^ 2 * A.density ρ := by
      rw [← quadForm_optVec hA, A.quadForm_eq_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by simp only [z, Fin.snoc_castSucc, hsym_sub i j]; ring
    have h2 : ∑ i : Fin r, z i.castSucc * B.symWeightedMat ρ i.castSucc (Fin.last r) *
        z (Fin.last r) = t * (1 - t) * S := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        simp only [z, Fin.snoc_castSucc, Fin.snoc_last, B.symWeightedMat_symm ρ i.castSucc]; ring
    have h3 : ∑ j : Fin r, z (Fin.last r) * B.symWeightedMat ρ (Fin.last r) j.castSucc *
        z j.castSucc = t * (1 - t) * S := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by simp only [z, Fin.snoc_castSucc, Fin.snoc_last]; ring
    have h4 : z (Fin.last r) * B.symWeightedMat ρ (Fin.last r) (Fin.last r) * z (Fin.last r) =
        0 := by rw [symWeightedMat_diag, h.diag_last_eq_zero, Nat.cast_zero, mul_zero, zero_mul]
    rw [h1, h2, h3, h4]; ring
  have hdiff : B.quadForm ρ z - A.density ρ = t * (S - A.density ρ) := by
    have ht_mul : t * (2 * S - A.density ρ) = S - A.density ρ := div_mul_cancel₀ _ hdenom.ne'
    rw [hq]
    have halg : (1 - t) ^ 2 * A.density ρ + 2 * t * (1 - t) * S - A.density ρ =
        t * (2 * (S - A.density ρ) - t * (2 * S - A.density ρ)) := by ring
    rw [halg, ht_mul]; ring
  exact (by nlinarith [mul_pos ht_pos (sub_pos.mpr hS_gt)] : A.density ρ < B.quadForm ρ z).trans_le
    (B.quadForm_le_density ρ hz0 hzsum)

/-- Non-vacuity witness on `Fin 2`: `dirEdgeTwo` is an augmentation of `zeroOne` for `ρ > 0`. -/
theorem isAugmentation_zeroOne_dirEdgeTwo {ρ : ℝ} (hρ : 0 < ρ) :
    IsAugmentation ρ zeroOne dirEdgeTwo := by
  have hcond : zeroOne.IsCondensed ρ := isCondensed_of_size_one zeroOne ρ
  have hopt0 : zeroOne.optVec ρ 0 = 1 := by
    have hsum := sum_optVec hcond; rwa [Fin.sum_univ_one] at hsum
  refine ⟨rfl, ?_, hcond, ?_⟩
  · ext i j <;> (fin_cases i; fin_cases j; rfl)
  · rw [density_zeroOne, Fin.sum_univ_one, hopt0, mul_one]
    have hD : dirEdgeTwo.D (0 : Fin 2) (Fin.last 1) = 2 := rfl
    rw [dirEdgeTwo.symWeightedMat_symm ρ (Fin.last 1) (0 : Fin 1).castSucc,
      show ((0 : Fin 1).castSucc : Fin 2) = 0 from rfl,
      dirEdgeTwo.symWeightedMat_eq_rho_of_D_eq_two ρ hD]
    exact hρ

/-- Non-tautology witness on `Fin 2`: `zeroTwo` is not an augmentation of `zeroOne`. -/
theorem not_isAugmentation_zeroOne_zeroTwo (ρ : ℝ) : ¬ IsAugmentation ρ zeroOne zeroTwo := by
  intro h; have hlt := h.density_lt_sum; rw [density_zeroOne, Fin.sum_univ_one] at hlt
  rw [zeroTwo.symWeightedMat_eq_zero ρ rfl rfl rfl, zero_mul] at hlt; exact lt_irrefl 0 hlt

end AugmentationRelation

section AugmentationLemma
variable {r : ℕ}

/-- Every maximal matrix graph `A.maxMatrixGraph ρ m` is contained in `A.matrixGraph (fun _ ↦ m)`.
-/
theorem maxMatrixGraph_isContained_matrixGraph_const (hr : 0 < r) (A : MixedAdjMatrix r) (ρ : ℝ)
    (m : ℕ) : A.maxMatrixGraph ρ m ⊑ₘ A.matrixGraph (fun _ ↦ m) := by
  rw [maxMatrixGraph_def]
  refine A.matrixGraph_isContained_of_le fun i ↦ ?_
  calc A.maxVec ρ m i ≤ ∑ j : Fin r, A.maxVec ρ m j :=
        Finset.single_le_sum (f := A.maxVec ρ m) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    _ = m := A.sum_maxVec hr ρ m

private def augmentMatrix (A : MixedAdjMatrix r) (cls : Fin r → Fin 4) :
    MixedAdjMatrix (r + 1) where
  U := Matrix.of fun i j ↦
    Fin.lastCases (Fin.lastCases 0 (fun j' ↦ if cls j' = 3 then 1 else 0) j)
      (fun i' ↦ Fin.lastCases (if cls i' = 3 then 1 else 0) (fun j' ↦ A.U i' j') j) i
  D := Matrix.of fun i j ↦
    Fin.lastCases (Fin.lastCases 0 (fun j' ↦ if cls j' = 1 then 2 else 0) j)
      (fun i' ↦ Fin.lastCases (if cls i' = 2 then 2 else 0) (fun j' ↦ A.D i' j') j) i
  U_symm i j := by
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;>
      simp [A.U_symm]
  U_mem i j := by
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · simp
    · simp only [Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc]; split_ifs <;> simp
    · simp only [Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last]; split_ifs <;> simp
    · simpa using A.U_mem i' j'
  D_mem i j := by
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · simp
    · simp only [Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc]; split_ifs <;> simp
    · simp only [Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last]; split_ifs <;> simp
    · simpa using A.D_mem i' j'
  D_asymm i j := by
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · simp
    · intro h; simp only [Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc] at h ⊢
      generalize cls j' = c at h ⊢; fin_cases c <;> simp at h ⊢
    · intro h; simp only [Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last] at h ⊢
      generalize cls i' = c at h ⊢; fin_cases c <;> simp at h ⊢
    · intro h; simpa using A.D_asymm i' j' (by simpa using h)
  disjoint_U_D i j := by
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · simp
    · simp only [Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc]
      generalize cls j' = c; fin_cases c <;> simp
    · simp only [Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last]
      generalize cls i' = c; fin_cases c <;> simp
    · simpa using A.disjoint_U_D i' j'

private lemma augmentMatrix_U_last_last (A : MixedAdjMatrix r) (cls : Fin r → Fin 4) :
    (augmentMatrix A cls).U (Fin.last r) (Fin.last r) = 0 := by simp [augmentMatrix]

private lemma augmentMatrix_D_last_last (A : MixedAdjMatrix r) (cls : Fin r → Fin 4) :
    (augmentMatrix A cls).D (Fin.last r) (Fin.last r) = 0 := by simp [augmentMatrix]

private lemma augmentMatrix_restrict (A : MixedAdjMatrix r) (cls : Fin r → Fin 4) :
    (augmentMatrix A cls).restrict (Fin.castSuccEmb (n := r)) = A := by
  ext i j <;> simp [augmentMatrix]

private lemma augmentMatrix_U_last_castSucc (A : MixedAdjMatrix r) (cls : Fin r → Fin 4)
    (j : Fin r) : (augmentMatrix A cls).U (Fin.last r) j.castSucc = if cls j = 3 then 1 else 0 := by
  simp [augmentMatrix]

private lemma augmentMatrix_U_castSucc_last (A : MixedAdjMatrix r) (cls : Fin r → Fin 4)
    (j : Fin r) : (augmentMatrix A cls).U j.castSucc (Fin.last r) = if cls j = 3 then 1 else 0 := by
  simp [augmentMatrix]

private lemma augmentMatrix_D_last_castSucc (A : MixedAdjMatrix r) (cls : Fin r → Fin 4)
    (j : Fin r) : (augmentMatrix A cls).D (Fin.last r) j.castSucc = if cls j = 1 then 2 else 0 := by
  simp [augmentMatrix]

private lemma augmentMatrix_D_castSucc_last (A : MixedAdjMatrix r) (cls : Fin r → Fin 4)
    (j : Fin r) : (augmentMatrix A cls).D j.castSucc (Fin.last r) = if cls j = 2 then 2 else 0 := by
  simp [augmentMatrix]

private lemma augmentMatrix_symWeightedMat_last_castSucc (A : MixedAdjMatrix r)
    (cls : Fin r → Fin 4) (ρ : ℝ) (j : Fin r) :
    (augmentMatrix A cls).symWeightedMat ρ (Fin.last r) j.castSucc =
      if cls j = 1 then ρ else if cls j = 2 then ρ else if cls j = 3 then 1 else 0 := by
  rw [symWeightedMat_apply, augmentMatrix_U_last_castSucc, augmentMatrix_D_last_castSucc,
    augmentMatrix_D_castSucc_last]
  generalize cls j = c; fin_cases c <;> simp

private lemma exists_fin_embedding_of_le_card {V : Type*} (S : Finset V) {m : ℕ}
    (hm : m ≤ S.card) : ∃ e : Fin m ↪ V, ∀ a : Fin m, e a ∈ S := by
  let eqv : ↥S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  exact ⟨⟨fun a ↦ (eqv.symm (Fin.castLE hm a)).1, fun a b hab ↦
    Fin.castLE_injective hm (eqv.symm.injective (Subtype.ext hab))⟩,
    fun a ↦ (eqv.symm (Fin.castLE hm a)).2⟩

private lemma exists_large_N_for_augmentation {ρ : ℝ} (hρ : 1 < ρ) {A : MixedAdjMatrix r}
    (hA : A.IsCondensed ρ) {ε : ℝ} (hε : 0 < ε) (m : ℕ) :
    ∃ N : ℕ, 1 ≤ N ∧ (m : ℝ) ≤ (ε / (8 * (r : ℝ) * ρ)) * (N : ℝ) ∧
      (∀ j : Fin r, m ≤ A.maxVec ρ N j) ∧
      (∀ j : Fin r, |(A.maxVec ρ N j : ℝ) / (N : ℝ) - A.optVec ρ j| <
        ε / (8 * (r : ℝ) * ρ)) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hA.1
  have hρ_pos : 0 < ρ := by linarith
  let δ : ℝ := ε / (8 * (r : ℝ) * ρ)
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have h2 : ∀ᶠ N : ℕ in atTop, (m : ℝ) ≤ δ * (N : ℝ) :=
    (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ((m : ℝ) / δ))).mono
      fun _ hN ↦ (div_le_iff₀' hδ).mp hN
  have h3 : ∀ᶠ N : ℕ in atTop, ∀ j : Fin r, m ≤ A.maxVec ρ N j := by
    rw [Filter.eventually_all]; intro j
    have hypos : 0 < A.optVec ρ j := optVec_pos hA j
    have hlt := ((tendsto_pi_nhds.mp (tendsto_maxVec_div_optVec hA)) j).eventually
      (Ioi_mem_nhds (by linarith : A.optVec ρ j / 2 < A.optVec ρ j))
    have hge : ∀ᶠ N : ℕ in atTop, 2 * (m : ℝ) / A.optVec ρ j ≤ (N : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
    filter_upwards [hlt, hge, eventually_ge_atTop 1] with N hN1 hN2 hN_pos
    have hNp : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    exact_mod_cast (by linarith [(lt_div_iff₀ hNp).mp hN1, (div_le_iff₀ hypos).mp hN2] :
      (m : ℝ) ≤ (A.maxVec ρ N j : ℝ))
  have h4 : ∀ᶠ N : ℕ in atTop, ∀ j : Fin r,
      |(A.maxVec ρ N j : ℝ) / (N : ℝ) - A.optVec ρ j| < δ := by
    rw [Filter.eventually_all]; intro j
    obtain ⟨M, hM⟩ :=
      Metric.tendsto_atTop.mp ((tendsto_pi_nhds.mp (tendsto_maxVec_div_optVec hA)) j) δ hδ
    exact eventually_atTop.mpr ⟨M, fun N hN ↦ by simpa [Real.dist_eq] using hM N hN⟩
  exact ((eventually_ge_atTop 1).and (h2.and (h3.and h4))).exists

private lemma card_high_deg_set_ge {V : Type*} [Fintype V] [DecidableEq V] {ρ g ε : ℝ}
    (hρ : 1 < ρ) (hg : 0 ≤ g) (hε : 0 < ε) {N : ℕ} (hN1 : 1 ≤ N)
    (G : MixedGraph V) {V₁ : Finset V} (hV₁ : V₁.card = N) (hn_2N : 2 * N ≤ Fintype.card V)
    (hn_big : 4 * ρ * (N : ℝ) / ε ≤ (Fintype.card V : ℝ))
    (hdeg : ∀ v : V, (g + ε) * (Fintype.card V : ℝ) ≤ weightedDegree ρ G v) :
    (ε / (8 * ρ)) * (Fintype.card V : ℝ) ≤
      (#((Finset.univ \ V₁).filter fun v ↦
        (g + ε / 2) * (N : ℝ) ≤ weightedDegreeOn ρ G v V₁) : ℝ) := by
  let n : ℕ := Fintype.card V
  let V₂ : Finset V := Finset.univ \ V₁
  let V' : Finset V := V₂.filter fun v ↦ (g + ε / 2) * (N : ℝ) ≤ weightedDegreeOn ρ G v V₁
  have hdisj : Disjoint V₁ V₂ := Finset.disjoint_sdiff
  have hunion : V₁ ∪ V₂ = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ V₁)
  have hV₂_real : (V₂.card : ℝ) = (n : ℝ) - (N : ℝ) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ V₁), Finset.card_univ, hV₁,
      Nat.cast_sub (by omega)]
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hsum_lo : ((g + ε) * (n : ℝ) - ρ * (N : ℝ)) * (N : ℝ) ≤
      ∑ v ∈ V₂, weightedDegreeOn ρ G v V₁ := by
    rw [sum_weightedDegreeOn_comm ρ G V₁ V₂]
    calc ((g + ε) * (n : ℝ) - ρ * (N : ℝ)) * (N : ℝ)
          = ∑ _u ∈ V₁, ((g + ε) * (n : ℝ) - ρ * (N : ℝ)) := by
            rw [Finset.sum_const, hV₁, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ u ∈ V₁, weightedDegreeOn ρ G u V₂ := Finset.sum_le_sum fun u _ ↦ by
            have htot : weightedDegree ρ G u =
                weightedDegreeOn ρ G u V₁ + weightedDegreeOn ρ G u V₂ := by
              rw [← weightedDegreeOn_univ ρ G u, ← hunion,
                weightedDegreeOn_union_disjoint ρ G u hdisj]
            have hle1 : weightedDegreeOn ρ G u V₁ ≤ ρ * (N : ℝ) := by
              simpa [hV₁] using weightedDegreeOn_le_mul_card hρ.le G u V₁
            linarith [hdeg u]
  have h34 : (g + 3 * ε / 4) * ((n : ℝ) - (N : ℝ)) * (N : ℝ) ≤
      ((g + ε) * (n : ℝ) - ρ * (N : ℝ)) * (N : ℝ) := by
    have h4 : 4 * ρ * (N : ℝ) ≤ (n : ℝ) * ε := (div_le_iff₀ hε).mp hn_big
    have hpos : (0 : ℝ) ≤ (g + 3 * ε / 4) * (N : ℝ) := by positivity
    exact mul_le_mul_of_nonneg_right (by nlinarith) hN_pos.le
  have hsum_hi : ∑ v ∈ V₂, weightedDegreeOn ρ G v V₁ ≤
      (g + ε / 2) * (N : ℝ) * ((n : ℝ) - (N : ℝ)) + ρ * (N : ℝ) * (V'.card : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not V₂
      (fun v ↦ (g + ε / 2) * (N : ℝ) ≤ weightedDegreeOn ρ G v V₁)]
    have hhi1 : ∑ v ∈ V', weightedDegreeOn ρ G v V₁ ≤ ρ * (N : ℝ) * (V'.card : ℝ) :=
      (Finset.sum_le_sum fun v _ ↦ by
        simpa [hV₁] using weightedDegreeOn_le_mul_card hρ.le G v V₁).trans
        (by rw [Finset.sum_const, nsmul_eq_mul, mul_comm])
    let Vrem : Finset V := V₂.filter fun v ↦
      ¬ (g + ε / 2) * (N : ℝ) ≤ weightedDegreeOn ρ G v V₁
    have hrem_le : (Vrem.card : ℝ) ≤ (n : ℝ) - (N : ℝ) := by
      rw [← hV₂_real]; exact_mod_cast Finset.card_le_card (Finset.filter_subset _ V₂)
    have hhi2 : ∑ v ∈ Vrem, weightedDegreeOn ρ G v V₁ ≤
        (g + ε / 2) * (N : ℝ) * ((n : ℝ) - (N : ℝ)) :=
      (Finset.sum_le_sum fun v hv ↦ le_of_not_ge (Finset.mem_filter.mp hv).2).trans
        (by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
            exact mul_le_mul_of_nonneg_left hrem_le (by positivity))
    linarith
  have hcancel : (ε / 4) * ((n : ℝ) - (N : ℝ)) ≤ ρ * (V'.card : ℝ) :=
    le_of_mul_le_mul_right (by linarith) hN_pos
  have hhalf : (n : ℝ) / 2 ≤ (n : ℝ) - (N : ℝ) := by
    have : (2 : ℝ) * (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_2N
    linarith
  have hρ_pos : 0 < ρ := by linarith
  have h8 : (ε / 8) * (n : ℝ) ≤ ρ * (V'.card : ℝ) := by nlinarith
  rw [show ε / (8 * ρ) * (n : ℝ) = ((ε / 8) * (n : ℝ)) / ρ by ring]
  exact (div_le_iff₀' hρ_pos).mpr h8

private lemma weightedDegreeOn_le_augment_part {V : Type*} {ρ ε : ℝ} (hρ : 1 < ρ) (hε : 0 < ε)
    (hr : 0 < r) {N : ℕ} (G : MixedGraph V) [DecidableRel G.dir.Adj] [DecidableRel G.Adj]
    (v₀ : V) (W : Finset V) :
    let δ : ℝ := ε / (8 * (r : ℝ) * ρ)
    let w : ℝ :=
      if δ * (N : ℝ) ≤ (#(W.filter fun u ↦ G.dir.Adj v₀ u) : ℝ) then ρ
      else if δ * (N : ℝ) ≤ (#(W.filter fun u ↦ G.dir.Adj u v₀) : ℝ) then ρ
      else if δ * (N : ℝ) ≤ (#(W.filter fun u ↦ G.Adj v₀ u) : ℝ) then 1
      else 0
    weightedDegreeOn ρ G v₀ W ≤ w * (W.card : ℝ) + ε * (N : ℝ) / (4 * (r : ℝ)) := by
  classical
  intro δ w
  let Sout : Finset V := W.filter fun u ↦ G.dir.Adj v₀ u
  let Sin : Finset V := W.filter fun u ↦ G.dir.Adj u v₀
  let Sadj : Finset V := W.filter fun u ↦ G.Adj v₀ u
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hρ_pos : 0 < ρ := by linarith
  have hdir_eq : dirDegreeOn G v₀ W = Sout.card + Sin.card := by
    rw [dirDegreeOn_eq_card_filter G v₀ W]
    have hdisj : Disjoint Sout Sin := Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦
      G.dir_asymm (Finset.mem_filter.mp hu₁).2 (Finset.mem_filter.mp hu₂).2
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1; ext u; simp [Sout, Sin, and_or_left]
  have hadj_eq : undirDegreeOn G v₀ W + dirDegreeOn G v₀ W = Sadj.card := by
    rw [undirDegreeOn_eq_card_filter G v₀ W, dirDegreeOn_eq_card_filter G v₀ W]
    have hdisj : Disjoint (W.filter fun u ↦ G.undir.Adj v₀ u)
        (W.filter fun u ↦ G.dir.Adj v₀ u ∨ G.dir.Adj u v₀) :=
      Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦ (Finset.mem_filter.mp hu₂).2.elim
        (G.not_dir_adj_of_undir_adj (Finset.mem_filter.mp hu₁).2)
        (G.not_dir_adj_symm_of_undir_adj (Finset.mem_filter.mp hu₁).2)
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1; ext u; simp only [Finset.mem_union, Finset.mem_filter, Sadj, G.adj_iff]; tauto
  dsimp only [w]
  split_ifs with h1 h2 h3
  · linarith [weightedDegreeOn_le_mul_card hρ.le G v₀ W,
      show (0 : ℝ) ≤ ε * (N : ℝ) / (4 * (r : ℝ)) by positivity]
  · linarith [weightedDegreeOn_le_mul_card hρ.le G v₀ W,
      show (0 : ℝ) ≤ ε * (N : ℝ) / (4 * (r : ℝ)) by positivity]
  · push Not at h1 h2
    have hdir_lt : (dirDegreeOn G v₀ W : ℝ) < 2 * (δ * (N : ℝ)) := by
      rw [hdir_eq, Nat.cast_add]; linarith
    have hsum_le : (undirDegreeOn G v₀ W : ℝ) + (dirDegreeOn G v₀ W : ℝ) ≤ (W.card : ℝ) := by
      exact_mod_cast undirDegreeOn_add_dirDegreeOn_le_card G v₀ W
    have hscaled : (ρ - 1) * (2 * (δ * (N : ℝ))) ≤ ε * (N : ℝ) / (4 * (r : ℝ)) := by
      have hdiv : 2 * (δ * (N : ℝ)) = (ε * (N : ℝ) / (4 * (r : ℝ))) / ρ := by
        dsimp only [δ]; field_simp; ring
      rw [hdiv]
      have hq : (ρ - 1) / ρ ≤ 1 := (div_le_one hρ_pos).mpr (by linarith)
      have hnn : 0 ≤ ε * (N : ℝ) / (4 * (r : ℝ)) := by positivity
      calc (ρ - 1) * ((ε * (N : ℝ) / (4 * (r : ℝ))) / ρ)
            = ((ρ - 1) / ρ) * (ε * (N : ℝ) / (4 * (r : ℝ))) := by ring
        _ ≤ 1 * (ε * (N : ℝ) / (4 * (r : ℝ))) := mul_le_mul_of_nonneg_right hq hnn
        _ = ε * (N : ℝ) / (4 * (r : ℝ)) := one_mul _
    rw [weightedDegreeOn_def, one_mul]; nlinarith
  · push Not at h3
    have hsum_lt : (undirDegreeOn G v₀ W : ℝ) + (dirDegreeOn G v₀ W : ℝ) < δ * (N : ℝ) := by
      have : (undirDegreeOn G v₀ W : ℝ) + (dirDegreeOn G v₀ W : ℝ) = (Sadj.card : ℝ) := by
        exact_mod_cast hadj_eq
      linarith
    have hmul_eq : ρ * (δ * (N : ℝ)) = ε * (N : ℝ) / (8 * (r : ℝ)) := by
      dsimp only [δ]; field_simp
    have hu0 : (0 : ℝ) ≤ (undirDegreeOn G v₀ W : ℝ) := Nat.cast_nonneg _
    have h84 : ε * (N : ℝ) / (8 * (r : ℝ)) ≤ ε * (N : ℝ) / (4 * (r : ℝ)) := by
      have hnn : 0 ≤ ε * (N : ℝ) / (r : ℝ) := by positivity
      linarith [show ε * (N : ℝ) / (8 * (r : ℝ)) = (1 / 8) * (ε * (N : ℝ) / (r : ℝ)) by ring,
        show ε * (N : ℝ) / (4 * (r : ℝ)) = (1 / 4) * (ε * (N : ℝ) / (r : ℝ)) by ring]
    rw [weightedDegreeOn_def, zero_mul, zero_add]; nlinarith

private lemma augment_copy_of_homogeneous_set {V : Type*} [DecidableEq V] {ρ : ℝ}
    {A : MixedAdjMatrix r} {N m : ℕ} (G : MixedGraph V) [DecidableRel G.dir.Adj]
    [DecidableRel G.Adj] (f : (A.maxMatrixGraph ρ N).Copy G) (cls : Fin r → Fin 4)
    {V'' : Finset V} {v₀ : V}
    (hV''_disj : Disjoint
      ((Finset.univ : Finset (Σ j : Fin r, Fin (A.maxVec ρ N j))).image f) V'')
    (hV''_card : m ≤ V''.card)
    (hdir_out_iff : ∀ v ∈ V'', ∀ p, G.dir.Adj v (f p) ↔ G.dir.Adj v₀ (f p))
    (hdir_in_iff : ∀ v ∈ V'', ∀ p, G.dir.Adj (f p) v ↔ G.dir.Adj (f p) v₀)
    (hadj_iff : ∀ v ∈ V'', ∀ p, G.Adj v (f p) ↔ G.Adj v₀ (f p))
    (hcard_part : ∀ j : Fin r,
      let Wj := (Finset.univ : Finset (Fin (A.maxVec ρ N j))).image (fun a ↦ f ⟨j, a⟩)
      (cls j = 1 → m ≤ {u ∈ Wj | G.dir.Adj v₀ u}.card) ∧
      (cls j = 2 → m ≤ {u ∈ Wj | G.dir.Adj u v₀}.card) ∧
      (cls j = 3 → m ≤ {u ∈ Wj | G.Adj v₀ u}.card) ∧ m ≤ Wj.card) :
    (augmentMatrix A cls).matrixGraph (fun _ ↦ m) ⊑ₘ G := by
  let W : Fin r → Finset V := fun j ↦
    (Finset.univ : Finset (Fin (A.maxVec ρ N j))).image (fun a ↦ f ⟨j, a⟩)
  let V₁ : Finset V := (Finset.univ : Finset (Σ j : Fin r, Fin (A.maxVec ρ N j))).image f
  have hW_disj : ((Finset.univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint W := by
    intro j₁ _ j₂ _ hj
    exact Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ by
      rcases Finset.mem_image.mp hv₁ with ⟨a, -, rfl⟩
      rcases Finset.mem_image.mp hv₂ with ⟨b, -, hab⟩
      exact hj (congrArg Sigma.fst (f.injective hab)).symm
  have hV₁_eq : V₁ = Finset.univ.biUnion W := by
    ext v; simp only [V₁, W, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Sigma.exists]
  let target : Fin r → Finset V := fun j ↦
    if cls j = 1 then (W j).filter fun u ↦ G.dir.Adj v₀ u
    else if cls j = 2 then (W j).filter fun u ↦ G.dir.Adj u v₀
    else if cls j = 3 then (W j).filter fun u ↦ G.Adj v₀ u else W j
  have htarget_sub : ∀ j : Fin r, target j ⊆ W j := fun j ↦ by
    dsimp only [target]; split_ifs <;>
      [exact Finset.filter_subset _ _; exact Finset.filter_subset _ _;
       exact Finset.filter_subset _ _; exact Finset.Subset.rfl]
  have htarget_card : ∀ j : Fin r, m ≤ (target j).card := fun j ↦ by
    obtain ⟨h1, h2, h3, h4⟩ := hcard_part j; dsimp only [target]
    split_ifs with c1 c2 c3 <;> [exact h1 c1; exact h2 c2; exact h3 c3; exact h4]
  choose φ hφ_mem using fun j : Fin r ↦ exists_fin_embedding_of_le_card (target j) (htarget_card j)
  obtain ⟨φlast, hφlast_mem⟩ := exists_fin_embedding_of_le_card V'' hV''_card
  let ψ : (Σ _i : Fin (r + 1), Fin m) → V := fun p ↦
    Fin.lastCases (fun a ↦ φlast a) (fun j a ↦ φ j a) p.1 p.2
  have hψ_mem_W : ∀ (j : Fin r) (a : Fin m), ψ ⟨j.castSucc, a⟩ ∈ W j := fun j a ↦ by
    simpa [ψ] using htarget_sub j (hφ_mem j a)
  have hψ_mem_V₁ : ∀ (j : Fin r) (a : Fin m), ψ ⟨j.castSucc, a⟩ ∈ V₁ := fun j a ↦ by
    rw [hV₁_eq]; exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hψ_mem_W j a⟩
  have hψ_inj : Injective ψ := by
    rintro ⟨i₁, a₁⟩ ⟨i₂, a₂⟩
    refine Fin.lastCases ?_ (fun j₁ ↦ ?_) i₁ <;> refine Fin.lastCases ?_ (fun j₂ ↦ ?_) i₂
    · intro h; simp only [ψ, Fin.lastCases_last] at h
      exact congrArg (Sigma.mk (Fin.last r)) (φlast.injective h)
    · intro h; have h1 : ψ ⟨Fin.last r, a₁⟩ ∈ V'' := by simpa [ψ] using hφlast_mem a₁
      rw [h] at h1; exact (Finset.disjoint_left.mp hV''_disj (hψ_mem_V₁ j₂ a₂) h1).elim
    · intro h; have h2 : ψ ⟨Fin.last r, a₂⟩ ∈ V'' := by simpa [ψ] using hφlast_mem a₂
      rw [← h] at h2; exact (Finset.disjoint_left.mp hV''_disj (hψ_mem_V₁ j₁ a₁) h2).elim
    · intro h
      have hj : j₁ = j₂ := by
        by_contra hne; have h1 := hψ_mem_W j₁ a₁; rw [h] at h1
        exact Finset.disjoint_left.mp (hW_disj (Finset.mem_univ j₁) (Finset.mem_univ j₂) hne)
          h1 (hψ_mem_W j₂ a₂)
      subst hj; simp only [ψ, Fin.lastCases_castSucc] at h
      exact congrArg (Sigma.mk j₁.castSucc) ((φ j₁).injective h)
  rw [isContained_iff_exists_injective]
  refine ⟨ψ, hψ_inj, ?_, ?_⟩
  · rintro ⟨i₁, a₁⟩ ⟨i₂, a₂⟩
    refine Fin.lastCases ?_ (fun j₁ ↦ ?_) i₁ <;> refine Fin.lastCases ?_ (fun j₂ ↦ ?_) i₂
    · rintro ⟨_, hU'⟩; rw [augmentMatrix_U_last_last] at hU'; omega
    · rintro ⟨_, hU'⟩; dsimp only at hU'; rw [augmentMatrix_U_last_castSucc] at hU'
      have hcls : cls j₂ = 3 := by by_contra hne; simp [hne] at hU'
      have hmem : φ j₂ a₂ ∈ (W j₂).filter fun u ↦ G.Adj v₀ u := by
        simpa [target, hcls] using hφ_mem j₂ a₂
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hmem).1 with ⟨b, -, hb⟩
      simpa [ψ, hb] using (hadj_iff (φlast a₁) (hφlast_mem a₁) ⟨j₂, b⟩).mpr
        (hb.symm ▸ (Finset.mem_filter.mp hmem).2)
    · rintro ⟨_, hU'⟩; dsimp only at hU'; rw [augmentMatrix_U_castSucc_last] at hU'
      have hcls : cls j₁ = 3 := by by_contra hne; simp [hne] at hU'
      have hmem : φ j₁ a₁ ∈ (W j₁).filter fun u ↦ G.Adj v₀ u := by
        simpa [target, hcls] using hφ_mem j₁ a₁
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hmem).1 with ⟨b, -, hb⟩
      simpa [ψ, hb] using G.adj_symm ((hadj_iff (φlast a₂) (hφlast_mem a₂) ⟨j₁, b⟩).mpr
        (hb.symm ▸ (Finset.mem_filter.mp hmem).2))
    · rintro ⟨hne', hU'⟩
      have hUA : A.U j₁ j₂ = 1 := by simpa [augmentMatrix] using hU'
      rcases Finset.mem_image.mp (hψ_mem_W j₁ a₁) with ⟨b₁, -, hb₁⟩
      rcases Finset.mem_image.mp (hψ_mem_W j₂ a₂) with ⟨b₂, -, hb₂⟩
      have hne_f : (⟨j₁, b₁⟩ : Σ j : Fin r, Fin (A.maxVec ρ N j)) ≠ ⟨j₂, b₂⟩ := fun heq ↦
        hne' (hψ_inj (hb₁.symm.trans ((congrArg f heq).trans hb₂)))
      have hadj := f.map_undir (u := ⟨j₁, b₁⟩) (u' := ⟨j₂, b₂⟩) ⟨hne_f, hUA⟩
      rwa [hb₁, hb₂] at hadj
  · rintro ⟨i₁, a₁⟩ ⟨i₂, a₂⟩
    refine Fin.lastCases ?_ (fun j₁ ↦ ?_) i₁ <;> refine Fin.lastCases ?_ (fun j₂ ↦ ?_) i₂
    · intro hD'; change (augmentMatrix A cls).D (Fin.last r) (Fin.last r) = 2 at hD'
      rw [augmentMatrix_D_last_last] at hD'; omega
    · intro hD'; change (augmentMatrix A cls).D (Fin.last r) j₂.castSucc = 2 at hD'
      rw [augmentMatrix_D_last_castSucc] at hD'
      have hcls : cls j₂ = 1 := by by_contra hne; simp [hne] at hD'
      have hmem : φ j₂ a₂ ∈ (W j₂).filter fun u ↦ G.dir.Adj v₀ u := by
        simpa [target, hcls] using hφ_mem j₂ a₂
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hmem).1 with ⟨b, -, hb⟩
      simpa [ψ, hb] using (hdir_out_iff (φlast a₁) (hφlast_mem a₁) ⟨j₂, b⟩).mpr
        (hb.symm ▸ (Finset.mem_filter.mp hmem).2)
    · intro hD'; change (augmentMatrix A cls).D j₁.castSucc (Fin.last r) = 2 at hD'
      rw [augmentMatrix_D_castSucc_last] at hD'
      have hcls : cls j₁ = 2 := by by_contra hne; simp [hne] at hD'
      have hmem : φ j₁ a₁ ∈ (W j₁).filter fun u ↦ G.dir.Adj u v₀ := by
        simpa [target, hcls] using hφ_mem j₁ a₁
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hmem).1 with ⟨b, -, hb⟩
      simpa [ψ, hb] using (hdir_in_iff (φlast a₂) (hφlast_mem a₂) ⟨j₁, b⟩).mpr
        (hb.symm ▸ (Finset.mem_filter.mp hmem).2)
    · intro hD'; change (augmentMatrix A cls).D j₁.castSucc j₂.castSucc = 2 at hD'
      have hDA : A.D j₁ j₂ = 2 := by simpa [augmentMatrix] using hD'
      rcases Finset.mem_image.mp (hψ_mem_W j₁ a₁) with ⟨b₁, -, hb₁⟩
      rcases Finset.mem_image.mp (hψ_mem_W j₂ a₂) with ⟨b₂, -, hb₂⟩
      have hdir := f.map_dir (u := ⟨j₁, b₁⟩) (u' := ⟨j₂, b₂⟩) hDA
      rwa [hb₁, hb₂] at hdir

/-- **Augmentation lemma (balanced-blowup form)**: for `1 < ρ`, condensed `A`, `ε > 0`, and any
`m : ℕ`, there exist `N ≥ 1` and `n₀` such that every mixed graph `G` on `n ≥ n₀` vertices with
minimum `ρ`-weighted degree at least `(A.density ρ + ε) * n` containing `A.maxMatrixGraph ρ N`
contains the balanced blowup `B.matrixGraph (fun _ ↦ m)` for some augmentation `B` of `A`. -/
theorem exists_isAugmentation_and_matrixGraph_isContained {ρ : ℝ} (hρ : 1 < ρ)
    {A : MixedAdjMatrix r} (hA : A.IsCondensed ρ) {ε : ℝ} (hε : 0 < ε) (m : ℕ) :
    ∃ N : ℕ, 1 ≤ N ∧ ∃ n₀ : ℕ, ∀ (V : Type*) [Fintype V], n₀ ≤ Fintype.card V →
      ∀ G : MixedGraph V,
        (∀ v : V, (A.density ρ + ε) * (Fintype.card V : ℝ) ≤ weightedDegree ρ G v) →
        A.maxMatrixGraph ρ N ⊑ₘ G →
        ∃ B : MixedAdjMatrix (r + 1), IsAugmentation ρ A B ∧ B.matrixGraph (fun _ ↦ m) ⊑ₘ G := by
  classical
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hA.1
  have hρ_pos : 0 < ρ := by linarith
  let δ : ℝ := ε / (8 * (r : ℝ) * ρ)
  obtain ⟨N, hN1, hN_m, hN_vec, hN_approx⟩ := exists_large_N_for_augmentation hρ hA hε m
  let m' : ℕ := max m 1
  let n₀ : ℕ := max (2 * N)
    (max ⌈4 * ρ * (N : ℝ) / ε⌉₊ ⌈8 * ρ * (4 : ℝ) ^ N * (m' : ℝ) / ε⌉₊)
  refine ⟨N, hN1, n₀, fun V _ hcard G hdeg ⟨f⟩ ↦ ?_⟩
  let W : Fin r → Finset V := fun j ↦
    (Finset.univ : Finset (Fin (A.maxVec ρ N j))).image (fun a ↦ f ⟨j, a⟩)
  let V₁ : Finset V := (Finset.univ : Finset (Σ j : Fin r, Fin (A.maxVec ρ N j))).image f
  let V₂ : Finset V := Finset.univ \ V₁
  have hW_card : ∀ j : Fin r, (W j).card = A.maxVec ρ N j := fun j ↦ by
    rw [Finset.card_image_of_injective _ (fun a b hab ↦
      eq_of_heq (Sigma.mk.inj (f.injective hab)).2), Finset.card_univ, Fintype.card_fin]
  have hW_disj : ((Finset.univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint W := by
    intro j₁ _ j₂ _ hj
    exact Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ by
      rcases Finset.mem_image.mp hv₁ with ⟨a, -, rfl⟩
      rcases Finset.mem_image.mp hv₂ with ⟨b, -, hab⟩
      exact hj (congrArg Sigma.fst (f.injective hab)).symm
  have hV₁_eq : V₁ = Finset.univ.biUnion W := by
    ext v; simp only [V₁, W, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Sigma.exists]
  have hV₁_card : V₁.card = N := by
    rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ,
      A.card_maxMatrixGraph hA.1 ρ N]
  have hn_2N : 2 * N ≤ Fintype.card V := le_trans (le_max_left _ _) hcard
  have hn_big : 4 * ρ * (N : ℝ) / ε ≤ (Fintype.card V : ℝ) :=
    (Nat.le_ceil _).trans (by
      exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hcard)
  have hn_pig : 8 * ρ * (4 : ℝ) ^ N * (m' : ℝ) / ε ≤ (Fintype.card V : ℝ) :=
    (Nat.le_ceil _).trans (by
      exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hcard)
  let V' : Finset V := V₂.filter fun v ↦
    (A.density ρ + ε / 2) * (N : ℝ) ≤ weightedDegreeOn ρ G v V₁
  have hV'_card : (ε / (8 * ρ)) * (Fintype.card V : ℝ) ≤ (V'.card : ℝ) :=
    card_high_deg_set_ge hρ (A.density_nonneg ρ) hε hN1 G hV₁_card hn_2N hn_big hdeg
  let T := (Σ j : Fin r, Fin (A.maxVec ρ N j)) → Fin 4
  let prof : V → T := fun v p ↦
    if G.dir.Adj v (f p) then 1 else if G.dir.Adj (f p) v then 2
    else if G.undir.Adj v (f p) then 3 else 0
  have hT_card : Fintype.card T = 4 ^ N := by
    rw [Fintype.card_fun, Fintype.card_fin, A.card_maxMatrixGraph hA.1 ρ N]
  obtain ⟨c₀, -, hc₀_max⟩ := Finset.exists_max_image (Finset.univ : Finset T)
    (fun c ↦ (V'.filter fun v ↦ prof v = c).card) Finset.univ_nonempty
  let V'' : Finset V := V'.filter fun v ↦ prof v = c₀
  have hV'_le_V'' : V'.card ≤ 4 ^ N * V''.card := by
    calc V'.card = ∑ c ∈ (Finset.univ : Finset T), (V'.filter fun v ↦ prof v = c).card :=
          Finset.card_eq_sum_card_fiberwise fun _ _ ↦ Finset.mem_univ _
      _ ≤ ∑ _c ∈ (Finset.univ : Finset T), V''.card := Finset.sum_le_sum fun c hc ↦ hc₀_max c hc
      _ = 4 ^ N * V''.card := by rw [Finset.sum_const, Finset.card_univ, hT_card, smul_eq_mul]
  have hV''_ge_m' : m' ≤ V''.card := by
    have h4pos : (0 : ℝ) < (4 : ℝ) ^ N := by positivity
    have h1 : (m' : ℝ) * (4 : ℝ) ^ N ≤ (ε / (8 * ρ)) * (Fintype.card V : ℝ) := by
      have hmul : 8 * ρ * (4 : ℝ) ^ N * (m' : ℝ) ≤ (Fintype.card V : ℝ) * ε :=
        (div_le_iff₀ hε).mp hn_pig
      have h8ρ : (0 : ℝ) < 8 * ρ := by positivity
      rw [show ε / (8 * ρ) * (Fintype.card V : ℝ) = (ε * (Fintype.card V : ℝ)) / (8 * ρ) by ring]
      exact (le_div_iff₀ h8ρ).mpr (by linarith)
    have h2 : (V'.card : ℝ) ≤ (4 : ℝ) ^ N * (V''.card : ℝ) := by exact_mod_cast hV'_le_V''
    exact_mod_cast le_of_mul_le_mul_right (by linarith : (m' : ℝ) * (4 : ℝ) ^ N ≤
      (V''.card : ℝ) * (4 : ℝ) ^ N) h4pos
  obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (lt_of_lt_of_le (le_max_right m 1) hV''_ge_m')
  have hprof_eq : ∀ v ∈ V'', ∀ p, prof v p = prof v₀ p := fun v hv p ↦
    congrFun ((Finset.mem_filter.mp hv).2.trans (Finset.mem_filter.mp hv₀).2.symm) p
  have hdir_out_iff : ∀ v ∈ V'', ∀ p, G.dir.Adj v (f p) ↔ G.dir.Adj v₀ (f p) := fun v hv p ↦ by
    have hp := hprof_eq v hv p; dsimp only [prof] at hp; split_ifs at hp <;> simp_all
  have hdir_in_iff : ∀ v ∈ V'', ∀ p, G.dir.Adj (f p) v ↔ G.dir.Adj (f p) v₀ := fun v hv p ↦ by
    have hp := hprof_eq v hv p; dsimp only [prof] at hp
    have hout := hdir_out_iff v hv p
    by_cases h1 : G.dir.Adj v (f p)
    · exact iff_of_false (G.dir_asymm h1) (G.dir_asymm (hout.mp h1))
    · have h1' : ¬ G.dir.Adj v₀ (f p) := mt hout.mpr h1
      simp only [h1, h1', ↓reduceIte] at hp; split_ifs at hp <;> simp_all
  have hadj_iff : ∀ v ∈ V'', ∀ p, G.Adj v (f p) ↔ G.Adj v₀ (f p) := fun v hv p ↦ by
    have hp := hprof_eq v hv p; dsimp only [prof] at hp; rw [G.adj_iff, G.adj_iff]
    split_ifs at hp <;> simp_all
  let Sout : Fin r → Finset V := fun j ↦ (W j).filter fun u ↦ G.dir.Adj v₀ u
  let Sin : Fin r → Finset V := fun j ↦ (W j).filter fun u ↦ G.dir.Adj u v₀
  let Sadj : Fin r → Finset V := fun j ↦ (W j).filter fun u ↦ G.Adj v₀ u
  let cls : Fin r → Fin 4 := fun j ↦
    if δ * (N : ℝ) ≤ ((Sout j).card : ℝ) then 1
    else if δ * (N : ℝ) ≤ ((Sin j).card : ℝ) then 2
    else if δ * (N : ℝ) ≤ ((Sadj j).card : ℝ) then 3
    else 0
  let B : MixedAdjMatrix (r + 1) := augmentMatrix A cls
  have hB_aug : IsAugmentation ρ A B := by
    refine ⟨augmentMatrix_U_last_last A cls, (augmentMatrix_restrict A cls).symm, hA, ?_⟩
    have hv₀_deg : (A.density ρ + ε / 2) * (N : ℝ) ≤ weightedDegreeOn ρ G v₀ V₁ :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hv₀).1).2
    have hpart_le : ∀ j : Fin r,
        weightedDegreeOn ρ G v₀ (W j) ≤
          B.symWeightedMat ρ (Fin.last r) j.castSucc * (A.maxVec ρ N j : ℝ) +
            ε * (N : ℝ) / (4 * (r : ℝ)) := fun j ↦ by
      have hstep := weightedDegreeOn_le_augment_part hρ hε hA.1 (N := N) G v₀ (W j)
      have hsym : B.symWeightedMat ρ (Fin.last r) j.castSucc =
          if δ * (N : ℝ) ≤ ((Sout j).card : ℝ) then ρ
          else if δ * (N : ℝ) ≤ ((Sin j).card : ℝ) then ρ
          else if δ * (N : ℝ) ≤ ((Sadj j).card : ℝ) then 1
          else 0 := by
        dsimp only [B]; rw [augmentMatrix_symWeightedMat_last_castSucc]; dsimp only [cls]
        by_cases h1 : δ * (N : ℝ) ≤ ((Sout j).card : ℝ)
        · simp [h1]
        · by_cases h2 : δ * (N : ℝ) ≤ ((Sin j).card : ℝ)
          · simp [h1, h2]
          · by_cases h3 : δ * (N : ℝ) ≤ ((Sadj j).card : ℝ) <;> simp [h1, h2, h3]
      rw [hsym, ← hW_card j]; exact hstep
    have hsum_deg : weightedDegreeOn ρ G v₀ V₁ ≤
        (∑ j : Fin r, B.symWeightedMat ρ (Fin.last r) j.castSucc * (A.maxVec ρ N j : ℝ)) +
          ε * (N : ℝ) / 4 := by
      rw [hV₁_eq, weightedDegreeOn_biUnion_disjoint ρ G v₀ Finset.univ W hW_disj]
      calc ∑ j : Fin r, weightedDegreeOn ρ G v₀ (W j)
            ≤ ∑ j : Fin r, (B.symWeightedMat ρ (Fin.last r) j.castSucc * (A.maxVec ρ N j : ℝ) +
                ε * (N : ℝ) / (4 * (r : ℝ))) := Finset.sum_le_sum fun j _ ↦ hpart_le j
        _ = (∑ j : Fin r, B.symWeightedMat ρ (Fin.last r) j.castSucc * (A.maxVec ρ N j : ℝ)) +
              ε * (N : ℝ) / 4 := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]; congr 1; field_simp
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
    have hdiv : A.density ρ + ε / 4 ≤
        ∑ j : Fin r, B.symWeightedMat ρ (Fin.last r) j.castSucc *
          ((A.maxVec ρ N j : ℝ) / (N : ℝ)) := by
      have hrew : (∑ j : Fin r, B.symWeightedMat ρ (Fin.last r) j.castSucc *
            ((A.maxVec ρ N j : ℝ) / (N : ℝ))) * (N : ℝ) =
          ∑ j : Fin r, B.symWeightedMat ρ (Fin.last r) j.castSucc * (A.maxVec ρ N j : ℝ) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by field_simp
      exact le_of_mul_le_mul_right (by linarith) hN_pos
    have herr : (∑ j : Fin r, B.symWeightedMat ρ (Fin.last r) j.castSucc *
          ((A.maxVec ρ N j : ℝ) / (N : ℝ))) -
        (∑ j : Fin r, B.symWeightedMat ρ (Fin.last r) j.castSucc * A.optVec ρ j) ≤ ε / 8 := by
      rw [← Finset.sum_sub_distrib]
      calc ∑ j : Fin r, (B.symWeightedMat ρ (Fin.last r) j.castSucc *
              ((A.maxVec ρ N j : ℝ) / (N : ℝ)) -
            B.symWeightedMat ρ (Fin.last r) j.castSucc * A.optVec ρ j)
            ≤ ∑ _j : Fin r, ρ * δ := Finset.sum_le_sum fun j _ ↦ by
              rw [← mul_sub]
              exact (mul_le_mul_of_nonneg_left (abs_lt.mp (hN_approx j)).2.le
                (B.symWeightedMat_nonneg hρ_pos.le (Fin.last r) j.castSucc)).trans
                (mul_le_mul_of_nonneg_right (B.symWeightedMat_le hρ.le (Fin.last r) j.castSucc)
                  (by positivity))
        _ = ε / 8 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            dsimp only [δ]; field_simp
    linarith
  have hV''_disj : Disjoint V₁ V'' :=
    Finset.disjoint_sdiff.mono_right ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
  have hcard_part : ∀ j : Fin r,
      (cls j = 1 → m ≤ (Sout j).card) ∧ (cls j = 2 → m ≤ (Sin j).card) ∧
      (cls j = 3 → m ≤ (Sadj j).card) ∧ m ≤ (W j).card := fun j ↦ by
    refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_, fun h3 ↦ ?_, by rw [hW_card j]; exact hN_vec j⟩
    · have hle : δ * (N : ℝ) ≤ ((Sout j).card : ℝ) := by
        dsimp only [cls] at h1
        split_ifs at h1 with hc <;> [exact hc; contradiction; contradiction; contradiction]
      exact_mod_cast hN_m.trans hle
    · have hle : δ * (N : ℝ) ≤ ((Sin j).card : ℝ) := by
        dsimp only [cls] at h2
        split_ifs at h2 with hc1 hc2 <;> [contradiction; exact hc2; contradiction; contradiction]
      exact_mod_cast hN_m.trans hle
    · have hle : δ * (N : ℝ) ≤ ((Sadj j).card : ℝ) := by
        dsimp only [cls] at h3
        split_ifs at h3 with hc1 hc2 hc3 <;>
          [contradiction; contradiction; exact hc3; contradiction]
      exact_mod_cast hN_m.trans hle
  exact ⟨B, hB_aug, augment_copy_of_homogeneous_set G f cls hV''_disj
    (le_trans (le_max_left m 1) hV''_ge_m') hdir_out_iff hdir_in_iff hadj_iff hcard_part⟩

/-- **Augmentation lemma (maximal-blowup form)**: under the same hypotheses, there exists an
augmentation `B` of `A` such that `B.maxMatrixGraph ρ m ⊑ₘ G`. -/
theorem exists_isAugmentation_and_isContained {ρ : ℝ} (hρ : 1 < ρ)
    {A : MixedAdjMatrix r} (hA : A.IsCondensed ρ) {ε : ℝ} (hε : 0 < ε) (m : ℕ) :
    ∃ N : ℕ, 1 ≤ N ∧ ∃ n₀ : ℕ, ∀ (V : Type*) [Fintype V], n₀ ≤ Fintype.card V →
      ∀ G : MixedGraph V,
        (∀ v : V, (A.density ρ + ε) * (Fintype.card V : ℝ) ≤ weightedDegree ρ G v) →
        A.maxMatrixGraph ρ N ⊑ₘ G →
        ∃ B : MixedAdjMatrix (r + 1), IsAugmentation ρ A B ∧ B.maxMatrixGraph ρ m ⊑ₘ G := by
  obtain ⟨N, hN1, n₀, hstep⟩ := exists_isAugmentation_and_matrixGraph_isContained hρ hA hε m
  refine ⟨N, hN1, n₀, fun V _ hcard G hdeg hcont ↦ ?_⟩
  obtain ⟨B, hB_aug, hB_mat⟩ := hstep V hcard G hdeg hcont
  exact ⟨B, hB_aug,
    (B.maxMatrixGraph_isContained_matrixGraph_const (Nat.succ_pos r) ρ m).trans hB_mat⟩

end AugmentationLemma

section SequentialContainment
variable {r : ℕ}

/-- A mixed adjacency matrix `A` is **contained in a sequence** `G` of mixed graphs with respect to
`ρ` if for every `m ≥ 1`, some term `G k` contains `A.maxMatrixGraph ρ m`. -/
def IsContainedInSeq (A : MixedAdjMatrix r) (ρ : ℝ) {v : ℕ → ℕ}
    (G : (k : ℕ) → MixedGraph (Fin (v k))) : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ k : ℕ, A.maxMatrixGraph ρ m ⊑ₘ G k

lemma isContainedInSeq_def (A : MixedAdjMatrix r) (ρ : ℝ) {v : ℕ → ℕ}
    (G : (k : ℕ) → MixedGraph (Fin (v k))) :
    A.IsContainedInSeq ρ G = ∀ m : ℕ, 1 ≤ m → ∃ k : ℕ, A.maxMatrixGraph ρ m ⊑ₘ G k := rfl

@[grind =] theorem isContainedInSeq_iff {A : MixedAdjMatrix r} {ρ : ℝ} {v : ℕ → ℕ}
    {G : (k : ℕ) → MixedGraph (Fin (v k))} :
    A.IsContainedInSeq ρ G ↔ ∀ m : ℕ, 1 ≤ m → ∃ k : ℕ, A.maxMatrixGraph ρ m ⊑ₘ G k := .rfl

/-- **Three-way equivalence for sequential containment** of a condensed matrix `A`. -/
theorem isContainedInSeq_tfae {A : MixedAdjMatrix r} {ρ : ℝ} (hA : A.IsCondensed ρ) {v : ℕ → ℕ}
    (G : (k : ℕ) → MixedGraph (Fin (v k))) :
    [A.IsContainedInSeq ρ G,
      ∃ m : ℕ → ℕ, StrictMono m ∧ ∀ i : ℕ, ∃ k : ℕ, A.maxMatrixGraph ρ (m i) ⊑ₘ G k,
      ∀ t : ℕ, 1 ≤ t → ∃ k : ℕ, A.matrixGraph (fun _ ↦ t) ⊑ₘ G k].TFAE := by
  tfae_have 1 → 2 := fun h ↦
    ⟨fun i ↦ i + 1, strictMono_id.add_const 1, fun i ↦ h (i + 1) (Nat.succ_pos i)⟩
  tfae_have 2 → 3 := by
    rintro ⟨m, hm_mono, hm⟩ t _
    obtain ⟨M, hM⟩ := eventually_atTop.mp
      (eventually_matrixGraph_const_isContained_maxMatrixGraph hA t)
    obtain ⟨k, hk⟩ := hm M
    exact ⟨k, (hM (m M) (hm_mono.id_le M)).trans hk⟩
  tfae_have 3 → 1 := fun h m hm ↦ by
    obtain ⟨k, hk⟩ := h m hm
    exact ⟨k, (A.maxMatrixGraph_isContained_matrixGraph_const hA.1 ρ m).trans hk⟩
  tfae_finish

/-- Equivalence between `IsContainedInSeq` and containment along a strictly increasing sequence. -/
theorem isContainedInSeq_iff_exists_strictMono {A : MixedAdjMatrix r} {ρ : ℝ}
    (hA : A.IsCondensed ρ) {v : ℕ → ℕ} {G : (k : ℕ) → MixedGraph (Fin (v k))} :
    A.IsContainedInSeq ρ G ↔
      ∃ m : ℕ → ℕ, StrictMono m ∧ ∀ i : ℕ, ∃ k : ℕ, A.maxMatrixGraph ρ (m i) ⊑ₘ G k :=
  (isContainedInSeq_tfae hA G).out 1 2

/-- Equivalence between `IsContainedInSeq` and containment of all balanced blowups. -/
theorem isContainedInSeq_iff_forall_matrixGraph_const {A : MixedAdjMatrix r} {ρ : ℝ}
    (hA : A.IsCondensed ρ) {v : ℕ → ℕ} {G : (k : ℕ) → MixedGraph (Fin (v k))} :
    A.IsContainedInSeq ρ G ↔
      ∀ t : ℕ, 1 ≤ t → ∃ k : ℕ, A.matrixGraph (fun _ ↦ t) ⊑ₘ G k :=
  (isContainedInSeq_tfae hA G).out 1 3

/-- Sequential containment passes from any subsequence to the ambient sequence. -/
theorem IsContainedInSeq.of_comp {A : MixedAdjMatrix r} {ρ : ℝ} {v : ℕ → ℕ}
    {G : (k : ℕ) → MixedGraph (Fin (v k))} {φ : ℕ → ℕ}
    (h : A.IsContainedInSeq ρ (fun j ↦ G (φ j))) : A.IsContainedInSeq ρ G := fun m hm ↦ by
  obtain ⟨j, hj⟩ := h m hm; exact ⟨φ j, hj⟩

/-- `zeroOne` is contained in any sequence of mixed graphs whose vertex counts tend to infinity. -/
theorem isContainedInSeq_zeroOne (ρ : ℝ) {v : ℕ → ℕ} (hv : Tendsto v atTop atTop)
    (G : (k : ℕ) → MixedGraph (Fin (v k))) : zeroOne.IsContainedInSeq ρ G := by
  rw [isContainedInSeq_iff_forall_matrixGraph_const (isCondensed_of_size_one zeroOne ρ)]
  intro t _
  obtain ⟨k, hk⟩ := (hv.eventually (eventually_ge_atTop t)).exists
  have hempty : empty (Fin t) ⊑ₘ G k := isContained_iff_exists_injective.mpr
    ⟨Fin.castLE hk, Fin.castLE_injective hk, fun _ _ h ↦ h.elim, fun _ _ h ↦ h.elim⟩
  exact ⟨k, (matrixGraphZeroOneIsoEmpty t).isContained.trans hempty⟩

/-- If every `G k` is `ℱ`-free and condensed `A` is contained in `G`, then `A` is `ℱ`-free. -/
theorem isFamilyFree_of_isContainedInSeq {ι : Type*} {U : ι → Type*}
    {ℱ : (i : ι) → MixedGraph (U i)} {A : MixedAdjMatrix r} {ρ : ℝ} (hA : A.IsCondensed ρ)
    {v : ℕ → ℕ} {G : (k : ℕ) → MixedGraph (Fin (v k))}
    (hfree : ∀ k, Papers.arxiv_2210_12888.IsFamilyFree ℱ (G k))
    (hcont : A.IsContainedInSeq ρ G) : A.IsFamilyFree ℱ := by
  intro t ht i hFi
  obtain ⟨k, hk⟩ := (isContainedInSeq_iff_forall_matrixGraph_const hA).mp hcont t ht
  exact hfree k i (hFi.trans hk)

/-- If every `G k` is `F`-free and condensed `A` is contained in `G`, then `A` is `F`-free. -/
theorem isFree_of_isContainedInSeq {W : Type*} {F : MixedGraph W} {A : MixedAdjMatrix r} {ρ : ℝ}
    (hA : A.IsCondensed ρ) {v : ℕ → ℕ} {G : (k : ℕ) → MixedGraph (Fin (v k))}
    (hfree : ∀ k, F.Free (G k)) (hcont : A.IsContainedInSeq ρ G) : A.IsFree F :=
  (A.isFamilyFree_unit F).mp (isFamilyFree_of_isContainedInSeq hA
    (fun k ↦ (Papers.arxiv_2210_12888.isFamilyFree_unit).mpr (hfree k)) hcont)

/-- Non-vacuity witness: `zeroOne` is contained in `fun k ↦ empty (Fin k)`. -/
theorem isContainedInSeq_zeroOne_empty (ρ : ℝ) :
    zeroOne.IsContainedInSeq ρ (fun k ↦ empty (Fin k)) := isContainedInSeq_zeroOne ρ tendsto_id _

private lemma edgeCount_complete_fin_two :
    (ofSimpleGraph (⊤ : SimpleGraph (Fin 2))).edgeCount = 1 := by
  rw [edgeCount_ofSimpleGraph, undirEdgeCount_ofSimpleGraph,
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]; norm_num

/-- Non-tautology witness: `cliqueOne` is not contained in `fun k ↦ empty (Fin k)`. -/
theorem not_isContainedInSeq_cliqueOne_empty (ρ : ℝ) :
    ¬ cliqueOne.IsContainedInSeq ρ (fun k ↦ empty (Fin k)) := by
  intro h
  obtain ⟨k, hk⟩ := (isContainedInSeq_iff_forall_matrixGraph_const
    (isCondensed_of_size_one cliqueOne ρ)).mp h 2 (by norm_num)
  have hle := hk.edgeCount_le
  rw [(matrixGraphCliqueOneIsoComplete 2).edgeCount_eq, edgeCount_complete_fin_two,
    edgeCount_empty] at hle; omega

end SequentialContainment

end MixedAdjMatrix

end Papers.arxiv_2210_12888
