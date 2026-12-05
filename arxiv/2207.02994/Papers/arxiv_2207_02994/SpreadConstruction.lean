module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuan Gao, Siman Yang, "Some results on
   locally repairable codes with minimum distance $7$ and locality $2$", arXiv:2207.02994 (v1),
   https://arxiv.org/abs/2207.02994. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Projectivization.Spread
public import Papers.arxiv_2207_02994.Preliminaries

import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Parity-Check Characterization and Spread Existence for $(3L, 2L - 4, 7, 2)_q$ LRCs

This module formalizes the Section 3.3 parity-check block characterization and spread existence
foundations from Yuan Gao and Siman Yang, *Some results on locally repairable codes with minimum
distance $7$ and locality $2$* (`arXiv:2207.02994v1`).

## Main declarations

* `Papers.arxiv_2207_02994.blockZeroVec`, `Papers.arxiv_2207_02994.blockChoiceVec`:
  block difference vectors
  $\boldsymbol{u}_0^{(i)} = \boldsymbol{u}_1^{(i)} - \boldsymbol{u}_2^{(i)}$ and block choice
  vectors $\boldsymbol{u}_a^{(i)}$ for $a \in \{0, 1, 2\}$.
* `Papers.arxiv_2207_02994.SatisfiesParityBlockConditions`: conditions **C.1**, **C.2**, and
  **C.3** characterizing parity-check matrices of $(3L, 2L - 4, 7 \le d \le 8, 2)_q$ LRCs with
  disjoint local repair groups.
* `Papers.arxiv_2207_02994.constructionParityMatrix`,
  `Papers.arxiv_2207_02994.constructionParityMatrix_checkedBy_params`,
  `Papers.arxiv_2207_02994.exists_parityBlockConditions_of_lrc_d7_or_8_r2`,
  `Papers.arxiv_2207_02994.exists_lrc_d7_or_8_r2_iff`: equivalence between existence of a
  $(3L, 2L - 4, 7 \le d \le 8, 2)_q$ LRC with disjoint local repair groups and existence of a
  sequence satisfying **C.1**--**C.3**.
* `Papers.arxiv_2207_02994.bu_spread_exists`,
  `Papers.arxiv_2207_02994.two_spread_fin_four`: existence of $t$-spreads in $\mathbb{F}_q^m$
  and $2$-spreads of size $q^2 + 1$ in $\mathbb{F}_q^4$.

## Source correspondence

* `Engversion,d=7,r=2.tex` (`arXiv:2207.02994v1`):
  * `\label{lem5}` (L654--772): `Papers.arxiv_2207_02994.SatisfiesParityBlockConditions`,
    `Papers.arxiv_2207_02994.constructionParityMatrix`,
    `Papers.arxiv_2207_02994.constructionParityMatrix_checkedBy_params`,
    `Papers.arxiv_2207_02994.exists_parityBlockConditions_of_lrc_d7_or_8_r2`,
    `Papers.arxiv_2207_02994.exists_lrc_d7_or_8_r2_iff`.
  * `\label{lem7}` (L789--792): `Papers.arxiv_2207_02994.bu_spread_exists`.
  * `\label{cor2}` (L802--805): `Papers.arxiv_2207_02994.two_spread_fin_four`.

## Formalization Notes

None.
-/

public section

open scoped Matrix
open TauCeti InformationTheory
open PaperLib.InformationTheory.Coding (wordSupport mem_wordSupport card_wordSupport)

namespace Papers.arxiv_2207_02994

/-! ### 1. Parity-Check Matrix Block Characterization (Lemma 5) -/

section ParityBlockCharacterization

variable {F : Type*} [Field F] {L : ℕ}

/-- Difference vector `u₀^(i) := u₁^(i) - u₂^(i)` for block `i`. -/
@[expose] def blockZeroVec (u₁ u₂ : Fin L → (Fin 4 → F)) (i : Fin L) : Fin 4 → F :=
  u₁ i - u₂ i

/-- Definition of `blockZeroVec`. -/
theorem blockZeroVec_def (u₁ u₂ : Fin L → (Fin 4 → F)) (i : Fin L) :
    blockZeroVec u₁ u₂ i = u₁ i - u₂ i :=
  rfl

/-- Evaluation of `blockZeroVec` on coordinates. -/
@[simp, grind =]
theorem blockZeroVec_apply (u₁ u₂ : Fin L → (Fin 4 → F)) (i : Fin L) (s : Fin 4) :
    blockZeroVec u₁ u₂ i s = u₁ i s - u₂ i s :=
  rfl

/-- Block choice vector `u_a^(i)` indexed by `a : Fin 3`, where `0 ↦ u₁ i - u₂ i`, `1 ↦ u₁ i`,
and `2 ↦ u₂ i`. -/
@[expose] def blockChoiceVec (u₁ u₂ : Fin L → (Fin 4 → F)) (a : Fin 3) (i : Fin L) : Fin 4 → F :=
  match a with
  | 0 => u₁ i - u₂ i
  | 1 => u₁ i
  | 2 => u₂ i

/-- Definition of `blockChoiceVec`. -/
theorem blockChoiceVec_def (u₁ u₂ : Fin L → (Fin 4 → F)) (a : Fin 3) (i : Fin L) :
    blockChoiceVec u₁ u₂ a i =
      match a with
      | 0 => u₁ i - u₂ i
      | 1 => u₁ i
      | 2 => u₂ i :=
  rfl

@[simp, grind =]
theorem blockChoiceVec_zero (u₁ u₂ : Fin L → (Fin 4 → F)) (i : Fin L) :
    blockChoiceVec u₁ u₂ 0 i = u₁ i - u₂ i :=
  rfl

@[simp, grind =]
theorem blockChoiceVec_one (u₁ u₂ : Fin L → (Fin 4 → F)) (i : Fin L) :
    blockChoiceVec u₁ u₂ 1 i = u₁ i :=
  rfl

@[simp, grind =]
theorem blockChoiceVec_two (u₁ u₂ : Fin L → (Fin 4 → F)) (i : Fin L) :
    blockChoiceVec u₁ u₂ 2 i = u₂ i :=
  rfl

/-- Conditions **C.1**, **C.2**, and **C.3** on a sequence of vector pairs `(u₁ i, u₂ i)` in
`Fin 4 → F` (`i : Fin L`). -/
def SatisfiesParityBlockConditions (u₁ u₂ : Fin L → (Fin 4 → F)) : Prop :=
  (∀ i : Fin L, Module.finrank F (Submodule.span F ({u₁ i, u₂ i} : Set (Fin 4 → F))) = 2) ∧
  (∀ i j : Fin L, i < j →
    Submodule.span F ({u₁ i, u₂ i} : Set (Fin 4 → F)) ⊓
      Submodule.span F ({u₁ j, u₂ j} : Set (Fin 4 → F)) = ⊥) ∧
  (∀ i j t : Fin L, i < j → j < t → ∀ a b c : Fin 3,
    Module.finrank F
      (Submodule.span F
        ({blockChoiceVec u₁ u₂ a i, blockChoiceVec u₁ u₂ b j,
          blockChoiceVec u₁ u₂ c t} : Set (Fin 4 → F))) = 3)

/-- Logical characterization of `SatisfiesParityBlockConditions`. -/
@[simp, grind =]
theorem satisfiesParityBlockConditions_iff {u₁ u₂ : Fin L → (Fin 4 → F)} :
    SatisfiesParityBlockConditions u₁ u₂ ↔
      (∀ i : Fin L, Module.finrank F (Submodule.span F ({u₁ i, u₂ i} : Set (Fin 4 → F))) = 2) ∧
      (∀ i j : Fin L, i < j →
        Submodule.span F ({u₁ i, u₂ i} : Set (Fin 4 → F)) ⊓
          Submodule.span F ({u₁ j, u₂ j} : Set (Fin 4 → F)) = ⊥) ∧
      (∀ i j t : Fin L, i < j → j < t → ∀ a b c : Fin 3,
        Module.finrank F
          (Submodule.span F
            ({blockChoiceVec u₁ u₂ a i, blockChoiceVec u₁ u₂ b j,
              blockChoiceVec u₁ u₂ c t} : Set (Fin 4 → F))) = 3) :=
  Iff.rfl

/-- Definitional expansion of `SatisfiesParityBlockConditions`. -/
theorem satisfiesParityBlockConditions_def (u₁ u₂ : Fin L → (Fin 4 → F)) :
    SatisfiesParityBlockConditions u₁ u₂ =
      ((∀ i : Fin L, Module.finrank F (Submodule.span F ({u₁ i, u₂ i} : Set (Fin 4 → F))) = 2) ∧
      (∀ i j : Fin L, i < j →
        Submodule.span F ({u₁ i, u₂ i} : Set (Fin 4 → F)) ⊓
          Submodule.span F ({u₁ j, u₂ j} : Set (Fin 4 → F)) = ⊥) ∧
      (∀ i j t : Fin L, i < j → j < t → ∀ a b c : Fin 3,
        Module.finrank F
          (Submodule.span F
            ({blockChoiceVec u₁ u₂ a i, blockChoiceVec u₁ u₂ b j,
              blockChoiceVec u₁ u₂ c t} : Set (Fin 4 → F))) = 3)) :=
  iff_iff_eq.mp satisfiesParityBlockConditions_iff

theorem SatisfiesParityBlockConditions.finrank_block {u₁ u₂ : Fin L → (Fin 4 → F)}
    (h : SatisfiesParityBlockConditions u₁ u₂) (i : Fin L) :
    Module.finrank F (Submodule.span F ({u₁ i, u₂ i} : Set (Fin 4 → F))) = 2 :=
  (satisfiesParityBlockConditions_iff.mp h).1 i

theorem SatisfiesParityBlockConditions.inf_eq_bot {u₁ u₂ : Fin L → (Fin 4 → F)}
    (h : SatisfiesParityBlockConditions u₁ u₂) {i j : Fin L} (hij : i < j) :
    Submodule.span F ({u₁ i, u₂ i} : Set (Fin 4 → F)) ⊓
      Submodule.span F ({u₁ j, u₂ j} : Set (Fin 4 → F)) = ⊥ :=
  (satisfiesParityBlockConditions_iff.mp h).2.1 i j hij

theorem SatisfiesParityBlockConditions.finrank_triple {u₁ u₂ : Fin L → (Fin 4 → F)}
    (h : SatisfiesParityBlockConditions u₁ u₂) {i j t : Fin L} (hij : i < j) (hjt : j < t)
    (a b c : Fin 3) :
    Module.finrank F
      (Submodule.span F
        ({blockChoiceVec u₁ u₂ a i, blockChoiceVec u₁ u₂ b j,
          blockChoiceVec u₁ u₂ c t} : Set (Fin 4 → F))) = 3 :=
  (satisfiesParityBlockConditions_iff.mp h).2.2 i j t hij hjt a b c

/-- Parity-check matrix `H` of size `(L + 4) × 3L` associated to `(u₁, u₂)` with `L` disjoint
locality-`2` repair groups. -/
@[expose] def constructionParityMatrix (u₁ u₂ : Fin L → (Fin 4 → F)) :
    Matrix (Fin L ⊕ Fin 4) (Fin L × Fin 3) F :=
  disjointRepairParityMatrix L 2 4 (fun i a ↦ if a = 0 then u₁ i else u₂ i)

/-- Definitional expansion of `constructionParityMatrix`. -/
theorem constructionParityMatrix_def (u₁ u₂ : Fin L → (Fin 4 → F)) :
    constructionParityMatrix u₁ u₂ =
      disjointRepairParityMatrix L 2 4 (fun i a ↦ if a = 0 then u₁ i else u₂ i) :=
  rfl

@[simp]
theorem constructionParityMatrix_inl (u₁ u₂ : Fin L → (Fin 4 → F))
    (t' t : Fin L) (a : Fin 3) :
    constructionParityMatrix u₁ u₂ (Sum.inl t') (t, a) = if t' = t then 1 else 0 :=
  disjointRepairParityMatrix_inl L 2 4 (fun i a ↦ if a = 0 then u₁ i else u₂ i) t' t a

@[simp]
theorem constructionParityMatrix_inr_zero (u₁ u₂ : Fin L → (Fin 4 → F))
    (s : Fin 4) (t : Fin L) :
    constructionParityMatrix u₁ u₂ (Sum.inr s) (t, 0) = u₁ t s := by
  have h0 : (0 : Fin 3) = Fin.castSucc (0 : Fin 2) := rfl
  rw [constructionParityMatrix_def, h0, disjointRepairParityMatrix_inr_castSucc]
  simp

@[simp]
theorem constructionParityMatrix_inr_one (u₁ u₂ : Fin L → (Fin 4 → F))
    (s : Fin 4) (t : Fin L) :
    constructionParityMatrix u₁ u₂ (Sum.inr s) (t, 1) = u₂ t s := by
  have h1 : (1 : Fin 3) = Fin.castSucc (1 : Fin 2) := rfl
  rw [constructionParityMatrix_def, h1, disjointRepairParityMatrix_inr_castSucc]
  simp

@[simp]
theorem constructionParityMatrix_inr_two (u₁ u₂ : Fin L → (Fin 4 → F))
    (s : Fin 4) (t : Fin L) :
    constructionParityMatrix u₁ u₂ (Sum.inr s) (t, 2) = 0 := by
  have h2 : (2 : Fin 3) = Fin.last 2 := rfl
  rw [constructionParityMatrix_def, h2, disjointRepairParityMatrix_inr_last]

private lemma range_fin_two {α : Type*} (v₁ v₂ : α) :
    Set.range ![v₁, v₂] = ({v₁, v₂} : Set α) := by
  ext x
  simp only [Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff, Set.mem_singleton_iff,
    Matrix.cons_val_zero, Matrix.cons_val_one, eq_comm]

private lemma range_fin_three {α : Type*} (v₁ v₂ v₃ : α) :
    Set.range ![v₁, v₂, v₃] = ({v₁, v₂, v₃} : Set α) := by
  ext x
  simp only [Set.mem_range, Fin.exists_fin_succ, IsEmpty.exists_iff, or_false, Set.mem_insert_iff,
    Set.mem_singleton_iff, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_fin_one,
    eq_comm]

private lemma linearCombination_pair_eq_zero_of_finrank_eq_two
    {V : Type*} [AddCommGroup V] [Module F V] {v₁ v₂ : V}
    (h : Module.finrank F (Submodule.span F ({v₁, v₂} : Set V)) = 2)
    {c₁ c₂ : F} (hc : c₁ • v₁ + c₂ • v₂ = 0) :
    c₁ = 0 ∧ c₂ = 0 := by
  classical
  have hpair : ∀ x y : V, Module.finrank F (Submodule.span F ({x, y} : Set V)) = 2 →
      ∀ a b : F, a • x + b • y = 0 → a = 0 := by
    intro x y hxy a b hab
    by_contra ha0
    have hx_mem : x ∈ Submodule.span F ({y} : Set V) := by
      have hax : a • x = -(b • y) := eq_neg_of_add_eq_zero_left hab
      have h1 : x = (-a⁻¹ * b) • y := by
        calc
          x = (a⁻¹ * a) • x := by rw [inv_mul_cancel₀ ha0, one_smul]
          _ = a⁻¹ • (a • x) := mul_smul _ _ _
          _ = a⁻¹ • (-(b • y)) := by rw [hax]
          _ = (-a⁻¹ * b) • y := by rw [smul_neg, ← mul_smul, ← neg_smul, neg_mul]
      rw [h1]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton y))
    have hsub : Submodule.span F ({x, y} : Set V) ≤ Submodule.span F ({y} : Set V) := by
      rw [Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨hx_mem, Submodule.subset_span (Set.mem_singleton y)⟩
    have hle := Submodule.finrank_mono hsub
    have hy1 : Module.finrank F (Submodule.span F ({y} : Set V)) ≤ 1 := by
      have hr : Set.range ![y] = ({y} : Set V) := by
        ext z
        simp only [Set.mem_range, Fin.exists_fin_one, Matrix.cons_val_zero,
          Set.mem_singleton_iff, eq_comm]
      rw [← hr]
      refine (finrank_span_le_card (Set.range ![y])).trans ?_
      rw [Set.toFinset_range]
      exact Finset.card_image_le.trans (by simp)
    omega
  refine ⟨hpair v₁ v₂ h c₁ c₂ hc, ?_⟩
  rw [Set.pair_comm] at h
  rw [add_comm] at hc
  exact hpair v₂ v₁ h c₂ c₁ hc

private lemma linearCombination_triple_eq_zero_of_finrank_eq_three
    {V : Type*} [AddCommGroup V] [Module F V] {v₁ v₂ v₃ : V}
    (h : Module.finrank F (Submodule.span F ({v₁, v₂, v₃} : Set V)) = 3)
    {c₁ c₂ c₃ : F} (hc : c₁ • v₁ + c₂ • v₂ + c₃ • v₃ = 0) :
    c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 := by
  classical
  have htri : ∀ x y z : V, Module.finrank F (Submodule.span F ({x, y, z} : Set V)) = 3 →
      ∀ a b c : F, a • x + b • y + c • z = 0 → a = 0 := by
    intro x y z hxyz a b c habc
    by_contra ha0
    have hx_mem : x ∈ Submodule.span F ({y, z} : Set V) := by
      have hax : a • x = -(b • y + c • z) :=
        eq_neg_of_add_eq_zero_left (by simpa [add_assoc] using habc)
      have h1 : x = (-a⁻¹ * b) • y + (-a⁻¹ * c) • z := by
        calc
          x = (a⁻¹ * a) • x := by rw [inv_mul_cancel₀ ha0, one_smul]
          _ = a⁻¹ • (a • x) := mul_smul _ _ _
          _ = a⁻¹ • (-(b • y + c • z)) := by rw [hax]
          _ = (-a⁻¹ * b) • y + (-a⁻¹ * c) • z := by
            rw [smul_neg, smul_add, neg_add, ← mul_smul, ← mul_smul, ← neg_smul, ← neg_smul,
              neg_mul, neg_mul]
      rw [h1]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert y {z})))
        (Submodule.smul_mem _ _
          (Submodule.subset_span (Set.mem_insert_of_mem y (Set.mem_singleton z))))
    have hsub : Submodule.span F ({x, y, z} : Set V) ≤ Submodule.span F ({y, z} : Set V) := by
      rw [Submodule.span_le, Set.insert_subset_iff, Set.insert_subset_iff,
        Set.singleton_subset_iff]
      exact ⟨hx_mem, Submodule.subset_span (Set.mem_insert y {z}),
        Submodule.subset_span (Set.mem_insert_of_mem y (Set.mem_singleton z))⟩
    have : Module.Finite F (Submodule.span F ({y, z} : Set V)) :=
      Module.Finite.span_of_finite F (by simp)
    have hle := Submodule.finrank_mono hsub
    have hyz : Module.finrank F (Submodule.span F ({y, z} : Set V)) ≤ 2 := by
      rw [← range_fin_two y z]
      refine (finrank_span_le_card (Set.range ![y, z])).trans ?_
      rw [Set.toFinset_range]
      exact Finset.card_image_le.trans (by simp)
    omega
  refine ⟨htri v₁ v₂ v₃ h c₁ c₂ c₃ hc, ?_, ?_⟩
  · have h2 : ({v₂, v₁, v₃} : Set V) = ({v₁, v₂, v₃} : Set V) := by
      ext w
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    exact htri v₂ v₁ v₃ (h2 ▸ h) c₂ c₁ c₃ (by rw [← hc]; abel)
  · have h3 : ({v₃, v₁, v₂} : Set V) = ({v₁, v₂, v₃} : Set V) := by
      ext w
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    exact htri v₃ v₁ v₂ (h3 ▸ h) c₃ c₁ c₂ (by rw [← hc]; abel)

private lemma finrank_span_pair_eq_two_of_linearCombination_eq_zero
    {V : Type*} [AddCommGroup V] [Module F V] {v₁ v₂ : V}
    (hli : ∀ c₁ c₂ : F, c₁ • v₁ + c₂ • v₂ = 0 → c₁ = 0 ∧ c₂ = 0) :
    Module.finrank F (Submodule.span F ({v₁, v₂} : Set V)) = 2 := by
  have hind : LinearIndependent F ![v₁, v₂] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_two] at hg
    rcases hli (g 0) (g 1) hg with ⟨hg0, hg1⟩
    intro i
    fin_cases i <;> assumption
  rw [← range_fin_two v₁ v₂, finrank_span_eq_card hind, Fintype.card_fin]

private lemma finrank_span_triple_eq_three_of_linearCombination_eq_zero
    {V : Type*} [AddCommGroup V] [Module F V] {v₁ v₂ v₃ : V}
    (hli : ∀ c₁ c₂ c₃ : F, c₁ • v₁ + c₂ • v₂ + c₃ • v₃ = 0 → c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0) :
    Module.finrank F (Submodule.span F ({v₁, v₂, v₃} : Set V)) = 3 := by
  have hind : LinearIndependent F ![v₁, v₂, v₃] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_three] at hg
    rcases hli (g 0) (g 1) (g 2) hg with ⟨hg0, hg1, hg2⟩
    intro i
    fin_cases i <;> assumption
  rw [← range_fin_three v₁ v₂ v₃, finrank_span_eq_card hind, Fintype.card_fin]

private lemma block_pair_linearCombination_eq_zero
    {u₁ u₂ : Fin L → (Fin 4 → F)} (h : SatisfiesParityBlockConditions u₁ u₂)
    {i j : Fin L} (hij : i ≠ j) {c₁ c₂ c₃ c₄ : F}
    (hc : c₁ • u₁ i + c₂ • u₂ i + c₃ • u₁ j + c₄ • u₂ j = 0) :
    c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 ∧ c₄ = 0 := by
  have hinf : Submodule.span F ({u₁ i, u₂ i} : Set (Fin 4 → F)) ⊓
      Submodule.span F ({u₁ j, u₂ j} : Set (Fin 4 → F)) = ⊥ := by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact h.inf_eq_bot hlt
    · rw [inf_comm]
      exact h.inf_eq_bot hgt
  have hmem_i : c₁ • u₁ i + c₂ • u₂ i ∈ Submodule.span F ({u₁ i, u₂ i} : Set (Fin 4 → F)) :=
    Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert (u₁ i) {u₂ i})))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem (u₁ i) rfl)))
  have hmem_j : c₃ • u₁ j + c₄ • u₂ j ∈ Submodule.span F ({u₁ j, u₂ j} : Set (Fin 4 → F)) :=
    Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert (u₁ j) {u₂ j})))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem (u₁ j) rfl)))
  have heq_neg : c₁ • u₁ i + c₂ • u₂ i = -(c₃ • u₁ j + c₄ • u₂ j) :=
    eq_neg_of_add_eq_zero_left (by simpa [add_assoc] using hc)
  have hmem_both : c₁ • u₁ i + c₂ • u₂ i ∈
      Submodule.span F ({u₁ i, u₂ i} : Set (Fin 4 → F)) ⊓
        Submodule.span F ({u₁ j, u₂ j} : Set (Fin 4 → F)) :=
    ⟨hmem_i, heq_neg ▸ Submodule.neg_mem _ hmem_j⟩
  rw [hinf, Submodule.mem_bot] at hmem_both
  have hzero_j : c₃ • u₁ j + c₄ • u₂ j = 0 := by
    rw [hmem_both] at heq_neg
    exact neg_eq_zero.mp heq_neg.symm
  rcases linearCombination_pair_eq_zero_of_finrank_eq_two (h.finrank_block i) hmem_both with
    ⟨hc1, hc2⟩
  rcases linearCombination_pair_eq_zero_of_finrank_eq_two (h.finrank_block j) hzero_j with
    ⟨hc3, hc4⟩
  exact ⟨hc1, hc2, hc3, hc4⟩

private lemma constructionParityMatrix_mulVec_inl
    (u₁ u₂ : Fin L → (Fin 4 → F)) (w : Fin L × Fin 3 → F) (i : Fin L) :
    (constructionParityMatrix u₁ u₂ *ᵥ w) (Sum.inl i) = w (i, 0) + w (i, 1) + w (i, 2) := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, add_assoc]

private lemma constructionParityMatrix_mulVec_inr
    (u₁ u₂ : Fin L → (Fin 4 → F)) (w : Fin L × Fin 3 → F) (s : Fin 4) :
    (constructionParityMatrix u₁ u₂ *ᵥ w) (Sum.inr s) =
      ∑ i : Fin L, (w (i, 0) * u₁ i s + w (i, 1) * u₂ i s) := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, mul_comm]

private lemma block_choice_factor_of_weight_eq_two
    (u₁ u₂ : Fin L → (Fin 4 → F))
    {w0 w1 w2 : F} (hsum : w0 + w1 + w2 = 0) (hne : w0 ≠ 0 ∨ w1 ≠ 0 ∨ w2 ≠ 0)
    (hw2 : w0 = 0 ∨ w1 = 0 ∨ w2 = 0) (i : Fin L) :
    ∃ (a : Fin 3) (c : F), c ≠ 0 ∧ w0 • u₁ i + w1 • u₂ i = c • blockChoiceVec u₁ u₂ a i := by
  rcases hw2 with h0 | h1 | h2
  · have hw1_ne : w1 ≠ 0 := by
      intro h10
      rw [h0, h10, zero_add, zero_add] at hsum
      rcases hne with ha | hb | hc
      · exact ha h0
      · exact hb h10
      · exact hc hsum
    refine ⟨2, w1, hw1_ne, ?_⟩
    simp [h0]
  · have hw0_ne : w0 ≠ 0 := by
      intro h00
      rw [h00, h1, zero_add, zero_add] at hsum
      rcases hne with ha | hb | hc
      · exact ha h00
      · exact hb h1
      · exact hc hsum
    refine ⟨1, w0, hw0_ne, ?_⟩
    simp [h1]
  · have hw0_ne : w0 ≠ 0 := by
      intro h00
      rw [h00, h2, zero_add, add_zero] at hsum
      rcases hne with ha | hb | hc
      · exact ha h00
      · exact hb hsum
      · exact hc h2
    have hw1_eq : w1 = -w0 := by
      rw [h2, add_zero] at hsum
      exact eq_neg_of_add_eq_zero_right hsum
    refine ⟨0, w0, hw0_ne, ?_⟩
    simp [hw1_eq, neg_smul, sub_eq_add_neg, smul_add]

private lemma seven_le_hammingNorm_of_mem_checkedBy
    [DecidableEq F] {u₁ u₂ : Fin L → (Fin 4 → F)} (h : SatisfiesParityBlockConditions u₁ u₂)
    {w : Fin L × Fin 3 → F} (hw : w ∈ (constructionParityMatrix u₁ u₂).checkedBy) (hw0 : w ≠ 0) :
    7 ≤ hammingNorm w := by
  classical
  rw [Matrix.mem_checkedBy_iff] at hw
  have hsum_blk : ∀ i : Fin L, w (i, 0) + w (i, 1) + w (i, 2) = 0 := fun i ↦ by
    have hi := congrFun hw (Sum.inl i)
    rw [constructionParityMatrix_mulVec_inl, Pi.zero_apply] at hi
    exact hi
  have hvec_sum : ∑ i : Fin L, (w (i, 0) • u₁ i + w (i, 1) • u₂ i) = 0 := by
    ext s
    have hs := congrFun hw (Sum.inr s)
    rw [constructionParityMatrix_mulVec_inr, Pi.zero_apply] at hs
    simpa [Finset.sum_apply] using hs
  let bwt : Fin L → ℕ := fun i ↦
    ({0, 1, 2} : Finset (Fin 3)).filter (fun a ↦ w (i, a) ≠ 0) |>.card
  have hnorm_eq : hammingNorm w = ∑ i : Fin L, bwt i := by
    rw [← card_wordSupport]
    have hsub : wordSupport w = Finset.univ.biUnion (fun i : Fin L ↦
        (({0, 1, 2} : Finset (Fin 3)).filter (fun a ↦ w (i, a) ≠ 0)).map
          ⟨fun a ↦ (i, a), fun a b hab ↦ (Prod.ext_iff.mp hab).2⟩) := by
      ext ⟨i, a⟩
      simp only [mem_wordSupport, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map,
        Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hne
        refine ⟨i, a, ⟨?_, hne⟩, rfl⟩
        fin_cases a <;> simp
      · rintro ⟨i', a', ⟨_, hne⟩, hpair⟩
        rcases Prod.ext_iff.mp hpair with ⟨rfl, rfl⟩
        exact hne
    rw [hsub, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.card_map]
    · intro i _ j _ hij
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      rintro ⟨k, a⟩ hki hkj
      rcases Finset.mem_map.mp hki with ⟨_, _, h1⟩
      rcases Finset.mem_map.mp hkj with ⟨_, _, h2⟩
      exact hij ((congrArg Prod.fst h1).trans (congrArg Prod.fst h2).symm)
  have hbwt_le : ∀ i : Fin L, bwt i ≤ 3 := fun i ↦ by
    calc
      bwt i ≤ ({0, 1, 2} : Finset (Fin 3)).card := Finset.card_filter_le _ _
      _ ≤ 3 := by decide
  have hbwt_ne_one : ∀ i : Fin L, bwt i ≠ 1 := by
    intro i h1
    rw [Finset.card_eq_one] at h1
    rcases h1 with ⟨a, ha⟩
    have ha_mem : a ∈ ({0, 1, 2} : Finset (Fin 3)).filter (fun x ↦ w (i, x) ≠ 0) := by
      rw [ha]; exact Finset.mem_singleton_self a
    have ha_ne : w (i, a) ≠ 0 := (Finset.mem_filter.mp ha_mem).2
    have hother : ∀ x : Fin 3, x ≠ a → w (i, x) = 0 := by
      intro x hxa
      by_contra hx0
      have hx_mem : x ∈ ({0, 1, 2} : Finset (Fin 3)).filter (fun y ↦ w (i, y) ≠ 0) := by
        refine Finset.mem_filter.mpr ⟨?_, hx0⟩
        fin_cases x <;> simp
      rw [ha, Finset.mem_singleton] at hx_mem
      exact hxa hx_mem
    have hs := hsum_blk i
    fin_cases a
    · have h10 := hother 1 (by decide)
      have h20 := hother 2 (by decide)
      rw [h10, h20, add_zero, add_zero] at hs
      exact ha_ne hs
    · have h00 := hother 0 (by decide)
      have h20 := hother 2 (by decide)
      rw [h00, h20, zero_add, add_zero] at hs
      exact ha_ne hs
    · have h00 := hother 0 (by decide)
      have h10 := hother 1 (by decide)
      rw [h00, h10, zero_add, zero_add] at hs
      exact ha_ne hs
  have hbwt_zero_iff : ∀ i : Fin L, bwt i = 0 ↔ w (i, 0) = 0 ∧ w (i, 1) = 0 ∧ w (i, 2) = 0 := by
    intro i
    simp only [bwt, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_insert,
      Finset.mem_singleton, not_not]
    constructor
    · intro h0
      exact ⟨h0 (Or.inl rfl), h0 (Or.inr (Or.inl rfl)), h0 (Or.inr (Or.inr rfl))⟩
    · rintro ⟨h0, h1, h2⟩ x _
      fin_cases x <;> simp [h0, h1, h2]
  let active : Finset (Fin L) := Finset.univ.filter (fun i ↦ bwt i ≠ 0)
  have hsum_active : hammingNorm w = ∑ i ∈ active, bwt i := by
    rw [hnorm_eq, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ bwt i ≠ 0)]
    have hrest : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ bwt i ≠ 0), bwt i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ not_not.mp (Finset.mem_filter.mp hi).2
    rw [hrest, add_zero]
  have hvec_active : ∑ i ∈ active, (w (i, 0) • u₁ i + w (i, 1) • u₂ i) = 0 := by
    rw [← hvec_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ bwt i ≠ 0)]
    have hrest : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ bwt i ≠ 0),
        (w (i, 0) • u₁ i + w (i, 1) • u₂ i) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have h0 := (hbwt_zero_iff i).mp (not_not.mp (Finset.mem_filter.mp hi).2)
      simp [h0.1, h0.2.1]
    rw [hrest, add_zero]
  have htwo_le : ∀ i ∈ active, 2 ≤ bwt i := by
    intro i hi
    have hne0 : bwt i ≠ 0 := (Finset.mem_filter.mp hi).2
    have hne1 : bwt i ≠ 1 := hbwt_ne_one i
    omega
  have hactive_ne : active.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hw0
    ext ⟨i, a⟩
    have hi_not : i ∉ active := hempty ▸ Finset.notMem_empty i
    have hi0 : bwt i = 0 := by
      by_contra hne0
      exact hi_not (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne0⟩)
    rcases (hbwt_zero_iff i).mp hi0 with ⟨h0, h1, h2⟩
    fin_cases a <;> assumption
  by_cases hcard4 : 4 ≤ active.card
  · rw [hsum_active]
    have hle : ∑ _i ∈ active, 2 ≤ ∑ i ∈ active, bwt i := Finset.sum_le_sum htwo_le
    rw [Finset.sum_const, smul_eq_mul] at hle
    omega
  · have hcard_le3 : active.card ≤ 3 := by omega
    have hcard_pos : 1 ≤ active.card := Finset.card_pos.mpr hactive_ne
    interval_cases hcard : active.card
    · rw [Finset.card_eq_one] at hcard
      rcases hcard with ⟨i, hi_eq⟩
      rw [hi_eq, Finset.sum_singleton] at hvec_active
      rcases linearCombination_pair_eq_zero_of_finrank_eq_two (h.finrank_block i) hvec_active with
        ⟨hw0', hw1'⟩
      have hw2' : w (i, 2) = 0 := by
        have hs := hsum_blk i
        rw [hw0', hw1', zero_add, zero_add] at hs
        exact hs
      have hi_mem : i ∈ active := hi_eq ▸ Finset.mem_singleton_self i
      exact absurd ((hbwt_zero_iff i).mpr ⟨hw0', hw1', hw2'⟩) (Finset.mem_filter.mp hi_mem).2
    · rw [Finset.card_eq_two] at hcard
      rcases hcard with ⟨i, j, hij, hij_eq⟩
      rw [hij_eq, Finset.sum_pair hij, ← add_assoc] at hvec_active
      rcases block_pair_linearCombination_eq_zero h hij hvec_active with ⟨hw0', hw1', _, _⟩
      have hw2' : w (i, 2) = 0 := by
        have hs := hsum_blk i
        rw [hw0', hw1', zero_add, zero_add] at hs
        exact hs
      have hi_mem : i ∈ active := hij_eq ▸ Finset.mem_insert_self i {j}
      exact absurd ((hbwt_zero_iff i).mpr ⟨hw0', hw1', hw2'⟩) (Finset.mem_filter.mp hi_mem).2
    · rw [Finset.card_eq_three] at hcard
      rcases hcard with ⟨i, j, t, hij, hit, hjt, hijt_eq⟩
      by_cases h3 : bwt i = 3 ∨ bwt j = 3 ∨ bwt t = 3
      · rw [hsum_active, hijt_eq]
        rw [Finset.sum_insert (by simp [hij, hit]), Finset.sum_pair hjt]
        have hi2 := htwo_le i (hijt_eq ▸ by simp)
        have hj2 := htwo_le j (hijt_eq ▸ by simp)
        have ht2 := htwo_le t (hijt_eq ▸ by simp)
        omega
      · push Not at h3
        have hw_le2 : ∀ k ∈ ({i, j, t} : Finset (Fin L)),
            w (k, 0) = 0 ∨ w (k, 1) = 0 ∨ w (k, 2) = 0 := by
          intro k hk
          have hk_act : k ∈ active := hijt_eq ▸ hk
          have hk2 : bwt k ≤ 2 := by
            have hbk3 := hbwt_le k
            rcases Finset.mem_insert.mp hk with rfl | hk'
            · omega
            · rcases Finset.mem_insert.mp hk' with rfl | hk''
              · omega
              · rw [Finset.mem_singleton] at hk''; subst hk''; omega
          by_contra hnone
          push Not at hnone
          have hall : bwt k = 3 := by
            have hsub : ({0, 1, 2} : Finset (Fin 3)) ⊆
                ({0, 1, 2} : Finset (Fin 3)).filter (fun a ↦ w (k, a) ≠ 0) := by
              intro a _
              refine Finset.mem_filter.mpr ⟨?_, ?_⟩
              · fin_cases a <;> simp
              · fin_cases a <;> tauto
            have hge := Finset.card_le_card hsub
            have hc3 : ({0, 1, 2} : Finset (Fin 3)).card = 3 := by decide
            dsimp only [bwt] at hk2 ⊢
            omega
          omega
        have hne_of_mem : ∀ k ∈ ({i, j, t} : Finset (Fin L)),
            w (k, 0) ≠ 0 ∨ w (k, 1) ≠ 0 ∨ w (k, 2) ≠ 0 := by
          intro k hk
          by_contra hall0
          push Not at hall0
          have hk_act : k ∈ active := hijt_eq ▸ hk
          exact (Finset.mem_filter.mp hk_act).2
            ((hbwt_zero_iff k).mpr ⟨hall0.1, hall0.2.1, hall0.2.2⟩)
        obtain ⟨a, ca, hca, hfa⟩ := block_choice_factor_of_weight_eq_two u₁ u₂ (hsum_blk i)
          (hne_of_mem i (by simp)) (hw_le2 i (by simp)) i
        obtain ⟨b, cb, hcb, hfb⟩ := block_choice_factor_of_weight_eq_two u₁ u₂ (hsum_blk j)
          (hne_of_mem j (by simp)) (hw_le2 j (by simp)) j
        obtain ⟨c, cc, hcc, hfc⟩ := block_choice_factor_of_weight_eq_two u₁ u₂ (hsum_blk t)
          (hne_of_mem t (by simp)) (hw_le2 t (by simp)) t
        rw [hijt_eq, Finset.sum_insert (by simp [hij, hit]), Finset.sum_pair hjt,
          ← add_assoc, hfa, hfb, hfc] at hvec_active
        have hord : ∀ x y z : Fin L, x < y → y < z →
            ∀ ax bx cx : Fin 3, ∀ cx' cy' cz' : F,
              cx' ≠ 0 →
              cx' • blockChoiceVec u₁ u₂ ax x + cy' • blockChoiceVec u₁ u₂ bx y +
                cz' • blockChoiceVec u₁ u₂ cx z = 0 → False := by
          intro x y z hxy hyz ax bx cx cx' cy' cz' hcx0 hcomb
          exact hcx0 (linearCombination_triple_eq_zero_of_finrank_eq_three
            (h.finrank_triple hxy hyz ax bx cx) hcomb).1
        rcases lt_or_gt_of_ne hij with hij_lt | hji_lt
        · rcases lt_or_gt_of_ne hjt with hjt_lt | htj_lt
          · exact absurd hvec_active (hord i j t hij_lt hjt_lt a b c ca cb cc hca)
          · rcases lt_or_gt_of_ne hit with hit_lt | hti_lt
            · exact absurd (by rw [← hvec_active]; abel)
                (hord i t j hit_lt htj_lt a c b ca cc cb hca)
            · exact absurd (by rw [← hvec_active]; abel)
                (hord t i j hti_lt hij_lt c a b cc ca cb hcc)
        · rcases lt_or_gt_of_ne hit with hit_lt | hti_lt
          · exact absurd (by rw [← hvec_active]; abel)
              (hord j i t hji_lt hit_lt b a c cb ca cc hcb)
          · rcases lt_or_gt_of_ne hjt with hjt_lt | htj_lt
            · exact absurd (by rw [← hvec_active]; abel)
                (hord j t i hjt_lt hti_lt b c a cb cc ca hcb)
            · exact absurd (by rw [← hvec_active]; abel)
                (hord t j i htj_lt hji_lt c b a cc cb ca hcc)

private lemma constructionParityMatrix_checkedBy_ne_bot
    (hL : 3 ≤ L) (u₁ u₂ : Fin L → (Fin 4 → F)) :
    (constructionParityMatrix u₁ u₂).checkedBy ≠ ⊥ := by
  intro hbot
  have hdim := Matrix.finrank_checkedBy (constructionParityMatrix u₁ u₂)
  rw [hbot, finrank_bot, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hdim
  have hrank : (constructionParityMatrix u₁ u₂).rank ≤ L + 4 := by
    simpa [Fintype.card_sum, Fintype.card_fin] using
      Matrix.rank_le_card_height (constructionParityMatrix u₁ u₂)
  omega

/-- **Sufficiency direction of Lemma 5**: if `3 ≤ L` and `(u₁, u₂)` satisfies
**C.1**--**C.3**, then `(constructionParityMatrix u₁ u₂).checkedBy` is a
`(3L, 2L - 4, d, 2)` LRC with disjoint local repair groups and `d = 7 ∨ d = 8`. -/
theorem constructionParityMatrix_checkedBy_params [DecidableEq F]
    (hL : 3 ≤ L) {u₁ u₂ : Fin L → (Fin 4 → F)} (h : SatisfiesParityBlockConditions u₁ u₂) :
    ∃ d : ℕ, (d = 7 ∨ d = 8) ∧
      IsLRCWithDisjointRepairGroups
        (constructionParityMatrix u₁ u₂).checkedBy (3 * L) (2 * L - 4) d 2 := by
  let H := constructionParityMatrix u₁ u₂
  let C : LinearCode F (Fin L × Fin 3) := H.checkedBy
  have hC_ne : C ≠ ⊥ := constructionParityMatrix_checkedBy_ne_bot hL u₁ u₂
  have hcard : Fintype.card (Fin L × Fin 3) = 3 * L := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
  have hdisj : HasDisjointRepairGroups C 2 :=
    hasDisjointRepairGroups_checkedBy_disjointRepairParityMatrix L 2 4
      (fun i a ↦ if a = 0 then u₁ i else u₂ i)
  have hdisj_loc : HasDisjointLocalRepairGroups C 2 :=
    (hasDisjointLocalRepairGroups_iff_hasDisjointRepairGroups C 2).mpr hdisj
  have hcoord : HasCoordinateRepairGroups C 2 :=
    (hasCoordinateRepairGroups_iff_hasBoundedLocality C 2).mpr
      hdisj.isLocallyRepairable.hasBoundedLocality
  have hd_ge7 : 7 ≤ (C : Set (Fin L × Fin 3 → F)).hammingMinDist := by
    have hC_sub : C.toAddSubgroup ≠ ⊥ := fun hbot ↦
      hC_ne (Submodule.ext fun x ↦ by simpa [Submodule.mem_bot] using congrArg (fun G ↦ x ∈ G) hbot)
    exact (Set.le_hammingMinDist_iff_hammingNorm hC_sub).mpr
      fun w hw hw0 ↦ seven_le_hammingNorm_of_mem_checkedBy h hw hw0
  have hdim_ge : 2 * L - 4 ≤ Module.finrank F C := by
    have hdim := Matrix.finrank_checkedBy H
    dsimp only [C] at hdim ⊢
    rw [hcard] at hdim
    have hrank : H.rank ≤ L + 4 := by
      simpa [Fintype.card_sum, Fintype.card_fin] using Matrix.rank_le_card_height H
    omega
  have hk1 : 1 ≤ Module.finrank F C := by omega
  have hbound := hammingMinDist_add_finrank_add_ceil_le_of_hasBoundedLocality hk1
    (by decide : 1 ≤ 2) ((hasCoordinateRepairGroups_iff_hasBoundedLocality C 2).mp hcoord)
  rw [hcard] at hbound
  have hdim_eq : Module.finrank F C = 2 * L - 4 := by
    by_contra hne_dim
    have hk_ge : 2 * L - 3 ≤ Module.finrank F C := by omega
    omega
  rw [hdim_eq] at hbound
  have hd_le8 : (C : Set (Fin L × Fin 3 → F)).hammingMinDist ≤ 8 := by omega
  refine ⟨(C : Set (Fin L × Fin 3 → F)).hammingMinDist, by omega, ?_⟩
  exact isLRCWithDisjointRepairGroups_iff.mpr
    ⟨isLRCWithParameters_iff.mpr ⟨hC_ne, hcard, hdim_eq, rfl, by decide, hcoord⟩, hdisj_loc⟩

private lemma hammingNorm_block_le {L : ℕ} [DecidableEq F]
    {w : Fin L × Fin 3 → F} {S : Finset (Fin L)}
    (hw_zero : ∀ k ∉ S, ∀ a : Fin 3, w (k, a) = 0) :
    hammingNorm w ≤ 3 * S.card := by
  classical
  have hsub : wordSupport w ⊆ S.biUnion (fun k ↦ (Finset.univ : Finset (Fin 3)).map
      ⟨fun a ↦ (k, a), fun a b hab ↦ (Prod.ext_iff.mp hab).2⟩) := by
    rintro ⟨k, a⟩ hk
    have hne : w (k, a) ≠ 0 := mem_wordSupport.mp hk
    have hkS : k ∈ S := by
      by_contra hkNot
      exact hne (hw_zero k hkNot a)
    exact Finset.mem_biUnion.mpr ⟨k, hkS, Finset.mem_map.mpr ⟨a, Finset.mem_univ a, rfl⟩⟩
  rw [← card_wordSupport]
  refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
  have hterm : ∀ k ∈ S, ((Finset.univ : Finset (Fin 3)).map
      ⟨fun a ↦ (k, a), fun a b hab ↦ (Prod.ext_iff.mp hab).2⟩).card = 3 := fun k _ ↦ by
    rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]

private lemma hammingNorm_pair_le_six {L : ℕ} [DecidableEq F]
    {w : Fin L × Fin 3 → F} {i j : Fin L}
    (hw_zero : ∀ k : Fin L, k ≠ i → k ≠ j → ∀ a : Fin 3, w (k, a) = 0) :
    hammingNorm w ≤ 6 := by
  have hle := hammingNorm_block_le (S := ({i, j} : Finset (Fin L))) fun k hk a ↦
    hw_zero k (fun hi ↦ hk (hi ▸ Finset.mem_insert_self i {j}))
      (fun hj ↦ hk (hj ▸ Finset.mem_insert_of_mem (Finset.mem_singleton.mpr rfl))) a
  have hcard : ({i, j} : Finset (Fin L)).card ≤ 2 := Finset.card_le_two
  omega

private def blkC0 (a : Fin 3) : F := if a = 0 then 1 else if a = 1 then 1 else 0
private def blkC1 (a : Fin 3) : F := if a = 0 then -1 else if a = 1 then 0 else 1
private def blkC2 (a : Fin 3) : F := if a = 0 then 0 else -1

private lemma blockChoiceVec_coeffs {u₁ u₂ : Fin L → (Fin 4 → F)} (a : Fin 3) (i : Fin L) :
    (∀ α : F,
      α • blockChoiceVec u₁ u₂ a i =
        (α * blkC0 a) • u₁ i + (α * blkC1 a) • u₂ i ∧
      (α * blkC0 a) + (α * blkC1 a) + (α * blkC2 a) = 0) ∧
    (blkC0 a (F := F) = 0 ∨ blkC1 a (F := F) = 0 ∨ blkC2 a (F := F) = 0) ∧
    (blkC0 a (F := F) = 1 ∨ blkC1 a (F := F) = 1) := by
  fin_cases a
  · refine ⟨fun α ↦ ⟨?_, by simp [blkC0, blkC1, blkC2]⟩,
      Or.inr (Or.inr (by simp [blkC2])), Or.inl (by simp [blkC0])⟩
    simp [blkC0, blkC1, blockChoiceVec_zero, sub_eq_add_neg, smul_add, mul_neg, neg_smul]
  · refine ⟨fun α ↦ ⟨?_, by simp [blkC0, blkC1, blkC2]⟩,
      Or.inr (Or.inl (by simp [blkC1])), Or.inl (by simp [blkC0])⟩
    simp [blkC0, blkC1, blockChoiceVec_one]
  · refine ⟨fun α ↦ ⟨?_, by simp [blkC0, blkC1, blkC2]⟩,
      Or.inl (by simp [blkC0]), Or.inr (by simp [blkC1])⟩
    simp [blkC0, blkC1, blockChoiceVec_two]

private lemma card_filter_block_le_two {L : ℕ} [DecidableEq F]
    {w : Fin L × Fin 3 → F} {i j t : Fin L} {a0 a1 a2 b0 b1 b2 c0 c1 c2 : F}
    (ha : a0 = 0 ∨ a1 = 0 ∨ a2 = 0) (hb : b0 = 0 ∨ b1 = 0 ∨ b2 = 0)
    (hc : c0 = 0 ∨ c1 = 0 ∨ c2 = 0)
    (hw_zero : ∀ k : Fin L, k ≠ i → k ≠ j → k ≠ t → ∀ x : Fin 3, w (k, x) = 0)
    (hi_zero : (a0 = 0 → w (i, 0) = 0) ∧ (a1 = 0 → w (i, 1) = 0) ∧ (a2 = 0 → w (i, 2) = 0))
    (hj_zero : (b0 = 0 → w (j, 0) = 0) ∧ (b1 = 0 → w (j, 1) = 0) ∧ (b2 = 0 → w (j, 2) = 0))
    (ht_zero : (c0 = 0 → w (t, 0) = 0) ∧ (c1 = 0 → w (t, 1) = 0) ∧ (c2 = 0 → w (t, 2) = 0)) :
    hammingNorm w ≤ 6 := by
  classical
  let pick : ∀ (k : Fin L) (d0 d1 d2 : F), Finset (Fin L × Fin 3) := fun k d0 d1 _ ↦
    if d0 = 0 then {(k, 1), (k, 2)}
    else if d1 = 0 then {(k, 0), (k, 2)}
    else {(k, 0), (k, 1)}
  have hpick_card : ∀ k d0 d1 d2, (pick k d0 d1 d2).card ≤ 2 := fun k d0 d1 d2 ↦ by
    dsimp only [pick]
    split_ifs <;> exact Finset.card_le_two
  have hpick_mem : ∀ (k : Fin L) (d0 d1 d2 : F), (d0 = 0 ∨ d1 = 0 ∨ d2 = 0) →
      ((d0 = 0 → w (k, 0) = 0) ∧ (d1 = 0 → w (k, 1) = 0) ∧ (d2 = 0 → w (k, 2) = 0)) →
      ∀ x : Fin 3, w (k, x) ≠ 0 → (k, x) ∈ pick k d0 d1 d2 := by
    intro k d0 d1 d2 hd hw x hne
    dsimp only [pick]
    fin_cases x
    · have hd0 : d0 ≠ 0 := fun h0 ↦ hne (hw.1 h0)
      simp [hd0]; split_ifs <;> simp
    · have hd1 : d1 ≠ 0 := fun h1 ↦ hne (hw.2.1 h1)
      by_cases h0 : d0 = 0
      · simp [h0]
      · simp [h0, hd1]
    · have hd2 : d2 ≠ 0 := fun h2 ↦ hne (hw.2.2 h2)
      rcases hd with h0 | h1 | h2
      · simp [h0]
      · by_cases h0 : d0 = 0 <;> simp [h0, h1]
      · exact absurd h2 hd2
  have hsub : wordSupport w ⊆ pick i a0 a1 a2 ∪ pick j b0 b1 b2 ∪ pick t c0 c1 c2 := by
    rintro ⟨k, x⟩ hkx
    have hne : w (k, x) ≠ 0 := mem_wordSupport.mp hkx
    by_cases hki : k = i
    · subst hki
      exact Finset.mem_union_left _
        (Finset.mem_union_left _ (hpick_mem k a0 a1 a2 ha hi_zero x hne))
    · by_cases hkj : k = j
      · subst hkj
        exact Finset.mem_union_left _
          (Finset.mem_union_right _ (hpick_mem k b0 b1 b2 hb hj_zero x hne))
      · by_cases hkt : k = t
        · subst hkt
          exact Finset.mem_union_right _ (hpick_mem k c0 c1 c2 hc ht_zero x hne)
        · exact absurd (hw_zero k hki hkj hkt x) hne
  rw [← card_wordSupport]
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  have hu := Finset.card_union_le (pick i a0 a1 a2) (pick j b0 b1 b2)
  have hi2 := hpick_card i a0 a1 a2
  have hj2 := hpick_card j b0 b1 b2
  have ht2 := hpick_card t c0 c1 c2
  omega

/-- **Necessity direction of Lemma 5**: if `3 ≤ L` and there exists a
`(3L, 2L - 4, d, 2)` LRC with disjoint local repair groups and `d = 7 ∨ d = 8`, then there exist
`u₁, u₂ : Fin L → (Fin 4 → F)` satisfying **C.1**--**C.3**. -/
theorem exists_parityBlockConditions_of_lrc_d7_or_8_r2 [DecidableEq F] (hL : 3 ≤ L)
    {ι : Type*} [Fintype ι] [DecidableEq ι] {C : LinearCode F ι} {d : ℕ}
    (_hd : d = 7 ∨ d = 8) (hC : IsLRCWithDisjointRepairGroups C (3 * L) (2 * L - 4) d 2) :
    ∃ u₁ u₂ : Fin L → (Fin 4 → F), SatisfiesParityBlockConditions u₁ u₂ := by
  classical
  obtain ⟨L', u, B, hcard_ι, hdim_u, _, hequiv⟩ :=
    (hasDisjointRepairGroups_iff_monomialEquiv_disjointRepairMatrix C 2).mp
      hC.hasDisjointRepairGroups
  have hcard_C : Fintype.card ι = 3 * L := hC.isLRCWithParameters.card_eq
  have hdim_C : Module.finrank F C = 2 * L - 4 := hC.isLRCWithParameters.finrank_eq
  have hL_eq : L = L' := by omega
  subst hL_eq
  have hu_eq : u = 4 := by omega
  subst hu_eq
  let u₁ : Fin L → (Fin 4 → F) := fun i ↦ B i 0
  let u₂ : Fin L → (Fin 4 → F) := fun i ↦ B i 1
  have hB_eq : (fun i a ↦ if a = 0 then u₁ i else u₂ i) = B := by
    ext i a s
    fin_cases a <;> rfl
  have hP_eq : disjointRepairParityMatrix L 2 4 B = constructionParityMatrix u₁ u₂ := by
    rw [constructionParityMatrix_def, hB_eq]
  rw [hP_eq] at hequiv
  have hdist_eq : (C : Set (ι → F)).hammingMinDist =
      ((constructionParityMatrix u₁ u₂).checkedBy : Set (Fin L × Fin 3 → F)).hammingMinDist :=
    hequiv.hammingMinDist_eq
  have hd_ge7 : 7 ≤
      ((constructionParityMatrix u₁ u₂).checkedBy : Set (Fin L × Fin 3 → F)).hammingMinDist := by
    rw [← hdist_eq, hC.isLRCWithParameters.hammingMinDist_eq]
    omega
  have hno_codeword : ∀ w : Fin L × Fin 3 → F,
      w ∈ (constructionParityMatrix u₁ u₂).checkedBy → w ≠ 0 → 7 ≤ hammingNorm w := by
    intro w hw hw0
    have hC'_ne : (constructionParityMatrix u₁ u₂).checkedBy ≠ ⊥ :=
      constructionParityMatrix_checkedBy_ne_bot hL u₁ u₂
    have hC'_sub : (constructionParityMatrix u₁ u₂).checkedBy.toAddSubgroup ≠ ⊥ := fun hbot ↦
      hC'_ne (Submodule.ext fun x ↦ by
        simpa [Submodule.mem_bot] using congrArg (fun G ↦ x ∈ G) hbot)
    exact ((Set.le_hammingMinDist_iff_hammingNorm hC'_sub).mp hd_ge7) w hw hw0
  refine ⟨u₁, u₂, ?_, ?_, ?_⟩
  · intro i
    refine finrank_span_pair_eq_two_of_linearCombination_eq_zero fun c₁ c₂ hc ↦ ?_
    let w : Fin L × Fin 3 → F := fun (k, a) ↦
      if k = i then (if a = 0 then c₁ else if a = 1 then c₂ else -(c₁ + c₂)) else 0
    have hw_mem : w ∈ (constructionParityMatrix u₁ u₂).checkedBy := by
      rw [Matrix.mem_checkedBy_iff]
      ext (k | s)
      · rw [constructionParityMatrix_mulVec_inl, Pi.zero_apply]
        by_cases hk : k = i <;> simp [w, hk]
      · rw [constructionParityMatrix_mulVec_inr, Pi.zero_apply]
        rw [Finset.sum_eq_single i]
        · simpa [w] using congrFun hc s
        · intro k _ hk
          simp [w, hk]
        · intro hi
          exact absurd (Finset.mem_univ i) hi
    have hw0 : w = 0 := by
      by_contra hne
      have h7 := hno_codeword w hw_mem hne
      have h3 : hammingNorm w ≤ 3 := by
        simpa using hammingNorm_block_le (S := ({i} : Finset (Fin L))) fun k hk a ↦ by
          have hki : k ≠ i := fun h ↦ hk (h ▸ Finset.mem_singleton_self i)
          simp [w, hki]
      omega
    have hc1 : c₁ = 0 := by simpa [w] using congrFun hw0 (i, 0)
    have hc2 : c₂ = 0 := by simpa [w] using congrFun hw0 (i, 1)
    exact ⟨hc1, hc2⟩
  · intro i j hij
    have hne_ij : i ≠ j := ne_of_lt hij
    rw [eq_bot_iff]
    rintro v ⟨hvi, hvj⟩
    change v ∈ Submodule.span F ({u₁ i, u₂ i} : Set (Fin 4 → F)) at hvi
    change v ∈ Submodule.span F ({u₁ j, u₂ j} : Set (Fin 4 → F)) at hvj
    rw [Submodule.mem_span_pair] at hvi hvj
    rcases hvi with ⟨c₁, c₂, hci⟩
    rcases hvj with ⟨c₃, c₄, hcj⟩
    have hcomb : c₁ • u₁ i + c₂ • u₂ i + (-c₃) • u₁ j + (-c₄) • u₂ j = 0 := by
      calc
        c₁ • u₁ i + c₂ • u₂ i + (-c₃) • u₁ j + (-c₄) • u₂ j
          = c₁ • u₁ i + c₂ • u₂ i + -(c₃ • u₁ j + c₄ • u₂ j) := by
            simp only [neg_smul, neg_add_rev, add_assoc]
            abel
        _ = v + -v := by rw [hci, hcj]
        _ = 0 := add_neg_cancel v
    let w : Fin L × Fin 3 → F := fun (k, a) ↦
      if k = i then (if a = 0 then c₁ else if a = 1 then c₂ else -(c₁ + c₂))
      else if k = j then (if a = 0 then -c₃ else if a = 1 then -c₄ else c₃ + c₄)
      else 0
    have hw_mem : w ∈ (constructionParityMatrix u₁ u₂).checkedBy := by
      rw [Matrix.mem_checkedBy_iff]
      ext (k | s)
      · rw [constructionParityMatrix_mulVec_inl, Pi.zero_apply]
        by_cases hki : k = i
        · subst hki; simp [w]
        · by_cases hkj : k = j
          · subst hkj; simp [w, hki]; ring
          · simp [w, hki, hkj]
      · rw [constructionParityMatrix_mulVec_inr, Pi.zero_apply]
        have hsum_ij : ∑ k : Fin L, (w (k, 0) * u₁ k s + w (k, 1) * u₂ k s) =
            (w (i, 0) * u₁ i s + w (i, 1) * u₂ i s) +
            (w (j, 0) * u₁ j s + w (j, 1) * u₂ j s) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_ij.symm, Finset.mem_univ j⟩)]
          have hrest : ∑ k ∈ (Finset.univ.erase i).erase j,
              (w (k, 0) * u₁ k s + w (k, 1) * u₂ k s) = 0 := by
            refine Finset.sum_eq_zero fun k hk ↦ ?_
            have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
            have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
            simp [w, hki, hkj]
          rw [hrest, add_zero, add_assoc]
        rw [hsum_ij]
        have hcomb_s := congrFun hcomb s
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcomb_s
        have hwi0 : w (i, 0) = c₁ := by simp [w]
        have hwi1 : w (i, 1) = c₂ := by simp [w]
        have hwj0 : w (j, 0) = -c₃ := by simp [w, hne_ij.symm]
        have hwj1 : w (j, 1) = -c₄ := by simp [w, hne_ij.symm]
        rw [hwi0, hwi1, hwj0, hwj1]
        linear_combination hcomb_s
    have hw0 : w = 0 := by
      by_contra hne
      have h7 := hno_codeword w hw_mem hne
      have h6 : hammingNorm w ≤ 6 := hammingNorm_pair_le_six fun k hki hkj a ↦ by
        dsimp only [w]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hki),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hkj)]
      omega
    have hc1 : c₁ = 0 := by simpa [w] using congrFun hw0 (i, 0)
    have hc2 : c₂ = 0 := by simpa [w] using congrFun hw0 (i, 1)
    rw [← hci, hc1, hc2, zero_smul, zero_smul, add_zero, Submodule.mem_bot]
  · intro i j t hij hjt a b c
    have hij_ne : i ≠ j := ne_of_lt hij
    have hit_ne : i ≠ t := ne_of_lt (lt_trans hij hjt)
    have hjt_ne : j ≠ t := ne_of_lt hjt
    refine finrank_span_triple_eq_three_of_linearCombination_eq_zero fun α β γ hcomb ↦ ?_
    obtain ⟨ha_eq, ha_z, ha_one⟩ := blockChoiceVec_coeffs (u₁ := u₁) (u₂ := u₂) a i
    obtain ⟨hb_eq, hb_z, hb_one⟩ := blockChoiceVec_coeffs (u₁ := u₁) (u₂ := u₂) b j
    obtain ⟨hc_eq, hc_z, hc_one⟩ := blockChoiceVec_coeffs (u₁ := u₁) (u₂ := u₂) c t
    let w : Fin L × Fin 3 → F := fun p ↦
      if p.1 = i then
        (if p.2 = 0 then α * blkC0 a else if p.2 = 1 then α * blkC1 a else α * blkC2 a)
      else if p.1 = j then
        (if p.2 = 0 then β * blkC0 b else if p.2 = 1 then β * blkC1 b else β * blkC2 b)
      else if p.1 = t then
        (if p.2 = 0 then γ * blkC0 c else if p.2 = 1 then γ * blkC1 c else γ * blkC2 c)
      else 0
    have hw_mem : w ∈ (constructionParityMatrix u₁ u₂).checkedBy := by
      rw [Matrix.mem_checkedBy_iff]
      ext (k | s)
      · rw [constructionParityMatrix_mulVec_inl, Pi.zero_apply]
        by_cases hki : k = i
        · subst hki; simp [w, (ha_eq α).2]
        · by_cases hkj : k = j
          · subst hkj; simp [w, hki, (hb_eq β).2]
          · by_cases hkt : k = t
            · subst hkt; simp [w, hki, hkj, (hc_eq γ).2]
            · simp [w, hki, hkj, hkt]
      · rw [constructionParityMatrix_mulVec_inr, Pi.zero_apply]
        have hsum_ijt : ∑ k : Fin L, (w (k, 0) * u₁ k s + w (k, 1) * u₂ k s) =
            (w (i, 0) * u₁ i s + w (i, 1) * u₂ i s) +
            (w (j, 0) * u₁ j s + w (j, 1) * u₂ j s) +
            (w (t, 0) * u₁ t s + w (t, 1) * u₂ t s) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij_ne.symm, Finset.mem_univ j⟩),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hjt_ne.symm,
              Finset.mem_erase.mpr ⟨hit_ne.symm, Finset.mem_univ t⟩⟩)]
          have hrest : ∑ k ∈ ((Finset.univ.erase i).erase j).erase t,
              (w (k, 0) * u₁ k s + w (k, 1) * u₂ k s) = 0 := by
            refine Finset.sum_eq_zero fun k hk ↦ ?_
            have hkt : k ≠ t := (Finset.mem_erase.mp hk).1
            have hkj : k ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
            have hki : k ≠ i :=
              (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).2).1
            simp [w, hki, hkj, hkt]
          rw [hrest, add_zero]
          ring
        rw [hsum_ijt]
        have hi_s := congrFun (ha_eq α).1 s
        have hj_s := congrFun (hb_eq β).1 s
        have ht_s := congrFun (hc_eq γ).1 s
        have hcomb_s := congrFun hcomb s
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi_s hj_s ht_s
        simp only [Pi.add_apply, Pi.zero_apply] at hcomb_s
        have hwi0 : w (i, 0) = α * blkC0 a := by simp [w]
        have hwi1 : w (i, 1) = α * blkC1 a := by simp [w]
        have hwj0 : w (j, 0) = β * blkC0 b := by simp [w, hij_ne.symm]
        have hwj1 : w (j, 1) = β * blkC1 b := by simp [w, hij_ne.symm]
        have hwt0 : w (t, 0) = γ * blkC0 c := by simp [w, hit_ne.symm, hjt_ne.symm]
        have hwt1 : w (t, 1) = γ * blkC1 c := by simp [w, hit_ne.symm, hjt_ne.symm]
        rw [hwi0, hwi1, hwj0, hwj1, hwt0, hwt1, ← hi_s, ← hj_s, ← ht_s]
        exact hcomb_s
    have hwt_le6 : hammingNorm w ≤ 6 :=
      card_filter_block_le_two
        (a0 := blkC0 a) (a1 := blkC1 a) (a2 := blkC2 a)
        (b0 := blkC0 b) (b1 := blkC1 b) (b2 := blkC2 b)
        (c0 := blkC0 c) (c1 := blkC1 c) (c2 := blkC2 c)
        ha_z hb_z hc_z
        (fun k hki hkj hkt x ↦ by
          dsimp only [w]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hki),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hkj),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hkt)])
        ⟨fun h0 ↦ by simp [w, h0], fun h1 ↦ by simp [w, h1], fun h2 ↦ by simp [w, h2]⟩
        ⟨fun h0 ↦ by simp [w, hij_ne.symm, h0], fun h1 ↦ by simp [w, hij_ne.symm, h1],
         fun h2 ↦ by simp [w, hij_ne.symm, h2]⟩
        ⟨fun h0 ↦ by simp [w, hit_ne.symm, hjt_ne.symm, h0],
         fun h1 ↦ by simp [w, hit_ne.symm, hjt_ne.symm, h1],
         fun h2 ↦ by simp [w, hit_ne.symm, hjt_ne.symm, h2]⟩
    have hw0 : w = 0 := by
      by_contra hne
      have h7 := hno_codeword w hw_mem hne
      omega
    have hα : α = 0 := by
      rcases ha_one with h0 | h1
      · simpa [w, h0] using congrFun hw0 (i, 0)
      · simpa [w, h1] using congrFun hw0 (i, 1)
    have hβ : β = 0 := by
      rcases hb_one with h0 | h1
      · simpa [w, hij_ne.symm, h0] using congrFun hw0 (j, 0)
      · simpa [w, hij_ne.symm, h1] using congrFun hw0 (j, 1)
    have hγ : γ = 0 := by
      rcases hc_one with h0 | h1
      · simpa [w, hit_ne.symm, hjt_ne.symm, h0] using congrFun hw0 (t, 0)
      · simpa [w, hit_ne.symm, hjt_ne.symm, h1] using congrFun hw0 (t, 1)
    exact ⟨hα, hβ, hγ⟩

end ParityBlockCharacterization

/-- **Full equivalence of Lemma 5**: for `3 ≤ L`, there exists a
`(3L, 2L - 4, d, 2)` LRC with disjoint local repair groups and `d = 7 ∨ d = 8` over `F` if and
only if there exist `u₁, u₂ : Fin L → (Fin 4 → F)` satisfying **C.1**--**C.3**. -/
theorem exists_lrc_d7_or_8_r2_iff (F : Type*) [Field F] [DecidableEq F] {L : ℕ} (hL : 3 ≤ L) :
    (∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (C : LinearCode F ι) (d : ℕ),
      (d = 7 ∨ d = 8) ∧ IsLRCWithDisjointRepairGroups C (3 * L) (2 * L - 4) d 2) ↔
    ∃ u₁ u₂ : Fin L → (Fin 4 → F), SatisfiesParityBlockConditions u₁ u₂ := by
  constructor
  · rintro ⟨ι, _, _, C, d, hd, hC⟩
    exact exists_parityBlockConditions_of_lrc_d7_or_8_r2 hL hd hC
  · rintro ⟨u₁, u₂, hu⟩
    obtain ⟨d, hd, hC⟩ := constructionParityMatrix_checkedBy_params hL hu
    exact ⟨Fin L × Fin 3, inferInstance, inferInstance,
      (constructionParityMatrix u₁ u₂).checkedBy, d, hd, hC⟩

/-! ### 2. Bu's Spread Existence and $2$-Spread of $\mathbb{F}_q^4$ -/

section SpreadExistence

/-- **Bu's spread existence theorem**: over any finite field `F` of cardinality
`q`, for `1 ≤ t` and `t ∣ m`, there exists a `(t - 1)`-spread `S` of `Fin m → F` of cardinality
`(q ^ m - 1) / (q ^ t - 1)`. -/
theorem bu_spread_exists (F : Type*) [Field F] [Fintype F] {t m : ℕ}
    (ht : 1 ≤ t) (hdvd : t ∣ m) :
    ∃ S : Set (Submodule F (Fin m → F)),
      Projectivization.IsSpread t S ∧
        S.ncard = (Fintype.card F ^ m - 1) / (Fintype.card F ^ t - 1) :=
  exists_isSpread_fin_ncard_eq F ht hdvd

/-- **Existence of a `2`-spread of `Fin 4 → F` of cardinality `q ^ 2 + 1`**:
over any finite field `F` of cardinality `q`, there exists a `1`-spread (partition into
`2`-dimensional subspaces) of `Fin 4 → F` of cardinality `q ^ 2 + 1`. -/
theorem two_spread_fin_four (F : Type*) [Field F] [Fintype F] :
    ∃ S : Set (Submodule F (Fin 4 → F)),
      Projectivization.IsSpread 2 S ∧ S.ncard = Fintype.card F ^ 2 + 1 :=
  exists_two_spread_fin_four F

end SpreadExistence

end Papers.arxiv_2207_02994
