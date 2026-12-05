module

public import Papers.arxiv_2208_02120.Defs
public import PaperLib.GroupTheory.Braid.ArtinFaithfulness
public import PaperLib.GroupTheory.Braid.GarsideTwist
public import PaperLib.GroupTheory.Braid.ArtinRepresentation
public import PaperLib.GroupTheory.Braid.PureBraidCombing

import Mathlib.Tactic.Group

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caroline Namanya, "Pure braid group
   presentations via longest elements", arXiv:2208.02120v1, https://arxiv.org/abs/2208.02120,
   DOI: https://doi.org/10.1016/j.jalgebra.2023.02.033. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-!
# Classical Artin Presentation of the Pure Braid Group

This module formalizes the classical Artin–Fadell–Van Buskirk presentation of the pure braid group
`PB_{A_n} = pureSubgroup (n + 1)` on generators `A_{i,j} = A_{j,i} = σ_{i,j}^2` (`1 ≤ i < j ≤
n + 1`) and the five families of conjugation relations `R_1`, following Section 2.1 of Caroline
Namanya, *Pure braid group presentations via longest elements* (`arXiv:2208.02120v1`).

We construct the presented group `ClassicalGroup n`, prove that the Artin pure braid generators
`artinPureGen n i j` satisfy all five relations of `R_1`, and establish the group isomorphism
`classicalEquiv n : ClassicalGroup n ≃* pureSubgroup (n + 1)` by induction on `n` via Artin
combing (`pureBraidCombingEquiv`), using only standard Lean axioms.
-/

namespace Papers.arxiv_2208_02120

open TauCeti TauCeti.BraidGroup

section ClassicalPresentedGroup

public section

/-- Ordered index pairs `(i, j)` with `1 ≤ i < j ≤ n + 1` indexing the generators of the classical
pure braid presentation on `n + 1` strands. -/
abbrev ClassicalPair (n : ℕ) : Type :=
  { p : ℕ × ℕ // 1 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ n + 1 }

/-- Free-group generator corresponding to an unordered pair `{i, j}`, equal to `1` outside valid
pairs `1 ≤ min i j < max i j ≤ n + 1`. -/
def classicalFreeGen (n i j : ℕ) : FreeGroup (ClassicalPair n) :=
  if h : 1 ≤ min i j ∧ min i j < max i j ∧ max i j ≤ n + 1 then
    FreeGroup.of ⟨(min i j, max i j), h⟩
  else 1

theorem classicalFreeGen_def (n i j : ℕ) :
    classicalFreeGen n i j =
      if h : 1 ≤ min i j ∧ min i j < max i j ∧ max i j ≤ n + 1 then
        FreeGroup.of ⟨(min i j, max i j), h⟩
      else 1 :=
  (rfl)

theorem classicalFreeGen_comm (n i j : ℕ) :
    classicalFreeGen n i j = classicalFreeGen n j i := by
  simp only [classicalFreeGen_def, min_comm, max_comm]

theorem classicalFreeGen_eq {n i j : ℕ} (h1 : 1 ≤ i) (h2 : i < j) (h3 : j ≤ n + 1) :
    classicalFreeGen n i j = FreeGroup.of ⟨(i, j), ⟨h1, h2, h3⟩⟩ := by
  have hmin : min i j = i := Nat.min_eq_left h2.le
  have hmax : max i j = j := Nat.max_eq_right h2.le
  rw [classicalFreeGen_def]
  split_ifs with hc
  · congr 1
    ext <;> simp [hmin, hmax]
  · exact (hc (by rw [hmin, hmax]; exact ⟨h1, h2, h3⟩)).elim

theorem classicalFreeGen_of_not {n i j : ℕ}
    (h : ¬ (1 ≤ min i j ∧ min i j < max i j ∧ max i j ≤ n + 1)) :
    classicalFreeGen n i j = 1 := by
  rw [classicalFreeGen_def, dite_eq_right_iff.mpr (fun hc ↦ (h hc).elim)]

/-- Relator set for the classical Artin presentation of the pure braid group on `n + 1` strands,
encoding the five conjugation families of `R_1`. -/
def classicalRelSet (n : ℕ) : Set (FreeGroup (ClassicalPair n)) :=
  { w | ∃ r s i j,
      (1 ≤ r ∧ r < s ∧ s < i ∧ i < j ∧ j ≤ n + 1 ∧
        w = (classicalFreeGen n r s)⁻¹ * classicalFreeGen n i j *
          classicalFreeGen n r s * (classicalFreeGen n i j)⁻¹) ∨
      (1 ≤ i ∧ i < r ∧ r < s ∧ s < j ∧ j ≤ n + 1 ∧
        w = (classicalFreeGen n r s)⁻¹ * classicalFreeGen n i j *
          classicalFreeGen n r s * (classicalFreeGen n i j)⁻¹) ∨
      (1 ≤ r ∧ r < i ∧ i < j ∧ j ≤ n + 1 ∧
        w = (classicalFreeGen n r i)⁻¹ * classicalFreeGen n i j *
          classicalFreeGen n r i *
          (classicalFreeGen n r j * classicalFreeGen n i j *
            (classicalFreeGen n r j)⁻¹)⁻¹) ∨
      (1 ≤ i ∧ i < s ∧ s < j ∧ j ≤ n + 1 ∧
        w = (classicalFreeGen n i s)⁻¹ * classicalFreeGen n i j *
          classicalFreeGen n i s *
          ((classicalFreeGen n i j * classicalFreeGen n s j) *
            classicalFreeGen n i j *
            (classicalFreeGen n i j * classicalFreeGen n s j)⁻¹)⁻¹) ∨
      (1 ≤ r ∧ r < i ∧ i < s ∧ s < j ∧ j ≤ n + 1 ∧
        let c := classicalFreeGen n r j * classicalFreeGen n s j *
          (classicalFreeGen n r j)⁻¹ * (classicalFreeGen n s j)⁻¹
        w = (classicalFreeGen n r s)⁻¹ * classicalFreeGen n i j *
          classicalFreeGen n r s * (c * classicalFreeGen n i j * c⁻¹)⁻¹) }

theorem classicalRelSet_def (n : ℕ) :
    classicalRelSet n =
      { w | ∃ r s i j,
          (1 ≤ r ∧ r < s ∧ s < i ∧ i < j ∧ j ≤ n + 1 ∧
            w = (classicalFreeGen n r s)⁻¹ * classicalFreeGen n i j *
              classicalFreeGen n r s * (classicalFreeGen n i j)⁻¹) ∨
          (1 ≤ i ∧ i < r ∧ r < s ∧ s < j ∧ j ≤ n + 1 ∧
            w = (classicalFreeGen n r s)⁻¹ * classicalFreeGen n i j *
              classicalFreeGen n r s * (classicalFreeGen n i j)⁻¹) ∨
          (1 ≤ r ∧ r < i ∧ i < j ∧ j ≤ n + 1 ∧
            w = (classicalFreeGen n r i)⁻¹ * classicalFreeGen n i j *
              classicalFreeGen n r i *
              (classicalFreeGen n r j * classicalFreeGen n i j *
                (classicalFreeGen n r j)⁻¹)⁻¹) ∨
          (1 ≤ i ∧ i < s ∧ s < j ∧ j ≤ n + 1 ∧
            w = (classicalFreeGen n i s)⁻¹ * classicalFreeGen n i j *
              classicalFreeGen n i s *
              ((classicalFreeGen n i j * classicalFreeGen n s j) *
                classicalFreeGen n i j *
                (classicalFreeGen n i j * classicalFreeGen n s j)⁻¹)⁻¹) ∨
          (1 ≤ r ∧ r < i ∧ i < s ∧ s < j ∧ j ≤ n + 1 ∧
            let c := classicalFreeGen n r j * classicalFreeGen n s j *
              (classicalFreeGen n r j)⁻¹ * (classicalFreeGen n s j)⁻¹
            w = (classicalFreeGen n r s)⁻¹ * classicalFreeGen n i j *
              classicalFreeGen n r s * (c * classicalFreeGen n i j * c⁻¹)⁻¹) } :=
  (rfl)

/-- The classically presented pure braid group on `n + 1` strands. -/
abbrev ClassicalGroup (n : ℕ) : Type :=
  PresentedGroup (classicalRelSet n)

/-- Generator `A_{i,j} = A_{j,i}` of `ClassicalGroup n`, equal to `1` outside valid pairs. -/
def classicalGen (n i j : ℕ) : ClassicalGroup n :=
  PresentedGroup.mk (classicalRelSet n) (classicalFreeGen n i j)

theorem classicalGen_def (n i j : ℕ) :
    classicalGen n i j = PresentedGroup.mk (classicalRelSet n) (classicalFreeGen n i j) :=
  (rfl)

theorem classicalGen_comm (n i j : ℕ) : classicalGen n i j = classicalGen n j i := by
  rw [classicalGen_def, classicalFreeGen_comm, ← classicalGen_def]

theorem classicalGen_eq_of {n i j : ℕ} (h1 : 1 ≤ i) (h2 : i < j) (h3 : j ≤ n + 1) :
    classicalGen n i j = PresentedGroup.of ⟨(i, j), ⟨h1, h2, h3⟩⟩ := by
  rw [classicalGen_def, classicalFreeGen_eq h1 h2 h3]
  rfl

theorem classicalGen_of_not {n i j : ℕ}
    (h : ¬ (1 ≤ min i j ∧ min i j < max i j ∧ max i j ≤ n + 1)) :
    classicalGen n i j = 1 := by
  rw [classicalGen_def, classicalFreeGen_of_not h, map_one]

/-- Disjoint intervals relation (`r < s < i < j`): `A_{r,s}⁻¹ A_{i,j} A_{r,s} = A_{i,j}`. -/
theorem classicalGen_rel_disjoint {n r s i j : ℕ} (h1 : 1 ≤ r) (h2 : r < s) (h3 : s < i)
    (h4 : i < j) (h5 : j ≤ n + 1) :
    (classicalGen n r s)⁻¹ * classicalGen n i j * classicalGen n r s = classicalGen n i j := by
  have hmem : (classicalFreeGen n r s)⁻¹ * classicalFreeGen n i j * classicalFreeGen n r s *
      (classicalFreeGen n i j)⁻¹ ∈ classicalRelSet n := by
    rw [classicalRelSet_def]
    exact ⟨r, s, i, j, Or.inl ⟨h1, h2, h3, h4, h5, rfl⟩⟩
  have hmk := PresentedGroup.mk_eq_mk_of_mul_inv_mem hmem
  simpa only [map_mul, map_inv, ← classicalGen_def] using hmk

/-- Nested intervals relation (`i < r < s < j`): `A_{r,s}⁻¹ A_{i,j} A_{r,s} = A_{i,j}`. -/
theorem classicalGen_rel_nested {n r s i j : ℕ} (h1 : 1 ≤ i) (h2 : i < r) (h3 : r < s)
    (h4 : s < j) (h5 : j ≤ n + 1) :
    (classicalGen n r s)⁻¹ * classicalGen n i j * classicalGen n r s = classicalGen n i j := by
  have hmem : (classicalFreeGen n r s)⁻¹ * classicalFreeGen n i j * classicalFreeGen n r s *
      (classicalFreeGen n i j)⁻¹ ∈ classicalRelSet n := by
    rw [classicalRelSet_def]
    exact ⟨r, s, i, j, Or.inr (Or.inl ⟨h1, h2, h3, h4, h5, rfl⟩)⟩
  have hmk := PresentedGroup.mk_eq_mk_of_mul_inv_mem hmem
  simpa only [map_mul, map_inv, ← classicalGen_def] using hmk

/-- Shared middle endpoint relation (`r < s = i < j`). -/
theorem classicalGen_rel_adj {n r i j : ℕ} (h1 : 1 ≤ r) (h2 : r < i) (h3 : i < j)
    (h4 : j ≤ n + 1) :
    (classicalGen n r i)⁻¹ * classicalGen n i j * classicalGen n r i =
      classicalGen n r j * classicalGen n i j * (classicalGen n r j)⁻¹ := by
  have hmem : (classicalFreeGen n r i)⁻¹ * classicalFreeGen n i j * classicalFreeGen n r i *
      (classicalFreeGen n r j * classicalFreeGen n i j * (classicalFreeGen n r j)⁻¹)⁻¹ ∈
      classicalRelSet n := by
    rw [classicalRelSet_def]
    exact ⟨r, i, i, j, Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, h4, rfl⟩))⟩
  have hmk := PresentedGroup.mk_eq_mk_of_mul_inv_mem hmem
  simpa only [map_mul, map_inv, ← classicalGen_def] using hmk

/-- Shared left endpoint relation (`r = i < s < j`). -/
theorem classicalGen_rel_eq_left {n i s j : ℕ} (h1 : 1 ≤ i) (h2 : i < s) (h3 : s < j)
    (h4 : j ≤ n + 1) :
    (classicalGen n i s)⁻¹ * classicalGen n i j * classicalGen n i s =
      (classicalGen n i j * classicalGen n s j) * classicalGen n i j *
        (classicalGen n i j * classicalGen n s j)⁻¹ := by
  have hmem : (classicalFreeGen n i s)⁻¹ * classicalFreeGen n i j * classicalFreeGen n i s *
      ((classicalFreeGen n i j * classicalFreeGen n s j) * classicalFreeGen n i j *
        (classicalFreeGen n i j * classicalFreeGen n s j)⁻¹)⁻¹ ∈ classicalRelSet n := by
    rw [classicalRelSet_def]
    exact ⟨i, s, i, j, Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, h4, rfl⟩)))⟩
  have hmk := PresentedGroup.mk_eq_mk_of_mul_inv_mem hmem
  simpa only [map_mul, map_inv, ← classicalGen_def] using hmk

/-- Interleaving intervals relation (`r < i < s < j`). -/
theorem classicalGen_rel_interleave {n r i s j : ℕ} (h1 : 1 ≤ r) (h2 : r < i) (h3 : i < s)
    (h4 : s < j) (h5 : j ≤ n + 1) :
    (classicalGen n r s)⁻¹ * classicalGen n i j * classicalGen n r s =
      (classicalGen n r j * classicalGen n s j * (classicalGen n r j)⁻¹ *
          (classicalGen n s j)⁻¹) *
        classicalGen n i j *
        (classicalGen n r j * classicalGen n s j * (classicalGen n r j)⁻¹ *
          (classicalGen n s j)⁻¹)⁻¹ := by
  let c := classicalFreeGen n r j * classicalFreeGen n s j *
    (classicalFreeGen n r j)⁻¹ * (classicalFreeGen n s j)⁻¹
  have hmem : (classicalFreeGen n r s)⁻¹ * classicalFreeGen n i j * classicalFreeGen n r s *
      (c * classicalFreeGen n i j * c⁻¹)⁻¹ ∈ classicalRelSet n := by
    rw [classicalRelSet_def]
    exact ⟨r, s, i, j, Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, h4, h5, rfl⟩)))⟩
  have hmk := PresentedGroup.mk_eq_mk_of_mul_inv_mem hmem
  simpa only [c, map_mul, map_inv, ← classicalGen_def] using hmk

theorem classicalGen_comm_of_disjoint {n r s i j : ℕ} (h1 : 1 ≤ r) (h2 : r < s) (h3 : s < i)
    (h4 : i < j) (h5 : j ≤ n + 1) :
    classicalGen n r s * classicalGen n i j = classicalGen n i j * classicalGen n r s := by
  have h := classicalGen_rel_disjoint h1 h2 h3 h4 h5
  calc
    classicalGen n r s * classicalGen n i j
      = classicalGen n r s * ((classicalGen n r s)⁻¹ * classicalGen n i j *
          classicalGen n r s) := by rw [h]
    _ = classicalGen n i j * classicalGen n r s := by group

theorem classicalGen_comm_of_nested {n r s i j : ℕ} (h1 : 1 ≤ i) (h2 : i < r) (h3 : r < s)
    (h4 : s < j) (h5 : j ≤ n + 1) :
    classicalGen n r s * classicalGen n i j = classicalGen n i j * classicalGen n r s := by
  have h := classicalGen_rel_nested h1 h2 h3 h4 h5
  calc
    classicalGen n r s * classicalGen n i j
      = classicalGen n r s * ((classicalGen n r s)⁻¹ * classicalGen n i j *
          classicalGen n r s) := by rw [h]
    _ = classicalGen n i j * classicalGen n r s := by group

/-- Universal property of `ClassicalGroup n`: any family `f : ℕ → ℕ → G` satisfying the five
conjugation relations of `R_1` on valid pairs `1 ≤ i < j ≤ n + 1` induces a group homomorphism
`ClassicalGroup n →* G`. -/
def ClassicalGroup.lift {n : ℕ} {G : Type*} [Group G] (f : ℕ → ℕ → G)
    (h_disj : ∀ r s i j, 1 ≤ r → r < s → s < i → i < j → j ≤ n + 1 →
      (f r s)⁻¹ * f i j * f r s = f i j)
    (h_nest : ∀ r s i j, 1 ≤ i → i < r → r < s → s < j → j ≤ n + 1 →
      (f r s)⁻¹ * f i j * f r s = f i j)
    (h_adj : ∀ r i j, 1 ≤ r → r < i → i < j → j ≤ n + 1 →
      (f r i)⁻¹ * f i j * f r i = f r j * f i j * (f r j)⁻¹)
    (h_left : ∀ i s j, 1 ≤ i → i < s → s < j → j ≤ n + 1 →
      (f i s)⁻¹ * f i j * f i s = (f i j * f s j) * f i j * (f i j * f s j)⁻¹)
    (h_inter : ∀ r i s j, 1 ≤ r → r < i → i < s → s < j → j ≤ n + 1 →
      (f r s)⁻¹ * f i j * f r s =
        (f r j * f s j * (f r j)⁻¹ * (f s j)⁻¹) * f i j *
          (f r j * f s j * (f r j)⁻¹ * (f s j)⁻¹)⁻¹) :
    ClassicalGroup n →* G :=
  PresentedGroup.toGroup (f := fun p : ClassicalPair n ↦ f p.1.1 p.1.2) <| by
    intro w hw
    rw [classicalRelSet_def] at hw
    rcases hw with ⟨r, s, i, j, h | h | h | h | h⟩
    · rcases h with ⟨h1, h2, h3, h4, h5, rfl⟩
      simp only [map_mul, map_inv, classicalFreeGen_eq (n := n) h1 h2 (by omega),
        classicalFreeGen_eq (n := n) (by omega) h4 h5, FreeGroup.lift_apply_of]
      rw [h_disj r s i j h1 h2 h3 h4 h5, mul_inv_cancel]
    · rcases h with ⟨h1, h2, h3, h4, h5, rfl⟩
      simp only [map_mul, map_inv, classicalFreeGen_eq (n := n) (by omega) h3 (by omega),
        classicalFreeGen_eq (n := n) h1 (by omega) h5, FreeGroup.lift_apply_of]
      rw [h_nest r s i j h1 h2 h3 h4 h5, mul_inv_cancel]
    · rcases h with ⟨h1, h2, h3, h4, rfl⟩
      simp only [map_mul, map_inv, classicalFreeGen_eq (n := n) h1 h2 (by omega),
        classicalFreeGen_eq (n := n) (by omega) h3 h4,
        classicalFreeGen_eq (n := n) h1 (by omega) h4, FreeGroup.lift_apply_of]
      rw [h_adj r i j h1 h2 h3 h4]
      group
    · rcases h with ⟨h1, h2, h3, h4, rfl⟩
      simp only [map_mul, map_inv, classicalFreeGen_eq (n := n) h1 h2 (by omega),
        classicalFreeGen_eq (n := n) h1 (by omega) h4,
        classicalFreeGen_eq (n := n) (by omega) h3 h4, FreeGroup.lift_apply_of]
      rw [h_left i s j h1 h2 h3 h4]
      group
    · rcases h with ⟨h1, h2, h3, h4, h5, rfl⟩
      simp only [map_mul, map_inv,
        classicalFreeGen_eq (n := n) (i := r) (j := s) h1 (by omega) (by omega),
        classicalFreeGen_eq (n := n) (i := i) (j := j) (by omega) (by omega) h5,
        classicalFreeGen_eq (n := n) (i := r) (j := j) h1 (by omega) h5,
        classicalFreeGen_eq (n := n) (i := s) (j := j) (by omega) h4 h5,
        FreeGroup.lift_apply_of]
      rw [h_inter r i s j h1 h2 h3 h4 h5]
      group

@[simp]
theorem ClassicalGroup.lift_classicalGen {n : ℕ} {G : Type*} [Group G] (f : ℕ → ℕ → G)
    (h_disj : ∀ r s i j, 1 ≤ r → r < s → s < i → i < j → j ≤ n + 1 →
      (f r s)⁻¹ * f i j * f r s = f i j)
    (h_nest : ∀ r s i j, 1 ≤ i → i < r → r < s → s < j → j ≤ n + 1 →
      (f r s)⁻¹ * f i j * f r s = f i j)
    (h_adj : ∀ r i j, 1 ≤ r → r < i → i < j → j ≤ n + 1 →
      (f r i)⁻¹ * f i j * f r i = f r j * f i j * (f r j)⁻¹)
    (h_left : ∀ i s j, 1 ≤ i → i < s → s < j → j ≤ n + 1 →
      (f i s)⁻¹ * f i j * f i s = (f i j * f s j) * f i j * (f i j * f s j)⁻¹)
    (h_inter : ∀ r i s j, 1 ≤ r → r < i → i < s → s < j → j ≤ n + 1 →
      (f r s)⁻¹ * f i j * f r s =
        (f r j * f s j * (f r j)⁻¹ * (f s j)⁻¹) * f i j *
          (f r j * f s j * (f r j)⁻¹ * (f s j)⁻¹)⁻¹)
    {i j : ℕ} (h1 : 1 ≤ i) (h2 : i < j) (h3 : j ≤ n + 1) :
    ClassicalGroup.lift f h_disj h_nest h_adj h_left h_inter (classicalGen n i j) = f i j := by
  rw [classicalGen_eq_of h1 h2 h3]
  exact PresentedGroup.toGroup.of _

theorem ClassicalGroup.hom_ext {n : ℕ} {G : Type*} [Group G]
    {φ ψ : ClassicalGroup n →* G}
    (h : ∀ i j, 1 ≤ i → i < j → j ≤ n + 1 → φ (classicalGen n i j) = ψ (classicalGen n i j)) :
    φ = ψ := by
  apply PresentedGroup.ext
  rintro ⟨⟨i, j⟩, h1, h2, h3⟩
  rw [← classicalGen_eq_of h1 h2 h3]
  exact h i j h1 h2 h3

theorem ClassicalGroup.induction_on {n : ℕ} {P : ClassicalGroup n → Prop}
    (x : ClassicalGroup n)
    (h_gen : ∀ i j, 1 ≤ i → i < j → j ≤ n + 1 → P (classicalGen n i j))
    (h_one : P 1)
    (h_mul : ∀ a b, P a → P b → P (a * b))
    (h_inv : ∀ a, P a → P a⁻¹) :
    P x := by
  let H : Subgroup (ClassicalGroup n) :=
    { carrier := { a | P a }
      mul_mem' := fun ha hb ↦ h_mul _ _ ha hb
      one_mem' := h_one
      inv_mem' := fun ha ↦ h_inv _ ha }
  exact PresentedGroup.generated_by (classicalRelSet n) H (fun ⟨⟨i, j⟩, h1, h2, h3⟩ ↦ by
    rw [← classicalGen_eq_of h1 h2 h3]
    exact h_gen i j h1 h2 h3) x

end

end ClassicalPresentedGroup

section ArtinActionAndInversion

public section

/-- Compute the Artin representation of `pureBraidGen a b hab` (`a < b`) on `FreeGroup.of k`. -/
theorem artinRep_pureBraidGen_of {m : ℕ} (a b : Fin m) (hab : a < b) (k : Fin m) :
    artinRep m (pureBraidGen a b hab) (FreeGroup.of k) =
      if k < a ∨ b < k then FreeGroup.of k
      else if k = a then
        FreeGroup.of a * FreeGroup.of b * FreeGroup.of a * (FreeGroup.of b)⁻¹ * (FreeGroup.of a)⁻¹
      else if k = b then
        FreeGroup.of a * FreeGroup.of b * (FreeGroup.of a)⁻¹
      else
        (FreeGroup.of a * FreeGroup.of b * (FreeGroup.of a)⁻¹ * (FreeGroup.of b)⁻¹) *
          FreeGroup.of k *
          (FreeGroup.of a * FreeGroup.of b * (FreeGroup.of a)⁻¹ * (FreeGroup.of b)⁻¹)⁻¹ := by
  obtain ⟨d, hd⟩ : ∃ d, b.1 - a.1 - 1 = d := ⟨_, rfl⟩
  induction d generalizing a k with
  | zero =>
    have hadj : a.1 + 1 = b.1 := by have := hab; omega
    have hlt : a.1 < m - 1 := by have := b.2; omega
    let i : Fin (m - 1) := ⟨a.1, hlt⟩
    have ha_eq : a = strand i := Fin.ext (by simp [val_strand, i])
    have hb_eq : b = strandSucc i := Fin.ext (by simp [val_strandSucc, i, hadj])
    have hof_a : FreeGroup.of a = FreeGroup.of (strand i) := congrArg FreeGroup.of ha_eq
    have hof_b : FreeGroup.of b = FreeGroup.of (strandSucc i) := congrArg FreeGroup.of hb_eq
    rw [pureBraidGen_of_succ hab hadj, sq, map_mul, MulAut.mul_apply]
    change (artinRep m (sigma i)) ((artinRep m (sigma i)) (FreeGroup.of k)) = _
    by_cases hkb : k < a ∨ b < k
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hkb).elim)]
      have hne1 : k ≠ strand i := by intro h; subst h; simp [ha_eq] at hkb; omega
      have hne2 : k ≠ strandSucc i := by intro h; subst h; simp [hb_eq] at hkb; omega
      rw [artinRep_sigma_of_ne i hne1 hne2, artinRep_sigma_of_ne i hne1 hne2]
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hkb h).elim)]
      by_cases hka : k = a
      · rw [ite_eq_left_iff.mpr (fun h ↦ (h hka).elim), hka, hof_a, artinRep_sigma_strand,
          map_mul, map_mul, map_inv, artinRep_sigma_strand, artinRep_sigma_strandSucc,
          ← hof_a, ← hof_b]
        group
      · rw [ite_eq_right_iff.mpr (fun h ↦ (hka h).elim)]
        have hkbeq : k = b := by
          apply Fin.ext
          have := Fin.ext_iff.not.mp hka
          simp only [Fin.lt_def, not_or, not_lt] at hkb
          omega
        rw [ite_eq_left_iff.mpr (fun h ↦ (h hkbeq).elim), hkbeq, hof_b,
          artinRep_sigma_strandSucc, artinRep_sigma_strand, ← hof_a, ← hof_b]
  | succ d ih =>
    have hstep : a.1 + 1 < b.1 := by have := hab; omega
    have hlt : a.1 < m - 1 := by have := b.2; omega
    let i : Fin (m - 1) := ⟨a.1, hlt⟩
    let a' : Fin m := ⟨a.1 + 1, by have := b.2; omega⟩
    have ha_eq : a = strand i := Fin.ext (by simp [val_strand, i])
    have ha'_eq : a' = strandSucc i := Fin.ext (by simp [val_strandSucc, a', i])
    have hof_a : FreeGroup.of a = FreeGroup.of (strand i) := congrArg FreeGroup.of ha_eq
    have hof_a' : FreeGroup.of a' = FreeGroup.of (strandSucc i) := congrArg FreeGroup.of ha'_eq
    have hb_ne1 : b ≠ strand i := by intro h; have := congrArg Fin.val h; simp [i] at this; omega
    have hb_ne2 : b ≠ strandSucc i := by
      intro h; have := congrArg Fin.val h; simp [i] at this; omega
    have hPb : artinRep m (pureBraidGen a' b (Fin.mk_lt_mk.mpr hstep)) (FreeGroup.of b) =
        FreeGroup.of a' * FreeGroup.of b * (FreeGroup.of a')⁻¹ := by
      rw [ih a' (Fin.mk_lt_mk.mpr hstep) b (by dsimp [a']; omega)]
      have h1 : ¬ (b < a' ∨ b < b) := by simp only [Fin.lt_def, a', not_or, not_lt]; omega
      have h2 : b ≠ a' := by intro h; have := congrArg Fin.val h; simp [a'] at this; omega
      rw [ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim),
        ite_eq_right_iff.mpr (fun h ↦ (h2 h).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
    have hPa' : artinRep m (pureBraidGen a' b (Fin.mk_lt_mk.mpr hstep)) (FreeGroup.of a') =
        FreeGroup.of a' * FreeGroup.of b * FreeGroup.of a' *
          (FreeGroup.of b)⁻¹ * (FreeGroup.of a')⁻¹ := by
      rw [ih a' (Fin.mk_lt_mk.mpr hstep) a' (by dsimp [a']; omega)]
      have h1 : ¬ (a' < a' ∨ b < a') := by simp only [Fin.lt_def, a', not_or, not_lt]; omega
      rw [ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
    have hPa : artinRep m (pureBraidGen a' b (Fin.mk_lt_mk.mpr hstep)) (FreeGroup.of a) =
        FreeGroup.of a := by
      rw [ih a' (Fin.mk_lt_mk.mpr hstep) a (by dsimp [a']; omega)]
      have h1 : a < a' ∨ b < a := Or.inl (by simp only [Fin.lt_def, a']; omega)
      rw [ite_eq_left_iff.mpr (fun h ↦ (h h1).elim)]
    rw [pureBraidGen_step_left hstep, map_mul, map_mul, MulAut.mul_apply, MulAut.mul_apply]
    change (artinRep m (sigma i))
        ((artinRep m (pureBraidGen a' b (Fin.mk_lt_mk.mpr hstep)))
          ((artinRep m (sigma i)⁻¹) (FreeGroup.of k))) = _
    by_cases hkb : k < a ∨ b < k
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hkb).elim)]
      have hne1 : k ≠ strand i := by intro h; subst h; simp [ha_eq] at hkb; omega
      have hne2 : k ≠ strandSucc i := by
        intro h; subst h; simp only [Fin.lt_def, val_strandSucc, i] at hkb; omega
      have hkb' : k < a' ∨ b < k := by
        rcases hkb with h | h
        · exact Or.inl (by simp only [Fin.lt_def, a'] at h ⊢; omega)
        · exact Or.inr h
      rw [artinRep_inv_sigma_of_ne i hne1 hne2,
        ih a' (Fin.mk_lt_mk.mpr hstep) k (by dsimp [a']; omega),
        ite_eq_left_iff.mpr (fun h ↦ (h hkb').elim),
        artinRep_sigma_of_ne i hne1 hne2]
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hkb h).elim)]
      by_cases hka : k = a
      · rw [ite_eq_left_iff.mpr (fun h ↦ (h hka).elim), hka, hof_a, artinRep_inv_sigma_strand,
          ← hof_a', hPa']
        simp only [map_mul, map_inv, hof_a', artinRep_sigma_strandSucc, ← hof_a,
          artinRep_sigma_of_ne i hb_ne1 hb_ne2]
      · rw [ite_eq_right_iff.mpr (fun h ↦ (hka h).elim)]
        by_cases hkbeq : k = b
        · rw [ite_eq_left_iff.mpr (fun h ↦ (h hkbeq).elim), hkbeq,
            artinRep_inv_sigma_of_ne i hb_ne1 hb_ne2, hPb]
          simp only [map_mul, map_inv, hof_a', artinRep_sigma_strandSucc, ← hof_a,
            artinRep_sigma_of_ne i hb_ne1 hb_ne2]
        · rw [ite_eq_right_iff.mpr (fun h ↦ (hkbeq h).elim)]
          by_cases hka' : k = a'
          · rw [hka', hof_a', artinRep_inv_sigma_strandSucc]
            simp only [map_mul, map_inv, ← hof_a, ← hof_a', hPa', hPa]
            simp only [hof_a, artinRep_sigma_strand, hof_a',
              artinRep_sigma_strandSucc, artinRep_sigma_of_ne i hb_ne1 hb_ne2]
            simp only [← hof_a, ← hof_a']
            group
          · have hne1 : k ≠ strand i := by intro h; exact hka (h.trans ha_eq.symm)
            have hne2 : k ≠ strandSucc i := by intro h; exact hka' (h.trans ha'_eq.symm)
            have hlt1 : ¬ (k < a' ∨ b < k) := by
              have hne' := Fin.ext_iff.not.mp hka'
              have hne_a := Fin.ext_iff.not.mp hka
              simp only [Fin.lt_def, not_or, not_lt, a'] at hkb ⊢
              omega
            rw [artinRep_inv_sigma_of_ne i hne1 hne2,
              ih a' (Fin.mk_lt_mk.mpr hstep) k (by dsimp [a']; omega),
              ite_eq_right_iff.mpr (fun h ↦ (hlt1 h).elim),
              ite_eq_right_iff.mpr (fun h ↦ (hka' h).elim),
              ite_eq_right_iff.mpr (fun h ↦ (hkbeq h).elim)]
            simp only [map_mul, map_inv, hof_a', artinRep_sigma_strandSucc, ← hof_a,
              artinRep_sigma_of_ne i hb_ne1 hb_ne2, artinRep_sigma_of_ne i hne1 hne2]

/-- Automorphism of `BraidGroup m` inverting every Artin generator `σ_k ↦ σ_k⁻¹`. -/
def strandInv (m : ℕ) : BraidGroup m ≃* BraidGroup m :=
  (strandRev m).trans (strandRevInv m)

theorem strandInv_def (m : ℕ) : strandInv m = (strandRev m).trans (strandRevInv m) :=
  (rfl)

@[simp]
theorem strandInv_sigma {m : ℕ} (i : Fin (m - 1)) :
    strandInv m (sigma i) = (sigma i)⁻¹ := by
  rw [strandInv_def, MulEquiv.trans_apply, strandRev_sigma, strandRevInv_sigma, Fin.rev_rev]

@[simp]
theorem strandInv_strandInv {m : ℕ} (b : BraidGroup m) :
    strandInv m (strandInv m b) = b := by
  induction b using sigma_induction_on with
  | sigma i => simp
  | one => simp
  | mul a b ha hb => simp [ha, hb]
  | inv a ha => simp [ha]

theorem strandInv_symm (m : ℕ) : (strandInv m).symm = strandInv m := by
  ext b
  apply (strandInv m).injective
  simp

theorem strandInv_mem_pureSubgroup_iff {m : ℕ} (b : BraidGroup m) :
    strandInv m b ∈ pureSubgroup m ↔ b ∈ pureSubgroup m := by
  rw [strandInv_def, MulEquiv.trans_apply, strandRevInv_mem_pureSubgroup_iff,
    strandRev_mem_pureSubgroup_iff]

theorem strandInv_castSuccHom {m : ℕ} (b : BraidGroup m) :
    strandInv (m + 1) (castSuccHom m b) = castSuccHom m (strandInv m b) := by
  induction b using sigma_induction_on with
  | sigma i =>
    rw [castSuccHom_sigma, strandInv_sigma, strandInv_sigma, map_inv, castSuccHom_sigma]
  | one => simp
  | mul a b ha hb => simp [ha, hb]
  | inv a ha => simp [ha]

private lemma sigma_comm_ascSweep {m i len k : ℕ} (hk : i + len + 1 ≤ k) (hkm : k < m - 1) :
    sigma ⟨k, hkm⟩ * ascSweep m i len = ascSweep m i len * sigma ⟨k, hkm⟩ := by
  induction len with
  | zero => simp
  | succ len ih =>
    rw [ascSweep_succ, ← mul_assoc, ih (by omega), mul_assoc, ← sigmaNat_eq_sigma hkm,
      sigmaNat_mul_sigmaNat_comm (Or.inr (by omega)), mul_assoc]

private lemma inv_sigma_conj_inv_sigma {m : ℕ} {k : ℕ} (hk : k + 1 < m - 1) :
    (sigma (n := m) ⟨k + 1, hk⟩)⁻¹ * (sigma (n := m) ⟨k, by omega⟩)⁻¹ *
        sigma (n := m) ⟨k + 1, hk⟩ =
      sigma (n := m) ⟨k, by omega⟩ * (sigma (n := m) ⟨k + 1, hk⟩)⁻¹ *
        (sigma (n := m) ⟨k, by omega⟩)⁻¹ := by
  have hb : sigma (n := m) ⟨k, by omega⟩ * sigma (n := m) ⟨k + 1, hk⟩ *
      sigma (n := m) ⟨k, by omega⟩ =
      sigma (n := m) ⟨k + 1, hk⟩ * sigma (n := m) ⟨k, by omega⟩ *
      sigma (n := m) ⟨k + 1, hk⟩ :=
    sigma_braid (Or.inl rfl)
  calc
    (sigma ⟨k + 1, hk⟩)⁻¹ * (sigma ⟨k, by omega⟩)⁻¹ * sigma ⟨k + 1, hk⟩
      = (sigma ⟨k + 1, hk⟩)⁻¹ * (sigma ⟨k, by omega⟩)⁻¹ *
          (sigma ⟨k + 1, hk⟩ * sigma ⟨k, by omega⟩ * sigma ⟨k + 1, hk⟩) *
          (sigma ⟨k + 1, hk⟩)⁻¹ * (sigma ⟨k, by omega⟩)⁻¹ := by group
    _ = (sigma ⟨k + 1, hk⟩)⁻¹ * (sigma ⟨k, by omega⟩)⁻¹ *
          (sigma ⟨k, by omega⟩ * sigma ⟨k + 1, hk⟩ * sigma ⟨k, by omega⟩) *
          (sigma ⟨k + 1, hk⟩)⁻¹ * (sigma ⟨k, by omega⟩)⁻¹ := by rw [← hb]
    _ = sigma ⟨k, by omega⟩ * (sigma ⟨k + 1, hk⟩)⁻¹ * (sigma ⟨k, by omega⟩)⁻¹ := by group

theorem strandInv_artinSigma {n i j : ℕ} (h1 : 1 ≤ i) (h2 : i < j) (h3 : j ≤ n + 1) :
    strandInv (n + 1) (artinSigma n i j) =
      ascSweep (n + 1) (i - 1) (j - 1 - i) * (sigma ⟨j - 2, by omega⟩)⁻¹ *
        (ascSweep (n + 1) (i - 1) (j - 1 - i))⁻¹ := by
  obtain ⟨d, hd⟩ : ∃ d, j - 1 - i = d := ⟨_, rfl⟩
  induction d generalizing j with
  | zero =>
    have hj : j = i + 1 := by omega
    subst hj
    have hidx : (⟨i + 1 - 2, by omega⟩ : Fin n) = ⟨i - 1, by omega⟩ := Fin.ext (by simp)
    rw [artinSigma_eq h1 (Nat.lt_succ_self i) h3, show i + 1 - 1 = i by omega, Nat.sub_self,
      descProd_of_lt (Nat.lt_succ_self i), one_mul, inv_one, mul_one,
      genS_eq_sigma h1 (by omega), strandInv_sigma, hidx, ascSweep_zero, one_mul, inv_one, mul_one]
  | succ d ih =>
    have hlt : i < j - 1 := by omega
    have hstep : artinSigma n i j =
        genS n (j - 1) * artinSigma n i (j - 1) * (genS n (j - 1))⁻¹ := by
      rw [artinSigma_eq h1 h2 h3, artinSigma_eq h1 hlt (by omega),
        show j - 1 - 1 = j - 2 by omega,
        show j - 1 = (j - 2) + 1 by omega, descProd_succ_left (by omega) (by omega)]
      group
    rw [hstep, map_mul, map_mul, map_inv, genS_eq_sigma (by omega) (by omega), strandInv_sigma,
      inv_inv, ih hlt (by omega) (by omega)]
    have hcomm : (sigma (n := n + 1) ⟨j - 2, by omega⟩)⁻¹ *
        ascSweep (n + 1) (i - 1) d =
        ascSweep (n + 1) (i - 1) d * (sigma (n := n + 1) ⟨j - 2, by omega⟩)⁻¹ := by
      have hc := sigma_comm_ascSweep (m := n + 1) (i := i - 1) (len := d) (k := j - 2)
        (by omega) (by omega)
      calc
        (sigma ⟨j - 2, by omega⟩)⁻¹ * ascSweep (n + 1) (i - 1) d
          = (sigma ⟨j - 2, by omega⟩)⁻¹ * (ascSweep (n + 1) (i - 1) d *
              sigma ⟨j - 2, by omega⟩) * (sigma ⟨j - 2, by omega⟩)⁻¹ := by group
        _ = (sigma ⟨j - 2, by omega⟩)⁻¹ * (sigma ⟨j - 2, by omega⟩ *
              ascSweep (n + 1) (i - 1) d) * (sigma ⟨j - 2, by omega⟩)⁻¹ := by rw [← hc]
        _ = ascSweep (n + 1) (i - 1) d * (sigma ⟨j - 2, by omega⟩)⁻¹ := by group
    have hcomm2 : (ascSweep (n + 1) (i - 1) d)⁻¹ * sigma (n := n + 1) ⟨j - 2, by omega⟩ =
        sigma (n := n + 1) ⟨j - 2, by omega⟩ * (ascSweep (n + 1) (i - 1) d)⁻¹ := by
      have hc := sigma_comm_ascSweep (m := n + 1) (i := i - 1) (len := d) (k := j - 2)
        (by omega) (by omega)
      calc
        (ascSweep (n + 1) (i - 1) d)⁻¹ * sigma ⟨j - 2, by omega⟩
          = (ascSweep (n + 1) (i - 1) d)⁻¹ * (sigma ⟨j - 2, by omega⟩ *
              ascSweep (n + 1) (i - 1) d) * (ascSweep (n + 1) (i - 1) d)⁻¹ := by group
        _ = (ascSweep (n + 1) (i - 1) d)⁻¹ * (ascSweep (n + 1) (i - 1) d *
              sigma ⟨j - 2, by omega⟩) * (ascSweep (n + 1) (i - 1) d)⁻¹ := by rw [hc]
        _ = sigma ⟨j - 2, by omega⟩ * (ascSweep (n + 1) (i - 1) d)⁻¹ := by group
    have hidx0 : (⟨j - 1 - 1, by omega⟩ : Fin n) = ⟨j - 2, by omega⟩ := Fin.ext (by simp; omega)
    have hidx1 : (⟨j - 1 - 2, by omega⟩ : Fin n) = ⟨j - 3, by omega⟩ := Fin.ext (by simp; omega)
    have hidx2 : (⟨j - 2, by omega⟩ : Fin n) = ⟨(j - 3) + 1, by omega⟩ := Fin.ext (by simp; omega)
    have hbraid := inv_sigma_conj_inv_sigma (m := n + 1) (k := j - 3) (by omega)
    have hlen0 : j - 1 - 1 - i = d := by omega
    have hlen : j - 1 - i = d + 1 := by omega
    have hsw : ascSweep (n + 1) (i - 1) (d + 1) =
        ascSweep (n + 1) (i - 1) d * sigma ⟨j - 3, by omega⟩ := by
      rw [ascSweep_succ, sigmaNat_eq_sigma (by omega)]
      congr 2; ext; dsimp; omega
    rw [hidx0, hlen0, hlen]
    calc
      (sigma ⟨j - 2, by omega⟩)⁻¹ *
          (ascSweep (n + 1) (i - 1) d * (sigma ⟨j - 1 - 2, by omega⟩)⁻¹ *
            (ascSweep (n + 1) (i - 1) d)⁻¹) *
          sigma ⟨j - 2, by omega⟩
        = ((sigma ⟨j - 2, by omega⟩)⁻¹ * ascSweep (n + 1) (i - 1) d) *
            (sigma ⟨j - 3, by omega⟩)⁻¹ *
            ((ascSweep (n + 1) (i - 1) d)⁻¹ * sigma ⟨j - 2, by omega⟩) := by
          rw [hidx1]; group
      _ = ascSweep (n + 1) (i - 1) d *
            ((sigma ⟨(j - 3) + 1, by omega⟩)⁻¹ * (sigma ⟨j - 3, by omega⟩)⁻¹ *
              sigma ⟨(j - 3) + 1, by omega⟩) *
            (ascSweep (n + 1) (i - 1) d)⁻¹ := by
          rw [hcomm, hcomm2, hidx2]; group
      _ = ascSweep (n + 1) (i - 1) d *
            (sigma ⟨j - 3, by omega⟩ * (sigma ⟨(j - 3) + 1, by omega⟩)⁻¹ *
              (sigma ⟨j - 3, by omega⟩)⁻¹) *
            (ascSweep (n + 1) (i - 1) d)⁻¹ := by rw [hbraid]
      _ = ascSweep (n + 1) (i - 1) (d + 1) * (sigma ⟨j - 2, by omega⟩)⁻¹ *
            (ascSweep (n + 1) (i - 1) (d + 1))⁻¹ := by
          rw [hsw, ← hidx2]; group

/-- `strandInv (n + 1)` maps `artinPureGen n i j` to `(pureBraidGen (i - 1) (j - 1))⁻¹`. -/
theorem strandInv_artinPureGen {n i j : ℕ} (h1 : 1 ≤ i) (h2 : i < j) (h3 : j ≤ n + 1) :
    strandInv (n + 1) (artinPureGen n i j) =
      (pureBraidGen (n := n + 1) ⟨i - 1, by omega⟩ ⟨j - 1, by omega⟩
        (Fin.mk_lt_mk.mpr (by omega)))⁻¹ := by
  rw [artinPureGen_def, map_pow, strandInv_artinSigma h1 h2 h3, conj_pow, pureBraidGen_def]
  have hlen : (j - 1) - 1 - (i - 1) = j - 1 - i := by omega
  have hidx : (⟨(j - 1) - 1, by omega⟩ : Fin n) = ⟨j - 2, by omega⟩ := Fin.ext (by simp; omega)
  dsimp only
  rw [hlen, hidx]
  group

private lemma strandRev_descProd {n a b : ℕ} (h1 : 1 ≤ a) (h2 : a ≤ b) (h3 : b ≤ n) :
    strandRev (n + 1) (descProd n b a) = ascSweep (n + 1) (n - b) (b + 1 - a) := by
  obtain ⟨d, hd⟩ : ∃ d, b - a = d := ⟨_, rfl⟩
  induction d generalizing a with
  | zero =>
    have hab : a = b := by omega
    subst hab
    rw [descProd_self h1, genS_eq_sigma h1 h3, strandRev_sigma,
      show a + 1 - a = 1 by omega, ascSweep_one, sigmaNat_eq_sigma (by omega)]
    congr 1; ext; simp only [Fin.val_rev]; omega
  | succ d ih =>
    have hlt : a < b := by omega
    rw [descProd_succ_right h1 h2, map_mul, ih (by omega) (by omega) (by omega),
      genS_eq_sigma h1 (by omega), strandRev_sigma,
      show b + 1 - a = (b + 1 - (a + 1)) + 1 by omega, ascSweep_succ,
      sigmaNat_eq_sigma (by omega)]
    congr 2; ext; simp only [Fin.val_rev]; omega

/-- `strandRev (n + 1)` maps `artinPureGen n i j` to `pureBraidGen (n + 1 - j) (n + 1 - i)`. -/
theorem strandRev_artinPureGen {n i j : ℕ} (h1 : 1 ≤ i) (h2 : i < j) (h3 : j ≤ n + 1) :
    strandRev (n + 1) (artinPureGen n i j) =
      pureBraidGen (n := n + 1) ⟨n + 1 - j, by omega⟩ ⟨n + 1 - i, by omega⟩
        (Fin.mk_lt_mk.mpr (by omega)) := by
  rw [artinPureGen_eq h1 h2 h3, map_mul, map_mul, map_inv, map_pow,
    genS_eq_sigma h1 (by omega), strandRev_sigma, pureBraidGen_def]
  dsimp only
  have hrev : (⟨i - 1, by omega⟩ : Fin n).rev = ⟨n + 1 - i - 1, by omega⟩ := by
    ext; simp only [Fin.val_rev]; omega
  rw [hrev]
  by_cases hadj : i + 1 = j
  · have h0 : n + 1 - i - 1 - (n + 1 - j) = 0 := by omega
    rw [show j - 1 = i by omega, descProd_of_lt (Nat.lt_succ_self i), h0]
    simp
  · rw [strandRev_descProd (by omega) (by omega) (by omega)]
    have h1' : n - (j - 1) = n + 1 - j := by omega
    have h2' : j - 1 + 1 - (i + 1) = n + 1 - i - 1 - (n + 1 - j) := by omega
    rw [h1', h2']

end

end ArtinActionAndInversion

section ClassicalRelationsInPureBraid

public section

private lemma subBraidEmb_zero_descProd {m n j i : ℕ} (hmn : m ≤ n) (hj : j ≤ m) :
    subBraidEmb n 0 m (by omega) (descProd m j i) = descProd n j i := by
  by_cases hij : 1 ≤ i ∧ i ≤ j
  · rcases hij with ⟨h1, h2⟩
    obtain ⟨d, hd⟩ : ∃ d, j - i = d := ⟨_, rfl⟩
    induction d generalizing j with
    | zero =>
      have : i = j := by omega
      subst this
      rw [descProd_self h1, descProd_self h1, subBraidEmb_genS (by omega) h1 hj, zero_add]
    | succ d ih =>
      have hjm : j = (j - 1) + 1 := by omega
      rw [hjm, descProd_succ_left h1 (by omega), descProd_succ_left h1 (by omega), map_mul,
        subBraidEmb_genS (by omega) (by omega) (by omega), zero_add,
        ih (by omega) (by omega) (by omega)]
  · rw [descProd_def, descProd_def,
      ite_eq_right_iff.mpr (fun h ↦ (hij h).elim),
      ite_eq_right_iff.mpr (fun h ↦ (hij h).elim), map_one]

private lemma subBraidEmb_zero_artinPureGen {m n i j : ℕ} (hmn : m ≤ n) (h1 : 1 ≤ i)
    (h2 : i < j) (h3 : j ≤ m + 1) :
    subBraidEmb n 0 m (by omega) (artinPureGen m i j) = artinPureGen n i j := by
  rw [artinPureGen_eq h1 h2 h3, artinPureGen_eq h1 h2 (by omega),
    map_mul, map_mul, map_inv, map_pow,
    subBraidEmb_zero_descProd hmn (by omega),
    subBraidEmb_genS (by omega) h1 (by omega), zero_add]

private lemma castSuccHom_artinPureGen {n i j : ℕ} (h1 : 1 ≤ i) (h2 : i < j)
    (h3 : j ≤ n + 1) :
    castSuccHom (n + 1) (artinPureGen n i j) = artinPureGen (n + 1) i j := by
  have heq : castSuccHom (n + 1) = subBraidEmb (n + 1) 0 n (by omega) := by
    apply TauCeti.BraidGroup.hom_ext
    intro k
    rw [castSuccHom_sigma, subBraidEmb_sigma]
    congr 1; ext; simp
  rw [heq]
  exact subBraidEmb_zero_artinPureGen (Nat.le_succ n) h1 h2 h3

private lemma strandInv_artinPureGen_last {m i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ m) :
    strandInv (m + 1) (artinPureGen m i (m + 1)) =
      pureLastHom m (FreeGroup.of ⟨i - 1, by omega⟩) := by
  rw [strandInv_artinPureGen h1 (by omega) le_rfl, pureLastHom_of, pureLastGen_def]
  congr 2

private lemma strandInv_conj_artinPureGen_last {m r s i : ℕ} (hr1 : 1 ≤ r) (hrs : r < s)
    (hsm : s ≤ m) (hi1 : 1 ≤ i) (him : i ≤ m) :
    strandInv (m + 1)
        ((artinPureGen m r s)⁻¹ * artinPureGen m i (m + 1) * artinPureGen m r s) =
      pureLastHom m
        (artinRep m
          (pureBraidGen (n := m) ⟨r - 1, by omega⟩ ⟨s - 1, by omega⟩
            (Fin.mk_lt_mk.mpr (by omega)))
          (FreeGroup.of ⟨i - 1, by omega⟩)) := by
  rw [map_mul, map_mul, map_inv, strandInv_artinPureGen hr1 hrs (by omega), inv_inv,
    strandInv_artinPureGen_last hi1 him]
  have hcast :
      pureBraidGen (n := m + 1) ⟨r - 1, by omega⟩ ⟨s - 1, by omega⟩
        (Fin.mk_lt_mk.mpr (by omega)) =
      castSuccHom m
        (pureBraidGen (n := m) ⟨r - 1, by omega⟩ ⟨s - 1, by omega⟩
          (Fin.mk_lt_mk.mpr (by omega))) := by
    rw [castSuccHom_pureBraidGen]
    rfl
  rw [hcast, castSuccHom_mul_pureLastHom_mul_inv]

/-- Disjoint-intervals relation `R_1` (`r < s < i < j`) for `artinPureGen`. -/
theorem artinPureGen_rel_disjoint {n r s i j : ℕ} (h1 : 1 ≤ r) (h2 : r < s) (h3 : s < i)
    (h4 : i < j) (h5 : j ≤ n + 1) :
    (artinPureGen n r s)⁻¹ * artinPureGen n i j * artinPureGen n r s = artinPureGen n i j := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  have hred : (artinPureGen m r s)⁻¹ * artinPureGen m i (m + 1) * artinPureGen m r s =
      artinPureGen m i (m + 1) := by
    apply (strandInv (m + 1)).injective
    rw [strandInv_conj_artinPureGen_last h1 h2 (by omega) (by omega) (by omega),
      artinRep_pureBraidGen_of,
      ite_eq_left_iff.mpr (fun h ↦ (h (Or.inr (by simp [Fin.lt_def]; omega))).elim),
      ← strandInv_artinPureGen_last (by omega) (by omega)]
  have hmap := congrArg (subBraidEmb n 0 m (by omega)) hred
  simpa only [map_mul, map_inv,
    subBraidEmb_zero_artinPureGen (m := m) (n := n) (by omega) h1 h2 (by omega),
    subBraidEmb_zero_artinPureGen (m := m) (n := n) (by omega) (by omega) h4 le_rfl] using hmap

/-- Nested-intervals relation `R_1` (`i < r < s < j`) for `artinPureGen`. -/
theorem artinPureGen_rel_nested {n r s i j : ℕ} (h1 : 1 ≤ i) (h2 : i < r) (h3 : r < s)
    (h4 : s < j) (h5 : j ≤ n + 1) :
    (artinPureGen n r s)⁻¹ * artinPureGen n i j * artinPureGen n r s = artinPureGen n i j := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  have hred : (artinPureGen m r s)⁻¹ * artinPureGen m i (m + 1) * artinPureGen m r s =
      artinPureGen m i (m + 1) := by
    apply (strandInv (m + 1)).injective
    rw [strandInv_conj_artinPureGen_last (by omega) h3 (by omega) h1 (by omega),
      artinRep_pureBraidGen_of,
      ite_eq_left_iff.mpr (fun h ↦ (h (Or.inl (by simp [Fin.lt_def]; omega))).elim),
      ← strandInv_artinPureGen_last h1 (by omega)]
  have hmap := congrArg (subBraidEmb n 0 m (by omega)) hred
  simpa only [map_mul, map_inv,
    subBraidEmb_zero_artinPureGen (m := m) (n := n) (by omega) (by omega) h3 (by omega),
    subBraidEmb_zero_artinPureGen (m := m) (n := n) (by omega) h1 (by omega) le_rfl] using hmap

/-- Shared-middle-endpoint relation `R_1` (`r < s = i < j`) for `artinPureGen`. -/
theorem artinPureGen_rel_adj {n r i j : ℕ} (h1 : 1 ≤ r) (h2 : r < i) (h3 : i < j)
    (h4 : j ≤ n + 1) :
    (artinPureGen n r i)⁻¹ * artinPureGen n i j * artinPureGen n r i =
      artinPureGen n r j * artinPureGen n i j * (artinPureGen n r j)⁻¹ := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  have hred : (artinPureGen m r i)⁻¹ * artinPureGen m i (m + 1) * artinPureGen m r i =
      artinPureGen m r (m + 1) * artinPureGen m i (m + 1) * (artinPureGen m r (m + 1))⁻¹ := by
    apply (strandInv (m + 1)).injective
    rw [strandInv_conj_artinPureGen_last h1 h2 (by omega) (by omega) (by omega),
      artinRep_pureBraidGen_of]
    have hc1 : ¬ ((⟨i - 1, by omega⟩ : Fin m) < ⟨r - 1, by omega⟩ ∨
        (⟨i - 1, by omega⟩ : Fin m) < ⟨i - 1, by omega⟩) := by simp [Fin.lt_def]; omega
    have hc2 : (⟨i - 1, by omega⟩ : Fin m) ≠ ⟨r - 1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    rw [ite_eq_right_iff.mpr (fun h ↦ (hc1 h).elim),
      ite_eq_right_iff.mpr (fun h ↦ (hc2 h).elim),
      ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
    simp only [map_mul, map_inv,
      ← strandInv_artinPureGen_last (m := m) (i := r) h1 (by omega),
      ← strandInv_artinPureGen_last (m := m) (i := i) (by omega) (by omega)]
  have hmap := congrArg (subBraidEmb n 0 m (by omega)) hred
  simpa only [map_mul, map_inv,
    subBraidEmb_zero_artinPureGen (m := m) (n := n) (i := r) (j := i) (by omega) h1 h2 (by omega),
    subBraidEmb_zero_artinPureGen (m := m) (n := n) (i := r) (j := m + 1)
      (by omega) h1 (by omega) le_rfl,
    subBraidEmb_zero_artinPureGen (m := m) (n := n) (i := i) (j := m + 1)
      (by omega) (by omega) h3 le_rfl] using hmap

/-- Shared-left-endpoint relation `R_1` (`r = i < s < j`) for `artinPureGen`. -/
theorem artinPureGen_rel_eq_left {n i s j : ℕ} (h1 : 1 ≤ i) (h2 : i < s) (h3 : s < j)
    (h4 : j ≤ n + 1) :
    (artinPureGen n i s)⁻¹ * artinPureGen n i j * artinPureGen n i s =
      (artinPureGen n i j * artinPureGen n s j) * artinPureGen n i j *
        (artinPureGen n i j * artinPureGen n s j)⁻¹ := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  have hred : (artinPureGen m i s)⁻¹ * artinPureGen m i (m + 1) * artinPureGen m i s =
      (artinPureGen m i (m + 1) * artinPureGen m s (m + 1)) * artinPureGen m i (m + 1) *
        (artinPureGen m i (m + 1) * artinPureGen m s (m + 1))⁻¹ := by
    apply (strandInv (m + 1)).injective
    rw [strandInv_conj_artinPureGen_last h1 h2 (by omega) h1 (by omega),
      artinRep_pureBraidGen_of]
    have hc1 : ¬ ((⟨i - 1, by omega⟩ : Fin m) < ⟨i - 1, by omega⟩ ∨
        (⟨s - 1, by omega⟩ : Fin m) < ⟨i - 1, by omega⟩) := by simp [Fin.lt_def]; omega
    rw [ite_eq_right_iff.mpr (fun h ↦ (hc1 h).elim),
      ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
    simp only [map_mul, map_inv,
      ← strandInv_artinPureGen_last (m := m) (i := i) h1 (by omega),
      ← strandInv_artinPureGen_last (m := m) (i := s) (by omega) (by omega)]
    group
  have hmap := congrArg (subBraidEmb n 0 m (by omega)) hred
  simpa only [map_mul, map_inv,
    subBraidEmb_zero_artinPureGen (m := m) (n := n) (i := i) (j := s) (by omega) h1 h2 (by omega),
    subBraidEmb_zero_artinPureGen (m := m) (n := n) (i := i) (j := m + 1)
      (by omega) h1 (by omega) le_rfl,
    subBraidEmb_zero_artinPureGen (m := m) (n := n) (i := s) (j := m + 1)
      (by omega) (by omega) h3 le_rfl] using hmap

/-- Interleaving-intervals relation `R_1` (`r < i < s < j`) for `artinPureGen`. -/
theorem artinPureGen_rel_interleave {n r i s j : ℕ} (h1 : 1 ≤ r) (h2 : r < i) (h3 : i < s)
    (h4 : s < j) (h5 : j ≤ n + 1) :
    (artinPureGen n r s)⁻¹ * artinPureGen n i j * artinPureGen n r s =
      (artinPureGen n r j * artinPureGen n s j * (artinPureGen n r j)⁻¹ *
          (artinPureGen n s j)⁻¹) *
        artinPureGen n i j *
        (artinPureGen n r j * artinPureGen n s j * (artinPureGen n r j)⁻¹ *
          (artinPureGen n s j)⁻¹)⁻¹ := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  have hred : (artinPureGen m r s)⁻¹ * artinPureGen m i (m + 1) * artinPureGen m r s =
      (artinPureGen m r (m + 1) * artinPureGen m s (m + 1) *
          (artinPureGen m r (m + 1))⁻¹ * (artinPureGen m s (m + 1))⁻¹) *
        artinPureGen m i (m + 1) *
        (artinPureGen m r (m + 1) * artinPureGen m s (m + 1) *
          (artinPureGen m r (m + 1))⁻¹ * (artinPureGen m s (m + 1))⁻¹)⁻¹ := by
    apply (strandInv (m + 1)).injective
    rw [strandInv_conj_artinPureGen_last h1 (by omega) (by omega) (by omega) (by omega),
      artinRep_pureBraidGen_of]
    have hc1 : ¬ ((⟨i - 1, by omega⟩ : Fin m) < ⟨r - 1, by omega⟩ ∨
        (⟨s - 1, by omega⟩ : Fin m) < ⟨i - 1, by omega⟩) := by simp [Fin.lt_def]; omega
    have hc2 : (⟨i - 1, by omega⟩ : Fin m) ≠ ⟨r - 1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have hc3 : (⟨i - 1, by omega⟩ : Fin m) ≠ ⟨s - 1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    rw [ite_eq_right_iff.mpr (fun h ↦ (hc1 h).elim),
      ite_eq_right_iff.mpr (fun h ↦ (hc2 h).elim),
      ite_eq_right_iff.mpr (fun h ↦ (hc3 h).elim)]
    simp only [map_mul, map_inv,
      ← strandInv_artinPureGen_last (m := m) (i := r) h1 (by omega),
      ← strandInv_artinPureGen_last (m := m) (i := i) (by omega) (by omega),
      ← strandInv_artinPureGen_last (m := m) (i := s) (by omega) (by omega)]
  have hmap := congrArg (subBraidEmb n 0 m (by omega)) hred
  simpa only [map_mul, map_inv,
    subBraidEmb_zero_artinPureGen (m := m) (n := n) (i := r) (j := s)
      (by omega) h1 (by omega) (by omega),
    subBraidEmb_zero_artinPureGen (m := m) (n := n) (i := r) (j := m + 1)
      (by omega) h1 (by omega) le_rfl,
    subBraidEmb_zero_artinPureGen (m := m) (n := n) (i := i) (j := m + 1)
      (by omega) (by omega) (by omega) le_rfl,
    subBraidEmb_zero_artinPureGen (m := m) (n := n) (i := s) (j := m + 1)
      (by omega) (by omega) h4 le_rfl] using hmap

/-- Canonical homomorphism from the classical presented pure braid group `ClassicalGroup n` into
`pureSubgroup (n + 1)` sending `classicalGen n i j ↦ artinPureGen n i j`. -/
def classicalToPure (n : ℕ) : ClassicalGroup n →* pureSubgroup (n + 1) :=
  ClassicalGroup.lift
    (fun i j ↦ ⟨artinPureGen n i j, artinPureGen_mem_pureSubgroup n i j⟩)
    (fun _ _ _ _ h1 h2 h3 h4 h5 ↦ Subtype.ext (artinPureGen_rel_disjoint h1 h2 h3 h4 h5))
    (fun _ _ _ _ h1 h2 h3 h4 h5 ↦ Subtype.ext (artinPureGen_rel_nested h1 h2 h3 h4 h5))
    (fun _ _ _ h1 h2 h3 h4 ↦ Subtype.ext (artinPureGen_rel_adj h1 h2 h3 h4))
    (fun _ _ _ h1 h2 h3 h4 ↦ Subtype.ext (artinPureGen_rel_eq_left h1 h2 h3 h4))
    (fun _ _ _ _ h1 h2 h3 h4 h5 ↦ Subtype.ext (artinPureGen_rel_interleave h1 h2 h3 h4 h5))

theorem classicalToPure_def (n : ℕ) :
    classicalToPure n =
      ClassicalGroup.lift
        (fun i j ↦ ⟨artinPureGen n i j, artinPureGen_mem_pureSubgroup n i j⟩)
        (fun _ _ _ _ h1 h2 h3 h4 h5 ↦ Subtype.ext (artinPureGen_rel_disjoint h1 h2 h3 h4 h5))
        (fun _ _ _ _ h1 h2 h3 h4 h5 ↦ Subtype.ext (artinPureGen_rel_nested h1 h2 h3 h4 h5))
        (fun _ _ _ h1 h2 h3 h4 ↦ Subtype.ext (artinPureGen_rel_adj h1 h2 h3 h4))
        (fun _ _ _ h1 h2 h3 h4 ↦ Subtype.ext (artinPureGen_rel_eq_left h1 h2 h3 h4))
        (fun _ _ _ _ h1 h2 h3 h4 h5 ↦
          Subtype.ext (artinPureGen_rel_interleave h1 h2 h3 h4 h5)) :=
  (rfl)

@[simp]
theorem classicalToPure_classicalGen (n i j : ℕ) :
    classicalToPure n (classicalGen n i j) =
      ⟨artinPureGen n i j, artinPureGen_mem_pureSubgroup n i j⟩ := by
  by_cases h : 1 ≤ min i j ∧ min i j < max i j ∧ max i j ≤ n + 1
  · rcases lt_or_gt_of_ne (show i ≠ j by omega) with hij | hji
    · rw [classicalToPure_def, ClassicalGroup.lift_classicalGen _ _ _ _ _ _
        (by omega) hij (by omega)]
    · rw [classicalGen_comm, classicalToPure_def,
        ClassicalGroup.lift_classicalGen _ _ _ _ _ _ (by omega) hji (by omega)]
      exact Subtype.ext (artinPureGen_comm n j i)
  · rw [classicalGen_of_not h, map_one]
    apply Subtype.ext
    change (1 : BraidGroup (n + 1)) = artinPureGen n i j
    rw [artinPureGen_def, artinSigma_def,
      ite_eq_right_iff.mpr (fun hc ↦ (h hc).elim), one_pow]

end

end ClassicalRelationsInPureBraid

section ClassicalEquivConstruction

public section

private def pureStrandInv (m : ℕ) : pureSubgroup m ≃* pureSubgroup m where
  toFun p := ⟨strandInv m p.1, (strandInv_mem_pureSubgroup_iff p.1).mpr p.2⟩
  invFun p := ⟨strandInv m p.1, (strandInv_mem_pureSubgroup_iff p.1).mpr p.2⟩
  left_inv p := Subtype.ext (strandInv_strandInv p.1)
  right_inv p := Subtype.ext (strandInv_strandInv p.1)
  map_mul' p q := Subtype.ext (map_mul (strandInv m) p.1 q.1)

private def classicalIncl (n : ℕ) : ClassicalGroup n →* ClassicalGroup (n + 1) :=
  ClassicalGroup.lift
    (fun i j ↦ classicalGen (n + 1) i j)
    (fun _ _ _ _ h1 h2 h3 h4 h5 ↦ classicalGen_rel_disjoint h1 h2 h3 h4 (by omega))
    (fun _ _ _ _ h1 h2 h3 h4 h5 ↦ classicalGen_rel_nested h1 h2 h3 h4 (by omega))
    (fun _ _ _ h1 h2 h3 h4 ↦ classicalGen_rel_adj h1 h2 h3 (by omega))
    (fun _ _ _ h1 h2 h3 h4 ↦ classicalGen_rel_eq_left h1 h2 h3 (by omega))
    (fun _ _ _ _ h1 h2 h3 h4 h5 ↦ classicalGen_rel_interleave h1 h2 h3 h4 (by omega))

private lemma classicalIncl_classicalGen {n i j : ℕ} (h1 : 1 ≤ i) (h2 : i < j)
    (h3 : j ≤ n + 1) :
    classicalIncl n (classicalGen n i j) = classicalGen (n + 1) i j :=
  ClassicalGroup.lift_classicalGen _ _ _ _ _ _ h1 h2 h3

private def classicalLastHom (n : ℕ) : FreeGroup (Fin (n + 1)) →* ClassicalGroup (n + 1) :=
  FreeGroup.lift (fun k : Fin (n + 1) ↦ classicalGen (n + 1) (k.1 + 1) (n + 2))

private lemma classicalLastHom_of {n : ℕ} (k : Fin (n + 1)) :
    classicalLastHom n (FreeGroup.of k) = classicalGen (n + 1) (k.1 + 1) (n + 2) :=
  FreeGroup.lift_apply_of

private lemma classicalToPure_bijective (n : ℕ) : Function.Bijective (classicalToPure n) := by
  induction n with
  | zero =>
    have hsub1 : Subsingleton (ClassicalGroup 0) := by
      refine ⟨fun x y ↦ ?_⟩
      have h1 : ∀ z : ClassicalGroup 0, z = 1 := by
        intro z
        induction z using ClassicalGroup.induction_on with
        | h_gen i j h1 h2 h3 => omega
        | h_one => rfl
        | h_mul a b ha hb => rw [ha, hb, mul_one]
        | h_inv a ha => rw [ha, inv_one]
      rw [h1 x, h1 y]
    have hsub2 : Subsingleton (pureSubgroup 1) :=
      ⟨fun x y ↦ Subtype.ext (Subsingleton.elim x.1 y.1)⟩
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨1, Subsingleton.elim _ _⟩⟩
  | succ n ih =>
    let ihEquiv : ClassicalGroup n ≃* pureSubgroup (n + 1) :=
      MulEquiv.ofBijective (classicalToPure n) ih
    let rightEquiv : ClassicalGroup n ≃* pureSubgroup (n + 1) :=
      ihEquiv.trans (pureStrandInv (n + 1))
    let φ : ClassicalGroup n →* MulAut (FreeGroup (Fin (n + 1))) :=
      (pureArtinRep (n + 1)).comp rightEquiv.toMonoidHom
    let mapRight :
        FreeGroup (Fin (n + 1)) ⋊[φ] ClassicalGroup n ≃*
          FreeGroup (Fin (n + 1)) ⋊[pureArtinRep (n + 1)] pureSubgroup (n + 1) :=
      { toFun := fun x ↦ ⟨x.left, rightEquiv x.right⟩
        invFun := fun y ↦ ⟨y.left, rightEquiv.symm y.right⟩
        left_inv := fun x ↦ by cases x; simp
        right_inv := fun y ↦ by cases y; simp
        map_mul' := fun x y ↦ by
          ext
          · simp only [SemidirectProduct.mul_left, φ, MonoidHom.comp_apply,
              MulEquiv.coe_toMonoidHom]
          · simp only [SemidirectProduct.mul_right, map_mul] }
    let combEquiv :
        FreeGroup (Fin (n + 1)) ⋊[φ] ClassicalGroup n ≃* pureSubgroup (n + 2) :=
      mapRight.trans ((pureBraidCombingEquiv (n + 1)).trans (pureStrandInv (n + 2)))
    have hcomb_inl : ∀ k : Fin (n + 1),
        combEquiv (SemidirectProduct.inl (FreeGroup.of k)) =
          ⟨artinPureGen (n + 1) (k.1 + 1) (n + 2),
            artinPureGen_mem_pureSubgroup (n + 1) (k.1 + 1) (n + 2)⟩ := by
      intro k
      apply Subtype.ext
      change strandInv (n + 2)
          (pureBraidCombingEquiv (n + 1) ⟨FreeGroup.of k, rightEquiv 1⟩).1 =
        artinPureGen (n + 1) (k.1 + 1) (n + 2)
      rw [map_one, coe_pureBraidCombingEquiv_apply, pureLastHom_of, OneMemClass.coe_one,
        map_one, mul_one]
      apply (strandInv (n + 2)).injective
      rw [strandInv_strandInv, strandInv_artinPureGen_last (by omega) (by omega),
        pureLastHom_of]
      congr 1
    have hcomb_inr : ∀ i j, 1 ≤ i → i < j → j ≤ n + 1 →
        combEquiv (SemidirectProduct.inr (classicalGen n i j)) =
          ⟨artinPureGen (n + 1) i j, artinPureGen_mem_pureSubgroup (n + 1) i j⟩ := by
      intro i j h1 h2 h3
      apply Subtype.ext
      change strandInv (n + 2)
          (pureBraidCombingEquiv (n + 1) ⟨1, rightEquiv (classicalGen n i j)⟩).1 =
        artinPureGen (n + 1) i j
      rw [coe_pureBraidCombingEquiv_apply, map_one, one_mul]
      change strandInv (n + 2)
          (castSuccHom (n + 1) (strandInv (n + 1) (classicalToPure n (classicalGen n i j)).1)) =
        artinPureGen (n + 1) i j
      rw [classicalToPure_classicalGen, strandInv_castSuccHom, strandInv_strandInv,
        castSuccHom_artinPureGen h1 h2 h3]
    have hcompat : ∀ g : ClassicalGroup n,
        (classicalLastHom n).comp (φ g).toMonoidHom =
          (MulAut.conj (classicalIncl n g)).toMonoidHom.comp (classicalLastHom n) := by
      intro g
      induction g using ClassicalGroup.induction_on with
      | h_one =>
        ext k; simp
      | h_mul a b ha hb =>
        ext k
        have ha' := DFunLike.congr_fun ha (φ b (FreeGroup.of k))
        have hb' := DFunLike.congr_fun hb (FreeGroup.of k)
        simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, map_mul, MulAut.mul_apply,
          MulAut.conj_apply] at ha' hb' ⊢
        rw [ha', hb']
        group
      | h_inv a ha =>
        ext k
        have ha' := DFunLike.congr_fun ha ((φ a)⁻¹ (FreeGroup.of k))
        simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at ha' ⊢
        rw [map_inv φ, map_inv (classicalIncl n)]
        have hcancel : φ a ((φ a)⁻¹ (FreeGroup.of k)) = FreeGroup.of k :=
          (φ a).apply_symm_apply _
        rw [hcancel] at ha'
        calc
          classicalLastHom n ((φ a)⁻¹ (FreeGroup.of k))
            = (classicalIncl n a)⁻¹ *
                (classicalIncl n a * classicalLastHom n ((φ a)⁻¹ (FreeGroup.of k)) *
                  (classicalIncl n a)⁻¹) *
                classicalIncl n a := by group
          _ = (classicalIncl n a)⁻¹ * classicalLastHom n (FreeGroup.of k) *
                classicalIncl n a := by rw [← ha']
          _ = (classicalIncl n a)⁻¹ * classicalLastHom n (FreeGroup.of k) *
                (classicalIncl n a)⁻¹⁻¹ := by rw [inv_inv]
      | h_gen r s h1 h2 h3 =>
        have hinv : ∀ k : Fin (n + 1),
            classicalLastHom n ((φ (classicalGen n r s))⁻¹ (FreeGroup.of k)) =
              (classicalIncl n (classicalGen n r s))⁻¹ *
                classicalLastHom n (FreeGroup.of k) *
                classicalIncl n (classicalGen n r s) := by
          intro k
          have hφinv : (φ (classicalGen n r s))⁻¹ =
              artinRep (n + 1)
                (pureBraidGen (n := n + 1) ⟨r - 1, by omega⟩ ⟨s - 1, by omega⟩
                  (Fin.mk_lt_mk.mpr (by omega))) := by
            simp only [φ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, pureArtinRep_apply]
            change (artinRep (n + 1)
                (strandInv (n + 1) (classicalToPure n (classicalGen n r s)).1))⁻¹ = _
            rw [classicalToPure_classicalGen, strandInv_artinPureGen h1 h2 h3, map_inv, inv_inv]
          rw [hφinv, artinRep_pureBraidGen_of, classicalIncl_classicalGen h1 h2 h3,
            classicalLastHom_of]
          have hi1 : 1 ≤ k.1 + 1 := by omega
          have hi2 : k.1 + 1 ≤ n + 1 := by omega
          by_cases hks : k < ⟨r - 1, by omega⟩ ∨ ⟨s - 1, by omega⟩ < k
          · rw [ite_eq_left_iff.mpr (fun h ↦ (h hks).elim), classicalLastHom_of]
            rcases hks with hlt | hgt
            · simp only [Fin.lt_def] at hlt
              exact (classicalGen_rel_nested hi1 (by omega) h2 (by omega) le_rfl).symm
            · simp only [Fin.lt_def] at hgt
              exact (classicalGen_rel_disjoint h1 h2 (by omega) (by omega) le_rfl).symm
          · rw [ite_eq_right_iff.mpr (fun h ↦ (hks h).elim)]
            by_cases hkr : k = ⟨r - 1, by omega⟩
            · rw [ite_eq_left_iff.mpr (fun h ↦ (h hkr).elim)]
              have hkv : k.1 + 1 = r := by
                have := congrArg Fin.val hkr; dsimp at this; omega
              simp only [map_mul, map_inv, classicalLastHom_of,
                show r - 1 + 1 = r by omega, show s - 1 + 1 = s by omega, hkv]
              rw [classicalGen_rel_eq_left h1 h2 (by omega) le_rfl]
              group
            · rw [ite_eq_right_iff.mpr (fun h ↦ (hkr h).elim)]
              by_cases hks' : k = ⟨s - 1, by omega⟩
              · rw [ite_eq_left_iff.mpr (fun h ↦ (h hks').elim)]
                have hkv : k.1 + 1 = s := by
                  have := congrArg Fin.val hks'; dsimp at this; omega
                simp only [map_mul, map_inv, classicalLastHom_of,
                  show r - 1 + 1 = r by omega, show s - 1 + 1 = s by omega, hkv]
                exact (classicalGen_rel_adj h1 h2 (by omega) le_rfl).symm
              · rw [ite_eq_right_iff.mpr (fun h ↦ (hks' h).elim)]
                have hne_r := Fin.ext_iff.not.mp hkr
                have hne_s := Fin.ext_iff.not.mp hks'
                simp only [Fin.lt_def, not_or, not_lt] at hks
                dsimp only at hne_r hne_s hks
                simp only [map_mul, map_inv, classicalLastHom_of,
                  show r - 1 + 1 = r by omega, show s - 1 + 1 = s by omega]
                exact (classicalGen_rel_interleave h1 (by omega) (by omega)
                  (by omega) le_rfl).symm
        have hinvHom : (classicalLastHom n).comp (φ (classicalGen n r s))⁻¹.toMonoidHom =
            (MulAut.conj (classicalIncl n (classicalGen n r s))⁻¹).toMonoidHom.comp
              (classicalLastHom n) := by
          ext k
          simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
          exact hinv k
        ext k
        have h1' := DFunLike.congr_fun hinvHom (φ (classicalGen n r s) (FreeGroup.of k))
        simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
          inv_inv] at h1' ⊢
        have hcancel : (φ (classicalGen n r s))⁻¹ (φ (classicalGen n r s) (FreeGroup.of k)) =
            FreeGroup.of k :=
          (φ (classicalGen n r s)).symm_apply_apply _
        rw [hcancel] at h1'
        calc
          classicalLastHom n (φ (classicalGen n r s) (FreeGroup.of k))
            = classicalIncl n (classicalGen n r s) *
                ((classicalIncl n (classicalGen n r s))⁻¹ *
                  classicalLastHom n (φ (classicalGen n r s) (FreeGroup.of k)) *
                  classicalIncl n (classicalGen n r s)) *
                (classicalIncl n (classicalGen n r s))⁻¹ := by group
          _ = classicalIncl n (classicalGen n r s) * classicalLastHom n (FreeGroup.of k) *
                (classicalIncl n (classicalGen n r s))⁻¹ := by rw [← h1']
    let semiToClassical :
        FreeGroup (Fin (n + 1)) ⋊[φ] ClassicalGroup n →* ClassicalGroup (n + 1) :=
      SemidirectProduct.lift (classicalLastHom n) (classicalIncl n) hcompat
    let invHom : pureSubgroup (n + 2) →* ClassicalGroup (n + 1) :=
      semiToClassical.comp combEquiv.symm.toMonoidHom
    have hcomp1 : (classicalToPure (n + 1)).comp semiToClassical = combEquiv.toMonoidHom := by
      apply SemidirectProduct.hom_ext
      · apply FreeGroup.ext_hom
        intro k
        simp only [semiToClassical, MonoidHom.comp_apply, SemidirectProduct.lift_inl,
          classicalLastHom_of, classicalToPure_classicalGen, MulEquiv.coe_toMonoidHom]
        exact (hcomb_inl k).symm
      · apply ClassicalGroup.hom_ext
        intro i j h1 h2 h3
        simp only [semiToClassical, MonoidHom.comp_apply, SemidirectProduct.lift_inr,
          classicalIncl_classicalGen h1 h2 h3, classicalToPure_classicalGen,
          MulEquiv.coe_toMonoidHom]
        exact (hcomb_inr i j h1 h2 h3).symm
    have hright : Function.RightInverse invHom (classicalToPure (n + 1)) := by
      intro p
      have h := DFunLike.congr_fun hcomp1 (combEquiv.symm p)
      simpa only [invHom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        MulEquiv.apply_symm_apply] using h
    have hleftHom : invHom.comp (classicalToPure (n + 1)) = MonoidHom.id _ := by
      apply ClassicalGroup.hom_ext
      intro i j h1 h2 h3
      simp only [invHom, MonoidHom.comp_apply, MonoidHom.id_apply, MulEquiv.coe_toMonoidHom,
        classicalToPure_classicalGen]
      by_cases hj : j = n + 2
      · subst hj
        have hpre : combEquiv.symm
            ⟨artinPureGen (n + 1) i (n + 2), artinPureGen_mem_pureSubgroup (n + 1) i (n + 2)⟩ =
            SemidirectProduct.inl (FreeGroup.of ⟨i - 1, by omega⟩) := by
          apply combEquiv.injective
          rw [MulEquiv.apply_symm_apply, hcomb_inl]
          apply Subtype.ext
          dsimp only
          rw [Nat.sub_add_cancel h1]
        rw [hpre]
        simp only [semiToClassical, SemidirectProduct.lift_inl, classicalLastHom_of]
        rw [Nat.sub_add_cancel h1]
      · have hjle : j ≤ n + 1 := by omega
        have hpre : combEquiv.symm
            ⟨artinPureGen (n + 1) i j, artinPureGen_mem_pureSubgroup (n + 1) i j⟩ =
            SemidirectProduct.inr (classicalGen n i j) := by
          apply combEquiv.injective
          rw [MulEquiv.apply_symm_apply, hcomb_inr i j h1 h2 hjle]
        rw [hpre]
        simp only [semiToClassical, SemidirectProduct.lift_inr,
          classicalIncl_classicalGen h1 h2 hjle]
    have hleft : Function.LeftInverse invHom (classicalToPure (n + 1)) :=
      fun x ↦ DFunLike.congr_fun hleftHom x
    exact ⟨hleft.injective, hright.surjective⟩

/-- Isomorphism between the classical Artin presentation `ClassicalGroup n` and the pure braid
group `pureSubgroup (n + 1)` on `n + 1` strands. -/
noncomputable def classicalEquiv (n : ℕ) : ClassicalGroup n ≃* pureSubgroup (n + 1) :=
  MulEquiv.ofBijective (classicalToPure n) (classicalToPure_bijective n)

theorem classicalEquiv_toMonoidHom (n : ℕ) :
    (classicalEquiv n).toMonoidHom = classicalToPure n := by
  ext x
  simp [classicalEquiv]

@[simp]
theorem classicalEquiv_apply (n : ℕ) (x : ClassicalGroup n) :
    classicalEquiv n x = classicalToPure n x := by
  simp [classicalEquiv]

theorem classicalEquiv_classicalGen (n i j : ℕ) :
    classicalEquiv n (classicalGen n i j) =
      ⟨artinPureGen n i j, artinPureGen_mem_pureSubgroup n i j⟩ := by
  rw [classicalEquiv_apply, classicalToPure_classicalGen]

theorem coe_classicalEquiv_classicalGen (n i j : ℕ) :
    (classicalEquiv n (classicalGen n i j) : BraidGroup (n + 1)) = artinPureGen n i j :=
  congrArg Subtype.val (classicalEquiv_classicalGen n i j)

end

end ClassicalEquivConstruction

end Papers.arxiv_2208_02120
