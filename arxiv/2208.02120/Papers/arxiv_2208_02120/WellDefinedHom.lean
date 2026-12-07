module

public import Papers.arxiv_2208_02120.Defs
public import Papers.arxiv_2208_02120.ClassicalPresentation
public import Mathlib.GroupTheory.PresentedGroup

import Mathlib.Tactic.Group

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caroline Namanya, "Pure braid group
   presentations via longest elements", arXiv:2208.02120v3, https://arxiv.org/abs/2208.02120,
   DOI: https://doi.org/10.1016/j.jalgebra.2023.02.033. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-!
# New Presentation Group and Well-Defined Homomorphism

This module defines the presented group `NewPresGroup n` on connected-subgraph generators
`g_{i,j}` (`1 ≤ i ≤ j ≤ n`) subject to far-away commutativity, inclusion commutativity, and
box relations, and constructs the well-defined group homomorphism
`phiHom n : ClassicalGroup n →* NewPresGroup n` sending
`A_{i,j} ↦ g_{i,j-2}⁻¹ * g_{i,j-1} * g_{i+1,j-2} * g_{i+1,j-1}⁻¹`, following Section 3.2
(Lemma `lem:well defined`) of Caroline Namanya, *Pure braid group presentations via longest
elements* (`arXiv:2208.02120v3`).

All results in this module are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2208_02120

section NewPresentedGroup

public section

/-- The defining relators `R_2` of the presented group `NewPresGroup n`, consisting of far-away
and inclusion commutators together with box relations on compatible triples of connected
subgraphs. -/
def newPresRelSet (n : ℕ) : Set (FreeGroup (ConnSubgraph n)) :=
  { w |
    (∃ A B : ConnSubgraph n,
      (2 ≤ intervalDist A B ∨ A.Sub B ∨ B.Sub A) ∧
      w = FreeGroup.of A * FreeGroup.of B * (FreeGroup.of A)⁻¹ * (FreeGroup.of B)⁻¹) ∨
    (∃ A B C : ConnSubgraph n,
      A.Compatible B C ∧
      w = ((FreeGroup.of (A.span B))⁻¹ * FreeGroup.of A * FreeGroup.of B * FreeGroup.of C *
            (FreeGroup.of (B.span C))⁻¹) *
          ((FreeGroup.of (C.span B))⁻¹ * FreeGroup.of C * FreeGroup.of B * FreeGroup.of A *
            (FreeGroup.of (B.span A))⁻¹)⁻¹) }

theorem newPresRelSet_def (n : ℕ) :
    newPresRelSet n =
      { w |
        (∃ A B : ConnSubgraph n,
          (2 ≤ intervalDist A B ∨ A.Sub B ∨ B.Sub A) ∧
          w = FreeGroup.of A * FreeGroup.of B * (FreeGroup.of A)⁻¹ * (FreeGroup.of B)⁻¹) ∨
        (∃ A B C : ConnSubgraph n,
          A.Compatible B C ∧
          w = ((FreeGroup.of (A.span B))⁻¹ * FreeGroup.of A * FreeGroup.of B * FreeGroup.of C *
                (FreeGroup.of (B.span C))⁻¹) *
              ((FreeGroup.of (C.span B))⁻¹ * FreeGroup.of C * FreeGroup.of B * FreeGroup.of A *
                (FreeGroup.of (B.span A))⁻¹)⁻¹) } :=
  (rfl)

/-- The group `H = ⟨g_{i,j} | R_2⟩` presented by connected-subgraph generators with commutator and
box relations. -/
abbrev NewPresGroup (n : ℕ) : Type :=
  PresentedGroup (newPresRelSet n)

/-- The generator `g_{i,j}` of `NewPresGroup n`, equal to `1` outside `1 ≤ i ≤ j ≤ n`. -/
def newGen (n i j : ℕ) : NewPresGroup n :=
  if h : 1 ≤ i ∧ i ≤ j ∧ j ≤ n then PresentedGroup.of ⟨i, j, h.1, h.2.1, h.2.2⟩ else 1

theorem newGen_def (n i j : ℕ) :
    newGen n i j =
      if h : 1 ≤ i ∧ i ≤ j ∧ j ≤ n then PresentedGroup.of ⟨i, j, h.1, h.2.1, h.2.2⟩ else 1 :=
  (rfl)

theorem newGen_eq_of {n i j : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ j) (h3 : j ≤ n) :
    newGen n i j = PresentedGroup.of ⟨i, j, h1, h2, h3⟩ := by
  rw [newGen_def, dite_eq_left_of_eq_true (eq_true ⟨h1, h2, h3⟩)]

theorem newGen_of_not {n i j : ℕ} (h : ¬ (1 ≤ i ∧ i ≤ j ∧ j ≤ n)) :
    newGen n i j = 1 := by
  rw [newGen_def, dite_eq_right_of_eq_false (eq_false h)]

theorem newGen_of_gt {n i j : ℕ} (h : j < i) : newGen n i j = 1 :=
  newGen_of_not (by omega)

/-- Universal property of `NewPresGroup n`: any map `f : ConnSubgraph n → G` satisfying the
commutator and box relations induces a group homomorphism `NewPresGroup n →* G`. -/
def NewPresGroup.lift {n : ℕ} {G : Type*} [Group G] (f : ConnSubgraph n → G)
    (h_comm : ∀ A B, (2 ≤ intervalDist A B ∨ A.Sub B ∨ B.Sub A) → f A * f B = f B * f A)
    (h_box : ∀ A B C, A.Compatible B C →
      (f (A.span B))⁻¹ * f A * f B * f C * (f (B.span C))⁻¹ =
        (f (C.span B))⁻¹ * f C * f B * f A * (f (B.span A))⁻¹) :
    NewPresGroup n →* G :=
  PresentedGroup.toGroup (f := f) <| by
    intro w hw
    rw [newPresRelSet_def] at hw
    rcases hw with ⟨A, B, h, rfl⟩ | ⟨A, B, C, h, rfl⟩
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      rw [h_comm A B h]
      group
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      rw [h_box A B C h]
      group

@[simp]
theorem NewPresGroup.lift_of {n : ℕ} {G : Type*} [Group G] (f : ConnSubgraph n → G)
    (h_comm : ∀ A B, (2 ≤ intervalDist A B ∨ A.Sub B ∨ B.Sub A) → f A * f B = f B * f A)
    (h_box : ∀ A B C, A.Compatible B C →
      (f (A.span B))⁻¹ * f A * f B * f C * (f (B.span C))⁻¹ =
        (f (C.span B))⁻¹ * f C * f B * f A * (f (B.span A))⁻¹)
    (A : ConnSubgraph n) :
    NewPresGroup.lift f h_comm h_box (PresentedGroup.of A) = f A :=
  PresentedGroup.toGroup.of _

theorem NewPresGroup.lift_newGen {n : ℕ} {G : Type*} [Group G] (f : ConnSubgraph n → G)
    (h_comm : ∀ A B, (2 ≤ intervalDist A B ∨ A.Sub B ∨ B.Sub A) → f A * f B = f B * f A)
    (h_box : ∀ A B C, A.Compatible B C →
      (f (A.span B))⁻¹ * f A * f B * f C * (f (B.span C))⁻¹ =
        (f (C.span B))⁻¹ * f C * f B * f A * (f (B.span A))⁻¹)
    {i j : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ j) (h3 : j ≤ n) :
    NewPresGroup.lift f h_comm h_box (newGen n i j) = f ⟨i, j, h1, h2, h3⟩ := by
  rw [newGen_eq_of h1 h2 h3, NewPresGroup.lift_of]

theorem NewPresGroup.hom_ext {n : ℕ} {G : Type*} [Group G]
    {φ ψ : NewPresGroup n →* G}
    (h : ∀ A : ConnSubgraph n, φ (PresentedGroup.of A) = ψ (PresentedGroup.of A)) :
    φ = ψ :=
  PresentedGroup.ext h

theorem NewPresGroup.induction_on {n : ℕ} {P : NewPresGroup n → Prop}
    (x : NewPresGroup n)
    (h_gen : ∀ A : ConnSubgraph n, P (PresentedGroup.of A))
    (h_one : P 1)
    (h_mul : ∀ a b, P a → P b → P (a * b))
    (h_inv : ∀ a, P a → P a⁻¹) :
    P x := by
  let H : Subgroup (NewPresGroup n) :=
    { carrier := { a | P a }
      mul_mem' := fun ha hb ↦ h_mul _ _ ha hb
      one_mem' := h_one
      inv_mem' := fun ha ↦ h_inv _ ha }
  exact PresentedGroup.generated_by (newPresRelSet n) H h_gen x

/-- Commutator relation in `NewPresGroup n` for far-away or nested connected subgraphs. -/
theorem newPres_comm_of_far_or_sub {n : ℕ} {A B : ConnSubgraph n}
    (h : 2 ≤ intervalDist A B ∨ A.Sub B ∨ B.Sub A) :
    (PresentedGroup.of A : NewPresGroup n) * PresentedGroup.of B =
      PresentedGroup.of B * PresentedGroup.of A := by
  have hmem : (FreeGroup.of A * FreeGroup.of B) * (FreeGroup.of B * FreeGroup.of A)⁻¹ ∈
      newPresRelSet n := by
    rw [newPresRelSet_def]
    exact Or.inl ⟨A, B, h, by group⟩
  have hmk := PresentedGroup.mk_eq_mk_of_mul_inv_mem hmem
  simp only [map_mul] at hmk
  exact hmk

/-- Box relation in `NewPresGroup n` for a compatible triple `(A, B, C)`. -/
theorem newPres_box {n : ℕ} {A B C : ConnSubgraph n} (h : A.Compatible B C) :
    (PresentedGroup.of (A.span B) : NewPresGroup n)⁻¹ * PresentedGroup.of A *
        PresentedGroup.of B * PresentedGroup.of C * (PresentedGroup.of (B.span C))⁻¹ =
      (PresentedGroup.of (C.span B))⁻¹ * PresentedGroup.of C *
        PresentedGroup.of B * PresentedGroup.of A * (PresentedGroup.of (B.span A))⁻¹ := by
  have hmem : ((FreeGroup.of (A.span B))⁻¹ * FreeGroup.of A * FreeGroup.of B * FreeGroup.of C *
      (FreeGroup.of (B.span C))⁻¹) *
      ((FreeGroup.of (C.span B))⁻¹ * FreeGroup.of C * FreeGroup.of B * FreeGroup.of A *
        (FreeGroup.of (B.span A))⁻¹)⁻¹ ∈ newPresRelSet n := by
    rw [newPresRelSet_def]
    exact Or.inr ⟨A, B, C, h, rfl⟩
  have hmk := PresentedGroup.mk_eq_mk_of_mul_inv_mem hmem
  simp only [map_mul, map_inv] at hmk
  exact hmk

/-- Boundary-safe far-away commutativity for `newGen`. -/
theorem newGen_commute_of_far {n i j a b : ℕ} (h : j + 2 ≤ a ∨ b + 2 ≤ i) :
    Commute (newGen n i j) (newGen n a b) := by
  by_cases h1 : 1 ≤ i ∧ i ≤ j ∧ j ≤ n
  · by_cases h2 : 1 ≤ a ∧ a ≤ b ∧ b ≤ n
    · rw [Commute, SemiconjBy, newGen_eq_of h1.1 h1.2.1 h1.2.2, newGen_eq_of h2.1 h2.2.1 h2.2.2]
      refine newPres_comm_of_far_or_sub (Or.inl ?_)
      rw [two_le_intervalDist_iff]
      exact h
    · rw [newGen_of_not h2]
      exact Commute.one_right _
  · rw [newGen_of_not h1]
    exact Commute.one_left _

/-- Boundary-safe inclusion commutativity for `newGen`. -/
theorem newGen_commute_of_sub {n i j a b : ℕ}
    (h : (a ≤ i ∧ j ≤ b) ∨ (i ≤ a ∧ b ≤ j)) :
    Commute (newGen n i j) (newGen n a b) := by
  by_cases h1 : 1 ≤ i ∧ i ≤ j ∧ j ≤ n
  · by_cases h2 : 1 ≤ a ∧ a ≤ b ∧ b ≤ n
    · rw [Commute, SemiconjBy, newGen_eq_of h1.1 h1.2.1 h1.2.2, newGen_eq_of h2.1 h2.2.1 h2.2.2]
      refine newPres_comm_of_far_or_sub (Or.inr ?_)
      rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Or.inl ((ConnSubgraph.sub_def _ _).mpr ⟨ha, hb⟩)
      · exact Or.inr ((ConnSubgraph.sub_def _ _).mpr ⟨ha, hb⟩)
    · rw [newGen_of_not h2]
      exact Commute.one_right _
  · rw [newGen_of_not h1]
    exact Commute.one_left _

theorem newGen_comm_of_far {n i j a b : ℕ} (h : j + 2 ≤ a ∨ b + 2 ≤ i) :
    newGen n i j * newGen n a b = newGen n a b * newGen n i j :=
  (newGen_commute_of_far h).eq

theorem newGen_comm_of_sub {n i j a b : ℕ} (h : (a ≤ i ∧ j ≤ b) ∨ (i ≤ a ∧ b ≤ j)) :
    newGen n i j * newGen n a b = newGen n a b * newGen n i j :=
  (newGen_commute_of_sub h).eq

private lemma triple_comm_rev {G : Type*} [Group G] {x y z : G}
    (hxy : Commute x y) (hxz : Commute x z) (hyz : Commute y z) :
    x * y * z = z * y * x := by
  rw [mul_assoc, hyz.eq, ← mul_assoc, hxz.eq, mul_assoc, hxy.eq, ← mul_assoc]

/-- Unified boundary-safe box relation for `newGen`, absorbing degenerate endpoint equalities
via inclusion and far-away commutativity. -/
theorem newGen_box_ext {n i a j k p : ℕ} (hi : 1 ≤ i) (hia : i ≤ a) (haj : a ≤ j + 2)
    (hij : i ≤ j + 1) (hjk : j ≤ k) (hkp : k ≤ p) (hpn : p ≤ n) (hak : a ≤ k + 1) :
    (newGen n i k)⁻¹ * newGen n i j * newGen n a k * newGen n (j + 2) p *
      (newGen n a p)⁻¹ =
    (newGen n a p)⁻¹ * newGen n (j + 2) p * newGen n a k * newGen n i j *
      (newGen n i k)⁻¹ := by
  by_cases hai : a = i
  · subst a
    have c1 : Commute (newGen n i j) (newGen n i k) :=
      newGen_commute_of_sub (Or.inl ⟨le_rfl, hjk⟩)
    have c2 : Commute (newGen n i j) (newGen n (j + 2) p) :=
      newGen_commute_of_far (Or.inl le_rfl)
    have c3 : Commute (newGen n i j) (newGen n i p) :=
      newGen_commute_of_sub (Or.inl ⟨le_rfl, hjk.trans hkp⟩)
    have c4 : Commute (newGen n (j + 2) p) (newGen n i p) :=
      newGen_commute_of_sub (Or.inl ⟨by omega, le_rfl⟩)
    have hL : (newGen n i k)⁻¹ * newGen n i j * newGen n i k = newGen n i j := by
      rw [c1.symm.inv_left.eq, mul_assoc, inv_mul_cancel, mul_one]
    have hR : newGen n i k * newGen n i j * (newGen n i k)⁻¹ = newGen n i j := by
      rw [c1.symm.eq, mul_assoc, mul_inv_cancel, mul_one]
    calc
      (newGen n i k)⁻¹ * newGen n i j * newGen n i k * newGen n (j + 2) p *
          (newGen n i p)⁻¹
        = newGen n i j * newGen n (j + 2) p * (newGen n i p)⁻¹ := by rw [hL]
      _ = (newGen n i p)⁻¹ * newGen n (j + 2) p * newGen n i j :=
          triple_comm_rev c2 c3.inv_right c4.inv_right
      _ = (newGen n i p)⁻¹ * newGen n (j + 2) p * newGen n i k * newGen n i j *
            (newGen n i k)⁻¹ := by
          conv_lhs => rw [← hR]
          group
  · by_cases hpk : p = k
    · subst p
      have c1 : Commute (newGen n a k) (newGen n (j + 2) k) :=
        newGen_commute_of_sub (Or.inr ⟨haj, le_rfl⟩)
      have c2 : Commute (newGen n i j) (newGen n (j + 2) k) :=
        newGen_commute_of_far (Or.inl le_rfl)
      have c3 : Commute (newGen n i j) (newGen n i k) :=
        newGen_commute_of_sub (Or.inl ⟨le_rfl, hjk⟩)
      have c4 : Commute (newGen n (j + 2) k) (newGen n i k) :=
        newGen_commute_of_sub (Or.inl ⟨by omega, le_rfl⟩)
      have hL : newGen n a k * newGen n (j + 2) k * (newGen n a k)⁻¹ = newGen n (j + 2) k := by
        rw [c1.eq, mul_assoc, mul_inv_cancel, mul_one]
      have hR : (newGen n a k)⁻¹ * newGen n (j + 2) k * newGen n a k = newGen n (j + 2) k := by
        rw [c1.inv_left.eq, mul_assoc, inv_mul_cancel, mul_one]
      calc
        (newGen n i k)⁻¹ * newGen n i j * newGen n a k * newGen n (j + 2) k *
            (newGen n a k)⁻¹
          = (newGen n i k)⁻¹ * newGen n i j *
              (newGen n a k * newGen n (j + 2) k * (newGen n a k)⁻¹) := by group
        _ = (newGen n i k)⁻¹ * newGen n i j * newGen n (j + 2) k := by rw [hL]
        _ = newGen n (j + 2) k * newGen n i j * (newGen n i k)⁻¹ :=
            triple_comm_rev c3.inv_right.symm c4.inv_right.symm c2
        _ = (newGen n a k)⁻¹ * newGen n (j + 2) k * newGen n a k * newGen n i j *
              (newGen n i k)⁻¹ := by rw [hR]
    · by_cases hkj : k = j
      · subst k
        have c1 : Commute (newGen n a j) (newGen n (j + 2) p) :=
          newGen_commute_of_far (Or.inl le_rfl)
        have c2 : Commute (newGen n a j) (newGen n a p) :=
          newGen_commute_of_sub (Or.inl ⟨le_rfl, hkp⟩)
        have c3 : Commute (newGen n (j + 2) p) (newGen n a p) :=
          newGen_commute_of_sub (Or.inl ⟨haj, le_rfl⟩)
        calc
          (newGen n i j)⁻¹ * newGen n i j * newGen n a j * newGen n (j + 2) p *
              (newGen n a p)⁻¹
            = newGen n a j * newGen n (j + 2) p * (newGen n a p)⁻¹ := by group
          _ = (newGen n a p)⁻¹ * newGen n (j + 2) p * newGen n a j :=
              triple_comm_rev c1 c2.inv_right c3.inv_right
          _ = (newGen n a p)⁻¹ * newGen n (j + 2) p * newGen n a j * newGen n i j *
                (newGen n i j)⁻¹ := by group
      · by_cases haj2 : a = j + 2
        · subst a
          have c1 : Commute (newGen n i j) (newGen n (j + 2) k) :=
            newGen_commute_of_far (Or.inl le_rfl)
          have c2 : Commute (newGen n i j) (newGen n i k) :=
            newGen_commute_of_sub (Or.inl ⟨le_rfl, hjk⟩)
          have c3 : Commute (newGen n (j + 2) k) (newGen n i k) :=
            newGen_commute_of_sub (Or.inl ⟨by omega, le_rfl⟩)
          calc
            (newGen n i k)⁻¹ * newGen n i j * newGen n (j + 2) k * newGen n (j + 2) p *
                (newGen n (j + 2) p)⁻¹
              = (newGen n i k)⁻¹ * newGen n i j * newGen n (j + 2) k := by group
            _ = newGen n (j + 2) k * newGen n i j * (newGen n i k)⁻¹ :=
                triple_comm_rev c2.inv_right.symm c3.inv_right.symm c1
            _ = (newGen n (j + 2) p)⁻¹ * newGen n (j + 2) p * newGen n (j + 2) k *
                  newGen n i j * (newGen n i k)⁻¹ := by group
        · let A : ConnSubgraph n := ⟨i, j, hi, by omega, by omega⟩
          let B : ConnSubgraph n := ⟨a, k, by omega, by omega, by omega⟩
          let C : ConnSubgraph n := ⟨j + 2, p, by omega, by omega, hpn⟩
          have hcomp : A.Compatible B C := by
            rw [ConnSubgraph.compatible_def]
            dsimp only [A, B, C]
            exact Or.inl ⟨rfl, by omega, by omega, by omega, by omega⟩
          have hAB : A.span B = ⟨i, k, hi, by omega, by omega⟩ := by
            ext <;> simp [A, B, min_eq_left hia, max_eq_right hjk]
          have hBC : B.span C = ⟨a, p, by omega, by omega, hpn⟩ := by
            ext <;> simp [B, C, min_eq_left haj, max_eq_right hkp]
          have hbox := newPres_box hcomp
          rw [ConnSubgraph.span_comm C B, ConnSubgraph.span_comm B A, hAB, hBC] at hbox
          rw [newGen_eq_of hi (by omega) (by omega), newGen_eq_of hi (by omega) (by omega),
            newGen_eq_of (by omega) (by omega) (by omega),
            newGen_eq_of (by omega) (by omega) hpn,
            newGen_eq_of (by omega) (by omega) hpn]
          exact hbox

/-- Inverse form of the unified boundary-safe box relation `newGen_box_ext`. -/
theorem newGen_box_ext_inv {n i a j k p : ℕ} (hi : 1 ≤ i) (hia : i ≤ a) (haj : a ≤ j + 2)
    (hij : i ≤ j + 1) (hjk : j ≤ k) (hkp : k ≤ p) (hpn : p ≤ n) (hak : a ≤ k + 1) :
    newGen n i k * (newGen n i j)⁻¹ * (newGen n a k)⁻¹ * (newGen n (j + 2) p)⁻¹ *
      newGen n a p =
    newGen n a p * (newGen n (j + 2) p)⁻¹ * (newGen n a k)⁻¹ * (newGen n i j)⁻¹ *
      newGen n i k := by
  have h := congrArg Inv.inv (newGen_box_ext hi hia haj hij hjk hkp hpn hak)
  simpa only [mul_inv_rev, inv_inv, mul_assoc] using h.symm

end

end NewPresentedGroup

section WellDefinedHomomorphism

public section

/-- Image of the classical pure braid generator `A_{i,j}` in `NewPresGroup n`. -/
def phiGen (n i j : ℕ) : NewPresGroup n :=
  (newGen n i (j - 2))⁻¹ * newGen n i (j - 1) *
    newGen n (i + 1) (j - 2) * (newGen n (i + 1) (j - 1))⁻¹

theorem phiGen_def (n i j : ℕ) :
    phiGen n i j =
      (newGen n i (j - 2))⁻¹ * newGen n i (j - 1) *
        newGen n (i + 1) (j - 2) * (newGen n (i + 1) (j - 1))⁻¹ :=
  (rfl)

private lemma commute_phiGen_of_far_left {n a b i j : ℕ} (h : b + 2 ≤ i) :
    Commute (newGen n a b) (phiGen n i j) := by
  rw [phiGen_def]
  exact (((newGen_commute_of_far (Or.inl h)).inv_right.mul_right
    (newGen_commute_of_far (Or.inl h))).mul_right
    (newGen_commute_of_far (Or.inl (by omega)))).mul_right
    (newGen_commute_of_far (Or.inl (by omega))).inv_right

private lemma commute_phiGen_of_sub_out {n a b i j : ℕ} (ha : a ≤ i) (hb : j - 1 ≤ b) :
    Commute (newGen n a b) (phiGen n i j) := by
  rw [phiGen_def]
  exact (((newGen_commute_of_sub (Or.inr ⟨ha, by omega⟩)).inv_right.mul_right
    (newGen_commute_of_sub (Or.inr ⟨ha, hb⟩))).mul_right
    (newGen_commute_of_sub (Or.inr ⟨by omega, by omega⟩))).mul_right
    (newGen_commute_of_sub (Or.inr ⟨by omega, hb⟩)).inv_right

private lemma commute_phiGen_of_sub_in {n a b i j : ℕ} (ha : i + 1 ≤ a) (hb : b ≤ j - 2) :
    Commute (newGen n a b) (phiGen n i j) := by
  rw [phiGen_def]
  exact (((newGen_commute_of_sub (Or.inl ⟨by omega, hb⟩)).inv_right.mul_right
    (newGen_commute_of_sub (Or.inl ⟨by omega, by omega⟩))).mul_right
    (newGen_commute_of_sub (Or.inl ⟨ha, hb⟩))).mul_right
    (newGen_commute_of_sub (Or.inl ⟨ha, by omega⟩)).inv_right

/-- Relation (1): disjoint intervals (`r < s < i < j`) commute under `phiGen`. -/
theorem phiGen_rel_disjoint {n r s i j : ℕ} (h1 : 1 ≤ r) (h2 : r < s) (h3 : s < i)
    (_h4 : i < j) (_h5 : j ≤ n + 1) :
    (phiGen n r s)⁻¹ * phiGen n i j * phiGen n r s = phiGen n i j := by
  have hc : Commute (phiGen n r s) (phiGen n i j) := by
    rw [phiGen_def]
    exact (((commute_phiGen_of_far_left (by omega)).inv_left.mul_left
      (commute_phiGen_of_far_left (by omega))).mul_left
      (commute_phiGen_of_far_left (by omega))).mul_left
      (commute_phiGen_of_far_left (by omega)).inv_left
  rw [hc.inv_left.eq, mul_assoc, inv_mul_cancel, mul_one]

/-- Relation (2): nested intervals (`i < r < s < j`) commute under `phiGen`. -/
theorem phiGen_rel_nested {n r s i j : ℕ} (h1 : 1 ≤ i) (h2 : i < r) (h3 : r < s)
    (h4 : s < j) (_h5 : j ≤ n + 1) :
    (phiGen n r s)⁻¹ * phiGen n i j * phiGen n r s = phiGen n i j := by
  have hc : Commute (phiGen n r s) (phiGen n i j) := by
    rw [phiGen_def]
    exact (((commute_phiGen_of_sub_in (by omega) (by omega)).inv_left.mul_left
      (commute_phiGen_of_sub_in (by omega) (by omega))).mul_left
      (commute_phiGen_of_sub_in (by omega) (by omega))).mul_left
      (commute_phiGen_of_sub_in (by omega) (by omega)).inv_left
  rw [hc.inv_left.eq, mul_assoc, inv_mul_cancel, mul_one]

private lemma inv_conj_drop_comm {G : Type*} [Group G] {a b c d X : G}
    (hbc : Commute c b) (haX : Commute a X) (hcX : Commute c X) :
    (a⁻¹ * b * c * d⁻¹)⁻¹ * X * (a⁻¹ * b * c * d⁻¹) =
      (d * b⁻¹) * X * (b * d⁻¹) := by
  calc
    (a⁻¹ * b * c * d⁻¹)⁻¹ * X * (a⁻¹ * b * c * d⁻¹)
      = d * (c⁻¹ * b⁻¹) * (a * X) * a⁻¹ * (b * c) * d⁻¹ := by group
    _ = d * (b⁻¹ * c⁻¹) * (X * a) * a⁻¹ * (c * b) * d⁻¹ := by
        rw [hbc.inv_left.inv_right.eq, haX.eq, hbc.symm.eq]
    _ = d * b⁻¹ * (c⁻¹ * X) * c * b * d⁻¹ := by group
    _ = (d * b⁻¹) * X * (b * d⁻¹) := by rw [hcX.inv_left.eq]; group

private lemma conj_drop_comm {G : Type*} [Group G] {a b c d X : G}
    (hbc : Commute c b) (hbX : Commute b X) (hdX : Commute d X) :
    (a⁻¹ * b * c * d⁻¹) * X * (a⁻¹ * b * c * d⁻¹)⁻¹ =
      (a⁻¹ * c) * X * (c⁻¹ * a) := by
  calc
    (a⁻¹ * b * c * d⁻¹) * X * (a⁻¹ * b * c * d⁻¹)⁻¹
      = a⁻¹ * (b * c) * (d⁻¹ * X) * d * (c⁻¹ * b⁻¹) * a := by group
    _ = a⁻¹ * (c * b) * (X * d⁻¹) * d * (b⁻¹ * c⁻¹) * a := by
        rw [hbc.symm.eq, hdX.inv_left.eq, hbc.inv_left.inv_right.eq]
    _ = a⁻¹ * c * (b * X) * b⁻¹ * c⁻¹ * a := by group
    _ = (a⁻¹ * c) * X * (c⁻¹ * a) := by rw [hbX.eq]; group

/-- Relation (3): shared middle endpoint (`r < s = i < j`) under `phiGen`. -/
theorem phiGen_rel_adj {n r i j : ℕ} (h1 : 1 ≤ r) (h2 : r < i) (h3 : i < j)
    (h4 : j ≤ n + 1) :
    (phiGen n r i)⁻¹ * phiGen n i j * phiGen n r i =
      phiGen n r j * phiGen n i j * (phiGen n r j)⁻¹ := by
  let X := phiGen n i j
  let gij2 := newGen n i (j - 2)
  let gij1 := newGen n i (j - 1)
  let gi1j2 := newGen n (i + 1) (j - 2)
  let gi1j1 := newGen n (i + 1) (j - 1)
  let gri1 := newGen n r (i - 1)
  let gr1i1 := newGen n (r + 1) (i - 1)
  let grj2 := newGen n r (j - 2)
  let gr1j2 := newGen n (r + 1) (j - 2)
  have hX_alt : X = gij2⁻¹ * gi1j1⁻¹ * gij1 * gi1j2 := by
    have c1 : Commute gi1j2 gi1j1 := newGen_commute_of_sub (Or.inl ⟨le_rfl, by omega⟩)
    have c2 : Commute gij1 gi1j1 := newGen_commute_of_sub (Or.inr ⟨by omega, le_rfl⟩)
    change gij2⁻¹ * gij1 * gi1j2 * gi1j1⁻¹ = _
    calc
      gij2⁻¹ * gij1 * gi1j2 * gi1j1⁻¹
        = gij2⁻¹ * gij1 * (gi1j2 * gi1j1⁻¹) := by group
      _ = gij2⁻¹ * (gij1 * gi1j1⁻¹) * gi1j2 := by rw [c1.inv_right.eq]; group
      _ = gij2⁻¹ * gi1j1⁻¹ * gij1 * gi1j2 := by rw [c2.inv_right.eq]; group
  have h_lhs : (phiGen n r i)⁻¹ * X * phiGen n r i =
      (gr1i1 * gri1⁻¹) * X * (gri1 * gr1i1⁻¹) := by
    rw [phiGen_def]
    exact inv_conj_drop_comm
      (newGen_commute_of_sub (Or.inl ⟨by omega, by omega⟩))
      (commute_phiGen_of_far_left (by omega))
      (commute_phiGen_of_far_left (by omega))
  have h_rhs : phiGen n r j * X * (phiGen n r j)⁻¹ =
      (grj2⁻¹ * gr1j2) * X * (gr1j2⁻¹ * grj2) := by
    rw [phiGen_def]
    exact conj_drop_comm
      (newGen_commute_of_sub (Or.inl ⟨by omega, by omega⟩))
      (commute_phiGen_of_sub_out (by omega) le_rfl)
      (commute_phiGen_of_sub_out (by omega) le_rfl)
  rw [h_lhs, h_rhs]
  apply mul_left_cancel (a := grj2 * gr1i1⁻¹)
  have c_rj_r1i : Commute grj2 gr1i1 := newGen_commute_of_sub (Or.inr ⟨by omega, by omega⟩)
  have c_r1j_r1i : Commute gr1j2 gr1i1 := newGen_commute_of_sub (Or.inr ⟨le_rfl, by omega⟩)
  have c_ri_rj : Commute gri1 grj2 := newGen_commute_of_sub (Or.inl ⟨le_rfl, by omega⟩)
  have c_ri_i1j : Commute gri1 gi1j2 := newGen_commute_of_far (Or.inl (by omega))
  have c_r1j_i1j : Commute gr1j2 gi1j2 := newGen_commute_of_sub (Or.inr ⟨by omega, le_rfl⟩)
  have c_rj_i1j : Commute grj2 gi1j2 := newGen_commute_of_sub (Or.inr ⟨by omega, le_rfl⟩)
  have c_r1i_i1j : Commute gr1i1 gi1j2 := newGen_commute_of_far (Or.inl (by omega))
  have hbox1 : grj2 * gri1⁻¹ * gij2⁻¹ * gi1j1⁻¹ * gij1 =
      gij1 * gi1j1⁻¹ * gij2⁻¹ * gri1⁻¹ * grj2 := by
    have h := newGen_box_ext_inv (n := n) (i := r) (a := i) (j := i - 1) (k := j - 2)
      (p := j - 1) h1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have hi1 : i - 1 + 2 = i + 1 := by omega
    rw [hi1] at h
    exact h
  have hbox2 : gr1j2 * gr1i1⁻¹ * gij2⁻¹ * gi1j1⁻¹ * gij1 =
      gij1 * gi1j1⁻¹ * gij2⁻¹ * gr1i1⁻¹ * gr1j2 := by
    have h := newGen_box_ext_inv (n := n) (i := r + 1) (a := i) (j := i - 1) (k := j - 2)
      (p := j - 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)
    have hi1 : i - 1 + 2 = i + 1 := by omega
    rw [hi1] at h
    exact h
  rw [hX_alt]
  calc
    grj2 * gr1i1⁻¹ * (gr1i1 * gri1⁻¹ * (gij2⁻¹ * gi1j1⁻¹ * gij1 * gi1j2) * (gri1 * gr1i1⁻¹))
      = (grj2 * gri1⁻¹ * gij2⁻¹ * gi1j1⁻¹ * gij1) * gi1j2 * gri1 * gr1i1⁻¹ := by group
    _ = gij1 * gi1j1⁻¹ * gij2⁻¹ * (gri1⁻¹ * grj2) * (gi1j2 * gri1) * gr1i1⁻¹ := by
        rw [hbox1]; group
    _ = gij1 * gi1j1⁻¹ * gij2⁻¹ * grj2 * (gi1j2 * gr1i1⁻¹) := by
        rw [c_ri_rj.inv_left.eq, c_ri_i1j.symm.eq]; group
    _ = gij1 * gi1j1⁻¹ * gij2⁻¹ * (grj2 * gr1i1⁻¹) * gi1j2 := by
        rw [c_r1i_i1j.inv_left.symm.eq]; group
    _ = gij1 * gi1j1⁻¹ * gij2⁻¹ * gr1i1⁻¹ * (grj2 * gi1j2) := by
        rw [c_rj_r1i.inv_right.eq]; group
    _ = gij1 * gi1j1⁻¹ * gij2⁻¹ * gr1i1⁻¹ * (gi1j2 * gr1j2) * gr1j2⁻¹ * grj2 := by
        rw [c_rj_i1j.eq]; group
    _ = (gij1 * gi1j1⁻¹ * gij2⁻¹ * gr1i1⁻¹ * gr1j2) * gi1j2 * gr1j2⁻¹ * grj2 := by
        rw [c_r1j_i1j.symm.eq]; group
    _ = (gr1j2 * gr1i1⁻¹) * gij2⁻¹ * gi1j1⁻¹ * gij1 * gi1j2 * gr1j2⁻¹ * grj2 := by
        rw [← hbox2]
    _ = (gr1i1⁻¹ * grj2) * grj2⁻¹ * gr1j2 * gij2⁻¹ * gi1j1⁻¹ * gij1 * gi1j2 *
          gr1j2⁻¹ * grj2 := by rw [c_r1j_r1i.inv_right.eq]; group
    _ = grj2 * gr1i1⁻¹ * (grj2⁻¹ * gr1j2 * (gij2⁻¹ * gi1j1⁻¹ * gij1 * gi1j2) *
          (gr1j2⁻¹ * grj2)) := by rw [c_rj_r1i.inv_right.symm.eq]; group

private lemma pull_central_factor {G : Type*} [Group G] {g x y : G}
    (hgx : Commute g x) (hgy : Commute g y) :
    (g * x * y) * (g * x) * (g * x * y)⁻¹ = g * (x * y * x * y⁻¹ * x⁻¹) := by
  have hc1 : Commute g (x * y) := hgx.mul_right hgy
  have hc2 : Commute g (x * y * x * y⁻¹ * x⁻¹) :=
    (((hc1.mul_right hgx).mul_right hgy.inv_right).mul_right hgx.inv_right)
  calc
    (g * x * y) * (g * x) * (g * x * y)⁻¹
      = g * ((x * y) * g) * (x * y⁻¹ * x⁻¹) * g⁻¹ := by group
    _ = g * g * (x * y * x * y⁻¹ * x⁻¹) * g⁻¹ := by rw [hc1.symm.eq]; group
    _ = g * (g * (x * y * x * y⁻¹ * x⁻¹)) * g⁻¹ := by group
    _ = g * (x * y * x * y⁻¹ * x⁻¹) := by
        conv_lhs => rw [hc2.eq]
        group

/-- Relation (4): shared left endpoint (`r = i < s < j`) under `phiGen`. -/
theorem phiGen_rel_eq_left {n i s j : ℕ} (h1 : 1 ≤ i) (h2 : i < s) (h3 : s < j)
    (h4 : j ≤ n + 1) :
    (phiGen n i s)⁻¹ * phiGen n i j * phiGen n i s =
      (phiGen n i j * phiGen n s j) * phiGen n i j * (phiGen n i j * phiGen n s j)⁻¹ := by
  let gij2 := newGen n i (j - 2)
  let gij1 := newGen n i (j - 1)
  let gi1j2 := newGen n (i + 1) (j - 2)
  let gi1j1 := newGen n (i + 1) (j - 1)
  let gis2 := newGen n i (s - 2)
  let gis1 := newGen n i (s - 1)
  let gi1s2 := newGen n (i + 1) (s - 2)
  let gi1s1 := newGen n (i + 1) (s - 1)
  let gsj2 := newGen n s (j - 2)
  let gsj1 := newGen n s (j - 1)
  let gs1j2 := newGen n (s + 1) (j - 2)
  let gs1j1 := newGen n (s + 1) (j - 1)
  have hsub : ∀ a b c d, c ≤ a → b ≤ d → Commute (newGen n a b) (newGen n c d) :=
    fun _ _ _ _ ha hb ↦ newGen_commute_of_sub (Or.inl ⟨ha, hb⟩)
  have hfar : ∀ a b c d, b + 2 ≤ c → Commute (newGen n a b) (newGen n c d) :=
    fun _ _ _ _ hbc ↦ newGen_commute_of_far (Or.inl hbc)
  have c_ij1_phi_is : Commute gij1 (phiGen n i s) :=
    commute_phiGen_of_sub_out le_rfl (by omega)
  have c_ij1_phi_sj : Commute gij1 (phiGen n s j) :=
    commute_phiGen_of_sub_out (by omega) le_rfl
  have c_ij1_ij2 : Commute gij1 gij2 := (hsub _ _ _ _ le_rfl (by omega)).symm
  have c_ij1_i1j2 : Commute gij1 gi1j2 := (hsub _ _ _ _ (by omega) (by omega)).symm
  have c_ij1_i1j1 : Commute gij1 gi1j1 := (hsub _ _ _ _ (by omega) le_rfl).symm
  have hphi_ij : phiGen n i j = gij1 * (gij2⁻¹ * gi1j2 * gi1j1⁻¹) := by
    change gij2⁻¹ * gij1 * gi1j2 * gi1j1⁻¹ = _
    rw [c_ij1_ij2.inv_right.symm.eq]; group
  have h_lhs1 : (phiGen n i s)⁻¹ * phiGen n i j * phiGen n i s =
      gij1 * gij2⁻¹ * (gi1s1 * gis1⁻¹ * gis2 * gi1j2 * gi1j1⁻¹ * gis2⁻¹ * gis1 * gi1s1⁻¹) := by
    have c_i1s2_mid : Commute gi1s2 (gis1⁻¹ * gis2 * gij2⁻¹ * gi1j2 * gi1j1⁻¹ * gis2⁻¹ * gis1) :=
      (((((((hsub _ _ _ _ (by omega) (by omega)).inv_right.mul_right
        (hsub _ _ _ _ (by omega) le_rfl)).mul_right
        (hsub _ _ _ _ (by omega) (by omega)).inv_right).mul_right
        (hsub _ _ _ _ le_rfl (by omega))).mul_right
        (hsub _ _ _ _ le_rfl (by omega)).inv_right).mul_right
        (hsub _ _ _ _ (by omega) le_rfl).inv_right).mul_right
        (hsub _ _ _ _ (by omega) (by omega)))
    have c_ij2_pref : Commute gij2 (gi1s1 * gis1⁻¹ * gis2) :=
      (((hsub _ _ _ _ (by omega) (by omega)).symm.mul_right
        (hsub _ _ _ _ le_rfl (by omega)).symm.inv_right).mul_right
        (hsub _ _ _ _ le_rfl (by omega)).symm)
    rw [hphi_ij]
    have hpull : (phiGen n i s)⁻¹ * (gij1 * (gij2⁻¹ * gi1j2 * gi1j1⁻¹)) * phiGen n i s =
        gij1 * ((phiGen n i s)⁻¹ * (gij2⁻¹ * gi1j2 * gi1j1⁻¹) * phiGen n i s) := by
      rw [← mul_assoc (phiGen n i s)⁻¹, c_ij1_phi_is.inv_right.symm.eq]; group
    rw [hpull]
    have hphi_is : phiGen n i s = gis2⁻¹ * gis1 * gi1s2 * gi1s1⁻¹ := rfl
    rw [hphi_is]
    calc
      gij1 * ((gis2⁻¹ * gis1 * gi1s2 * gi1s1⁻¹)⁻¹ * (gij2⁻¹ * gi1j2 * gi1j1⁻¹) *
          (gis2⁻¹ * gis1 * gi1s2 * gi1s1⁻¹))
        = gij1 * (gi1s1 *
            (gi1s2⁻¹ * (gis1⁻¹ * gis2 * gij2⁻¹ * gi1j2 * gi1j1⁻¹ * gis2⁻¹ * gis1)) *
            gi1s2 * gi1s1⁻¹) := by group
      _ = gij1 * ((gi1s1 * gis1⁻¹ * gis2) * gij2⁻¹ * gi1j2 * gi1j1⁻¹ *
            gis2⁻¹ * gis1 * gi1s1⁻¹) := by rw [c_i1s2_mid.inv_left.eq]; group
      _ = gij1 * gij2⁻¹ * (gi1s1 * gis1⁻¹ * gis2 * gi1j2 * gi1j1⁻¹ *
            gis2⁻¹ * gis1 * gi1s1⁻¹) := by rw [c_ij2_pref.inv_left.symm.eq]; group
  have h_rhs1 : (phiGen n i j * phiGen n s j) * phiGen n i j *
        (phiGen n i j * phiGen n s j)⁻¹ =
      gij1 * gij2⁻¹ * (gi1j2 * gi1j1⁻¹ * (gsj2⁻¹ * gsj1 * gs1j1⁻¹) * (gij2⁻¹ * gi1j2) *
        (gs1j1 * gsj1⁻¹ * gsj2) * (gi1j2⁻¹ * gij2)) := by
    have c_g_x : Commute gij1 (gij2⁻¹ * gi1j2 * gi1j1⁻¹) :=
      (c_ij1_ij2.inv_right.mul_right c_ij1_i1j2).mul_right c_ij1_i1j1.inv_right
    have c_i1j1_sj : Commute gi1j1 (phiGen n s j) := commute_phiGen_of_sub_out (by omega) le_rfl
    have c_s1j2_mid : Commute gs1j2 (gs1j1⁻¹ * gij2⁻¹ * gi1j2 * gs1j1) :=
      (((hsub _ _ _ _ le_rfl (by omega)).inv_right.mul_right
        (hsub _ _ _ _ (by omega) le_rfl).inv_right).mul_right
        (hsub _ _ _ _ (by omega) le_rfl)).mul_right
        (hsub _ _ _ _ le_rfl (by omega))
    rw [hphi_ij, pull_central_factor c_g_x c_ij1_phi_sj]
    have hphi_sj : phiGen n s j = gsj2⁻¹ * gsj1 * gs1j2 * gs1j1⁻¹ := rfl
    calc
      gij1 * ((gij2⁻¹ * gi1j2 * gi1j1⁻¹) * phiGen n s j * (gij2⁻¹ * gi1j2 * gi1j1⁻¹) *
          (phiGen n s j)⁻¹ * (gij2⁻¹ * gi1j2 * gi1j1⁻¹)⁻¹)
        = gij1 * gij2⁻¹ * (gi1j2 * gi1j1⁻¹ * phiGen n s j * gij2⁻¹ * gi1j2 *
            (gi1j1⁻¹ * (phiGen n s j)⁻¹) * gi1j1 * gi1j2⁻¹ * gij2) := by group
      _ = gij1 * gij2⁻¹ * (gi1j2 * gi1j1⁻¹ * (gsj2⁻¹ * gsj1 * gs1j2 * gs1j1⁻¹) *
            gij2⁻¹ * gi1j2 * (gsj2⁻¹ * gsj1 * gs1j2 * gs1j1⁻¹)⁻¹ * gi1j2⁻¹ * gij2) := by
          rw [c_i1j1_sj.inv_left.inv_right.eq, hphi_sj]; group
      _ = gij1 * gij2⁻¹ * (gi1j2 * gi1j1⁻¹ * gsj2⁻¹ * gsj1 *
            (gs1j2 * (gs1j1⁻¹ * gij2⁻¹ * gi1j2 * gs1j1)) * gs1j2⁻¹ * gsj1⁻¹ * gsj2 *
            gi1j2⁻¹ * gij2) := by group
      _ = gij1 * gij2⁻¹ * (gi1j2 * gi1j1⁻¹ * (gsj2⁻¹ * gsj1 * gs1j1⁻¹) * (gij2⁻¹ * gi1j2) *
            (gs1j1 * gsj1⁻¹ * gsj2) * (gi1j2⁻¹ * gij2)) := by rw [c_s1j2_mid.eq]; group
  rw [h_lhs1, h_rhs1]
  congr 1
  have c_sj2_i1j2 : Commute gsj2 gi1j2 := hsub _ _ _ _ (by omega) le_rfl
  have c_sj2_i1j1 : Commute gsj2 gi1j1 := hsub _ _ _ _ (by omega) (by omega)
  have c_sj2_ij2 : Commute gsj2 gij2 := hsub _ _ _ _ (by omega) le_rfl
  have c_is1_is2 : Commute gis1 gis2 := (hsub _ _ _ _ le_rfl (by omega)).symm
  have c_i1s1_i1j1 : Commute gi1s1 gi1j1 := hsub _ _ _ _ le_rfl (by omega)
  have c_i1s1_i1j2 : Commute gi1s1 gi1j2 := hsub _ _ _ _ le_rfl (by omega)
  have c_s1j1_i1j1 : Commute gs1j1 gi1j1 := hsub _ _ _ _ (by omega) le_rfl
  have c_s1j1_sj1 : Commute gs1j1 gsj1 := hsub _ _ _ _ (by omega) le_rfl
  have c_sj1_i1j1 : Commute gsj1 gi1j1 := hsub _ _ _ _ (by omega) le_rfl
  have c_is2_ij2 : Commute gis2 gij2 := hsub _ _ _ _ le_rfl (by omega)
  have c_is2_sj1 : Commute gis2 gsj1 := hfar _ _ _ _ (by omega)
  have c_is2_s1j1 : Commute gis2 gs1j1 := hfar _ _ _ _ (by omega)
  have c_i1j2_ij2 : Commute gi1j2 gij2 := hsub _ _ _ _ (by omega) le_rfl
  have c_is1_s1j1 : Commute gis1 gs1j1 := hfar _ _ _ _ (by omega)
  have c_is1_ij2 : Commute gis1 gij2 := hsub _ _ _ _ le_rfl (by omega)
  have hbox1 : gi1j2⁻¹ * gsj2 * gi1s1 * gis2 * gis1⁻¹ =
      gis1⁻¹ * gis2 * gi1s1 * gsj2 * gi1j2⁻¹ := by
    have h := newGen_box_ext (n := n) (i := i) (a := i + 1) (j := s - 2) (k := s - 1)
      (p := j - 2) h1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have hs : s - 2 + 2 = s := by omega
    rw [hs] at h; exact h.symm
  have hbox1_inv : gis1 * gis2⁻¹ * gi1s1⁻¹ * gsj2⁻¹ * gi1j2 =
      gi1j2 * gsj2⁻¹ * gi1s1⁻¹ * gis2⁻¹ * gis1 := by
    simpa only [mul_inv_rev, inv_inv, mul_assoc] using congrArg Inv.inv hbox1
  have hbox2 : gi1j1⁻¹ * gsj1 * gi1j2 * gis2 * gij2⁻¹ =
      gij2⁻¹ * gis2 * gi1j2 * gsj1 * gi1j1⁻¹ := by
    have h := newGen_box_ext (n := n) (i := i) (a := i + 1) (j := s - 2) (k := j - 2)
      (p := j - 1) h1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have hs : s - 2 + 2 = s := by omega
    rw [hs] at h; exact h.symm
  have hbox3 : gij2⁻¹ * gis1 * gi1j2 * gs1j1 * gi1j1⁻¹ =
      gi1j1⁻¹ * gs1j1 * gi1j2 * gis1 * gij2⁻¹ := by
    have h := newGen_box_ext (n := n) (i := i) (a := i + 1) (j := s - 1) (k := j - 2)
      (p := j - 1) h1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have hs : s - 1 + 2 = s + 1 := by omega
    rw [hs] at h; exact h
  have hL_conj : (gi1j2⁻¹ * gsj2) *
        (gi1s1 * gis1⁻¹ * gis2 * gi1j2 * gi1j1⁻¹ * gis2⁻¹ * gis1 * gi1s1⁻¹) *
        (gi1j2⁻¹ * gsj2)⁻¹ =
      gis1⁻¹ * gis2 * gi1j1⁻¹ * gi1j2 * gis2⁻¹ * gis1 := by
    calc
      (gi1j2⁻¹ * gsj2) * (gi1s1 * gis1⁻¹ * gis2 * gi1j2 * gi1j1⁻¹ * gis2⁻¹ * gis1 * gi1s1⁻¹) *
          (gi1j2⁻¹ * gsj2)⁻¹
        = gi1j2⁻¹ * gsj2 * gi1s1 * (gis1⁻¹ * gis2) * gi1j2 * gi1j1⁻¹ *
            (gis2⁻¹ * gis1) * gi1s1⁻¹ * gsj2⁻¹ * gi1j2 := by group
      _ = (gi1j2⁻¹ * gsj2 * gi1s1 * gis2 * gis1⁻¹) * gi1j2 * gi1j1⁻¹ *
            (gis1 * gis2⁻¹ * gi1s1⁻¹ * gsj2⁻¹ * gi1j2) := by
          rw [c_is1_is2.inv_left.eq, c_is1_is2.inv_right.symm.eq]; group
      _ = gis1⁻¹ * gis2 * gi1s1 * (gsj2 * (gi1j1⁻¹ * gi1j2)) * gsj2⁻¹ *
            gi1s1⁻¹ * gis2⁻¹ * gis1 := by rw [hbox1, hbox1_inv]; group
      _ = gis1⁻¹ * gis2 * (gi1s1 * (gi1j1⁻¹ * gi1j2)) * gi1s1⁻¹ * gis2⁻¹ * gis1 := by
          rw [(c_sj2_i1j1.inv_right.mul_right c_sj2_i1j2).eq]; group
      _ = gis1⁻¹ * gis2 * gi1j1⁻¹ * gi1j2 * gis2⁻¹ * gis1 := by
          rw [(c_i1s1_i1j1.inv_right.mul_right c_i1s1_i1j2).eq]; group
  have hR_conj : (gi1j2⁻¹ * gsj2) *
        (gi1j2 * gi1j1⁻¹ * (gsj2⁻¹ * gsj1 * gs1j1⁻¹) * (gij2⁻¹ * gi1j2) *
          (gs1j1 * gsj1⁻¹ * gsj2) * (gi1j2⁻¹ * gij2)) *
        (gi1j2⁻¹ * gsj2)⁻¹ =
      gi1j1⁻¹ * gsj1 * gs1j1⁻¹ * gij2⁻¹ * gi1j2 * gs1j1 * gsj1⁻¹ * gij2 := by
    calc
      (gi1j2⁻¹ * gsj2) *
          (gi1j2 * gi1j1⁻¹ * (gsj2⁻¹ * gsj1 * gs1j1⁻¹) * (gij2⁻¹ * gi1j2) *
            (gs1j1 * gsj1⁻¹ * gsj2) * (gi1j2⁻¹ * gij2)) *
          (gi1j2⁻¹ * gsj2)⁻¹
        = gi1j2⁻¹ * (gsj2 * gi1j2) * gi1j1⁻¹ * gsj2⁻¹ * gsj1 * gs1j1⁻¹ *
            gij2⁻¹ * gi1j2 * gs1j1 * gsj1⁻¹ * (gsj2 * (gi1j2⁻¹ * gij2)) *
            gsj2⁻¹ * gi1j2 := by group
      _ = (gsj2 * gi1j1⁻¹) * gsj2⁻¹ * gsj1 * gs1j1⁻¹ * gij2⁻¹ * gi1j2 *
            gs1j1 * gsj1⁻¹ * (gi1j2⁻¹ * gij2) * gi1j2 := by
          rw [c_sj2_i1j2.eq, (c_sj2_i1j2.inv_right.mul_right c_sj2_ij2).eq]; group
      _ = gi1j1⁻¹ * gsj1 * gs1j1⁻¹ * gij2⁻¹ * gi1j2 * gs1j1 * gsj1⁻¹ * gij2 := by
          rw [c_sj2_i1j1.inv_right.eq, c_i1j2_ij2.inv_left.eq]; group
  have h_eq : gis1⁻¹ * gis2 * gi1j1⁻¹ * gi1j2 * gis2⁻¹ * gis1 =
      gi1j1⁻¹ * gsj1 * gs1j1⁻¹ * gij2⁻¹ * gi1j2 * gs1j1 * gsj1⁻¹ * gij2 := by
    apply mul_left_cancel (a := gis1)
    apply mul_right_cancel (b := gis2)
    have hL2 : gis1 * (gis1⁻¹ * gis2 * gi1j1⁻¹ * gi1j2 * gis2⁻¹ * gis1) * gis2 =
        gis2 * gi1j1⁻¹ * gi1j2 * gis1 := by
      calc
        gis1 * (gis1⁻¹ * gis2 * gi1j1⁻¹ * gi1j2 * gis2⁻¹ * gis1) * gis2
          = gis2 * gi1j1⁻¹ * gi1j2 * (gis2⁻¹ * gis1) * gis2 := by group
        _ = gis2 * gi1j1⁻¹ * gi1j2 * gis1 := by rw [c_is1_is2.inv_right.symm.eq]; group
    have hswap : gis2 * gs1j1⁻¹ * gij2⁻¹ * gis1 = gis1 * gs1j1⁻¹ * gij2⁻¹ * gis2 := by
      have h1' : Commute gis2 (gs1j1⁻¹ * gij2⁻¹) :=
        c_is2_s1j1.inv_right.mul_right c_is2_ij2.inv_right
      have h2' : Commute gis1 (gs1j1⁻¹ * gij2⁻¹) :=
        c_is1_s1j1.inv_right.mul_right c_is1_ij2.inv_right
      calc
        gis2 * gs1j1⁻¹ * gij2⁻¹ * gis1
          = (gis2 * (gs1j1⁻¹ * gij2⁻¹)) * gis1 := by group
        _ = (gs1j1⁻¹ * gij2⁻¹) * (gis2 * gis1) := by rw [h1'.eq]; group
        _ = ((gs1j1⁻¹ * gij2⁻¹) * gis1) * gis2 := by rw [c_is1_is2.symm.eq]; group
        _ = gis1 * gs1j1⁻¹ * gij2⁻¹ * gis2 := by rw [h2'.symm.eq]; group
    rw [hL2]
    calc
      gis2 * gi1j1⁻¹ * gi1j2 * gis1
        = gis2 * (gs1j1⁻¹ * gi1j1⁻¹) * gs1j1 * gi1j2 * gis1 * gij2⁻¹ * gij2 := by
          rw [c_s1j1_i1j1.inv_left.inv_right.eq]; group
      _ = gis2 * gs1j1⁻¹ * (gi1j1⁻¹ * gs1j1 * gi1j2 * gis1 * gij2⁻¹) * gij2 := by group
      _ = (gis2 * gs1j1⁻¹ * gij2⁻¹ * gis1) * gi1j2 * gs1j1 * gi1j1⁻¹ * gij2 := by
          rw [← hbox3]; group
      _ = gis1 * gs1j1⁻¹ * gij2⁻¹ * gis2 * gi1j2 * (gsj1 * (gsj1⁻¹ * (gs1j1 * gi1j1⁻¹))) *
            gij2 := by rw [hswap]; group
      _ = gis1 * gs1j1⁻¹ * (gij2⁻¹ * gis2 * gi1j2 * gsj1 * gi1j1⁻¹) *
            gs1j1 * gsj1⁻¹ * gij2 := by
          have c_mid : Commute gsj1 (gs1j1 * gi1j1⁻¹) :=
            c_s1j1_sj1.symm.mul_right c_sj1_i1j1.inv_right
          rw [c_mid.inv_left.eq, c_s1j1_i1j1.inv_right.eq]; group
      _ = gis1 * (gs1j1⁻¹ * gi1j1⁻¹) * gsj1 * gi1j2 * (gis2 * gij2⁻¹) *
            gs1j1 * gsj1⁻¹ * gij2 := by rw [← hbox2]; group
      _ = gis1 * gi1j1⁻¹ * (gs1j1⁻¹ * gsj1) * (gi1j2 * gij2⁻¹) *
            (gis2 * (gs1j1 * gsj1⁻¹ * gij2)) := by
          rw [c_s1j1_i1j1.inv_left.inv_right.eq, c_is2_ij2.inv_right.eq]; group
      _ = gis1 * (gi1j1⁻¹ * gsj1 * gs1j1⁻¹ * gij2⁻¹ * gi1j2 * gs1j1 * gsj1⁻¹ * gij2) *
            gis2 := by
          have c_tail : Commute gis2 (gs1j1 * gsj1⁻¹ * gij2) :=
            (c_is2_s1j1.mul_right c_is2_sj1.inv_right).mul_right c_is2_ij2
          rw [c_s1j1_sj1.inv_left.eq, c_i1j2_ij2.inv_right.eq, c_tail.eq]; group
  have hconj : (gi1j2⁻¹ * gsj2) *
      (gi1s1 * gis1⁻¹ * gis2 * gi1j2 * gi1j1⁻¹ * gis2⁻¹ * gis1 * gi1s1⁻¹) *
      (gi1j2⁻¹ * gsj2)⁻¹ =
      (gi1j2⁻¹ * gsj2) *
      (gi1j2 * gi1j1⁻¹ * (gsj2⁻¹ * gsj1 * gs1j1⁻¹) * (gij2⁻¹ * gi1j2) *
        (gs1j1 * gsj1⁻¹ * gsj2) * (gi1j2⁻¹ * gij2)) *
      (gi1j2⁻¹ * gsj2)⁻¹ := by
    rw [hL_conj, hR_conj, h_eq]
  exact mul_left_cancel (mul_right_cancel hconj)

/-- Master box-conjugation identity used four times in the interleaving case:
conjugating `phiGen n i j` by `g_{a,b} * g_{b+2,j-1}⁻¹` equals conjugating it by `g_{a,j-2}`. -/
private lemma conj_phiGen_box {n a b i j : ℕ} (ha1 : 1 ≤ a) (hai : a ≤ i)
    (hib : i + 1 ≤ b + 2) (hab : a ≤ b + 1) (hbj : b ≤ j - 2) (hij : i + 1 ≤ j - 1)
    (hjn : j ≤ n + 1) :
    (newGen n a b * (newGen n (b + 2) (j - 1))⁻¹) * phiGen n i j *
        (newGen n a b * (newGen n (b + 2) (j - 1))⁻¹)⁻¹ =
      newGen n a (j - 2) * phiGen n i j * (newGen n a (j - 2))⁻¹ := by
  let gab := newGen n a b
  let gaj2 := newGen n a (j - 2)
  let gb2 := newGen n (b + 2) (j - 1)
  let gij2 := newGen n i (j - 2)
  let gij1 := newGen n i (j - 1)
  let gi1j2 := newGen n (i + 1) (j - 2)
  let gi1j1 := newGen n (i + 1) (j - 1)
  have c_ij2_ij1 : Commute gij2 gij1 := newGen_commute_of_sub (Or.inl ⟨le_rfl, by omega⟩)
  have c_i1j2_i1j1 : Commute gi1j2 gi1j1 := newGen_commute_of_sub (Or.inl ⟨le_rfl, by omega⟩)
  have c_b2_ij1 : Commute gb2 gij1 := newGen_commute_of_sub (Or.inl ⟨by omega, le_rfl⟩)
  have c_b2_i1j1 : Commute gb2 gi1j1 := newGen_commute_of_sub (Or.inl ⟨hib, le_rfl⟩)
  have c_ab_aj2 : Commute gab gaj2 := newGen_commute_of_sub (Or.inl ⟨le_rfl, hbj⟩)
  have hbox1 : gij1 * gb2⁻¹ * gij2⁻¹ * gab⁻¹ * gaj2 =
      gaj2 * gab⁻¹ * gij2⁻¹ * gb2⁻¹ * gij1 :=
    (newGen_box_ext_inv (n := n) (i := a) (a := i) (j := b) (k := j - 2) (p := j - 1)
      ha1 hai (by omega) hab hbj (by omega) (by omega) (by omega)).symm
  have hbox2 : gaj2⁻¹ * gab * gi1j2 * gb2 * gi1j1⁻¹ =
      gi1j1⁻¹ * gb2 * gi1j2 * gab * gaj2⁻¹ :=
    newGen_box_ext (n := n) (i := a) (a := i + 1) (j := b) (k := j - 2) (p := j - 1)
      ha1 (by omega) hib hab hbj (by omega) (by omega) (by omega)
  rw [phiGen_def]
  calc
    (gab * gb2⁻¹) * (gij2⁻¹ * gij1 * gi1j2 * gi1j1⁻¹) * (gab * gb2⁻¹)⁻¹
      = gab * (gb2⁻¹ * (gij2⁻¹ * gij1)) * gi1j2 * (gi1j1⁻¹ * gb2) * gab⁻¹ := by group
    _ = gab * ((gb2⁻¹ * gij1) * gij2⁻¹) * gi1j2 * gb2 * gi1j1⁻¹ * gab⁻¹ := by
        rw [c_ij2_ij1.inv_left.eq, c_b2_i1j1.inv_right.symm.eq]; group
    _ = gab * (gij1 * gb2⁻¹ * gij2⁻¹ * gab⁻¹ * gaj2) *
          (gaj2⁻¹ * gab * gi1j2 * gb2 * gi1j1⁻¹) * gab⁻¹ := by
        rw [c_b2_ij1.inv_left.eq]; group
    _ = (gab * gaj2) * gab⁻¹ * gij2⁻¹ * (gb2⁻¹ * gij1) * gi1j1⁻¹ * gb2 *
          gi1j2 * (gab * gaj2⁻¹) * gab⁻¹ := by rw [hbox1, hbox2]; group
    _ = gaj2 * gij2⁻¹ * gij1 * (gb2⁻¹ * gi1j1⁻¹) * gb2 * gi1j2 * gaj2⁻¹ := by
        rw [c_ab_aj2.eq, c_b2_ij1.inv_left.eq, c_ab_aj2.inv_right.eq]; group
    _ = gaj2 * gij2⁻¹ * gij1 * (gi1j1⁻¹ * gi1j2) * gaj2⁻¹ := by
        rw [c_b2_i1j1.inv_left.inv_right.eq]; group
    _ = gaj2 * (gij2⁻¹ * gij1 * gi1j2 * gi1j1⁻¹) * gaj2⁻¹ := by
        rw [c_i1j2_i1j1.inv_right.symm.eq]; group

/-- First reduction of the interleaving case: simplifying the commutator conjugation factor. -/
private lemma interleave_comm_factor {n r s j : ℕ} (h1 : 1 ≤ r) (h2 : r + 1 ≤ s)
    (h3 : s < j) (h4 : j ≤ n + 1) :
    (newGen n (r + 1) (s - 1))⁻¹ *
        (phiGen n r j * phiGen n s j * (phiGen n r j)⁻¹ * (phiGen n s j)⁻¹) *
        (newGen n s (j - 2))⁻¹ =
      (newGen n r (s - 1))⁻¹ * (newGen n s (j - 2))⁻¹ * newGen n s (j - 1) *
        newGen n r (s - 1) * (newGen n (r + 1) (s - 1))⁻¹ * (newGen n s (j - 1))⁻¹ := by
  let grj2 := newGen n r (j - 2)
  let gr1j2 := newGen n (r + 1) (j - 2)
  let grs1 := newGen n r (s - 1)
  let gr1s1 := newGen n (r + 1) (s - 1)
  let gsj2 := newGen n s (j - 2)
  let gsj1 := newGen n s (j - 1)
  let gs1j2 := newGen n (s + 1) (j - 2)
  let gs1j1 := newGen n (s + 1) (j - 1)
  have hsub : ∀ a b c d, c ≤ a → b ≤ d → Commute (newGen n a b) (newGen n c d) :=
    fun _ _ _ _ ha hb ↦ newGen_commute_of_sub (Or.inl ⟨ha, hb⟩)
  have hfar : ∀ a b c d, b + 2 ≤ c → Commute (newGen n a b) (newGen n c d) :=
    fun _ _ _ _ hbc ↦ newGen_commute_of_far (Or.inl hbc)
  have hcomm_eq : phiGen n r j * phiGen n s j * (phiGen n r j)⁻¹ * (phiGen n s j)⁻¹ =
      (grj2⁻¹ * gr1j2) * (gsj2⁻¹ * gsj1 * gs1j1⁻¹) * (gr1j2⁻¹ * grj2) *
        (gs1j1 * gsj1⁻¹ * gsj2) := by
    have hstep1 : phiGen n r j * phiGen n s j * (phiGen n r j)⁻¹ =
        (grj2⁻¹ * gr1j2) * phiGen n s j * (gr1j2⁻¹ * grj2) := by
      rw [phiGen_def]
      exact conj_drop_comm
        (hsub _ _ _ _ (by omega) (by omega))
        (commute_phiGen_of_sub_out (by omega) le_rfl)
        (commute_phiGen_of_sub_out (by omega) le_rfl)
    have c_s1j2_mid : Commute gs1j2 (gs1j1⁻¹ * gr1j2⁻¹ * grj2 * gs1j1) :=
      (((hsub _ _ _ _ le_rfl (by omega)).inv_right.mul_right
        (hsub _ _ _ _ (by omega) le_rfl).inv_right).mul_right
        (hsub _ _ _ _ (by omega) le_rfl)).mul_right
        (hsub _ _ _ _ le_rfl (by omega))
    rw [hstep1]
    have hphi_sj : phiGen n s j = gsj2⁻¹ * gsj1 * gs1j2 * gs1j1⁻¹ := rfl
    rw [hphi_sj]
    calc
      (grj2⁻¹ * gr1j2) * (gsj2⁻¹ * gsj1 * gs1j2 * gs1j1⁻¹) * (gr1j2⁻¹ * grj2) *
          (gsj2⁻¹ * gsj1 * gs1j2 * gs1j1⁻¹)⁻¹
        = grj2⁻¹ * gr1j2 * gsj2⁻¹ * gsj1 *
            (gs1j2 * (gs1j1⁻¹ * gr1j2⁻¹ * grj2 * gs1j1)) * gs1j2⁻¹ * gsj1⁻¹ * gsj2 := by group
      _ = (grj2⁻¹ * gr1j2) * (gsj2⁻¹ * gsj1 * gs1j1⁻¹) * (gr1j2⁻¹ * grj2) *
            (gs1j1 * gsj1⁻¹ * gsj2) := by rw [c_s1j2_mid.eq]; group
  rw [hcomm_eq]
  have c_r1s1_rj2 : Commute gr1s1 grj2 := hsub _ _ _ _ (by omega) (by omega)
  have c_r1s1_r1j2 : Commute gr1s1 gr1j2 := hsub _ _ _ _ le_rfl (by omega)
  have c_sj1_s1j1 : Commute gsj1 gs1j1 := (hsub _ _ _ _ (by omega) le_rfl).symm
  have c_rs1_rj2 : Commute grs1 grj2 := hsub _ _ _ _ le_rfl (by omega)
  have c_r1s1_s1j1 : Commute gr1s1 gs1j1 := hfar _ _ _ _ (by omega)
  have c_rs1_s1j1 : Commute grs1 gs1j1 := hfar _ _ _ _ (by omega)
  have hbox1 : gr1j2 * gr1s1⁻¹ * gsj2⁻¹ * gs1j1⁻¹ * gsj1 =
      gsj1 * gs1j1⁻¹ * gsj2⁻¹ * gr1s1⁻¹ * gr1j2 := by
    have h := newGen_box_ext_inv (n := n) (i := r + 1) (a := s) (j := s - 1) (k := j - 2)
      (p := j - 1) (by omega) h2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have hs1 : s - 1 + 2 = s + 1 := by omega
    rw [hs1] at h; exact h
  have hbox2 : gsj1 * gs1j1⁻¹ * gsj2⁻¹ * grs1⁻¹ * grj2 =
      grj2 * grs1⁻¹ * gsj2⁻¹ * gs1j1⁻¹ * gsj1 := by
    have h := newGen_box_ext_inv (n := n) (i := r) (a := s) (j := s - 1) (k := j - 2)
      (p := j - 1) h1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have hs1 : s - 1 + 2 = s + 1 := by omega
    rw [hs1] at h; exact h.symm
  calc
    gr1s1⁻¹ * ((grj2⁻¹ * gr1j2) * (gsj2⁻¹ * gsj1 * gs1j1⁻¹) * (gr1j2⁻¹ * grj2) *
        (gs1j1 * gsj1⁻¹ * gsj2)) * gsj2⁻¹
      = (gr1s1⁻¹ * grj2⁻¹) * gr1j2 * gsj2⁻¹ * (gsj1 * gs1j1⁻¹) *
          gr1j2⁻¹ * grj2 * gs1j1 * gsj1⁻¹ := by group
    _ = grj2⁻¹ * (gr1s1⁻¹ * gr1j2) * gsj2⁻¹ * (gs1j1⁻¹ * gsj1) *
          gr1j2⁻¹ * grj2 * gs1j1 * gsj1⁻¹ := by
        rw [c_r1s1_rj2.inv_left.inv_right.eq, c_sj1_s1j1.inv_right.eq]; group
    _ = grj2⁻¹ * (gr1j2 * gr1s1⁻¹ * gsj2⁻¹ * gs1j1⁻¹ * gsj1) *
          gr1j2⁻¹ * grj2 * gs1j1 * gsj1⁻¹ := by rw [c_r1s1_r1j2.inv_left.eq]; group
    _ = grj2⁻¹ * gsj1 * gs1j1⁻¹ * gsj2⁻¹ * (gr1s1⁻¹ * grj2) * gs1j1 * gsj1⁻¹ := by
        rw [hbox1]; group
    _ = grj2⁻¹ * gsj1 * gs1j1⁻¹ * gsj2⁻¹ * grj2 * (gr1s1⁻¹ * gs1j1) * gsj1⁻¹ := by
        rw [c_r1s1_rj2.inv_left.eq]; group
    _ = grj2⁻¹ * gsj1 * gs1j1⁻¹ * gsj2⁻¹ * (grs1⁻¹ * (grs1 * grj2)) *
          gs1j1 * gr1s1⁻¹ * gsj1⁻¹ := by rw [c_r1s1_s1j1.inv_left.eq]; group
    _ = grj2⁻¹ * (gsj1 * gs1j1⁻¹ * gsj2⁻¹ * grs1⁻¹ * grj2) *
          grs1 * gs1j1 * gr1s1⁻¹ * gsj1⁻¹ := by rw [c_rs1_rj2.eq]; group
    _ = grs1⁻¹ * gsj2⁻¹ * (gs1j1⁻¹ * gsj1) * grs1 * gs1j1 * gr1s1⁻¹ * gsj1⁻¹ := by
        rw [hbox2]; group
    _ = grs1⁻¹ * gsj2⁻¹ * gsj1 * (gs1j1⁻¹ * grs1) * gs1j1 * gr1s1⁻¹ * gsj1⁻¹ := by
        rw [c_sj1_s1j1.inv_right.symm.eq]; group
    _ = grs1⁻¹ * gsj2⁻¹ * gsj1 * grs1 * gr1s1⁻¹ * gsj1⁻¹ := by
        rw [c_rs1_s1j1.inv_right.symm.eq]; group

/-- Relation (5): interleaving intervals (`r < i < s < j`) under `phiGen`. -/
theorem phiGen_rel_interleave {n r i s j : ℕ} (h1 : 1 ≤ r) (h2 : r < i) (h3 : i < s)
    (h4 : s < j) (h5 : j ≤ n + 1) :
    (phiGen n r s)⁻¹ * phiGen n i j * phiGen n r s =
      (phiGen n r j * phiGen n s j * (phiGen n r j)⁻¹ * (phiGen n s j)⁻¹) *
        phiGen n i j *
        (phiGen n r j * phiGen n s j * (phiGen n r j)⁻¹ * (phiGen n s j)⁻¹)⁻¹ := by
  let X := phiGen n i j
  let C := phiGen n r j * phiGen n s j * (phiGen n r j)⁻¹ * (phiGen n s j)⁻¹
  let grs2 := newGen n r (s - 2)
  let grs1 := newGen n r (s - 1)
  let gr1s2 := newGen n (r + 1) (s - 2)
  let gr1s1 := newGen n (r + 1) (s - 1)
  let gsj2 := newGen n s (j - 2)
  let gsj1 := newGen n s (j - 1)
  let gs1j1 := newGen n (s + 1) (j - 1)
  let grj2 := newGen n r (j - 2)
  let gr1j2 := newGen n (r + 1) (j - 2)
  let U := grs1⁻¹ * gsj2⁻¹ * gsj1 * grs1 * gr1s1⁻¹ * gsj1⁻¹
  have hU : gr1s1⁻¹ * C * gsj2⁻¹ = U := interleave_comm_factor h1 (by omega) h4 h5
  have c_sj2_X : Commute gsj2 X := commute_phiGen_of_sub_in (by omega) le_rfl
  have c_r1s2_rs1 : Commute gr1s2 grs1 := newGen_commute_of_sub (Or.inl ⟨by omega, by omega⟩)
  have c_r1s2_r1s1 : Commute gr1s2 gr1s1 := newGen_commute_of_sub (Or.inl ⟨le_rfl, by omega⟩)
  have c_sj2_r1s2 : Commute gsj2 gr1s2 := newGen_commute_of_far (Or.inr (by omega))
  have c_sj2_rs2 : Commute gsj2 grs2 := newGen_commute_of_far (Or.inr (by omega))
  have c_sj1_r1s2 : Commute gsj1 gr1s2 := newGen_commute_of_far (Or.inr (by omega))
  have c_sj1_rs2 : Commute gsj1 grs2 := newGen_commute_of_far (Or.inr (by omega))
  have hbox_rs2 : (grs2 * gsj1⁻¹) * X * (grs2 * gsj1⁻¹)⁻¹ = grj2 * X * grj2⁻¹ := by
    have h := conj_phiGen_box (n := n) (a := r) (b := s - 2) (i := i) (j := j)
      h1 (by omega) (by omega) (by omega) (by omega) (by omega) h5
    have hs : s - 2 + 2 = s := by omega
    rw [hs] at h; exact h
  have hbox_rs1 : (grs1 * gs1j1⁻¹) * X * (grs1 * gs1j1⁻¹)⁻¹ = grj2 * X * grj2⁻¹ := by
    have h := conj_phiGen_box (n := n) (a := r) (b := s - 1) (i := i) (j := j)
      h1 (by omega) (by omega) (by omega) (by omega) (by omega) h5
    have hs : s - 1 + 2 = s + 1 := by omega
    rw [hs] at h; exact h
  have hbox_r1s1 : (gr1s1 * gs1j1⁻¹) * X * (gr1s1 * gs1j1⁻¹)⁻¹ = gr1j2 * X * gr1j2⁻¹ := by
    have h := conj_phiGen_box (n := n) (a := r + 1) (b := s - 1) (i := i) (j := j)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h5
    have hs : s - 1 + 2 = s + 1 := by omega
    rw [hs] at h; exact h
  have hbox_r1s2 : (gr1s2 * gsj1⁻¹) * X * (gr1s2 * gsj1⁻¹)⁻¹ = gr1j2 * X * gr1j2⁻¹ := by
    have h := conj_phiGen_box (n := n) (a := r + 1) (b := s - 2) (i := i) (j := j)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h5
    have hs : s - 2 + 2 = s := by omega
    rw [hs] at h; exact h
  have h_core : (gr1s2⁻¹ * grs2 * gsj1⁻¹) * X * (gr1s2⁻¹ * grs2 * gsj1⁻¹)⁻¹ =
      (grs1 * gr1s1⁻¹ * gsj1⁻¹) * X * (grs1 * gr1s1⁻¹ * gsj1⁻¹)⁻¹ := by
    have h_step3 : gs1j1⁻¹ * X * gs1j1 =
        (gr1s1⁻¹ * gr1j2) * X * (gr1s1⁻¹ * gr1j2)⁻¹ := by
      calc
        gs1j1⁻¹ * X * gs1j1
          = gr1s1⁻¹ * ((gr1s1 * gs1j1⁻¹) * X * (gr1s1 * gs1j1⁻¹)⁻¹) * gr1s1 := by group
        _ = (gr1s1⁻¹ * gr1j2) * X * (gr1s1⁻¹ * gr1j2)⁻¹ := by rw [hbox_r1s1]; group
    have h_step4 : (gr1s2⁻¹ * gr1j2) * X * (gr1s2⁻¹ * gr1j2)⁻¹ = gsj1⁻¹ * X * gsj1 := by
      calc
        (gr1s2⁻¹ * gr1j2) * X * (gr1s2⁻¹ * gr1j2)⁻¹
          = gr1s2⁻¹ * (gr1j2 * X * gr1j2⁻¹) * gr1s2 := by group
        _ = gsj1⁻¹ * X * gsj1 := by rw [← hbox_r1s2]; group
    calc
      (gr1s2⁻¹ * grs2 * gsj1⁻¹) * X * (gr1s2⁻¹ * grs2 * gsj1⁻¹)⁻¹
        = gr1s2⁻¹ * ((grs2 * gsj1⁻¹) * X * (grs2 * gsj1⁻¹)⁻¹) * gr1s2 := by group
      _ = gr1s2⁻¹ * ((grs1 * gs1j1⁻¹) * X * (grs1 * gs1j1⁻¹)⁻¹) * gr1s2 := by
          rw [hbox_rs2, ← hbox_rs1]
      _ = (gr1s2⁻¹ * grs1) * (gs1j1⁻¹ * X * gs1j1) * (grs1⁻¹ * gr1s2) := by group
      _ = grs1 * (gr1s2⁻¹ * gr1s1⁻¹) * gr1j2 * X * gr1j2⁻¹ * (gr1s1 * gr1s2) * grs1⁻¹ := by
          rw [c_r1s2_rs1.inv_left.eq, c_r1s2_rs1.inv_right.symm.eq, h_step3]; group
      _ = grs1 * gr1s1⁻¹ * ((gr1s2⁻¹ * gr1j2) * X * (gr1s2⁻¹ * gr1j2)⁻¹) *
            gr1s1 * grs1⁻¹ := by
          rw [c_r1s2_r1s1.inv_left.inv_right.eq, c_r1s2_r1s1.symm.eq]; group
      _ = (grs1 * gr1s1⁻¹ * gsj1⁻¹) * X * (grs1 * gr1s1⁻¹ * gsj1⁻¹)⁻¹ := by
          rw [h_step4]; group
  let W := gsj1⁻¹ * gsj2 * grs1
  have h_conj_eq : (W * gr1s1⁻¹) * ((phiGen n r s)⁻¹ * X * phiGen n r s) * (W * gr1s1⁻¹)⁻¹ =
      (W * gr1s1⁻¹) * (C * X * C⁻¹) * (W * gr1s1⁻¹)⁻¹ := by
    have hL : (W * gr1s1⁻¹) * ((phiGen n r s)⁻¹ * X * phiGen n r s) * (W * gr1s1⁻¹)⁻¹ =
        (gr1s2⁻¹ * grs2 * gsj1⁻¹) * X * (gr1s2⁻¹ * grs2 * gsj1⁻¹)⁻¹ := by
      have hV : W * gr1s1⁻¹ * (phiGen n r s)⁻¹ = gsj1⁻¹ * gsj2 * gr1s2⁻¹ * grs2 := by
        have hphi_rs : phiGen n r s = grs2⁻¹ * grs1 * gr1s2 * gr1s1⁻¹ := rfl
        rw [hphi_rs]
        calc
          W * gr1s1⁻¹ * (grs2⁻¹ * grs1 * gr1s2 * gr1s1⁻¹)⁻¹
            = gsj1⁻¹ * gsj2 * (grs1 * gr1s2⁻¹) * grs1⁻¹ * grs2 := by dsimp only [W]; group
          _ = gsj1⁻¹ * gsj2 * gr1s2⁻¹ * grs2 := by rw [c_r1s2_rs1.inv_left.symm.eq]; group
      have hV_inv : phiGen n r s * (W * gr1s1⁻¹)⁻¹ = grs2⁻¹ * gr1s2 * gsj2⁻¹ * gsj1 := by
        simpa only [mul_inv_rev, inv_inv, mul_assoc] using congrArg Inv.inv hV
      calc
        (W * gr1s1⁻¹) * ((phiGen n r s)⁻¹ * X * phiGen n r s) * (W * gr1s1⁻¹)⁻¹
          = (W * gr1s1⁻¹ * (phiGen n r s)⁻¹) * X * (phiGen n r s * (W * gr1s1⁻¹)⁻¹) := by group
        _ = gsj1⁻¹ * (gsj2 * gr1s2⁻¹) * grs2 * X * grs2⁻¹ * (gr1s2 * gsj2⁻¹) * gsj1 := by
            rw [hV, hV_inv]; group
        _ = gsj1⁻¹ * gr1s2⁻¹ * (gsj2 * grs2) * X * (grs2⁻¹ * gsj2⁻¹) * gr1s2 * gsj1 := by
            rw [c_sj2_r1s2.inv_right.eq, c_sj2_r1s2.inv_left.symm.eq]; group
        _ = (gsj1⁻¹ * gr1s2⁻¹) * grs2 * (gsj2 * X) * gsj2⁻¹ * grs2⁻¹ * (gr1s2 * gsj1) := by
            rw [c_sj2_rs2.eq, c_sj2_rs2.inv_left.inv_right.symm.eq]; group
        _ = gr1s2⁻¹ * (gsj1⁻¹ * grs2) * X * (grs2⁻¹ * gsj1) * gr1s2 := by
            rw [c_sj2_X.eq, c_sj1_r1s2.inv_left.inv_right.eq, c_sj1_r1s2.symm.eq]; group
        _ = (gr1s2⁻¹ * grs2 * gsj1⁻¹) * X * (gr1s2⁻¹ * grs2 * gsj1⁻¹)⁻¹ := by
            rw [c_sj1_rs2.inv_left.eq, c_sj1_rs2.inv_right.symm.eq]; group
    have hR : (W * gr1s1⁻¹) * (C * X * C⁻¹) * (W * gr1s1⁻¹)⁻¹ =
        (grs1 * gr1s1⁻¹ * gsj1⁻¹) * X * (grs1 * gr1s1⁻¹ * gsj1⁻¹)⁻¹ := by
      have hU_inv : gsj2 * C⁻¹ * gr1s1 = U⁻¹ := by
        simpa only [mul_inv_rev, inv_inv, mul_assoc] using congrArg Inv.inv hU
      have hWU : W * U = grs1 * gr1s1⁻¹ * gsj1⁻¹ := by dsimp only [W, U]; group
      calc
        (W * gr1s1⁻¹) * (C * X * C⁻¹) * (W * gr1s1⁻¹)⁻¹
          = W * (gr1s1⁻¹ * C * gsj2⁻¹) * (gsj2 * X) * gsj2⁻¹ *
              (gsj2 * C⁻¹ * gr1s1) * W⁻¹ := by group
        _ = (W * U) * X * (W * U)⁻¹ := by rw [hU, hU_inv, c_sj2_X.eq]; group
        _ = (grs1 * gr1s1⁻¹ * gsj1⁻¹) * X * (grs1 * gr1s1⁻¹ * gsj1⁻¹)⁻¹ := by rw [hWU]
    rw [hL, hR, h_core]
  exact mul_left_cancel (mul_right_cancel h_conj_eq)

/-- The well-defined group homomorphism `φ : ClassicalGroup n →* NewPresGroup n` sending
`A_{i,j} ↦ g_{i,j-2}⁻¹ * g_{i,j-1} * g_{i+1,j-2} * g_{i+1,j-1}⁻¹`. -/
def phiHom (n : ℕ) : ClassicalGroup n →* NewPresGroup n :=
  ClassicalGroup.lift (phiGen n)
    (fun _ _ _ _ h1 h2 h3 h4 h5 ↦ phiGen_rel_disjoint h1 h2 h3 h4 h5)
    (fun _ _ _ _ h1 h2 h3 h4 h5 ↦ phiGen_rel_nested h1 h2 h3 h4 h5)
    (fun _ _ _ h1 h2 h3 h4 ↦ phiGen_rel_adj h1 h2 h3 h4)
    (fun _ _ _ h1 h2 h3 h4 ↦ phiGen_rel_eq_left h1 h2 h3 h4)
    (fun _ _ _ _ h1 h2 h3 h4 h5 ↦ phiGen_rel_interleave h1 h2 h3 h4 h5)

@[simp]
theorem phiHom_classicalGen {n i j : ℕ} (h1 : 1 ≤ i) (h2 : i < j) (h3 : j ≤ n + 1) :
    phiHom n (classicalGen n i j) =
      (newGen n i (j - 2))⁻¹ * newGen n i (j - 1) *
        newGen n (i + 1) (j - 2) * (newGen n (i + 1) (j - 1))⁻¹ := by
  exact ClassicalGroup.lift_classicalGen (phiGen n) _ _ _ _ _ h1 h2 h3

end

end WellDefinedHomomorphism

end Papers.arxiv_2208_02120
