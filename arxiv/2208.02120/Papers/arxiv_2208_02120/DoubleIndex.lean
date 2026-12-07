module

public import Papers.arxiv_2208_02120.Defs
public import Papers.arxiv_2208_02120.ClassicalPresentation
public import Papers.arxiv_2208_02120.LongestRelations
public import Papers.arxiv_2208_02120.WellDefinedHom
public import Papers.arxiv_2208_02120.Presentation

import Mathlib.Algebra.Group.Commutator
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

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
# Double-Index Reindexing Presentation and Literal-Statement Disproof

This module formalizes Corollary `\ref{07 of 15 may 2022}` of Caroline Namanya, *Pure braid group
presentations via longest elements* (`arXiv:2208.02120v3`):

1. **Sharp Repair (`DoubleIndexGroup n`)**:
   Reindexing connected subgraphs `[i, j - 1]` by pairs `1 ≤ i < j ≤ n + 1` with the repaired
   commutativity condition `k ≥ j + 1 ∨ (k ≤ i ∧ j ≤ l) ∨ (i ≤ k ∧ l ≤ j)` yields the group
   isomorphism `doubleIndexEquiv n : DoubleIndexGroup n ≃* pureSubgroup (n + 1)`.
2. **Literal-Statement Counterexample and Non-Isomorphism (`LiteralDoubleIndexGroup n`)**:
   Using the paper's literal inequalities (`k ≥ j + 2`, `k ≤ i ≤ j ≤ l`, `l ≤ k ≤ l ≤ j`), we prove
   at `n = 3` both generator non-commutativity `literalDoubleIndex_not_comm_12_34` and the abstract
   non-isomorphism `literalDoubleIndexGroup_three_not_iso : IsEmpty (LiteralDoubleIndexGroup 3 ≃*
   pureSubgroup 4)` via a finite 2-step nilpotent 2-group.

All results in this module are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2208_02120

open TauCeti TauCeti.BraidGroup

section DoubleIndexPresentation

public section

/-- Relator set for the repaired double-index presentation of `PB_{A_n}` on generators
`z_{i,j}` (`1 ≤ i < j ≤ n + 1`), correcting the disjointness threshold to `k ≥ j + 1` and the
symmetric inclusion clause to `i ≤ k ∧ l ≤ j`. -/
def doubleIndexRelSet (n : ℕ) : Set (FreeGroup (ClassicalPair n)) :=
  { w |
    (∃ p q : ClassicalPair n,
      (q.1.1 ≥ p.1.2 + 1 ∨ (q.1.1 ≤ p.1.1 ∧ p.1.2 ≤ q.1.2) ∨
        (p.1.1 ≤ q.1.1 ∧ q.1.2 ≤ p.1.2)) ∧
      w = FreeGroup.of p * FreeGroup.of q * (FreeGroup.of p)⁻¹ * (FreeGroup.of q)⁻¹) ∨
    (∃ i x j y k : ℕ, ∃ h : 1 ≤ i ∧ i < x ∧ x ≤ j ∧ j < y ∧ y < k ∧ k ≤ n + 1,
      let z_iy := FreeGroup.of (⟨(i, y), ⟨h.1, by omega, by omega⟩⟩ : ClassicalPair n)
      let z_ij := FreeGroup.of (⟨(i, j), ⟨h.1, by omega, by omega⟩⟩ : ClassicalPair n)
      let z_xy := FreeGroup.of (⟨(x, y), ⟨by omega, by omega, by omega⟩⟩ : ClassicalPair n)
      let z_j1k := FreeGroup.of (⟨(j + 1, k), ⟨by omega, by omega, h.2.2.2.2.2⟩⟩ : ClassicalPair n)
      let z_xk := FreeGroup.of (⟨(x, k), ⟨by omega, by omega, h.2.2.2.2.2⟩⟩ : ClassicalPair n)
      w = (z_iy⁻¹ * z_ij * z_xy * z_j1k * z_xk⁻¹) *
          (z_xk⁻¹ * z_j1k * z_xy * z_ij * z_iy⁻¹)⁻¹) }

theorem doubleIndexRelSet_def (n : ℕ) :
    doubleIndexRelSet n =
      { w |
        (∃ p q : ClassicalPair n,
          (q.1.1 ≥ p.1.2 + 1 ∨ (q.1.1 ≤ p.1.1 ∧ p.1.2 ≤ q.1.2) ∨
            (p.1.1 ≤ q.1.1 ∧ q.1.2 ≤ p.1.2)) ∧
          w = FreeGroup.of p * FreeGroup.of q * (FreeGroup.of p)⁻¹ * (FreeGroup.of q)⁻¹) ∨
        (∃ i x j y k : ℕ, ∃ h : 1 ≤ i ∧ i < x ∧ x ≤ j ∧ j < y ∧ y < k ∧ k ≤ n + 1,
          let z_iy := FreeGroup.of (⟨(i, y), ⟨h.1, by omega, by omega⟩⟩ : ClassicalPair n)
          let z_ij := FreeGroup.of (⟨(i, j), ⟨h.1, by omega, by omega⟩⟩ : ClassicalPair n)
          let z_xy := FreeGroup.of (⟨(x, y), ⟨by omega, by omega, by omega⟩⟩ : ClassicalPair n)
          let z_j1k :=
            FreeGroup.of (⟨(j + 1, k), ⟨by omega, by omega, h.2.2.2.2.2⟩⟩ : ClassicalPair n)
          let z_xk := FreeGroup.of (⟨(x, k), ⟨by omega, by omega, h.2.2.2.2.2⟩⟩ : ClassicalPair n)
          w = (z_iy⁻¹ * z_ij * z_xy * z_j1k * z_xk⁻¹) *
              (z_xk⁻¹ * z_j1k * z_xy * z_ij * z_iy⁻¹)⁻¹) } :=
  (rfl)

/-- The repaired double-index presented group on pairs `1 ≤ i < j ≤ n + 1`. -/
abbrev DoubleIndexGroup (n : ℕ) : Type :=
  PresentedGroup (doubleIndexRelSet n)

/-- The generator `z_{i,j}` of `DoubleIndexGroup n`, equal to `1` outside `1 ≤ i < j ≤ n + 1`. -/
def doubleIndexGen (n i j : ℕ) : DoubleIndexGroup n :=
  if h : 1 ≤ i ∧ i < j ∧ j ≤ n + 1 then PresentedGroup.of ⟨(i, j), h⟩ else 1

theorem doubleIndexGen_def (n i j : ℕ) :
    doubleIndexGen n i j =
      if h : 1 ≤ i ∧ i < j ∧ j ≤ n + 1 then PresentedGroup.of ⟨(i, j), h⟩ else 1 :=
  (rfl)

theorem doubleIndexGen_eq_of {n i j : ℕ} (h1 : 1 ≤ i) (h2 : i < j) (h3 : j ≤ n + 1) :
    doubleIndexGen n i j = PresentedGroup.of ⟨(i, j), ⟨h1, h2, h3⟩⟩ := by
  rw [doubleIndexGen_def, dite_eq_left_of_eq_true (eq_true ⟨h1, h2, h3⟩)]

theorem doubleIndexGen_of_not {n i j : ℕ} (h : ¬ (1 ≤ i ∧ i < j ∧ j ≤ n + 1)) :
    doubleIndexGen n i j = 1 := by
  rw [doubleIndexGen_def, dite_eq_right_of_eq_false (eq_false h)]

/-- Universal property of `DoubleIndexGroup n`. -/
def DoubleIndexGroup.lift {n : ℕ} {G : Type*} [Group G] (f : ClassicalPair n → G)
    (h_comm : ∀ p q : ClassicalPair n,
      (q.1.1 ≥ p.1.2 + 1 ∨ (q.1.1 ≤ p.1.1 ∧ p.1.2 ≤ q.1.2) ∨
        (p.1.1 ≤ q.1.1 ∧ q.1.2 ≤ p.1.2)) →
      f p * f q = f q * f p)
    (h_box : ∀ i x j y k : ℕ, ∀ h : 1 ≤ i ∧ i < x ∧ x ≤ j ∧ j < y ∧ y < k ∧ k ≤ n + 1,
      (f ⟨(i, y), ⟨h.1, by omega, by omega⟩⟩)⁻¹ *
        f ⟨(i, j), ⟨h.1, by omega, by omega⟩⟩ *
        f ⟨(x, y), ⟨by omega, by omega, by omega⟩⟩ *
        f ⟨(j + 1, k), ⟨by omega, by omega, h.2.2.2.2.2⟩⟩ *
        (f ⟨(x, k), ⟨by omega, by omega, h.2.2.2.2.2⟩⟩)⁻¹ =
      (f ⟨(x, k), ⟨by omega, by omega, h.2.2.2.2.2⟩⟩)⁻¹ *
        f ⟨(j + 1, k), ⟨by omega, by omega, h.2.2.2.2.2⟩⟩ *
        f ⟨(x, y), ⟨by omega, by omega, by omega⟩⟩ *
        f ⟨(i, j), ⟨h.1, by omega, by omega⟩⟩ *
        (f ⟨(i, y), ⟨h.1, by omega, by omega⟩⟩)⁻¹) :
    DoubleIndexGroup n →* G :=
  PresentedGroup.toGroup (f := f) <| by
    intro w hw
    rw [doubleIndexRelSet_def] at hw
    rcases hw with ⟨p, q, h, rfl⟩ | ⟨i, x, j, y, k, h, rfl⟩
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      rw [h_comm p q h]
      group
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      rw [h_box i x j y k h]
      group

@[simp]
theorem DoubleIndexGroup.lift_of {n : ℕ} {G : Type*} [Group G] (f : ClassicalPair n → G)
    (h_comm : ∀ p q : ClassicalPair n,
      (q.1.1 ≥ p.1.2 + 1 ∨ (q.1.1 ≤ p.1.1 ∧ p.1.2 ≤ q.1.2) ∨
        (p.1.1 ≤ q.1.1 ∧ q.1.2 ≤ p.1.2)) →
      f p * f q = f q * f p)
    (h_box : ∀ i x j y k : ℕ, ∀ h : 1 ≤ i ∧ i < x ∧ x ≤ j ∧ j < y ∧ y < k ∧ k ≤ n + 1,
      (f ⟨(i, y), ⟨h.1, by omega, by omega⟩⟩)⁻¹ *
        f ⟨(i, j), ⟨h.1, by omega, by omega⟩⟩ *
        f ⟨(x, y), ⟨by omega, by omega, by omega⟩⟩ *
        f ⟨(j + 1, k), ⟨by omega, by omega, h.2.2.2.2.2⟩⟩ *
        (f ⟨(x, k), ⟨by omega, by omega, h.2.2.2.2.2⟩⟩)⁻¹ =
      (f ⟨(x, k), ⟨by omega, by omega, h.2.2.2.2.2⟩⟩)⁻¹ *
        f ⟨(j + 1, k), ⟨by omega, by omega, h.2.2.2.2.2⟩⟩ *
        f ⟨(x, y), ⟨by omega, by omega, by omega⟩⟩ *
        f ⟨(i, j), ⟨h.1, by omega, by omega⟩⟩ *
        (f ⟨(i, y), ⟨h.1, by omega, by omega⟩⟩)⁻¹)
    (p : ClassicalPair n) :
    DoubleIndexGroup.lift f h_comm h_box (PresentedGroup.of p) = f p :=
  PresentedGroup.toGroup.of _

private lemma doubleIndex_comm {n : ℕ} {p q : ClassicalPair n}
    (h : q.1.1 ≥ p.1.2 + 1 ∨ (q.1.1 ≤ p.1.1 ∧ p.1.2 ≤ q.1.2) ∨
      (p.1.1 ≤ q.1.1 ∧ q.1.2 ≤ p.1.2)) :
    (PresentedGroup.of p : DoubleIndexGroup n) * PresentedGroup.of q =
      PresentedGroup.of q * PresentedGroup.of p := by
  have hmem : (FreeGroup.of p * FreeGroup.of q) * (FreeGroup.of q * FreeGroup.of p)⁻¹ ∈
      doubleIndexRelSet n := by
    rw [doubleIndexRelSet_def]
    exact Or.inl ⟨p, q, h, by group⟩
  have hmk := PresentedGroup.mk_eq_mk_of_mul_inv_mem hmem
  simp only [map_mul] at hmk
  exact hmk

private lemma doubleIndex_box {n i x j y k : ℕ}
    (h : 1 ≤ i ∧ i < x ∧ x ≤ j ∧ j < y ∧ y < k ∧ k ≤ n + 1) :
    (PresentedGroup.of (⟨(i, y), ⟨h.1, by omega, by omega⟩⟩ : ClassicalPair n) :
        DoubleIndexGroup n)⁻¹ *
      PresentedGroup.of ⟨(i, j), ⟨h.1, by omega, by omega⟩⟩ *
      PresentedGroup.of ⟨(x, y), ⟨by omega, by omega, by omega⟩⟩ *
      PresentedGroup.of ⟨(j + 1, k), ⟨by omega, by omega, h.2.2.2.2.2⟩⟩ *
      (PresentedGroup.of ⟨(x, k), ⟨by omega, by omega, h.2.2.2.2.2⟩⟩)⁻¹ =
    (PresentedGroup.of ⟨(x, k), ⟨by omega, by omega, h.2.2.2.2.2⟩⟩)⁻¹ *
      PresentedGroup.of ⟨(j + 1, k), ⟨by omega, by omega, h.2.2.2.2.2⟩⟩ *
      PresentedGroup.of ⟨(x, y), ⟨by omega, by omega, by omega⟩⟩ *
      PresentedGroup.of ⟨(i, j), ⟨h.1, by omega, by omega⟩⟩ *
      (PresentedGroup.of ⟨(i, y), ⟨h.1, by omega, by omega⟩⟩)⁻¹ := by
  have hmem :
      ((FreeGroup.of (⟨(i, y), ⟨h.1, by omega, by omega⟩⟩ : ClassicalPair n))⁻¹ *
        FreeGroup.of ⟨(i, j), ⟨h.1, by omega, by omega⟩⟩ *
        FreeGroup.of ⟨(x, y), ⟨by omega, by omega, by omega⟩⟩ *
        FreeGroup.of ⟨(j + 1, k), ⟨by omega, by omega, h.2.2.2.2.2⟩⟩ *
        (FreeGroup.of ⟨(x, k), ⟨by omega, by omega, h.2.2.2.2.2⟩⟩)⁻¹) *
      ((FreeGroup.of ⟨(x, k), ⟨by omega, by omega, h.2.2.2.2.2⟩⟩)⁻¹ *
        FreeGroup.of ⟨(j + 1, k), ⟨by omega, by omega, h.2.2.2.2.2⟩⟩ *
        FreeGroup.of ⟨(x, y), ⟨by omega, by omega, by omega⟩⟩ *
        FreeGroup.of ⟨(i, j), ⟨h.1, by omega, by omega⟩⟩ *
        (FreeGroup.of ⟨(i, y), ⟨h.1, by omega, by omega⟩⟩)⁻¹)⁻¹ ∈ doubleIndexRelSet n := by
    rw [doubleIndexRelSet_def]
    exact Or.inr ⟨i, x, j, y, k, h, rfl⟩
  have hmk := PresentedGroup.mk_eq_mk_of_mul_inv_mem hmem
  simp only [map_mul, map_inv] at hmk
  exact hmk

private def pairToConn {n : ℕ} (p : ClassicalPair n) : ConnSubgraph n :=
  ⟨p.1.1, p.1.2 - 1, p.2.1,
    Nat.le_sub_of_add_le (Nat.succ_le_of_lt p.2.2.1),
    Nat.sub_le_of_le_add p.2.2.2⟩

private def connToPair {n : ℕ} (A : ConnSubgraph n) : ClassicalPair n :=
  ⟨(A.lo, A.hi + 1),
    ⟨A.one_le_lo, Nat.lt_succ_of_le A.lo_le_hi, Nat.add_le_add_right A.hi_le_n 1⟩⟩

private lemma connToPair_pairToConn {n : ℕ} (p : ClassicalPair n) :
    connToPair (pairToConn p) = p := by
  apply Subtype.ext
  have hp := p.2
  exact Prod.ext rfl (by dsimp [connToPair, pairToConn]; omega)

private lemma pairToConn_connToPair {n : ℕ} (A : ConnSubgraph n) :
    pairToConn (connToPair A) = A := by
  ext <;> simp [pairToConn, connToPair]

/-- Homomorphism `DoubleIndexGroup n →* NewPresGroup n` sending `z_{i,j} ↦ [i, j - 1]`. -/
def doubleIndexToNewPres (n : ℕ) : DoubleIndexGroup n →* NewPresGroup n :=
  DoubleIndexGroup.lift
    (fun p ↦ PresentedGroup.of (pairToConn p))
    (fun p q h ↦ by
      refine newPres_comm_of_far_or_sub ?_
      have hp := p.2
      have hq := q.2
      rcases h with hfar | hsub1 | hsub2
      · left
        rw [two_le_intervalDist_iff]
        left
        dsimp [pairToConn]
        omega
      · right; left
        rw [ConnSubgraph.sub_def]
        dsimp [pairToConn]
        omega
      · right; right
        rw [ConnSubgraph.sub_def]
        dsimp [pairToConn]
        omega)
    (fun i x j y k h ↦ by
      let A : ConnSubgraph n := ⟨i, j - 1, h.1, by omega, by omega⟩
      let B : ConnSubgraph n := ⟨x, y - 1, by omega, by omega, by omega⟩
      let C : ConnSubgraph n := ⟨j + 1, k - 1, by omega, by omega, by omega⟩
      have hComp : A.Compatible B C := by
        rw [ConnSubgraph.compatible_def]
        left
        dsimp [A, B, C]
        omega
      have hAB : A.span B = ⟨i, y - 1, h.1, by omega, by omega⟩ := by
        ext <;> simp [A, B] <;> omega
      have hBC : B.span C = ⟨x, k - 1, by omega, by omega, by omega⟩ := by
        ext <;> simp [B, C] <;> omega
      have hCB : C.span B = B.span C := ConnSubgraph.span_comm C B
      have hBA : B.span A = A.span B := ConnSubgraph.span_comm B A
      have hbox := newPres_box hComp
      rw [hCB, hBA, hAB, hBC] at hbox
      exact hbox)

/-- Inverse homomorphism `NewPresGroup n →* DoubleIndexGroup n` sending `[i, j] ↦ z_{i, j + 1}`. -/
def newPresToDoubleIndex (n : ℕ) : NewPresGroup n →* DoubleIndexGroup n :=
  NewPresGroup.lift
    (fun A ↦ PresentedGroup.of (connToPair A))
    (fun A B h ↦ by
      have hA1 := A.one_le_lo; have hA2 := A.lo_le_hi; have hA3 := A.hi_le_n
      have hB1 := B.one_le_lo; have hB2 := B.lo_le_hi; have hB3 := B.hi_le_n
      rcases h with hdist | hsub1 | hsub2
      · rw [two_le_intervalDist_iff] at hdist
        rcases hdist with hAB | hBA
        · exact doubleIndex_comm (Or.inl (by dsimp [connToPair]; omega))
        · exact (doubleIndex_comm (Or.inl (by dsimp [connToPair]; omega))).symm
      · rw [ConnSubgraph.sub_def] at hsub1
        exact doubleIndex_comm (Or.inr (Or.inl (by dsimp [connToPair]; omega)))
      · rw [ConnSubgraph.sub_def] at hsub2
        exact doubleIndex_comm (Or.inr (Or.inr (by dsimp [connToPair]; omega))))
    (fun A B C h ↦ by
      have case_left : ∀ {X Y Z : ConnSubgraph n},
          Z.lo = X.hi + 2 → X.lo < Y.lo → Y.lo ≤ X.hi + 1 → X.hi + 1 ≤ Y.hi → Y.hi < Z.hi →
          (PresentedGroup.of (connToPair (X.span Y)) : DoubleIndexGroup n)⁻¹ *
            PresentedGroup.of (connToPair X) *
            PresentedGroup.of (connToPair Y) *
            PresentedGroup.of (connToPair Z) *
            (PresentedGroup.of (connToPair (Y.span Z)))⁻¹ =
          (PresentedGroup.of (connToPair (Z.span Y)))⁻¹ *
            PresentedGroup.of (connToPair Z) *
            PresentedGroup.of (connToPair Y) *
            PresentedGroup.of (connToPair X) *
            (PresentedGroup.of (connToPair (Y.span X)))⁻¹ := by
        intro X Y Z hZlo h1 h2 h3 h4
        have hX1 := X.one_le_lo; have hX2 := X.lo_le_hi
        have hZ3 := Z.hi_le_n
        have hb : 1 ≤ X.lo ∧ X.lo < Y.lo ∧ Y.lo ≤ X.hi + 1 ∧ X.hi + 1 < Y.hi + 1 ∧
            Y.hi + 1 < Z.hi + 1 ∧ Z.hi + 1 ≤ n + 1 := by omega
        have hbox := doubleIndex_box (n := n) hb
        have heq1 : connToPair (X.span Y) = ⟨(X.lo, Y.hi + 1), ⟨hb.1, by omega, by omega⟩⟩ := by
          apply Subtype.ext
          simp only [connToPair, ConnSubgraph.span_lo, ConnSubgraph.span_hi, Prod.mk.injEq]
          omega
        have heq2 : connToPair (Y.span Z) =
            ⟨(Y.lo, Z.hi + 1), ⟨by omega, by omega, hb.2.2.2.2.2⟩⟩ := by
          apply Subtype.ext
          simp only [connToPair, ConnSubgraph.span_lo, ConnSubgraph.span_hi, Prod.mk.injEq]
          omega
        have heq3 : connToPair (Z.span Y) =
            ⟨(Y.lo, Z.hi + 1), ⟨by omega, by omega, hb.2.2.2.2.2⟩⟩ := by
          apply Subtype.ext
          simp only [connToPair, ConnSubgraph.span_lo, ConnSubgraph.span_hi, Prod.mk.injEq]
          omega
        have heq4 : connToPair (Y.span X) = ⟨(X.lo, Y.hi + 1), ⟨hb.1, by omega, by omega⟩⟩ := by
          apply Subtype.ext
          simp only [connToPair, ConnSubgraph.span_lo, ConnSubgraph.span_hi, Prod.mk.injEq]
          omega
        have heq5 : connToPair Z =
            ⟨(X.hi + 1 + 1, Z.hi + 1), ⟨by omega, by omega, hb.2.2.2.2.2⟩⟩ := by
          apply Subtype.ext
          simp only [connToPair, hZlo]
        have heqX : connToPair X = ⟨(X.lo, X.hi + 1), ⟨hb.1, by omega, by omega⟩⟩ := rfl
        have heqY : connToPair Y = ⟨(Y.lo, Y.hi + 1), ⟨by omega, by omega, by omega⟩⟩ := rfl
        rw [heq1, heq2, heq3, heq4, heq5, heqX, heqY]
        exact hbox
      rw [ConnSubgraph.compatible_def] at h
      rcases h with ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5⟩
      · exact case_left h1 h2 h3 h4 h5
      · exact (case_left h1 h2 h3 h4 h5).symm)

/-- Group isomorphism `DoubleIndexGroup n ≃* NewPresGroup n`. -/
def doubleIndexNewPresEquiv (n : ℕ) : DoubleIndexGroup n ≃* NewPresGroup n where
  toFun := doubleIndexToNewPres n
  invFun := newPresToDoubleIndex n
  left_inv := by
    have hcomp :
        (newPresToDoubleIndex n).comp (doubleIndexToNewPres n) =
          MonoidHom.id (DoubleIndexGroup n) := by
      apply PresentedGroup.ext
      intro p
      change newPresToDoubleIndex n (doubleIndexToNewPres n (PresentedGroup.of p)) =
        PresentedGroup.of p
      have h1 : doubleIndexToNewPres n (PresentedGroup.of p) =
          PresentedGroup.of (pairToConn p) :=
        DoubleIndexGroup.lift_of _ _ _ p
      rw [h1]
      have h2 : newPresToDoubleIndex n (PresentedGroup.of (pairToConn p)) =
          PresentedGroup.of (connToPair (pairToConn p)) :=
        NewPresGroup.lift_of _ _ _ _
      rw [h2, connToPair_pairToConn]
    exact fun x ↦ DFunLike.congr_fun hcomp x
  right_inv := by
    have hcomp :
        (doubleIndexToNewPres n).comp (newPresToDoubleIndex n) =
          MonoidHom.id (NewPresGroup n) := by
      apply NewPresGroup.hom_ext
      intro A
      change doubleIndexToNewPres n (newPresToDoubleIndex n (PresentedGroup.of A)) =
        PresentedGroup.of A
      have h1 : newPresToDoubleIndex n (PresentedGroup.of A) =
          PresentedGroup.of (connToPair A) :=
        NewPresGroup.lift_of _ _ _ A
      rw [h1]
      have h2 : doubleIndexToNewPres n (PresentedGroup.of (connToPair A)) =
          PresentedGroup.of (pairToConn (connToPair A)) :=
        DoubleIndexGroup.lift_of _ _ _ _
      rw [h2, pairToConn_connToPair]
    exact fun x ↦ DFunLike.congr_fun hcomp x
  map_mul' := (doubleIndexToNewPres n).map_mul

/-- Repaired double-index presentation isomorphism `DoubleIndexGroup n ≃* pureSubgroup (n + 1)`. -/
noncomputable def doubleIndexEquiv (n : ℕ) : DoubleIndexGroup n ≃* pureSubgroup (n + 1) :=
  (doubleIndexNewPresEquiv n).trans (newPresEquiv n)

/-- Under `doubleIndexEquiv n`, each valid generator `z_{i,j}` maps to `subFullTwist n i (j - 1)`
in `BraidGroup (n + 1)`. -/
theorem coe_doubleIndexEquiv_gen {n i j : ℕ} (h1 : 1 ≤ i) (h2 : i < j) (h3 : j ≤ n + 1) :
    (doubleIndexEquiv n (doubleIndexGen n i j) : BraidGroup (n + 1)) =
      subFullTwist n i (j - 1) := by
  rw [doubleIndexGen_eq_of h1 h2 h3]
  change (newPresEquiv n (doubleIndexToNewPres n (PresentedGroup.of _)) :
      BraidGroup (n + 1)) = _
  have hmap : doubleIndexToNewPres n (PresentedGroup.of ⟨(i, j), ⟨h1, h2, h3⟩⟩) =
      PresentedGroup.of (pairToConn ⟨(i, j), ⟨h1, h2, h3⟩⟩) :=
    DoubleIndexGroup.lift_of _ _ _ _
  rw [hmap, coe_newPresEquiv_of]
  exact ConnSubgraph.fullTwist_def _

end

end DoubleIndexPresentation

section LiteralDoubleIndexDisproof

open scoped commutatorElement

public section

/-- Literal relator set from the paper's stated double-index commutator inequalities
(`k ≥ j + 2 ∨ (k ≤ i ∧ i ≤ j ∧ j ≤ l) ∨ (l ≤ k ∧ k ≤ l ∧ l ≤ j)`) together with the same box
relations. -/
def literalDoubleIndexRelSet (n : ℕ) : Set (FreeGroup (ClassicalPair n)) :=
  { w |
    (∃ p q : ClassicalPair n,
      (q.1.1 ≥ p.1.2 + 2 ∨
        (q.1.1 ≤ p.1.1 ∧ p.1.1 ≤ p.1.2 ∧ p.1.2 ≤ q.1.2) ∨
        (q.1.2 ≤ q.1.1 ∧ q.1.1 ≤ q.1.2 ∧ q.1.2 ≤ p.1.2)) ∧
      w = FreeGroup.of p * FreeGroup.of q * (FreeGroup.of p)⁻¹ * (FreeGroup.of q)⁻¹) ∨
    (∃ i x j y k : ℕ, ∃ h : 1 ≤ i ∧ i < x ∧ x ≤ j ∧ j < y ∧ y < k ∧ k ≤ n + 1,
      let z_iy := FreeGroup.of (⟨(i, y), ⟨h.1, by omega, by omega⟩⟩ : ClassicalPair n)
      let z_ij := FreeGroup.of (⟨(i, j), ⟨h.1, by omega, by omega⟩⟩ : ClassicalPair n)
      let z_xy := FreeGroup.of (⟨(x, y), ⟨by omega, by omega, by omega⟩⟩ : ClassicalPair n)
      let z_j1k := FreeGroup.of (⟨(j + 1, k), ⟨by omega, by omega, h.2.2.2.2.2⟩⟩ : ClassicalPair n)
      let z_xk := FreeGroup.of (⟨(x, k), ⟨by omega, by omega, h.2.2.2.2.2⟩⟩ : ClassicalPair n)
      w = (z_iy⁻¹ * z_ij * z_xy * z_j1k * z_xk⁻¹) *
          (z_xk⁻¹ * z_j1k * z_xy * z_ij * z_iy⁻¹)⁻¹) }

theorem literalDoubleIndexRelSet_def (n : ℕ) :
    literalDoubleIndexRelSet n =
      { w |
        (∃ p q : ClassicalPair n,
          (q.1.1 ≥ p.1.2 + 2 ∨
            (q.1.1 ≤ p.1.1 ∧ p.1.1 ≤ p.1.2 ∧ p.1.2 ≤ q.1.2) ∨
            (q.1.2 ≤ q.1.1 ∧ q.1.1 ≤ q.1.2 ∧ q.1.2 ≤ p.1.2)) ∧
          w = FreeGroup.of p * FreeGroup.of q * (FreeGroup.of p)⁻¹ * (FreeGroup.of q)⁻¹) ∨
        (∃ i x j y k : ℕ, ∃ h : 1 ≤ i ∧ i < x ∧ x ≤ j ∧ j < y ∧ y < k ∧ k ≤ n + 1,
          let z_iy := FreeGroup.of (⟨(i, y), ⟨h.1, by omega, by omega⟩⟩ : ClassicalPair n)
          let z_ij := FreeGroup.of (⟨(i, j), ⟨h.1, by omega, by omega⟩⟩ : ClassicalPair n)
          let z_xy := FreeGroup.of (⟨(x, y), ⟨by omega, by omega, by omega⟩⟩ : ClassicalPair n)
          let z_j1k :=
            FreeGroup.of (⟨(j + 1, k), ⟨by omega, by omega, h.2.2.2.2.2⟩⟩ : ClassicalPair n)
          let z_xk := FreeGroup.of (⟨(x, k), ⟨by omega, by omega, h.2.2.2.2.2⟩⟩ : ClassicalPair n)
          w = (z_iy⁻¹ * z_ij * z_xy * z_j1k * z_xk⁻¹) *
              (z_xk⁻¹ * z_j1k * z_xy * z_ij * z_iy⁻¹)⁻¹) } :=
  (rfl)

/-- The group defined by the literal double-index relator set. -/
abbrev LiteralDoubleIndexGroup (n : ℕ) : Type :=
  PresentedGroup (literalDoubleIndexRelSet n)

/-- The generator `z_{i,j}` of `LiteralDoubleIndexGroup n`, equal to `1` outside
`1 ≤ i < j ≤ n + 1`. -/
def literalDoubleIndexGen (n i j : ℕ) : LiteralDoubleIndexGroup n :=
  if h : 1 ≤ i ∧ i < j ∧ j ≤ n + 1 then PresentedGroup.of ⟨(i, j), h⟩ else 1

theorem literalDoubleIndexGen_def (n i j : ℕ) :
    literalDoubleIndexGen n i j =
      if h : 1 ≤ i ∧ i < j ∧ j ≤ n + 1 then PresentedGroup.of ⟨(i, j), h⟩ else 1 :=
  (rfl)

theorem literalDoubleIndexGen_eq_of {n i j : ℕ} (h1 : 1 ≤ i) (h2 : i < j) (h3 : j ≤ n + 1) :
    literalDoubleIndexGen n i j = PresentedGroup.of ⟨(i, j), ⟨h1, h2, h3⟩⟩ := by
  rw [literalDoubleIndexGen_def, dite_eq_left_of_eq_true (eq_true ⟨h1, h2, h3⟩)]

private def literalLift3 {G : Type*} [Group G] (f : ClassicalPair 3 → G)
    (h_comm : ∀ p q : ClassicalPair 3,
      q.1.1 ≤ p.1.1 → p.1.2 ≤ q.1.2 → f p * f q = f q * f p)
    (h_box :
      (f ⟨(1, 3), by omega⟩)⁻¹ * f ⟨(1, 2), by omega⟩ * f ⟨(2, 3), by omega⟩ *
        f ⟨(3, 4), by omega⟩ * (f ⟨(2, 4), by omega⟩)⁻¹ =
      (f ⟨(2, 4), by omega⟩)⁻¹ * f ⟨(3, 4), by omega⟩ * f ⟨(2, 3), by omega⟩ *
        f ⟨(1, 2), by omega⟩ * (f ⟨(1, 3), by omega⟩)⁻¹) :
    LiteralDoubleIndexGroup 3 →* G :=
  PresentedGroup.toGroup (f := f) <| by
    intro w hw
    rw [literalDoubleIndexRelSet_def] at hw
    rcases hw with ⟨p, q, h, rfl⟩ | ⟨i, x, j, y, k, h, rfl⟩
    · have hp := p.2
      have hq := q.2
      simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      rcases h with h1 | ⟨h1, _, h3⟩ | ⟨h1, _, _⟩
      · omega
      · rw [h_comm p q h1 h3]; group
      · omega
    · have hi : i = 1 := by omega
      have hx : x = 2 := by omega
      have hj : j = 2 := by omega
      have hy : y = 3 := by omega
      have hk : k = 4 := by omega
      subst hi hx hj hy hk
      simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      rw [h_box]
      group

private lemma literalLift3_of {G : Type*} [Group G] (f : ClassicalPair 3 → G)
    (h_comm : ∀ p q : ClassicalPair 3,
      q.1.1 ≤ p.1.1 → p.1.2 ≤ q.1.2 → f p * f q = f q * f p)
    (h_box :
      (f ⟨(1, 3), by omega⟩)⁻¹ * f ⟨(1, 2), by omega⟩ * f ⟨(2, 3), by omega⟩ *
        f ⟨(3, 4), by omega⟩ * (f ⟨(2, 4), by omega⟩)⁻¹ =
      (f ⟨(2, 4), by omega⟩)⁻¹ * f ⟨(3, 4), by omega⟩ * f ⟨(2, 3), by omega⟩ *
        f ⟨(1, 2), by omega⟩ * (f ⟨(1, 3), by omega⟩)⁻¹)
    (p : ClassicalPair 3) :
    literalLift3 f h_comm h_box (PresentedGroup.of p) = f p :=
  PresentedGroup.toGroup.of _

/-- In `LiteralDoubleIndexGroup 3`, the generators `z_{1,2}` and `z_{3,4}` fail to commute. -/
theorem literalDoubleIndex_not_comm_12_34 :
    literalDoubleIndexGen 3 1 2 * literalDoubleIndexGen 3 3 4 ≠
      literalDoubleIndexGen 3 3 4 * literalDoubleIndexGen 3 1 2 := by
  let a : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let b : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let f : ClassicalPair 3 → Equiv.Perm (Fin 3) := fun p ↦
    if p.1 = (1, 2) ∨ p.1 = (1, 3) then a
    else if p.1 = (3, 4) ∨ p.1 = (2, 4) then b
    else 1
  let φ : LiteralDoubleIndexGroup 3 →* Equiv.Perm (Fin 3) :=
    literalLift3 f
      (fun p q h1 h2 ↦ by
        rcases p with ⟨⟨i, j⟩, hp⟩
        rcases q with ⟨⟨k, l⟩, hq⟩
        dsimp only at h1 h2
        have hp' : (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 4) ∨
            (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 4) ∨ (i = 1 ∧ j = 4) := by omega
        have hq' : (k = 1 ∧ l = 2) ∨ (k = 2 ∧ l = 3) ∨ (k = 3 ∧ l = 4) ∨
            (k = 1 ∧ l = 3) ∨ (k = 2 ∧ l = 4) ∨ (k = 1 ∧ l = 4) := by omega
        rcases hp' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        first | omega | simp [f])
      (by
        dsimp [f, a, b]
        decide)
  intro hcomm
  have h12 := literalDoubleIndexGen_eq_of (n := 3) (i := 1) (j := 2)
    (by omega) (by omega) (by omega)
  have h34 := literalDoubleIndexGen_eq_of (n := 3) (i := 3) (j := 4)
    (by omega) (by omega) (by omega)
  rw [h12, h34] at hcomm
  have hmap := congrArg φ hcomm
  simp only [map_mul] at hmap
  have hφ : ∀ p : ClassicalPair 3, φ (PresentedGroup.of p) = f p :=
    fun _ ↦ PresentedGroup.toGroup.of _
  rw [hφ, hφ] at hmap
  have hf12 : f ⟨(1, 2), by omega⟩ = a := by simp [f]
  have hf34 : f ⟨(3, 4), by omega⟩ = b := by simp [f]
  rw [hf12, hf34] at hmap
  have hne : a * b ≠ b * a := by decide
  exact hne hmap

/-! ### Finite 2-step nilpotent 2-group witnessing abstract non-isomorphism at `n = 3` -/

private def heisBilin (u v : Fin 6 → ZMod 2) : Fin 5 → ZMod 2
  | ⟨0, _⟩ => u 0 * v 1 + u 3 * v 4
  | ⟨1, _⟩ => u 1 * v 2 + u 3 * v 4
  | ⟨2, _⟩ => u 0 * v 2 + u 3 * v 4
  | ⟨3, _⟩ => u 0 * v 4 + u 3 * v 4
  | ⟨4, _⟩ => u 2 * v 3 + u 3 * v 4

private lemma heisBilin_add_left (u₁ u₂ v : Fin 6 → ZMod 2) :
    heisBilin (u₁ + u₂) v = heisBilin u₁ v + heisBilin u₂ v := by
  ext i
  fin_cases i <;> simp only [heisBilin, Pi.add_apply] <;> ring

private lemma heisBilin_add_right (u v₁ v₂ : Fin 6 → ZMod 2) :
    heisBilin u (v₁ + v₂) = heisBilin u v₁ + heisBilin u v₂ := by
  ext i
  fin_cases i <;> simp only [heisBilin, Pi.add_apply] <;> ring

private lemma heisBilin_zero_left (v : Fin 6 → ZMod 2) : heisBilin 0 v = 0 := by
  ext i
  fin_cases i <;> simp [heisBilin]

private lemma heisBilin_zero_right (u : Fin 6 → ZMod 2) : heisBilin u 0 = 0 := by
  ext i
  fin_cases i <;> simp [heisBilin]

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

private lemma pi_zmod2_add_self {α : Type*} (u : α → ZMod 2) : u + u = 0 := by
  ext i
  exact zmod2_add_self (u i)

private lemma pi_zmod2_eq_iff {α : Type*} (u v : α → ZMod 2) : u = v ↔ u + v = 0 := by
  constructor
  · rintro rfl; exact pi_zmod2_add_self u
  · intro h
    calc
      u = u + 0 := (add_zero u).symm
      _ = u + (v + v) := by rw [pi_zmod2_add_self]
      _ = (u + v) + v := (add_assoc u v v).symm
      _ = v := by rw [h, zero_add]

private structure Heis2 where
  u : Fin 6 → ZMod 2
  z : Fin 5 → ZMod 2
  deriving DecidableEq

private lemma Heis2.ext' {a b : Heis2} (hu : a.u = b.u) (hz : a.z = b.z) : a = b := by
  cases a; cases b; congr

private def heis2Equiv : Heis2 ≃ (Fin 6 → ZMod 2) × (Fin 5 → ZMod 2) where
  toFun x := (x.u, x.z)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private local instance instFintypeHeis2 : Fintype Heis2 :=
  Fintype.ofEquiv _ heis2Equiv.symm

private local instance instGroupHeis2 : Group Heis2 where
  mul a b := ⟨a.u + b.u, a.z + b.z + heisBilin a.u b.u⟩
  one := ⟨0, 0⟩
  inv a := ⟨a.u, a.z + heisBilin a.u a.u⟩
  mul_assoc a b c := by
    apply Heis2.ext'
    · exact add_assoc a.u b.u c.u
    · change a.z + b.z + heisBilin a.u b.u + c.z + heisBilin (a.u + b.u) c.u =
        a.z + (b.z + c.z + heisBilin b.u c.u) + heisBilin a.u (b.u + c.u)
      rw [heisBilin_add_left, heisBilin_add_right]
      abel
  one_mul a := by
    apply Heis2.ext'
    · exact zero_add a.u
    · change 0 + a.z + heisBilin 0 a.u = a.z
      rw [zero_add, heisBilin_zero_left, add_zero]
  mul_one a := by
    apply Heis2.ext'
    · exact add_zero a.u
    · change a.z + 0 + heisBilin a.u 0 = a.z
      rw [add_zero, heisBilin_zero_right, add_zero]
  inv_mul_cancel a := by
    apply Heis2.ext'
    · exact pi_zmod2_add_self a.u
    · change a.z + heisBilin a.u a.u + a.z + heisBilin a.u a.u = 0
      rw [add_assoc]
      exact pi_zmod2_add_self _

private lemma heis2_mul_u (a b : Heis2) : (a * b).u = a.u + b.u := rfl

private lemma heis2_mul_z (a b : Heis2) : (a * b).z = a.z + b.z + heisBilin a.u b.u := rfl

private lemma heis2_one_u : (1 : Heis2).u = 0 := rfl

private lemma heis2_one_z : (1 : Heis2).z = 0 := rfl

private lemma heis2_inv_u (a : Heis2) : a⁻¹.u = a.u := rfl

private lemma heis2_inv_z (a : Heis2) : a⁻¹.z = a.z + heisBilin a.u a.u := rfl

private def heisComm (u v : Fin 6 → ZMod 2) : Fin 5 → ZMod 2 :=
  heisBilin u v + heisBilin v u

private lemma heisComm_symm (u v : Fin 6 → ZMod 2) : heisComm u v = heisComm v u :=
  add_comm _ _

private lemma heisComm_self (u : Fin 6 → ZMod 2) : heisComm u u = 0 :=
  pi_zmod2_add_self _

private lemma heisComm_add_left (u₁ u₂ v : Fin 6 → ZMod 2) :
    heisComm (u₁ + u₂) v = heisComm u₁ v + heisComm u₂ v := by
  simp only [heisComm, heisBilin_add_left, heisBilin_add_right]
  abel

private lemma heisComm_add_right (u v₁ v₂ : Fin 6 → ZMod 2) :
    heisComm u (v₁ + v₂) = heisComm u v₁ + heisComm u v₂ := by
  simp only [heisComm, heisBilin_add_left, heisBilin_add_right]
  abel

private lemma heisComm_zero_left (v : Fin 6 → ZMod 2) : heisComm 0 v = 0 := by
  simp [heisComm, heisBilin_zero_left, heisBilin_zero_right]

private lemma heisComm_zero_right (u : Fin 6 → ZMod 2) : heisComm u 0 = 0 := by
  simp [heisComm, heisBilin_zero_left, heisBilin_zero_right]

private lemma heis2_commutator (a b : Heis2) :
    ⁅a, b⁆ = (⟨0, heisComm a.u b.u⟩ : Heis2) := by
  rw [commutatorElement_def]
  apply Heis2.ext'
  · simp only [heis2_mul_u, heis2_inv_u]
    calc
      a.u + b.u + a.u + b.u = (a.u + a.u) + (b.u + b.u) := by abel
      _ = 0 := by rw [pi_zmod2_add_self, pi_zmod2_add_self, add_zero]
  · simp only [heis2_mul_z, heis2_mul_u, heis2_inv_z, heis2_inv_u, heisBilin_add_left, heisComm]
    ext i
    simp only [Pi.add_apply]
    have h2 : ∀ t : ZMod 2, t + t = 0 := zmod2_add_self
    calc
      a.z i + b.z i + heisBilin a.u b.u i + (a.z i + heisBilin a.u a.u i) +
          (heisBilin a.u a.u i + heisBilin b.u a.u i) + (b.z i + heisBilin b.u b.u i) +
          (heisBilin a.u b.u i + heisBilin b.u b.u i + heisBilin a.u b.u i)
        = (a.z i + a.z i) + (b.z i + b.z i) + (heisBilin a.u a.u i + heisBilin a.u a.u i) +
            (heisBilin b.u b.u i + heisBilin b.u b.u i) +
            (heisBilin a.u b.u i + heisBilin a.u b.u i) +
            (heisBilin a.u b.u i + heisBilin b.u a.u i) := by ring
      _ = heisBilin a.u b.u i + heisBilin b.u a.u i := by
          simp only [h2, zero_add]

private lemma heis2_mul_comm_iff (a b : Heis2) : a * b = b * a ↔ heisComm a.u b.u = 0 := by
  constructor
  · intro h
    have hz : a.z + b.z + heisBilin a.u b.u = b.z + a.z + heisBilin b.u a.u :=
      congrArg Heis2.z h
    rw [pi_zmod2_eq_iff] at hz
    have h2 : heisComm a.u b.u =
        (a.z + a.z) + (b.z + b.z) + (heisBilin a.u b.u + heisBilin b.u a.u) := by
      simp only [pi_zmod2_add_self, zero_add, heisComm]
    rw [h2]
    convert hz using 1
    abel
  · intro h
    apply Heis2.ext'
    · exact add_comm a.u b.u
    · rw [heis2_mul_z, heis2_mul_z, pi_zmod2_eq_iff]
      calc
        a.z + b.z + heisBilin a.u b.u + (b.z + a.z + heisBilin b.u a.u)
          = (a.z + a.z) + (b.z + b.z) + heisComm a.u b.u := by rw [heisComm]; abel
        _ = 0 := by rw [pi_zmod2_add_self, pi_zmod2_add_self, h, add_zero, add_zero]

private lemma heis2_rev5_eq_iff (a b c d e : Heis2) :
    a * b * c * d * e = e * d * c * b * a ↔
      heisComm a.u b.u + heisComm a.u c.u + heisComm a.u d.u + heisComm a.u e.u +
      heisComm b.u c.u + heisComm b.u d.u + heisComm b.u e.u +
      heisComm c.u d.u + heisComm c.u e.u + heisComm d.u e.u = 0 := by
  have hu : (a * b * c * d * e).u = (e * d * c * b * a).u := by
    simp only [heis2_mul_u]; abel
  have hsum : (a * b * c * d * e).z + (e * d * c * b * a).z =
      heisComm a.u b.u + heisComm a.u c.u + heisComm a.u d.u + heisComm a.u e.u +
      heisComm b.u c.u + heisComm b.u d.u + heisComm b.u e.u +
      heisComm c.u d.u + heisComm c.u e.u + heisComm d.u e.u := by
    simp only [heis2_mul_z, heis2_mul_u, heisBilin_add_left, heisComm]
    ext i
    simp only [Pi.add_apply]
    have h2 : ∀ t : ZMod 2, t + t = 0 := zmod2_add_self
    calc
      a.z i + b.z i + heisBilin a.u b.u i + c.z i +
          (heisBilin a.u c.u i + heisBilin b.u c.u i) + d.z i +
          (heisBilin a.u d.u i + heisBilin b.u d.u i + heisBilin c.u d.u i) + e.z i +
          (heisBilin a.u e.u i + heisBilin b.u e.u i + heisBilin c.u e.u i +
            heisBilin d.u e.u i) +
        (e.z i + d.z i + heisBilin e.u d.u i + c.z i +
          (heisBilin e.u c.u i + heisBilin d.u c.u i) + b.z i +
          (heisBilin e.u b.u i + heisBilin d.u b.u i + heisBilin c.u b.u i) + a.z i +
          (heisBilin e.u a.u i + heisBilin d.u a.u i + heisBilin c.u a.u i +
            heisBilin b.u a.u i))
        = (a.z i + a.z i) + (b.z i + b.z i) + (c.z i + c.z i) + (d.z i + d.z i) +
            (e.z i + e.z i) +
            ((heisBilin a.u b.u i + heisBilin b.u a.u i) +
             (heisBilin a.u c.u i + heisBilin c.u a.u i) +
             (heisBilin a.u d.u i + heisBilin d.u a.u i) +
             (heisBilin a.u e.u i + heisBilin e.u a.u i) +
             (heisBilin b.u c.u i + heisBilin c.u b.u i) +
             (heisBilin b.u d.u i + heisBilin d.u b.u i) +
             (heisBilin b.u e.u i + heisBilin e.u b.u i) +
             (heisBilin c.u d.u i + heisBilin d.u c.u i) +
             (heisBilin c.u e.u i + heisBilin e.u c.u i) +
             (heisBilin d.u e.u i + heisBilin e.u d.u i)) := by ring
      _ = _ := by simp only [h2, zero_add]
  constructor
  · intro h
    rw [← hsum, ← pi_zmod2_eq_iff]
    exact congrArg Heis2.z h
  · intro h
    apply Heis2.ext' hu
    rw [pi_zmod2_eq_iff, hsum]
    exact h

private def pair3ToFin6 (p : ℕ × ℕ) : Fin 6 :=
  if p = (1, 2) then 0
  else if p = (2, 3) then 1
  else if p = (3, 4) then 2
  else if p = (1, 3) then 3
  else if p = (2, 4) then 4
  else 5

private def heisGen (k : Fin 6) : Heis2 :=
  ⟨Pi.single k 1, 0⟩

private def literalToHeis2 : LiteralDoubleIndexGroup 3 →* Heis2 :=
  literalLift3 (fun p ↦ heisGen (pair3ToFin6 p.1))
    (fun p q h1 h2 ↦ by
      rw [heis2_mul_comm_iff]
      rcases p with ⟨⟨i, j⟩, hp⟩
      rcases q with ⟨⟨k, l⟩, hq⟩
      dsimp only at h1 h2
      have hp' : (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 4) ∨
          (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 4) ∨ (i = 1 ∧ j = 4) := by omega
      have hq' : (k = 1 ∧ l = 2) ∨ (k = 2 ∧ l = 3) ∨ (k = 3 ∧ l = 4) ∨
          (k = 1 ∧ l = 3) ∨ (k = 2 ∧ l = 4) ∨ (k = 1 ∧ l = 4) := by omega
      rcases hp' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      first | omega | (ext t; fin_cases t <;> (dsimp only; decide)))
    (by
      rw [heis2_rev5_eq_iff]
      simp only [heis2_inv_u]
      ext t
      fin_cases t <;> (dsimp only; decide))

private lemma heis2_center_le_map_commutator :
    ∀ w : Fin 5 → ZMod 2, (⟨0, w⟩ : Heis2) ∈
      Subgroup.map literalToHeis2 (commutator (LiteralDoubleIndexGroup 3)) := by
  have hsingle : ∀ j : Fin 5, (⟨0, Pi.single j 1⟩ : Heis2) ∈
      Subgroup.map literalToHeis2 (commutator (LiteralDoubleIndexGroup 3)) := by
    have hmem : ∀ a b : LiteralDoubleIndexGroup 3,
        ⁅literalToHeis2 a, literalToHeis2 b⁆ ∈
          Subgroup.map literalToHeis2 (commutator (LiteralDoubleIndexGroup 3)) := by
      intro a b
      refine ⟨⁅a, b⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b),
        ?_⟩
      exact map_commutatorElement literalToHeis2 a b
    have hof : ∀ {i j : ℕ} (h1 : 1 ≤ i) (h2 : i < j) (h3 : j ≤ 4),
        literalToHeis2 (literalDoubleIndexGen 3 i j) = heisGen (pair3ToFin6 (i, j)) := by
      intro i j h1 h2 h3
      rw [literalDoubleIndexGen_eq_of h1 h2 h3]
      exact literalLift3_of _ _ _ _
    intro j
    fin_cases j
    · have h := hmem (literalDoubleIndexGen 3 1 2) (literalDoubleIndexGen 3 2 3)
      rw [hof (by omega) (by omega) (by omega), hof (by omega) (by omega) (by omega),
        heis2_commutator] at h
      convert h using 1
      apply Heis2.ext'
      · rfl
      · ext t; fin_cases t <;> (dsimp only; decide)
    · have h := hmem (literalDoubleIndexGen 3 2 3) (literalDoubleIndexGen 3 3 4)
      rw [hof (by omega) (by omega) (by omega), hof (by omega) (by omega) (by omega),
        heis2_commutator] at h
      convert h using 1
      apply Heis2.ext'
      · rfl
      · ext t; fin_cases t <;> (dsimp only; decide)
    · have h := hmem (literalDoubleIndexGen 3 1 2) (literalDoubleIndexGen 3 3 4)
      rw [hof (by omega) (by omega) (by omega), hof (by omega) (by omega) (by omega),
        heis2_commutator] at h
      convert h using 1
      apply Heis2.ext'
      · rfl
      · ext t; fin_cases t <;> (dsimp only; decide)
    · have h := hmem (literalDoubleIndexGen 3 1 2) (literalDoubleIndexGen 3 2 4)
      rw [hof (by omega) (by omega) (by omega), hof (by omega) (by omega) (by omega),
        heis2_commutator] at h
      convert h using 1
      apply Heis2.ext'
      · rfl
      · ext t; fin_cases t <;> (dsimp only; decide)
    · have h := hmem (literalDoubleIndexGen 3 3 4) (literalDoubleIndexGen 3 1 3)
      rw [hof (by omega) (by omega) (by omega), hof (by omega) (by omega) (by omega),
        heis2_commutator] at h
      convert h using 1
      apply Heis2.ext'
      · rfl
      · ext t; fin_cases t <;> (dsimp only; decide)
  intro w
  let S := Subgroup.map literalToHeis2 (commutator (LiteralDoubleIndexGroup 3))
  have hadd : ∀ w₁ w₂ : Fin 5 → ZMod 2,
      (⟨0, w₁⟩ : Heis2) ∈ S → (⟨0, w₂⟩ : Heis2) ∈ S → (⟨0, w₁ + w₂⟩ : Heis2) ∈ S := by
    intro w₁ w₂ h1 h2
    have hmul := S.mul_mem h1 h2
    convert hmul using 1
    apply Heis2.ext'
    · simp [heis2_mul_u]
    · simp [heis2_mul_z, heisBilin_zero_left]
  have hterm : ∀ j : Fin 5, (⟨0, Pi.single j (w j)⟩ : Heis2) ∈ S := by
    intro j
    have hcases : w j = 0 ∨ w j = 1 := by
      generalize w j = v
      fin_cases v
      · left; rfl
      · right; rfl
    rcases hcases with h0 | h1
    · rw [h0, Pi.single_zero]
      exact S.one_mem
    · rw [h1]
      exact hsingle j
  have hdecomp : w = Pi.single (0 : Fin 5) (w 0) + Pi.single (1 : Fin 5) (w 1) +
      Pi.single (2 : Fin 5) (w 2) + Pi.single (3 : Fin 5) (w 3) +
      Pi.single (4 : Fin 5) (w 4) := by
    ext i
    fin_cases i <;> simp
  rw [hdecomp]
  exact hadd _ _ (hadd _ _ (hadd _ _ (hadd _ _ (hterm 0) (hterm 1)) (hterm 2)) (hterm 3))
    (hterm 4)

section CardBound

private lemma card_map_commutator_newPres3_le (f : NewPresGroup 3 →* Heis2)
    [Fintype (Subgroup.map f (commutator (NewPresGroup 3)))] :
    Fintype.card (Subgroup.map f (commutator (NewPresGroup 3))) ≤ 16 := by
  classical
  let g0 : ConnSubgraph 3 := ⟨1, 1, by omega, by omega, by omega⟩
  let g1 : ConnSubgraph 3 := ⟨2, 2, by omega, by omega, by omega⟩
  let g2 : ConnSubgraph 3 := ⟨3, 3, by omega, by omega, by omega⟩
  let g3 : ConnSubgraph 3 := ⟨1, 2, by omega, by omega, by omega⟩
  let g4 : ConnSubgraph 3 := ⟨2, 3, by omega, by omega, by omega⟩
  let g5 : ConnSubgraph 3 := ⟨1, 3, by omega, by omega, by omega⟩
  let u : ConnSubgraph 3 → (Fin 6 → ZMod 2) := fun A ↦ (f (PresentedGroup.of A)).u
  let v0 := heisComm (u g0) (u g1)
  let v1 := heisComm (u g1) (u g2)
  let v2 := heisComm (u g0) (u g4)
  let v3 := heisComm (u g2) (u g3)
  let L : (Fin 4 → ZMod 2) →+ (Fin 5 → ZMod 2) :=
    { toFun := fun c ↦
        (fun i ↦ c 0 * v0 i + c 1 * v1 i + c 2 * v2 i + c 3 * v3 i)
      map_zero' := by ext i; simp
      map_add' := fun a b ↦ by ext i; simp only [Pi.add_apply]; ring }
  have hcomm_of : ∀ A B : ConnSubgraph 3,
      (2 ≤ intervalDist A B ∨ A.Sub B ∨ B.Sub A) → heisComm (u A) (u B) = 0 := by
    intro A B h
    have hmul : f (PresentedGroup.of A) * f (PresentedGroup.of B) =
        f (PresentedGroup.of B) * f (PresentedGroup.of A) := by
      rw [← map_mul, ← map_mul, newPres_comm_of_far_or_sub h]
    exact (heis2_mul_comm_iff _ _).mp hmul
  have hc02 : heisComm (u g0) (u g2) = 0 :=
    hcomm_of g0 g2 (Or.inl (by rw [two_le_intervalDist_iff]; left; dsimp [g0, g2]; omega))
  have hc03 : heisComm (u g0) (u g3) = 0 :=
    hcomm_of g0 g3 (Or.inr (Or.inl (by rw [ConnSubgraph.sub_def]; dsimp [g0, g3]; omega)))
  have hc05 : heisComm (u g0) (u g5) = 0 :=
    hcomm_of g0 g5 (Or.inr (Or.inl (by rw [ConnSubgraph.sub_def]; dsimp [g0, g5]; omega)))
  have hc13 : heisComm (u g1) (u g3) = 0 :=
    hcomm_of g1 g3 (Or.inr (Or.inl (by rw [ConnSubgraph.sub_def]; dsimp [g1, g3]; omega)))
  have hc14 : heisComm (u g1) (u g4) = 0 :=
    hcomm_of g1 g4 (Or.inr (Or.inl (by rw [ConnSubgraph.sub_def]; dsimp [g1, g4]; omega)))
  have hc15 : heisComm (u g1) (u g5) = 0 :=
    hcomm_of g1 g5 (Or.inr (Or.inl (by rw [ConnSubgraph.sub_def]; dsimp [g1, g5]; omega)))
  have hc24 : heisComm (u g2) (u g4) = 0 :=
    hcomm_of g2 g4 (Or.inr (Or.inl (by rw [ConnSubgraph.sub_def]; dsimp [g2, g4]; omega)))
  have hc25 : heisComm (u g2) (u g5) = 0 :=
    hcomm_of g2 g5 (Or.inr (Or.inl (by rw [ConnSubgraph.sub_def]; dsimp [g2, g5]; omega)))
  have hc35 : heisComm (u g3) (u g5) = 0 :=
    hcomm_of g3 g5 (Or.inr (Or.inl (by rw [ConnSubgraph.sub_def]; dsimp [g3, g5]; omega)))
  have hc45 : heisComm (u g4) (u g5) = 0 :=
    hcomm_of g4 g5 (Or.inr (Or.inl (by rw [ConnSubgraph.sub_def]; dsimp [g4, g5]; omega)))
  have hc34 : heisComm (u g3) (u g4) = v0 + v1 + v2 + v3 := by
    have hcomp : g0.Compatible g1 g2 := by
      rw [ConnSubgraph.compatible_def]; left; dsimp [g0, g1, g2]; omega
    have hbox := congrArg f (newPres_box hcomp)
    have hs1 : g0.span g1 = g3 := by ext <;> simp [g0, g1, g3]
    have hs2 : g1.span g2 = g4 := by ext <;> simp [g1, g2, g4]
    have hs3 : g2.span g1 = g4 := by ext <;> simp [g1, g2, g4]
    have hs4 : g1.span g0 = g3 := by ext <;> simp [g0, g1, g3]
    rw [hs1, hs2, hs3, hs4] at hbox
    simp only [map_mul, map_inv] at hbox
    have hsum := (heis2_rev5_eq_iff _ _ _ _ _).mp hbox
    simp only [heis2_inv_u] at hsum
    change heisComm (u g3) (u g0) + heisComm (u g3) (u g1) + heisComm (u g3) (u g2) +
        heisComm (u g3) (u g4) + heisComm (u g0) (u g1) + heisComm (u g0) (u g2) +
        heisComm (u g0) (u g4) + heisComm (u g1) (u g2) + heisComm (u g1) (u g4) +
        heisComm (u g2) (u g4) = 0 at hsum
    rw [heisComm_symm (u g3) (u g0), hc03, heisComm_symm (u g3) (u g1), hc13,
      heisComm_symm (u g3) (u g2), hc02, hc14, hc24] at hsum
    rw [pi_zmod2_eq_iff]
    convert hsum using 1
    dsimp only [v0, v1, v2, v3]
    abel
  have hmem_v0 : v0 ∈ L.range := ⟨Pi.single 0 1, by ext i; simp [L]⟩
  have hmem_v1 : v1 ∈ L.range := ⟨Pi.single 1 1, by ext i; simp [L]⟩
  have hmem_v2 : v2 ∈ L.range := ⟨Pi.single 2 1, by ext i; simp [L]⟩
  have hmem_v3 : v3 ∈ L.range := ⟨Pi.single 3 1, by ext i; simp [L]⟩
  have hgen_cases : ∀ A : ConnSubgraph 3,
      A = g0 ∨ A = g1 ∨ A = g2 ∨ A = g3 ∨ A = g4 ∨ A = g5 := by
    rintro ⟨lo, hi, h1, h2, h3⟩
    have hcases : (lo = 1 ∧ hi = 1) ∨ (lo = 2 ∧ hi = 2) ∨ (lo = 3 ∧ hi = 3) ∨
        (lo = 1 ∧ hi = 2) ∨ (lo = 2 ∧ hi = 3) ∨ (lo = 1 ∧ hi = 3) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [g0, g1, g2, g3, g4, g5]
  have hgen_pair : ∀ A B : ConnSubgraph 3, heisComm (u A) (u B) ∈ L.range := by
    intro A B
    rcases hgen_cases A with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hgen_cases B with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [heisComm_self]; exact L.range.zero_mem
    · exact hmem_v0
    · rw [hc02]; exact L.range.zero_mem
    · rw [hc03]; exact L.range.zero_mem
    · exact hmem_v2
    · rw [hc05]; exact L.range.zero_mem
    · rw [heisComm_symm]; exact hmem_v0
    · rw [heisComm_self]; exact L.range.zero_mem
    · exact hmem_v1
    · rw [hc13]; exact L.range.zero_mem
    · rw [hc14]; exact L.range.zero_mem
    · rw [hc15]; exact L.range.zero_mem
    · rw [heisComm_symm, hc02]; exact L.range.zero_mem
    · rw [heisComm_symm]; exact hmem_v1
    · rw [heisComm_self]; exact L.range.zero_mem
    · exact hmem_v3
    · rw [hc24]; exact L.range.zero_mem
    · rw [hc25]; exact L.range.zero_mem
    · rw [heisComm_symm, hc03]; exact L.range.zero_mem
    · rw [heisComm_symm, hc13]; exact L.range.zero_mem
    · rw [heisComm_symm]; exact hmem_v3
    · rw [heisComm_self]; exact L.range.zero_mem
    · rw [hc34]
      exact L.range.add_mem (L.range.add_mem (L.range.add_mem hmem_v0 hmem_v1) hmem_v2) hmem_v3
    · rw [hc35]; exact L.range.zero_mem
    · rw [heisComm_symm]; exact hmem_v2
    · rw [heisComm_symm, hc14]; exact L.range.zero_mem
    · rw [heisComm_symm, hc24]; exact L.range.zero_mem
    · rw [heisComm_symm, hc34]
      exact L.range.add_mem (L.range.add_mem (L.range.add_mem hmem_v0 hmem_v1) hmem_v2) hmem_v3
    · rw [heisComm_self]; exact L.range.zero_mem
    · rw [hc45]; exact L.range.zero_mem
    · rw [heisComm_symm, hc05]; exact L.range.zero_mem
    · rw [heisComm_symm, hc15]; exact L.range.zero_mem
    · rw [heisComm_symm, hc25]; exact L.range.zero_mem
    · rw [heisComm_symm, hc35]; exact L.range.zero_mem
    · rw [heisComm_symm, hc45]; exact L.range.zero_mem
    · rw [heisComm_self]; exact L.range.zero_mem
  have hgen_right : ∀ (A : ConnSubgraph 3) (y : NewPresGroup 3),
      heisComm (u A) (f y).u ∈ L.range := by
    intro A y
    induction y using NewPresGroup.induction_on with
    | h_gen B => exact hgen_pair A B
    | h_one => rw [map_one, heis2_one_u, heisComm_zero_right]; exact L.range.zero_mem
    | h_mul a b ha hb =>
      rw [map_mul, heis2_mul_u, heisComm_add_right]
      exact L.range.add_mem ha hb
    | h_inv a ha =>
      rw [map_inv, heis2_inv_u]
      exact ha
  have hall : ∀ x y : NewPresGroup 3, heisComm (f x).u (f y).u ∈ L.range := by
    intro x y
    induction x using NewPresGroup.induction_on with
    | h_gen A => exact hgen_right A y
    | h_one => rw [map_one, heis2_one_u, heisComm_zero_left]; exact L.range.zero_mem
    | h_mul a b ha hb =>
      rw [map_mul, heis2_mul_u, heisComm_add_left]
      exact L.range.add_mem ha hb
    | h_inv a ha =>
      rw [map_inv, heis2_inv_u]
      exact ha
  let K : Subgroup Heis2 :=
    { carrier := { x | x.u = 0 ∧ x.z ∈ L.range }
      one_mem' := ⟨rfl, L.range.zero_mem⟩
      mul_mem' := fun {a b} ha hb ↦ by
        refine ⟨by rw [heis2_mul_u, ha.1, hb.1, zero_add], ?_⟩
        rw [heis2_mul_z, ha.1, heisBilin_zero_left, add_zero]
        exact L.range.add_mem ha.2 hb.2
      inv_mem' := fun {a} ha ↦ by
        refine ⟨by rw [heis2_inv_u, ha.1], ?_⟩
        rw [heis2_inv_z, ha.1, heisBilin_zero_left, add_zero]
        exact ha.2 }
  have hle : Subgroup.map f (commutator (NewPresGroup 3)) ≤ K := by
    rw [Subgroup.map_le_iff_le_comap, commutator_eq_closure, Subgroup.closure_le]
    rintro _ ⟨x, y, rfl⟩
    change f ⁅x, y⁆ ∈ K
    rw [map_commutatorElement, heis2_commutator]
    exact ⟨rfl, hall x y⟩
  have hcard_le : Fintype.card (Subgroup.map f (commutator (NewPresGroup 3))) ≤
      Fintype.card K := by
    have hinj : Function.Injective (fun x : Subgroup.map f (commutator (NewPresGroup 3)) ↦
        (⟨x.1, hle x.2⟩ : K)) := by
      intro x y hxy
      exact Subtype.ext (congrArg (Subtype.val : K → Heis2) hxy)
    exact Fintype.card_le_of_injective _ hinj
  have hcard_K : Fintype.card K ≤ 16 := by
    let ψ : (Fin 4 → ZMod 2) → K := fun c ↦ ⟨⟨0, L c⟩, ⟨rfl, c, rfl⟩⟩
    have hsurj : Function.Surjective ψ := by
      rintro ⟨⟨u', z'⟩, hu', ⟨c, hc⟩⟩
      dsimp only at hu' hc
      exact ⟨c, Subtype.ext (Heis2.ext' hu'.symm hc)⟩
    have hle16 := Fintype.card_le_of_surjective ψ hsurj
    have hc4 : Fintype.card (Fin 4 → ZMod 2) = 16 := by simp
    omega
  exact hcard_le.trans hcard_K

/-- Abstract non-isomorphism: `LiteralDoubleIndexGroup 3` is not isomorphic to `pureSubgroup 4`
under any group isomorphism. -/
theorem literalDoubleIndexGroup_three_not_iso :
    IsEmpty (LiteralDoubleIndexGroup 3 ≃* pureSubgroup 4) := by
  refine ⟨fun e ↦ ?_⟩
  classical
  let e' : LiteralDoubleIndexGroup 3 ≃* NewPresGroup 3 := e.trans (newPresEquiv 3).symm
  let f : NewPresGroup 3 →* Heis2 := literalToHeis2.comp e'.symm.toMonoidHom
  have hmap_comm : Subgroup.map e'.symm.toMonoidHom (commutator (NewPresGroup 3)) =
      commutator (LiteralDoubleIndexGroup 3) := by
    apply le_antisymm
    · rw [Subgroup.map_le_iff_le_comap, commutator_eq_closure, Subgroup.closure_le]
      rintro _ ⟨x, y, rfl⟩
      change e'.symm ⁅x, y⁆ ∈ commutator (LiteralDoubleIndexGroup 3)
      rw [map_commutatorElement]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    · rw [commutator_eq_closure, Subgroup.closure_le]
      rintro _ ⟨x, y, rfl⟩
      refine ⟨⁅e' x, e' y⁆,
        Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _), ?_⟩
      simp [commutatorElement_def]
  have hsub_eq : Subgroup.map f (commutator (NewPresGroup 3)) =
      Subgroup.map literalToHeis2 (commutator (LiteralDoubleIndexGroup 3)) := by
    rw [← Subgroup.map_map, hmap_comm]
  have hlow : 32 ≤ Fintype.card (Subgroup.map literalToHeis2
      (commutator (LiteralDoubleIndexGroup 3))) := by
    let ι : (Fin 5 → ZMod 2) →
        Subgroup.map literalToHeis2 (commutator (LiteralDoubleIndexGroup 3)) :=
      fun w ↦ ⟨⟨0, w⟩, heis2_center_le_map_commutator w⟩
    have hinj : Function.Injective ι := by
      intro w₁ w₂ hw
      exact congrArg (fun x ↦ x.1.z) hw
    have hle := Fintype.card_le_of_injective ι hinj
    have hc5 : Fintype.card (Fin 5 → ZMod 2) = 32 := by simp
    omega
  have hhigh : Fintype.card (Subgroup.map literalToHeis2
      (commutator (LiteralDoubleIndexGroup 3))) ≤ 16 := by
    rw [← hsub_eq]
    exact card_map_commutator_newPres3_le f
  omega

end CardBound

end

end LiteralDoubleIndexDisproof

end Papers.arxiv_2208_02120
