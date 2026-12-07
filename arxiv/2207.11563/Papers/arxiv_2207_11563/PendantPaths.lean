/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sona Pavlikova, Daniel Sevcovic, "On the
   Moore-Penrose pseudo-inversion of block symmetric matrices and its application in the graph
   theory", arXiv:2207.11563 (v2), https://arxiv.org/abs/2207.11563. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_11563.BorderedMatrices

/-!
# Pendant-Path Graphs, Corona Self-Invertibility, and Odd/Even Path Signability

This module formalizes the pendant-path graph constructions, the corona self-invertibility
corollary, and the odd/even pendant-path invertibility theorem from Section 3 of
`arXiv:2207.11563v2` (`paper-bw.tex`, `ll. 915–1066`). All
declarations are exported in `namespace Papers.«arxiv-2207.11563».Graph`.

## Main declarations

* `attachPendantPaths`: the graph `G_B^{1,l}` obtained by attaching a pendant path of length `l`
  to every vertex of `G`, together with `_def`, `@[simp, grind =]` adjacency evaluation lemmas,
  the scoped decidability instance `instDecidableRelAttachPendantPathsAdj`, and the canonical
  isomorphisms `attachPendantPathsZeroIso` (`l = 0`) and `attachPendantPathsOneIso` (`l = 1`).
* Odd pendant-path inverse (`l = 2k + 1`): `pendantPathInvOdd`,
  `adjMatrix_attachPendantPaths_odd_mul_pendantPathInvOdd`,
  `isNegIntegrallyInvertible_attachPendantPaths_odd`,
  `isPosIntegrallyInvertible_attachPendantPaths_odd_of_exists_sign`, and
  `isPosIntegrallyInvertible_attachPendantPaths_odd_of_isBipartite`.
* Corona corollary (`G^{1,1} = G.attachPendants (fun _ ↦ 1)`):
  `isNegIntegrallyInvertible_attachPendants_one`,
  `isPosIntegrallyInvertible_attachPendants_one_of_isBipartite`,
  `isAdjMatrix_negInverseMatrix_attachPendants_one`,
  `toGraphNegInverseMatrixAttachPendantsOneIso`,
  `isAdjMatrix_posInverseMatrix_attachPendants_one_of_sign`,
  `toGraphPosInverseMatrixAttachPendantsOneIsoOfSign`, and
  `exists_isAdjMatrix_posInverseMatrix_attachPendants_one_of_isBipartite`.
* Even pendant-path inverse (`l = 2k`): `pendantPathInvEven`, `pendantPathInvEvenInt`,
  `adjMatrix_attachPendantPaths_even_mul_pendantPathInvEven`,
  `adjMatrix_attachPendantPaths_even_mul_pendantPathInvEvenInt`,
  `isUnit_adjMatrix_attachPendantPaths_even_iff`,
  `isIntegrallyInvertible_attachPendantPaths_even_iff`,
  `isPosPseudoInvertible_attachPendantPaths_even_iff`,
  `isNegPseudoInvertible_attachPendantPaths_even_iff`,
  `isPosIntegrallyInvertible_attachPendantPaths_even_iff`, and
  `isNegIntegrallyInvertible_attachPendantPaths_even_iff`.
* `graphpendantpathes`: combined odd/even pendant-path invertibility and signability theorem.

## Source correspondence

Corresponds to `arXiv:2207.11563v2` (`paper-bw.tex`), with all
declarations in `Papers.«arxiv-2207.11563».Graph`:
* Corona self-invertibility corollary (`ll. 915–919`).
* Proposition `\label{graphpendantpathes}` (`ll. 955–1066`).
-/

public section

namespace Papers.arxiv_2207_11563.Graph

open SimpleGraph
open scoped Kronecker Matrix Papers.arxiv_2207_11563 Papers.arxiv_2207_11563.Graph

/-! ### 1. Pendant-Path Graph `G_B^{1,l}` and Boundary Isomorphisms -/

section PendantPathDefs

/-- Simple graph `G_B^{1,l}` obtained by attaching a pendant path of length `l` to each `v : V`. -/
@[expose]
def attachPendantPaths {V : Type*} (G : SimpleGraph V) (l : ℕ) :
    SimpleGraph ((Fin l × V) ⊕ V) where
  Adj
    | Sum.inl (i, u), Sum.inl (j, v) => u = v ∧ (pathGraph l).Adj i j
    | Sum.inl (i, u), Sum.inr v => i.val = 0 ∧ u = v
    | Sum.inr u, Sum.inl (j, v) => j.val = 0 ∧ u = v
    | Sum.inr u, Sum.inr v => G.Adj u v
  symm := ⟨by
    rintro (⟨i, u⟩ | u) (⟨j, v⟩ | v) h <;> dsimp only at h ⊢ <;>
      first | exact ⟨h.1.symm, h.2.symm⟩ | exact ⟨h.1, h.2.symm⟩ | exact h.symm⟩
  loopless := ⟨by
    rintro (⟨i, u⟩ | u) h <;> dsimp only at h <;>
      first | exact (pathGraph l).loopless.irrefl i h.2 | exact G.loopless.irrefl u h⟩

/-- Definitional expansion of `(attachPendantPaths G l).Adj`. -/
theorem attachPendantPaths_def {V : Type*} (G : SimpleGraph V) (l : ℕ) :
    (attachPendantPaths G l).Adj = fun x y ↦ match x, y with
      | Sum.inl (i, u), Sum.inl (j, v) => u = v ∧ (pathGraph l).Adj i j
      | Sum.inl (i, u), Sum.inr v => i.val = 0 ∧ u = v
      | Sum.inr u, Sum.inl (j, v) => j.val = 0 ∧ u = v
      | Sum.inr u, Sum.inr v => G.Adj u v := rfl

/-- Adjacency between two pendant-path vertices in `attachPendantPaths G l`. -/
@[simp, grind =]
theorem attachPendantPaths_adj_inl_inl {V : Type*} (G : SimpleGraph V) (l : ℕ)
    (p q : Fin l × V) :
    (attachPendantPaths G l).Adj (Sum.inl p) (Sum.inl q) ↔
      p.2 = q.2 ∧ (pathGraph l).Adj p.1 q.1 := Iff.rfl

/-- Adjacency between a pendant-path vertex and a base vertex in `attachPendantPaths G l`. -/
@[simp, grind =]
theorem attachPendantPaths_adj_inl_inr {V : Type*} (G : SimpleGraph V) (l : ℕ)
    (p : Fin l × V) (v : V) :
    (attachPendantPaths G l).Adj (Sum.inl p) (Sum.inr v) ↔ p.1.val = 0 ∧ p.2 = v := Iff.rfl

/-- Adjacency between a base vertex and a pendant-path vertex in `attachPendantPaths G l`. -/
@[simp, grind =]
theorem attachPendantPaths_adj_inr_inl {V : Type*} (G : SimpleGraph V) (l : ℕ)
    (u : V) (q : Fin l × V) :
    (attachPendantPaths G l).Adj (Sum.inr u) (Sum.inl q) ↔ q.1.val = 0 ∧ u = q.2 := Iff.rfl

/-- Adjacency between two base vertices in `attachPendantPaths G l`. -/
@[simp, grind =]
theorem attachPendantPaths_adj_inr_inr {V : Type*} (G : SimpleGraph V) (l : ℕ)
    (u v : V) : (attachPendantPaths G l).Adj (Sum.inr u) (Sum.inr v) ↔ G.Adj u v := Iff.rfl

/-- Scoped decidability instance for `(attachPendantPaths G l).Adj`. -/
scoped instance instDecidableRelAttachPendantPathsAdj {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (l : ℕ) :
    DecidableRel (attachPendantPaths G l).Adj
  | Sum.inl p, Sum.inl q => inferInstanceAs (Decidable (p.2 = q.2 ∧ (pathGraph l).Adj p.1 q.1))
  | Sum.inl p, Sum.inr v => inferInstanceAs (Decidable (p.1.val = 0 ∧ p.2 = v))
  | Sum.inr u, Sum.inl q => inferInstanceAs (Decidable (q.1.val = 0 ∧ u = q.2))
  | Sum.inr u, Sum.inr v => inferInstanceAs (Decidable (G.Adj u v))

/-- Attaching pendant paths of length `0` yields a graph isomorphic to `G`. -/
@[expose]
def attachPendantPathsZeroIso {V : Type*} (G : SimpleGraph V) :
    attachPendantPaths G 0 ≃g G where
  toFun
    | Sum.inl (i, _) => Fin.elim0 i
    | Sum.inr v => v
  invFun v := Sum.inr v
  left_inv
    | Sum.inl (i, _) => Fin.elim0 i
    | Sum.inr _ => rfl
  right_inv _ := rfl
  map_rel_iff' {x y} := by
    rcases x with ⟨i, _⟩ | _ <;> rcases y with ⟨j, _⟩ | _ <;>
      first | exact Fin.elim0 i | exact Fin.elim0 j | rfl

/-- Evaluation of `attachPendantPathsZeroIso G` on `Sum.inr`. -/
@[simp, grind =]
theorem attachPendantPathsZeroIso_apply_inr {V : Type*} (G : SimpleGraph V) (v : V) :
    attachPendantPathsZeroIso G (Sum.inr v) = v := rfl

/-- Evaluation of `(attachPendantPathsZeroIso G).symm`. -/
@[simp, grind =]
theorem attachPendantPathsZeroIso_symm_apply {V : Type*} (G : SimpleGraph V) (v : V) :
    (attachPendantPathsZeroIso G).symm v = Sum.inr v := rfl

/-- Attaching pendant paths of length `1` is isomorphic to `G.attachPendants (fun _ ↦ 1)`. -/
@[expose]
def attachPendantPathsOneIso {V : Type*} (G : SimpleGraph V) :
    attachPendantPaths G 1 ≃g G.attachPendants (fun _ ↦ 1) where
  toFun
    | Sum.inl (i, u) => Sum.inr ⟨u, i⟩
    | Sum.inr u => Sum.inl u
  invFun
    | Sum.inl u => Sum.inr u
    | Sum.inr ⟨u, i⟩ => Sum.inl (i, u)
  left_inv
    | Sum.inl (_, _) => rfl
    | Sum.inr _ => rfl
  right_inv
    | Sum.inl _ => rfl
    | Sum.inr ⟨_, _⟩ => rfl
  map_rel_iff' {x y} := by
    rcases x with ⟨i, u⟩ | u <;> rcases y with ⟨j, v⟩ | v <;> [
      (rw [Fin.eq_zero i, Fin.eq_zero j]; simp);
      (rw [Fin.eq_zero i]; simp [eq_comm]);
      (rw [Fin.eq_zero j]; simp);
      rfl]

/-- Evaluation of `attachPendantPathsOneIso G` on `Sum.inl`. -/
@[simp, grind =]
theorem attachPendantPathsOneIso_apply_inl {V : Type*} (G : SimpleGraph V) (p : Fin 1 × V) :
    attachPendantPathsOneIso G (Sum.inl p) = Sum.inr ⟨p.2, p.1⟩ := rfl

/-- Evaluation of `attachPendantPathsOneIso G` on `Sum.inr`. -/
@[simp, grind =]
theorem attachPendantPathsOneIso_apply_inr {V : Type*} (G : SimpleGraph V) (u : V) :
    attachPendantPathsOneIso G (Sum.inr u) = Sum.inl u := rfl

/-- Evaluation of `(attachPendantPathsOneIso G).symm` on `Sum.inl`. -/
@[simp, grind =]
theorem attachPendantPathsOneIso_symm_apply_inl {V : Type*} (G : SimpleGraph V) (u : V) :
    (attachPendantPathsOneIso G).symm (Sum.inl u) = Sum.inr u := rfl

/-- Evaluation of `(attachPendantPathsOneIso G).symm` on `Sum.inr`. -/
@[simp, grind =]
theorem attachPendantPathsOneIso_symm_apply_inr {V : Type*} (G : SimpleGraph V)
    (p : Σ _ : V, Fin 1) :
    (attachPendantPathsOneIso G).symm (Sum.inr p) = Sum.inl (p.2, p.1) := rfl

end PendantPathDefs

/-! ### 2. Block-Matrix Multiplication and Sign-Conjugation Helpers -/

section PendantPathHelpers

private lemma neg_one_pow_succ_add {R : Type*} [Ring R] (n : ℕ) :
    (-1 : R) ^ n + (-1 : R) ^ (n + 1) = 0 := by
  rw [pow_succ, mul_neg_one, add_neg_cancel]

private lemma neg_one_pow_two_mul {R : Type*} [Ring R] (n : ℕ) : (-1 : R) ^ (2 * n) = 1 := by
  rw [pow_mul, neg_one_sq, one_pow]

private lemma sign_neg_one_pow_even {R : Type*} [Ring R] {n : ℕ} (h : ∃ t, n = 2 * t) :
    (-1 : R) ^ n = 1 := by
  obtain ⟨t, rfl⟩ := h
  exact neg_one_pow_two_mul t

private lemma sign_neg_one_pow_odd {R : Type*} [Ring R] {n : ℕ} (h : ∃ t, n = 2 * t + 1) :
    (-1 : R) ^ n = -1 := by
  obtain ⟨t, rfl⟩ := h
  rw [pow_succ, neg_one_pow_two_mul, one_mul]

private lemma neg_one_pow_mul3 {R : Type*} [CommRing R] (a b c : ℕ) (x y z w : R) :
    ((-1 : R) ^ a * x) * ((-1 : R) ^ b * y) * ((-1 : R) ^ c * z) * w =
      (-1 : R) ^ (a + b + c) * (x * y * z * w) := by
  simp only [pow_add]
  ring

private lemma adjMatrix_attachPendantPaths_mul_inl {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] (G : SimpleGraph V) [DecidableRel G.Adj] (l : ℕ)
    (N : Matrix ((Fin l × V) ⊕ V) ((Fin l × V) ⊕ V) R) (i : Fin l) (u : V)
    (y : (Fin l × V) ⊕ V) :
    ((attachPendantPaths G l).adjMatrix R * N) (Sum.inl (i, u)) y =
      (if h0 : 0 < i.1 then N (Sum.inl (⟨i.1 - 1, by omega⟩, u)) y else 0) +
        (if hl : i.1 + 1 < l then N (Sum.inl (⟨i.1 + 1, hl⟩, u)) y else 0) +
        (if i.1 = 0 then N (Sum.inr u) y else 0) := by
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type]
  have hR : ∑ v : V, (attachPendantPaths G l).adjMatrix R (Sum.inl (i, u)) (Sum.inr v) *
      N (Sum.inr v) y = if i.1 = 0 then N (Sum.inr u) y else 0 := by
    by_cases hi : i.1 = 0 <;> simp only [hi, ↓reduceIte]
    · rw [Finset.sum_eq_single u] <;> simp +contextual [adjMatrix_apply, hi, ne_comm]
    · exact Finset.sum_eq_zero fun v _ ↦ by simp [adjMatrix_apply, hi]
  have hinner : ∀ j : Fin l, ∑ v : V, (attachPendantPaths G l).adjMatrix R (Sum.inl (i, u))
      (Sum.inl (j, v)) * N (Sum.inl (j, v)) y =
      if (pathGraph l).Adj i j then N (Sum.inl (j, u)) y else 0 := fun j ↦ by
    rw [Finset.sum_eq_single u] <;> [
      (by_cases hadj : (pathGraph l).Adj i j <;> simp [adjMatrix_apply, hadj]);
      (intro v _ hvu; simp [adjMatrix_apply, Ne.symm hvu]);
      (intro h; exact False.elim (h (Finset.mem_univ _)))]
  simp_rw [hinner, pathGraph_adj, show ∀ j : Fin l, (if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then
      N (Sum.inl (j, u)) y else 0) = (if j.1 + 1 = i.1 then N (Sum.inl (j, u)) y else 0) +
      (if i.1 + 1 = j.1 then N (Sum.inl (j, u)) y else 0) from fun j ↦ by
    split_ifs <;> first | omega | simp, Finset.sum_add_distrib, hR]
  congr 1; congr 1
  · by_cases h0 : 0 < i.1 <;> simp only [h0, ↓reduceDIte]
    · rw [Finset.sum_eq_single ⟨i.1 - 1, by omega⟩] <;> [simp [Nat.sub_add_cancel h0];
        (intro j _ hj; simp [show j.1 + 1 ≠ i.1 from fun h ↦ hj (Fin.ext (by simp; omega))]);
        (intro h; exact False.elim (h (Finset.mem_univ _)))]
    · exact Finset.sum_eq_zero fun j _ ↦ by simp [show j.1 + 1 ≠ i.1 by omega]
  · by_cases hl : i.1 + 1 < l <;> simp only [hl, ↓reduceDIte]
    · rw [Finset.sum_eq_single ⟨i.1 + 1, hl⟩] <;> [simp;
        (intro j _ hj; simp [show i.1 + 1 ≠ j.1 from fun h ↦ hj (Fin.ext h.symm)]);
        (intro h; exact False.elim (h (Finset.mem_univ _)))]
    · exact Finset.sum_eq_zero fun j _ ↦ by simp [show i.1 + 1 ≠ j.1 from fun h ↦ hl (h ▸ j.isLt)]

private lemma adjMatrix_attachPendantPaths_mul_inr {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] (G : SimpleGraph V) [DecidableRel G.Adj] {l : ℕ} (hl : 0 < l)
    (N : Matrix ((Fin l × V) ⊕ V) ((Fin l × V) ⊕ V) R) (u : V) (y : (Fin l × V) ⊕ V) :
    ((attachPendantPaths G l).adjMatrix R * N) (Sum.inr u) y =
      N (Sum.inl (⟨0, hl⟩, u)) y + ∑ w : V, G.adjMatrix R u w * N (Sum.inr w) y := by
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type]
  congr 1
  rw [Finset.sum_eq_single ⟨0, hl⟩] <;> [
    (rw [Finset.sum_eq_single u] <;> simp +contextual [adjMatrix_apply, ne_comm]);
    (exact fun j _ hj ↦ Finset.sum_eq_zero fun w _ ↦ by
      simp [adjMatrix_apply, show j.1 ≠ 0 from fun h ↦ hj (Fin.ext h)]);
    (exact fun h ↦ False.elim (h (Finset.mem_univ _)))]

private def pendantPathBlock {V R : Type*} [DecidableEq V] [CommRing R]
    (B : Matrix V V R) (i j : ℕ) : Matrix V V R :=
  if i % 2 = 0 then
    if j % 2 = 0 then (-1 : R) ^ (i / 2 + j / 2 + 1) • B
    else if j < i then (-1 : R) ^ (i / 2 + j / 2 + 1) • (1 : Matrix V V R) else 0
  else if j % 2 = 0 then
    if i < j then (-1 : R) ^ (i / 2 + j / 2 + 1) • (1 : Matrix V V R) else 0
  else 0

private def pendantPathCol {V R : Type*} [CommRing R]
    (C : Matrix V V R) (i : ℕ) : Matrix V V R :=
  if i % 2 = 0 then (-1 : R) ^ (i / 2) • C else 0

private lemma block_sum {V R : Type*} [DecidableEq V] [CommRing R] (B : Matrix V V R)
    {i j : ℕ} (hi0 : 0 < i) :
    pendantPathBlock B (i - 1) j + pendantPathBlock B (i + 1) j =
      if i = j then (1 : Matrix V V R) else 0 := by
  by_cases hiE : i % 2 = 0 <;> by_cases hjE : j % 2 = 0
  · simp only [pendantPathBlock, show (i - 1) % 2 = 1 by omega, show (i + 1) % 2 = 1 by omega,
      hjE, ↓reduceIte, Nat.one_ne_zero]
    rcases lt_trichotomy j i with hlt | rfl | hgt
    · simp [show ¬ (i - 1 < j) by omega, show ¬ (i + 1 < j) by omega, show i ≠ j by omega]
    · simp only [show j - 1 < j by omega, show ¬ (j + 1 < j) by omega, ↓reduceIte, add_zero]
      rw [show (j - 1) / 2 + j / 2 + 1 = 2 * (j / 2) by omega, neg_one_pow_two_mul, one_smul]
    · simp only [show i - 1 < j by omega, show i + 1 < j by omega, ↓reduceIte,
        show i ≠ j by omega, ← add_smul, show (i - 1) / 2 + j / 2 + 1 = i / 2 + j / 2 by omega,
        show (i + 1) / 2 + j / 2 + 1 = (i / 2 + j / 2) + 1 by omega, neg_one_pow_succ_add,
        zero_smul]
  · simp [pendantPathBlock, show (i - 1) % 2 = 1 by omega, show (i + 1) % 2 = 1 by omega, hjE,
      show i ≠ j by omega]
  · simp only [pendantPathBlock, show (i - 1) % 2 = 0 by omega, show (i + 1) % 2 = 0 by omega,
      hjE, ↓reduceIte, show i ≠ j by omega, ← add_smul, show (i - 1) / 2 + j / 2 + 1 =
        i / 2 + j / 2 + 1 by omega, show (i + 1) / 2 + j / 2 + 1 = (i / 2 + j / 2 + 1) + 1 by
        omega, neg_one_pow_succ_add, zero_smul]
  · simp only [pendantPathBlock, show (i - 1) % 2 = 0 by omega, show (i + 1) % 2 = 0 by omega,
      hjE, ↓reduceIte]
    rcases lt_trichotomy j i with hlt | rfl | hgt
    · simp only [show j < i - 1 by omega, show j < i + 1 by omega, ↓reduceIte,
        show i ≠ j by omega, ← add_smul, show (i - 1) / 2 + j / 2 + 1 = i / 2 + j / 2 + 1 by omega,
        show (i + 1) / 2 + j / 2 + 1 = (i / 2 + j / 2 + 1) + 1 by omega, neg_one_pow_succ_add,
        zero_smul]
    · simp only [show ¬ (j < j - 1) by omega, show j < j + 1 by omega, ↓reduceIte, zero_add]
      rw [show (j + 1) / 2 + j / 2 + 1 = 2 * (j / 2 + 1) by omega, neg_one_pow_two_mul, one_smul]
    · simp [show ¬ (j < i - 1) by omega, show ¬ (j < i + 1) by omega, show i ≠ j by omega]

private lemma diag_conj_nonpos_gen {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    [LinearOrder R] [IsStrictOrderedRing R] (B Col D : Matrix V V R) (p l off : ℕ) (sInr sg : R)
    (s₀ : V → R) (hs₀ : ∀ v, s₀ v = 1 ∨ s₀ v = -1) (_hp : p = 0 ∨ p = 1) (_hoff : off = 0 ∨ off = 1)
    (hsg : (p = 0 ∧ off = 0 ∧ sInr = -1 ∧ sg = 1) ∨ (p = 0 ∧ off = 1 ∧ sInr = 1 ∧ sg = -1) ∨
      (p = 1 ∧ off = 0 ∧ sInr = -1 ∧ sg = -1) ∨ (p = 1 ∧ off = 1 ∧ sInr = 1 ∧ sg = 1))
    (hB : ∀ u v, (s₀ u * B u v * s₀ v) * sg ≥ 0)
    (hCol : ∀ u v, (s₀ u * Col u v * s₀ v) * (if p = 0 ∧ off = 0 then -1 else sg) ≤ 0)
    (hD : ∀ u v, (s₀ u * D u v * s₀ v) * sg ≤ 0) :
    let N : Matrix ((Fin l × V) ⊕ V) ((Fin l × V) ⊕ V) R := Matrix.fromBlocks
      (Matrix.of fun a b ↦ pendantPathBlock B (a.1.1 + p) (b.1.1 + p) a.2 b.2)
      (Matrix.of fun a v ↦ pendantPathCol Col (a.1.1 + p) a.2 v)
      (Matrix.of fun u b ↦ pendantPathCol Col (b.1.1 + p) u b.2) D
    let s : (Fin l × V) ⊕ V → R :=
      Sum.elim (fun a ↦ (-1 : R) ^ ((a.1.1 + off) / 2) * s₀ a.2) (fun u ↦ sInr * s₀ u)
    ∀ x y, (Matrix.diagonal s * N * Matrix.diagonal s) x y * sg ≤ 0 := by
  intro N s x y
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hs1 : ∀ u v : V, 0 ≤ s₀ u * (1 : Matrix V V R) u v * s₀ v := fun u v ↦ by
    by_cases huv : u = v <;> [subst huv; skip] <;>
      [rcases hs₀ u with h | h <;> simp [h]; simp [huv]]
  have h1d : ∀ i j u v, (i + p) % 2 = 0 → (j + p) % 2 ≠ 0 →
      ((-1 : R) ^ ((i + off) / 2) * s₀ u) * ((-1 : R) ^ ((i + p) / 2 + (j + p) / 2 + 1) *
        (1 : Matrix V V R) u v) * ((-1 : R) ^ ((j + off) / 2) * s₀ v) * sg ≤ 0 := by
    intro i j u v hi hj
    have hp1 : (-1 : R) ^ ((i + off) / 2 + ((i + p) / 2 + (j + p) / 2 + 1) + (j + off) / 2) *
        sg = -1 := by
      rcases hsg with ⟨rfl, rfl, _, rfl⟩ | ⟨rfl, rfl, _, rfl⟩ |
          ⟨rfl, rfl, _, rfl⟩ | ⟨rfl, rfl, _, rfl⟩ <;>
        [rw [sign_neg_one_pow_odd ⟨i / 2 + j / 2, by omega⟩, mul_one];
         rw [sign_neg_one_pow_even ⟨i / 2 + j / 2 + 1, by omega⟩, one_mul];
         rw [sign_neg_one_pow_even ⟨i / 2 + j / 2 + 1, by omega⟩, one_mul];
         rw [sign_neg_one_pow_odd ⟨i / 2 + j / 2 + 1, by omega⟩, mul_one]]
    rw [neg_one_pow_mul3, show (-1 : R) ^ ((i + off) / 2 + ((i + p) / 2 + (j + p) / 2 + 1) +
        (j + off) / 2) * (s₀ u * (1 : Matrix V V R) u v * s₀ v * sg) = ((-1 : R) ^ ((i + off) / 2
          + ((i + p) / 2 + (j + p) / 2 + 1) + (j + off) / 2) * sg) *
          (s₀ u * (1 : Matrix V V R) u v * s₀ v) by ring, hp1]
    linarith [hs1 u v]
  have hcol : ∀ m u v, (m + p) % 2 = 0 → ((-1 : R) ^ ((m + off) / 2) * s₀ u) *
      ((-1 : R) ^ ((m + p) / 2) * Col u v) * (sInr * s₀ v) * sg ≤ 0 := fun m u v hm ↦ by
    have hpc : (-1 : R) ^ ((m + off) / 2 + (m + p) / 2) * sInr * sg =
        if p = 0 ∧ off = 0 then (-1 : R) else sg := by
      rcases hsg with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl, rfl⟩ <;> [rw [sign_neg_one_pow_even ⟨m / 2, by omega⟩];
        rw [sign_neg_one_pow_even ⟨m / 2, by omega⟩]; rw [sign_neg_one_pow_odd ⟨m / 2, by omega⟩];
        rw [sign_neg_one_pow_even ⟨(m + 1) / 2, by omega⟩]] <;> norm_num
    rw [show ((-1 : R) ^ ((m + off) / 2) * s₀ u) * ((-1 : R) ^ ((m + p) / 2) * Col u v) *
        (sInr * s₀ v) * sg = (s₀ u * Col u v * s₀ v) * ((-1 : R) ^ ((m + off) / 2 + (m + p) / 2) *
          sInr * sg) by simp only [pow_add]; ring, hpc]
    exact hCol u v
  rcases x with ⟨i, u⟩ | u <;> rcases y with ⟨j, v⟩ | v
  · simp only [N, s, Sum.elim_inl, Matrix.fromBlocks_apply₁₁, Matrix.of_apply, pendantPathBlock]
    by_cases hi : (i.1 + p) % 2 = 0 <;> by_cases hj : (j.1 + p) % 2 = 0
    · simp only [hi, hj, ↓reduceIte, Matrix.smul_apply, smul_eq_mul]
      have hpb : (-1 : R) ^ ((i.1 + off) / 2 + ((i.1 + p) / 2 + (j.1 + p) / 2 + 1) +
          (j.1 + off) / 2) = -1 := sign_neg_one_pow_odd (by
        rcases hsg with ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _⟩ |
            ⟨rfl, rfl, _, _⟩ <;> first | exact ⟨i.1 / 2 + j.1 / 2, by omega⟩ |
            exact ⟨(i.1 + 1) / 2 + (j.1 + 1) / 2 - 1, by omega⟩ |
            exact ⟨(i.1 + 1) / 2 + (j.1 + 1) / 2, by omega⟩)
      rw [neg_one_pow_mul3, hpb]
      linarith [hB u v]
    · simp only [hi, hj, ↓reduceIte]
      split_ifs <;> [exact h1d i.1 j.1 u v hi hj; simp]
    · simp only [hi, hj, ↓reduceIte]
      split_ifs <;> [skip; simp]
      simp only [Matrix.smul_apply, smul_eq_mul]
      rw [show (1 : Matrix V V R) u v = (1 : Matrix V V R) v u by simp [Matrix.one_apply, eq_comm],
        show ((-1 : R) ^ ((i.1 + off) / 2) * s₀ u) * ((-1 : R) ^ ((i.1 + p) / 2 + (j.1 + p) / 2
            + 1) * (1 : Matrix V V R) v u) * ((-1 : R) ^ ((j.1 + off) / 2) * s₀ v) * sg =
          ((-1 : R) ^ ((j.1 + off) / 2) * s₀ v) * ((-1 : R) ^ ((j.1 + p) / 2 + (i.1 + p) / 2 + 1) *
            (1 : Matrix V V R) v u) * ((-1 : R) ^ ((i.1 + off) / 2) * s₀ u) * sg by
          rw [add_comm ((i.1 + p) / 2) ((j.1 + p) / 2)]; ring]
      exact h1d j.1 i.1 v u hj hi
    · simp [hi, hj]
  · simp only [N, s, Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₁₂, Matrix.of_apply,
      pendantPathCol]
    by_cases hi : (i.1 + p) % 2 = 0 <;>
      [(simp only [hi, ↓reduceIte, Matrix.smul_apply, smul_eq_mul]; exact hcol i.1 u v hi);
        simp [hi]]
  · simp only [N, s, Sum.elim_inr, Sum.elim_inl, Matrix.fromBlocks_apply₂₁, Matrix.of_apply,
      pendantPathCol]
    by_cases hj : (j.1 + p) % 2 = 0 <;> simp only [hj, ↓reduceIte, Matrix.smul_apply, smul_eq_mul]
    · rw [show (sInr * s₀ u) * ((-1 : R) ^ ((j.1 + p) / 2) * Col u v) * ((-1 : R) ^
          ((j.1 + off) / 2) * s₀ v) * sg = ((-1 : R) ^ ((j.1 + off) / 2) * s₀ u) * ((-1 : R) ^
          ((j.1 + p) / 2) * Col u v) * (sInr * s₀ v) * sg by ring]
      exact hcol j.1 u v hj
    · simp
  · simp only [N, s, Sum.elim_inr, Matrix.fromBlocks_apply₂₂]
    have hs2 : sInr * sInr = 1 := by
      rcases hsg with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> norm_num
    rw [show (sInr * s₀ u) * D u v * (sInr * s₀ v) * sg = (sInr * sInr) * (s₀ u * D u v * s₀ v * sg)
      by ring, hs2, one_mul]
    exact hD u v

private lemma adjMatrix_attachPendantPaths_mul_block {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] (G : SimpleGraph V) [DecidableRel G.Adj] {l p : ℕ} (hl : 0 < l)
    (hp : (p = 0 ∧ l % 2 = 1) ∨ (p = 1 ∧ l % 2 = 0)) (B Col D : Matrix V V R)
    (hrow0_blk : ∀ (j : Fin l) (u v : V),
      (if 1 < l then pendantPathBlock B (1 + p) (j.1 + p) u v else 0) +
        pendantPathCol Col (j.1 + p) u v = if j.1 = 0 ∧ u = v then 1 else 0)
    (hrow0_col : ∀ u v : V, (if 1 < l then pendantPathCol Col (1 + p) u v else 0) + D u v = 0)
    (hinr_blk : ∀ (j : Fin l) (u v : V), pendantPathBlock B p (j.1 + p) u v +
      ∑ w : V, G.adjMatrix R u w * pendantPathCol Col (j.1 + p) w v = 0)
    (hinr_col : ∀ u v : V, pendantPathCol Col p u v + (G.adjMatrix R * D) u v =
      if u = v then 1 else 0) :
    (attachPendantPaths G l).adjMatrix R * Matrix.fromBlocks
      (Matrix.of fun a b ↦ pendantPathBlock B (a.1.1 + p) (b.1.1 + p) a.2 b.2)
      (Matrix.of fun a v ↦ pendantPathCol Col (a.1.1 + p) a.2 v)
      (Matrix.of fun u b ↦ pendantPathCol Col (b.1.1 + p) u b.2) D = 1 := by
  ext (⟨i, u⟩ | u) (⟨j, v⟩ | v)
  · rw [adjMatrix_attachPendantPaths_mul_inl]
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.of_apply]
    by_cases hi0 : i.1 = 0
    · simp only [hi0, ↓reduceIte, lt_self_iff_false, ↓reduceDIte, zero_add, dite_eq_ite]
      simpa only [Matrix.one_apply, Sum.inl.injEq, Prod.mk.injEq, Fin.ext_iff, hi0,
        eq_comm (a := (0 : ℕ))] using hrow0_blk j u v
    · have hip : 0 < i.1 := Nat.pos_of_ne_zero hi0
      have hi_lt := i.isLt
      have hj_lt := j.isLt
      simp only [hi0, ↓reduceIte, hip, ↓reduceDIte, add_zero, dite_eq_ite]
      have htail : (if i.1 + 1 < l then pendantPathBlock B (i.1 + 1 + p) (j.1 + p) u v else 0) =
          pendantPathBlock B (i.1 + p + 1) (j.1 + p) u v := by
        by_cases hlt : i.1 + 1 < l
        · simp [hlt, show i.1 + 1 + p = i.1 + p + 1 by omega]
        · have hpar : (i.1 + p + 1) % 2 = 1 := by rcases hp with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
          have hlt_j : ¬ (i.1 + p + 1 < j.1 + p) := by rcases hp with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
          have h0 : pendantPathBlock B (i.1 + p + 1) (j.1 + p) = 0 := by
            by_cases hjE : (j.1 + p) % 2 = 0 <;> simp [pendantPathBlock, hpar, hjE, hlt_j]
          simp [hlt, h0]
      rw [show i.1 - 1 + p = (i.1 + p) - 1 by omega, htail]
      have hblk := congrFun₂ (block_sum B (i := i.1 + p) (j := j.1 + p) (by omega)) u v
      simp only [Matrix.add_apply] at hblk
      rw [hblk]
      by_cases hij : i.1 = j.1 <;> [simp [Fin.ext hij, Matrix.one_apply];
        simp [hij, show i ≠ j from fun h ↦ hij (congrArg Fin.val h)]]
  · rw [adjMatrix_attachPendantPaths_mul_inl]
    simp only [Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.of_apply]
    by_cases hi0 : i.1 = 0
    · simp only [hi0, ↓reduceIte, lt_self_iff_false, ↓reduceDIte, zero_add, dite_eq_ite,
        Matrix.one_apply, reduceCtorEq]
      exact hrow0_col u v
    · have hip : 0 < i.1 := Nat.pos_of_ne_zero hi0
      have hi_lt := i.isLt
      simp only [hi0, ↓reduceIte, hip, ↓reduceDIte, add_zero, dite_eq_ite, Matrix.one_apply,
        reduceCtorEq]
      by_cases hiE : (i.1 + p) % 2 = 0
      · split_ifs <;> simp [pendantPathCol, show (i.1 - 1 + p) % 2 = 1 by omega,
          show (i.1 + 1 + p) % 2 = 1 by omega]
      · have hlt : i.1 + 1 < l := by rcases hp with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
        simp only [hlt, ↓reduceIte, pendantPathCol, show (i.1 - 1 + p) % 2 = 0 by omega,
          show (i.1 + 1 + p) % 2 = 0 by omega, Matrix.smul_apply, smul_eq_mul]
        rw [show (i.1 + 1 + p) / 2 = (i.1 - 1 + p) / 2 + 1 by omega, ← add_mul,
          neg_one_pow_succ_add, zero_mul]
  · rw [adjMatrix_attachPendantPaths_mul_inr G hl]
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.of_apply, zero_add,
      Matrix.one_apply, reduceCtorEq]
    exact hinr_blk j u v
  · rw [adjMatrix_attachPendantPaths_mul_inr G hl]
    simpa only [Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.of_apply, zero_add,
      Matrix.mul_apply, Matrix.one_apply, Sum.inr.injEq] using hinr_col u v

end PendantPathHelpers

/-! ### 3. Odd Pendant Paths (`l = 2k + 1`) -/

section PendantPathOdd

/-- Explicit integer inverse of `(attachPendantPaths G (2 * k + 1)).adjMatrix ℤ`. -/
def pendantPathInvOdd {V : Type*} [DecidableEq V] (B : Matrix V V ℤ) (k : ℕ) :
    Matrix ((Fin (2 * k + 1) × V) ⊕ V) ((Fin (2 * k + 1) × V) ⊕ V) ℤ :=
  Matrix.fromBlocks
    (Matrix.of fun p q ↦ pendantPathBlock B p.1.1 q.1.1 p.2 q.2)
    (Matrix.of fun p v ↦ pendantPathCol (1 : Matrix V V ℤ) p.1.1 p.2 v)
    (Matrix.of fun u q ↦ pendantPathCol (1 : Matrix V V ℤ) q.1.1 u q.2) 0

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `pendantPathInvOdd (G.adjMatrix ℤ) k` is a right inverse of
`(attachPendantPaths G (2 * k + 1)).adjMatrix ℤ`. -/
theorem adjMatrix_attachPendantPaths_odd_mul_pendantPathInvOdd (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) :
    (attachPendantPaths G (2 * k + 1)).adjMatrix ℤ * pendantPathInvOdd (G.adjMatrix ℤ) k = 1 := by
  let B := G.adjMatrix ℤ
  simpa only [pendantPathInvOdd, add_zero] using
    adjMatrix_attachPendantPaths_mul_block G (Nat.succ_pos _) (Or.inl ⟨rfl, by omega⟩)
      B (1 : Matrix V V ℤ) 0
      (fun j u v ↦ by
        simp only [add_zero]
        by_cases hk0 : k = 0
        · subst hk0
          rw [Fin.eq_zero j]
          simp [pendantPathCol, Matrix.one_apply]
        · simp only [show 1 < 2 * k + 1 by omega, ↓reduceIte]
          by_cases hj0 : j.1 = 0
          · simp [hj0, pendantPathCol, pendantPathBlock, Matrix.one_apply]
          by_cases hjE : j.1 % 2 = 0
          · have hsum := congrFun₂ (show pendantPathBlock B 1 j.1 +
                pendantPathCol (1 : Matrix V V ℤ) j.1 = 0 by
              simp only [pendantPathCol, pendantPathBlock, hjE, ↓reduceIte, show 1 < j.1 by omega,
                show (1 : ℕ) % 2 ≠ 0 by decide, show (1 : ℕ) / 2 = 0 by decide, zero_add]
              rw [add_comm, ← add_smul, neg_one_pow_succ_add, zero_smul]) u v
            simpa [hj0] using hsum
          · simp [pendantPathCol, pendantPathBlock, hjE, hj0])
      (fun u v ↦ by split_ifs <;> simp [pendantPathCol])
      (fun j u v ↦ by
        simp only [add_zero]
        by_cases hjE : j.1 % 2 = 0
        · have hBcol : ∑ w : V, B u w * pendantPathCol (1 : Matrix V V ℤ) j.1 w v =
              (-1 : ℤ) ^ (j.1 / 2) * B u v := by
            simp only [pendantPathCol, hjE, ↓reduceIte, Matrix.smul_apply, Matrix.one_apply,
              smul_eq_mul]
            rw [Finset.sum_eq_single v] <;> simp +contextual [mul_comm, ne_comm]
          have h0j : pendantPathBlock B 0 j.1 u v = -((-1 : ℤ) ^ (j.1 / 2) * B u v) := by
            simp only [pendantPathBlock, Nat.zero_mod, hjE, ↓reduceIte, Nat.zero_div, zero_add,
              pow_succ, Matrix.smul_apply, smul_eq_mul]
            ring
          rw [h0j, hBcol, neg_add_cancel]
        · simp [pendantPathBlock, pendantPathCol, hjE])
      (fun u v ↦ by simp [pendantPathCol, Matrix.one_apply])

private lemma isIntegrallyInvertible_attachPendantPaths_odd (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) :
    IsIntegrallyInvertible (attachPendantPaths G (2 * k + 1)) := by
  have hL := adjMatrix_attachPendantPaths_odd_mul_pendantPathInvOdd G k
  have hsym : (pendantPathInvOdd (G.adjMatrix ℤ) k)ᵀ = pendantPathInvOdd (G.adjMatrix ℤ) k := by
    ext (⟨i, u⟩ | u) (⟨j, v⟩ | v) <;> simp only [pendantPathInvOdd, Matrix.transpose_apply,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.of_apply, pendantPathBlock, pendantPathCol,
      Matrix.zero_apply]
    · by_cases hi : i.1 % 2 = 0 <;> by_cases hj : j.1 % 2 = 0 <;> [
        simp [hi, hj, add_comm (j.1 / 2), adj_comm];
        (simp only [hi, hj, ↓reduceIte]; split_ifs <;>
          simp [Matrix.one_apply, add_comm (j.1 / 2), eq_comm]);
        (simp only [hi, hj, ↓reduceIte]; split_ifs <;>
          simp [Matrix.one_apply, add_comm (j.1 / 2), eq_comm]);
        simp [hi, hj]]
    · split_ifs <;> simp [Matrix.one_apply, eq_comm]
    · split_ifs <;> simp [Matrix.one_apply, eq_comm]
  have hR : pendantPathInvOdd (G.adjMatrix ℤ) k *
      (attachPendantPaths G (2 * k + 1)).adjMatrix ℤ = 1 := by
    simpa only [Matrix.transpose_mul, transpose_adjMatrix, hsym, Matrix.transpose_one] using
      congrArg Matrix.transpose hL
  exact (isIntegrallyInvertible_def _).mpr ⟨⟨_, pendantPathInvOdd (G.adjMatrix ℤ) k, hL, hR⟩, rfl⟩

private lemma inv_adjMatrix_attachPendantPaths_odd (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) :
    ((attachPendantPaths G (2 * k + 1)).adjMatrix ℤ)⁻¹ =
      pendantPathInvOdd (G.adjMatrix ℤ) k :=
  Matrix.inv_eq_right_inv (adjMatrix_attachPendantPaths_odd_mul_pendantPathInvOdd G k)

/-- **Odd pendant-path negative integral invertibility** (unconditional for all `G`). -/
theorem isNegIntegrallyInvertible_attachPendantPaths_odd (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) : IsNegIntegrallyInvertible (attachPendantPaths G (2 * k + 1)) := by
  let s : (Fin (2 * k + 1) × V) ⊕ V → ℤ :=
    Sum.elim (fun a ↦ (-1 : ℤ) ^ (a.1.1 / 2) * 1) (fun _ ↦ -1 * 1)
  have hle := diag_conj_nonpos_gen (G.adjMatrix ℤ) (1 : Matrix V V ℤ) (0 : Matrix V V ℤ)
    0 (2 * k + 1) 0 (-1) 1 (fun _ ↦ 1) (fun _ ↦ Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
    (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
    (fun u v ↦ by by_cases hadj : G.Adj u v <;> simp [adjMatrix_apply, hadj])
    (fun u v ↦ by by_cases huv : u = v <;> simp [Matrix.one_apply, huv]) (fun _ _ ↦ by simp)
  refine (isNegIntegrallyInvertible_iff_det_and_exists_sign _).mpr
    ⟨(isIntegrallyInvertible_iff_det_eq_one_or_neg_one _).mp
        (isIntegrallyInvertible_attachPendantPaths_odd G k),
      s, (fun x ↦ by rcases x with ⟨i, _⟩ | _ <;>
        [simpa [s] using neg_one_pow_eq_or ℤ (i.1 / 2); exact Or.inr rfl]),
      fun x y ↦ by simpa only [s, pendantPathInvOdd, inv_adjMatrix_attachPendantPaths_odd, add_zero,
        mul_one] using hle x y⟩

/-- If `G` is signable to `≤ 0`, `attachPendantPaths G (2 * k + 1)` is positively integrally
invertible. -/
theorem isPosIntegrallyInvertible_attachPendantPaths_odd_of_exists_sign (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) (hs : ∃ sNeg : V → ℝ, Discrepancy.IsSignVector sNeg ∧
      ∀ i j, (Matrix.diagonal sNeg * G.adjMatrix ℝ * Matrix.diagonal sNeg) i j ≤ 0) :
    IsPosIntegrallyInvertible (attachPendantPaths G (2 * k + 1)) := by
  obtain ⟨c⟩ := (isBipartite_iff_exists_diagonal_conj_adjMatrix_nonpos G).mpr hs
  let s₀ : V → ℤ := fun v ↦ if c v = 0 then 1 else -1
  have hs₀ : ∀ v, s₀ v = 1 ∨ s₀ v = -1 := fun v ↦ by dsimp [s₀]; split_ifs <;> simp
  have hpair : ∀ u v : V, s₀ u * G.adjMatrix ℤ u v * s₀ v ≤ 0 := fun u v ↦ by
    by_cases hadj : G.Adj u v
    · have hne := c.valid hadj
      simp only [adjMatrix_apply, hadj, ↓reduceIte, mul_one, s₀]
      have hu : c u = 0 ∨ c u = 1 := by omega
      have hv : c v = 0 ∨ c v = 1 := by omega
      rcases hu with hu | hu <;> rcases hv with hv | hv <;> simp [hu, hv] at hne ⊢
    · simp [adjMatrix_apply, hadj]
  have hle := diag_conj_nonpos_gen (G.adjMatrix ℤ) (1 : Matrix V V ℤ) (0 : Matrix V V ℤ)
    0 (2 * k + 1) 1 1 (-1) s₀ hs₀ (Or.inl rfl) (Or.inr rfl)
    (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)) (fun u v ↦ by have h := hpair u v; linarith)
    (fun u v ↦ by by_cases huv : u = v <;> [(subst huv; rcases hs₀ u with h | h <;> simp [h]);
      simp [huv]]) (fun _ _ ↦ by simp)
  let s : (Fin (2 * k + 1) × V) ⊕ V → ℤ :=
    Sum.elim (fun a ↦ (-1 : ℤ) ^ ((a.1.1 + 1) / 2) * s₀ a.2) (fun u ↦ 1 * s₀ u)
  refine (isPosIntegrallyInvertible_iff_det_and_exists_sign _).mpr
    ⟨(isIntegrallyInvertible_iff_det_eq_one_or_neg_one _).mp
        (isIntegrallyInvertible_attachPendantPaths_odd G k),
      s, (fun x ↦ by rcases x with ⟨i, u⟩ | u <;> [
        (rcases neg_one_pow_eq_or ℤ ((i.1 + 1) / 2) with h1 | h1 <;>
          rcases hs₀ u with h2 | h2 <;> simp [s, h1, h2]);
        simpa [s] using hs₀ u]),
      fun x y ↦ by
        have h := hle x y
        change (Matrix.diagonal s * pendantPathInvOdd (G.adjMatrix ℤ) k *
          Matrix.diagonal s) x y * -1 ≤ 0 at h
        rw [inv_adjMatrix_attachPendantPaths_odd]
        linarith⟩

/-- If `G` is bipartite, `attachPendantPaths G (2 * k + 1)` is positively integrally invertible. -/
theorem isPosIntegrallyInvertible_attachPendantPaths_odd_of_isBipartite {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsBipartite) (k : ℕ) :
    IsPosIntegrallyInvertible (attachPendantPaths G (2 * k + 1)) :=
  isPosIntegrallyInvertible_attachPendantPaths_odd_of_exists_sign G k <|
    (isBipartite_iff_exists_diagonal_conj_adjMatrix_nonpos G).mp hG

end PendantPathOdd

/-! ### 4. Corona Corollary (`G^{1,1} = G.attachPendants (fun _ ↦ 1)`) -/

section CoronaCorollary

private def coronaDualAdj {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Matrix (V ⊕ Σ _ : V, Fin 1) (V ⊕ Σ _ : V, Fin 1) ℤ :=
  Matrix.fromBlocks 0 (Matrix.of fun u p ↦ if u = p.1 then 1 else 0)
    (Matrix.of fun p v ↦ if p.1 = v then 1 else 0) (Matrix.of fun p q ↦ G.adjMatrix ℤ p.1 q.1)

private lemma coronaDualAdj_isAdjMatrix {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : (coronaDualAdj G).IsAdjMatrix := by
  refine ⟨fun x y ↦ ?_, ?_, fun x ↦ ?_⟩
  · rcases x with u | ⟨u, i⟩ <;> rcases y with v | ⟨v, j⟩ <;> [simp [coronaDualAdj];
      (simp only [coronaDualAdj, Matrix.fromBlocks_apply₁₂, Matrix.of_apply]; split_ifs <;> simp);
      (simp only [coronaDualAdj, Matrix.fromBlocks_apply₂₁, Matrix.of_apply]; split_ifs <;> simp);
      (simp only [coronaDualAdj, Matrix.fromBlocks_apply₂₂, Matrix.of_apply, adjMatrix_apply];
        split_ifs <;> simp)]
  · ext (u | ⟨u, i⟩) (v | ⟨v, j⟩) <;> simp [coronaDualAdj, eq_comm, adjMatrix_apply, adj_comm]
  · rcases x with u | ⟨u, i⟩ <;> simp [coronaDualAdj, adjMatrix_apply]

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma inv_adjMatrix_attachPendants_one_apply (G : SimpleGraph V) [DecidableRel G.Adj] :
    ((G.attachPendants (fun _ ↦ 1)).adjMatrix ℤ)⁻¹ =
      Matrix.fromBlocks 0 (Matrix.of fun u p ↦ if u = p.1 then 1 else 0)
        (Matrix.of fun p v ↦ if p.1 = v then 1 else 0)
        (Matrix.of fun p q ↦ -G.adjMatrix ℤ p.1 q.1) := by
  let e := (attachPendantPathsOneIso G).symm.toEquiv
  have hsub : (G.attachPendants (fun _ ↦ 1)).adjMatrix ℤ =
      ((attachPendantPaths G 1).adjMatrix ℤ).submatrix e e := by
    ext x y
    simp [e, adjMatrix_apply, (attachPendantPathsOneIso G).symm.map_adj_iff]
  have hmul : (G.attachPendants (fun _ ↦ 1)).adjMatrix ℤ *
      (pendantPathInvOdd (G.adjMatrix ℤ) 0).submatrix e e = 1 := by
    rw [hsub, Matrix.submatrix_mul_equiv,
      adjMatrix_attachPendantPaths_odd_mul_pendantPathInvOdd G 0, Matrix.submatrix_one_equiv]
  rw [Matrix.inv_eq_right_inv hmul]
  ext (u | ⟨u, i⟩) (v | ⟨v, j⟩)
  · simp [e, pendantPathInvOdd]
  · rw [Fin.eq_zero j]
    simp [e, pendantPathInvOdd, pendantPathCol, Matrix.one_apply, eq_comm]
  · rw [Fin.eq_zero i]
    simp [e, pendantPathInvOdd, pendantPathCol, Matrix.one_apply]
  · rw [Fin.eq_zero i, Fin.eq_zero j]
    simp only [e, RelIso.coe_fn_toEquiv, attachPendantPathsOneIso_symm_apply_inr,
      Matrix.submatrix_apply, pendantPathInvOdd, Matrix.fromBlocks_apply₁₁, Matrix.of_apply,
      pendantPathBlock, Fin.val_zero, Nat.zero_mod, ↓reduceIte, Nat.zero_div, add_zero, zero_add,
      pow_one, neg_one_smul, Matrix.neg_apply, Matrix.fromBlocks_apply₂₂]

/-- **Corona negative integral self-invertibility** for `G.attachPendants (fun _ ↦ 1)`. -/
theorem isNegIntegrallyInvertible_attachPendants_one (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsNegIntegrallyInvertible (G.attachPendants (fun _ ↦ 1)) :=
  (iso_isNegIntegrallyInvertible_iff (attachPendantPathsOneIso G)).mp <|
    isNegIntegrallyInvertible_attachPendantPaths_odd G 0

/-- **Corona bipartite positive integral self-invertibility** for
`G.attachPendants (fun _ ↦ 1)`. -/
theorem isPosIntegrallyInvertible_attachPendants_one_of_isBipartite {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsBipartite) :
    IsPosIntegrallyInvertible (G.attachPendants (fun _ ↦ 1)) :=
  (iso_isPosIntegrallyInvertible_iff (attachPendantPathsOneIso G)).mp <|
    isPosIntegrallyInvertible_attachPendantPaths_odd_of_isBipartite hG 0

private lemma negInverseMatrix_attachPendants_one_eq (G : SimpleGraph V) [DecidableRel G.Adj] :
    negInverseMatrix (G.attachPendants (fun _ ↦ 1))
        (Sum.elim (fun _ ↦ (-1 : ℤ)) (fun _ ↦ (1 : ℤ))) = coronaDualAdj G := by
  ext (u | ⟨u, i⟩) (v | ⟨v, j⟩) <;>
    simp [negInverseMatrix_apply, inv_adjMatrix_attachPendants_one_apply, coronaDualAdj]
  split_ifs <;> simp

private lemma posInverseMatrix_attachPendants_one_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    {s₀ : V → ℤ} (hs₀ : ∀ v, s₀ v = 1 ∨ s₀ v = -1)
    (hnp : ∀ i j, (Matrix.diagonal s₀ * G.adjMatrix ℤ * Matrix.diagonal s₀) i j ≤ 0) :
    posInverseMatrix (G.attachPendants (fun _ ↦ 1)) (Sum.elim s₀ (fun p ↦ s₀ p.1)) =
      coronaDualAdj G := by
  ext (u | ⟨u, i⟩) (v | ⟨v, j⟩)
  · simp [posInverseMatrix_apply, inv_adjMatrix_attachPendants_one_apply, coronaDualAdj]
  · simp only [posInverseMatrix_apply, Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₁₂,
      inv_adjMatrix_attachPendants_one_apply, coronaDualAdj, Matrix.of_apply]
    split_ifs with huv <;> [subst huv; simp]
    rcases hs₀ u with h | h <;> simp [h]
  · simp only [posInverseMatrix_apply, Sum.elim_inr, Sum.elim_inl, Matrix.fromBlocks_apply₂₁,
      inv_adjMatrix_attachPendants_one_apply, coronaDualAdj, Matrix.of_apply]
    split_ifs with huv <;> [subst huv; simp]
    rcases hs₀ u with h | h <;> simp [h]
  · simp only [posInverseMatrix_apply, Sum.elim_inr, inv_adjMatrix_attachPendants_one_apply,
      coronaDualAdj, Matrix.fromBlocks_apply₂₂, Matrix.of_apply]
    have hle : s₀ u * G.adjMatrix ℤ u v * s₀ v ≤ 0 := by
      simpa only [Matrix.mul_diagonal, Matrix.diagonal_mul] using hnp u v
    rcases hs₀ u with hu | hu <;> rcases hs₀ v with hv | hv <;>
      by_cases hadj : G.Adj u v <;> simp [adjMatrix_apply, hadj, hu, hv] at hle ⊢

/-- `negInverseMatrix (G.attachPendants (fun _ ↦ 1)) (Sum.elim (-1) 1)` is an adjacency
matrix. -/
theorem isAdjMatrix_negInverseMatrix_attachPendants_one (G : SimpleGraph V) [DecidableRel G.Adj] :
    (negInverseMatrix (G.attachPendants (fun _ ↦ 1))
      (Sum.elim (fun _ ↦ (-1 : ℤ)) (fun _ ↦ (1 : ℤ)))).IsAdjMatrix :=
  (negInverseMatrix_attachPendants_one_eq G).symm ▸ coronaDualAdj_isAdjMatrix G

private noncomputable def coronaSwapIso (G : SimpleGraph V) [DecidableRel G.Adj]
    {A : Matrix (V ⊕ Σ _ : V, Fin 1) (V ⊕ Σ _ : V, Fin 1) ℤ} (hA : A.IsAdjMatrix)
    (heq : A = coronaDualAdj G) : hA.toGraph ≃g G.attachPendants (fun _ ↦ 1) where
  toFun
    | Sum.inl v => Sum.inr ⟨v, 0⟩
    | Sum.inr ⟨v, _⟩ => Sum.inl v
  invFun
    | Sum.inl v => Sum.inr ⟨v, 0⟩
    | Sum.inr ⟨v, _⟩ => Sum.inl v
  left_inv
    | Sum.inl _ => rfl
    | Sum.inr ⟨_, i⟩ => by cases Fin.eq_zero i; rfl
  right_inv
    | Sum.inl _ => rfl
    | Sum.inr ⟨_, i⟩ => by cases Fin.eq_zero i; rfl
  map_rel_iff' {x y} := by
    have hpt := congrFun₂ heq
    rcases x with u | ⟨u, i⟩ <;> rcases y with v | ⟨v, j⟩ <;>
      simp [Matrix.IsAdjMatrix.toGraph_adj, hpt, coronaDualAdj, adjMatrix_apply, eq_comm]

/-- Self-isomorphism of the negative inverse graph of `G.attachPendants (fun _ ↦ 1)`. -/
noncomputable def toGraphNegInverseMatrixAttachPendantsOneIso (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (isAdjMatrix_negInverseMatrix_attachPendants_one G).toGraph ≃g
      G.attachPendants (fun _ ↦ 1) :=
  coronaSwapIso G _ (negInverseMatrix_attachPendants_one_eq G)

/-- `posInverseMatrix` of `G.attachPendants (fun _ ↦ 1)` is an adjacency matrix under `s₀`. -/
theorem isAdjMatrix_posInverseMatrix_attachPendants_one_of_sign (G : SimpleGraph V)
    [DecidableRel G.Adj] {s₀ : V → ℤ} (hs₀ : ∀ v, s₀ v = 1 ∨ s₀ v = -1)
    (hnp : ∀ i j, (Matrix.diagonal s₀ * G.adjMatrix ℤ * Matrix.diagonal s₀) i j ≤ 0) :
    (posInverseMatrix (G.attachPendants (fun _ ↦ 1))
      (Sum.elim s₀ (fun p ↦ s₀ p.1))).IsAdjMatrix :=
  (posInverseMatrix_attachPendants_one_eq G hs₀ hnp).symm ▸ coronaDualAdj_isAdjMatrix G

/-- Self-isomorphism of the positive inverse graph of `G.attachPendants (fun _ ↦ 1)`. -/
noncomputable def toGraphPosInverseMatrixAttachPendantsOneIsoOfSign (G : SimpleGraph V)
    [DecidableRel G.Adj] {s₀ : V → ℤ} (hs₀ : ∀ v, s₀ v = 1 ∨ s₀ v = -1)
    (hnp : ∀ i j, (Matrix.diagonal s₀ * G.adjMatrix ℤ * Matrix.diagonal s₀) i j ≤ 0) :
    (isAdjMatrix_posInverseMatrix_attachPendants_one_of_sign G hs₀ hnp).toGraph ≃g
      G.attachPendants (fun _ ↦ 1) :=
  coronaSwapIso G _ (posInverseMatrix_attachPendants_one_eq G hs₀ hnp)

/-- Bipartite `G` has a `±1` signature realizing positive self-invertibility on `G^{1,1}`. -/
theorem exists_isAdjMatrix_posInverseMatrix_attachPendants_one_of_isBipartite {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsBipartite) :
    ∃ (s : (V ⊕ Σ _ : V, Fin 1) → ℤ), (∀ x, s x = 1 ∨ s x = -1) ∧
      ∃ hAdj : (posInverseMatrix (G.attachPendants (fun _ ↦ 1)) s).IsAdjMatrix,
        Nonempty (hAdj.toGraph ≃g G.attachPendants (fun _ ↦ 1)) := by
  obtain ⟨c⟩ := hG
  let s₀ : V → ℤ := fun v ↦ if c v = 0 then 1 else -1
  have hs₀ : ∀ v, s₀ v = 1 ∨ s₀ v = -1 := fun v ↦ by dsimp [s₀]; split_ifs <;> simp
  have hnp : ∀ i j, (Matrix.diagonal s₀ * G.adjMatrix ℤ * Matrix.diagonal s₀) i j ≤ 0 := by
    intro i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hadj : G.Adj i j
    · have hne := c.valid hadj
      simp only [adjMatrix_apply, hadj, ↓reduceIte, mul_one, s₀]
      have hi : c i = 0 ∨ c i = 1 := by omega
      have hj : c j = 0 ∨ c j = 1 := by omega
      rcases hi with hi | hi <;> rcases hj with hj | hj <;> simp [hi, hj] at hne ⊢
    · simp [adjMatrix_apply, hadj]
  exact ⟨Sum.elim s₀ (fun p ↦ s₀ p.1), fun x ↦ by rcases x with u | ⟨u, _⟩ <;> exact hs₀ u,
    isAdjMatrix_posInverseMatrix_attachPendants_one_of_sign G hs₀ hnp,
    ⟨toGraphPosInverseMatrixAttachPendantsOneIsoOfSign G hs₀ hnp⟩⟩

end CoronaCorollary

/-! ### 5. Even Pendant Paths (`l = 2k`) -/

section PendantPathEven

private def pendantPathInvEvenGen {V R : Type*} [DecidableEq V] [CommRing R]
    (C : Matrix V V R) (k : ℕ) :
    Matrix ((Fin (2 * k) × V) ⊕ V) ((Fin (2 * k) × V) ⊕ V) R :=
  Matrix.fromBlocks
    (Matrix.of fun p q ↦ pendantPathBlock (-C) (p.1.1 + 1) (q.1.1 + 1) p.2 q.2)
    (Matrix.of fun p v ↦ pendantPathCol C (p.1.1 + 1) p.2 v)
    (Matrix.of fun u q ↦ pendantPathCol C (q.1.1 + 1) u q.2) C

/-- Explicit real inverse of `(attachPendantPaths G (2 * k)).adjMatrix ℝ` from `Binv = B⁻¹`. -/
def pendantPathInvEven {V : Type*} [DecidableEq V] (Binv : Matrix V V ℝ) (k : ℕ) :
    Matrix ((Fin (2 * k) × V) ⊕ V) ((Fin (2 * k) × V) ⊕ V) ℝ :=
  pendantPathInvEvenGen Binv k

/-- Explicit integer inverse of `(attachPendantPaths G (2 * k)).adjMatrix ℤ` from `Binv = B⁻¹`. -/
def pendantPathInvEvenInt {V : Type*} [DecidableEq V] (Binv : Matrix V V ℤ) (k : ℕ) :
    Matrix ((Fin (2 * k) × V) ⊕ V) ((Fin (2 * k) × V) ⊕ V) ℤ :=
  pendantPathInvEvenGen Binv k

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma adjMatrix_attachPendantPaths_even_mul_gen {R : Type*} [CommRing R]
    (G : SimpleGraph V) [DecidableRel G.Adj] {Binv : Matrix V V R} {k : ℕ}
    (hk : 1 ≤ k) (hB : G.adjMatrix R * Binv = 1) :
    (attachPendantPaths G (2 * k)).adjMatrix R * pendantPathInvEvenGen Binv k = 1 := by
  have h1lt : 1 < 2 * k := by omega
  exact adjMatrix_attachPendantPaths_mul_block G (by omega) (Or.inr ⟨rfl, by omega⟩)
    (-Binv) Binv Binv
    (fun j u v ↦ by
      simp only [h1lt, ↓reduceIte]
      by_cases hjE : j.1 % 2 = 0
      · by_cases hj0 : j.1 = 0
        · simp [hj0, pendantPathCol, pendantPathBlock, Matrix.one_apply]
        · simp [pendantPathCol, pendantPathBlock, show (j.1 + 1) % 2 = 1 by omega,
            show ¬ (j.1 + 1 < 2) by omega, hj0]
      · have hj0 : j.1 ≠ 0 := fun h ↦ hjE (by simp [h])
        have hsum := congrFun₂ (show pendantPathBlock (-Binv) 2 (j.1 + 1) +
            pendantPathCol Binv (j.1 + 1) = 0 by
          simp only [pendantPathCol, pendantPathBlock, show (j.1 + 1) % 2 = 0 by omega,
            show (2 : ℕ) % 2 = 0 by decide, ↓reduceIte, show (2 : ℕ) / 2 = 1 by decide]
          rw [show 1 + (j.1 + 1) / 2 + 1 = (j.1 + 1) / 2 + 2 by omega, smul_neg, ← neg_smul,
            ← add_smul, show -((-1 : R) ^ ((j.1 + 1) / 2 + 2)) + (-1 : R) ^ ((j.1 + 1) / 2) = 0
              from by rw [pow_add, neg_one_sq, mul_one, neg_add_cancel], zero_smul]) u v
        simpa [hj0] using hsum)
    (fun u v ↦ by simp [h1lt, pendantPathCol])
    (fun j u v ↦ by
      by_cases hjE : j.1 % 2 = 0
      · simp [pendantPathBlock, pendantPathCol, show (j.1 + 1) % 2 = 1 by omega]
      · have h0j : pendantPathBlock (-Binv) 1 (j.1 + 1) u v =
            (-1 : R) ^ ((j.1 + 1) / 2 + 1) * (if u = v then (1 : R) else 0) := by
          simp [pendantPathBlock, show (j.1 + 1) % 2 = 0 by omega, show 1 < j.1 + 1 by omega,
            Matrix.one_apply]
        have hsum : ∑ w : V, G.adjMatrix R u w * pendantPathCol Binv (j.1 + 1) w v =
            (-1 : R) ^ ((j.1 + 1) / 2) * (if u = v then (1 : R) else 0) := by
          simp only [pendantPathCol, show (j.1 + 1) % 2 = 0 by omega, ↓reduceIte,
            Matrix.smul_apply, smul_eq_mul]
          rw [show (∑ w : V, G.adjMatrix R u w * ((-1 : R) ^ ((j.1 + 1) / 2) * Binv w v)) =
            (-1 : R) ^ ((j.1 + 1) / 2) * (G.adjMatrix R * Binv) u v by
            simp only [Matrix.mul_apply, Finset.mul_sum]
            congr 1; ext w; ring]
          rw [hB, Matrix.one_apply]
        rw [h0j, hsum, add_comm, ← add_mul, neg_one_pow_succ_add, zero_mul])
    (fun u v ↦ by rw [hB]; simp [pendantPathCol, Matrix.one_apply])

/-- Explicit real right inverse identity for `(attachPendantPaths G (2 * k)).adjMatrix ℝ`. -/
theorem adjMatrix_attachPendantPaths_even_mul_pendantPathInvEven (G : SimpleGraph V)
    [DecidableRel G.Adj] {Binv : Matrix V V ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hB : G.adjMatrix ℝ * Binv = 1) :
    (attachPendantPaths G (2 * k)).adjMatrix ℝ * pendantPathInvEven Binv k = 1 :=
  adjMatrix_attachPendantPaths_even_mul_gen G hk hB

/-- Explicit integer right inverse identity for `(attachPendantPaths G (2 * k)).adjMatrix ℤ`. -/
theorem adjMatrix_attachPendantPaths_even_mul_pendantPathInvEvenInt (G : SimpleGraph V)
    [DecidableRel G.Adj] {Binv : Matrix V V ℤ} {k : ℕ} (hk : 1 ≤ k)
    (hB : G.adjMatrix ℤ * Binv = 1) :
    (attachPendantPaths G (2 * k)).adjMatrix ℤ * pendantPathInvEvenInt Binv k = 1 :=
  adjMatrix_attachPendantPaths_even_mul_gen G hk hB

private lemma even_mul_right_inv_implies_base_mul {R : Type*} [CommRing R] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k)
    {X : Matrix ((Fin (2 * k) × V) ⊕ V) ((Fin (2 * k) × V) ⊕ V) R}
    (hMX : (attachPendantPaths G (2 * k)).adjMatrix R * X = 1) :
    G.adjMatrix R * X.toBlocks₂₂ = 1 := by
  have hkpos : 0 < 2 * k := by omega
  have heven_zero : ∀ m : ℕ, 2 * m + 1 < 2 * k → ∀ u v : V,
      X (Sum.inl (⟨2 * k - 2 - 2 * m, by omega⟩, u)) (Sum.inr v) = 0 := by
    intro m
    induction m with
    | zero =>
      intro _ u v
      have hrow := congrFun₂ hMX (Sum.inl (⟨2 * k - 1, by omega⟩, u)) (Sum.inr v)
      rw [adjMatrix_attachPendantPaths_mul_inl] at hrow
      simpa [show 0 < 2 * k - 1 by omega, show ¬ (2 * k - 1 + 1 < 2 * k) by omega,
        show 2 * k - 1 ≠ 0 by omega, show (2 * k - 1 - 1 : ℕ) = 2 * k - 2 - 2 * 0 by omega,
        Matrix.one_apply] using hrow
    | succ m ih =>
      intro hm u v
      have hlt : 2 * k - 1 - 2 * (m + 1) + 1 < 2 * k := by omega
      have hrow := congrFun₂ hMX (Sum.inl (⟨2 * k - 1 - 2 * (m + 1), by omega⟩, u)) (Sum.inr v)
      rw [adjMatrix_attachPendantPaths_mul_inl] at hrow
      simp only [show 0 < 2 * k - 1 - 2 * (m + 1) by omega, hlt,
        show 2 * k - 1 - 2 * (m + 1) ≠ 0 by omega, ↓reduceDIte, ↓reduceIte, add_zero,
        Matrix.one_apply, reduceCtorEq] at hrow
      rw [show (⟨2 * k - 1 - 2 * (m + 1) + 1, hlt⟩ : Fin (2 * k)) = ⟨2 * k - 2 - 2 * m, by omega⟩
          from Fin.ext (by dsimp; omega),
        show (⟨2 * k - 1 - 2 * (m + 1) - 1, by omega⟩ : Fin (2 * k)) =
          ⟨2 * k - 2 - 2 * (m + 1), by omega⟩ from Fin.ext (by dsimp; omega),
        ih (by omega) u v, add_zero] at hrow
      exact hrow
  have h0_zero : ∀ u v : V, X (Sum.inl (⟨0, hkpos⟩, u)) (Sum.inr v) = 0 := fun u v ↦ by
    simpa [show (⟨2 * k - 2 - 2 * (k - 1), by omega⟩ : Fin (2 * k)) = ⟨0, hkpos⟩ from
      Fin.ext (by dsimp; omega)] using heven_zero (k - 1) (by omega) u v
  ext u v
  have hrow := congrFun₂ hMX (Sum.inr u) (Sum.inr v)
  rw [adjMatrix_attachPendantPaths_mul_inr G hkpos, h0_zero, zero_add] at hrow
  change (G.adjMatrix R * X.toBlocks₂₂) u v = (1 : Matrix V V R) u v
  simpa only [Matrix.mul_apply, Matrix.toBlocks₂₂, Matrix.of_apply, Matrix.one_apply,
    Sum.inr.injEq] using hrow

private lemma isUnit_adjMatrix_attachPendantPaths_even_gen_iff {R : Type*} [CommRing R]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    IsUnit ((attachPendantPaths G (2 * k)).adjMatrix R) ↔ IsUnit (G.adjMatrix R) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [Nat.mul_zero, Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det,
      (attachPendantPathsZeroIso G).det_adjMatrix_eq R]
  · exact ⟨fun ⟨⟨M, X, hMX, _⟩, hM⟩ ↦ isUnit_iff_exists_inv.mpr ⟨X.toBlocks₂₂,
        even_mul_right_inv_implies_base_mul G hk (hM ▸ hMX)⟩,
      fun ⟨⟨B, C, hBC, _⟩, hB⟩ ↦ isUnit_iff_exists_inv.mpr ⟨pendantPathInvEvenGen C k,
        adjMatrix_attachPendantPaths_even_mul_gen G hk (hB ▸ hBC)⟩⟩

/-- `(attachPendantPaths G (2 * k)).adjMatrix ℝ` is a unit iff `G.adjMatrix ℝ` is a unit. -/
theorem isUnit_adjMatrix_attachPendantPaths_even_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) :
    IsUnit ((attachPendantPaths G (2 * k)).adjMatrix ℝ) ↔ IsUnit (G.adjMatrix ℝ) :=
  isUnit_adjMatrix_attachPendantPaths_even_gen_iff G k

/-- `attachPendantPaths G (2 * k)` is integrally invertible iff `G` is. -/
theorem isIntegrallyInvertible_attachPendantPaths_even_iff (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) :
    IsIntegrallyInvertible (attachPendantPaths G (2 * k)) ↔ IsIntegrallyInvertible G := by
  rw [isIntegrallyInvertible_def, isIntegrallyInvertible_def]
  exact isUnit_adjMatrix_attachPendantPaths_even_gen_iff G k

private lemma inv_adjMatrix_attachPendantPaths_even (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (hk : 1 ≤ k) (hu : IsUnit (G.adjMatrix ℝ)) :
    ((attachPendantPaths G (2 * k)).adjMatrix ℝ)⁻¹ =
      pendantPathInvEven (G.adjMatrix ℝ)⁻¹ k :=
  Matrix.inv_eq_right_inv (adjMatrix_attachPendantPaths_even_mul_pendantPathInvEven G hk
    (Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu)))

private lemma even_pseudoInvertible_aux (G : SimpleGraph V) [DecidableRel G.Adj]
    (hu : IsUnit (G.adjMatrix ℝ)) {k : ℕ} (hk : 1 ≤ k) (off : ℕ) (sInr sg : ℝ)
    (hoff : off = 0 ∨ off = 1) (hsInr : sInr = 1 ∨ sInr = -1)
    (hsg : (off = 0 ∧ sInr = -1 ∧ sg = -1) ∨ (off = 1 ∧ sInr = 1 ∧ sg = 1))
    (hs0 : ∃ s₀ : V → ℝ, Discrepancy.IsSignVector s₀ ∧
      ∀ u v, (s₀ u * (G.adjMatrix ℝ)⁻¹ u v * s₀ v) * sg ≤ 0) :
    ∃ s : (Fin (2 * k) × V) ⊕ V → ℝ, Discrepancy.IsSignVector s ∧
      ∀ x y, (Matrix.diagonal s * ((attachPendantPaths G (2 * k)).adjMatrix ℝ).pinv *
        Matrix.diagonal s) x y * sg ≤ 0 := by
  obtain ⟨s₀, hs₀, hB⟩ := hs0
  have huM := (isUnit_adjMatrix_attachPendantPaths_even_iff G k).mpr hu
  have hle := diag_conj_nonpos_gen (-(G.adjMatrix ℝ)⁻¹) (G.adjMatrix ℝ)⁻¹ (G.adjMatrix ℝ)⁻¹
    1 (2 * k) off sInr sg s₀ hs₀ (Or.inr rfl) hoff
    (by rcases hsg with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp)
    (fun u v ↦ by simp only [Matrix.neg_apply, mul_neg, neg_mul]; linarith [hB u v])
    (fun u v ↦ by simp only [Nat.one_ne_zero, false_and, ↓reduceIte]; exact hB u v)
    (fun u v ↦ hB u v)
  refine ⟨Sum.elim (fun a ↦ (-1 : ℝ) ^ ((a.1.1 + off) / 2) * s₀ a.2) (fun u ↦ sInr * s₀ u),
    (fun x ↦ ?_), fun x y ↦ ?_⟩
  · rcases x with ⟨i, u⟩ | u
    · rcases neg_one_pow_eq_or ℝ ((i.1 + off) / 2) with h1 | h1 <;>
        rcases hs₀ u with h2 | h2 <;> simp [h1, h2]
    · rcases hsInr with rfl | rfl <;> [simpa using hs₀ u; simpa using hs₀.neg u]
  · rw [Matrix.IsUnit.pinv_eq_inv huM, inv_adjMatrix_attachPendantPaths_even G hk hu]
    exact hle x y

private lemma pendantPathEven_inr_block (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hk : 1 ≤ k) (hu : IsUnit (G.adjMatrix ℝ)) (s : (Fin (2 * k) × V) ⊕ V → ℝ) (u v : V) :
    (Matrix.diagonal s * ((attachPendantPaths G (2 * k)).adjMatrix ℝ).pinv *
      Matrix.diagonal s) (Sum.inr u) (Sum.inr v) =
    (Matrix.diagonal (s ∘ Sum.inr) * (G.adjMatrix ℝ).pinv *
      Matrix.diagonal (s ∘ Sum.inr)) u v := by
  have huM := (isUnit_adjMatrix_attachPendantPaths_even_iff G k).mpr hu
  rw [Matrix.IsUnit.pinv_eq_inv huM, inv_adjMatrix_attachPendantPaths_even G hk hu,
    Matrix.IsUnit.pinv_eq_inv hu, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.diagonal_mul]
  rfl

/-- When `IsUnit (G.adjMatrix ℝ)`,
`IsPosPseudoInvertible (attachPendantPaths G (2 * k)) ↔ IsPosPseudoInvertible G`. -/
theorem isPosPseudoInvertible_attachPendantPaths_even_iff (G : SimpleGraph V)
    [DecidableRel G.Adj] (hu : IsUnit (G.adjMatrix ℝ)) (k : ℕ) :
    IsPosPseudoInvertible (attachPendantPaths G (2 * k)) ↔ IsPosPseudoInvertible G := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact iso_isPosPseudoInvertible_iff (attachPendantPathsZeroIso G)
  refine ⟨fun hpos ↦ ?_, fun hpos ↦ ?_⟩
  · obtain ⟨s, hs, hnn⟩ := isPosPseudoInvertible_iff.mp hpos
    exact isPosPseudoInvertible_iff.mpr ⟨s ∘ Sum.inr, hs.comp Sum.inr, fun u v ↦ by
      simpa only [pendantPathEven_inr_block G hk hu s u v] using hnn (Sum.inr u) (Sum.inr v)⟩
  · obtain ⟨s₀, hs₀, hBnn⟩ := isPosPseudoInvertible_iff.mp hpos
    obtain ⟨s, hs, hle⟩ := even_pseudoInvertible_aux G hu hk 0 (-1) (-1) (Or.inl rfl)
      (Or.inr rfl) (Or.inl ⟨rfl, rfl, rfl⟩) ⟨s₀, hs₀, fun u v ↦ by
        have h := hBnn u v
        rw [Matrix.IsUnit.pinv_eq_inv hu, Matrix.mul_diagonal, Matrix.diagonal_mul] at h
        linarith⟩
    exact isPosPseudoInvertible_iff.mpr ⟨s, hs, fun x y ↦ by linarith [hle x y]⟩

/-- When `IsUnit (G.adjMatrix ℝ)`,
`IsNegPseudoInvertible (attachPendantPaths G (2 * k)) ↔ IsNegPseudoInvertible G`. -/
theorem isNegPseudoInvertible_attachPendantPaths_even_iff (G : SimpleGraph V)
    [DecidableRel G.Adj] (hu : IsUnit (G.adjMatrix ℝ)) (k : ℕ) :
    IsNegPseudoInvertible (attachPendantPaths G (2 * k)) ↔ IsNegPseudoInvertible G := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact iso_isNegPseudoInvertible_iff (attachPendantPathsZeroIso G)
  refine ⟨fun hneg ↦ ?_, fun hneg ↦ ?_⟩
  · obtain ⟨s, hs, hnp⟩ := isNegPseudoInvertible_iff.mp hneg
    exact isNegPseudoInvertible_iff.mpr ⟨s ∘ Sum.inr, hs.comp Sum.inr, fun u v ↦ by
      simpa only [pendantPathEven_inr_block G hk hu s u v] using hnp (Sum.inr u) (Sum.inr v)⟩
  · obtain ⟨s₀, hs₀, hBnp⟩ := isNegPseudoInvertible_iff.mp hneg
    obtain ⟨s, hs, hle⟩ := even_pseudoInvertible_aux G hu hk 1 1 1 (Or.inr rfl)
      (Or.inl rfl) (Or.inr ⟨rfl, rfl, rfl⟩) ⟨s₀, hs₀, fun u v ↦ by
        have h := hBnp u v
        rw [Matrix.IsUnit.pinv_eq_inv hu, Matrix.mul_diagonal, Matrix.diagonal_mul] at h
        linarith⟩
    exact isNegPseudoInvertible_iff.mpr ⟨s, hs, fun x y ↦ by linarith [hle x y]⟩

/-- `attachPendantPaths G (2 * k)` is positively integrally invertible iff `G` is. -/
theorem isPosIntegrallyInvertible_attachPendantPaths_even_iff (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) :
    IsPosIntegrallyInvertible (attachPendantPaths G (2 * k)) ↔ IsPosIntegrallyInvertible G := by
  rw [isPosIntegrallyInvertible_iff, isPosIntegrallyInvertible_iff,
    isIntegrallyInvertible_attachPendantPaths_even_iff]
  exact and_congr_right fun hInt ↦
    isPosPseudoInvertible_attachPendantPaths_even_iff G hInt.isUnit_adjMatrix_real k

/-- `attachPendantPaths G (2 * k)` is negatively integrally invertible iff `G` is. -/
theorem isNegIntegrallyInvertible_attachPendantPaths_even_iff (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) :
    IsNegIntegrallyInvertible (attachPendantPaths G (2 * k)) ↔ IsNegIntegrallyInvertible G := by
  rw [isNegIntegrallyInvertible_iff, isNegIntegrallyInvertible_iff,
    isIntegrallyInvertible_attachPendantPaths_even_iff]
  exact and_congr_right fun hInt ↦
    isNegPseudoInvertible_attachPendantPaths_even_iff G hInt.isUnit_adjMatrix_real k

end PendantPathEven

/-! ### 6. Combined Pendant-Path Invertibility Theorem (`\label{graphpendantpathes}`) -/

section MainTheorem

/-- **Pendant-path invertibility and odd/even signability** for `attachPendantPaths G l`. -/
theorem graphpendantpathes {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hu : IsUnit (G.adjMatrix ℝ)) (l : ℕ) :
    IsUnit ((attachPendantPaths G l).adjMatrix ℝ) ∧
      (Odd l → IsNegIntegrallyInvertible (attachPendantPaths G l) ∧
        ((∃ s : V → ℝ, Discrepancy.IsSignVector s ∧
            ∀ i j, (Matrix.diagonal s * G.adjMatrix ℝ * Matrix.diagonal s) i j ≤ 0) →
          IsPosIntegrallyInvertible (attachPendantPaths G l))) ∧
      (Even l → ((IsPosPseudoInvertible G ↔ IsPosPseudoInvertible (attachPendantPaths G l)) ∧
        (IsNegPseudoInvertible G ↔ IsNegPseudoInvertible (attachPendantPaths G l)))) := by
  rcases Nat.even_or_odd l with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [← two_mul]
    exact ⟨(isUnit_adjMatrix_attachPendantPaths_even_iff G k).mpr hu,
      fun hodd ↦ absurd hodd (Nat.not_odd_iff_even.mpr ⟨k, two_mul k⟩),
      fun _ ↦ ⟨(isPosPseudoInvertible_attachPendantPaths_even_iff G hu k).symm,
        (isNegPseudoInvertible_attachPendantPaths_even_iff G hu k).symm⟩⟩
  · exact ⟨(isIntegrallyInvertible_attachPendantPaths_odd G k).isUnit_adjMatrix_real,
      fun _ ↦ ⟨isNegIntegrallyInvertible_attachPendantPaths_odd G k, fun hs ↦
        isPosIntegrallyInvertible_attachPendantPaths_odd_of_exists_sign G k hs⟩,
      fun heven ↦ absurd heven (Nat.not_even_iff_odd.mpr ⟨k, rfl⟩)⟩

end MainTheorem

end Papers.arxiv_2207_11563.Graph
