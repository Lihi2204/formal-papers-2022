module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sylvain Guillemot, "Alternative
   polynomial-time algorithm for Bipartite Matching", arXiv:2211.00711,
   https://arxiv.org/abs/2211.00711. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2211_00711.BergeLasVergnas

import Mathlib.Data.Finite.Sum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# The Hypergraph Matching Game `𝒢(H', v₀)` (Section 3.2)

This module formalizes Section 3.2 (`main.tex:259-325`) of Sylvain Guillemot,
*"Alternative polynomial-time algorithm for Bipartite Matching"* (`arXiv:2211.00711`).

## Main definitions

* `Papers.«arxiv-2211.00711».AugHyperNode`, `Papers.«arxiv-2211.00711».augHyperVerts`,
  `Papers.«arxiv-2211.00711».augHyperEdges`, and `Papers.«arxiv-2211.00711».augHyperGraph`:
  the augmented hypergraph `(H', v₀)` obtained by adding `v₀, v₁`, `e₀ = {v₀, v₁}`, and
  `f_v = {v₁, v}` for each `v ∈ U` (`main.tex:264`).
* `Papers.«arxiv-2211.00711».IsHyperPlay`, `Papers.«arxiv-2211.00711».IsHyperLegalMove`,
  `Papers.«arxiv-2211.00711».HyperPlayer1HasWinningStrategy`, and
  `Papers.«arxiv-2211.00711».HyperPlayer2HasWinningStrategy`: the two-player strong-path game
  `𝒢(H', v₀)` (`main.tex:265`).
* `Papers.«arxiv-2211.00711».sigmaNeighbors` and `Papers.«arxiv-2211.00711».HyperAssignment`:
  an assignment `(R, σ)` for `(H', v₀)` satisfying `(C₁)`–`(C₃)` (`main.tex:267-272`).
* `Papers.«arxiv-2211.00711».IsCompatiblePlay` and `Papers.«arxiv-2211.00711».IsDualCompatiblePlay`:
  compatibility of a play with `(R, σ)` (`main.tex:273`).

## Main results

* `Papers.«arxiv-2211.00711».not_both_hyper_winning_strategies`: on a finite hypergraph, Player 1
  and Player 2 cannot both have winning strategies in `𝒢(H', v₀)`.
* `Papers.«arxiv-2211.00711».lem3` and `Papers.«arxiv-2211.00711».lem3_dual` (`\label{lem3}`,
  `main.tex:278-279`): sharply repaired strong-path extension lemma (with `v_{k+1} ∈ A.R` and
  `N_{H'}(e_k)`).
-/

public section

namespace Papers.arxiv_2211_00711

section AugmentedHypergraph

variable {W : Type*}

/-- Nodes of the augmented hypergraph `H'` (`main.tex:264`): original elements `orig w`, added
hypervertices `v₀, v₁`, added hyperedge `e₀`, and added hyperedges `f u` for `u ∈ U`. -/
inductive AugHyperNode (W : Type*) (U : Set W)
  | orig (w : W) : AugHyperNode W U
  | v₀ : AugHyperNode W U
  | v₁ : AugHyperNode W U
  | e₀ : AugHyperNode W U
  | f (u : U) : AugHyperNode W U

/-- Explicit equivalence `AugHyperNode W U ≃ W ⊕ (Fin 3 ⊕ U)` witnessing finiteness. -/
private def augHyperNodeEquiv (W : Type*) (U : Set W) :
    AugHyperNode W U ≃ W ⊕ (Fin 3 ⊕ U) where
  toFun
    | .orig w => .inl w
    | .v₀ => .inr (.inl 0)
    | .v₁ => .inr (.inl 1)
    | .e₀ => .inr (.inl 2)
    | .f u => .inr (.inr u)
  invFun
    | .inl w => .orig w
    | .inr (.inl ⟨0, _⟩) => .v₀
    | .inr (.inl ⟨1, _⟩) => .v₁
    | .inr (.inl ⟨2, _⟩) => .e₀
    | .inr (.inr u) => .f u
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with w | (⟨i, hi⟩ | u)
    · rfl
    · interval_cases i <;> rfl
    · rfl

instance [Finite W] {U : Set W} : Finite (AugHyperNode W U) :=
  Finite.of_equiv _ (augHyperNodeEquiv W U).symm

/-- Hypervertex set `V' = V ∪ {v₀, v₁}` of `H'` (`main.tex:264`). -/
def augHyperVerts (V U : Set W) : Set (AugHyperNode W U) :=
  {x | match x with
    | .orig w => w ∈ V
    | .v₀ | .v₁ => True
    | .e₀ | .f _ => False}

/-- Hyperedge set `E' = E ∪ {e₀} ∪ {f_u | u ∈ U}` of `H'` (`main.tex:264`). -/
def augHyperEdges (E U : Set W) : Set (AugHyperNode W U) :=
  {x | match x with
    | .orig w => w ∈ E
    | .e₀ | .f _ => True
    | .v₀ | .v₁ => False}

@[simp] theorem mem_augHyperVerts_orig {V U : Set W} {w : W} :
    AugHyperNode.orig (U := U) w ∈ augHyperVerts V U ↔ w ∈ V := Iff.rfl

@[simp] theorem mem_augHyperVerts_v₀ {V U : Set W} :
    AugHyperNode.v₀ ∈ augHyperVerts V U := trivial

@[simp] theorem mem_augHyperVerts_v₁ {V U : Set W} :
    AugHyperNode.v₁ ∈ augHyperVerts V U := trivial

@[simp] theorem notMem_augHyperVerts_e₀ {V U : Set W} :
    AugHyperNode.e₀ ∉ augHyperVerts V U := id

@[simp] theorem notMem_augHyperVerts_f {V U : Set W} (u : U) :
    AugHyperNode.f u ∉ augHyperVerts V U := id

@[simp] theorem mem_augHyperEdges_orig {E U : Set W} {w : W} :
    AugHyperNode.orig (U := U) w ∈ augHyperEdges E U ↔ w ∈ E := Iff.rfl

@[simp] theorem mem_augHyperEdges_e₀ {E U : Set W} :
    AugHyperNode.e₀ ∈ augHyperEdges E U := trivial

@[simp] theorem mem_augHyperEdges_f {E U : Set W} (u : U) :
    AugHyperNode.f u ∈ augHyperEdges E U := trivial

@[simp] theorem notMem_augHyperEdges_v₀ {E U : Set W} :
    AugHyperNode.v₀ ∉ augHyperEdges E U := id

@[simp] theorem notMem_augHyperEdges_v₁ {E U : Set W} :
    AugHyperNode.v₁ ∉ augHyperEdges E U := id

/-- Adjacency predicate for the augmented hypergraph `H'` (`main.tex:264`). -/
private def augHyperAdj (H : SimpleGraph W) (U : Set W) :
    AugHyperNode W U → AugHyperNode W U → Prop
  | .orig w₁, .orig w₂ => H.Adj w₁ w₂
  | .v₀, .e₀ => True
  | .e₀, .v₀ => True
  | .v₁, .e₀ => True
  | .e₀, .v₁ => True
  | .v₁, .f _ => True
  | .f _, .v₁ => True
  | .orig w, .f u => w = u.1
  | .f u, .orig w => w = u.1
  | _, _ => False

/-- The augmented hypergraph `H'` (`main.tex:264`) obtained from `H` and `U` by adding hypervertices
`v₀, v₁`, hyperedge `e₀ = {v₀, v₁}`, and hyperedges `f_v = {v₁, v}` for `v ∈ U`. -/
def augHyperGraph (H : SimpleGraph W) (U : Set W) : SimpleGraph (AugHyperNode W U) where
  Adj := augHyperAdj H U
  symm := ⟨fun x y h ↦ by
    cases x <;> cases y <;> simp only [augHyperAdj] at h ⊢ <;>
      first | exact h | exact h.symm⟩
  loopless := ⟨fun x h ↦ by
    cases x <;> simp only [augHyperAdj] at h
    exact H.loopless.irrefl _ h⟩

@[simp] theorem augHyperGraph_adj_orig_orig (H : SimpleGraph W) (U : Set W) (w₁ w₂ : W) :
    (augHyperGraph H U).Adj (.orig w₁) (.orig w₂) ↔ H.Adj w₁ w₂ := Iff.rfl

@[simp] theorem augHyperGraph_adj_v₀_e₀ (H : SimpleGraph W) (U : Set W) :
    (augHyperGraph H U).Adj .v₀ .e₀ := trivial

@[simp] theorem augHyperGraph_adj_e₀_v₀ (H : SimpleGraph W) (U : Set W) :
    (augHyperGraph H U).Adj .e₀ .v₀ := trivial

@[simp] theorem augHyperGraph_adj_v₁_e₀ (H : SimpleGraph W) (U : Set W) :
    (augHyperGraph H U).Adj .v₁ .e₀ := trivial

@[simp] theorem augHyperGraph_adj_e₀_v₁ (H : SimpleGraph W) (U : Set W) :
    (augHyperGraph H U).Adj .e₀ .v₁ := trivial

@[simp] theorem augHyperGraph_adj_v₁_f (H : SimpleGraph W) (U : Set W) (u : U) :
    (augHyperGraph H U).Adj .v₁ (.f u) := trivial

@[simp] theorem augHyperGraph_adj_f_v₁ (H : SimpleGraph W) (U : Set W) (u : U) :
    (augHyperGraph H U).Adj (.f u) .v₁ := trivial

@[simp] theorem augHyperGraph_adj_orig_f (H : SimpleGraph W) (U : Set W) (w : W) (u : U) :
    (augHyperGraph H U).Adj (.orig w) (.f u) ↔ w = u.1 := Iff.rfl

@[simp] theorem augHyperGraph_adj_f_orig (H : SimpleGraph W) (U : Set W) (u : U) (w : W) :
    (augHyperGraph H U).Adj (.f u) (.orig w) ↔ w = u.1 := Iff.rfl

/-- `e₀` is the unique neighbor of `v₀` in `H'`. -/
theorem augHyperGraph_adj_v₀_iff {H : SimpleGraph W} {U : Set W} {x : AugHyperNode W U} :
    (augHyperGraph H U).Adj .v₀ x ↔ x = .e₀ := by
  cases x <;> simp [augHyperGraph, augHyperAdj]

/-- `N_{H'}(e₀) = {v₀, v₁}`. -/
theorem augHyperGraph_adj_e₀_iff {H : SimpleGraph W} {U : Set W} {x : AugHyperNode W U} :
    (augHyperGraph H U).Adj .e₀ x ↔ x = .v₀ ∨ x = .v₁ := by
  cases x <;> simp [augHyperGraph, augHyperAdj]

/-- `N_{H'}(f_u) = {v₁, orig u}`. -/
theorem augHyperGraph_adj_f_iff {H : SimpleGraph W} {U : Set W} {u : U}
    {x : AugHyperNode W U} :
    (augHyperGraph H U).Adj (.f u) x ↔ x = .v₁ ∨ x = .orig u.1 := by
  cases x <;> simp [augHyperGraph, augHyperAdj]

/-- `N_{H'}(v₁) = {e₀} ∪ {f_u | u ∈ U}`. -/
theorem augHyperGraph_adj_v₁_iff {H : SimpleGraph W} {U : Set W} {x : AugHyperNode W U} :
    (augHyperGraph H U).Adj .v₁ x ↔ x = .e₀ ∨ ∃ u : U, x = .f u := by
  cases x <;> simp [augHyperGraph, augHyperAdj]

/-- Neighbors of `orig w` in `H'`. -/
theorem augHyperGraph_adj_orig_iff {H : SimpleGraph W} {U : Set W} {w : W}
    {x : AugHyperNode W U} :
    (augHyperGraph H U).Adj (.orig w) x ↔
      (∃ w', x = .orig w' ∧ H.Adj w w') ∨ (∃ u : U, x = .f u ∧ w = u.1) := by
  cases x <;> simp [augHyperGraph, augHyperAdj]

/-- If `H` is bipartite with bipartition `(V, E)` and `U ⊆ V`, then `H'` is bipartite with
bipartition `(augHyperVerts V U, augHyperEdges E U)`. -/
theorem augHyperGraph_isBipartiteWith {H : SimpleGraph W} {V E U : Set W}
    (hH : H.IsBipartiteWith V E) (hUV : U ⊆ V) :
    (augHyperGraph H U).IsBipartiteWith (augHyperVerts V U) (augHyperEdges E U) where
  disjoint := by
    rw [Set.disjoint_left]
    intro x hxV hxE
    cases x with
    | orig w => exact Set.disjoint_left.mp hH.disjoint hxV hxE
    | v₀ => exact hxE
    | v₁ => exact hxE
    | e₀ => exact hxV
    | f u => exact hxV
  mem_of_adj x y hxy := by
    cases x <;> cases y <;> simp only [augHyperGraph, augHyperAdj] at hxy
    · exact hH.mem_of_adj hxy
    · left; exact ⟨hUV (hxy ▸ ‹U›.2), trivial⟩
    · left; exact ⟨trivial, trivial⟩
    · left; exact ⟨trivial, trivial⟩
    · left; exact ⟨trivial, trivial⟩
    · right; exact ⟨trivial, trivial⟩
    · right; exact ⟨trivial, trivial⟩
    · right; exact ⟨trivial, hUV (hxy ▸ ‹U›.2)⟩
    · right; exact ⟨trivial, trivial⟩

end AugmentedHypergraph

section HypergraphGameDefs

variable {W : Type*}

/-- Flatten a sequence of `(hypervertex, hyperedge)` pairs `[(v₀, e₀), ..., (v_k, e_k)]` into
the alternating node sequence `[v₀, e₀, ..., v_k, e_k]` (`main.tex:265`). -/
def flattenHyperPlay {α : Type*} (P : List (α × α)) : List α :=
  P.flatMap fun p ↦ [p.1, p.2]

@[simp] theorem flattenHyperPlay_nil {α : Type*} :
    flattenHyperPlay ([] : List (α × α)) = [] := by
  simp [flattenHyperPlay]

@[simp] theorem flattenHyperPlay_cons {α : Type*} (p : α × α) (P : List (α × α)) :
    flattenHyperPlay (p :: P) = p.1 :: p.2 :: flattenHyperPlay P := by
  simp [flattenHyperPlay]

@[simp] theorem flattenHyperPlay_append {α : Type*} (P Q : List (α × α)) :
    flattenHyperPlay (P ++ Q) = flattenHyperPlay P ++ flattenHyperPlay Q := by
  simp [flattenHyperPlay]

@[simp] theorem flattenHyperPlay_length {α : Type*} (P : List (α × α)) :
    (flattenHyperPlay P).length = 2 * P.length := by
  induction P with
  | nil => simp
  | cons p P ih => simp [ih]; omega

/-- Even-indexed entry of `flattenHyperPlay P` is the first component `P[i].1`. -/
theorem flattenHyperPlay_getElem_even {α : Type*} (P : List (α × α)) (i : ℕ)
    (hi : i < P.length) :
    (flattenHyperPlay P)[2 * i]'(by simp; omega) = P[i].1 := by
  induction P generalizing i with
  | nil => simp at hi
  | cons p P ih =>
    cases i with
    | zero => rfl
    | succ r =>
      have hr : r < P.length := by simpa using hi
      simpa [Nat.mul_succ, Nat.add_assoc] using ih r hr

/-- Odd-indexed entry of `flattenHyperPlay P` is the second component `P[i].2`. -/
theorem flattenHyperPlay_getElem_odd {α : Type*} (P : List (α × α)) (i : ℕ)
    (hi : i < P.length) :
    (flattenHyperPlay P)[2 * i + 1]'(by simp; omega) = P[i].2 := by
  induction P generalizing i with
  | nil => simp at hi
  | cons p P ih =>
    cases i with
    | zero => rfl
    | succ r =>
      have hr : r < P.length := by simpa using hi
      simpa [Nat.mul_succ, Nat.add_assoc] using ih r hr

/-- Any entry `t` of `flattenHyperPlay P` equals `P[t/2].1` (even `t`) or `P[t/2].2` (odd `t`). -/
theorem flattenHyperPlay_getElem_eq {α : Type*} (P : List (α × α)) (t : ℕ)
    (ht : t < (flattenHyperPlay P).length) :
    (t % 2 = 0 → (flattenHyperPlay P)[t]'ht =
      (P[t / 2]'(by rw [flattenHyperPlay_length] at ht; omega)).1) ∧
    (t % 2 = 1 → (flattenHyperPlay P)[t]'ht =
      (P[t / 2]'(by rw [flattenHyperPlay_length] at ht; omega)).2) := by
  have hdiv : t / 2 < P.length := by rw [flattenHyperPlay_length] at ht; omega
  constructor
  · intro hev
    have h1 := flattenHyperPlay_getElem_even P (t / 2) hdiv
    have hEq : (⟨t, ht⟩ : Fin (flattenHyperPlay P).length) =
        ⟨2 * (t / 2), by rw [flattenHyperPlay_length]; omega⟩ := Fin.ext (by dsimp only; omega)
    exact (congrArg (fun idx : Fin (flattenHyperPlay P).length ↦ (flattenHyperPlay P)[idx])
      hEq).trans h1
  · intro hodd
    have h1 := flattenHyperPlay_getElem_odd P (t / 2) hdiv
    have hEq : (⟨t, ht⟩ : Fin (flattenHyperPlay P).length) =
        ⟨2 * (t / 2) + 1, by rw [flattenHyperPlay_length]; omega⟩ := Fin.ext (by dsimp only; omega)
    exact (congrArg (fun idx : Fin (flattenHyperPlay P).length ↦ (flattenHyperPlay P)[idx])
      hEq).trans h1

/-- A play of `𝒢(H', v₀)` is a sequence `P = v₀ e₀ ... v_k e_k` with `v_i ∈ V'`, `e_i ∈ E'`,
starting at `(v₀, e₀)`, whose flattened sequence is a strong path in `H'` (`main.tex:265`). -/
def IsHyperPlay (H : SimpleGraph W) (V E U : Set W)
    (P : List (AugHyperNode W U × AugHyperNode W U)) : Prop :=
  P.head? = some (.v₀, .e₀) ∧
  (∀ p ∈ P, p.1 ∈ augHyperVerts V U ∧ p.2 ∈ augHyperEdges E U) ∧
  IsStrongPath (augHyperGraph H U) (flattenHyperPlay P)

theorem isHyperPlay_iff {H : SimpleGraph W} {V E U : Set W}
    {P : List (AugHyperNode W U × AugHyperNode W U)} :
    IsHyperPlay H V E U P ↔
      P.head? = some (.v₀, .e₀) ∧
      (∀ p ∈ P, p.1 ∈ augHyperVerts V U ∧ p.2 ∈ augHyperEdges E U) ∧
      IsStrongPath (augHyperGraph H U) (flattenHyperPlay P) :=
  Iff.rfl

/-- Every play of `𝒢(H', v₀)` is nonempty. -/
theorem IsHyperPlay.length_pos {H : SimpleGraph W} {V E U : Set W}
    {P : List (AugHyperNode W U × AugHyperNode W U)} (hP : IsHyperPlay H V E U P) :
    0 < P.length := by
  rcases hP with ⟨hhead, _⟩
  cases P with
  | nil => simp at hhead
  | cons _ _ => simp

/-- The initial play `[(v₀, e₀)]` is always a valid play of `𝒢(H', v₀)`. -/
theorem isHyperPlay_initial (H : SimpleGraph W) (V E U : Set W) :
    IsHyperPlay H V E U [(.v₀, .e₀)] := by
  refine ⟨rfl, ?_, isStrongPath_iff.mpr ⟨?_, ?_⟩⟩
  · intro p hp
    rw [List.mem_singleton.mp hp]
    exact ⟨trivial, trivial⟩
  · simp [flattenHyperPlay]
  · intro i j
    have hi := i.isLt
    have hj := j.isLt
    simp only [flattenHyperPlay, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.length_cons, List.length_nil] at hi hj
    rcases i with ⟨i, hi'⟩
    rcases j with ⟨j, hj'⟩
    interval_cases i <;> interval_cases j <;> simp [flattenHyperPlay]

/-- A move `(v, e)` is legal from play `P` iff `v ∈ V'`, `e ∈ E'`, and `P v e` is a strong path
in `H'` (`main.tex:265`). -/
def IsHyperLegalMove (H : SimpleGraph W) (V E U : Set W)
    (P : List (AugHyperNode W U × AugHyperNode W U))
    (v e : AugHyperNode W U) : Prop :=
  v ∈ augHyperVerts V U ∧ e ∈ augHyperEdges E U ∧
  IsStrongPath (augHyperGraph H U) (flattenHyperPlay (P ++ [(v, e)]))

theorem isHyperLegalMove_iff {H : SimpleGraph W} {V E U : Set W}
    {P : List (AugHyperNode W U × AugHyperNode W U)} {v e : AugHyperNode W U} :
    IsHyperLegalMove H V E U P v e ↔
      v ∈ augHyperVerts V U ∧ e ∈ augHyperEdges E U ∧
      IsStrongPath (augHyperGraph H U) (flattenHyperPlay (P ++ [(v, e)])) :=
  Iff.rfl

/-- Appending a legal move to a valid play yields a valid play. -/
theorem IsHyperPlay.append_legal {H : SimpleGraph W} {V E U : Set W}
    {P : List (AugHyperNode W U × AugHyperNode W U)} {v e : AugHyperNode W U}
    (hP : IsHyperPlay H V E U P) (hmov : IsHyperLegalMove H V E U P v e) :
    IsHyperPlay H V E U (P ++ [(v, e)]) := by
  rcases hP with ⟨hhead, hmem, _⟩
  rcases hmov with ⟨hv, he, hsp⟩
  refine ⟨?_, ?_, hsp⟩
  · cases P with
    | nil => simp at hhead
    | cons a l => simpa using hhead
  · intro p hp
    rcases List.mem_append.mp hp with hpP | hpeq
    · exact hmem p hpP
    · rw [List.mem_singleton.mp hpeq]; exact ⟨hv, he⟩

/-- Plays reachable in `𝒢(H', v₀)` when Player 1 follows strategy `f` and Player 2 makes arbitrary
legal moves. Player 1 moves when `k = P.length - 1` is even (`k - 1 ≡ 1 (mod 2)`). -/
inductive HyperPlayer1Reachable (H : SimpleGraph W) (V E U : Set W)
    (f : List (AugHyperNode W U × AugHyperNode W U) →
      Option (AugHyperNode W U × AugHyperNode W U)) :
    List (AugHyperNode W U × AugHyperNode W U) → Prop
  | base : HyperPlayer1Reachable H V E U f [(.v₀, .e₀)]
  | p1_step {P} {v e} :
      HyperPlayer1Reachable H V E U f P → (P.length - 1) % 2 = 0 →
      f P = some (v, e) → IsHyperLegalMove H V E U P v e →
      HyperPlayer1Reachable H V E U f (P ++ [(v, e)])
  | p2_step {P} {v e} :
      HyperPlayer1Reachable H V E U f P → (P.length - 1) % 2 = 1 →
      IsHyperLegalMove H V E U P v e →
      HyperPlayer1Reachable H V E U f (P ++ [(v, e)])

/-- Plays reachable in `𝒢(H', v₀)` when Player 2 follows strategy `f` and Player 1 makes arbitrary
legal moves. Player 2 moves when `k = P.length - 1` is odd (`k - 1 ≡ 2 (mod 2)`). -/
inductive HyperPlayer2Reachable (H : SimpleGraph W) (V E U : Set W)
    (f : List (AugHyperNode W U × AugHyperNode W U) →
      Option (AugHyperNode W U × AugHyperNode W U)) :
    List (AugHyperNode W U × AugHyperNode W U) → Prop
  | base : HyperPlayer2Reachable H V E U f [(.v₀, .e₀)]
  | p1_step {P} {v e} :
      HyperPlayer2Reachable H V E U f P → (P.length - 1) % 2 = 0 →
      IsHyperLegalMove H V E U P v e →
      HyperPlayer2Reachable H V E U f (P ++ [(v, e)])
  | p2_step {P} {v e} :
      HyperPlayer2Reachable H V E U f P → (P.length - 1) % 2 = 1 →
      f P = some (v, e) → IsHyperLegalMove H V E U P v e →
      HyperPlayer2Reachable H V E U f (P ++ [(v, e)])

/-- Every play reachable under a Player 1 strategy is a valid play of `𝒢(H', v₀)`. -/
theorem HyperPlayer1Reachable.isHyperPlay {H : SimpleGraph W} {V E U : Set W}
    {f P} (h : HyperPlayer1Reachable H V E U f P) : IsHyperPlay H V E U P := by
  induction h with
  | base => exact isHyperPlay_initial H V E U
  | p1_step _ _ _ hmov ih => exact ih.append_legal hmov
  | p2_step _ _ hmov ih => exact ih.append_legal hmov

/-- Every play reachable under a Player 2 strategy is a valid play of `𝒢(H', v₀)`. -/
theorem HyperPlayer2Reachable.isHyperPlay {H : SimpleGraph W} {V E U : Set W}
    {f P} (h : HyperPlayer2Reachable H V E U f P) : IsHyperPlay H V E U P := by
  induction h with
  | base => exact isHyperPlay_initial H V E U
  | p1_step _ _ hmov ih => exact ih.append_legal hmov
  | p2_step _ _ _ hmov ih => exact ih.append_legal hmov

/-- Strategy `f` is a winning strategy for Player 1 in `𝒢(H', v₀)`. -/
def IsHyperPlayer1WinningStrategy (H : SimpleGraph W) (V E U : Set W)
    (f : List (AugHyperNode W U × AugHyperNode W U) →
      Option (AugHyperNode W U × AugHyperNode W U)) : Prop :=
  ∀ P, HyperPlayer1Reachable H V E U f P → (P.length - 1) % 2 = 0 →
    ∃ v e, f P = some (v, e) ∧ IsHyperLegalMove H V E U P v e

/-- Strategy `f` is a winning strategy for Player 2 in `𝒢(H', v₀)`. -/
def IsHyperPlayer2WinningStrategy (H : SimpleGraph W) (V E U : Set W)
    (f : List (AugHyperNode W U × AugHyperNode W U) →
      Option (AugHyperNode W U × AugHyperNode W U)) : Prop :=
  ∀ P, HyperPlayer2Reachable H V E U f P → (P.length - 1) % 2 = 1 →
    ∃ v e, f P = some (v, e) ∧ IsHyperLegalMove H V E U P v e

/-- Player 1 has a winning strategy in `𝒢(H', v₀)`. -/
def HyperPlayer1HasWinningStrategy (H : SimpleGraph W) (V E U : Set W) : Prop :=
  ∃ f, IsHyperPlayer1WinningStrategy H V E U f

/-- Player 2 has a winning strategy in `𝒢(H', v₀)`. -/
def HyperPlayer2HasWinningStrategy (H : SimpleGraph W) (V E U : Set W) : Prop :=
  ∃ f, IsHyperPlayer2WinningStrategy H V E U f

/-- Introduction lemma for `HyperPlayer1HasWinningStrategy`. -/
theorem hyperPlayer1HasWinningStrategy_of {H : SimpleGraph W} {V E U : Set W}
    (f : List (AugHyperNode W U × AugHyperNode W U) →
      Option (AugHyperNode W U × AugHyperNode W U))
    (hf : ∀ P, HyperPlayer1Reachable H V E U f P → (P.length - 1) % 2 = 0 →
      ∃ v e, f P = some (v, e) ∧ IsHyperLegalMove H V E U P v e) :
    HyperPlayer1HasWinningStrategy H V E U :=
  ⟨f, hf⟩

/-- Introduction lemma for `HyperPlayer2HasWinningStrategy`. -/
theorem hyperPlayer2HasWinningStrategy_of {H : SimpleGraph W} {V E U : Set W}
    (f : List (AugHyperNode W U × AugHyperNode W U) →
      Option (AugHyperNode W U × AugHyperNode W U))
    (hf : ∀ P, HyperPlayer2Reachable H V E U f P → (P.length - 1) % 2 = 1 →
      ∃ v e, f P = some (v, e) ∧ IsHyperLegalMove H V E U P v e) :
    HyperPlayer2HasWinningStrategy H V E U :=
  ⟨f, hf⟩

/-- On a finite hypergraph, Player 1 and Player 2 cannot both have winning strategies in
`𝒢(H', v₀)`. -/
theorem not_both_hyper_winning_strategies [Finite W] {H : SimpleGraph W} {V E U : Set W} :
    ¬ (HyperPlayer1HasWinningStrategy H V E U ∧ HyperPlayer2HasWinningStrategy H V E U) := by
  have _ : Fintype (AugHyperNode W U) := Fintype.ofFinite (AugHyperNode W U)
  rintro ⟨⟨f₁, hf₁⟩, ⟨f₂, hf₂⟩⟩
  have hbuild : ∀ m : ℕ, ∃ P, P.length = m + 1 ∧
      HyperPlayer1Reachable H V E U f₁ P ∧ HyperPlayer2Reachable H V E U f₂ P := by
    intro m
    induction m with
    | zero => exact ⟨[(.v₀, .e₀)], rfl, .base, .base⟩
    | succ m ih =>
      rcases ih with ⟨P, hlen, hr₁, hr₂⟩
      by_cases hpar : m % 2 = 0
      · have hpar' : (P.length - 1) % 2 = 0 := by omega
        obtain ⟨v, e, hfv, hmov⟩ := hf₁ P hr₁ hpar'
        refine ⟨P ++ [(v, e)], by simp [hlen], .p1_step hr₁ hpar' hfv hmov,
          .p1_step hr₂ hpar' hmov⟩
      · have hpar' : (P.length - 1) % 2 = 1 := by omega
        obtain ⟨v, e, hfv, hmov⟩ := hf₂ P hr₂ hpar'
        refine ⟨P ++ [(v, e)], by simp [hlen], .p2_step hr₁ hpar' hmov,
          .p2_step hr₂ hpar' hfv hmov⟩
  obtain ⟨P, hlen, hr₁, _⟩ := hbuild (Fintype.card (AugHyperNode W U))
  have hnodup : (flattenHyperPlay P).Nodup := (isStrongPath_iff.mp hr₁.isHyperPlay.2.2).1
  have hle : (flattenHyperPlay P).length ≤ Fintype.card (AugHyperNode W U) :=
    hnodup.length_le_card
  rw [flattenHyperPlay_length, hlen] at hle
  omega

end HypergraphGameDefs

section HyperAssignmentDefs

variable {W : Type*}

/-- `N_σ(u) = { v ∈ V' \ {u} | ∃ e, σ v = some e ∧ H'.Adj e u }` (`main.tex:267`). -/
def sigmaNeighbors (H : SimpleGraph W) (V U : Set W)
    (σ : AugHyperNode W U → Option (AugHyperNode W U))
    (u : AugHyperNode W U) : Set (AugHyperNode W U) :=
  {v | v ∈ augHyperVerts V U ∧ v ≠ u ∧ ∃ e, σ v = some e ∧ (augHyperGraph H U).Adj e u}

theorem mem_sigmaNeighbors {H : SimpleGraph W} {V U : Set W}
    {σ : AugHyperNode W U → Option (AugHyperNode W U)} {u v : AugHyperNode W U} :
    v ∈ sigmaNeighbors H V U σ u ↔
      v ∈ augHyperVerts V U ∧ v ≠ u ∧ ∃ e, σ v = some e ∧ (augHyperGraph H U).Adj e u :=
  Iff.rfl

/-- An assignment `(R, σ)` for `(H', v₀)` satisfying conditions `(C₁)`–`(C₃)`
(`main.tex:267-272`). -/
@[ext]
structure HyperAssignment (H : SimpleGraph W) (V E U : Set W) where
  /-- Reachable hypervertex set `R ⊆ V'`. -/
  R : Set (AugHyperNode W U)
  /-- Strategy map `σ : V' → E' ∪ {⊥}` (`none` denotes `⊥`). -/
  σ : AugHyperNode W U → Option (AugHyperNode W U)
  /-- `R ⊆ V'`. -/
  R_sub : R ⊆ augHyperVerts V U
  /-- `v₀ ∈ R`. -/
  v₀_mem : AugHyperNode.v₀ ∈ R
  /-- `σ` maps hypervertices in `V'` into `E' ∪ {⊥}`. -/
  σ_mem : ∀ v ∈ augHyperVerts V U, ∀ e, σ v = some e → e ∈ augHyperEdges E U
  /-- `(C₁)`: for `v ∈ R`, if `σ v = some e` then `e ∈ N_{H'}(v)` and every
  `u ∈ N_{H'}(e) \ {v}` satisfies `u ∈ R` and `σ u = none`. -/
  c1 : ∀ v ∈ R, ∀ e, σ v = some e →
    (augHyperGraph H U).Adj v e ∧
    ∀ u, (augHyperGraph H U).Adj e u → u ≠ v → u ∈ R ∧ σ u = none
  /-- `(C₂)`: for `v ∈ R`, if `σ v = none` then for every `e ∈ N_{H'}(v)` there exists
  `u ∈ N_{H'}(e)` with `u ∈ R` and `σ u ≠ none`. -/
  c2 : ∀ v ∈ R, σ v = none → ∀ e, (augHyperGraph H U).Adj v e →
    ∃ u, (augHyperGraph H U).Adj e u ∧ u ∈ R ∧ σ u ≠ none
  /-- `(C₃)` (uniqueness): for every `v ∈ R`, `|N_σ(v)| ≤ 1`. -/
  c3_card : ∀ v ∈ R, (sigmaNeighbors H V U σ v).Subsingleton
  /-- `(C₃)` (initial vertex): `N_σ(v₀) = ∅`. -/
  c3_v₀ : sigmaNeighbors H V U σ .v₀ = ∅

/-- In a hypergraph assignment, `|N_σ(v)| ≤ 1` in `Set.ncard` form for every `v ∈ R`. -/
theorem HyperAssignment.sigmaNeighbors_ncard_le_one {H : SimpleGraph W} {V E U : Set W}
    (A : HyperAssignment H V E U) {v : AugHyperNode W U} (hv : v ∈ A.R) :
    (sigmaNeighbors H V U A.σ v).ncard ≤ 1 := by
  have _ : Finite (sigmaNeighbors H V U A.σ v) := (A.c3_card v hv).finite.to_subtype
  exact Set.ncard_le_one_iff_subsingleton.mpr (A.c3_card v hv)

/-- Compatibility of a play `P = v₀ e₀ ... v_k e_k` with an assignment `(R, σ)` having
`σ(v₀) = ⊥` (`main.tex:273`): odd `i` have `e_i = σ(v_i)`, even `i` have `σ(v_i) = ⊥`, all
`v_i ∈ R`, and `P` is a strong path in `H'`. -/
def IsCompatiblePlay (H : SimpleGraph W) (V E U : Set W)
    (A : HyperAssignment H V E U) (P : List (AugHyperNode W U × AugHyperNode W U)) : Prop :=
  IsHyperPlay H V E U P ∧
  (∀ i (hi : i < P.length), P[i].1 ∈ A.R) ∧
  (∀ i (hi : i < P.length), i % 2 = 1 → A.σ P[i].1 = some P[i].2) ∧
  (∀ i (hi : i < P.length), i % 2 = 0 → A.σ P[i].1 = none)

theorem isCompatiblePlay_iff {H : SimpleGraph W} {V E U : Set W}
    {A : HyperAssignment H V E U} {P : List (AugHyperNode W U × AugHyperNode W U)} :
    IsCompatiblePlay H V E U A P ↔
      IsHyperPlay H V E U P ∧
      (∀ i (hi : i < P.length), P[i].1 ∈ A.R) ∧
      (∀ i (hi : i < P.length), i % 2 = 1 → A.σ P[i].1 = some P[i].2) ∧
      (∀ i (hi : i < P.length), i % 2 = 0 → A.σ P[i].1 = none) :=
  Iff.rfl

/-- Dual compatibility of a play `P = v₀ e₀ ... v_k e_k` with an assignment `(R, σ)` having
`σ(v₀) ≠ ⊥` (`main.tex:298`): even `i` have `e_i = σ(v_i)`, odd `i` have `σ(v_i) = ⊥`, all
`v_i ∈ R`, and `P` is a strong path in `H'`. -/
def IsDualCompatiblePlay (H : SimpleGraph W) (V E U : Set W)
    (A : HyperAssignment H V E U) (P : List (AugHyperNode W U × AugHyperNode W U)) : Prop :=
  IsHyperPlay H V E U P ∧
  (∀ i (hi : i < P.length), P[i].1 ∈ A.R) ∧
  (∀ i (hi : i < P.length), i % 2 = 0 → A.σ P[i].1 = some P[i].2) ∧
  (∀ i (hi : i < P.length), i % 2 = 1 → A.σ P[i].1 = none)

theorem isDualCompatiblePlay_iff {H : SimpleGraph W} {V E U : Set W}
    {A : HyperAssignment H V E U} {P : List (AugHyperNode W U × AugHyperNode W U)} :
    IsDualCompatiblePlay H V E U A P ↔
      IsHyperPlay H V E U P ∧
      (∀ i (hi : i < P.length), P[i].1 ∈ A.R) ∧
      (∀ i (hi : i < P.length), i % 2 = 0 → A.σ P[i].1 = some P[i].2) ∧
      (∀ i (hi : i < P.length), i % 2 = 1 → A.σ P[i].1 = none) :=
  Iff.rfl

end HyperAssignmentDefs

section Lemma3

variable {W : Type*}

/-- Unified strong-path extension lemma covering both parities (`b = 0` for `lem3` and `b = 1`
for `lem3_dual`). -/
private theorem lem3_unified {H : SimpleGraph W} {V E U : Set W}
    (hH : H.IsBipartiteWith V E) (hBal : IsBalanced H) (hUV : U ⊆ V)
    (A : HyperAssignment H V E U) (b : ℕ)
    {P : List (AugHyperNode W U × AugHyperNode W U)}
    (hP_play : IsHyperPlay H V E U P)
    (hR : ∀ i (hi : i < P.length), P[i].1 ∈ A.R)
    (hpar_eq : ∀ i (hi : i < P.length), i % 2 = b → A.σ P[i].1 = none)
    (hpar_ne : ∀ i (hi : i < P.length), i % 2 ≠ b → A.σ P[i].1 = some P[i].2)
    (hk_par : (P.length - 1) % 2 = b)
    {vn en : AugHyperNode W U}
    (hv_adj : (augHyperGraph H U).Adj (P[P.length - 1]'(by have := hP_play.length_pos; omega)).2 vn)
    (hv_ne_vk : vn ≠ (P[P.length - 1]'(by have := hP_play.length_pos; omega)).1)
    (hv_R : vn ∈ A.R)
    (hσv : A.σ vn = some en) :
    IsHyperLegalMove H V E U P vn en := by
  classical
  set H' := augHyperGraph H U
  set V' := augHyperVerts V U
  set E' := augHyperEdges E U
  have hH' : H'.IsBipartiteWith V' E' := augHyperGraph_isBipartiteWith hH hUV
  have hpos : 0 < P.length := hP_play.length_pos
  set k := P.length - 1
  have hlen : P.length = k + 1 := by omega
  rcases isHyperPlay_iff.mp hP_play with ⟨hhead, hmemP, hspP⟩
  rcases isStrongPath_iff.mp hspP with ⟨hL_nodup, hL_adj⟩
  set L := flattenHyperPlay P
  have hL_len : L.length = 2 * P.length := flattenHyperPlay_length P
  have hvV' : vn ∈ V' := A.R_sub hv_R
  have heE' : en ∈ E' := A.σ_mem vn hvV' en hσv
  have hve_adj : H'.Adj vn en := (A.c1 vn hv_R en hσv).1
  have hP0 : P[0]'hpos = (.v₀, .e₀) := by
    cases P with
    | nil => simp at hpos
    | cons a l => simpa using hhead
  have hP_memV : ∀ i (hi : i < P.length), P[i].1 ∈ V' :=
    fun i hi ↦ (hmemP _ (List.getElem_mem hi)).1
  have hP_memE : ∀ i (hi : i < P.length), P[i].2 ∈ E' :=
    fun i hi ↦ (hmemP _ (List.getElem_mem hi)).2
  have hP_adj_self : ∀ i (hi : i < P.length), H'.Adj P[i].1 P[i].2 := by
    intro i hi
    have h1 : L[2 * i]'(by omega) = P[i].1 := flattenHyperPlay_getElem_even P i hi
    have h2 : L[2 * i + 1]'(by omega) = P[i].2 := flattenHyperPlay_getElem_odd P i hi
    rw [← h1, ← h2]
    exact (hL_adj ⟨2 * i, by omega⟩ ⟨2 * i + 1, by omega⟩).mpr (Or.inl rfl)
  have hP_adj_next : ∀ i (hi : i + 1 < P.length), H'.Adj P[i].2 P[i + 1].1 := by
    intro i hi
    have h1 : L[2 * i + 1]'(by omega) = P[i].2 := flattenHyperPlay_getElem_odd P i (by omega)
    have h2 : L[2 * (i + 1)]'(by omega) = P[i + 1].1 := flattenHyperPlay_getElem_even P (i + 1) hi
    rw [← h1, ← h2]
    exact (hL_adj ⟨2 * i + 1, by omega⟩ ⟨2 * (i + 1), by omega⟩).mpr (Or.inl (by dsimp only; omega))
  have hP_adj_ve : ∀ i (hi : i < P.length) j (hj : j < P.length),
      H'.Adj P[i].1 P[j].2 ↔ i = j ∨ j + 1 = i := by
    intro i hi j hj
    have h1 : L[2 * i]'(by omega) = P[i].1 := flattenHyperPlay_getElem_even P i hi
    have h2 : L[2 * j + 1]'(by omega) = P[j].2 := flattenHyperPlay_getElem_odd P j hj
    rw [← h1, ← h2]
    exact (hL_adj ⟨2 * i, by omega⟩ ⟨2 * j + 1, by omega⟩).trans (by dsimp only; omega)
  have hP_v_inj : ∀ i (hi : i < P.length) j (hj : j < P.length), P[i].1 = P[j].1 → i = j := by
    intro i hi j hj heq
    have h1 : L[2 * i]'(by omega) = P[i].1 := flattenHyperPlay_getElem_even P i hi
    have h2 : L[2 * j]'(by omega) = P[j].1 := flattenHyperPlay_getElem_even P j hj
    have hidx := (List.Nodup.getElem_inj_iff hL_nodup).mp (h1.trans (heq.trans h2.symm))
    omega
  have hP_e_inj : ∀ i (hi : i < P.length) j (hj : j < P.length), P[i].2 = P[j].2 → i = j := by
    intro i hi j hj heq
    have h1 : L[2 * i + 1]'(by omega) = P[i].2 := flattenHyperPlay_getElem_odd P i hi
    have h2 : L[2 * j + 1]'(by omega) = P[j].2 := flattenHyperPlay_getElem_odd P j hj
    have hidx := (List.Nodup.getElem_inj_iff hL_nodup).mp (h1.trans (heq.trans h2.symm))
    omega
  -- Step 1: `vn` is distinct from every `P[i].1` and `P[i].2`.
  have hv_ne_vi : ∀ i (hi : i < P.length), vn ≠ P[i].1 := by
    intro i hi heq
    by_cases hik : i = k
    · subst hik; exact hv_ne_vk heq
    · have hadj : H'.Adj P[i].1 P[k].2 := heq ▸ hv_adj.symm
      have hiff := (hP_adj_ve i hi k (by omega)).mp hadj
      omega
  have hv_ne_ei : ∀ i (hi : i < P.length), vn ≠ P[i].2 := fun i hi heq ↦
    Set.disjoint_left.mp hH'.disjoint hvV' (heq ▸ hP_memE i hi)
  have he_ne_vi : ∀ i (hi : i < P.length), en ≠ P[i].1 := fun i hi heq ↦
    Set.disjoint_left.mp hH'.disjoint (heq ▸ hP_memV i hi) heE'
  -- Step 2 (Point (b)): `en` is not adjacent to any `P[i].1` (`i ≤ k`).
  have hPointB : ∀ i (hi : i < P.length), ¬ H'.Adj en P[i].1 := by
    intro i hi hadj
    by_cases hpar : i % 2 = b
    · by_cases hi0 : i = 0
      · subst hi0
        have hv0 : P[0].1 = .v₀ := congrArg Prod.fst hP0
        have hmem : vn ∈ sigmaNeighbors H V U A.σ .v₀ :=
          ⟨hvV', hv0 ▸ hv_ne_vi 0 hi, en, hσv, hv0 ▸ hadj⟩
        rw [A.c3_v₀] at hmem
        exact hmem
      · have him_lt : i - 1 < P.length := by omega
        have him_par : (i - 1) % 2 ≠ b := by omega
        have hσm : A.σ P[i - 1].1 = some P[i - 1].2 := hpar_ne (i - 1) him_lt him_par
        have hadj_m : H'.Adj P[i - 1].2 P[i].1 := by
          simpa [Nat.sub_add_cancel (by omega : 1 ≤ i)] using hP_adj_next (i - 1) (by omega)
        have hne_m : P[i - 1].1 ≠ P[i].1 := fun h ↦ by
          have := hP_v_inj (i - 1) him_lt i hi h; omega
        have hmem1 : P[i - 1].1 ∈ sigmaNeighbors H V U A.σ P[i].1 :=
          ⟨hP_memV (i - 1) him_lt, hne_m, P[i - 1].2, hσm, hadj_m⟩
        have hmem2 : vn ∈ sigmaNeighbors H V U A.σ P[i].1 :=
          ⟨hvV', hv_ne_vi i hi, en, hσv, hadj⟩
        exact hv_ne_vi (i - 1) him_lt (A.c3_card P[i].1 (hR i hi) hmem2 hmem1)
    · have hσi : A.σ P[i].1 = some P[i].2 := hpar_ne i hi hpar
      have hnone := ((A.c1 vn hv_R en hσv).2 P[i].1 hadj (hv_ne_vi i hi).symm).2
      rw [hσi] at hnone
      cases hnone
  have he_ne_ei : ∀ i (hi : i < P.length), en ≠ P[i].2 := fun i hi heq ↦
    hPointB i hi (heq ▸ (hP_adj_self i hi).symm)
  -- Step 3 (Point (a)): `vn` is not adjacent to any `P[i].2` (`i < k`).
  have hPointA : ∀ i (hi : i < k), ¬ H'.Adj vn (P[i]'(by omega)).2 := by
    by_contra hnot
    push Not at hnot
    obtain ⟨i₀, hi₀k, hi₀_adj⟩ := hnot
    let S : Finset (Fin k) := Finset.univ.filter fun j : Fin k ↦ H'.Adj vn (P[j.1]'(by omega)).2
    have hS_ne : S.Nonempty := ⟨⟨i₀, hi₀k⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀_adj⟩⟩
    let iF : Fin k := S.max' hS_ne
    have hiF_mem : iF ∈ S := Finset.max'_mem S hS_ne
    set i := iF.1
    have hik : i < k := iF.2
    have hi_adj : H'.Adj vn (P[i]'(by omega)).2 := (Finset.mem_filter.mp hiF_mem).2
    have hi_max : ∀ r (hr : r < k), i < r → ¬ H'.Adj vn (P[r]'(by omega)).2 := by
      intro r hr hir hadj
      have hrmem : (⟨r, hr⟩ : Fin k) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩
      have hle : (⟨r, hr⟩ : Fin k) ≤ iF := Finset.le_max' S ⟨r, hr⟩ hrmem
      exact Nat.not_lt.mpr hle hir
    by_cases hpar : i % 2 = b
    · -- Same parity as `k`: `k - i = 2m` (`m ≥ 1`), giving a strong `(4m + 2)`-cycle inside `H`.
      have hki_ge : 2 ≤ k - i := by omega
      have hki_ev : (k - i) % 2 = 0 := by omega
      set m := (k - i) / 2
      have hm1 : 1 ≤ m := by omega
      have hki_eq : k - i = 2 * m := by omega
      have hP1_v1 : (P[1]'(by omega)).1 = .v₁ := by
        have h0e : P[0].2 = .e₀ := congrArg Prod.snd hP0
        have hadj01 : H'.Adj .e₀ (P[1]'(by omega)).1 := h0e ▸ hP_adj_next 0 (by omega)
        rcases augHyperGraph_adj_e₀_iff.mp hadj01 with h0 | h1
        · exfalso
          have h0v : P[0].1 = .v₀ := congrArg Prod.fst hP0
          have := hP_v_inj 1 (by omega) 0 hpos (h0.trans h0v.symm)
          omega
        · exact h1
      have hi_ne0 : i ≠ 0 := by
        intro hi0
        have h0e : (P[i]'(by omega)).2 = .e₀ := by simpa [hi0] using congrArg Prod.snd hP0
        have hadje0 : H'.Adj .e₀ vn := h0e ▸ hi_adj.symm
        rcases augHyperGraph_adj_e₀_iff.mp hadje0 with hv0 | hv1
        · exact hv_ne_vi 0 hpos (hv0.trans (congrArg Prod.fst hP0).symm)
        · exact hv_ne_vi 1 (by omega) (hv1.trans hP1_v1.symm)
      have hi_ne1 : i ≠ 1 := by
        intro hi1
        have h1_lt : 1 < P.length := by omega
        have h2_lt : 2 < P.length := by omega
        have hadj1 : H'.Adj .v₁ (P[1]'h1_lt).2 := hP1_v1 ▸ hP_adj_self 1 h1_lt
        rcases augHyperGraph_adj_v₁_iff.mp hadj1 with he0 | ⟨u, hfu⟩
        · have h0e : P[0].2 = .e₀ := congrArg Prod.snd hP0
          have := hP_e_inj 1 h1_lt 0 hpos (he0.trans h0e.symm)
          omega
        · have h12 : H'.Adj (.f u) (P[2]'h2_lt).1 := hfu ▸ hP_adj_next 1 h2_lt
          have hP2_u : (P[2]'h2_lt).1 = .orig u.1 := by
            rcases augHyperGraph_adj_f_iff.mp h12 with hv1 | hu1
            · exfalso
              have := hP_v_inj 2 h2_lt 1 h1_lt (hv1.trans hP1_v1.symm)
              omega
            · exact hu1
          have hfv1 : H'.Adj (.f u) vn := by
            have : (P[i]'(by omega)).2 = .f u := by simpa [hi1] using hfu
            exact this ▸ hi_adj.symm
          rcases augHyperGraph_adj_f_iff.mp hfv1 with hv1 | hu1
          · exact hv_ne_vi 1 h1_lt (hv1.trans hP1_v1.symm)
          · exact hv_ne_vi 2 h2_lt (hu1.trans hP2_u.symm)
      have hi_ge2 : 2 ≤ i := by omega
      -- Every node at pair index `r ≥ 2` and `vn` itself is an original node `.orig _`.
      have horig_v : ∀ r (hr : r < P.length), 2 ≤ r → ∃ w : W, P[r].1 = .orig w := by
        intro r hr hr2
        have hm := hP_memV r hr
        cases hx : P[r].1 with
        | orig w => exact ⟨w, rfl⟩
        | v₀ =>
          exfalso
          have := hP_v_inj r hr 0 hpos (hx.trans (congrArg Prod.fst hP0).symm)
          omega
        | v₁ =>
          exfalso
          have := hP_v_inj r hr 1 (by omega) (hx.trans hP1_v1.symm)
          omega
        | e₀ => simp [V', hx] at hm
        | f u => simp [V', hx] at hm
      have horig_e : ∀ r (hr : r < P.length), 2 ≤ r → ∃ w : W, P[r].2 = .orig w := by
        intro r hr hr2
        have hm := hP_memE r hr
        cases hx : P[r].2 with
        | orig w => exact ⟨w, rfl⟩
        | e₀ =>
          exfalso
          have := hP_e_inj r hr 0 hpos (hx.trans (congrArg Prod.snd hP0).symm)
          omega
        | f u =>
          exfalso
          have hadj1r : H'.Adj (P[1]'(by omega)).1 P[r].2 := by
            rw [hP1_v1, hx]; exact augHyperGraph_adj_v₁_f H U u
          have := (hP_adj_ve 1 (by omega) r hr).mp hadj1r
          omega
        | v₀ => simp [E', hx] at hm
        | v₁ => simp [E', hx] at hm
      have horig_v1 : ∃ w : W, vn = .orig w := by
        cases hx : vn with
        | orig w => exact ⟨w, rfl⟩
        | v₀ => exact False.elim (hv_ne_vi 0 hpos (hx.trans (congrArg Prod.fst hP0).symm))
        | v₁ => exact False.elim (hv_ne_vi 1 (by omega) (hx.trans hP1_v1.symm))
        | e₀ => simp [V', hx] at hvV'
        | f u => simp [V', hx] at hvV'
      -- Build the strong `(4m + 2)`-cycle `C'` in `H'`, then project to `H`.
      let C' : Fin (4 * m + 2) → AugHyperNode W U := fun t ↦
        if ht0 : t.1 = 0 then vn else L[2 * i + t.1]'(by omega)
      have hC'_orig : ∀ t : Fin (4 * m + 2), ∃ w : W, C' t = .orig w := by
        intro t
        dsimp only [C']
        split_ifs with ht0
        · exact horig_v1
        · have hidx_lt : 2 * i + t.1 < L.length := by omega
          have heq := flattenHyperPlay_getElem_eq P (2 * i + t.1) hidx_lt
          by_cases hev : (2 * i + t.1) % 2 = 0
          · rw [heq.1 hev]; exact horig_v _ (by omega) (by omega)
          · rw [heq.2 (by omega)]; exact horig_e _ (by omega) (by omega)
      have hC'_inj : Function.Injective C' := by
        intro t₁ t₂ heq
        dsimp only [C'] at heq
        split_ifs at heq with h1 h2
        · exact Fin.ext (by omega)
        · exfalso
          have hidx_lt : 2 * i + t₂.1 < L.length := by omega
          have hge := flattenHyperPlay_getElem_eq P (2 * i + t₂.1) hidx_lt
          by_cases hev : (2 * i + t₂.1) % 2 = 0
          · exact hv_ne_vi _ (by omega) (heq.trans (hge.1 hev))
          · exact hv_ne_ei _ (by omega) (heq.trans (hge.2 (by omega)))
        · exfalso
          have hidx_lt : 2 * i + t₁.1 < L.length := by omega
          have hge := flattenHyperPlay_getElem_eq P (2 * i + t₁.1) hidx_lt
          by_cases hev : (2 * i + t₁.1) % 2 = 0
          · exact hv_ne_vi _ (by omega) (heq.symm.trans (hge.1 hev))
          · exact hv_ne_ei _ (by omega) (heq.symm.trans (hge.2 (by omega)))
        · have hidx := (List.Nodup.getElem_inj_iff hL_nodup).mp heq
          exact Fin.ext (by omega)
      have hC'_adj : ∀ t₁ t₂ : Fin (4 * m + 2), H'.Adj (C' t₁) (C' t₂) ↔
          (t₁.1 + 1) % (4 * m + 2) = t₂.1 ∨ (t₂.1 + 1) % (4 * m + 2) = t₁.1 := by
        intro t₁ t₂
        rw [mod_succ_eq_iff t₁.2 t₂.2, mod_succ_eq_iff t₂.2 t₁.2]
        have ht1 := t₁.isLt
        have ht2 := t₂.isLt
        have hv1_L : ∀ t (htpos : 0 < t) (htlt : t < 4 * m + 2),
            H'.Adj vn (L[2 * i + t]'(by omega)) ↔ t = 1 ∨ t = 4 * m + 1 := by
          intro t htpos htlt
          have hge := flattenHyperPlay_getElem_eq P (2 * i + t)
            (by rw [flattenHyperPlay_length]; omega)
          by_cases hev : (2 * i + t) % 2 = 0
          · rw [hge.1 hev]
            constructor
            · intro hadj
              have hv_m := hP_memV ((2 * i + t) / 2) (by omega)
              rcases hH'.mem_of_adj hadj with ⟨_, hE⟩ | ⟨hE, _⟩
              · exact False.elim (Set.disjoint_left.mp hH'.disjoint hv_m hE)
              · exact False.elim (Set.disjoint_left.mp hH'.disjoint hvV' hE)
            · intro h; omega
          · rw [hge.2 (by omega)]
            set r := (2 * i + t) / 2
            have hr_lt : r < P.length := by omega
            constructor
            · intro hadj
              by_cases hr_eq_k : r = k
              · right; omega
              · by_cases hr_eq_i : r = i
                · left; omega
                · exact False.elim (hi_max r (by omega) (by omega) hadj)
            · rintro (rfl | rfl)
              · have hri : (2 * i + 1) / 2 = i := by omega
                simpa [hri] using hi_adj
              · have hrk : (2 * i + (4 * m + 1)) / 2 = P.length - 1 := by omega
                simpa [hrk] using hv_adj.symm
        dsimp only [C']
        split_ifs with h1 h2
        · constructor
          · intro h; exact False.elim (H'.loopless.irrefl _ h)
          · omega
        · rw [hv1_L t₂.1 (by omega) ht2]; omega
        · rw [SimpleGraph.adj_comm, hv1_L t₁.1 (by omega) ht1]; omega
        · exact (hL_adj ⟨2 * i + t₁.1, by omega⟩ ⟨2 * i + t₂.1, by omega⟩).trans
            (by dsimp only; omega)
      let C : Fin (4 * m + 2) → W := fun t ↦ (hC'_orig t).choose
      have hC_eq : ∀ t, C' t = .orig (C t) := fun t ↦ (hC'_orig t).choose_spec
      refine isBalanced_iff.mp hBal m hm1 (hasStrongCycle_iff.mpr ⟨C,
        isStrongCycle_iff.mpr ⟨by omega, ?_, ?_⟩⟩)
      · intro t₁ t₂ heq
        exact hC'_inj ((hC_eq t₁).trans (congrArg AugHyperNode.orig heq |>.trans (hC_eq t₂).symm))
      · intro t₁ t₂
        rw [← augHyperGraph_adj_orig_orig H U, ← hC_eq t₁, ← hC_eq t₂]
        exact hC'_adj t₁ t₂
    · -- Opposite parity: `σ(P[i].1) = some P[i].2`, contradicting `(C₁)`.
      have hσi : A.σ (P[i]'(by omega)).1 = some (P[i]'(by omega)).2 := hpar_ne i (by omega) hpar
      have hnone := ((A.c1 _ (hR i (by omega)) _ hσi).2 vn hi_adj.symm (hv_ne_vi i (by omega))).2
      rw [hσv] at hnone
      cases hnone
  -- Step 4: Assemble `IsStrongPath H' (flattenHyperPlay (P ++ [(vn, en)]))`.
  have hv_not_L : vn ∉ L := by
    intro hmem
    obtain ⟨t, ht, hteq⟩ := List.getElem_of_mem hmem
    have hge := flattenHyperPlay_getElem_eq P t ht
    by_cases hev : t % 2 = 0
    · exact hv_ne_vi _ (by omega) (hteq.symm.trans (hge.1 hev))
    · exact hv_ne_ei _ (by omega) (hteq.symm.trans (hge.2 (by omega)))
  have he_not_L : en ∉ L := by
    intro hmem
    obtain ⟨t, ht, hteq⟩ := List.getElem_of_mem hmem
    have hge := flattenHyperPlay_getElem_eq P t ht
    by_cases hev : t % 2 = 0
    · exact he_ne_vi _ (by omega) (hteq.symm.trans (hge.1 hev))
    · exact he_ne_ei _ (by omega) (hteq.symm.trans (hge.2 (by omega)))
  have hve_ne : vn ≠ en := fun h ↦ Set.disjoint_left.mp hH'.disjoint hvV' (h ▸ heE')
  refine isHyperLegalMove_iff.mpr ⟨hvV', heE', ?_⟩
  rw [flattenHyperPlay_append]
  change IsStrongPath H' (L ++ [vn, en])
  rw [isStrongPath_iff]
  constructor
  · rw [List.nodup_append]
    refine ⟨hL_nodup, by simp [hve_ne], fun x hx y hy hxy ↦ ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact hv_not_L (hxy ▸ hx)
    · rw [List.mem_singleton.mp hy'] at hxy
      exact he_not_L (hxy ▸ hx)
  · intro a b
    have hlen' : (L ++ [vn, en]).length = L.length + 2 := by simp
    have ha := a.isLt
    have hb := b.isLt
    have hL_adj_v : ∀ t (ht : t < L.length), H'.Adj L[t] vn ↔ t = L.length - 1 := by
      intro t ht
      have hge := flattenHyperPlay_getElem_eq P t ht
      by_cases hev : t % 2 = 0
      · rw [hge.1 hev]
        constructor
        · intro hadj
          have hv_m := hP_memV (t / 2) (by omega)
          rcases hH'.mem_of_adj hadj with ⟨_, hE⟩ | ⟨hE, _⟩
          · exact False.elim (Set.disjoint_left.mp hH'.disjoint hvV' hE)
          · exact False.elim (Set.disjoint_left.mp hH'.disjoint hv_m hE)
        · omega
      · rw [hge.2 (by omega)]
        constructor
        · intro hadj
          by_cases hrk : t / 2 = k
          · omega
          · exact False.elim (hPointA (t / 2) (by omega) hadj.symm)
        · intro hteq
          have hrk : t / 2 = P.length - 1 := by omega
          simpa [hrk] using hv_adj
    have hL_not_adj_e : ∀ t (ht : t < L.length), ¬ H'.Adj L[t] en := by
      intro t ht hadj
      have hge := flattenHyperPlay_getElem_eq P t ht
      by_cases hev : t % 2 = 0
      · rw [hge.1 hev] at hadj
        exact hPointB (t / 2) (by omega) hadj.symm
      · rw [hge.2 (by omega)] at hadj
        have he_m := hP_memE (t / 2) (by omega)
        rcases hH'.mem_of_adj hadj with ⟨hV, _⟩ | ⟨_, hV⟩
        · exact Set.disjoint_left.mp hH'.disjoint hV he_m
        · exact Set.disjoint_left.mp hH'.disjoint hV heE'
    change H'.Adj (L ++ [vn, en])[a.1] (L ++ [vn, en])[b.1] ↔ a.1 + 1 = b.1 ∨ b.1 + 1 = a.1
    by_cases haL : a.1 < L.length <;> by_cases hbL : b.1 < L.length
    · rw [List.getElem_append_left haL, List.getElem_append_left hbL]
      exact hL_adj ⟨a.1, haL⟩ ⟨b.1, hbL⟩
    · rw [List.getElem_append_left haL, List.getElem_append_right (by omega : L.length ≤ b.1)]
      have hb_cases : b.1 - L.length = 0 ∨ b.1 - L.length = 1 := by omega
      rcases hb_cases with hb0 | hb1
      · simp only [hb0, List.getElem_cons_zero]
        rw [hL_adj_v a.1 haL]; omega
      · simp only [hb1, List.getElem_cons_succ, List.getElem_cons_zero]
        exact ⟨fun h ↦ False.elim (hL_not_adj_e a.1 haL h), fun h ↦ by omega⟩
    · rw [List.getElem_append_right (by omega : L.length ≤ a.1), List.getElem_append_left hbL]
      have ha_cases : a.1 - L.length = 0 ∨ a.1 - L.length = 1 := by omega
      rcases ha_cases with ha0 | ha1
      · simp only [ha0, List.getElem_cons_zero]
        rw [SimpleGraph.adj_comm, hL_adj_v b.1 hbL]; omega
      · simp only [ha1, List.getElem_cons_succ, List.getElem_cons_zero]
        exact ⟨fun h ↦ False.elim (hL_not_adj_e b.1 hbL h.symm), fun h ↦ by omega⟩
    · rw [List.getElem_append_right (by omega : L.length ≤ a.1),
        List.getElem_append_right (by omega : L.length ≤ b.1)]
      have ha_cases : a.1 - L.length = 0 ∨ a.1 - L.length = 1 := by omega
      have hb_cases : b.1 - L.length = 0 ∨ b.1 - L.length = 1 := by omega
      rcases ha_cases with ha0 | ha1 <;> rcases hb_cases with hb0 | hb1
      · simp only [ha0, hb0, List.getElem_cons_zero]
        exact ⟨fun h ↦ False.elim (H'.loopless.irrefl _ h), fun h ↦ by omega⟩
      · simp only [ha0, hb1, List.getElem_cons_zero, List.getElem_cons_succ]
        exact ⟨fun _ ↦ by omega, fun _ ↦ hve_adj⟩
      · simp only [ha1, hb0, List.getElem_cons_zero, List.getElem_cons_succ]
        exact ⟨fun _ ↦ by omega, fun _ ↦ hve_adj.symm⟩
      · simp only [ha1, hb1, List.getElem_cons_succ, List.getElem_cons_zero]
        exact ⟨fun h ↦ False.elim (H'.loopless.irrefl _ h), fun h ↦ by omega⟩

/-- **Lemma 3** (`\label{lem3}`, `main.tex:278-279`, sharply repaired with `v_{k+1} ∈ A.R` and
`N_{H'}(e_k)`): given a play `P = v₀ e₀ ... v_k e_k` compatible with `(R, σ)` and `k` even, any
`v_{k+1} ∈ (N_{H'}(e_k) \ {v_k}) ∩ R` with `σ(v_{k+1}) = some e_{k+1}` extends `P` to a strong
path `P v_{k+1} e_{k+1}` in `H'`. -/
theorem lem3 {H : SimpleGraph W} {V E U : Set W}
    (hH : H.IsBipartiteWith V E) (hBal : IsBalanced H) (hUV : U ⊆ V)
    (A : HyperAssignment H V E U)
    {P : List (AugHyperNode W U × AugHyperNode W U)}
    (hP : IsCompatiblePlay H V E U A P)
    (hk_even : (P.length - 1) % 2 = 0)
    {vn en : AugHyperNode W U}
    (hv_adj : (augHyperGraph H U).Adj (P[P.length - 1]'(by have := hP.1.length_pos; omega)).2 vn)
    (hv_ne : vn ≠ (P[P.length - 1]'(by have := hP.1.length_pos; omega)).1)
    (hv_R : vn ∈ A.R)
    (hσv : A.σ vn = some en) :
    IsHyperLegalMove H V E U P vn en := by
  rcases isCompatiblePlay_iff.mp hP with ⟨hplay, hR, hodd, heven⟩
  exact lem3_unified hH hBal hUV A 0 hplay hR heven
    (fun i hi hne ↦ hodd i hi (by omega)) hk_even hv_adj hv_ne hv_R hσv

/-- Dual version of Lemma 3 (`main.tex:298`) for `k` odd and a dual-compatible play
(`σ(v₀) ≠ ⊥`). -/
theorem lem3_dual {H : SimpleGraph W} {V E U : Set W}
    (hH : H.IsBipartiteWith V E) (hBal : IsBalanced H) (hUV : U ⊆ V)
    (A : HyperAssignment H V E U)
    {P : List (AugHyperNode W U × AugHyperNode W U)}
    (hP : IsDualCompatiblePlay H V E U A P)
    (hk_odd : (P.length - 1) % 2 = 1)
    {vn en : AugHyperNode W U}
    (hv_adj : (augHyperGraph H U).Adj (P[P.length - 1]'(by have := hP.1.length_pos; omega)).2 vn)
    (hv_ne : vn ≠ (P[P.length - 1]'(by have := hP.1.length_pos; omega)).1)
    (hv_R : vn ∈ A.R)
    (hσv : A.σ vn = some en) :
    IsHyperLegalMove H V E U P vn en := by
  rcases isDualCompatiblePlay_iff.mp hP with ⟨hplay, hR, heven, hodd⟩
  exact lem3_unified hH hBal hUV A 1 hplay hR hodd
    (fun i hi hne ↦ heven i hi (by omega)) hk_odd hv_adj hv_ne hv_R hσv

end Lemma3

end Papers.arxiv_2211_00711
