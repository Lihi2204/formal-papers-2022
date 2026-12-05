module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Holly Carter, N. Bradley Fox, "Odd Prime
   Graph Labelings", arXiv:2208.08488, https://arxiv.org/abs/2208.08488. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Sieve.CoprimeMatching.RobertsonSmall
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Papers.arxiv_2208_08488.Defs

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Odd Prime Labelings of Firecracker Graphs

This module formalizes the firecracker graph theorem in Section 4 (*Trees*, ) of
Holly Carter and N. Bradley Fox, *Odd Prime Graph Labelings* (`arXiv:2208.08488v1`), under
standard Lean axioms, supporting `SimpleGraph.AllTreesOddPrimeConjecture`.

## Main declarations

* `Papers.arxiv_2208_08488.FirecrackerVert`,
  `Papers.arxiv_2208_08488.firecrackerGraph`,
  `Papers.arxiv_2208_08488.card_firecrackerVert`,
  `Papers.arxiv_2208_08488.isTree_firecrackerGraph`,
  `Papers.arxiv_2208_08488.isOddPrime_firecrackerGraph`:
  firecracker graph $F_{n, k}$ on `Fin n ⊕ (Fin n × Option (Fin (k - 2)))`, tree and vertex-count
  lemmas, and proof that $F_{n, k}$ is odd prime for all `1 ≤ n` (in particular all `1 < n`) and
  `3 ≤ k`, via Robertson–Small Theorem 3 (`Nat.exists_perm_coprime_odd_block`).

## Source correspondence

* Section 4 (, firecracker graphs $F_{n, k}$): `FirecrackerVert`,
  `firecrackerGraph`, `card_firecrackerVert`, `isTree_firecrackerGraph`,
  `isOddPrime_firecrackerGraph`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_08488

open SimpleGraph

/-! ### Firecracker graphs $F_{n, k}$ (Section 4, ) -/

section Firecrackers

/-- Vertex type of the firecracker graph $F_{n, k}$, consisting of `n` spine path vertices `.inl i`
and `n` copies of the `(k - 1)`-star (`Option (Fin (k - 2))` with center `none` and `k - 2` leaves
`some j`). -/
abbrev FirecrackerVert (n k : ℕ) : Type :=
  Fin n ⊕ (Fin n × Option (Fin (k - 2)))

/-- The firecracker graph $F_{n, k}$, obtained from a path `pathGraph n` by joining each path
vertex `.inl i` to the center `.inr (i, none)` of a `(k - 1)`-star. -/
def firecrackerGraph (n k : ℕ) : SimpleGraph (FirecrackerVert n k) where
  Adj
    | .inl i, .inl j => (pathGraph n).Adj i j
    | .inl i, .inr (j, a) => i = j ∧ a = none
    | .inr (i, a), .inl j => i = j ∧ a = none
    | .inr (i, a), .inr (j, b) => i = j ∧ (starGraph (none : Option (Fin (k - 2)))).Adj a b
  symm.symm
    | .inl _, .inl _ => fun h ↦ h.symm
    | .inl _, .inr (_, _) => fun h ↦ ⟨h.1.symm, h.2⟩
    | .inr (_, _), .inl _ => fun h ↦ ⟨h.1.symm, h.2⟩
    | .inr (_, _), .inr (_, _) => fun h ↦ ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl
    | .inl i => (pathGraph n).loopless.irrefl i
    | .inr (_, a) => fun h ↦ (starGraph (none : Option (Fin (k - 2)))).loopless.irrefl a h.2

/-- Adjacency between two spine path vertices in `firecrackerGraph`. -/
@[simp]
theorem firecrackerGraph_adj_inl_inl {n k : ℕ} {i j : Fin n} :
    (firecrackerGraph n k).Adj (.inl i) (.inl j) ↔ (pathGraph n).Adj i j := Iff.rfl

/-- Adjacency from a spine path vertex to a star vertex in `firecrackerGraph`. -/
@[simp]
theorem firecrackerGraph_adj_inl_inr {n k : ℕ} {i j : Fin n} {a : Option (Fin (k - 2))} :
    (firecrackerGraph n k).Adj (.inl i) (.inr (j, a)) ↔ i = j ∧ a = none := Iff.rfl

/-- Adjacency from a star vertex to a spine path vertex in `firecrackerGraph`. -/
@[simp]
theorem firecrackerGraph_adj_inr_inl {n k : ℕ} {i j : Fin n} {a : Option (Fin (k - 2))} :
    (firecrackerGraph n k).Adj (.inr (i, a)) (.inl j) ↔ i = j ∧ a = none := Iff.rfl

/-- Adjacency between two star vertices in `firecrackerGraph`. -/
@[simp]
theorem firecrackerGraph_adj_inr_inr {n k : ℕ} {i j : Fin n} {a b : Option (Fin (k - 2))} :
    (firecrackerGraph n k).Adj (.inr (i, a)) (.inr (j, b)) ↔
      i = j ∧ (starGraph (none : Option (Fin (k - 2)))).Adj a b := Iff.rfl

/-- Decidability of adjacency in `firecrackerGraph`. -/
instance instDecidableRelFirecrackerGraphAdj (n k : ℕ) :
    DecidableRel (firecrackerGraph n k).Adj := fun x y ↦
  match x, y with
  | .inl _, .inl _ => decidable_of_iff _ firecrackerGraph_adj_inl_inl.symm
  | .inl _, .inr (_, _) => decidable_of_iff _ firecrackerGraph_adj_inl_inr.symm
  | .inr (_, _), .inl _ => decidable_of_iff _ firecrackerGraph_adj_inr_inl.symm
  | .inr (_, _), .inr (_, _) => decidable_of_iff _ firecrackerGraph_adj_inr_inr.symm

/-- For `2 ≤ k`, the firecracker graph $F_{n, k}$ has `n * k` vertices. -/
theorem card_firecrackerVert (n k : ℕ) (hk : 2 ≤ k) :
    Fintype.card (FirecrackerVert n k) = n * k := by
  simp only [FirecrackerVert, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_option]
  rw [show k - 2 + 1 = k - 1 by omega]
  calc n + n * (k - 1) = n * (1 + (k - 1)) := by ring
    _ = n * k := by congr 1; omega

/-- Every firecracker graph `firecrackerGraph n k` with `1 ≤ n` is a tree. -/
theorem isTree_firecrackerGraph (n k : ℕ) (hn : 1 ≤ n) :
    (firecrackerGraph n k).IsTree := by
  classical
  rw [isTree_iff_connected_and_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    ← edgeFinset_card]
  have hpath_tree : (pathGraph n).IsTree := isTree_pathGraph.mpr (by omega)
  have hpath_conn : (pathGraph n).Connected := hpath_tree.connected
  have hconn : (firecrackerGraph n k).Connected := by
    let v₀ : FirecrackerVert n k := .inl ⟨0, hn⟩
    have hinl : ∀ i : Fin n, (firecrackerGraph n k).Reachable v₀ (.inl i) := fun i ↦
      ((hpath_conn ⟨0, hn⟩ i).map
        ({ toFun := Sum.inl, map_rel' := fun h ↦ h } : pathGraph n →g firecrackerGraph n k))
    have hreach_all : ∀ w : FirecrackerVert n k, (firecrackerGraph n k).Reachable v₀ w := by
      rintro (i | ⟨i, none | j⟩)
      · exact hinl i
      · exact (hinl i).trans (Adj.reachable (by simp))
      · have h1 : (firecrackerGraph n k).Adj (.inr (i, none)) (.inr (i, some j)) := by
          simp [starGraph_adj]
        exact (hinl i).trans ((Adj.reachable (by simp)).trans h1.reachable)
    have hne : Nonempty (FirecrackerVert n k) := ⟨v₀⟩
    exact ⟨fun u v ↦ (hreach_all u).symm.trans (hreach_all v)⟩
  refine ⟨hconn, ?_⟩
  have hpath_edges : (pathGraph n).edgeFinset.card + 1 = n := by
    have ht := (isTree_iff_connected_and_card.mp hpath_tree).2
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin] at ht
    simpa [edgeFinset_card] using ht
  have hdeg_inl : ∀ i : Fin n, (firecrackerGraph n k).degree (.inl i) =
      (pathGraph n).degree i + 1 := fun i ↦ by
    have hset : (firecrackerGraph n k).neighborFinset (.inl i) =
        insert (.inr (i, none)) (((pathGraph n).neighborFinset i).image Sum.inl) := by
      ext x
      rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_image]
      rcases x with j | ⟨j, a⟩
      · constructor
        · intro h
          right
          exact ⟨j, (mem_neighborFinset (pathGraph n) i j).mpr h, rfl⟩
        · rintro (h | ⟨j', hj', heq⟩)
          · cases h
          · obtain rfl : j' = j := Sum.inl.inj heq
            exact (mem_neighborFinset (pathGraph n) i j').mp hj'
      · simp only [firecrackerGraph_adj_inl_inr, Sum.inr.injEq, Prod.mk.injEq]
        constructor
        · rintro ⟨hij, ha⟩
          left
          exact ⟨hij.symm, ha⟩
        · rintro (⟨hij, ha⟩ | ⟨_, _, heq⟩)
          · exact ⟨hij.symm, ha⟩
          · cases heq
    rw [← card_neighborFinset_eq_degree, hset, Finset.card_insert_of_notMem (by simp),
      Finset.card_image_of_injective _ Sum.inl_injective, card_neighborFinset_eq_degree, add_comm]
  have hdeg_none : ∀ i : Fin n, (firecrackerGraph n k).degree (.inr (i, none)) =
      1 + (k - 2) := fun i ↦ by
    have hset : (firecrackerGraph n k).neighborFinset (.inr (i, none)) =
        insert (.inl i) (Finset.univ.image fun j : Fin (k - 2) ↦ .inr (i, some j)) := by
      ext x
      rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_image]
      rcases x with j | ⟨j, a⟩
      · simp only [firecrackerGraph_adj_inr_inl, and_true, Sum.inl.injEq, reduceCtorEq, and_false,
          exists_false, or_false]
        exact ⟨Eq.symm, Eq.symm⟩
      · simp only [firecrackerGraph_adj_inr_inr, starGraph_adj, Finset.mem_univ, true_and,
          reduceCtorEq, false_or, Sum.inr.injEq, Prod.mk.injEq]
        cases a with
        | none =>
          constructor
          · rintro ⟨_, hne, _⟩; exact False.elim (hne rfl)
          · rintro ⟨_, _, hm⟩; cases hm
        | some j' =>
          constructor
          · rintro ⟨hij, _⟩; exact ⟨j', hij, rfl⟩
          · rintro ⟨m, hij, hm⟩
            cases hm
            exact ⟨hij, by simp⟩
    rw [← card_neighborFinset_eq_degree, hset, Finset.card_insert_of_notMem (by simp),
      Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
      Finset.card_univ, Fintype.card_fin, add_comm]
  have hdeg_some : ∀ (i : Fin n) (j : Fin (k - 2)),
      (firecrackerGraph n k).degree (.inr (i, some j)) = 1 := fun i j ↦ by
    have hset : (firecrackerGraph n k).neighborFinset (.inr (i, some j)) =
        {(.inr (i, none))} := by
      ext x
      rw [mem_neighborFinset, Finset.mem_singleton]
      rcases x with m | ⟨m, a⟩
      · simp
      · simp only [firecrackerGraph_adj_inr_inr, starGraph_adj, Sum.inr.injEq, Prod.mk.injEq]
        cases a with
        | none =>
          constructor
          · rintro ⟨him, _⟩; exact ⟨him.symm, rfl⟩
          · rintro ⟨him, _⟩; exact ⟨him.symm, ⟨by simp, Or.inr rfl⟩⟩
        | some j' =>
          constructor
          · rintro ⟨_, _, h | h⟩
            · exact absurd h (Option.some_ne_none _)
            · exact absurd h (Option.some_ne_none _)
          · rintro ⟨_, h⟩
            exact absurd h (Option.some_ne_none _)
    rw [← card_neighborFinset_eq_degree, hset, Finset.card_singleton]
  have hsum_deg := (firecrackerGraph n k).sum_degrees_eq_twice_card_edges
  have hsum_split :
      ∑ v : FirecrackerVert n k, (firecrackerGraph n k).degree v =
        (∑ i : Fin n, (firecrackerGraph n k).degree (.inl i)) +
          (∑ i : Fin n, (firecrackerGraph n k).degree (.inr (i, none)) +
            ∑ i : Fin n, ∑ j : Fin (k - 2), (firecrackerGraph n k).degree (.inr (i, some j))) := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    congr 1
    have hopt : ∀ i : Fin n,
        (∑ x : Option (Fin (k - 2)), (firecrackerGraph n k).degree (.inr (i, x))) =
          (firecrackerGraph n k).degree (.inr (i, none)) +
            ∑ j : Fin (k - 2), (firecrackerGraph n k).degree (.inr (i, some j)) :=
      fun i ↦ Fintype.sum_option _
    simp only [hopt, Finset.sum_add_distrib]
  rw [hsum_split] at hsum_deg
  have hsum1 : ∑ i : Fin n, (firecrackerGraph n k).degree (.inl i) =
      2 * (pathGraph n).edgeFinset.card + n := by
    simp only [hdeg_inl, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one, (pathGraph n).sum_degrees_eq_twice_card_edges]
  have hsum2 : ∑ i : Fin n, (firecrackerGraph n k).degree (.inr (i, none)) = n * (1 + (k - 2)) := by
    simp only [hdeg_none, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hsum3 :
      ∑ i : Fin n, ∑ j : Fin (k - 2), (firecrackerGraph n k).degree (.inr (i, some j)) =
        n * (k - 2) := by
    simp [hdeg_some]
  rw [hsum1, hsum2, hsum3] at hsum_deg
  have hcardv : Fintype.card (FirecrackerVert n k) = n + n * (1 + (k - 2)) := by
    simp only [FirecrackerVert, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_option]
    ring
  rw [hcardv]
  have h2eq : 2 * (pathGraph n).edgeFinset.card + n + (n * (1 + (k - 2)) + n * (k - 2)) =
      2 * ((pathGraph n).edgeFinset.card + n * (1 + (k - 2))) := by ring
  have hedge : (firecrackerGraph n k).edgeFinset.card =
      (pathGraph n).edgeFinset.card + n * (1 + (k - 2)) := by omega
  rw [hedge]
  omega

/-- Every firecracker graph `firecrackerGraph n k` with `1 ≤ n` (in particular all `1 < n`) and
`3 ≤ k` admits an odd prime labeling, constructed by applying `Nat.exists_perm_coprime_odd_block`
(Robertson–Small Theorem 3) to match the path vertices with the star centers and the star centers
with each layer of star leaves. -/
theorem isOddPrime_firecrackerGraph {n k : ℕ} (hn : 1 ≤ n) (hk : 3 ≤ k) :
    (firecrackerGraph n k).IsOddPrime := by
  classical
  obtain ⟨τ₀, hτ₀⟩ := Nat.exists_perm_coprime_odd_block n 1
  have hτ₀' : ∀ u : Fin n, Nat.Coprime (2 * u.val + 1) (2 * (n + (τ₀ u).val) + 1) := fun u ↦ by
    have h := hτ₀ u
    rwa [show 2 * 1 * n + 2 * (τ₀ u).val + 1 = 2 * (n + (τ₀ u).val) + 1 by ring] at h
  let τ : Fin (k - 2) → Equiv.Perm (Fin n) := fun b ↦
    (Nat.exists_perm_coprime_odd_block n (b.val + 2)).choose
  have hτ : ∀ (b : Fin (k - 2)) (u : Fin n),
      Nat.Coprime (2 * u.val + 1) (2 * ((b.val + 2) * n + (τ b u).val) + 1) := fun b u ↦ by
    have hs := (Nat.exists_perm_coprime_odd_block n (b.val + 2)).choose_spec u
    rwa [show 2 * ((b.val + 2) * n + (τ b u).val) + 1 =
      2 * (b.val + 2) * n + 2 * (τ b u).val + 1 by ring]
  let f : FirecrackerVert n k → ℕ
    | .inl i => n + i.val
    | .inr (i, none) => (τ₀.symm i).val
    | .inr (i, some b) => (b.val + 2) * n + (τ b (τ₀.symm i)).val
  refine isOddPrime_of_index f ?_ ?_ ?_
  · rintro (i₁ | ⟨i₁, a₁⟩) (i₂ | ⟨i₂, a₂⟩) h
    · dsimp only [f] at h; exact congrArg Sum.inl (Fin.ext (by omega))
    · rcases a₂ with _ | b₂ <;> dsimp only [f] at h
      · have := (τ₀.symm i₂).isLt; omega
      · have : 2 * n ≤ (b₂.val + 2) * n := Nat.mul_le_mul_right n (by omega)
        have := i₁.isLt
        omega
    · rcases a₁ with _ | b₁ <;> dsimp only [f] at h
      · have := (τ₀.symm i₁).isLt; omega
      · have : 2 * n ≤ (b₁.val + 2) * n := Nat.mul_le_mul_right n (by omega)
        have := i₂.isLt
        omega
    · rcases a₁ with _ | b₁ <;> rcases a₂ with _ | b₂ <;> dsimp only [f] at h
      · exact congrArg Sum.inr (Prod.ext (τ₀.symm.injective (Fin.ext h)) rfl)
      · have := (τ₀.symm i₁).isLt
        have : 2 * n ≤ (b₂.val + 2) * n := Nat.mul_le_mul_right n (by omega)
        omega
      · have := (τ₀.symm i₂).isLt
        have : 2 * n ≤ (b₁.val + 2) * n := Nat.mul_le_mul_right n (by omega)
        omega
      · have hdiv1 : ((b₁.val + 2) * n + (τ b₁ (τ₀.symm i₁)).val) / n = b₁.val + 2 := by
          rw [add_comm, Nat.add_mul_div_right _ _ hn,
            Nat.div_eq_of_lt (τ b₁ (τ₀.symm i₁)).isLt, zero_add]
        have hdiv2 : ((b₂.val + 2) * n + (τ b₂ (τ₀.symm i₂)).val) / n = b₂.val + 2 := by
          rw [add_comm, Nat.add_mul_div_right _ _ hn,
            Nat.div_eq_of_lt (τ b₂ (τ₀.symm i₂)).isLt, zero_add]
        have hdiv : ((b₁.val + 2) * n + (τ b₁ (τ₀.symm i₁)).val) / n =
            ((b₂.val + 2) * n + (τ b₂ (τ₀.symm i₂)).val) / n := congrArg (· / n) h
        rw [hdiv1, hdiv2] at hdiv
        have hb : b₁ = b₂ := Fin.ext (by omega)
        subst hb
        have hmod1 : ((b₁.val + 2) * n + (τ b₁ (τ₀.symm i₁)).val) % n =
            (τ b₁ (τ₀.symm i₁)).val := by
          rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (τ b₁ (τ₀.symm i₁)).isLt]
        have hmod2 : ((b₁.val + 2) * n + (τ b₁ (τ₀.symm i₂)).val) % n =
            (τ b₁ (τ₀.symm i₂)).val := by
          rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (τ b₁ (τ₀.symm i₂)).isLt]
        have hmod : ((b₁.val + 2) * n + (τ b₁ (τ₀.symm i₁)).val) % n =
            ((b₁.val + 2) * n + (τ b₁ (τ₀.symm i₂)).val) % n := congrArg (· % n) h
        rw [hmod1, hmod2] at hmod
        exact congrArg Sum.inr (Prod.ext (τ₀.symm.injective ((τ b₁).injective (Fin.ext hmod))) rfl)
  · intro u
    rw [card_firecrackerVert n k (by omega)]
    rcases u with i | ⟨i, none | b⟩
    · dsimp only [f]
      have h3n : 2 * n ≤ k * n := Nat.mul_le_mul_right n (by omega)
      have := i.isLt
      rw [Nat.mul_comm n k]
      omega
    · dsimp only [f]
      have := (τ₀.symm i).isLt
      have hkn : n ≤ k * n := Nat.le_mul_of_pos_left n (by omega)
      rw [Nat.mul_comm n k]
      omega
    · dsimp only [f]
      have hb : b.val + 3 ≤ k := by have := b.isLt; omega
      have hkn := Nat.mul_le_mul_right n hb
      rw [show (b.val + 3) * n = (b.val + 2) * n + n by ring] at hkn
      have := (τ b (τ₀.symm i)).isLt
      rw [Nat.mul_comm n k]
      omega
  · rintro (i₁ | ⟨i₁, a₁⟩) (i₂ | ⟨i₂, a₂⟩) hadj
    · rw [firecrackerGraph_adj_inl_inl, pathGraph_adj] at hadj
      dsimp only [f]
      rcases hadj with h | h
      · exact nat_coprime_of_odd_of_dist_eq_two ⟨_, rfl⟩ (Or.inl (by omega))
      · exact nat_coprime_of_odd_of_dist_eq_two ⟨_, rfl⟩ (Or.inr (by omega))
    · rw [firecrackerGraph_adj_inl_inr] at hadj
      rcases hadj with ⟨rfl, rfl⟩
      dsimp only [f]
      have h := (hτ₀' (τ₀.symm i₁)).symm
      simpa using h
    · rw [firecrackerGraph_adj_inr_inl] at hadj
      rcases hadj with ⟨rfl, rfl⟩
      dsimp only [f]
      have h := hτ₀' (τ₀.symm i₁)
      simpa using h
    · rw [firecrackerGraph_adj_inr_inr, starGraph_adj] at hadj
      rcases hadj with ⟨rfl, hne, h1 | h2⟩
      · subst h1
        rcases a₂ with _ | b
        · exact absurd rfl hne
        · dsimp only [f]
          exact hτ b (τ₀.symm i₁)
      · subst h2
        rcases a₁ with _ | b
        · exact absurd rfl hne.symm
        · dsimp only [f]
          exact (hτ b (τ₀.symm i₁)).symm

end Firecrackers

end Papers.arxiv_2208_08488
