module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maya Thankachy, Elias John Thomas, Ullas
   Chandran, James Tuite, Gabriele Di Stefano, Grahame Erskine, "On the Vertex Position Number
   of Graphs", arXiv:2209.00359, https://arxiv.org/abs/2209.00359. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.BlockGraph.Basic
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Papers.arxiv_2209_00359.Defs
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Block
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.CutVertex

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Vertex Position Numbers of Special Graph Classes

Formalization of Section 3 (Lemma 3.1, Theorem 3.2, Theorem 3.3, Lemma 3.4, Theorem 3.5, and
Corollary 3.6) of Thankachy, Thomas, Chandran, Tuite, Di Stefano, and Erskine
(`arXiv:2209.00359`) under standard Lean axioms:

1. **Distance constancy on components of $x$-position sets
   (`isVertexPositionSet_dist_eq_of_reachable_induce`, Lemma 3.1)**: any two vertices in the same
   connected component of $G[S_x]$ lie at equal distance from $x$ in $G$.
2. **Bipartite graphs (`upperVertexPositionNum_le_indepNum_of_colorable`, Theorem 3.2)**: for any
   connected finite 2-colorable graph $G$, $\mathrm{vp}(G) \le \alpha(G)$.
3. **Complete multipartite graphs (`vertexPositionNum_completeMultipartiteGraph`,
   `upperVertexPositionNum_completeMultipartiteGraph`, Theorem 3.3)**: exact formulas
   $p_x(K_{n_1,\dots,n_r}) = \max\{n - n_i, n_i - 1\}$ for $x \in V_i$ and
   $\mathrm{vp}(K_{n_1,\dots,n_r}) = n - n_r$ when $n_1 \ge \dots \ge n_r \ge 1$.
4. **Cut-vertex avoidance (`exists_maximum_isVertexPositionSet_not_isCutVertex`, Lemma 3.4)**:
   every connected finite graph possesses a maximum $x$-position set containing no cut vertices.
5. **Block graphs and trees (`vertexPositionNum_of_isBlockGraph`, Theorem 3.5;
   `vertexPositionNum_of_isTree`, Corollary 3.6)**: for any nontrivial connected finite block
   graph $G$ with $s$ simplicial vertices, $p_x(G) = s - 1$ if $x$ is simplicial and $s$
   otherwise; in particular, for any nontrivial finite tree $T$ with $\ell$ leaves,
   $p_x(T) = \ell - 1$ if $x$ is a leaf and $\ell$ otherwise.

## Source correspondence

All labels refer to `main.tex` (`arXiv:2209.00359`):
- `lem:constant distance` (Lemma 3.1): `isVertexPositionSet_dist_eq_of_reachable_induce`.
- `thm:bipartite graphs` (Theorem 3.2): `upperVertexPositionNum_le_indepNum_of_colorable`.
- `thm:multipartite graphs` (Theorem 3.3): `vertexPositionNum_completeMultipartiteGraph`,
  `upperVertexPositionNum_completeMultipartiteGraph`.
- Lemma 3.4 (line 754): `exists_maximum_isVertexPositionSet_not_isCutVertex`.
- Theorem 3.5 (line 761): `vertexPositionNum_of_isBlockGraph`.
- `cor:trees` (Corollary 3.6, line 772): `vertexPositionNum_of_isTree`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset SimpleGraph

namespace Papers.arxiv_2209_00359

/-! ### 1. Distance Constancy on Connected Components of $x$-Position Sets (Lemma 3.1) -/

section ConstantDistance

variable {V : Type*} {G : SimpleGraph V}

private lemma dist_le_dist_add_one_of_adj (hconn : G.Connected) {x u v : V} (hadj : G.Adj u v) :
    G.dist x v ≤ G.dist x u + 1 := by
  obtain ⟨p, hp⟩ := (hconn x u).exists_walk_length_eq_dist
  have hle : G.dist x v ≤ (p.concat hadj).length := G.dist_le (p.concat hadj)
  rw [Walk.length_concat, hp] at hle
  exact hle

private lemma dist_eq_of_isVertexPositionSet_of_adj (hconn : G.Connected) {x : V} {S : Set V}
    (hS : IsVertexPositionSet G x S) {u v : V} (hu : u ∈ S) (hv : v ∈ S) (hadj : G.Adj u v) :
    G.dist x u = G.dist x v := by
  have step {a b : V} (ha : a ∈ S) (hb : b ∈ S) (hab : G.Adj a b)
      (hstep : G.dist x b = G.dist x a + 1) : False := by
    obtain ⟨p, hp⟩ := (hconn x a).exists_walk_length_eq_dist
    let q : G.Walk x b := p.concat hab
    have hq_geo : q.IsGeodesic := by
      change q.length = G.dist x b
      rw [Walk.length_concat, hp, hstep]
    have ha_supp : a ∈ q.support := by
      simp [q, Walk.support_concat]
    exact hab.ne (hS hb hq_geo ha_supp ha)
  have h1 : G.dist x v ≤ G.dist x u + 1 := dist_le_dist_add_one_of_adj hconn hadj
  have h2 : G.dist x u ≤ G.dist x v + 1 := dist_le_dist_add_one_of_adj hconn hadj.symm
  by_contra hne
  rcases lt_trichotomy (G.dist x u) (G.dist x v) with hlt | heq | hgt
  · exact step hu hv hadj (by omega)
  · exact hne heq
  · exact step hv hu hadj.symm (by omega)

/-- Lemma 3.1: In a connected graph `G`, any two vertices of
an `x`-position set `S` that lie in the same connected component of `G.induce S` have the same
distance from `x` in `G`. -/
theorem isVertexPositionSet_dist_eq_of_reachable_induce (hconn : G.Connected) {x : V} {S : Set V}
    (hS : IsVertexPositionSet G x S) {y y' : S} (hreach : (G.induce S).Reachable y y') :
    G.dist x y = G.dist x y' := by
  obtain ⟨p⟩ := hreach
  induction p with
  | nil => rfl
  | @cons u v _ hadj _ ih =>
    exact (dist_eq_of_isVertexPositionSet_of_adj hconn hS u.2 v.2 hadj).trans ih

end ConstantDistance

/-! ### 2. Bipartite Graphs (Theorem 3.2) -/

section Bipartite

variable {V : Type*} {G : SimpleGraph V}

private lemma coloring_two_walk_even_iff (c : G.Coloring (Fin 2)) :
    ∀ {u v : V} (p : G.Walk u v), (c v = c u ↔ Even p.length)
  | u, _, .nil => by simp
  | u, v, .cons huw q => by
    rename_i w
    have hne : c u ≠ c w := c.valid huw
    have hflip : c v = c u ↔ ¬ (c v = c w) := by
      generalize hcu : c u = a
      generalize hcw : c w = b
      generalize hcv : c v = d
      fin_cases a <;> fin_cases b <;> fin_cases d <;> simp_all
    rw [hflip, coloring_two_walk_even_iff c q, Walk.length_cons, Nat.even_add_one]

private lemma isIndepSet_of_isVertexPositionSet_of_coloring (hconn : G.Connected)
    (c : G.Coloring (Fin 2)) {x : V} {S : Set V} (hS : IsVertexPositionSet G x S) :
    G.IsIndepSet S := by
  intro y hy z hz _ hadj
  have hreach : (G.induce S).Reachable ⟨y, hy⟩ ⟨z, hz⟩ := Adj.reachable hadj
  have hdist : G.dist x y = G.dist x z :=
    isVertexPositionSet_dist_eq_of_reachable_induce hconn hS hreach
  obtain ⟨py, hpy⟩ := (hconn x y).exists_walk_length_eq_dist
  obtain ⟨pz, hpz⟩ := (hconn x z).exists_walk_length_eq_dist
  have hcy : c y = c x ↔ Even (G.dist x y) := by
    rw [← hpy]
    exact coloring_two_walk_even_iff c py
  have hcz : c z = c x ↔ Even (G.dist x z) := by
    rw [← hpz]
    exact coloring_two_walk_even_iff c pz
  have heq : c y = c z := by
    by_cases he : Even (G.dist x y)
    · rw [hcy.mpr he, hcz.mpr (hdist ▸ he)]
    · have hny : c y ≠ c x := fun h ↦ he (hcy.mp h)
      have hnz : c z ≠ c x := fun h ↦ he (hdist ▸ hcz.mp h)
      generalize hx' : c x = a
      generalize hy' : c y = b
      generalize hz' : c z = d
      fin_cases a <;> fin_cases b <;> fin_cases d <;> simp_all
  exact c.valid hadj heq

/-- Theorem 3.2: For any connected finite bipartite (2-colorable)
graph `G`, `\mathrm{vp}(G) \le \alpha(G)`. -/
theorem upperVertexPositionNum_le_indepNum_of_colorable [Fintype V] (hconn : G.Connected)
    (hcol : G.Colorable 2) :
    upperVertexPositionNum G ≤ G.indepNum := by
  obtain ⟨c⟩ := hcol
  refine Finset.sup_le fun x _ ↦ ?_
  obtain ⟨S, hS, hcard⟩ := exists_finset_isVertexPositionSet_card_eq G x
  rw [← hcard]
  exact (isIndepSet_of_isVertexPositionSet_of_coloring hconn c hS).card_le_indepNum

end Bipartite

/-! ### 3. Complete Multipartite Graphs (Theorem 3.3) -/

section CompleteMultipartite

private lemma exists_ne_fin_of_two_le {r : ℕ} (hr : 2 ≤ r) (i : Fin r) :
    ∃ k : Fin r, k ≠ i := by
  by_cases hi0 : i.val = 0
  · refine ⟨⟨1, by omega⟩, fun h ↦ ?_⟩
    have : (1 : ℕ) = i.val := congrArg Fin.val h
    omega
  · refine ⟨⟨0, by omega⟩, fun h ↦ ?_⟩
    have : (0 : ℕ) = i.val := congrArg Fin.val h
    omega

private lemma connected_completeMultipartiteGraph {r : ℕ} (hr : 2 ≤ r) (n : Fin r → ℕ)
    (hn : ∀ i, 1 ≤ n i) :
    (completeMultipartiteGraph (fun j : Fin r ↦ Fin (n j))).Connected := by
  set K := completeMultipartiteGraph (fun j : Fin r ↦ Fin (n j))
  have hne : Nonempty (Σ j : Fin r, Fin (n j)) := ⟨⟨⟨0, by omega⟩, ⟨0, hn _⟩⟩⟩
  refine ⟨fun u v ↦ ?_⟩
  by_cases huv : u.1 ≠ v.1
  · exact Adj.reachable huv
  · push Not at huv
    obtain ⟨k, hku⟩ := exists_ne_fin_of_two_le hr u.1
    let w : Σ j : Fin r, Fin (n j) := ⟨k, ⟨0, hn k⟩⟩
    have h1 : K.Adj u w := Ne.symm hku
    have h2 : K.Adj w v := fun h ↦ hku (h.trans huv.symm)
    exact h1.reachable.trans h2.reachable

private lemma dist_completeMultipartiteGraph_eq_two {r : ℕ} (hr : 2 ≤ r) (n : Fin r → ℕ)
    (hn : ∀ i, 1 ≤ n i) {x y : Σ j : Fin r, Fin (n j)} (hpart : x.1 = y.1) (hxy : x ≠ y) :
    (completeMultipartiteGraph (fun j : Fin r ↦ Fin (n j))).dist x y = 2 := by
  set K := completeMultipartiteGraph (fun j : Fin r ↦ Fin (n j))
  have hconn : K.Connected := connected_completeMultipartiteGraph hr n hn
  obtain ⟨k, hkx⟩ := exists_ne_fin_of_two_le hr x.1
  let z : Σ j : Fin r, Fin (n j) := ⟨k, ⟨0, hn k⟩⟩
  have h1 : K.Adj x z := Ne.symm hkx
  have h2 : K.Adj z y := fun h ↦ hkx (h.trans hpart.symm)
  let p : K.Walk x y := .cons h1 (.cons h2 .nil)
  have hle : K.dist x y ≤ 2 := K.dist_le p
  have hne0 : K.dist x y ≠ 0 := fun h0 ↦ hxy (hconn.dist_eq_zero_iff.mp h0)
  have hne1 : K.dist x y ≠ 1 := fun h1' ↦ K.dist_eq_one_iff_adj.mp h1' hpart
  omega

private lemma card_filter_add_card_filter_not {α : Type*} (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x ↦ ¬ p x)).card = s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    by_cases hpa : p a <;> simp [Finset.filter_insert, ha, hpa] <;> omega

private lemma card_filter_part_eq {r : ℕ} (n : Fin r → ℕ) (i : Fin r) :
    (Finset.univ.filter fun w : Σ j : Fin r, Fin (n j) ↦ w.1 = i).card = n i := by
  have hbij : (Finset.univ : Finset (Fin (n i))).card =
      (Finset.univ.filter fun w : Σ j : Fin r, Fin (n j) ↦ w.1 = i).card := by
    refine Finset.card_bij (fun (a : Fin (n i)) _ ↦ (⟨i, a⟩ : Σ j : Fin r, Fin (n j)))
      (fun a _ ↦ by simp)
      (fun a₁ _ a₂ _ h ↦ by simpa using h)
      (fun w hw ↦ ?_)
    obtain ⟨j, b⟩ := w
    have hji : j = i := (Finset.mem_filter.mp hw).2
    subst hji
    exact ⟨b, Finset.mem_univ b, rfl⟩
  rw [← hbij, Finset.card_univ, Fintype.card_fin]

private lemma card_filter_part_ne {r : ℕ} (n : Fin r → ℕ) (i : Fin r) :
    (Finset.univ.filter fun w : Σ j : Fin r, Fin (n j) ↦ w.1 ≠ i).card =
      (∑ j, n j) - n i := by
  have hsum := card_filter_add_card_filter_not
    (Finset.univ : Finset (Σ j : Fin r, Fin (n j)))
    (fun w : Σ j : Fin r, Fin (n j) ↦ w.1 = i)
  rw [card_filter_part_eq n i, Finset.card_univ, Fintype.card_sigma] at hsum
  simp only [Fintype.card_fin] at hsum
  exact Nat.eq_sub_of_add_eq' hsum

/-- Theorem 3.3 (, first part): In a complete multipartite graph
`K_{n_1, ..., n_r}` with `r \ge 2` and `n_j \ge 1`, the `x`-position number of a vertex `x` in
the `i`-th partite set is `\max\{n - n_i, n_i - 1\}`. -/
theorem vertexPositionNum_completeMultipartiteGraph {r : ℕ} (hr : 2 ≤ r) (n : Fin r → ℕ)
    (hn : ∀ i, 1 ≤ n i) (i : Fin r) (a : Fin (n i)) :
    vertexPositionNum (completeMultipartiteGraph (fun j : Fin r ↦ Fin (n j))) ⟨i, a⟩ =
      max ((∑ j, n j) - n i) (n i - 1) := by
  classical
  set K := completeMultipartiteGraph (fun j : Fin r ↦ Fin (n j))
  let x : Σ j : Fin r, Fin (n j) := ⟨i, a⟩
  have hconn : K.Connected := connected_completeMultipartiteGraph hr n hn
  apply le_antisymm
  · obtain ⟨S, hS, hcard⟩ := exists_finset_isVertexPositionSet_card_eq K x
    rw [← hcard]
    by_cases hsame : ∃ y ∈ S, y.1 = i ∧ y ≠ x
    · obtain ⟨y, hyS, hyi, hyx⟩ := hsame
      let P_i : Finset (Σ j : Fin r, Fin (n j)) :=
        Finset.univ.filter fun w : Σ j : Fin r, Fin (n j) ↦ w.1 = i
      have hsub : S ⊆ P_i.erase x := by
        intro z hzS
        have hzx : z ≠ x := fun h ↦ hS.not_mem_self (hconn x y) hyS hyx (h ▸ hzS)
        have hzi : z.1 = i := by
          by_contra hzni
          have h1 : K.Adj x z := Ne.symm hzni
          have h2 : K.Adj z y := fun h ↦ hzni (h.trans hyi)
          let p : K.Walk x y := .cons h1 (.cons h2 .nil)
          have hp_geo : p.IsGeodesic := by
            change p.length = K.dist x y
            rw [Walk.length_cons, Walk.length_cons, Walk.length_nil,
              dist_completeMultipartiteGraph_eq_two hr n hn hyi.symm hyx.symm]
          have hz_supp : z ∈ p.support := by simp [p]
          exact hzni ((congrArg Sigma.fst (hS hyS hp_geo hz_supp hzS)).trans hyi)
        exact Finset.mem_erase.mpr ⟨hzx, Finset.mem_filter.mpr ⟨Finset.mem_univ z, hzi⟩⟩
      have hx_mem : x ∈ P_i := Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩
      have hle : S.card ≤ n i - 1 := by
        calc
          S.card ≤ (P_i.erase x).card := Finset.card_le_card hsub
          _ = n i - 1 := by rw [Finset.card_erase_of_mem hx_mem, card_filter_part_eq n i]
      exact hle.trans (le_max_right _ _)
    · push Not at hsame
      by_cases hxS : x ∈ S
      · have hsub : S ⊆ {x} := by
          intro z hzS
          rw [Finset.mem_singleton]
          by_contra hzx
          exact hS.not_mem_self (hconn x z) hzS hzx hxS
        have hle1 : S.card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
        obtain ⟨k, hki⟩ := exists_ne_fin_of_two_le hr i
        have h1_le : 1 ≤ (∑ j, n j) - n i := by
          have hk_mem : ⟨k, ⟨0, hn k⟩⟩ ∈
              Finset.univ.filter fun w : Σ j : Fin r, Fin (n j) ↦ w.1 ≠ i :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hki⟩
          have hpos : 0 < (Finset.univ.filter fun w : Σ j : Fin r, Fin (n j) ↦ w.1 ≠ i).card :=
            Finset.card_pos.mpr ⟨_, hk_mem⟩
          rw [card_filter_part_ne n i] at hpos
          omega
        exact (hle1.trans h1_le).trans (le_max_left _ _)
      · have hsub : S ⊆ Finset.univ.filter fun w : Σ j : Fin r, Fin (n j) ↦ w.1 ≠ i := by
          intro z hzS
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ z, fun hzi ↦ ?_⟩
          exact hxS (hsame z hzS hzi ▸ hzS)
        have hle : S.card ≤ (∑ j, n j) - n i := by
          calc
            S.card ≤ (Finset.univ.filter fun w : Σ j : Fin r, Fin (n j) ↦ w.1 ≠ i).card :=
              Finset.card_le_card hsub
            _ = (∑ j, n j) - n i := card_filter_part_ne n i
        exact hle.trans (le_max_left _ _)
  · refine max_le ?_ ?_
    · let S₁ : Finset (Σ j : Fin r, Fin (n j)) :=
        Finset.univ.filter fun w : Σ j : Fin r, Fin (n j) ↦ w.1 ≠ i
      have hS₁ : IsVertexPositionSet K x (S₁ : Set (Σ j : Fin r, Fin (n j))) := by
        refine (isVertexPositionSet_neighborSet K x).mono fun w hw ↦ ?_
        have hw' : w.1 ≠ i := (Finset.mem_filter.mp (Finset.mem_coe.mp hw)).2
        exact Ne.symm hw'
      rw [← card_filter_part_ne n i]
      exact hS₁.card_le_vertexPositionNum
    · let P_i : Finset (Σ j : Fin r, Fin (n j)) :=
        Finset.univ.filter fun w : Σ j : Fin r, Fin (n j) ↦ w.1 = i
      let S₂ : Finset (Σ j : Fin r, Fin (n j)) := P_i.erase x
      have hS₂ : IsVertexPositionSet K x (S₂ : Set (Σ j : Fin r, Fin (n j))) := by
        refine (isVertexPositionSet_edist_eq K x 2).mono fun w hw ↦ ?_
        have hw' := Finset.mem_erase.mp (Finset.mem_coe.mp hw)
        have hwi : w.1 = i := (Finset.mem_filter.mp hw'.2).2
        rw [Set.mem_ofPred_eq, ← (hconn x w).coe_dist_eq_edist,
          dist_completeMultipartiteGraph_eq_two hr n hn hwi.symm (Ne.symm hw'.1)]
        rfl
      have hx_mem : x ∈ P_i := Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩
      have hcard₂ : S₂.card = n i - 1 := by
        rw [Finset.card_erase_of_mem hx_mem, card_filter_part_eq n i]
      rw [← hcard₂]
      exact hS₂.card_le_vertexPositionNum

/-- Theorem 3.3 (, second part): When `n_1 \ge n_2 \ge \dots \ge
n_r \ge 1` (`r \ge 2`), `\mathrm{vp}(K_{n_1, ..., n_r}) = n - n_r`. -/
theorem upperVertexPositionNum_completeMultipartiteGraph {r : ℕ} (hr : 2 ≤ r) (n : Fin r → ℕ)
    (hn : ∀ i, 1 ≤ n i) (hanti : Antitone n) :
    upperVertexPositionNum (completeMultipartiteGraph (fun j : Fin r ↦ Fin (n j))) =
      (∑ j, n j) - n ⟨r - 1, by omega⟩ := by
  set K := completeMultipartiteGraph (fun j : Fin r ↦ Fin (n j))
  set iLast : Fin r := ⟨r - 1, by omega⟩
  let iZero : Fin r := ⟨0, by omega⟩
  have hne0 : iZero ≠ iLast := by
    intro h
    have : (0 : ℕ) = r - 1 := congrArg Fin.val h
    omega
  have hsum_ge : n iZero + n iLast ≤ ∑ j : Fin r, n j := by
    have h1 := Finset.add_sum_erase Finset.univ n (Finset.mem_univ iZero)
    have h2 := Finset.add_sum_erase (Finset.univ.erase iZero) n
      (Finset.mem_erase.mpr ⟨hne0.symm, Finset.mem_univ iLast⟩)
    omega
  apply le_antisymm
  · refine Finset.sup_le fun u _ ↦ ?_
    obtain ⟨i, a⟩ := u
    rw [vertexPositionNum_completeMultipartiteGraph hr n hn i a]
    have hle_last : n iLast ≤ n i := hanti (Fin.le_def.mpr (by simp [iLast]; omega))
    have hge_zero : n i ≤ n iZero := hanti (Fin.le_def.mpr (by simp [iZero]))
    omega
  · let xLast : Σ j : Fin r, Fin (n j) := ⟨iLast, ⟨0, hn iLast⟩⟩
    have hle := vertexPositionNum_le_upperVertexPositionNum K xLast
    rw [vertexPositionNum_completeMultipartiteGraph hr n hn iLast ⟨0, hn iLast⟩] at hle
    have hlast_le_zero : n iLast ≤ n iZero := hanti (Fin.le_def.mpr (by simp [iZero, iLast]))
    omega

end CompleteMultipartite

/-! ### 4. Cut-Vertex Avoidance in Maximum $x$-Position Sets (Lemma 3.4) -/

section CutVertices

variable {V : Type*} {G : SimpleGraph V}

private lemma not_isCutVertex_of_mem_maximum_isVertexPositionSet_self [Fintype V]
    (hconn : G.Connected) {x : V} {M : Finset V} (hM : IsVertexPositionSet G x (M : Set V))
    (hcard : M.card = vertexPositionNum G x) (hxM : x ∈ M) :
    ¬ G.IsCutVertex x := by
  classical
  intro hx
  rw [isCutVertex_iff_exists_forall_walk_mem_support] at hx
  obtain ⟨a, b, hax, hbx, _, hall⟩ := hx
  have hab : a ≠ b := by
    rintro rfl
    have hx_mem := hall .nil
    rw [Walk.support_nil, List.mem_singleton] at hx_mem
    exact hax hx_mem.symm
  have hpair_pos : IsVertexPositionSet G x (({a, b} : Finset V) : Set V) := by
    have step {u w : V} (huw : u ≠ w) (hwx : w ≠ x) (hall_wu : ∀ q : G.Walk w u, x ∈ q.support)
        {p : G.Walk x u} (hp : p.IsGeodesic) (hw_supp : w ∈ p.support) : False := by
      obtain ⟨p₁, p₂, hcat⟩ := p.mem_support_iff_exists_append.mp hw_supp
      subst hcat
      have hx_p₂ : x ∈ p₂.support := hall_wu p₂
      obtain ⟨q₁, q₂, hcat₂⟩ := p₂.mem_support_iff_exists_append.mp hx_p₂
      subst hcat₂
      have hp₁_pos : 1 ≤ p₁.length := hconn.pos_dist_of_ne hwx.symm |>.trans_le (G.dist_le p₁)
      have hq₂_ge : G.dist x u ≤ q₂.length := G.dist_le q₂
      have hlen : (p₁.append (q₁.append q₂)).length = G.dist x u := hp
      simp only [Walk.length_append] at hlen
      omega
    intro y hy p hp z hz hzS
    rw [Finset.coe_pair, Set.mem_insert_iff, Set.mem_singleton_iff] at hy hzS
    rcases hy with hy | hy <;> rcases hzS with hzS | hzS
    · exact hzS.trans hy.symm
    · have hall_ba : ∀ q : G.Walk b a, x ∈ q.support := fun q ↦ by
        have h1 : x ∈ q.reverse.support := hall q.reverse
        rw [Walk.support_reverse, List.mem_reverse] at h1
        exact h1
      exact (step (hy ▸ hab) (hzS ▸ hbx) (hy ▸ hall_ba) hp (hzS ▸ hz)).elim
    · exact (step (hy ▸ hab.symm) (hzS ▸ hax) (hy ▸ hall) hp (hzS ▸ hz)).elim
    · exact hzS.trans hy.symm
  have htwo : 2 ≤ M.card := by
    have hle : 2 ≤ vertexPositionNum G x :=
      (Finset.card_pair hab) ▸ hpair_pos.card_le_vertexPositionNum
    omega
  have herase : (M.erase x).card = M.card - 1 := Finset.card_erase_of_mem hxM
  obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < (M.erase x).card)
  rw [Finset.mem_erase] at hy
  exact hM.not_mem_self (hconn x y) hy.2 hy.1 hxM

private lemma exists_ne_connectedComponent_induce_compl_of_isCutVertex {v x : V}
    (hv : G.IsCutVertex v) (hvx : v ≠ x) :
    ∃ C : (G.induce ({v}ᶜ : Set V)).ConnectedComponent,
      C ≠ (G.induce ({v}ᶜ : Set V)).connectedComponentMk ⟨x, hvx.symm⟩ := by
  let G' := G.induce ({v}ᶜ : Set V)
  let x' : ({v}ᶜ : Set V) := ⟨x, hvx.symm⟩
  rw [isCutVertex_iff_exists_forall_walk_mem_support] at hv
  obtain ⟨a, b, hav, hbv, _, hall⟩ := hv
  have hnreach : ¬ G'.Reachable ⟨a, hav⟩ ⟨b, hbv⟩ := by
    rintro ⟨q⟩
    have hv_mem := hall (q.map (Embedding.induce ({v}ᶜ : Set V)).toHom)
    have hv_mem' : v ∈ List.map (Embedding.induce (G := G) ({v}ᶜ : Set V)).toHom q.support := by
      rw [← Walk.support_map]; exact hv_mem
    obtain ⟨w, _, hwv⟩ := List.mem_map.mp hv_mem'
    exact w.2 hwv
  have hne_comp : G'.connectedComponentMk ⟨a, hav⟩ ≠ G'.connectedComponentMk ⟨b, hbv⟩ :=
    fun h ↦ hnreach (ConnectedComponent.exact h)
  by_cases ha : G'.connectedComponentMk ⟨a, hav⟩ = G'.connectedComponentMk x'
  · exact ⟨G'.connectedComponentMk ⟨b, hbv⟩, fun hb ↦ hne_comp (ha.trans hb.symm)⟩
  · exact ⟨G'.connectedComponentMk ⟨a, hav⟩, ha⟩

private lemma mem_support_of_ne_connectedComponent_induce_compl {v x w : V} (hvx : v ≠ x)
    (hwv : w ≠ v)
    (hne : (G.induce ({v}ᶜ : Set V)).connectedComponentMk ⟨w, hwv⟩ ≠
      (G.induce ({v}ᶜ : Set V)).connectedComponentMk ⟨x, hvx.symm⟩)
    (p : G.Walk x w) :
    v ∈ p.support := by
  by_contra hvp
  have hall : ∀ u ∈ p.support, u ∈ ({v}ᶜ : Set V) := fun u hu huv ↦ hvp (huv ▸ hu)
  have hreach : (G.induce ({v}ᶜ : Set V)).Reachable ⟨x, hvx.symm⟩ ⟨w, hwv⟩ :=
    ⟨p.induce ({v}ᶜ : Set V) hall⟩
  exact hne (ConnectedComponent.sound hreach).symm

private lemma notMem_of_ne_connectedComponent_induce_compl (hconn : G.Connected) {v x w : V}
    (hvx : v ≠ x) (hwv : w ≠ v)
    (hne : (G.induce ({v}ᶜ : Set V)).connectedComponentMk ⟨w, hwv⟩ ≠
      (G.induce ({v}ᶜ : Set V)).connectedComponentMk ⟨x, hvx.symm⟩)
    {S : Set V} (hS : IsVertexPositionSet G x S) (hvS : v ∈ S) :
    w ∉ S := by
  intro hwS
  obtain ⟨p, hp⟩ := (hconn x w).exists_walk_length_eq_dist
  have hv_supp : v ∈ p.support :=
    mem_support_of_ne_connectedComponent_induce_compl hvx hwv hne p
  exact hwv (hS hwS hp hv_supp hvS).symm

private lemma isVertexPositionSet_erase_insert_of_ne_connectedComponent [DecidableEq V]
    (hconn : G.Connected) {v x u : V} (hvx : v ≠ x) (huv : u ≠ v)
    (hne : (G.induce ({v}ᶜ : Set V)).connectedComponentMk ⟨u, huv⟩ ≠
      (G.induce ({v}ᶜ : Set V)).connectedComponentMk ⟨x, hvx.symm⟩)
    {M : Finset V} (hM : IsVertexPositionSet G x (M : Set V)) (hvM : v ∈ M) :
    IsVertexPositionSet G x (((M.erase v) ∪ {u} : Finset V) : Set V) := by
  let G' := G.induce ({v}ᶜ : Set V)
  intro y hy p hp z hz hzS
  rw [Finset.coe_union, Finset.coe_erase, Finset.coe_singleton, Set.mem_union,
    Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_singleton_iff] at hy hzS
  rcases hy with ⟨hyM, hyv⟩ | hyu <;> rcases hzS with ⟨hzM, hzv⟩ | hzu
  · exact hM hyM hp hz hzM
  · rw [hzu] at hz
    obtain ⟨p₁, p₂, hcat⟩ := p.mem_support_iff_exists_append.mp hz
    subst hcat
    have hp₁_geo : p₁.IsGeodesic := hp.of_append_left
    have hv_supp₁ : v ∈ p₁.support :=
      mem_support_of_ne_connectedComponent_induce_compl hvx huv hne p₁
    obtain ⟨q₁, q₂, hcat₁⟩ := p₁.mem_support_iff_exists_append.mp hv_supp₁
    subst hcat₁
    have hv_supp : v ∈ ((q₁.append q₂).append p₂).support := by
      simp [Walk.mem_support_append_iff]
    exact (hyv (hM hyM hp hv_supp hvM).symm).elim
  · have hv_supp : v ∈ p.support :=
      mem_support_of_ne_connectedComponent_induce_compl hvx (hyu ▸ huv) (hyu ▸ hne) p
    obtain ⟨q₁, q₂, hcat⟩ := p.mem_support_iff_exists_append.mp hv_supp
    subst hcat
    have hq₁_geo : q₁.IsGeodesic := hp.of_append_left
    have hq₂_geo : q₂.IsGeodesic := hp.of_append_right
    rw [Walk.mem_support_append_iff] at hz
    rcases hz with hz₁ | hz₂
    · exact (hzv (hM hvM hq₁_geo hz₁ hzM)).elim
    · obtain ⟨r₁, r₂, hcat₂⟩ := q₂.mem_support_iff_exists_append.mp hz₂
      subst hcat₂
      have hv_not_r₂ : v ∉ r₂.support := by
        intro hvr₂
        obtain ⟨s₁, s₂, hcat₃⟩ := r₂.mem_support_iff_exists_append.mp hvr₂
        subst hcat₃
        have hr₁_pos : 1 ≤ r₁.length :=
          hconn.pos_dist_of_ne (Ne.symm hzv) |>.trans_le (G.dist_le r₁)
        have hs₂_ge : G.dist v u ≤ s₂.length := hyu ▸ G.dist_le s₂
        have hlen : (r₁.append (s₁.append s₂)).length = G.dist v u := hyu ▸ hq₂_geo
        simp only [Walk.length_append] at hlen
        omega
      have hall_r₂ : ∀ w ∈ r₂.support, w ∈ ({v}ᶜ : Set V) :=
        fun w hw hwv ↦ hv_not_r₂ (hwv ▸ hw)
      have hz_comp : G'.connectedComponentMk ⟨z, hzv⟩ = G'.connectedComponentMk ⟨u, huv⟩ :=
        ConnectedComponent.sound ⟨hyu ▸ r₂.induce ({v}ᶜ : Set V) hall_r₂⟩
      have hne_z : G'.connectedComponentMk ⟨z, hzv⟩ ≠
          G'.connectedComponentMk ⟨x, hvx.symm⟩ := hz_comp.symm ▸ hne
      exact (notMem_of_ne_connectedComponent_induce_compl hconn hvx hzv hne_z hM hvM hzM).elim
  · exact hzu.trans hyu.symm

private lemma exists_not_isCutVertex_in_component [Finite V] (hconn : G.Connected) (v : V)
    (C : (G.induce ({v}ᶜ : Set V)).ConnectedComponent) :
    ∃ (u : V) (huv : u ≠ v),
      (G.induce ({v}ᶜ : Set V)).connectedComponentMk ⟨u, huv⟩ = C ∧ ¬ G.IsCutVertex u := by
  classical
  have := Fintype.ofFinite V
  let G' := G.induce ({v}ᶜ : Set V)
  let S_C : Finset V := Finset.univ.filter fun w ↦
    ∃ hwv : w ≠ v, G'.connectedComponentMk ⟨w, hwv⟩ = C
  have hSC_ne : S_C.Nonempty := by
    dsimp only [S_C, G']
    refine Quot.inductionOn C fun ⟨w, hw⟩ ↦ ?_
    exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw, rfl⟩⟩
  obtain ⟨u, huSC, hmax⟩ := Finset.exists_max_image S_C (fun w ↦ G.dist v w) hSC_ne
  obtain ⟨huv, huC⟩ := (Finset.mem_filter.mp huSC).2
  refine ⟨u, huv, huC, fun hu_cut ↦ ?_⟩
  rw [isCutVertex_iff_exists_forall_walk_mem_support] at hu_cut
  obtain ⟨a, b, hau, hbu, _, hall⟩ := hu_cut
  obtain ⟨pa, hpa⟩ := (hconn a v).exists_walk_length_eq_dist
  obtain ⟨pb, hpb⟩ := (hconn v b).exists_walk_length_eq_dist
  have hu_ab : u ∈ (pa.append pb).support := hall (pa.append pb)
  rw [Walk.mem_support_append_iff] at hu_ab
  have step {w : V} (hwu : w ≠ u) {p : G.Walk v w} (hp : p.length = G.dist v w)
      (hup : u ∈ p.support) : False := by
    obtain ⟨q₁, q₂, hcat⟩ := p.mem_support_iff_exists_append.mp hup
    subst hcat
    have hq₂_pos : 1 ≤ q₂.length :=
      hconn.pos_dist_of_ne hwu.symm |>.trans_le (G.dist_le q₂)
    have hq₁_ge : G.dist v u ≤ q₁.length := G.dist_le q₁
    have hv_not_q₂ : v ∉ q₂.support := by
      intro hvq₂
      obtain ⟨r₁, r₂, hcat₂⟩ := q₂.mem_support_iff_exists_append.mp hvq₂
      subst hcat₂
      have hq₁_pos : 1 ≤ q₁.length :=
        hconn.pos_dist_of_ne huv.symm |>.trans_le (G.dist_le q₁)
      have hr₂_ge : G.dist v w ≤ r₂.length := G.dist_le r₂
      simp only [Walk.length_append] at hp
      omega
    have hwv : w ≠ v := fun hwv ↦ hv_not_q₂ (hwv ▸ q₂.end_mem_support)
    have hall_q₂ : ∀ z ∈ q₂.support, z ∈ ({v}ᶜ : Set V) :=
      fun z hz hzv ↦ hv_not_q₂ (hzv ▸ hz)
    have hwC : G'.connectedComponentMk ⟨w, hwv⟩ = C := by
      have hreach : G'.Reachable ⟨u, huv⟩ ⟨w, hwv⟩ := ⟨q₂.induce ({v}ᶜ : Set V) hall_q₂⟩
      exact (ConnectedComponent.sound hreach).symm.trans huC
    have hwSC : w ∈ S_C := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwv, hwC⟩
    have hle := hmax w hwSC
    rw [Walk.length_append] at hp
    omega
  rcases hu_ab with hua | hub
  · have hpa_rev : pa.reverse.length = G.dist v a := by
      rw [Walk.length_reverse, hpa, G.dist_comm]
    have hua_rev : u ∈ pa.reverse.support := by
      rw [Walk.support_reverse, List.mem_reverse]
      exact hua
    exact step hau hpa_rev hua_rev
  · exact step hbu hpb hub

/-- Lemma 3.4: For every connected finite graph `G` and every vertex `x`, there exists a maximum
`x`-position set containing no cut vertices of `G`. -/
theorem exists_maximum_isVertexPositionSet_not_isCutVertex [Fintype V] (hconn : G.Connected)
    (x : V) :
    ∃ S : Finset V, IsVertexPositionSet G x (S : Set V) ∧ S.card = vertexPositionNum G x ∧
      ∀ v ∈ S, ¬ G.IsCutVertex v := by
  classical
  let F : Finset (Finset V) := Finset.univ.powerset.filter fun S ↦
    IsVertexPositionSet G x (S : Set V) ∧ S.card = vertexPositionNum G x
  have hF_ne : F.Nonempty := by
    obtain ⟨S, hS, hcard⟩ := exists_finset_isVertexPositionSet_card_eq G x
    exact ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ S), hS, hcard⟩⟩
  obtain ⟨M, hMF, hmin⟩ :=
    Finset.exists_min_image F (fun S : Finset V ↦ (S.filter fun v ↦ G.IsCutVertex v).card) hF_ne
  obtain ⟨hM, hMcard⟩ := (Finset.mem_filter.mp hMF).2
  refine ⟨M, hM, hMcard, fun v hvM hv_cut ↦ ?_⟩
  have hvx : v ≠ x := fun hvx ↦
    not_isCutVertex_of_mem_maximum_isVertexPositionSet_self hconn hM hMcard (hvx ▸ hvM)
      (hvx ▸ hv_cut)
  obtain ⟨C, hC⟩ := exists_ne_connectedComponent_induce_compl_of_isCutVertex hv_cut hvx
  obtain ⟨u, huv, huC, hu_not_cut⟩ := exists_not_isCutVertex_in_component hconn v C
  have hne_u : (G.induce ({v}ᶜ : Set V)).connectedComponentMk ⟨u, huv⟩ ≠
      (G.induce ({v}ᶜ : Set V)).connectedComponentMk ⟨x, hvx.symm⟩ :=
    huC.symm ▸ hC
  have hu_not_M : u ∉ M :=
    notMem_of_ne_connectedComponent_induce_compl hconn hvx huv hne_u hM hvM
  let M' : Finset V := (M.erase v) ∪ {u}
  have hM'_pos : IsVertexPositionSet G x (M' : Set V) :=
    isVertexPositionSet_erase_insert_of_ne_connectedComponent hconn hvx huv hne_u hM hvM
  have hu_not_erase : u ∉ M.erase v := fun h ↦ hu_not_M (Finset.mem_of_mem_erase h)
  have hM'_card : M'.card = vertexPositionNum G x := by
    simp only [M', Finset.union_singleton, Finset.card_insert_of_notMem hu_not_erase,
      Finset.card_erase_of_mem hvM]
    have h1 := one_le_vertexPositionNum G x
    omega
  have hM'F : M' ∈ F :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ M'), hM'_pos, hM'_card⟩
  have hcut_eq : M'.filter (fun w ↦ G.IsCutVertex w) =
      (M.filter (fun w ↦ G.IsCutVertex w)).erase v := by
    ext w
    simp only [M', Finset.union_singleton, Finset.mem_filter, Finset.mem_insert,
      Finset.mem_erase]
    constructor
    · rintro ⟨rfl | ⟨hwv, hwM⟩, hw_cut⟩
      · exact (hu_not_cut hw_cut).elim
      · exact ⟨hwv, hwM, hw_cut⟩
    · rintro ⟨hwv, hwM, hw_cut⟩
      exact ⟨Or.inr ⟨hwv, hwM⟩, hw_cut⟩
  have hv_mem_cut : v ∈ M.filter (fun w ↦ G.IsCutVertex w) :=
    Finset.mem_filter.mpr ⟨hvM, hv_cut⟩
  have hlt : (M'.filter fun w ↦ G.IsCutVertex w).card <
      (M.filter fun w ↦ G.IsCutVertex w).card := by
    rw [hcut_eq]
    exact Finset.card_erase_lt_of_mem hv_mem_cut
  exact Nat.not_lt_of_le (hmin M' hM'F) hlt

end CutVertices

/-! ### 5. Block Graphs and Trees (Theorem 3.5 & Corollary 3.6) -/

section BlockGraphsAndTrees

variable {V : Type*} {G : SimpleGraph V}

private lemma isSimplicial_of_not_isCutVertex_of_isBlockGraph [Finite V]
    (hG : PaperLib.SimpleGraph.IsBlockGraph G) {v : V} (hv : ¬ G.IsCutVertex v) :
    G.IsSimplicial v := by
  obtain ⟨B, ⟨hB, hvB⟩, huniq⟩ := not_isCutVertex_iff_existsUnique_isBlock_mem.mp hv
  have hsub : G.neighborSet v ⊆ B := by
    intro w hw
    obtain ⟨C, hC, hvwC⟩ := ((mem_neighborSet G v w).mp hw).exists_isBlock_superset_pair
    have hCB : C = B := huniq C ⟨hC, hvwC (by simp)⟩
    exact hCB ▸ hvwC (by simp)
  exact Set.Pairwise.mono hsub (hG.isClique_of_isBlock hB)

private lemma exists_adj_last_of_length_pos :
    ∀ {a b : V} (w : G.Walk a b), 1 ≤ w.length →
      ∃ u, G.Adj u b ∧ ∃ w' : G.Walk a u, w'.length + 1 = w.length
  | _, _, .nil, hlen => by simp at hlen
  | a, _, .cons hab .nil, _ => ⟨a, hab, .nil, rfl⟩
  | a, _, .cons hab (.cons hbc r), _ => by
    obtain ⟨u, hud, w', hlen⟩ := exists_adj_last_of_length_pos (.cons hbc r) (by simp)
    exact ⟨u, hud, .cons hab w', by simp only [Walk.length_cons] at hlen ⊢; omega⟩

private lemma exists_adj_last_of_walk_ne {a b : V} (w : G.Walk a b) (hne : a ≠ b) :
    ∃ u, G.Adj u b ∧ ∃ w' : G.Walk a u, w'.length + 1 = w.length := by
  refine exists_adj_last_of_length_pos w ?_
  cases w with
  | nil => exact (hne rfl).elim
  | cons _ _ => simp

private lemma isVertexPositionSet_simplicial_diff_self (G : SimpleGraph V) (x : V) :
    IsVertexPositionSet G x {v : V | G.IsSimplicial v ∧ v ≠ x} := by
  intro y _ p hp z hz hzS
  by_contra hzy
  obtain ⟨q₁, q₂, hcat⟩ := p.mem_support_iff_exists_append.mp hz
  subst hcat
  obtain ⟨u, huz, q₁', hq₁_len⟩ := exists_adj_last_of_walk_ne q₁ (Ne.symm hzS.2)
  cases q₂ with
  | nil => exact hzy rfl
  | @cons _ w _ hzw q₂' =>
    have huw_ne : u ≠ w := by
      rintro rfl
      have hle : G.dist x y ≤ (q₁'.append q₂').length := G.dist_le (q₁'.append q₂')
      have hlen : (q₁.append (.cons hzw q₂')).length = G.dist x y := hp
      simp only [Walk.length_append, Walk.length_cons] at hle hlen
      omega
    have huw : G.Adj u w := hzS.1 huz.symm hzw huw_ne
    have hle : G.dist x y ≤ (q₁'.append (.cons huw q₂')).length :=
      G.dist_le (q₁'.append (.cons huw q₂'))
    have hlen : (q₁.append (.cons hzw q₂')).length = G.dist x y := hp
    simp only [Walk.length_append, Walk.length_cons] at hle hlen
    omega

private lemma two_le_card_isSimplicial_of_isBlockGraph [Fintype V] [Nontrivial V]
    [DecidablePred G.IsSimplicial] (hG : PaperLib.SimpleGraph.IsBlockGraph G) :
    2 ≤ (Finset.univ.filter fun v ↦ G.IsSimplicial v).card := by
  classical
  let S : Finset V := Finset.univ.filter fun v ↦ G.IsSimplicial v
  change 2 ≤ S.card
  by_cases hcut : ∀ v : V, ¬ G.IsCutVertex v
  · have hSuniv : S = Finset.univ := by
      ext v
      simp [S, isSimplicial_of_not_isCutVertex_of_isBlockGraph hG (hcut v)]
    rw [hSuniv, Finset.card_univ]
    exact Fintype.one_lt_card
  · push Not at hcut
    let P : Finset (V × V) := Finset.univ ×ˢ Finset.univ
    have hP_ne : P.Nonempty := ⟨⟨Classical.arbitrary V, Classical.arbitrary V⟩,
      Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩
    obtain ⟨⟨u, w⟩, _, hmax⟩ :=
      Finset.exists_max_image P (fun q : V × V ↦ G.dist q.1 q.2) hP_ne
    have huw : u ≠ w := by
      rintro rfl
      obtain ⟨y, hyu⟩ := exists_ne u
      have hpos : 1 ≤ G.dist u y := hG.connected.pos_dist_of_ne hyu.symm
      have hle := hmax (u, y) (Finset.mem_product.mpr ⟨Finset.mem_univ u, Finset.mem_univ y⟩)
      dsimp only at hle
      rw [G.dist_self] at hle
      omega
    have not_cut_of_max_dist {a b : V}
        (hmax_ab : ∀ q : V × V, G.dist q.1 q.2 ≤ G.dist a b) :
        ¬ G.IsCutVertex b := by
      intro hb_cut
      rw [isCutVertex_iff_exists_forall_walk_mem_support] at hb_cut
      obtain ⟨c, d, hcb, hdb, _, hall⟩ := hb_cut
      obtain ⟨pc, hpc⟩ := (hG.connected a c).exists_walk_length_eq_dist
      obtain ⟨pd, hpd⟩ := (hG.connected d a).exists_walk_length_eq_dist
      have hb_cd : b ∈ (pc.reverse.append pd.reverse).support := hall (pc.reverse.append pd.reverse)
      rw [Walk.mem_support_append_iff, Walk.support_reverse, Walk.support_reverse,
        List.mem_reverse, List.mem_reverse] at hb_cd
      have step {z : V} (hzb : z ≠ b) {p : G.Walk a z} (hp : p.length = G.dist a z)
          (hbp : b ∈ p.support) : False := by
        obtain ⟨q₁, q₂, hcat⟩ := p.mem_support_iff_exists_append.mp hbp
        subst hcat
        have hq₂_pos : 1 ≤ q₂.length :=
          hG.connected.pos_dist_of_ne hzb.symm |>.trans_le (G.dist_le q₂)
        have hq₁_ge : G.dist a b ≤ q₁.length := G.dist_le q₁
        have hle := hmax_ab (a, z)
        dsimp only at hle
        rw [Walk.length_append] at hp
        omega
      rcases hb_cd with hbc | hbd
      · exact step hcb hpc hbc
      · have hpd_rev : pd.reverse.length = G.dist a d := by
          rw [Walk.length_reverse, hpd, G.dist_comm]
        have hbd_rev : b ∈ pd.reverse.support := by
          rw [Walk.support_reverse, List.mem_reverse]
          exact hbd
        exact step hdb hpd_rev hbd_rev
    have hu_not_cut : ¬ G.IsCutVertex u :=
      not_cut_of_max_dist fun q ↦ by
        have h1 := hmax (q.2, q.1) (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
        dsimp only at h1
        rw [G.dist_comm (u := q.2) (v := q.1), G.dist_comm (u := u) (v := w)] at h1
        exact h1
    have hw_not_cut : ¬ G.IsCutVertex w :=
      not_cut_of_max_dist fun q ↦
        hmax q (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
    have huS : u ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ u,
        isSimplicial_of_not_isCutVertex_of_isBlockGraph hG hu_not_cut⟩
    have hwS : w ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ w,
        isSimplicial_of_not_isCutVertex_of_isBlockGraph hG hw_not_cut⟩
    have hpair : ({u, w} : Finset V) ⊆ S := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact huS
      · exact Finset.mem_singleton.mp hz' ▸ hwS
    rw [← Finset.card_pair huw]
    exact Finset.card_le_card hpair

/-- Theorem 3.5: For any nontrivial connected finite block graph `G` with `s` simplicial vertices,
`p_x(G) = s - 1` if `x` is simplicial, and `p_x(G) = s` otherwise. -/
theorem vertexPositionNum_of_isBlockGraph [Fintype V] [Nontrivial V]
    (hG : PaperLib.SimpleGraph.IsBlockGraph G) (x : V) :
    let := Classical.decPred G.IsSimplicial
    vertexPositionNum G x =
      if G.IsSimplicial x then (Finset.univ.filter fun v ↦ G.IsSimplicial v).card - 1
      else (Finset.univ.filter fun v ↦ G.IsSimplicial v).card := by
  classical
  let S : Finset V := Finset.univ.filter fun v ↦ G.IsSimplicial v
  have hlower : (S.erase x).card ≤ vertexPositionNum G x := by
    have hpos : IsVertexPositionSet G x ((S.erase x : Finset V) : Set V) := by
      refine (isVertexPositionSet_simplicial_diff_self G x).mono fun v hv ↦ ?_
      have hv' := Finset.mem_erase.mp (Finset.mem_coe.mp hv)
      exact ⟨(Finset.mem_filter.mp hv'.2).2, hv'.1⟩
    exact hpos.card_le_vertexPositionNum
  obtain ⟨M, hM, hMcard, hM_not_cut⟩ :=
    exists_maximum_isVertexPositionSet_not_isCutVertex hG.connected x
  have hM_sub_S : M ⊆ S := fun v hvM ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ v,
      isSimplicial_of_not_isCutVertex_of_isBlockGraph hG (hM_not_cut v hvM)⟩
  split_ifs with hx
  · have hxS : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
    rw [Finset.card_erase_of_mem hxS] at hlower
    apply le_antisymm _ hlower
    by_cases hv1 : vertexPositionNum G x ≤ 1
    · have hs2 : 2 ≤ S.card := two_le_card_isSimplicial_of_isBlockGraph hG
      omega
    · have hx_not_M : x ∉ M := by
        intro hxM
        have hsub : M ⊆ {x} := by
          intro y hyM
          rw [Finset.mem_singleton]
          by_contra hyx
          exact hM.not_mem_self (hG.connected x y) hyM hyx hxM
        have hle1 : M.card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
        omega
      have hM_sub_erase : M ⊆ S.erase x :=
        fun v hvM ↦ Finset.mem_erase.mpr ⟨fun hvx ↦ hx_not_M (hvx ▸ hvM), hM_sub_S hvM⟩
      rw [← hMcard]
      exact (Finset.card_le_card hM_sub_erase).trans_eq (Finset.card_erase_of_mem hxS)
  · have hx_not_S : x ∉ S := fun hxS ↦ hx (Finset.mem_filter.mp hxS).2
    rw [Finset.erase_eq_of_notMem hx_not_S] at hlower
    apply le_antisymm _ hlower
    rw [← hMcard]
    exact Finset.card_le_card hM_sub_S

private lemma isSimplicial_iff_degree_eq_one_of_isTree [Fintype V] [Nontrivial V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (v : V) :
    T.IsSimplicial v ↔ T.degree v = 1 := by
  classical
  refine ⟨fun hsimp ↦ ?_, fun hdeg ↦ ?_⟩
  · have hpos : 0 < T.degree v := by
      obtain ⟨w, hvw⟩ := exists_ne v
      obtain ⟨p⟩ := hT.connected v w
      cases p with
      | nil => exact (hvw rfl).elim
      | @cons _ u _ hvu _ =>
        exact Finset.card_pos.mpr ⟨u, (T.mem_neighborFinset v u).mpr hvu⟩
    by_contra hne1
    have htwo : 2 ≤ (T.neighborFinset v).card := by
      rw [T.card_neighborFinset_eq_degree]
      omega
    obtain ⟨u, hu, w, hw, huw⟩ := Finset.one_lt_card.mp htwo
    rw [T.mem_neighborFinset] at hu hw
    have hadj : T.Adj u w := hsimp hu hw huw
    obtain ⟨v₀, c, hc, _⟩ := (is3Clique_iff_exists_cycle_length_three (G := T)).mp
      ⟨{v, u, w}, is3Clique_triple_iff.mpr ⟨hu, hw, hadj⟩⟩
    exact hT.isAcyclic c hc
  · rw [← T.card_neighborFinset_eq_degree, Finset.card_eq_one] at hdeg
    obtain ⟨u, hu⟩ := hdeg
    intro a ha b hb hab
    have ha' : a ∈ T.neighborFinset v := (T.mem_neighborFinset v a).mpr ha
    have hb' : b ∈ T.neighborFinset v := (T.mem_neighborFinset v b).mpr hb
    rw [hu, Finset.mem_singleton] at ha' hb'
    exact (hab (ha'.trans hb'.symm)).elim

/-- Corollary 3.6: For any nontrivial finite tree `T` with `\ell` leaves,
`p_x(T) = \ell - 1` if `x` is a leaf, and `p_x(T) = \ell` otherwise. -/
theorem vertexPositionNum_of_isTree [Fintype V] [Nontrivial V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) (x : V) :
    vertexPositionNum T x =
      if T.degree x = 1 then (Finset.univ.filter fun v ↦ T.degree v = 1).card - 1
      else (Finset.univ.filter fun v ↦ T.degree v = 1).card := by
  rw [vertexPositionNum_of_isBlockGraph (PaperLib.SimpleGraph.IsTree.isBlockGraph hT) x]
  classical
  have hfilter : (Finset.univ.filter fun v ↦ T.IsSimplicial v) =
      (Finset.univ.filter fun v ↦ T.degree v = 1) := by
    ext v
    simp [isSimplicial_iff_degree_eq_one_of_isTree hT v]
  rw [hfilter]
  by_cases hx : T.degree x = 1
  · have hx' : T.IsSimplicial x := (isSimplicial_iff_degree_eq_one_of_isTree hT x).mpr hx
    simp [hx, hx']
  · have hx' : ¬ T.IsSimplicial x :=
      fun h ↦ hx ((isSimplicial_iff_degree_eq_one_of_isTree hT x).mp h)
    simp [hx, hx']

end BlockGraphsAndTrees

end Papers.arxiv_2209_00359
