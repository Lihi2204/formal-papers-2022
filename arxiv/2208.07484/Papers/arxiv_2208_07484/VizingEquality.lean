module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rey Anaya, Alvaro Belmonte, Nathan Shank,
   Elise Sinani, Bryan Walker, "Generalized Bondage Number: The $k$-synchronous bondage number
   of a graph", arXiv:2208.07484, https://arxiv.org/abs/2208.07484. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_07484.TreesAndComplete

/-!
# Equality Characterization in Vizing's Edge-Count Bound

Proves the full `"if and only if"` equality characterization of Vizing's (1965) domination
edge-count bound as cited in Anaya, Belmonte, Shank, Sinani, and Walker, *Generalized Bondage
Number: The $k$-synchronous bondage number of a graph* (`arXiv:2208.07484`):

A finite simple graph $G$ of order $n = |V|$ with domination number $\gamma(G) \ge 2$ satisfies
$|E(G)| = \lfloor (n - \gamma(G))(n - \gamma(G) + 2) / 2 \rfloor$ if and only if $G$ is the
disjoint union of $\gamma(G) - 2$ isolated vertices and a graph obtained by removing from an
$(n - \gamma(G) + 2)$-clique the edges belonging to a minimum edge covering.

## Main declarations

- `card_edgeFinset_eq_vizingBound_iff`: full `↔` characterization of equality in Vizing's bound
  for any finite simple graph $G$ with $\gamma(G) \ge 2$.
- `dominationNumber_and_card_edgeFinset_eq_vizingBound_iff`: joint `↔` characterization of
  $\gamma(G) = d \wedge |E(G)| = \mathrm{vizingBound}\,n\,d$ for any $2 \le d \le |V|$.

## Source correspondence

- `KSynchronousBondage.tex`, Theorem 4.10 (`\label{Vizing}`, lines 350–352; Vizing 1965):
  `card_edgeFinset_eq_vizingBound_iff`,
  `dominationNumber_and_card_edgeFinset_eq_vizingBound_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_07484

open SimpleGraph

variable {V : Type*}

/-! ### 1. Base Cases $n - \gamma(G) \in \{0, 1\}$ -/

/-- Case $n - d = 0$ of Vizing's equality characterization: an edgeless graph on $n = d \ge 2$
vertices is obtained by deleting the single edge of a $2$-clique. -/
private lemma exists_cliqueOn_deleteEdges_of_vizing_zero [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hd : 2 ≤ G.dominationNumber)
    (hM : Fintype.card V - G.dominationNumber = 0) (hcard : G.edgeFinset.card = 0) :
    ∃ (S : Finset V) (C : Finset (Sym2 V)),
      S.card = Fintype.card V - G.dominationNumber + 2 ∧
      IsMinEdgeCoverOn S C ∧
      G = (cliqueOn S).deleteEdges (C : Set (Sym2 V)) := by
  classical
  have hdom_le : G.dominationNumber ≤ (Finset.univ : Finset V).card := by
    rw [Finset.card_univ]; exact G.dominationNumber_le_card
  obtain ⟨S, _, hScard⟩ := Finset.exists_subset_card_eq (hd.trans hdom_le)
  obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hScard
  refine ⟨{u, v}, {s(u, v)}, by omega, ?_, ?_⟩
  · rw [isMinEdgeCoverOn_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      rw [Finset.mem_coe, Finset.mem_singleton] at he
      subst he
      simp [mem_edgeSet, huv]
    · intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact ⟨v, by simp, huv.symm, by simp⟩
      · rw [Finset.mem_singleton] at hw
        subst hw
        exact ⟨u, by simp, huv, by simp [Sym2.eq_swap]⟩
    · rw [Finset.card_singleton, hScard]
  · ext a b
    have hno : ¬ G.Adj a b := by
      intro hadj
      have hmem : s(a, b) ∈ G.edgeFinset := mem_edgeFinset.mpr hadj
      rw [Finset.card_eq_zero.mp hcard] at hmem
      exact Finset.notMem_empty _ hmem
    simp only [deleteEdges_adj, cliqueOn_adj, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_coe, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk]
    constructor
    · intro h; exact (hno h).elim
    · rintro ⟨⟨rfl | rfl, rfl | rfl, hab⟩, hnot⟩ <;> exfalso
      · exact hab rfl
      · exact hnot (Or.inl ⟨rfl, rfl⟩)
      · exact hnot (Or.inr ⟨rfl, rfl⟩)
      · exact hab rfl

/-- Case $n - d = 1$ of Vizing's equality characterization: a $1$-edge graph on $n = d + 1 \ge 3$
vertices is obtained by deleting a $2$-edge star from a $3$-clique containing the unique edge. -/
private lemma exists_cliqueOn_deleteEdges_of_vizing_one [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hd : 2 ≤ G.dominationNumber)
    (hM : Fintype.card V - G.dominationNumber = 1) (hcard : G.edgeFinset.card = 1) :
    ∃ (S : Finset V) (C : Finset (Sym2 V)),
      S.card = Fintype.card V - G.dominationNumber + 2 ∧
      IsMinEdgeCoverOn S C ∧
      G = (cliqueOn S).deleteEdges (C : Set (Sym2 V)) := by
  classical
  obtain ⟨e, he⟩ := Finset.card_eq_one.mp hcard
  induction e using Sym2.ind with | _ u v =>
  have huv_mem : s(u, v) ∈ G.edgeFinset := he ▸ Finset.mem_singleton_self _
  have huv_adj : G.Adj u v := mem_edgeFinset.mp huv_mem
  have huv : u ≠ v := huv_adj.ne
  have hrem_pos : 0 < (Finset.univ \ ({u, v} : Finset V)).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Finset.card_pair huv]
    omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hrem_pos
  have hwu : w ≠ u := by
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hw
    exact hw.2.1
  have hwv : w ≠ v := by
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hw
    exact hw.2.2
  let S : Finset V := {u, v, w}
  let C : Finset (Sym2 V) := {s(u, w), s(v, w)}
  have hu_not_vw : u ∉ ({v, w} : Finset V) := by simp [huv, hwu.symm]
  have hv_not_w : v ∉ ({w} : Finset V) := by simp [hwv.symm]
  have hScard : S.card = 3 := by
    dsimp [S]
    rw [Finset.card_insert_of_notMem hu_not_vw, Finset.card_insert_of_notMem hv_not_w,
      Finset.card_singleton]
  have hC_ne : s(u, w) ≠ s(v, w) := by
    simp [Sym2.eq, Sym2.rel_iff', huv, hwu.symm]
  have hCcard : C.card = 2 := Finset.card_pair hC_ne
  refine ⟨S, C, by omega, ?_, ?_⟩
  · rw [isMinEdgeCoverOn_iff]
    refine ⟨?_, ?_, by omega⟩
    · intro e' he'
      simp only [C, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at he'
      rcases he' with rfl | rfl <;>
        simp [S, mem_edgeSet, hwu.symm, hwv.symm]
    · intro x hx
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨w, by simp [S], hwu, by simp [C]⟩
      · exact ⟨w, by simp [S], hwv, by simp [C]⟩
      · exact ⟨u, by simp [S], hwu.symm, by simp [C, Sym2.eq_swap]⟩
  · ext a b
    have hadj_iff : G.Adj a b ↔ s(a, b) = s(u, v) := by
      rw [← mem_edgeSet, ← mem_edgeFinset, he, Finset.mem_singleton]
    rw [hadj_iff]
    simp only [S, C, deleteEdges_adj, cliqueOn_adj, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_coe, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk, not_or]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
        simp [huv, huv.symm, hwu.symm, hwv.symm]
    · rintro ⟨⟨rfl | rfl | rfl, rfl | rfl | rfl, hab⟩, h1, h2⟩
      · exact (hab rfl).elim
      · exact Or.inl ⟨rfl, rfl⟩
      · exact (h1.1 ⟨rfl, rfl⟩).elim
      · exact Or.inr ⟨rfl, rfl⟩
      · exact (hab rfl).elim
      · exact (h2.1 ⟨rfl, rfl⟩).elim
      · exact (h1.2 ⟨rfl, rfl⟩).elim
      · exact (h2.2 ⟨rfl, rfl⟩).elim
      · exact (hab rfl).elim

/-! ### 2. Structural Lemmas for the Case $n - \gamma(G) \ge 2$ -/

/-- Bipartite edge double-counting identity between two vertex finsets $A$ and $B$:
$\sum_{u \in A} |N_G(u) \cap B| = \sum_{y \in B} |N_G(y) \cap A|$. -/
private lemma sum_card_neighborFinset_inter_comm [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A B : Finset V) :
    ∑ u ∈ A, (G.neighborFinset u ∩ B).card = ∑ y ∈ B, (G.neighborFinset y ∩ A).card := by
  have h1 : ∀ u : V, (G.neighborFinset u ∩ B).card = ∑ y ∈ B, if G.Adj u y then 1 else 0 := by
    intro u; rw [← Finset.card_filter]; congr 1; ext y; simp [mem_neighborFinset, and_comm]
  have h2 : ∀ y : V, (G.neighborFinset y ∩ A).card = ∑ u ∈ A, if G.Adj u y then 1 else 0 := by
    intro y; rw [← Finset.card_filter]; congr 1; ext u
    simp [mem_neighborFinset, adj_comm, and_comm]
  simp_rw [h1, h2]; exact Finset.sum_comm

/-- For any vertex $u \in R$ in an induced subgraph $G' = G.\mathrm{induce}\,R$, its degree in $G'$
equals $|N_G(u) \cap R|$. -/
private lemma degree_induce_eq_card_neighborFinset_inter [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Finset V) (u : {x // x ∈ R}) :
    (G.induce (R : Set V)).degree u = (G.neighborFinset u.val ∩ R).card := by
  change ((G.induce (R : Set V)).neighborFinset u).card = (G.neighborFinset u.val ∩ R).card
  refine Finset.card_bij
    (fun (w : {x // x ∈ R}) (_ : w ∈ (G.induce (R : Set V)).neighborFinset u) ↦ w.val)
    (fun w hw ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h) (fun x hx ↦ ?_)
  · rw [mem_neighborFinset] at hw
    exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G u.val w.val).mpr hw, w.2⟩
  · rcases Finset.mem_inter.mp hx with ⟨hadj, hxR⟩
    exact ⟨⟨x, hxR⟩, (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset G u.val x).mp hadj), rfl⟩

/-- If $v \in V$ and $R = V \setminus N_G[v]$, then $\gamma(G) \le \gamma(G[R]) + 1$. -/
private lemma dominationNumber_le_induce_compl_closedNeighbor_add_one [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    G.dominationNumber ≤
      (G.induce
        ((Finset.univ \ insert v (G.neighborFinset v) : Finset V) : Set V)).dominationNumber +
      1 := by
  let R : Finset V := Finset.univ \ insert v (G.neighborFinset v)
  let G' := G.induce (R : Set V)
  obtain ⟨D', hD', hD'card⟩ := G'.exists_isDominatingSet_card_eq_dominationNumber
  let emb : {x // x ∈ R} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let D : Finset V := insert v (D'.map emb)
  have hDdom : G.IsDominatingSet (D : Set V) := by
    intro w hw
    have hwv : w ≠ v := fun h ↦ hw (Finset.mem_coe.mpr (h ▸ Finset.mem_insert_self v _))
    by_cases hwN : w ∈ G.neighborFinset v
    · exact ⟨v, Finset.mem_coe.mpr (Finset.mem_insert_self v _),
        ((mem_neighborFinset G v w).mp hwN).symm⟩
    · have hwR : w ∈ R := by simp [R, hwv, hwN]
      have hwD' : (⟨w, hwR⟩ : {x // x ∈ R}) ∉ (D' : Set {x // x ∈ R}) := fun hmem ↦
        hw (Finset.mem_coe.mpr
          (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨⟨w, hwR⟩, hmem, rfl⟩)))
      obtain ⟨z, hzD', hadj⟩ := hD' ⟨w, hwR⟩ hwD'
      exact ⟨z.val, Finset.mem_coe.mpr (Finset.mem_insert_of_mem
        (Finset.mem_map.mpr ⟨z, hzD', rfl⟩)), hadj⟩
  have hcard : D.card ≤ G'.dominationNumber + 1 := by
    rw [← hD'card, ← Finset.card_map emb]; exact Finset.card_insert_le v (D'.map emb)
  exact (G.dominationNumber_le_of_isDominatingSet hDdom).trans hcard

/-- If $a, b \in N_G(v)$ dominate the closed neighborhood $N_G[v] = \mathrm{insert}\,v\,N_G(v)$ and
$|V \setminus N_G[v]| = \gamma(G) - 1$, then $a$ and $b$ together have at most one neighbor in
$R = V \setminus N_G[v]$. -/
private lemma card_union_neighborFinset_inter_le_one [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V)
    (hR : (Finset.univ \ insert v (G.neighborFinset v)).card = G.dominationNumber - 1)
    {a b : V}
    (hdom : ∀ u ∈ insert v (G.neighborFinset v), u = a ∨ u = b ∨ G.Adj a u ∨ G.Adj b u) :
    (((G.neighborFinset a ∪ G.neighborFinset b) ∩
      (Finset.univ \ insert v (G.neighborFinset v))).card) ≤ 1 := by
  set N := G.neighborFinset v
  set R := Finset.univ \ insert v N
  set U := (G.neighborFinset a ∪ G.neighborFinset b) ∩ R
  let D : Finset V := insert a (insert b (R \ U))
  have hDdom : G.IsDominatingSet (D : Set V) := by
    intro u hu
    have hua : u ≠ a := fun h ↦ hu (Finset.mem_coe.mpr (h ▸ Finset.mem_insert_self a _))
    have hub : u ≠ b := fun h ↦ hu (Finset.mem_coe.mpr
      (Finset.mem_insert_of_mem (h ▸ Finset.mem_insert_self b (R \ U))))
    by_cases huN : u ∈ insert v N
    · rcases hdom u huN with h1 | h2 | hadj | hadj
      · exact (hua h1).elim
      · exact (hub h2).elim
      · exact ⟨a, Finset.mem_coe.mpr (Finset.mem_insert_self a _), hadj.symm⟩
      · exact ⟨b, Finset.mem_coe.mpr
          (Finset.mem_insert_of_mem (Finset.mem_insert_self b _)), hadj.symm⟩
    · have huR : u ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huN⟩
      have huU : u ∈ U := by
        by_contra huU
        exact hu (Finset.mem_coe.mpr (Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨huR, huU⟩))))
      rcases Finset.mem_union.mp (Finset.mem_inter.mp huU).1 with hadj | hadj
      · exact ⟨a, Finset.mem_coe.mpr (Finset.mem_insert_self a _),
          ((mem_neighborFinset G a u).mp hadj).symm⟩
      · exact ⟨b, Finset.mem_coe.mpr
          (Finset.mem_insert_of_mem (Finset.mem_insert_self b _)),
          ((mem_neighborFinset G b u).mp hadj).symm⟩
  have hle := G.dominationNumber_le_of_isDominatingSet hDdom
  have hDcard : D.card ≤ (R \ U).card + 2 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1)
  have hsdiff : (R \ U).card + U.card = R.card := by
    have hU : R ∩ U = U := Finset.inter_eq_right.mpr Finset.inter_subset_right
    have h := Finset.card_sdiff_add_card_inter R U
    rw [hU] at h; exact h
  omega

/-- Consequence of `card_union_neighborFinset_inter_le_one`: if $\{a, b\}$ dominates
$\mathrm{insert}\,v\,N_G(v)$ and $x_0 \in N_G(a) \cap R$, then every neighbor of $b$ in $R$ is
equal to $x_0$. -/
private lemma eq_of_mem_neighborFinset_inter_of_dom [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V)
    (hR : (Finset.univ \ insert v (G.neighborFinset v)).card = G.dominationNumber - 1)
    {a b x₀ x : V}
    (hdom : ∀ u ∈ insert v (G.neighborFinset v), u = a ∨ u = b ∨ G.Adj a u ∨ G.Adj b u)
    (hx₀ : x₀ ∈ G.neighborFinset a ∩ (Finset.univ \ insert v (G.neighborFinset v)))
    (hx : x ∈ G.neighborFinset b ∩ (Finset.univ \ insert v (G.neighborFinset v))) :
    x = x₀ := by
  have hle := card_union_neighborFinset_inter_le_one G v hR hdom
  refine Finset.card_le_one_iff.mp hle ?_ ?_
  · exact Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (Finset.mem_inter.mp hx).1,
      (Finset.mem_inter.mp hx).2⟩
  · exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_inter.mp hx₀).1,
      (Finset.mem_inter.mp hx₀).2⟩

/-- For any vertex $y \in N_G(v)$, the number of non-neighbors of $y$ in
$\mathrm{insert}\,v\,N_G(v) \setminus \{y\}$ plus $\deg_G(y)$ equals
$\deg_G(v) + |N_G(y) \cap R|$. -/
private lemma degree_add_card_nonNeighbors_in_closed [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) {y : V} (hy : y ∈ G.neighborFinset v) :
    G.degree y + (((insert v (G.neighborFinset v)).erase y) \ G.neighborFinset y).card =
      G.degree v +
        (G.neighborFinset y ∩ (Finset.univ \ insert v (G.neighborFinset v))).card := by
  set N := G.neighborFinset v
  set R := Finset.univ \ insert v N
  have hvN : v ∉ N := by simp [N]
  have hy_ins : y ∈ insert v N := Finset.mem_insert_of_mem hy
  have herase_card : ((insert v N).erase y).card = G.degree v := by
    rw [Finset.card_erase_of_mem hy_ins, Finset.card_insert_of_notMem hvN]; rfl
  have hinter_eq : (insert v N).erase y ∩ G.neighborFinset y =
      G.neighborFinset y ∩ insert v N := by
    ext w; simp only [Finset.mem_inter, Finset.mem_erase, mem_neighborFinset]
    exact ⟨fun ⟨⟨_, hw⟩, hadj⟩ ↦ ⟨hadj, hw⟩,
      fun ⟨hadj, hw⟩ ↦ ⟨⟨hadj.ne.symm, hw⟩, hadj⟩⟩
  have hsdiff := Finset.card_sdiff_add_card_inter ((insert v N).erase y) (G.neighborFinset y)
  rw [hinter_eq, herase_card] at hsdiff
  have hdisj : Disjoint (G.neighborFinset y ∩ insert v N) (G.neighborFinset y ∩ R) :=
    Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right disjoint_sdiff_self_right
  have hunion : (G.neighborFinset y ∩ insert v N) ∪ (G.neighborFinset y ∩ R) =
      G.neighborFinset y := by
    ext w; simp only [Finset.mem_union, Finset.mem_inter, R, Finset.mem_sdiff, Finset.mem_univ,
      true_and]
    exact ⟨fun h ↦ h.elim And.left And.left,
      fun hw ↦ if h : w ∈ insert v N then Or.inl ⟨hw, h⟩ else Or.inr ⟨hw, h⟩⟩
  have hdeg : G.degree y =
      (G.neighborFinset y ∩ insert v N).card + (G.neighborFinset y ∩ R).card := by
    calc G.degree y = (G.neighborFinset y).card := rfl
      _ = ((G.neighborFinset y ∩ insert v N) ∪ (G.neighborFinset y ∩ R)).card := by rw [hunion]
      _ = (G.neighborFinset y ∩ insert v N).card + (G.neighborFinset y ∩ R).card :=
          Finset.card_union_of_disjoint hdisj
  omega

/-- Finite-sum deficit lemma: if $|N| = \Delta \ge 2$, $f(y) \le \Delta + 1$ for all $y \in N$,
and $\Delta(\Delta + 1) \le (\sum_{y \in N} f(y)) + 1$, then:
1. $\Delta \le f(y)$ for all $y \in N$;
2. there exists $y_1 \in N$ with $f(y_1) = \Delta + 1$;
3. if $y' \in N$ has $f(y') \le \Delta$, then $f(z) = \Delta + 1$ for all
   $z \in N \setminus \{y'\}$. -/
private lemma sum_ge_mul_sub_one_properties {N : Finset V} {f : V → ℕ} {Δ : ℕ}
    (hN : N.card = Δ) (hΔ : 2 ≤ Δ) (hle : ∀ y ∈ N, f y ≤ Δ + 1)
    (hsum : Δ * (Δ + 1) ≤ (∑ y ∈ N, f y) + 1) :
    (∀ y ∈ N, Δ ≤ f y) ∧
    (∃ y₁ ∈ N, f y₁ = Δ + 1) ∧
    (∀ y' ∈ N, f y' ≤ Δ → ∀ z ∈ N, z ≠ y' → f z = Δ + 1) := by
  classical
  have h1 : ∀ y ∈ N, Δ ≤ f y := by
    intro y hy
    have hsplit := (Finset.add_sum_erase N f hy).symm
    have hrest : ∑ z ∈ N.erase y, f z ≤ (Δ - 1) * (Δ + 1) := by
      calc ∑ z ∈ N.erase y, f z
          ≤ ∑ _z ∈ N.erase y, (Δ + 1) :=
            Finset.sum_le_sum (fun z hz ↦ hle z (Finset.mem_of_mem_erase hz))
        _ = (Δ - 1) * (Δ + 1) := by
            rw [Finset.sum_const, Finset.card_erase_of_mem hy, hN, smul_eq_mul]
    have hpoly : (Δ - 1) * (Δ + 1) + (Δ + 1) = Δ * (Δ + 1) := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
    omega
  refine ⟨h1, ?_, ?_⟩
  · by_contra! hno
    have hle_Δ : ∀ y ∈ N, f y ≤ Δ := fun y hy ↦ by
      have := hle y hy; have := hno y hy; omega
    have hub : ∑ y ∈ N, f y ≤ Δ * Δ := by
      calc ∑ y ∈ N, f y ≤ ∑ _y ∈ N, Δ := Finset.sum_le_sum hle_Δ
        _ = Δ * Δ := by rw [Finset.sum_const, hN, smul_eq_mul]
    have hpoly : Δ * (Δ + 1) = Δ * Δ + Δ := Nat.mul_add_one Δ Δ
    omega
  · intro y' hy' hfy' z hz hzy'
    have hz_er : z ∈ N.erase y' := Finset.mem_erase.mpr ⟨hzy', hz⟩
    have hsplit1 := (Finset.add_sum_erase N f hy').symm
    have hsplit2 := (Finset.add_sum_erase (N.erase y') f hz_er).symm
    have hcard_er2 : ((N.erase y').erase z).card = Δ - 2 := by
      rw [Finset.card_erase_of_mem hz_er, Finset.card_erase_of_mem hy', hN]; omega
    have hrest : ∑ w ∈ (N.erase y').erase z, f w ≤ (Δ - 2) * (Δ + 1) := by
      calc ∑ w ∈ (N.erase y').erase z, f w
          ≤ ∑ _w ∈ (N.erase y').erase z, (Δ + 1) :=
            Finset.sum_le_sum
              (fun w hw ↦ hle w (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw)))
        _ = (Δ - 2) * (Δ + 1) := by
            rw [Finset.sum_const, hcard_er2, smul_eq_mul]
    have hfz_le : f z ≤ Δ + 1 := hle z hz
    have hpoly : (Δ - 2) * (Δ + 1) + 2 * (Δ + 1) = Δ * (Δ + 1) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hΔ]
    omega

/-- Parity arithmetic identity: removing $\lfloor \Delta(\Delta + 2)/2 \rfloor$ edges from a
$(\Delta + 2)$-clique leaves $\lceil (\Delta + 2)/2 \rceil = (\Delta + 3)/2$ edges. -/
private lemma choose_two_sub_vizing_eq (Δ : ℕ) :
    (Δ + 2).choose 2 - Δ * (Δ + 2) / 2 = (Δ + 3) / 2 := by
  rw [Nat.choose_two_right]
  have hsub : Δ + 2 - 1 = Δ + 1 := by omega
  rw [hsub]
  by_cases hpar : Δ % 2 = 0
  · obtain ⟨q, rfl⟩ : ∃ q, Δ = 2 * q := ⟨Δ / 2, by omega⟩
    have h1 : (2 * q + 2) * (2 * q + 1) = 2 * (2 * q * q + 3 * q + 1) := by nlinarith
    have h2 : 2 * q * (2 * q + 2) = 2 * (2 * q * q + 2 * q) := by nlinarith
    rw [h1, h2, Nat.mul_div_right _ (by omega), Nat.mul_div_right _ (by omega)]; omega
  · obtain ⟨q, rfl⟩ : ∃ q, Δ = 2 * q + 1 := ⟨Δ / 2, by omega⟩
    have h1 : (2 * q + 1 + 2) * (2 * q + 1 + 1) = 2 * (2 * q * q + 5 * q + 3) := by nlinarith
    have h2 : (2 * q + 1) * (2 * q + 1 + 2) = 2 * (2 * q * q + 4 * q + 1) + 1 := by nlinarith
    rw [h1, h2, Nat.mul_div_right _ (by omega)]; omega

/-- Case $n - d \ge 2$ of Vizing's equality characterization: if $\gamma(G) \ge 2$,
$n - \gamma(G) \ge 2$, and $|E(G)| = \mathrm{vizingBound}\,n\,\gamma(G)$, then $G$ is obtained
by deleting a minimum edge cover $C$ from an $(n - \gamma(G) + 2)$-clique `cliqueOn S`. -/
private lemma exists_cliqueOn_deleteEdges_of_vizing_ge_two [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hd : 2 ≤ G.dominationNumber)
    (hM : 2 ≤ Fintype.card V - G.dominationNumber)
    (hcard : G.edgeFinset.card = vizingBound (Fintype.card V) G.dominationNumber) :
    ∃ (S : Finset V) (C : Finset (Sym2 V)),
      S.card = Fintype.card V - G.dominationNumber + 2 ∧
      IsMinEdgeCoverOn S C ∧
      G = (cliqueOn S).deleteEdges (C : Set (Sym2 V)) := by
  classical
  set n := Fintype.card V
  set d := G.dominationNumber
  have hVne : (Finset.univ : Finset V).Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty, Finset.univ_eq_empty_iff] at hemp
    have : d = 0 := G.dominationNumber_of_isEmpty; omega
  obtain ⟨v, _, hvmax⟩ := Finset.exists_max_image Finset.univ (fun u ↦ G.degree u) hVne
  set N : Finset V := G.neighborFinset v
  set Δ : ℕ := G.degree v
  have hNcard : N.card = Δ := rfl
  have hvN : v ∉ N := by simp [N]
  set R : Finset V := Finset.univ \ insert v N
  have hins_card : (insert v N).card = Δ + 1 := by
    rw [Finset.card_insert_of_notMem hvN, hNcard]
  have hΔ_lt : Δ + 1 ≤ n := by
    rw [← hins_card]
    exact (Finset.card_le_card (Finset.subset_univ _)).trans (by simp [n])
  have hRcard : R.card = n - (Δ + 1) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hins_card]
  have hdom_vR : G.IsDominatingSet ((insert v R : Finset V) : Set V) := by
    intro u hu
    have huv : u ≠ v := fun h ↦ hu (Finset.mem_coe.mpr (h ▸ Finset.mem_insert_self v R))
    have huR : u ∉ R := fun h ↦ hu (Finset.mem_coe.mpr (Finset.mem_insert_of_mem h))
    have huN : u ∈ N := by
      by_contra huN; exact huR (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, by simp [huv, huN]⟩)
    exact ⟨v, Finset.mem_coe.mpr (Finset.mem_insert_self v R),
      ((mem_neighborFinset G v u).mp huN).symm⟩
  have hdom_le_n : d ≤ n := G.dominationNumber_le_card
  have hΔ_le : Δ ≤ n - d := by
    have hle := G.dominationNumber_le_of_isDominatingSet hdom_vR
    have hvR : v ∉ R := by simp [R]
    rw [Finset.card_insert_of_notMem hvR, hRcard] at hle; omega
  set t : ℕ := n - d - Δ
  have hΔt : Δ + t = n - d := by omega
  have hRcard_t : R.card = t + d - 1 := by omega
  have hy_inter_le : ∀ y ∈ N, (G.neighborFinset y ∩ R).card ≤ t + 1 := by
    intro y _
    let Sy : Finset V := insert v (insert y (R \ G.neighborFinset y))
    have hSy_dom : G.IsDominatingSet (Sy : Set V) := by
      intro u hu
      have huv : u ≠ v := fun h ↦ hu (Finset.mem_coe.mpr (h ▸ Finset.mem_insert_self v _))
      by_cases huN : u ∈ N
      · exact ⟨v, Finset.mem_coe.mpr (Finset.mem_insert_self v _),
          ((mem_neighborFinset G v u).mp huN).symm⟩
      · have huR : u ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, by simp [huv, huN]⟩
        have huNy : u ∈ G.neighborFinset y := by
          by_contra huNy; exact hu (Finset.mem_coe.mpr (Finset.mem_insert_of_mem
            (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨huR, huNy⟩))))
        exact ⟨y, Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_self y _)),
          ((mem_neighborFinset G y u).mp huNy).symm⟩
    have hdom_Sy := G.dominationNumber_le_of_isDominatingSet hSy_dom
    have hSy_card : Sy.card ≤ (R \ G.neighborFinset y).card + 2 :=
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1)
    have hsdiff : (R \ G.neighborFinset y).card + (G.neighborFinset y ∩ R).card = R.card := by
      rw [Finset.inter_comm, Finset.card_sdiff_add_card_inter]
    omega
  have hy_bound : ∀ y ∈ N, G.degree y + (G.neighborFinset y ∩ R).card ≤ Δ + t + 1 := by
    intro y hy
    have hdegy : G.degree y ≤ Δ := hvmax y (Finset.mem_univ y)
    have hinter := hy_inter_le y hy
    omega
  have hsum_y : ∑ y ∈ N, (G.degree y + (G.neighborFinset y ∩ R).card) ≤ Δ * (Δ + t + 1) := by
    calc ∑ y ∈ N, (G.degree y + (G.neighborFinset y ∩ R).card)
        ≤ ∑ _y ∈ N, (Δ + t + 1) := Finset.sum_le_sum hy_bound
      _ = Δ * (Δ + t + 1) := by rw [Finset.sum_const, hNcard, smul_eq_mul]
  have hR_deg : ∀ u ∈ R,
      G.degree u = (G.neighborFinset u ∩ N).card + (G.neighborFinset u ∩ R).card := by
    intro u hu
    have huv : ¬ G.Adj u v := fun hadj ↦
      (Finset.mem_sdiff.mp hu).2
        (Finset.mem_insert_of_mem ((mem_neighborFinset G v u).mpr hadj.symm))
    have hdisj : Disjoint (G.neighborFinset u ∩ N) (G.neighborFinset u ∩ R) :=
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right
        (Disjoint.mono_left (Finset.subset_insert v N) disjoint_sdiff_self_right)
    have hunion : (G.neighborFinset u ∩ N) ∪ (G.neighborFinset u ∩ R) = G.neighborFinset u := by
      ext w; simp only [Finset.mem_union, Finset.mem_inter]
      refine ⟨fun h ↦ h.elim And.left And.left, fun hw ↦ ?_⟩
      have hwv : w ≠ v := fun h ↦ huv (h ▸ (mem_neighborFinset G u w).mp hw)
      by_cases hwN : w ∈ N
      · exact Or.inl ⟨hw, hwN⟩
      · exact Or.inr ⟨hw, Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, by simp [hwv, hwN]⟩⟩
    calc G.degree u = (G.neighborFinset u).card := rfl
      _ = ((G.neighborFinset u ∩ N) ∪ (G.neighborFinset u ∩ R)).card := by rw [hunion]
      _ = (G.neighborFinset u ∩ N).card + (G.neighborFinset u ∩ R).card :=
          Finset.card_union_of_disjoint hdisj
  have hsplit : 2 * G.edgeFinset.card =
      Δ + ∑ y ∈ N, (G.degree y + (G.neighborFinset y ∩ R).card) +
        ∑ u ∈ R, (G.neighborFinset u ∩ R).card := by
    have huniv : (Finset.univ : Finset V) = insert v N ∪ R := by ext u; simp [R]
    have hsum_N : ∑ y ∈ N, G.degree y + ∑ y ∈ N, (G.neighborFinset y ∩ R).card =
        ∑ y ∈ N, (G.degree y + (G.neighborFinset y ∩ R).card) := Finset.sum_add_distrib.symm
    calc 2 * G.edgeFinset.card = ∑ u : V, G.degree u :=
          G.sum_degrees_eq_twice_card_edges.symm
      _ = ∑ u ∈ insert v N ∪ R, G.degree u := by rw [← huniv]
      _ = (∑ u ∈ insert v N, G.degree u) + ∑ u ∈ R, G.degree u :=
          Finset.sum_union disjoint_sdiff_self_right
      _ = Δ + (∑ y ∈ N, G.degree y) +
            ∑ u ∈ R, ((G.neighborFinset u ∩ N).card + (G.neighborFinset u ∩ R).card) := by
          rw [Finset.sum_insert hvN, Finset.sum_congr rfl hR_deg]
      _ = Δ + ∑ y ∈ N, (G.degree y + (G.neighborFinset y ∩ R).card) +
            ∑ u ∈ R, (G.neighborFinset u ∩ R).card := by
          rw [Finset.sum_add_distrib, sum_card_neighborFinset_inter_comm G R N]; omega
  have hR_sum : ∑ u ∈ R, (G.neighborFinset u ∩ R).card ≤ t * (t + 2) := by
    let G' := G.induce (R : Set V)
    have hdom_G' : d ≤ G'.dominationNumber + 1 :=
      dominationNumber_le_induce_compl_closedNeighbor_add_one G v
    by_cases hG'2 : 2 ≤ G'.dominationNumber
    · have ih_R := card_edgeFinset_le_vizingBound G' hG'2
      have hcard_R : Fintype.card (R : Set V) = R.card := Fintype.card_coe R
      rw [vizingBound_def, hcard_R] at ih_R
      have hdeg_G' : ∑ u : (R : Set V), G'.degree u ≤
          (R.card - G'.dominationNumber) * (R.card - G'.dominationNumber + 2) := by
        rw [G'.sum_degrees_eq_twice_card_edges]; omega
      have hsum_eq : ∑ u : (R : Set V), G'.degree u =
          ∑ u ∈ R, (G.neighborFinset u ∩ R).card := by
        change ∑ u : {x // x ∈ R}, (G.induce (R : Set V)).degree u = _
        simp_rw [degree_induce_eq_card_neighborFinset_inter G R]
        exact Finset.sum_coe_sort R (fun x ↦ (G.neighborFinset x ∩ R).card)
      rw [← hsum_eq]
      have hsub_le : R.card - G'.dominationNumber ≤ t := by omega
      exact hdeg_G'.trans (Nat.mul_le_mul hsub_le (Nat.add_le_add_right hsub_le 2))
    · have hR_le_t1 : R.card ≤ t + 1 := by omega
      have hu_le : ∀ u ∈ R, (G.neighborFinset u ∩ R).card ≤ t := by
        intro u hu
        have hsub : G.neighborFinset u ∩ R ⊆ R.erase u := fun w hw ↦
          Finset.mem_erase.mpr
            ⟨((mem_neighborFinset G u w).mp (Finset.mem_inter.mp hw).1).ne.symm,
              (Finset.mem_inter.mp hw).2⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hu] at hle; omega
      calc ∑ u ∈ R, (G.neighborFinset u ∩ R).card
          ≤ ∑ _u ∈ R, t := Finset.sum_le_sum hu_le
        _ = R.card * t := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (t + 1) * t := Nat.mul_le_mul_right t hR_le_t1
        _ ≤ t * (t + 2) := by nlinarith
  have h2card_ge : (Δ + t) * (Δ + t + 2) ≤ 2 * G.edgeFinset.card + 1 := by
    rw [hcard, vizingBound_def, ← hΔt]; omega
  have hΔ_pos : 1 ≤ Δ := by
    by_contra! hΔ0
    have hdeg0 : ∀ u : V, G.degree u = 0 := fun u ↦ by
      have := hvmax u (Finset.mem_univ u); omega
    have hsum0 : 2 * G.edgeFinset.card = 0 := by
      rw [← G.sum_degrees_eq_twice_card_edges]
      exact Finset.sum_eq_zero (fun u _ ↦ hdeg0 u)
    have hM2 : 4 ≤ (Δ + t) * (Δ + t + 2) := by
      calc 4 = 2 * 2 := rfl
        _ ≤ (Δ + t) * (Δ + t + 2) := Nat.mul_le_mul (by omega) (by omega)
    omega
  have ht0 : t = 0 := by
    by_contra ht_ne
    have hub : 2 * G.edgeFinset.card ≤ Δ + Δ * (Δ + t + 1) + t * (t + 2) := by omega
    by_cases h11 : Δ = 1 ∧ t = 1
    · rcases h11 with ⟨hΔ1, ht1⟩
      have hcard4 : G.edgeFinset.card = 4 := by
        rw [hcard, vizingBound_def, ← hΔt, hΔ1, ht1]
      have hub7 : 2 * G.edgeFinset.card ≤ 7 := by
        calc 2 * G.edgeFinset.card ≤ Δ + Δ * (Δ + t + 1) + t * (t + 2) := hub
          _ = 7 := by rw [hΔ1, ht1]
      omega
    · have hprod : 2 ≤ Δ * t := by
        rcases (by omega : 2 ≤ Δ ∨ 2 ≤ t) with hΔ2 | ht2
        · calc 2 = 2 * 1 := rfl
            _ ≤ Δ * t := Nat.mul_le_mul hΔ2 (by omega)
        · calc 2 = 1 * 2 := rfl
            _ ≤ Δ * t := Nat.mul_le_mul hΔ_pos ht2
      have hpoly : Δ + Δ * (Δ + t + 1) + t * (t + 2) + Δ * t =
          (Δ + t) * (Δ + t + 2) := by nlinarith
      omega
  have hΔ_eq : Δ = n - d := by omega
  have hΔ2 : 2 ≤ Δ := by omega
  have hRcard_d : R.card = d - 1 := by omega
  have hR_sum0 : ∑ u ∈ R, (G.neighborFinset u ∩ R).card = 0 := by
    have : ∑ u ∈ R, (G.neighborFinset u ∩ R).card ≤ 0 := by simpa [ht0] using hR_sum
    omega
  have hR_empty : ∀ u ∈ R, G.neighborFinset u ∩ R = ∅ := fun u hu ↦
    Finset.card_eq_zero.mp ((Finset.sum_eq_zero_iff.mp hR_sum0) u hu)
  have hy_inter_le1 : ∀ y ∈ N, (G.neighborFinset y ∩ R).card ≤ 1 := fun y hy ↦ by
    simpa [ht0] using hy_inter_le y hy
  have hy_le1 : ∀ y ∈ N, G.degree y + (G.neighborFinset y ∩ R).card ≤ Δ + 1 := fun y hy ↦ by
    simpa [ht0] using hy_bound y hy
  have hsum_y_ge : Δ * (Δ + 1) ≤
      (∑ y ∈ N, (G.degree y + (G.neighborFinset y ∩ R).card)) + 1 := by
    have : Δ * (Δ + 2) ≤ 2 * G.edgeFinset.card + 1 := by simpa [ht0] using h2card_ge
    have h1 : Δ * (Δ + 2) = Δ + Δ * (Δ + 1) := by nlinarith
    omega
  obtain ⟨hfy_ge, ⟨y₁, hy₁N, hfy₁⟩, hfy_other⟩ :=
    sum_ge_mul_sub_one_properties hNcard hΔ2 hy_le1 hsum_y_ge
  let A : V → Finset V := fun y ↦ ((insert v N).erase y) \ G.neighborFinset y
  have hA_eq : ∀ y ∈ N, G.degree y + (A y).card = Δ + (G.neighborFinset y ∩ R).card :=
    fun y hy ↦ degree_add_card_nonNeighbors_in_closed G v hy
  have hA_mem : ∀ {y u : V}, u ∈ insert v N → u ≠ y → ¬ G.Adj y u → u ∈ A y := by
    intro y u hu huy hnot
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨huy, hu⟩,
      fun h ↦ hnot ((mem_neighborFinset G y u).mp h)⟩
  have hdom_of_mem_A : ∀ {y w : V}, (A y).card ≤ 1 → w ∈ A y →
      ∀ u ∈ insert v N, u = y ∨ u = w ∨ G.Adj y u := by
    intro y w hcardA hw u hu
    by_cases huy : u = y
    · exact Or.inl huy
    · by_cases hadj : G.Adj y u
      · exact Or.inr (Or.inr hadj)
      · exact Or.inr (Or.inl (Finset.card_le_one_iff.mp hcardA (hA_mem hu huy hadj) hw))
  have hy₁_deg : G.degree y₁ ≤ Δ := hvmax y₁ (Finset.mem_univ y₁)
  have hy₁_inter : (G.neighborFinset y₁ ∩ R).card = 1 := by
    have := hy_inter_le1 y₁ hy₁N; omega
  have hy₁_Acard : (A y₁).card = 1 := by
    have := hA_eq y₁ hy₁N; omega
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset y₁ ∩ R).card)
  have hx₀R : x₀ ∈ R := (Finset.mem_inter.mp hx₀).2
  obtain ⟨y₁', hy₁'A⟩ := Finset.card_pos.mp (by omega : 0 < (A y₁).card)
  have hy₁'_er : y₁' ∈ (insert v N).erase y₁ := (Finset.mem_sdiff.mp hy₁'A).1
  have hy₁'_ne : y₁' ≠ y₁ := (Finset.mem_erase.mp hy₁'_er).1
  have hy₁'_not_adj : ¬ G.Adj y₁ y₁' := fun hadj ↦
    (Finset.mem_sdiff.mp hy₁'A).2 ((mem_neighborFinset G y₁ y₁').mpr hadj)
  have hy₁'N : y₁' ∈ N := by
    rcases Finset.mem_insert.mp (Finset.mem_erase.mp hy₁'_er).2 with hEq | hmem
    · exfalso; rw [hEq] at hy₁'_not_adj
      exact hy₁'_not_adj ((mem_neighborFinset G v y₁).mp hy₁N).symm
    · exact hmem
  have hy₁'_R : ∀ x ∈ G.neighborFinset y₁' ∩ R, x = x₀ := by
    intro x hx
    have hdom_y₁y₁' : ∀ u ∈ insert v N, u = y₁ ∨ u = y₁' ∨ G.Adj y₁ u ∨ G.Adj y₁' u := by
      intro u hu
      rcases hdom_of_mem_A (by omega) hy₁'A u hu with h1 | h2 | h3
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl h3))
    exact eq_of_mem_neighborFinset_inter_of_dom G v hRcard_d hdom_y₁y₁' hx₀ hx
  have hall_N_R : ∀ z ∈ N, ∀ x ∈ G.neighborFinset z ∩ R, x = x₀ := by
    intro z hzN x hx
    rcases eq_or_ne z y₁ with rfl | hzy₁
    · exact Finset.card_le_one_iff.mp (by omega : (G.neighborFinset z ∩ R).card ≤ 1) hx hx₀
    · rcases eq_or_ne z y₁' with rfl | hzy₁'
      · exact hy₁'_R x hx
      · by_cases hadj : G.Adj y₁' z
        · have hdom_y₁z : ∀ u ∈ insert v N, u = y₁ ∨ u = z ∨ G.Adj y₁ u ∨ G.Adj z u := by
            intro u hu
            rcases hdom_of_mem_A (by omega) hy₁'A u hu with h1 | rfl | h3
            · exact Or.inl h1
            · exact Or.inr (Or.inr (Or.inr hadj.symm))
            · exact Or.inr (Or.inr (Or.inl h3))
          exact eq_of_mem_neighborFinset_inter_of_dom G v hRcard_d hdom_y₁z hx₀ hx
        · have hy₁_in_Ay₁' : y₁ ∈ A y₁' :=
            hA_mem (Finset.mem_insert_of_mem hy₁N) hy₁'_ne.symm
              (fun h ↦ hy₁'_not_adj h.symm)
          have hz_in_Ay₁' : z ∈ A y₁' :=
            hA_mem (Finset.mem_insert_of_mem hzN) hzy₁' hadj
          have hpair_sub : ({y₁, z} : Finset V) ⊆ A y₁' := by
            intro w hw
            rcases Finset.mem_insert.mp hw with rfl | hw
            · exact hy₁_in_Ay₁'
            · rw [Finset.mem_singleton] at hw; exact hw ▸ hz_in_Ay₁'
          have hAy₁'_ge2 : 2 ≤ (A y₁').card := by
            have := Finset.card_le_card hpair_sub
            rw [Finset.card_pair (Ne.symm hzy₁)] at this; exact this
          have hy₁'_deg : G.degree y₁' ≤ Δ := hvmax y₁' (Finset.mem_univ y₁')
          have hy₁'_eq := hA_eq y₁' hy₁'N
          have hy₁'_ge := hfy_ge y₁' hy₁'N
          have hy₁'_inter_le := hy_inter_le1 y₁' hy₁'N
          have hy₁'_inter1 : (G.neighborFinset y₁' ∩ R).card = 1 := by omega
          have hfy₁'_le : G.degree y₁' + (G.neighborFinset y₁' ∩ R).card ≤ Δ := by omega
          obtain ⟨x₁, hx₁⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset y₁' ∩ R).card)
          have hx₀_y₁' : x₀ ∈ G.neighborFinset y₁' ∩ R := by
            have := hy₁'_R x₁ hx₁; exact this ▸ hx₁
          have hfz : G.degree z + (G.neighborFinset z ∩ R).card = Δ + 1 :=
            hfy_other y₁' hy₁'N hfy₁'_le z hzN hzy₁'
          have hz_deg : G.degree z ≤ Δ := hvmax z (Finset.mem_univ z)
          have hz_inter_le := hy_inter_le1 z hzN
          have hz_eq := hA_eq z hzN
          have hAz_card : (A z).card = 1 := by omega
          have hy₁'_in_Az : y₁' ∈ A z :=
            hA_mem (Finset.mem_insert_of_mem hy₁'N) (Ne.symm hzy₁')
              (fun h ↦ hadj h.symm)
          have hdom_y₁'z : ∀ u ∈ insert v N, u = y₁' ∨ u = z ∨ G.Adj y₁' u ∨ G.Adj z u := by
            intro u hu
            rcases hdom_of_mem_A (by omega) hy₁'_in_Az u hu with h1 | h2 | h3
            · exact Or.inr (Or.inl h1)
            · exact Or.inl h2
            · exact Or.inr (Or.inr (Or.inr h3))
          exact eq_of_mem_neighborFinset_inter_of_dom G v hRcard_d hdom_y₁'z hx₀_y₁' hx
  let S : Finset V := insert x₀ (insert v N)
  have hx₀_not_ins : x₀ ∉ insert v N := (Finset.mem_sdiff.mp hx₀R).2
  have hScard : S.card = Δ + 2 := by
    rw [Finset.card_insert_of_notMem hx₀_not_ins, hins_card]
  have hadj_mem_S : ∀ {a b : V}, G.Adj a b → a ∈ S := by
    intro a b hadj
    by_cases ha_ins : a ∈ insert v N
    · exact Finset.mem_insert_of_mem ha_ins
    · have haR : a ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha_ins⟩
      have hbv : b ≠ v := fun h ↦
        ha_ins (Finset.mem_insert_of_mem ((mem_neighborFinset G v a).mpr (h ▸ hadj).symm))
      have hbR : b ∉ R := fun hb ↦ by
        have hmem : b ∈ G.neighborFinset a ∩ R :=
          Finset.mem_inter.mpr ⟨(mem_neighborFinset G a b).mpr hadj, hb⟩
        rw [hR_empty a haR] at hmem; exact Finset.notMem_empty b hmem
      have hbN : b ∈ N := by
        by_contra hbN
        exact hbR (Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, by simp [hbv, hbN]⟩)
      have ha_inter : a ∈ G.neighborFinset b ∩ R :=
        Finset.mem_inter.mpr ⟨(mem_neighborFinset G b a).mpr hadj.symm, haR⟩
      rw [hall_N_R b hbN a ha_inter]
      exact Finset.mem_insert_self x₀ _
  have hedge_sub : G.edgeFinset ⊆ (cliqueOn S).edgeFinset := by
    intro e he
    induction e using Sym2.ind with | _ a b =>
    have hadj : G.Adj a b := mem_edgeFinset.mp he
    rw [mem_edgeFinset, mem_edgeSet, cliqueOn_adj]
    exact ⟨hadj_mem_S hadj, hadj_mem_S hadj.symm, hadj.ne⟩
  let C : Finset (Sym2 V) := (cliqueOn S).edgeFinset \ G.edgeFinset
  have hCcard : C.card = (S.card + 1) / 2 := by
    rw [Finset.card_sdiff_of_subset hedge_sub, cliqueOn_card_edgeFinset, hScard, hcard,
      vizingBound_def, ← hΔ_eq, choose_two_sub_vizing_eq]
  refine ⟨S, C, by omega, ?_, ?_⟩
  · rw [isMinEdgeCoverOn_iff]
    refine ⟨?_, ?_, hCcard⟩
    · intro e he
      exact mem_edgeFinset.mp (Finset.mem_sdiff.mp he).1
    · intro u huS
      by_contra! hno
      have hsub_N : S.erase u ⊆ G.neighborFinset u := by
        intro w hw
        have hwu : w ≠ u := (Finset.mem_erase.mp hw).1
        have hwS : w ∈ S := (Finset.mem_erase.mp hw).2
        have hmem_cliq : s(u, w) ∈ (cliqueOn S).edgeFinset := by
          rw [mem_edgeFinset, mem_edgeSet, cliqueOn_adj]
          exact ⟨huS, hwS, hwu.symm⟩
        have hnotC : s(u, w) ∉ C := hno w hwS hwu
        have hmem_G : s(u, w) ∈ G.edgeFinset := by
          by_contra hnotG
          exact hnotC (Finset.mem_sdiff.mpr ⟨hmem_cliq, hnotG⟩)
        exact (mem_neighborFinset G u w).mpr (mem_edgeFinset.mp hmem_G)
      have hdeg_ge : S.card - 1 ≤ G.degree u := by
        rw [← Finset.card_erase_of_mem huS]
        exact Finset.card_le_card hsub_N
      have hdeg_le : G.degree u ≤ Δ := hvmax u (Finset.mem_univ u)
      omega
  · ext a b
    simp only [C, deleteEdges_adj, Finset.mem_coe, Finset.mem_sdiff, mem_edgeFinset,
      mem_edgeSet, cliqueOn_adj]
    exact ⟨fun hadj ↦ ⟨⟨hadj_mem_S hadj, hadj_mem_S hadj.symm, hadj.ne⟩,
      fun h ↦ h.2 hadj⟩,
      fun ⟨hcliq, hnot⟩ ↦ by_contra fun hnotG ↦ hnot ⟨hcliq, hnotG⟩⟩

/-! ### 3. Main Equality Characterizations for Vizing's Bound -/

/-- For any finite simple graph $G$ of order $n = |V|$ with domination number $\gamma(G) \ge 2$,
equality $|E(G)| = \lfloor (n - \gamma(G))(n - \gamma(G) + 2) / 2 \rfloor$ holds if and only if
$G$ is the disjoint union of $\gamma(G) - 2$ isolated vertices and a graph obtained by removing
from an $(n - \gamma(G) + 2)$-clique `cliqueOn S` the edges belonging to a minimum edge covering
$C$. -/
theorem card_edgeFinset_eq_vizingBound_iff [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hd : 2 ≤ G.dominationNumber) :
    G.edgeFinset.card = vizingBound (Fintype.card V) G.dominationNumber ↔
      ∃ (S : Finset V) (C : Finset (Sym2 V)),
        S.card = Fintype.card V - G.dominationNumber + 2 ∧
        IsMinEdgeCoverOn S C ∧
        G = (cliqueOn S).deleteEdges (C : Set (Sym2 V)) := by
  classical
  constructor
  · intro hcard
    rcases (by omega : Fintype.card V - G.dominationNumber = 0 ∨
        Fintype.card V - G.dominationNumber = 1 ∨
        2 ≤ Fintype.card V - G.dominationNumber) with hM0 | hM1 | hM2
    · refine exists_cliqueOn_deleteEdges_of_vizing_zero G hd hM0 ?_
      rw [hcard, vizingBound_def, hM0]
    · refine exists_cliqueOn_deleteEdges_of_vizing_one G hd hM1 ?_
      rw [hcard, vizingBound_def, hM1]
    · exact exists_cliqueOn_deleteEdges_of_vizing_ge_two G hd hM2 hcard
  · rintro ⟨S, C, hS, hC, hG⟩
    have hedge : G.edgeFinset =
        ((cliqueOn S).deleteEdges (C : Set (Sym2 V))).edgeFinset := by
      ext e; simp [mem_edgeFinset, hG]
    rw [hedge]
    exact card_edgeFinset_cliqueOn_deleteEdges_of_isMinEdgeCoverOn hS hC

/-- For any finite simple graph $G$ of order $n = |V|$ and any integer $2 \le d \le n$, $G$ has
domination number $\gamma(G) = d$ and $|E(G)| = \mathrm{vizingBound}\,n\,d$ if and only if $G$ is
obtained by removing a minimum edge cover $C$ from an $(n - d + 2)$-clique `cliqueOn S` (leaving
the remaining $d - 2$ vertices isolated). -/
theorem dominationNumber_and_card_edgeFinset_eq_vizingBound_iff [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d) (hdn : d ≤ Fintype.card V) :
    (G.dominationNumber = d ∧ G.edgeFinset.card = vizingBound (Fintype.card V) d) ↔
      ∃ (S : Finset V) (C : Finset (Sym2 V)),
        S.card = Fintype.card V - d + 2 ∧
        IsMinEdgeCoverOn S C ∧
        G = (cliqueOn S).deleteEdges (C : Set (Sym2 V)) := by
  classical
  constructor
  · rintro ⟨rfl, hcard⟩
    exact (card_edgeFinset_eq_vizingBound_iff G hd).mp hcard
  · rintro ⟨S, C, hS, hC, hG⟩
    have hdom : G.dominationNumber = d := by
      rw [hG]
      exact dominationNumber_cliqueOn_deleteEdges_of_isMinEdgeCoverOn hd hdn hS hC
    refine ⟨hdom, ?_⟩
    rw [← hdom]
    exact (card_edgeFinset_eq_vizingBound_iff G (hdom.symm ▸ hd)).mpr ⟨S, C, hdom ▸ hS, hC, hG⟩

end Papers.arxiv_2208_07484
