module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Novi H. Bong, Joshua Carlson, Bryan Curtis,
Ruth Haas, and Leslie Hogben, "Isomorphisms and properties of TAR reconfiguration graphs for
zero forcing and other X-set parameters", arXiv:2205.09668 (v1),
https://arxiv.org/abs/2205.09668v1. Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Caterpillar.Basic
public import PaperLib.Combinatorics.FailedZeroForcing.Families
public import PaperLib.Combinatorics.StructuralDecomposition.Twin
public import Mathlib.Combinatorics.SimpleGraph.Operations

import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Graph Families and Zero Forcing Set Characterizations (`arXiv:2205.09668`)

This module constructs the concrete graph families and establishes the exact zero forcing set
characterizations and structural bounds studied by Bong, Carlson, Curtis, Haas, and Hogben in
*Isomorphisms and properties of TAR reconfiguration graphs for zero forcing and other $X$-set
parameters* (`arXiv:2205.09668v1`):

1. **Star, path, cycle, and chorded-cycle graphs**:
   - Zero forcing set characterizations for `SimpleGraph.starGraph` ($K_{1,r}$, $r \ge 2$),
     `SimpleGraph.pathGraph` ($P_n$, $n \ge 1$), and `SimpleGraph.cycleGraph` ($C_n$, $n \ge 3$).
   - Single-edge addition `addEdge` ($G + uv$), non-isomorphism when $u \ne v$ are
     nonadjacent, and invariance of zero forcing sets on chorded cycles $C_n + uv$.
2. **Paw graph**:
   - `pawGraph` ($K_{1,3} + e$ on `Option (Fin 3)`) and classification of its zero
     forcing sets via its five minimal $2$-element zero forcing sets.
3. **Point-edgeless coronas $H \circ r K_1$ and partial clique coronas $G(r, \ell)$**:
   - Exact characterization of zero forcing sets of `H.corona (⊥ : SimpleGraph (Fin r))` for
     $r \ge 2$: a set $S$ is zero forcing if and only if $S$ contains at least $r - 1$ pendant
     vertices at every base vertex of $H$.
   - `cliquePartialCorona` ($G(r, \ell)$), its isolation-freeness, leaf set, and
     closed-neighborhood zero forcing behavior of clique singletons versus the leaf set.
4. **False-twin set bound**:
   - `IsFalseTwinSet` (pairwise nonadjacent vertices sharing open neighborhoods) and the bound
     $|T| - 1 \le |S \cap T|$ for every zero forcing set $S$ on a finite graph.

All proofs hold under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Star, path, cycle, and chorded-cycle characterizations**:
  `not_isIsolated_starGraph`, `not_isIsolated_starGraph_none`,
  `isZeroForcingSet_starGraph_iff`, `isZeroForcingSet_starGraph_none_iff`,
  `not_isIsolated_pathGraph`, `isZeroForcingSet_pathGraph_iff`,
  `not_isIsolated_cycleGraph`, `isZeroForcingSet_cycleGraph_iff`,
  `addEdge`, `addEdge_adj`, `le_addEdge`,
  `not_nonempty_iso_addEdge_of_not_adj`,
  `isZeroForcingSet_addEdge_cycleGraph_iff`,
  `not_nonempty_iso_and_isZeroForcingSet_addEdge_cycleGraph`.
- **Paw graph**:
  `pawGraph`, `pawGraph_adj`, `not_isIsolated_pawGraph`,
  `connected_pawGraph`, `isZeroForcingSet_pawGraph_iff`.
- **Coronas $H \circ r K_1$ and partial clique coronas $G(r, \ell)$**:
  `isZeroForcingSet_corona_bot_iff`, `cliquePartialCorona`,
  `connected_cliquePartialCorona`, `not_isIsolated_cliquePartialCorona`,
  `leafSet_cliquePartialCorona`, `isZeroForcingSet_cliquePartialCorona_inl`,
  `not_isZeroForcingSet_cliquePartialCorona_range_inr`,
  `not_isZeroForcingSet_cliquePartialCorona_leafSet`.
- **False-twin sets**:
  `IsFalseTwinSet`, `IsFalseTwinSet.ncard_sub_one_le_ncard_inter`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2205.09668v1`):
- Section 1, Proposition 1.5 (lines 276–291, $K_{1,r}$):
  `not_isIsolated_starGraph_none`, `isZeroForcingSet_starGraph_none_iff`,
  `isZeroForcingSet_starGraph_iff`.
- Section 1, Remark 1.6 (lines 295–296, $C_n$):
  `not_isIsolated_cycleGraph`, `isZeroForcingSet_cycleGraph_iff`.
- Section 2.1, Example 2.16 (lines 503–504, paw graph):
  `pawGraph`, `isZeroForcingSet_pawGraph_iff`.
- Section 2.2, Proposition 2.20 (lines 609–613, $H \circ r K_1$):
  `isZeroForcingSet_corona_bot_iff`.
- Section 2.2, Proposition 2.21 (lines 658–665, $G(r, \ell)$):
  `cliquePartialCorona`, `not_isIsolated_cliquePartialCorona`,
  `leafSet_cliquePartialCorona`, `isZeroForcingSet_cliquePartialCorona_inl`,
  `not_isZeroForcingSet_cliquePartialCorona_range_inr`,
  `not_isZeroForcingSet_cliquePartialCorona_leafSet`.
- Section 2.4, Proposition 2.30 (`\label{p:Cn+e}`, lines 767–774, $C_n + uv$):
  `addEdge`, `not_nonempty_iso_addEdge_of_not_adj`,
  `isZeroForcingSet_addEdge_cycleGraph_iff`,
  `not_nonempty_iso_and_isZeroForcingSet_addEdge_cycleGraph`.
- Section 3, Example 3.3 (lines 868–869, $P_n$):
  `not_isIsolated_pathGraph`, `isZeroForcingSet_pathGraph_iff`.
- Section 3, Observation 3.5 (`\label{obs:twin}`, lines 1106–1110, sets of false twins):
  `IsFalseTwinSet`, `IsFalseTwinSet.ncard_sub_one_le_ncard_inter`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_09668

open SimpleGraph

/-! ### 1. Star, Path, Cycle, and Chorded-Cycle Zero Forcing Characterizations -/

section StarGraph

variable {V : Type*}

/-- On a nontrivial vertex type, no vertex of `starGraph c` is isolated. -/
theorem not_isIsolated_starGraph [Nontrivial V] (c v : V) :
    ¬ (starGraph c).IsIsolated v := by
  by_cases hvc : v = c
  · subst hvc
    obtain ⟨w, hwc⟩ := exists_ne v
    exact fun h ↦ h w (starGraph_center_adj hwc.symm)
  · exact fun h ↦ h c (starGraph_center_adj' (Ne.symm hvc))

/-- For `1 ≤ r`, no vertex of `starGraph (none : Option (Fin r))` is isolated. -/
theorem not_isIsolated_starGraph_none {r : ℕ} (hr : 1 ≤ r) (v : Option (Fin r)) :
    ¬ (starGraph (none : Option (Fin r))).IsIsolated v := by
  cases v with
  | none => exact fun h ↦ h (some ⟨0, hr⟩) (starGraph_center_adj (Option.some_ne_none _).symm)
  | some i => exact fun h ↦ h none (starGraph_center_adj' (Option.some_ne_none i).symm)

/-- General zero forcing set characterization for `starGraph c` on a finite vertex type of
cardinality at least `3`: `S` is a zero forcing set if and only if `S \ {c}` has cardinality at
least `Nat.card V - 2`. -/
theorem isZeroForcingSet_starGraph_iff [Finite V] {c : V} (hcard : 3 ≤ Nat.card V) {S : Set V} :
    (starGraph c).IsZeroForcingSet S ↔ Nat.card V - 2 ≤ (S \ {c}).ncard := by
  set L : Set V := {c}ᶜ
  set A : Set V := S \ {c}
  have hLcard : L.ncard + 1 = Nat.card V := by
    have hsum : ({c} : Set V).ncard + L.ncard = Nat.card V :=
      Set.ncard_add_ncard_compl ({c} : Set V)
    rw [Set.ncard_singleton] at hsum
    omega
  have hpart : A ∪ (L \ A) = L := Set.union_sdiff_cancel (fun _ hx ↦ hx.2)
  have hdisj : Disjoint A (L \ A) := disjoint_sdiff_self_right
  have hLA : A.ncard + (L \ A).ncard = L.ncard := by
    rw [← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hpart]
  refine ⟨fun hS ↦ ?_, fun hle ↦ ?_⟩
  · by_contra hlt
    have hgt1 : 1 < (L \ A).ncard := by omega
    obtain ⟨a, ha, b, hb, hab⟩ := (Set.one_lt_ncard (Set.toFinite (L \ A))).mp hgt1
    have hac : a ≠ c := ha.1
    have hbc : b ≠ c := hb.1
    have haS : a ∉ S := fun h ↦ ha.2 ⟨h, hac⟩
    have hbS : b ∉ S := fun h ↦ hb.2 ⟨h, hbc⟩
    have hsub : S ⊆ ({a, b}ᶜ : Set V) := fun x hx hmem ↦ by
      rcases hmem with rfl | rfl
      · exact haS hx
      · exact hbS hx
    have hne : ({a, b}ᶜ : Set V) ≠ Set.univ := fun huniv ↦
      (huniv ▸ Set.mem_univ a : a ∈ ({a, b}ᶜ : Set V)) (by simp)
    have hst : (starGraph c).IsStalledZeroForcingSet ({a, b}ᶜ : Set V) :=
      ((starGraph c).isStalledZeroForcingSet_iff_two_uncolored_neighbors _).mpr fun x hx ↦ by
        by_cases hxc : x = c
        · subst hxc
          exact Or.inr ⟨a, b, hab, by simp, by simp,
            starGraph_center_adj hac.symm, starGraph_center_adj hbc.symm⟩
        · refine Or.inl fun w hadj ↦ ?_
          have hw : w = c := ((starGraph_adj.mp hadj).2).resolve_left hxc
          subst hw
          simp [hac.symm, hbc.symm]
    exact (hst.isFailedZeroForcingSet_of_ne_univ hne).anti hsub hS
  · have hpos : 0 < A.ncard := by omega
    obtain ⟨a, ha⟩ := (Set.ncard_pos (Set.toFinite A)).mp hpos
    have hac : a ≠ c := ha.2
    set S₁ := (starGraph c).zeroForcingStep S
    have hc_mem : c ∈ S₁ := by
      by_cases hcS : c ∈ S
      · exact (starGraph c).subset_zeroForcingStep S hcS
      · refine ((starGraph c).mem_zeroForcingStep S c).mpr (Or.inr ⟨a, ha.1, hcS,
          starGraph_center_adj' hac.symm, fun w hadj _ ↦ ?_⟩)
        exact ((starGraph_adj.mp hadj).2).resolve_left hac
    refine Set.eq_univ_iff_forall.mpr fun v ↦
      ((starGraph c).mem_zeroForcingClosure S v).mpr ⟨2, ?_⟩
    rw [Function.iterate_succ_apply', Function.iterate_one]
    by_cases hvS₁ : v ∈ S₁
    · exact (starGraph c).subset_zeroForcingStep S₁ hvS₁
    · have hvc : v ≠ c := fun h ↦ hvS₁ (h ▸ hc_mem)
      refine ((starGraph c).mem_zeroForcingStep S₁ v).mpr (Or.inr ⟨c, hc_mem, hvS₁,
        starGraph_center_adj hvc.symm, fun w hadj hwS₁ ↦ ?_⟩)
      have hwc : w ≠ c := ((starGraph c).ne_of_adj hadj).symm
      have hvLA : v ∈ L \ A :=
        ⟨hvc, fun hvA ↦ hvS₁ ((starGraph c).subset_zeroForcingStep S hvA.1)⟩
      have hwLA : w ∈ L \ A :=
        ⟨hwc, fun hwA ↦ hwS₁ ((starGraph c).subset_zeroForcingStep S hwA.1)⟩
      by_contra hwv
      have hpair : ({w, v} : Set V) ⊆ L \ A := Set.pair_subset hwLA hvLA
      have h2 : 2 ≤ (L \ A).ncard := by
        simpa [Set.ncard_pair hwv] using Set.ncard_le_ncard hpair (Set.toFinite (L \ A))
      omega

/-- Zero forcing sets of the star graph $K_{1,r}$ (`starGraph (none : Option (Fin r))`, $r \ge 2$):
a subset $S$ is a zero forcing set if and only if $S$ contains at least $r - 1$ of the $r$ leaf
vertices `some i`. -/
theorem isZeroForcingSet_starGraph_none_iff {r : ℕ} (hr : 2 ≤ r) {S : Set (Option (Fin r))} :
    (starGraph (none : Option (Fin r))).IsZeroForcingSet S ↔
      r - 1 ≤ (Option.some ⁻¹' S).ncard := by
  have hcard : Nat.card (Option (Fin r)) = r + 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin]
  have himg : Option.some '' (Option.some ⁻¹' S) = S \ {none} := by
    ext x
    cases x with
    | none => simp
    | some i => simp
  have hncard : (S \ {none}).ncard = (Option.some ⁻¹' S).ncard := by
    rw [← himg, Set.ncard_image_of_injective _ (Option.some_injective _)]
  rw [isZeroForcingSet_starGraph_iff (by omega), hcard, hncard]
  omega

end StarGraph

section PathAndCycle

/-- For `2 ≤ n`, no vertex of `pathGraph n` is isolated. -/
theorem not_isIsolated_pathGraph {n : ℕ} (hn : 2 ≤ n) (v : Fin n) :
    ¬ (pathGraph n).IsIsolated v := by
  by_cases hv0 : v.val = 0
  · exact fun h ↦ h ⟨1, hn⟩ (pathGraph_adj.mpr (Or.inl (by dsimp; omega)))
  · exact fun h ↦ h ⟨v.val - 1, by omega⟩ (pathGraph_adj.mpr (Or.inr (by dsimp; omega)))

/-- Zero forcing sets of the path graph `pathGraph n` (`1 ≤ n`): a subset `S` is a zero forcing
set if and only if `S` contains at least one endpoint or two adjacent vertices. -/
theorem isZeroForcingSet_pathGraph_iff {n : ℕ} (hn : 1 ≤ n) {S : Set (Fin n)} :
    (pathGraph n).IsZeroForcingSet S ↔
      ⟨0, hn⟩ ∈ S ∨ ⟨n - 1, by omega⟩ ∈ S ∨ ∃ u ∈ S, ∃ v ∈ S, (pathGraph n).Adj u v := by
  refine ⟨fun hS ↦ ?_, ?_⟩
  · by_contra hnot
    push Not at hnot
    rcases hnot with ⟨h0, hlast, hnadj⟩
    have hne : S ≠ Set.univ := fun huniv ↦ h0 (huniv ▸ Set.mem_univ _)
    have hst : (pathGraph n).IsStalledZeroForcingSet S :=
      ((pathGraph n).isStalledZeroForcingSet_iff_two_uncolored_neighbors S).mpr fun x hx ↦ by
        have hx0 : x.val ≠ 0 := fun h ↦
          h0 ((Fin.ext h.symm : (⟨0, hn⟩ : Fin n) = x) ▸ hx)
        have hxlast : x.val ≠ n - 1 := fun h ↦
          hlast ((Fin.ext h.symm : (⟨n - 1, by omega⟩ : Fin n) = x) ▸ hx)
        let w₁ : Fin n := ⟨x.val - 1, by omega⟩
        let w₂ : Fin n := ⟨x.val + 1, by omega⟩
        have hadj₁ : (pathGraph n).Adj x w₁ := pathGraph_adj.mpr (Or.inr (by dsimp [w₁]; omega))
        have hadj₂ : (pathGraph n).Adj x w₂ := pathGraph_adj.mpr (Or.inl rfl)
        exact Or.inr ⟨w₁, w₂,
          fun heq ↦ by have := congrArg Fin.val heq; dsimp [w₁, w₂] at this; omega,
          fun hw₁ ↦ hnadj x hx w₁ hw₁ hadj₁, fun hw₂ ↦ hnadj x hx w₂ hw₂ hadj₂, hadj₁, hadj₂⟩
    exact hst.isFailedZeroForcingSet_of_ne_univ hne hS
  · rintro (h0 | hlast | ⟨u, hu, v, hv, hadj⟩)
    · exact (isZeroForcingSet_pathGraph_singleton_zero hn).mono (Set.singleton_subset_iff.mpr h0)
    · exact (isZeroForcingSet_pathGraph_singleton_last hn).mono
        (Set.singleton_subset_iff.mpr hlast)
    · exact (isZeroForcingSet_pathGraph_pair_of_adj hadj).mono (Set.pair_subset hu hv)

/-- For `3 ≤ n`, no vertex of `cycleGraph n` is isolated. -/
theorem not_isIsolated_cycleGraph {n : ℕ} (hn : 3 ≤ n) (v : Fin n) :
    ¬ (cycleGraph n).IsIsolated v := by
  have : NeZero n := ⟨by omega⟩
  exact fun h ↦ h (v + 1) (TauCeti.cycleGraph_adj_add_one hn v)

private lemma cycleGraph_adj_sub_one {n : ℕ} [NeZero n] (hn : 3 ≤ n) (x : Fin n) :
    (cycleGraph n).Adj x (x - 1) := by
  have h := TauCeti.cycleGraph_adj_add_one hn (x - 1)
  rw [sub_add_cancel] at h
  exact h.symm

private lemma cycleGraph_sub_one_ne_add_one {n : ℕ} [NeZero n] (hn : 3 ≤ n) (x : Fin n) :
    x - 1 ≠ x + 1 := by
  intro heq
  have h02 : (0 : Fin n) = (1 : Fin n) + 1 := by
    calc
      (0 : Fin n) = (x - 1) - x + 1 := by abel
      _ = (x + 1) - x + 1 := by rw [heq]
      _ = (1 : Fin n) + 1 := by abel
  have hv := congrArg Fin.val h02
  rw [Fin.val_zero, Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n),
    Nat.mod_eq_of_lt (by omega : 2 < n)] at hv
  omega

/-- Zero forcing sets of the cycle graph `cycleGraph n` (`3 ≤ n`): a subset `S` is a zero forcing
set if and only if `S` contains two adjacent vertices. -/
theorem isZeroForcingSet_cycleGraph_iff {n : ℕ} (hn : 3 ≤ n) {S : Set (Fin n)} :
    (cycleGraph n).IsZeroForcingSet S ↔ ∃ u ∈ S, ∃ v ∈ S, (cycleGraph n).Adj u v := by
  have : NeZero n := ⟨by omega⟩
  refine ⟨fun hS ↦ ?_, ?_⟩
  · by_contra hnot
    push Not at hnot
    have hne : S ≠ Set.univ := fun huniv ↦
      hnot 0 (huniv ▸ Set.mem_univ _) (0 + 1) (huniv ▸ Set.mem_univ _)
        (TauCeti.cycleGraph_adj_add_one hn 0)
    have hfail := isFailedZeroForcingSet_of_le_of_two_uncolored_neighbors
      (le_refl (cycleGraph n)) hne fun x hx ↦
        ⟨x - 1, x + 1, cycleGraph_sub_one_ne_add_one hn x,
          fun hw₁ ↦ hnot x hx (x - 1) hw₁ (cycleGraph_adj_sub_one hn x),
          fun hw₂ ↦ hnot x hx (x + 1) hw₂ (TauCeti.cycleGraph_adj_add_one hn x),
          cycleGraph_adj_sub_one hn x, TauCeti.cycleGraph_adj_add_one hn x⟩
    exact hfail hS
  · rintro ⟨u, hu, v, hv, hadj⟩
    exact (isZeroForcingSet_cycleGraph_pair_of_adj hn hadj).mono (Set.pair_subset hu hv)

end PathAndCycle

section ChordedCycle

variable {V : Type*}

/-- The simple graph obtained from `G` by adding the undirected edge between `u` and `v`
(leaving `G` unchanged when `u = v` or `G.Adj u v`). -/
def addEdge (G : SimpleGraph V) (u v : V) : SimpleGraph V :=
  G ⊔ SimpleGraph.edge u v

lemma addEdge_def (G : SimpleGraph V) (u v : V) :
    addEdge G u v = G ⊔ SimpleGraph.edge u v := by exact rfl

@[simp, grind =]
lemma addEdge_adj (G : SimpleGraph V) (u v x y : V) :
    (addEdge G u v).Adj x y ↔
      G.Adj x y ∨ ((x = u ∧ y = v ∨ x = v ∧ y = u) ∧ x ≠ y) := by
  rw [addEdge_def, sup_adj, edge_adj]

lemma le_addEdge (G : SimpleGraph V) (u v : V) : G ≤ addEdge G u v :=
  le_sup_left

lemma addEdge_comm (G : SimpleGraph V) (u v : V) : addEdge G u v = addEdge G v u := by
  rw [addEdge_def, addEdge_def, edge_comm]

/-- Decidable adjacency on `addEdge G u v` when equality on `V` and `G.Adj` are decidable. -/
instance instDecidableRelAddEdgeAdj (G : SimpleGraph V) (u v : V)
    [DecidableEq V] [DecidableRel G.Adj] : DecidableRel (addEdge G u v).Adj :=
  fun x y ↦ decidable_of_iff' _ (addEdge_adj G u v x y)

/-- Adding an edge preserves non-isolation of vertices. -/
lemma not_isIsolated_addEdge {G : SimpleGraph V} (u v : V) {x : V}
    (hx : ¬ G.IsIsolated x) : ¬ (addEdge G u v).IsIsolated x :=
  fun h ↦ hx fun y hxy ↦ h y (le_addEdge G u v hxy)

/-- Adding an edge between two distinct nonadjacent vertices of a finite graph strictly increases
the number of edges, yielding a graph non-isomorphic to `G`. -/
theorem not_nonempty_iso_addEdge_of_not_adj [Finite V] {G : SimpleGraph V} {u v : V}
    (huv : u ≠ v) (hnadj : ¬ G.Adj u v) :
    ¬ Nonempty (addEdge G u v ≃g G) := by
  rintro ⟨e⟩
  have hedge : (addEdge G u v).edgeSet = insert s(u, v) G.edgeSet := by
    rw [addEdge_def, edgeSet_sup, edgeSet_edge_of_ne huv, Set.union_comm, Set.singleton_union]
  have hnotmem : s(u, v) ∉ G.edgeSet := by
    rw [mem_edgeSet]
    exact hnadj
  have hcard_add : (addEdge G u v).edgeSet.ncard = G.edgeSet.ncard + 1 := by
    rw [hedge, Set.ncard_insert_of_notMem hnotmem (Set.toFinite _)]
  have himg : Sym2.map e '' (addEdge G u v).edgeSet = G.edgeSet := by
    ext z
    induction z using Sym2.ind with
    | _ a b =>
      simp only [Set.mem_image, mem_edgeSet]
      refine ⟨?_, fun hab ↦ ⟨s(e.symm a, e.symm b), e.symm.map_adj_iff.mpr hab, by simp⟩⟩
      rintro ⟨w, hw, hwz⟩
      induction w using Sym2.ind with
      | _ c d =>
        have hcd : (addEdge G u v).Adj c d := hw
        rcases Sym2.eq_iff.mp hwz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact e.map_adj_iff.mpr hcd
        · exact (e.map_adj_iff.mpr hcd).symm
  have hcard_iso : (addEdge G u v).edgeSet.ncard = G.edgeSet.ncard := by
    rw [← himg, Set.ncard_image_of_injective _ (Sym2.map.injective e.injective)]
  omega

private lemma fin_ofNat_succ' {n : ℕ} [NeZero n] (k : ℕ) :
    Fin.ofNat n (k + 1) = Fin.ofNat n k + 1 := by
  apply Fin.ext
  change (k + 1) % n = (k % n + 1 % n) % n
  simp [Nat.add_mod]

private lemma fin_ofNat_val' {n : ℕ} [NeZero n] (x : Fin n) :
    Fin.ofNat n x.val = x :=
  Fin.ext (Nat.mod_eq_of_lt x.isLt)

private lemma fin_sub_add_one_add_sub_val {n : ℕ} [NeZero n] (hn : 2 ≤ n) (x z : Fin n) :
    (z - (x + 1)).val + (x - z).val = n - 1 := by
  have hzero : (z - (x + 1)) + (x - z) + 1 = 0 := by abel
  have hv := congrArg Fin.val hzero
  rw [Fin.val_add, Fin.val_add, Fin.val_one', Fin.val_zero,
    Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_add_mod] at hv
  have hlt1 := (z - (x + 1)).isLt
  have hlt2 := (x - z).isLt
  have hdiv : n ∣ (z - (x + 1)).val + (x - z).val + 1 := Nat.dvd_of_mod_eq_zero hv
  obtain ⟨k, hk⟩ := hdiv
  rcases k with _ | _ | k
  · simp at hk
  · omega
  · have hge : 2 * n ≤ n * (k + 1 + 1) := by
      calc
        2 * n = n * 2 := Nat.mul_comm 2 n
        _ ≤ n * (k + 1 + 1) := Nat.mul_le_mul_left n (by omega)
    omega

private lemma addEdge_cycleGraph_step_fwd {n : ℕ} [NeZero n] (hn3 : 3 ≤ n) {u v : Fin n}
    {S : Set (Fin n)} {a : Fin n}
    (ha : a ∈ (addEdge (cycleGraph n) u v).zeroForcingClosure S)
    (ha1 : a + 1 ∈ (addEdge (cycleGraph n) u v).zeroForcingClosure S)
    (hnu : a + 1 ≠ u) (hnv : a + 1 ≠ v) :
    (a + 1) + 1 ∈ (addEdge (cycleGraph n) u v).zeroForcingClosure S := by
  set G' := addEdge (cycleGraph n) u v
  set C := G'.zeroForcingClosure S
  by_contra hb
  have hzf : G'.ZeroForces C (a + 1) ((a + 1) + 1) := by
    refine ⟨ha1, hb, le_addEdge _ _ _ (TauCeti.cycleGraph_adj_add_one hn3 (a + 1)),
      fun z hadj hzC ↦ ?_⟩
    rcases (addEdge_adj _ _ _ _ _).mp hadj with hcyc | ⟨⟨h1, _⟩ | ⟨h1, _⟩, _⟩
    · rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hcyc with h | h
      · exact h
      · exact absurd (add_right_cancel h.symm ▸ ha) hzC
    · exact absurd h1 hnu
    · exact absurd h1 hnv
  have hmem : (a + 1) + 1 ∈ G'.zeroForcingStep C :=
    (G'.mem_zeroForcingStep C _).mpr (Or.inr ⟨a + 1, hzf⟩)
  rw [G'.zeroForcingStep_zeroForcingClosure S] at hmem
  exact hb hmem

private lemma addEdge_cycleGraph_step_bwd {n : ℕ} [NeZero n] (hn3 : 3 ≤ n) {u v : Fin n}
    {S : Set (Fin n)} {a : Fin n}
    (ha1 : a + 1 ∈ (addEdge (cycleGraph n) u v).zeroForcingClosure S)
    (ha : a ∈ (addEdge (cycleGraph n) u v).zeroForcingClosure S)
    (hnu : a ≠ u) (hnv : a ≠ v) :
    a - 1 ∈ (addEdge (cycleGraph n) u v).zeroForcingClosure S := by
  set G' := addEdge (cycleGraph n) u v
  set C := G'.zeroForcingClosure S
  by_contra hb
  have hzf : G'.ZeroForces C a (a - 1) := by
    refine ⟨ha, hb, le_addEdge _ _ _ (cycleGraph_adj_sub_one hn3 a), fun z hadj hzC ↦ ?_⟩
    rcases (addEdge_adj _ _ _ _ _).mp hadj with hcyc | ⟨⟨h1, _⟩ | ⟨h1, _⟩, _⟩
    · rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hcyc with h | h
      · exact absurd (h ▸ ha1) hzC
      · exact eq_sub_iff_add_eq.mpr h.symm
    · exact absurd h1 hnu
    · exact absurd h1 hnv
  have hmem : a - 1 ∈ G'.zeroForcingStep C :=
    (G'.mem_zeroForcingStep C _).mpr (Or.inr ⟨a, hzf⟩)
  rw [G'.zeroForcingStep_zeroForcingClosure S] at hmem
  exact hb hmem

private lemma addEdge_cycleGraph_closure_eq_univ_of_both {n : ℕ} [NeZero n] (hn3 : 3 ≤ n)
    {u v x : Fin n} {S : Set (Fin n)}
    (hx : x ∈ (addEdge (cycleGraph n) u v).zeroForcingClosure S)
    (hx1 : x + 1 ∈ (addEdge (cycleGraph n) u v).zeroForcingClosure S)
    (hu : u ∈ (addEdge (cycleGraph n) u v).zeroForcingClosure S)
    (hv : v ∈ (addEdge (cycleGraph n) u v).zeroForcingClosure S) :
    (addEdge (cycleGraph n) u v).IsZeroForcingSet S := by
  set G' := addEdge (cycleGraph n) u v
  set C := G'.zeroForcingClosure S
  have hall : ∀ k : ℕ, x + Fin.ofNat n k ∈ C ∧ x + Fin.ofNat n (k + 1) ∈ C := by
    intro k
    induction k with
    | zero =>
      change x + 0 ∈ C ∧ x + 1 ∈ C
      simpa using ⟨hx, hx1⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      set a := x + Fin.ofNat n (k + 1)
      have ha_eq : a = (x + Fin.ofNat n k) + 1 := by
        simp only [a, fin_ofNat_succ', add_assoc]
      have hb_eq : x + Fin.ofNat n (k + 2) = a + 1 := by
        simp only [a, fin_ofNat_succ', add_assoc]
      rw [hb_eq]
      by_contra hb
      have hzf : G'.ZeroForces C a (a + 1) := by
        refine ⟨ih.2, hb, le_addEdge _ _ _ (TauCeti.cycleGraph_adj_add_one hn3 a),
          fun z hadj hzC ↦ ?_⟩
        rcases (addEdge_adj _ _ _ _ _).mp hadj with hcyc | ⟨⟨_, hz⟩ | ⟨_, hz⟩, _⟩
        · rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hcyc with h | h
          · exact h
          · have hzeq : z = x + Fin.ofNat n k := add_right_cancel (h.symm.trans ha_eq)
            exact absurd (hzeq ▸ ih.1) hzC
        · exact absurd (hz ▸ hv) hzC
        · exact absurd (hz ▸ hu) hzC
      have hmem : a + 1 ∈ G'.zeroForcingStep C :=
        (G'.mem_zeroForcingStep C _).mpr (Or.inr ⟨a, hzf⟩)
      rw [G'.zeroForcingStep_zeroForcingClosure S] at hmem
      exact hb hmem
  refine Set.eq_univ_iff_forall.mpr fun z ↦ ?_
  have hz : x + Fin.ofNat n (z - x).val = z := by
    rw [fin_ofNat_val', add_sub_cancel]
  exact hz ▸ (hall (z - x).val).1

private lemma addEdge_cycleGraph_both_of_lt {n : ℕ} [NeZero n] (hn3 : 3 ≤ n)
    {a b x : Fin n} {S : Set (Fin n)} (hx : x ∈ S) (hx1 : x + 1 ∈ S)
    (hlt : (a - (x + 1)).val < (b - (x + 1)).val) :
    a ∈ (addEdge (cycleGraph n) a b).zeroForcingClosure S ∧
      b ∈ (addEdge (cycleGraph n) a b).zeroForcingClosure S := by
  set G' := addEdge (cycleGraph n) a b
  set C := G'.zeroForcingClosure S
  have hxC : x ∈ C := G'.subset_zeroForcingClosure S hx
  have hx1C : x + 1 ∈ C := G'.subset_zeroForcingClosure S hx1
  have hlt_b := (b - (x + 1)).isLt
  have haC : a ∈ C := by
    have hwalk : ∀ m : ℕ, m ≤ (a - (x + 1)).val →
        x + Fin.ofNat n m ∈ C ∧ (x + 1) + Fin.ofNat n m ∈ C := by
      intro m hm
      induction m with
      | zero =>
        change x + 0 ∈ C ∧ (x + 1) + 0 ∈ C
        simpa using ⟨hxC, hx1C⟩
      | succ m ih =>
        have hm' : m < (a - (x + 1)).val := Nat.lt_of_succ_le hm
        obtain ⟨hp0, hp1⟩ := ih (Nat.le_of_lt hm')
        have hp1_eq : (x + 1) + Fin.ofNat n m = (x + Fin.ofNat n m) + 1 := by abel
        have hp2_eq : (x + 1) + Fin.ofNat n (m + 1) = ((x + Fin.ofNat n m) + 1) + 1 := by
          rw [fin_ofNat_succ']
          abel
        have hxnext_eq : x + Fin.ofNat n (m + 1) = (x + 1) + Fin.ofNat n m := by
          rw [fin_ofNat_succ']
          abel
        have hq_val : (((x + Fin.ofNat n m) + 1) - (x + 1)).val = m := by
          have hq_sub : ((x + Fin.ofNat n m) + 1) - (x + 1) = Fin.ofNat n m := by abel
          rw [hq_sub]
          exact Nat.mod_eq_of_lt (by omega)
        have hna : (x + Fin.ofNat n m) + 1 ≠ a := fun h ↦ by rw [h] at hq_val; omega
        have hnb : (x + Fin.ofNat n m) + 1 ≠ b := fun h ↦ by rw [h] at hq_val; omega
        rw [hxnext_eq, hp2_eq]
        exact ⟨hp1, addEdge_cycleGraph_step_fwd hn3 hp0 (hp1_eq ▸ hp1) hna hnb⟩
    have ha_eq : (x + 1) + Fin.ofNat n (a - (x + 1)).val = a := by
      rw [fin_ofNat_val', add_sub_cancel]
    exact ha_eq ▸ (hwalk (a - (x + 1)).val le_rfl).2
  have hbC : b ∈ C := by
    have hsum_a := fin_sub_add_one_add_sub_val (by omega) x a
    have hsum_b := fin_sub_add_one_add_sub_val (by omega) x b
    have hlt_bwd : (x - b).val < (x - a).val := by omega
    have hlt_xb := (x - b).isLt
    have hwalk : ∀ d : ℕ, d ≤ (x - b).val →
        (x - Fin.ofNat n d) + 1 ∈ C ∧ x - Fin.ofNat n d ∈ C := by
      intro d hd
      induction d with
      | zero =>
        change (x - 0) + 1 ∈ C ∧ x - 0 ∈ C
        simpa using ⟨hx1C, hxC⟩
      | succ d ih =>
        have hd' : d < (x - b).val := Nat.lt_of_succ_le hd
        obtain ⟨hq1, hq⟩ := ih (Nat.le_of_lt hd')
        have hnext_eq : x - Fin.ofNat n (d + 1) = (x - Fin.ofNat n d) - 1 := by
          rw [fin_ofNat_succ', sub_add_eq_sub_sub]
        have hq_val : (x - (x - Fin.ofNat n d)).val = d := by
          rw [sub_sub_cancel]
          exact Nat.mod_eq_of_lt (by omega)
        have hna : x - Fin.ofNat n d ≠ a := fun h ↦ by rw [h] at hq_val; omega
        have hnb : x - Fin.ofNat n d ≠ b := fun h ↦ by rw [h] at hq_val; omega
        rw [hnext_eq, sub_add_cancel]
        exact ⟨hq, addEdge_cycleGraph_step_bwd hn3 hq1 hq hna hnb⟩
    have hb_eq : x - Fin.ofNat n (x - b).val = b := by
      rw [fin_ofNat_val', sub_sub_cancel]
    exact hb_eq ▸ (hwalk (x - b).val le_rfl).2
  exact ⟨haC, hbC⟩

/-- Adding any edge `u`–`v` to `cycleGraph n` (`3 ≤ n`) leaves the collection of zero forcing sets
unchanged. -/
theorem isZeroForcingSet_addEdge_cycleGraph_iff {n : ℕ} (hn : 3 ≤ n) {u v : Fin n}
    {S : Set (Fin n)} :
    (addEdge (cycleGraph n) u v).IsZeroForcingSet S ↔ (cycleGraph n).IsZeroForcingSet S := by
  rcases eq_or_ne u v with rfl | huv
  · simp [addEdge_def]
  · have : NeZero n := ⟨by omega⟩
    refine ⟨fun hG' ↦ ?_, fun hC ↦ ?_⟩
    · by_contra hnot
      rw [isZeroForcingSet_cycleGraph_iff hn] at hnot
      push Not at hnot
      have hne : S ≠ Set.univ := fun huniv ↦
        hnot 0 (huniv ▸ Set.mem_univ _) (0 + 1) (huniv ▸ Set.mem_univ _)
          (TauCeti.cycleGraph_adj_add_one hn 0)
      have hfail := isFailedZeroForcingSet_of_le_of_two_uncolored_neighbors
        (le_addEdge (cycleGraph n) u v) hne fun x hx ↦
          ⟨x - 1, x + 1, cycleGraph_sub_one_ne_add_one hn x,
            fun hw₁ ↦ hnot x hx (x - 1) hw₁ (cycleGraph_adj_sub_one hn x),
            fun hw₂ ↦ hnot x hx (x + 1) hw₂ (TauCeti.cycleGraph_adj_add_one hn x),
            cycleGraph_adj_sub_one hn x, TauCeti.cycleGraph_adj_add_one hn x⟩
      exact hfail hG'
    · obtain ⟨a, ha, b, hb, hadj⟩ := (isZeroForcingSet_cycleGraph_iff hn).mp hC
      have hex : ∃ x : Fin n, x ∈ S ∧ x + 1 ∈ S := by
        rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | rfl
        · exact ⟨a, ha, hb⟩
        · exact ⟨b, hb, ha⟩
      obtain ⟨x, hx, hx1⟩ := hex
      have hne_idx : (u - (x + 1)).val ≠ (v - (x + 1)).val := fun heq ↦
        huv (by
          have hsub : u - (x + 1) = v - (x + 1) := Fin.ext heq
          exact sub_left_injective hsub)
      rcases lt_or_gt_of_ne hne_idx with hlt | hgt
      · obtain ⟨huC, hvC⟩ := addEdge_cycleGraph_both_of_lt hn hx hx1 hlt
        exact addEdge_cycleGraph_closure_eq_univ_of_both hn
          ((addEdge (cycleGraph n) u v).subset_zeroForcingClosure S hx)
          ((addEdge (cycleGraph n) u v).subset_zeroForcingClosure S hx1) huC hvC
      · obtain ⟨hvC, huC⟩ := addEdge_cycleGraph_both_of_lt hn hx hx1 hgt
        rw [addEdge_comm]
        exact addEdge_cycleGraph_closure_eq_univ_of_both hn
          ((addEdge (cycleGraph n) v u).subset_zeroForcingClosure S hx)
          ((addEdge (cycleGraph n) v u).subset_zeroForcingClosure S hx1) hvC huC

/-- For `4 ≤ n` and any two distinct nonadjacent vertices `u` and `v` of `cycleGraph n`, the
chorded cycle `addEdge (cycleGraph n) u v` is not isomorphic to `cycleGraph n` yet has the exact
same zero forcing sets as `cycleGraph n`. -/
theorem not_nonempty_iso_and_isZeroForcingSet_addEdge_cycleGraph {n : ℕ} (hn : 4 ≤ n)
    {u v : Fin n} (huv : u ≠ v) (hnadj : ¬ (cycleGraph n).Adj u v) :
    ¬ Nonempty (addEdge (cycleGraph n) u v ≃g cycleGraph n) ∧
      ∀ S : Set (Fin n),
        (addEdge (cycleGraph n) u v).IsZeroForcingSet S ↔ (cycleGraph n).IsZeroForcingSet S :=
  ⟨not_nonempty_iso_addEdge_of_not_adj huv hnadj,
    fun _ ↦ isZeroForcingSet_addEdge_cycleGraph_iff (Nat.le_of_succ_le hn)⟩

end ChordedCycle

/-! ### 2. The Paw Graph (`Option (Fin 3)`) -/

section PawGraph

/-- The **paw graph** on `Option (Fin 3)`, constructed from `starGraph none` ($K_{1,3}$ with center
`none` and leaves `some 0, some 1, some 2`) by adding the edge between `some 1` and `some 2`. -/
def pawGraph : SimpleGraph (Option (Fin 3)) :=
  addEdge (starGraph none) (some 1) (some 2)

lemma pawGraph_def : pawGraph = addEdge (starGraph none) (some 1) (some 2) := by exact rfl

@[simp, grind =]
lemma pawGraph_adj (x y : Option (Fin 3)) :
    pawGraph.Adj x y ↔
      (starGraph none).Adj x y ∨
        ((x = some 1 ∧ y = some 2 ∨ x = some 2 ∧ y = some 1) ∧ x ≠ y) := by
  rw [pawGraph_def, addEdge_adj]

/-- Decidable adjacency instance for `pawGraph`. -/
instance instDecidableRelPawGraphAdj : DecidableRel pawGraph.Adj :=
  fun x y ↦ decidable_of_iff' _ (pawGraph_adj x y)

/-- No vertex of `pawGraph` is isolated. -/
theorem not_isIsolated_pawGraph (v : Option (Fin 3)) : ¬ pawGraph.IsIsolated v :=
  not_isIsolated_addEdge (some 1) (some 2) (not_isIsolated_starGraph_none (by omega) v)

/-- The paw graph is connected. -/
theorem connected_pawGraph : pawGraph.Connected :=
  (connected_starGraph none).mono (le_addEdge (starGraph none) (some 1) (some 2))

private lemma isZeroForcingSet_pawGraph_of_none_mem {i : Fin 3} (hi : i = 1 ∨ i = 2) :
    pawGraph.IsZeroForcingSet ({none, some i} : Set (Option (Fin 3))) := by
  let j : Fin 3 := if i = 1 then 2 else 1
  have hij : i ≠ j := by rcases hi with rfl | rfl <;> decide
  have hadj_ij : pawGraph.Adj (some i) (some j) := by rcases hi with rfl | rfl <;> simp [j]
  have hf₁ : pawGraph.ZeroForces ({none, some i} : Set _) (some i) (some j) :=
    ⟨by simp, by simp [hij.symm], hadj_ij, fun w hadj hw ↦ by
      cases w with
      | none => exact absurd (by simp) hw
      | some k => fin_cases k <;> rcases hi with rfl | rfl <;> simp_all [j]⟩
  have hf₂ : pawGraph.ZeroForces (insert (some j) ({none, some i} : Set _)) none (some 0) :=
    ⟨by simp, by rcases hi with rfl | rfl <;> simp [j], by simp, fun w hadj hw ↦ by
      cases w with
      | none => exact (pawGraph.loopless.irrefl none hadj).elim
      | some k => fin_cases k <;> rcases hi with rfl | rfl <;> simp_all [j]⟩
  have huniv : insert (some 0) (insert (some j) ({none, some i} : Set _)) = Set.univ := by
    ext (⟨⟩ | k)
    · simp
    · fin_cases k <;> rcases hi with rfl | rfl <;> simp [j]
  exact (isZeroForcingSet_insert_iff_of_zeroForces hf₁).mp
    ((isZeroForcingSet_insert_iff_of_zeroForces hf₂).mp (huniv ▸ pawGraph.isZeroForcingSet_univ))

private lemma isZeroForcingSet_pawGraph_some_zero_pair {i : Fin 3} (hi : i = 1 ∨ i = 2) :
    pawGraph.IsZeroForcingSet ({some 0, some i} : Set (Option (Fin 3))) := by
  have hf : pawGraph.ZeroForces ({some 0, some i} : Set _) (some 0) none :=
    ⟨by simp, by simp, by simp, fun w hadj _ ↦ by
      cases w with
      | none => rfl
      | some k => fin_cases k <;> simp at hadj⟩
  exact (isZeroForcingSet_insert_iff_of_zeroForces hf).mp
    ((isZeroForcingSet_pawGraph_of_none_mem hi).mono
      (by intro x hx; rcases hx with rfl | rfl <;> simp))

private lemma isZeroForcingSet_pawGraph_one_two :
    pawGraph.IsZeroForcingSet ({some 1, some 2} : Set (Option (Fin 3))) := by
  have hf : pawGraph.ZeroForces ({some 1, some 2} : Set _) (some 1) none :=
    ⟨by simp, by simp, by simp, fun w hadj hw ↦ by
      cases w with
      | none => rfl
      | some k => fin_cases k <;> simp_all⟩
  exact (isZeroForcingSet_insert_iff_of_zeroForces hf).mp
    ((isZeroForcingSet_pawGraph_of_none_mem (Or.inl rfl)).mono
      (by intro x hx; rcases hx with rfl | rfl <;> simp))

private lemma isFailedZeroForcingSet_pawGraph_singleton {i : Fin 3} (hi : i = 1 ∨ i = 2) :
    pawGraph.IsFailedZeroForcingSet ({some i} : Set (Option (Fin 3))) := by
  let j : Fin 3 := if i = 1 then 2 else 1
  have hst : pawGraph.IsStalledZeroForcingSet ({some i} : Set (Option (Fin 3))) :=
    (pawGraph.isStalledZeroForcingSet_iff_two_uncolored_neighbors _).mpr fun x hx ↦ by
      rw [Set.mem_singleton_iff] at hx
      subst hx
      exact Or.inr ⟨none, some j, by simp, by simp,
        by rcases hi with rfl | rfl <;> simp [j],
        by simp, by rcases hi with rfl | rfl <;> simp [j]⟩
  refine hst.isFailedZeroForcingSet_of_ne_univ fun huniv ↦ ?_
  have h : none ∈ ({some i} : Set (Option (Fin 3))) := huniv ▸ Set.mem_univ _
  simp at h

/-- Zero forcing set classification for `pawGraph`: a subset `S` is a zero forcing set if and only
if `S` contains one of the five minimal `2`-element zero forcing sets `{none, some 1}`,
`{none, some 2}`, `{some 0, some 1}`, `{some 0, some 2}`, or `{some 1, some 2}`. -/
theorem isZeroForcingSet_pawGraph_iff {S : Set (Option (Fin 3))} :
    pawGraph.IsZeroForcingSet S ↔
      {none, some 1} ⊆ S ∨ {none, some 2} ⊆ S ∨
        {some 0, some 1} ⊆ S ∨ {some 0, some 2} ⊆ S ∨ {some 1, some 2} ⊆ S := by
  refine ⟨fun hS ↦ ?_, ?_⟩
  · by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hn1, hn2, h01, h02, h12⟩
    by_cases h1 : some 1 ∈ S
    · refine (isFailedZeroForcingSet_pawGraph_singleton (Or.inl rfl)).anti ?_ hS
      rintro (⟨⟩ | k) hk
      · exact (hn1 (Set.pair_subset hk h1)).elim
      · fin_cases k
        · exact (h01 (Set.pair_subset hk h1)).elim
        · rfl
        · exact (h12 (Set.pair_subset h1 hk)).elim
    · by_cases h2 : some 2 ∈ S
      · refine (isFailedZeroForcingSet_pawGraph_singleton (Or.inr rfl)).anti ?_ hS
        rintro (⟨⟩ | k) hk
        · exact (hn2 (Set.pair_subset hk h2)).elim
        · fin_cases k
          · exact (h02 (Set.pair_subset hk h2)).elim
          · exact (h1 hk).elim
          · rfl
      · have hsub : S ⊆ ({none, some 0} : Set (Option (Fin 3))) := by
          rintro (⟨⟩ | k) hk
          · simp
          · fin_cases k <;> simp_all
        have hst : pawGraph.IsStalledZeroForcingSet ({none, some 0} : Set (Option (Fin 3))) :=
          (pawGraph.isStalledZeroForcingSet_iff_two_uncolored_neighbors _).mpr fun x hx ↦ by
            rcases hx with rfl | hx0
            · exact Or.inr ⟨some 1, some 2, by decide, by simp, by simp, by simp, by simp⟩
            · rw [Set.mem_singleton_iff] at hx0
              subst hx0
              refine Or.inl fun w hadj ↦ ?_
              cases w with
              | none => simp
              | some k => fin_cases k <;> simp at hadj
        have hne : ({none, some 0} : Set (Option (Fin 3))) ≠ Set.univ := fun huniv ↦ by
          have h : some 1 ∈ ({none, some 0} : Set (Option (Fin 3))) := huniv ▸ Set.mem_univ _
          simp at h
        exact (hst.isFailedZeroForcingSet_of_ne_univ hne).anti hsub hS
  · rintro (h | h | h | h | h)
    · exact (isZeroForcingSet_pawGraph_of_none_mem (Or.inl rfl)).mono h
    · exact (isZeroForcingSet_pawGraph_of_none_mem (Or.inr rfl)).mono h
    · exact (isZeroForcingSet_pawGraph_some_zero_pair (Or.inl rfl)).mono h
    · exact (isZeroForcingSet_pawGraph_some_zero_pair (Or.inr rfl)).mono h
    · exact isZeroForcingSet_pawGraph_one_two.mono h

end PawGraph

/-! ### 3. Coronas $H \circ r K_1$ and Partial Clique Coronas $G(r, \ell)$ -/

section CoronaAndPartialCorona

variable {V : Type*}

/-- Zero forcing set characterization for the corona $H \circ r K_1$
(`H.corona (⊥ : SimpleGraph (Fin r))`, $r \ge 2$): a subset $S$ is a zero forcing set if and only
if for every base vertex $v$, $S$ contains at least $r - 1$ of the $r$ pendant vertices
`Sum.inr (v, j)`. -/
theorem isZeroForcingSet_corona_bot_iff {H : SimpleGraph V} {r : ℕ} (hr : 2 ≤ r)
    {S : Set (V ⊕ (V × Fin r))} :
    (H.corona (⊥ : SimpleGraph (Fin r))).IsZeroForcingSet S ↔
      ∀ v : V, r - 1 ≤ {j : Fin r | Sum.inr (v, j) ∈ S}.ncard := by
  refine ⟨fun hS v ↦ ?_, fun hall ↦ ?_⟩
  · set A : Set (Fin r) := {j : Fin r | Sum.inr (v, j) ∈ S}
    have hsum : A.ncard + Aᶜ.ncard = r := by
      simpa [Nat.card_fin] using Set.ncard_add_ncard_compl A
    by_contra hlt
    have hgt1 : 1 < Aᶜ.ncard := by omega
    obtain ⟨i, hi, j, hj, hij⟩ := (Set.one_lt_ncard (Set.toFinite Aᶜ)).mp hgt1
    have hsub : S ⊆ ({Sum.inr (v, i), Sum.inr (v, j)}ᶜ : Set (V ⊕ (V × Fin r))) := by
      rintro (u | ⟨u, k⟩) hk
      · simp
      · simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
          Sum.inr.injEq, Prod.mk.injEq, not_or]
        refine ⟨fun ⟨huv, hki⟩ ↦ ?_, fun ⟨huv, hkj⟩ ↦ ?_⟩
        · subst huv; subst hki; exact hi hk
        · subst huv; subst hkj; exact hj hk
    have hne : ({Sum.inr (v, i), Sum.inr (v, j)}ᶜ : Set (V ⊕ (V × Fin r))) ≠ Set.univ :=
      fun huniv ↦ (huniv ▸ Set.mem_univ (Sum.inr (v, i)) :
        Sum.inr (v, i) ∈ ({Sum.inr (v, i), Sum.inr (v, j)}ᶜ : Set _)) (by simp)
    have hst : (H.corona (⊥ : SimpleGraph (Fin r))).IsStalledZeroForcingSet
        ({Sum.inr (v, i), Sum.inr (v, j)}ᶜ : Set _) :=
      ((H.corona (⊥ : SimpleGraph (Fin r))).isStalledZeroForcingSet_iff_two_uncolored_neighbors
        _).mpr fun x hx ↦ by
        rcases x with u | ⟨u, k⟩
        · by_cases huv : u = v
          · subst huv
            exact Or.inr ⟨Sum.inr (u, i), Sum.inr (u, j),
              fun h ↦ hij (Prod.mk.inj (Sum.inr.inj h)).2,
              by simp, by simp, rfl, rfl⟩
          · refine Or.inl fun w hadj ↦ ?_
            rcases w with u' | ⟨u', m⟩
            · simp
            · have hu' : u = u' := hadj
              subst hu'
              simp [huv]
        · refine Or.inl fun w hadj ↦ ?_
          rcases w with u' | ⟨u', m⟩
          · simp
          · exact False.elim hadj.2
    exact (hst.isFailedZeroForcingSet_of_ne_univ hne).anti hsub hS
  · let G := H.corona (⊥ : SimpleGraph (Fin r))
    set S₁ := G.zeroForcingStep S
    have hinl : ∀ v : V, Sum.inl v ∈ S₁ := fun v ↦ by
      by_cases hvS : Sum.inl v ∈ S
      · exact G.subset_zeroForcingStep S hvS
      · have hpos : 0 < {j : Fin r | Sum.inr (v, j) ∈ S}.ncard := by
          have := hall v
          omega
        obtain ⟨i, hi⟩ := (Set.ncard_pos (Set.toFinite _)).mp hpos
        refine (G.mem_zeroForcingStep S (Sum.inl v)).mpr
          (Or.inr ⟨Sum.inr (v, i), hi, hvS, rfl, fun w hadj _ ↦ ?_⟩)
        rcases w with u | ⟨u, m⟩
        · exact congrArg Sum.inl hadj.symm
        · exact False.elim hadj.2
    refine Set.eq_univ_iff_forall.mpr fun x ↦ (G.mem_zeroForcingClosure S x).mpr ⟨2, ?_⟩
    rw [Function.iterate_succ_apply', Function.iterate_one]
    rcases x with v | ⟨v, j⟩
    · exact G.subset_zeroForcingStep S₁ (hinl v)
    · by_cases hjS₁ : Sum.inr (v, j) ∈ S₁
      · exact G.subset_zeroForcingStep S₁ hjS₁
      · refine (G.mem_zeroForcingStep S₁ (Sum.inr (v, j))).mpr
          (Or.inr ⟨Sum.inl v, hinl v, hjS₁, rfl, fun w hadj hwS₁ ↦ ?_⟩)
        rcases w with u | ⟨u, k⟩
        · exact absurd (hinl u) hwS₁
        · have hvu : v = u := hadj
          subst hvu
          have hv_le := hall v
          set A : Set (Fin r) := {m : Fin r | Sum.inr (v, m) ∈ S}
          have hsum : A.ncard + Aᶜ.ncard = r := by
            simpa [Nat.card_fin] using Set.ncard_add_ncard_compl A
          have hjA : j ∉ A := fun h ↦ hjS₁ (G.subset_zeroForcingStep S h)
          have hkA : k ∉ A := fun h ↦ hwS₁ (G.subset_zeroForcingStep S h)
          suffices hkj : k = j by rw [hkj]
          by_contra hkj
          have hpair : ({k, j} : Set (Fin r)) ⊆ Aᶜ := Set.pair_subset hkA hjA
          have h2 : 2 ≤ Aᶜ.ncard := by
            simpa [Set.ncard_pair hkj] using Set.ncard_le_ncard hpair (Set.toFinite Aᶜ)
          omega

/-- The **partial clique corona** `cliquePartialCorona r ℓ` ($G(r, \ell)$) on `Fin r ⊕ Fin ℓ`:
`Sum.inl` forms an $r$-clique, `Sum.inr` forms an independent set of $\ell$ vertices, and
`Sum.inl i` is adjacent to `Sum.inr k` if and only if `i.1 = k.1`. -/
def cliquePartialCorona (r ℓ : ℕ) : SimpleGraph (Fin r ⊕ Fin ℓ) where
  Adj
    | .inl i, .inl j => i ≠ j
    | .inl i, .inr k => i.1 = k.1
    | .inr k, .inl i => k.1 = i.1
    | .inr _, .inr _ => False
  symm.symm
    | .inl _, .inl _ => Ne.symm
    | .inl _, .inr _ => Eq.symm
    | .inr _, .inl _ => Eq.symm
    | .inr _, .inr _ => id
  loopless.irrefl
    | .inl _ => fun h ↦ h rfl
    | .inr _ => id

/-- Definitional unfolding of adjacency in `cliquePartialCorona`. -/
lemma cliquePartialCorona_def (r ℓ : ℕ) :
    (cliquePartialCorona r ℓ).Adj = fun x y ↦ match x, y with
      | .inl i, .inl j => i ≠ j
      | .inl i, .inr k => i.1 = k.1
      | .inr k, .inl i => k.1 = i.1
      | .inr _, .inr _ => False := by exact rfl

@[simp, grind =]
lemma cliquePartialCorona_adj_inl_inl {r ℓ : ℕ} {i j : Fin r} :
    (cliquePartialCorona r ℓ).Adj (Sum.inl i) (Sum.inl j) ↔ i ≠ j := Iff.rfl

@[simp, grind =]
lemma cliquePartialCorona_adj_inl_inr {r ℓ : ℕ} {i : Fin r} {k : Fin ℓ} :
    (cliquePartialCorona r ℓ).Adj (Sum.inl i) (Sum.inr k) ↔ i.1 = k.1 := Iff.rfl

@[simp, grind =]
lemma cliquePartialCorona_adj_inr_inl {r ℓ : ℕ} {k : Fin ℓ} {i : Fin r} :
    (cliquePartialCorona r ℓ).Adj (Sum.inr k) (Sum.inl i) ↔ k.1 = i.1 := Iff.rfl

@[simp]
lemma cliquePartialCorona_adj_inr_inr {r ℓ : ℕ} {k₁ k₂ : Fin ℓ} :
    ¬ (cliquePartialCorona r ℓ).Adj (Sum.inr k₁) (Sum.inr k₂) := fun h ↦ h

/-- Decidable adjacency instance for `cliquePartialCorona`. -/
instance instDecidableRelCliquePartialCoronaAdj (r ℓ : ℕ) :
    DecidableRel (cliquePartialCorona r ℓ).Adj
  | .inl i, .inl j => decidable_of_iff' (i ≠ j) cliquePartialCorona_adj_inl_inl
  | .inl i, .inr k => decidable_of_iff' (i.1 = k.1) cliquePartialCorona_adj_inl_inr
  | .inr k, .inl i => decidable_of_iff' (k.1 = i.1) cliquePartialCorona_adj_inr_inl
  | .inr _, .inr _ => isFalse cliquePartialCorona_adj_inr_inr

/-- For `1 ≤ r` and `ℓ ≤ r`, `cliquePartialCorona r ℓ` is connected. -/
theorem connected_cliquePartialCorona {r ℓ : ℕ} (hr : 1 ≤ r) (hℓr : ℓ ≤ r) :
    (cliquePartialCorona r ℓ).Connected := by
  let i₀ : Fin r := ⟨0, hr⟩
  have : Nonempty (Fin r ⊕ Fin ℓ) := ⟨Sum.inl i₀⟩
  have hreach_inl : ∀ i : Fin r, (cliquePartialCorona r ℓ).Reachable (Sum.inl i) (Sum.inl i₀) :=
    fun i ↦ by
      rcases eq_or_ne i i₀ with rfl | hne
      · exact Reachable.refl _
      · exact Adj.reachable hne
  have hreach : ∀ x : Fin r ⊕ Fin ℓ, (cliquePartialCorona r ℓ).Reachable x (Sum.inl i₀) :=
    fun x ↦ by
      rcases x with i | k
      · exact hreach_inl i
      · let ik : Fin r := ⟨k.1, Nat.lt_of_lt_of_le k.2 hℓr⟩
        exact (Adj.reachable (show (cliquePartialCorona r ℓ).Adj (Sum.inr k) (Sum.inl ik)
          from rfl)).trans (hreach_inl ik)
  exact ⟨fun x y ↦ (hreach x).trans (hreach y).symm⟩

/-- For `2 ≤ r` and `ℓ ≤ r`, no vertex of `cliquePartialCorona r ℓ` is isolated. -/
theorem not_isIsolated_cliquePartialCorona {r ℓ : ℕ} (hr : 2 ≤ r) (hℓr : ℓ ≤ r)
    (x : Fin r ⊕ Fin ℓ) : ¬ (cliquePartialCorona r ℓ).IsIsolated x := by
  rcases x with i | k
  · by_cases hi0 : i.1 = 0
    · exact fun h ↦ h (Sum.inl ⟨1, hr⟩) (Fin.ne_of_val_ne (by dsimp; omega))
    · exact fun h ↦ h (Sum.inl ⟨0, by omega⟩) (Fin.ne_of_val_ne (by dsimp; omega))
  · exact fun h ↦ h (Sum.inl ⟨k.1, Nat.lt_of_lt_of_le k.2 hℓr⟩) rfl

/-- For `3 ≤ r` and `ℓ ≤ r`, the leaf set of `cliquePartialCorona r ℓ` is `Set.range Sum.inr`. -/
theorem leafSet_cliquePartialCorona {r ℓ : ℕ} (hr : 3 ≤ r) (hℓr : ℓ ≤ r) :
    (cliquePartialCorona r ℓ).leafSet = Set.range Sum.inr := by
  ext x
  rw [mem_leafSet_iff]
  rcases x with i | k
  · simp only [Set.mem_range, reduceCtorEq, exists_false, iff_false]
    rintro ⟨w, hwu, huniq⟩
    let j₁ : Fin r := if i.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    let j₂ : Fin r := if i.1 ≤ 1 then ⟨2, hr⟩ else ⟨1, by omega⟩
    have hij₁ : i ≠ j₁ := by
      apply Fin.ne_of_val_ne
      by_cases h0 : i.1 = 0 <;> simp [j₁, h0]
    have hij₂ : i ≠ j₂ := by
      apply Fin.ne_of_val_ne
      by_cases h1 : i.1 ≤ 1 <;> simp [j₂, h1] <;> omega
    have hj₁₂ : j₁ ≠ j₂ := by
      apply Fin.ne_of_val_ne
      by_cases h0 : i.1 = 0 <;> by_cases h1 : i.1 ≤ 1 <;> simp [j₁, j₂, h0, h1]
    have heq₁ : Sum.inl j₁ = w := huniq (Sum.inl j₁) hij₁
    have heq₂ : Sum.inl j₂ = w := huniq (Sum.inl j₂) hij₂
    exact hj₁₂ (Sum.inl.inj (heq₁.trans heq₂.symm))
  · refine ⟨fun _ ↦ ⟨k, rfl⟩,
      fun _ ↦ ⟨Sum.inl ⟨k.1, Nat.lt_of_lt_of_le k.2 hℓr⟩, rfl, fun w hw ↦ ?_⟩⟩
    rcases w with i | k'
    · exact congrArg Sum.inl (Fin.ext hw.symm)
    · exact False.elim hw

/-- For `ℓ ≤ r` and every clique vertex `Sum.inl i` (`i : Fin r`), the closed neighborhood
`setClosedNeighborSet {Sum.inl i}` is a zero forcing set of `cliquePartialCorona r ℓ`
(witnessing that `{Sum.inl i}` is a power dominating set). -/
theorem isZeroForcingSet_cliquePartialCorona_inl {r ℓ : ℕ} (hℓr : ℓ ≤ r) (i : Fin r) :
    (cliquePartialCorona r ℓ).IsZeroForcingSet
      ((cliquePartialCorona r ℓ).setClosedNeighborSet {Sum.inl i}) := by
  let G := cliquePartialCorona r ℓ
  let B := G.setClosedNeighborSet {Sum.inl i}
  have hinl : ∀ j : Fin r, Sum.inl j ∈ B := fun j ↦ by
    change Sum.inl j ∈ G.setClosedNeighborSet {Sum.inl i}
    rw [setClosedNeighborSet_singleton, mem_closedNeighborSet]
    rcases eq_or_ne j i with rfl | hne
    · exact Or.inl rfl
    · exact Or.inr hne.symm
  refine Set.eq_univ_iff_forall.mpr fun x ↦ (G.mem_zeroForcingClosure B x).mpr ⟨1, ?_⟩
  rw [Function.iterate_one]
  rcases x with j | k
  · exact G.subset_zeroForcingStep B (hinl j)
  · by_cases hkB : Sum.inr k ∈ B
    · exact G.subset_zeroForcingStep B hkB
    · let jk : Fin r := ⟨k.1, Nat.lt_of_lt_of_le k.2 hℓr⟩
      refine (G.mem_zeroForcingStep B (Sum.inr k)).mpr
        (Or.inr ⟨Sum.inl jk, hinl jk, hkB, rfl, fun w hadj hwB ↦ ?_⟩)
      rcases w with j' | k'
      · exact absurd (hinl j') hwB
      · exact congrArg Sum.inr (Fin.ext hadj.symm)

/-- For `ℓ + 2 ≤ r`, the closed neighborhood of `Set.range Sum.inr` in `cliquePartialCorona r ℓ`
is stalled and proper, hence not a zero forcing set (witnessing that the pendant set is not a
power dominating set). -/
theorem not_isZeroForcingSet_cliquePartialCorona_range_inr {r ℓ : ℕ} (hℓr : ℓ + 2 ≤ r) :
    ¬ (cliquePartialCorona r ℓ).IsZeroForcingSet
      ((cliquePartialCorona r ℓ).setClosedNeighborSet (Set.range Sum.inr)) := by
  let G := cliquePartialCorona r ℓ
  set B := G.setClosedNeighborSet (Set.range Sum.inr)
  let i₁ : Fin r := ⟨ℓ, by omega⟩
  let i₂ : Fin r := ⟨ℓ + 1, by omega⟩
  have hi₁_not : Sum.inl i₁ ∉ B := by
    rw [mem_setClosedNeighborSet]
    rintro (⟨k, hk⟩ | ⟨y, ⟨k, rfl⟩, hadj⟩)
    · exact Sum.inr_ne_inl hk
    · have hk_lt := k.2
      change k.1 = ℓ at hadj
      omega
  have hi₂_not : Sum.inl i₂ ∉ B := by
    rw [mem_setClosedNeighborSet]
    rintro (⟨k, hk⟩ | ⟨y, ⟨k, rfl⟩, hadj⟩)
    · exact Sum.inr_ne_inl hk
    · have hk_lt := k.2
      change k.1 = ℓ + 1 at hadj
      omega
  have hne : B ≠ Set.univ := fun huniv ↦ hi₁_not (huniv ▸ Set.mem_univ _)
  have hst : G.IsStalledZeroForcingSet B :=
    (G.isStalledZeroForcingSet_iff_two_uncolored_neighbors B).mpr fun x hx ↦ by
      rcases x with i | k
      · have hi_lt : i.1 < ℓ := by
          rw [mem_setClosedNeighborSet] at hx
          rcases hx with ⟨k, hk⟩ | ⟨_, ⟨k, rfl⟩, hadj⟩
          · exact (Sum.inr_ne_inl hk).elim
          · change k.1 = i.1 at hadj
            omega
        exact Or.inr ⟨Sum.inl i₁, Sum.inl i₂,
          fun h ↦ by have := congrArg Fin.val (Sum.inl.inj h); dsimp [i₁, i₂] at this; omega,
          hi₁_not, hi₂_not,
          Fin.ne_of_val_ne (by dsimp [i₁]; omega),
          Fin.ne_of_val_ne (by dsimp [i₂]; omega)⟩
      · refine Or.inl fun w hadj ↦ ?_
        rcases w with i | k'
        · rw [mem_setClosedNeighborSet]
          exact Or.inr ⟨Sum.inr k, ⟨k, rfl⟩, hadj⟩
        · exact False.elim hadj
  exact hst.isFailedZeroForcingSet_of_ne_univ hne

/-- For `3 ≤ r` and `ℓ + 2 ≤ r`, the closed neighborhood of `(cliquePartialCorona r ℓ).leafSet`
is not a zero forcing set of `cliquePartialCorona r ℓ`. -/
theorem not_isZeroForcingSet_cliquePartialCorona_leafSet {r ℓ : ℕ} (hr : 3 ≤ r)
    (hℓr : ℓ + 2 ≤ r) :
    ¬ (cliquePartialCorona r ℓ).IsZeroForcingSet
      ((cliquePartialCorona r ℓ).setClosedNeighborSet (cliquePartialCorona r ℓ).leafSet) := by
  rw [leafSet_cliquePartialCorona hr (by omega)]
  exact not_isZeroForcingSet_cliquePartialCorona_range_inr hℓr

end CoronaAndPartialCorona

/-! ### 4. False-Twin Set Bound -/

section FalseTwinSet

variable {V : Type*}

/-- A subset `T : Set V` is a **set of false twins** (independent twins) in `G` if every pair of
distinct vertices in `T` are false twins (`G.IsFalseTwin`), i.e. nonadjacent with identical open
neighborhoods. -/
def IsFalseTwinSet (G : SimpleGraph V) (T : Set V) : Prop :=
  T.Pairwise G.IsFalseTwin

lemma isFalseTwinSet_def (G : SimpleGraph V) (T : Set V) :
    IsFalseTwinSet G T = T.Pairwise G.IsFalseTwin := by exact rfl

@[simp, grind =]
lemma isFalseTwinSet_iff {G : SimpleGraph V} {T : Set V} :
    IsFalseTwinSet G T ↔ T.Pairwise G.IsFalseTwin := Iff.rfl

/-- Every zero forcing set `S` of a finite graph `G` must contain at least `T.ncard - 1` vertices
of any false-twin set `T` (`T.ncard - 1 ≤ (S ∩ T).ncard`). -/
theorem IsFalseTwinSet.ncard_sub_one_le_ncard_inter [Finite V] {G : SimpleGraph V} {T S : Set V}
    (hT : IsFalseTwinSet G T) (hS : G.IsZeroForcingSet S) :
    T.ncard - 1 ≤ (S ∩ T).ncard := by
  have hpart : (T \ S) ∪ (S ∩ T) = T := by
    rw [Set.inter_comm]
    exact Set.sdiff_union_inter T S
  have hdisj : Disjoint (T \ S) (S ∩ T) :=
    Set.disjoint_left.mpr fun _ hx hy ↦ hx.2 hy.1
  have hsum : (T \ S).ncard + (S ∩ T).ncard = T.ncard := by
    rw [← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hpart]
  suffices hle1 : (T \ S).ncard ≤ 1 by omega
  by_contra hgt1
  obtain ⟨u, hu, v, hv, huv⟩ :=
    (Set.one_lt_ncard (Set.toFinite (T \ S))).mp (Nat.lt_of_not_ge hgt1)
  have htwin : G.IsFalseTwin u v := hT hu.1 hv.1 huv
  have hst : G.IsStalledZeroForcingSet ({u, v}ᶜ : Set V) :=
    (isStalledZeroForcingSet_compl_pair_iff_isModule huv).mpr htwin.isModule
  have hne : ({u, v}ᶜ : Set V) ≠ Set.univ := fun huniv ↦
    (huniv ▸ Set.mem_univ u : u ∈ ({u, v}ᶜ : Set V)) (by simp)
  have hsub : S ⊆ ({u, v}ᶜ : Set V) := fun x hx hmem ↦ by
    rcases hmem with rfl | rfl
    · exact hu.2 hx
    · exact hv.2 hx
  exact (hst.isFailedZeroForcingSet_of_ne_univ hne).anti hsub hS

end FalseTwinSet

end Papers.arxiv_2205_09668
