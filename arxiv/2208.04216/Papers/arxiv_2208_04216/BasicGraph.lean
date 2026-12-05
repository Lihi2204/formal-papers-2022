module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramtin Afshar, Michael T. Goodrich, "Exact
   Learning of Multitrees and Almost-Trees Using Path Queries", arXiv:2208.04216,
   https://arxiv.org/abs/2208.04216. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_04216.Defs
import CslibFrontier.Foundations.Relation.Acyclic
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Nodup
import Mathlib.Logic.Relation

/-!
# Structural Graph Theory for DAGs, Arborescences, Multitrees, and Almost-Trees

This module establishes the structural properties of finite DAGs, arborescences, multitrees,
separator splits, and almost-trees needed by the learning algorithms and lower bounds for
`arXiv:2208.04216`.

## Main results

- **DAG rank & reachability**: `IsDAG.exists_rank_fintype`, `IsDAG.antisymm_reflTransGen`,
  `IsDAG.exists_root_ancestor`, `IsRootedDAG.reachable_from_root`,
  `IsDAG.reflTransGen_iff_exists_dipath`, `isDipath_reverse`, `IsDAG.heightLe_card_sub_one`.
- **Covering relation & transitive-free DAGs**: `IsCover`, `IsDAG.adj_of_isCover`,
  `HasNoTransitiveEdge.adj_iff_isCover`, `IsRootedDAG.exists_spanning_arborescence`.
- **Arborescences**: `isArborescence_iff_reverse_isInArborescence`,
  `IsArborescence.existsUnique_parent`, `IsArborescence.ancestors_total`,
  `IsArborescence.disjoint_descendants_children`, `IsArborescence.induced_descendants`,
  `IsArborescence.noTransitive`, `IsArborescence.hasBoundedPathsFromRoot_one`,
  `IsArborescence.exists_lca`.
- **Multitrees**: `IsMultitree.reverse`, `IsMultitree.noTransitive`,
  `IsMultitree.induced_descendants_isArborescence`, `induced_compl_roots_iff`.
- **Separator split invariance**: `split_descendants_isRootedDAG`, `split_compl_isRootedDAG`,
  `split_descendants_pathQuery_eq`, `split_compl_pathQuery_eq`, `glue_arborescence`.
- **Almost-trees**: `IsAlmostTree.isRootedDAG`, `IsAlmostTree.hasBoundedPathsFromRoot_two`,
  `IsAlmostTree.unique_crossEdge_of_arborescence`.
-/

public section

namespace Papers.arxiv_2208_04216

section BasicDAG

variable {V : Type*}

/-- In a DAG, no vertex has a directed path of length `≥ 1` to itself. -/
theorem IsDAG.not_transGen_self {G : Digraph V} (hG : IsDAG G) (v : V) :
    ¬Relation.TransGen G.Adj v v :=
  hG.irrefl v

/-- A DAG has no self-loops. -/
theorem IsDAG.not_adj_self {G : Digraph V} (hG : IsDAG G) (v : V) : ¬G.Adj v v :=
  fun h => hG.irrefl v (.single h)

/-- Reachability in a DAG is antisymmetric. -/
theorem IsDAG.antisymm_reflTransGen {G : Digraph V} (hG : IsDAG G) {u v : V}
    (huv : Relation.ReflTransGen G.Adj u v) (hvu : Relation.ReflTransGen G.Adj v u) :
    u = v := by
  by_contra hne
  have h1 : Relation.TransGen G.Adj u v :=
    (Relation.reflTransGen_iff_eq_or_transGen.mp huv).resolve_left (Ne.symm hne)
  have h2 : Relation.TransGen G.Adj v u :=
    (Relation.reflTransGen_iff_eq_or_transGen.mp hvu).resolve_left hne
  exact hG.irrefl u (h1.trans h2)

/-- Strict reachability in a DAG equals reachability between distinct vertices. -/
theorem IsDAG.transGen_iff_reflTransGen_ne {G : Digraph V} (hG : IsDAG G) {u v : V} :
    Relation.TransGen G.Adj u v ↔ Relation.ReflTransGen G.Adj u v ∧ u ≠ v := by
  constructor
  · intro h
    refine ⟨h.to_reflTransGen, fun heq => hG.irrefl u (heq ▸ h)⟩
  · rintro ⟨h, hne⟩
    exact (Relation.reflTransGen_iff_eq_or_transGen.mp h).resolve_left (Ne.symm hne)

/-- Reversing all edges of a DAG produces a DAG. -/
theorem IsDAG.reverse {G : Digraph V} (hG : IsDAG G) : IsDAG (reverseDigraph G) := by
  refine ⟨fun v hv => ?_⟩
  have hv' : Relation.TransGen G.Adj v v :=
    (Relation.transGen_swap (r := G.Adj)).mp hv
  exact hG.irrefl v hv'

/-- Any induced subgraph of a DAG is a DAG. -/
theorem IsDAG.induced {G : Digraph V} (hG : IsDAG G) (S : Finset V) :
    IsDAG (inducedDigraph G S) := by
  refine ⟨fun v hv => ?_⟩
  have hlift : ∀ {x y : S}, Relation.TransGen (inducedDigraph G S).Adj x y →
      Relation.TransGen G.Adj x.1 y.1 := by
    intro x y h
    induction h with
    | single hxy => exact .single hxy
    | tail _ hbc ih => exact ih.tail hbc
  exact hG.irrefl v.1 (hlift hv)

/-- Monotonicity of `Relation.TransGen` along digraph inclusion. -/
theorem transGen_mono {G H : Digraph V} (hle : G ≤ H) {u v : V}
    (h : Relation.TransGen G.Adj u v) : Relation.TransGen H.Adj u v := by
  induction h with
  | single hab => exact .single (hle hab)
  | tail _ hbc ih => exact ih.tail (hle hbc)

/-- Monotonicity of `Relation.ReflTransGen` along digraph inclusion. -/
theorem reflTransGen_mono {G H : Digraph V} (hle : G ≤ H) {u v : V}
    (h : Relation.ReflTransGen G.Adj u v) : Relation.ReflTransGen H.Adj u v := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact ih.tail (hle hbc)

/-- Any subgraph of a DAG is a DAG. -/
theorem IsDAG.mono {G H : Digraph V} (hH : IsDAG H) (hle : G ≤ H) : IsDAG G :=
  ⟨fun v hv => hH.irrefl v (transGen_mono hle hv)⟩

/-- Topological numbering of a finite DAG via `Relation.Acyclic.exists_rank`. -/
theorem IsDAG.exists_rank_fintype [Fintype V] {G : Digraph V} (hG : IsDAG G) :
    ∃ f : V → ℕ, (∀ v : V, f v < Fintype.card V) ∧ ∀ u v : V, G.Adj u v → f u < f v := by
  obtain ⟨f, hlt, hmono⟩ := hG.exists_rank Finset.univ (fun _ _ _ => ⟨Finset.mem_univ _,
    Finset.mem_univ _⟩)
  exact ⟨f, fun v => by simpa using hlt v (Finset.mem_univ v), hmono⟩

/-- Rank strictly increases along any nonempty directed path in a DAG. -/
theorem rank_lt_of_transGen {G : Digraph V} {f : V → ℕ}
    (hf : ∀ u v : V, G.Adj u v → f u < f v) {u v : V}
    (h : Relation.TransGen G.Adj u v) : f u < f v := by
  induction h with
  | single hab => exact hf _ _ hab
  | tail _ hbc ih => exact ih.trans (hf _ _ hbc)

/-- Rank is nondecreasing along reachability in a DAG. -/
theorem rank_le_of_reflTransGen {G : Digraph V} {f : V → ℕ}
    (hf : ∀ u v : V, G.Adj u v → f u < f v) {u v : V}
    (h : Relation.ReflTransGen G.Adj u v) : f u ≤ f v := by
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp h with rfl | h'
  · exact le_rfl
  · exact (rank_lt_of_transGen hf h').le

/-- Every vertex in a finite DAG has a root ancestor (`IsRoot G r`). -/
theorem IsDAG.exists_root_ancestor [Finite V] {G : Digraph V} (hG : IsDAG G) (v : V) :
    ∃ r : V, IsRoot G r ∧ Relation.ReflTransGen G.Adj r v := by
  let _ := Fintype.ofFinite V
  obtain ⟨f, -, hf⟩ := hG.exists_rank_fintype
  have haux : ∀ k : ℕ, ∀ w : V, f w = k →
      ∃ r : V, IsRoot G r ∧ Relation.ReflTransGen G.Adj r w := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro w hfw
      by_cases hr : IsRoot G w
      · exact ⟨w, hr, .refl⟩
      · rw [not_isRoot_iff_exists_adj] at hr
        obtain ⟨u, huw⟩ := hr
        have hlt : f u < k := hfw ▸ hf u w huw
        obtain ⟨r, hr_root, hru⟩ := ih (f u) hlt u rfl
        exact ⟨r, hr_root, hru.tail huw⟩
  exact haux (f v) v rfl

/-- In a finite rooted DAG with root `r`, every vertex is reachable from `r`. -/
theorem IsRootedDAG.reachable_from_root [Finite V] {G : Digraph V} {r : V}
    (hG : IsRootedDAG G r) (v : V) : Relation.ReflTransGen G.Adj r v := by
  obtain ⟨r', hr', hreach⟩ := hG.isDAG.exists_root_ancestor v
  rwa [(hG.root_unique r').mp hr'] at hreach

/-- In a finite rooted DAG, every vertex lies in `descendants G r`. -/
theorem IsRootedDAG.descendants_root [Fintype V] {G : Digraph V} {r : V}
    (hG : IsRootedDAG G r) : descendants G r = Finset.univ := by
  ext v
  simp [hG.reachable_from_root v]

/-- In a rooted DAG, every non-root vertex has at least one parent. -/
theorem IsRootedDAG.exists_parent_of_ne_root {G : Digraph V} {r : V}
    (hG : IsRootedDAG G r) {v : V} (hv : v ≠ r) : ∃ u : V, G.Adj u v := by
  by_contra h
  push Not at h
  exact hv ((hG.root_unique v).mp h)

/-- Every vertex in a finite DAG has a leaf descendant (`∀ u, ¬G.Adj l u`). -/
theorem IsDAG.exists_leaf_descendant [Finite V] {G : Digraph V} (hG : IsDAG G) (v : V) :
    ∃ l : V, (∀ u : V, ¬G.Adj l u) ∧ Relation.ReflTransGen G.Adj v l := by
  obtain ⟨l, hl, hreach⟩ := hG.reverse.exists_root_ancestor v
  exact ⟨l, hl, (Relation.reflTransGen_swap (r := G.Adj)).mp hreach⟩

/-- Every finite DAG `G` has a minimal element in any nonempty `Finset S`. -/
theorem IsDAG.exists_minimal_in_finset [Finite V] {G : Digraph V} (hG : IsDAG G)
    {S : Finset V} (hS : S.Nonempty) :
    ∃ y ∈ S, ∀ a ∈ S, a ≠ y → ¬Relation.ReflTransGen G.Adj a y := by
  let _ := Fintype.ofFinite V
  obtain ⟨f, -, hf⟩ := hG.exists_rank_fintype
  obtain ⟨y, hyS, hymin⟩ := S.exists_min_image f hS
  refine ⟨y, hyS, fun a haS hne hay => ?_⟩
  have hlt : f a < f y := rank_lt_of_transGen hf
    ((hG.transGen_iff_reflTransGen_ne).mpr ⟨hay, hne⟩)
  exact not_lt_of_ge (hymin a haS) hlt

/-- Every finite DAG `G` has a maximal element in any nonempty `Finset S`. -/
theorem IsDAG.exists_maximal_in_finset [Finite V] {G : Digraph V} (hG : IsDAG G)
    {S : Finset V} (hS : S.Nonempty) :
    ∃ y ∈ S, ∀ a ∈ S, a ≠ y → ¬Relation.ReflTransGen G.Adj y a := by
  obtain ⟨y, hyS, hmin⟩ := hG.reverse.exists_minimal_in_finset hS
  refine ⟨y, hyS, fun a haS hne hya => hmin a haS hne ?_⟩
  exact (Relation.reflTransGen_swap (r := G.Adj)).mpr hya

/-! ### Dipaths in a DAG -/

/-- Any chain in a DAG is automatically duplicate-free (`Nodup`). -/
theorem IsDAG.nodup_of_isChain {G : Digraph V} (hG : IsDAG G) {p : List V}
    (hch : p.IsChain G.Adj) : p.Nodup := by
  induction p with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    cases xs with
    | nil => exact List.nodup_singleton x
    | cons y ys =>
      rw [List.isChain_cons_cons] at hch
      refine List.nodup_cons.mpr ⟨fun hmem => ?_, ih hch.2⟩
      have hreach : Relation.ReflTransGen G.Adj y x := by
        have hch2 := hch.2
        clear hch ih
        induction ys generalizing y with
        | nil =>
          simp only [List.mem_singleton] at hmem
          subst hmem
          exact .refl
        | cons z zs ih2 =>
          rw [List.isChain_cons_cons] at hch2
          rcases List.mem_cons.mp hmem with rfl | hmem'
          · exact .refl
          · exact Relation.ReflTransGen.head hch2.1 (ih2 z hmem' hch2.2)
      exact hG.irrefl x (Relation.TransGen.head'_iff.mpr ⟨y, hch.1, hreach⟩)

/-- Every vertex on a dipath from `u` to `v` is reachable from `u` and reaches `v`. -/
theorem mem_isDipath_reach {G : Digraph V} {u v : V} {p : List V}
    (hp : G.IsDipath u v p) {x : V} (hx : x ∈ p) :
    Relation.ReflTransGen G.Adj u x ∧ Relation.ReflTransGen G.Adj x v := by
  rcases hp with ⟨-, hhead, hlast, hch⟩
  have haux : ∀ {l : List V} {a b : V}, l.head? = some a → l.getLast? = some b →
      l.IsChain G.Adj → ∀ {z : V}, z ∈ l →
        Relation.ReflTransGen G.Adj a z ∧ Relation.ReflTransGen G.Adj z b := by
    intro l
    induction l with
    | nil => intro _ _ h; simp at h
    | cons y ys ih =>
      intro a b hhd hlst hchain z hz
      simp only [List.head?_cons, Option.some.injEq] at hhd
      subst hhd
      cases ys with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hlst
        subst hlst
        simp only [List.mem_singleton] at hz
        subst hz
        exact ⟨.refl, .refl⟩
      | cons w ws =>
        rw [List.isChain_cons_cons] at hchain
        rw [List.getLast?_cons_cons] at hlst
        rcases List.mem_cons.mp hz with rfl | hz'
        · have hw := ih rfl hlst hchain.2 List.mem_cons_self
          exact ⟨.refl, .head hchain.1 hw.2⟩
        · have hz2 := ih rfl hlst hchain.2 hz'
          exact ⟨.head hchain.1 hz2.1, hz2.2⟩
  exact haux hhead hlast hch hx

/-- If `G.IsDipath u v p` then `Relation.ReflTransGen G.Adj u v`. -/
theorem reflTransGen_of_isDipath {G : Digraph V} {u v : V} {p : List V}
    (hp : G.IsDipath u v p) : Relation.ReflTransGen G.Adj u v := by
  have hu : u ∈ p := List.mem_of_head? hp.2.1
  exact (mem_isDipath_reach hp hu).2

/-- In a DAG, `Relation.ReflTransGen G.Adj u v` holds iff there exists a dipath from `u` to `v`. -/
theorem IsDAG.reflTransGen_iff_exists_dipath {G : Digraph V} (hG : IsDAG G) {u v : V} :
    Relation.ReflTransGen G.Adj u v ↔ ∃ p : List V, G.IsDipath u v p := by
  constructor
  · intro h
    obtain ⟨l, hch, hlast⟩ := List.exists_isChain_cons_of_relationReflTransGen h
    refine ⟨u :: l, hG.nodup_of_isChain hch, rfl, ?_, hch⟩
    rw [List.getLast?_eq_some_getLast (List.cons_ne_nil u l), hlast]
  · rintro ⟨p, hp⟩
    exact reflTransGen_of_isDipath hp

/-- A single-vertex dipath `[u]` from `u` to `u`. -/
theorem isDipath_singleton (G : Digraph V) (u : V) : G.IsDipath u u [u] :=
  ⟨List.nodup_singleton u, rfl, rfl, List.isChain_singleton u⟩

/-- A single-edge dipath `[u, v]` in a DAG. -/
theorem IsDAG.isDipath_pair {G : Digraph V} (hG : IsDAG G) {u v : V} (huv : G.Adj u v) :
    G.IsDipath u v [u, v] := by
  refine ⟨?_, rfl, rfl, List.isChain_cons_cons.mpr ⟨huv, List.isChain_singleton v⟩⟩
  rw [List.nodup_cons]
  exact ⟨fun h => hG.not_adj_self u (List.mem_singleton.mp h ▸ huv), List.nodup_singleton v⟩

/-- Prepending an edge `G.Adj u w` to a dipath from `w` to `v` in a DAG yields a dipath. -/
theorem IsDAG.isDipath_cons {G : Digraph V} (hG : IsDAG G) {u w v : V} {p : List V}
    (huw : G.Adj u w) (hp : G.IsDipath w v p) : G.IsDipath u v (u :: p) := by
  cases p with
  | nil => simp [Digraph.IsDipath] at hp
  | cons x xs =>
    simp only [Digraph.IsDipath, List.head?_cons, Option.some.injEq] at hp
    rcases hp with ⟨-, hxw, hlast, hch⟩
    subst hxw
    have hch' : (u :: x :: xs).IsChain G.Adj := List.isChain_cons_cons.mpr ⟨huw, hch⟩
    refine ⟨hG.nodup_of_isChain hch', rfl, ?_, hch'⟩
    rw [List.getLast?_cons_cons]
    exact hlast

/-- Concatenating a dipath from `u` to `w` and a dipath from `w` to `v` in a DAG yields a dipath
(splitting off the shared vertex `w`). -/
theorem IsDAG.isDipath_append {G : Digraph V} (hG : IsDAG G) {u w v : V} {p q : List V}
    (hp : G.IsDipath u w p) (hq : G.IsDipath w v q) :
    G.IsDipath u v (p ++ q.tail) := by
  cases q with
  | nil => simp [Digraph.IsDipath] at hq
  | cons x xs =>
    simp only [Digraph.IsDipath, List.head?_cons, Option.some.injEq] at hq
    rcases hq with ⟨-, hxw, hqlast, hqch⟩
    subst hxw
    simp only [List.tail_cons]
    have hpne : p ≠ [] := fun h => by simp [Digraph.IsDipath, h] at hp
    cases xs with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hqlast
      subst hqlast
      simpa using hp
    | cons y ys =>
      rw [List.isChain_cons_cons] at hqch
      have hch : (p ++ y :: ys).IsChain G.Adj := by
        rw [List.isChain_append]
        refine ⟨hp.2.2.2, hqch.2, fun a ha b hb => ?_⟩
        rw [hp.2.2.1, Option.mem_some_iff] at ha
        rw [List.head?_cons, Option.mem_some_iff] at hb
        subst ha; subst hb
        exact hqch.1
      refine ⟨hG.nodup_of_isChain hch, ?_, ?_, hch⟩
      · rw [List.head?_append_of_ne_nil _ hpne]
        exact hp.2.1
      · rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil y ys)]
        simpa [List.getLast?_cons_cons] using hqlast

/-- Reversing a dipath gives a dipath in `reverseDigraph G`. -/
theorem isDipath_reverse {G : Digraph V} {u v : V} {p : List V} :
    (reverseDigraph G).IsDipath u v p ↔ G.IsDipath v u p.reverse := by
  have hrev_chain : ∀ l : List V, l.IsChain (reverseDigraph G).Adj ↔ l.reverse.IsChain G.Adj := by
    intro l
    rw [List.isChain_reverse]
    rfl
  constructor
  · rintro ⟨hnd, hhd, hlst, hch⟩
    refine ⟨List.nodup_reverse.mpr hnd, ?_, ?_, (hrev_chain p).mp hch⟩
    · rwa [List.head?_reverse]
    · rwa [List.getLast?_reverse]
  · rintro ⟨hnd, hhd, hlst, hch⟩
    refine ⟨List.nodup_reverse.mp hnd, ?_, ?_, (hrev_chain p).mpr hch⟩
    · rwa [List.getLast?_reverse] at hlst
    · rwa [List.head?_reverse] at hhd

/-- Every finite DAG on `n` vertices has height at most `n - 1` (if `V` is nonempty). -/
theorem IsDAG.heightLe_card_sub_one [Fintype V] [Nonempty V] {G : Digraph V} (_hG : IsDAG G) :
    HeightLe G (Fintype.card V - 1) := by
  intro u v p hp
  have hlen : p.length ≤ Fintype.card V := hp.1.length_le_card
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  omega

/-- Dipath monotonicity along subgraph inclusion `G ≤ H`. -/
theorem isDipath_mono {G H : Digraph V} (hle : G ≤ H) {u v : V} {p : List V}
    (hp : G.IsDipath u v p) : H.IsDipath u v p :=
  ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.imp fun _ _ h => hle h⟩

/-- Height is monotone under subgraph inclusion. -/
theorem HeightLe.mono {G H : Digraph V} {h : ℕ} (hle : G ≤ H) (hH : HeightLe H h) :
    HeightLe G h :=
  fun u v p hp => hH u v p (isDipath_mono hle hp)

/-- Lifting a dipath from an induced subgraph `inducedDigraph G S` to `G`. -/
theorem isDipath_induced_map {G : Digraph V} {S : Finset V} {u v : S} {p : List S}
    (hp : (inducedDigraph G S).IsDipath u v p) :
    G.IsDipath u.1 v.1 (p.map Subtype.val) := by
  rcases hp with ⟨hnd, hhd, hlst, hch⟩
  refine ⟨hnd.map Subtype.val_injective, ?_, ?_, ?_⟩
  · rw [List.head?_map, hhd]; rfl
  · rw [List.getLast?_map, hlst]; rfl
  · exact List.isChain_map_of_isChain Subtype.val (fun _ _ h => h) hch

end BasicDAG

/-! ## Covering Relation and Transitive-Free DAGs -/

section Covers

variable {V : Type*}

/-- `(u, v)` is a covering pair in the reachability poset of `G`: `u →⁺ v` with no strictly
intermediate vertex `z`. -/
@[expose] def IsCover (G : Digraph V) (u v : V) : Prop :=
  Relation.TransGen G.Adj u v ∧
    ∀ z : V, Relation.TransGen G.Adj u z → ¬Relation.TransGen G.Adj z v

/-- Every covering pair in a DAG is an actual directed edge of `G`. -/
theorem IsDAG.adj_of_isCover {G : Digraph V} (_hG : IsDAG G) {u v : V}
    (hc : IsCover G u v) : G.Adj u v := by
  rcases Relation.TransGen.head'_iff.mp hc.1 with ⟨w, huw, hwv⟩
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp hwv with rfl | htr
  · exact huw
  · exact absurd htr (hc.2 w (.single huw))

/-- In a DAG without transitive edges, edges coincide exactly with covering pairs of the
reachability relation. -/
theorem HasNoTransitiveEdge.adj_iff_isCover {G : Digraph V} (hG : IsDAG G)
    (hnt : HasNoTransitiveEdge G) {u v : V} :
    G.Adj u v ↔ IsCover G u v := by
  constructor
  · intro huv
    refine ⟨.single huv, fun z huz hzv => ?_⟩
    obtain ⟨p, hp⟩ := hG.reflTransGen_iff_exists_dipath.mp huz.to_reflTransGen
    obtain ⟨q, hq⟩ := hG.reflTransGen_iff_exists_dipath.mp hzv.to_reflTransGen
    have hpq := hG.isDipath_append hp hq
    have hplen : 2 ≤ p.length := by
      cases p with
      | nil => simp [Digraph.IsDipath] at hp
      | cons a as =>
        cases as with
        | nil =>
          simp only [Digraph.IsDipath, List.head?_cons, List.getLast?_singleton,
            Option.some.injEq] at hp
          exact absurd (hp.2.1.symm.trans hp.2.2.1) (fun heq => hG.irrefl u (heq ▸ huz))
        | cons _ _ => simp
    have hqlen : 2 ≤ q.length := by
      cases q with
      | nil => simp [Digraph.IsDipath] at hq
      | cons a as =>
        cases as with
        | nil =>
          simp only [Digraph.IsDipath, List.head?_cons, List.getLast?_singleton,
            Option.some.injEq] at hq
          exact absurd (hq.2.1.symm.trans hq.2.2.1) (fun heq => hG.irrefl z (heq ▸ hzv))
        | cons _ _ => simp
    have hlen : 2 < (p ++ q.tail).length := by
      rw [List.length_append, List.length_tail]
      omega
    exact hnt u v ⟨huv, p ++ q.tail, hpq, hlen⟩
  · exact hG.adj_of_isCover

/-- In a finite rooted DAG, every non-root vertex has a covering parent (recoverable purely from
`pathQuery`). -/
theorem IsRootedDAG.exists_cover_of_ne_root [Finite V] {G : Digraph V} {r : V}
    (hG : IsRootedDAG G r) {v : V} (hv : v ≠ r) : ∃ u : V, IsCover G u v := by
  let _ := Fintype.ofFinite V
  have hne : (strictAncestors G v).Nonempty := by
    refine ⟨r, mem_strictAncestors.mpr ?_⟩
    exact (hG.isDAG.transGen_iff_reflTransGen_ne).mpr ⟨hG.reachable_from_root v, hv.symm⟩
  obtain ⟨u, hu, hmax⟩ := hG.isDAG.exists_maximal_in_finset hne
  have huv : Relation.TransGen G.Adj u v := mem_strictAncestors.mp hu
  refine ⟨u, huv, fun z huz hzv => ?_⟩
  have hz : z ∈ strictAncestors G v := mem_strictAncestors.mpr hzv
  have hneuz : z ≠ u := fun heq => hG.isDAG.irrefl u (heq ▸ huz)
  exact hmax z hz hneuz huz.to_reflTransGen

end Covers

/-! ## Arborescences -/

section Arborescence

variable {V : Type*}

/-- Bridge to `CslibFrontier.Foundations.Combinatorics.Digraph.Arborescence`: an out-arborescence
`IsArborescence G r` is equivalent to `(reverseDigraph G).IsInArborescence r`. -/
theorem isArborescence_iff_reverse_isInArborescence [Finite V] {G : Digraph V} {r : V} :
    IsArborescence G r ↔ (reverseDigraph G).IsInArborescence r := by
  constructor
  · intro hG
    have hreach : ∀ v, Relation.ReflTransGen (reverseDigraph G).Adj v r := fun v =>
      (Relation.reflTransGen_swap (r := G.Adj)).mpr (hG.reachable_from_root v)
    refine ⟨fun w hw => (hG.root_unique r).mpr rfl w hw, fun v hv => ?_, hreach⟩
    obtain ⟨p, hp, huniq⟩ := hG.unique_dipath v
    have hparent : ∃ u : V, G.Adj u v := hG.exists_parent_of_ne_root hv
    obtain ⟨u, huv⟩ := hparent
    refine ⟨u, huv, fun w hwv => ?_⟩
    obtain ⟨pu, hpu⟩ := hG.isDAG.reflTransGen_iff_exists_dipath.mp (hG.reachable_from_root u)
    obtain ⟨pw, hpw⟩ := hG.isDAG.reflTransGen_iff_exists_dipath.mp (hG.reachable_from_root w)
    have hpu' : G.IsDipath r v (pu ++ [v]) :=
      hG.isDAG.isDipath_append hpu (hG.isDAG.isDipath_pair huv)
    have hpw' : G.IsDipath r v (pw ++ [v]) :=
      hG.isDAG.isDipath_append hpw (hG.isDAG.isDipath_pair hwv)
    have heq : pw ++ [v] = pu ++ [v] := (huniq _ hpw').trans (huniq _ hpu').symm
    have heqp : pw = pu := List.append_inj_left' heq rfl
    have hlast : pw.getLast? = pu.getLast? := congrArg List.getLast? heqp
    rw [hpw.2.2.1, hpu.2.2.1] at hlast
    exact Option.some.inj hlast
  · intro hIn
    obtain ⟨p, hpr, hpEq⟩ := hIn.exists_parentDigraph_eq
    have hAdj : ∀ u v : V, G.Adj u v ↔ v ≠ r ∧ p v = u := by
      intro u v
      change (reverseDigraph G).Adj v u ↔ _
      rw [← hpEq, Digraph.parentDigraph_adj]
    have hIter : ∀ v : V, ∃ n : ℕ, p^[n] v = r := fun v =>
      Digraph.exists_iterate_eq_of_reflTransGen_parentDigraph (hpEq ▸ hIn.reachable v)
    classical
    let dep : V → ℕ := fun v => Nat.find (hIter v)
    have hdep_zero : ∀ v : V, dep v = 0 ↔ v = r := by
      intro v
      constructor
      · intro h0
        have hspec : p^[dep v] v = r := Nat.find_spec (hIter v)
        rw [h0] at hspec
        simpa using hspec
      · intro hv
        subst hv
        exact Nat.eq_zero_of_le_zero (Nat.find_min' (hIter v) rfl)
    have hdep_adj : ∀ u v : V, G.Adj u v → dep u < dep v := by
      intro u v huv
      obtain ⟨hvr, rfl⟩ := (hAdj u v).mp huv
      have hpos : 0 < dep v := Nat.pos_of_ne_zero (fun h0 => hvr ((hdep_zero v).mp h0))
      have hspec : p^[dep v] v = r := Nat.find_spec (hIter v)
      have hprev : p^[dep v - 1] (p v) = r := by
        rw [← Function.iterate_succ_apply]
        have hsucc : (dep v - 1).succ = dep v := by omega
        rw [hsucc]
        exact hspec
      have hle : dep (p v) ≤ dep v - 1 := Nat.find_min' (hIter (p v)) hprev
      omega
    have hDAG : IsDAG G := Relation.acyclic_of_rank hdep_adj
    have hRoot : ∀ v : V, IsRoot G v ↔ v = r := by
      intro v
      constructor
      · intro hv
        by_contra hne
        exact hv (p v) ((hAdj (p v) v).mpr ⟨hne, rfl⟩)
      · intro hv u huv
        exact ((hAdj u v).mp huv).1 hv
    refine ⟨⟨hDAG, hRoot⟩, fun v => ?_⟩
    have hrv : Relation.ReflTransGen G.Adj r v :=
      (Relation.reflTransGen_swap (r := G.Adj)).mp (hIn.reachable v)
    obtain ⟨l, hl⟩ := hDAG.reflTransGen_iff_exists_dipath.mp hrv
    refine ⟨l, hl, fun l' hl' => ?_⟩
    have huniq_aux : ∀ k : ℕ, ∀ w : V, dep w = k → ∀ q₁ q₂ : List V,
        G.IsDipath r w q₁ → G.IsDipath r w q₂ → q₁ = q₂ := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro w hdw q₁ q₂ hq₁ hq₂
        by_cases hwr : w = r
        · have hlen1 : ∀ q : List V, G.IsDipath r r q → q = [r] := by
            intro q hq
            cases q with
            | nil => simp [Digraph.IsDipath] at hq
            | cons a as =>
              simp only [Digraph.IsDipath, List.head?_cons, Option.some.injEq] at hq
              rcases hq with ⟨hnd, har, hlst, -⟩
              subst har
              cases as with
              | nil => rfl
              | cons b bs =>
                have hr_mem : a ∈ b :: bs := by
                  rw [List.getLast?_cons_cons] at hlst
                  exact List.mem_of_getLast? hlst
                exact absurd hr_mem (List.nodup_cons.mp hnd).1
          rw [hwr] at hq₁ hq₂
          rw [hlen1 q₁ hq₁, hlen1 q₂ hq₂]
        · have hsplit : ∀ q : List V, G.IsDipath r w q →
              ∃ q₀ : List V, q = q₀ ++ [w] ∧ G.IsDipath r (p w) q₀ := by
            intro q hq
            have hqne : q ≠ [] := fun h => by simp [Digraph.IsDipath, h] at hq
            have hdrop := List.dropLast_append_getLast hqne
            have hlastw : q.getLast hqne = w := by
              have := hq.2.2.1
              rw [List.getLast?_eq_some_getLast hqne, Option.some.injEq] at this
              exact this
            rw [hlastw] at hdrop
            refine ⟨q.dropLast, hdrop.symm, ?_⟩
            have hq0ne : q.dropLast ≠ [] := by
              intro h0
              rw [h0, List.nil_append] at hdrop
              have hhd := hq.2.1
              rw [← hdrop] at hhd
              simp only [List.head?_cons, Option.some.injEq] at hhd
              exact hwr hhd
            have hch := hq.2.2.2
            rw [← hdrop, List.isChain_append] at hch
            have hlast_adj : G.Adj (q.dropLast.getLast hq0ne) w := by
              refine hch.2.2 _ ?_ w (by simp)
              rw [List.getLast?_eq_some_getLast hq0ne]
              rfl
            have hpw : q.dropLast.getLast hq0ne = p w := ((hAdj _ w).mp hlast_adj).2.symm
            refine ⟨hDAG.nodup_of_isChain hch.1, ?_, ?_, hch.1⟩
            · have hhd := hq.2.1
              rw [← hdrop, List.head?_append_of_ne_nil _ hq0ne] at hhd
              exact hhd
            · rw [List.getLast?_eq_some_getLast hq0ne, hpw]
          obtain ⟨q₁', rfl, hq₁'⟩ := hsplit q₁ hq₁
          obtain ⟨q₂', rfl, hq₂'⟩ := hsplit q₂ hq₂
          have hlt : dep (p w) < k := hdw ▸ hdep_adj (p w) w ((hAdj (p w) w).mpr ⟨hwr, rfl⟩)
          rw [ih (dep (p w)) hlt (p w) rfl q₁' q₂' hq₁' hq₂']
    exact huniq_aux (dep v) v rfl l' l hl' hl

/-- Every non-root vertex of an arborescence has a unique parent. -/
theorem IsArborescence.existsUnique_parent [Finite V] {G : Digraph V} {r : V}
    (hG : IsArborescence G r) {v : V} (hv : v ≠ r) : ∃! u : V, G.Adj u v :=
  (isArborescence_iff_reverse_isInArborescence.mp hG).existsUnique_adj v hv

/-- In an arborescence, every non-root vertex has in-degree `1`. -/
theorem IsArborescence.inDegree_eq_one_of_ne [Fintype V] {G : Digraph V} {r : V}
    (hG : IsArborescence G r) {v : V} (hv : v ≠ r) : inDegree G v = 1 := by
  obtain ⟨u, huv, huniq⟩ := hG.existsUnique_parent hv
  have hEq : parents G v = {u} := by
    ext x
    simp only [mem_parents, Finset.mem_singleton]
    exact ⟨huniq x, fun h => h ▸ huv⟩
  rw [inDegree_eq_card_parents, hEq, Finset.card_singleton]

/-- In a finite rooted DAG, picking one parent `p v` for each `v ≠ r` (`G.Adj (p v) v`) produces a
spanning arborescence `T ≤ G` rooted at `r`. -/
theorem IsRootedDAG.arborescence_of_parent_fn [Finite V] {G : Digraph V} {r : V}
    (hG : IsRootedDAG G r) (p : V → V) (hp : ∀ v : V, v ≠ r → G.Adj (p v) v) :
    let T : Digraph V := reverseDigraph (Digraph.parentDigraph r p)
    T ≤ G ∧ IsArborescence T r := by
  let _ := Fintype.ofFinite V
  intro T
  have hle : T ≤ G := fun u v huv => by
    obtain ⟨hvr, rfl⟩ := huv
    exact hp v hvr
  obtain ⟨f, -, hf⟩ := hG.isDAG.exists_rank_fintype
  have hiter : ∀ v : V, ∃ n : ℕ, p^[n] v = r := by
    have haux : ∀ k : ℕ, ∀ v : V, f v = k → ∃ n : ℕ, p^[n] v = r := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro v hfv
        by_cases hvr : v = r
        · exact ⟨0, hvr⟩
        · have hlt : f (p v) < k := hfv ▸ hf (p v) v (hp v hvr)
          obtain ⟨n, hn⟩ := ih (f (p v)) hlt (p v) rfl
          exact ⟨n + 1, by simpa [Function.iterate_succ_apply] using hn⟩
    intro v
    exact haux (f v) v rfl
  refine ⟨hle, isArborescence_iff_reverse_isInArborescence.mpr ?_⟩
  rw [reverseDigraph_reverse]
  exact Digraph.isInArborescence_parentDigraph_iff.mpr hiter

/-- Every finite rooted DAG has a spanning arborescence whose edges are covering pairs (hence
constructible purely from `pathQuery`). -/
theorem IsRootedDAG.exists_spanning_arborescence [Finite V] {G : Digraph V} {r : V}
    (hG : IsRootedDAG G r) : ∃ T : Digraph V, T ≤ G ∧ IsArborescence T r := by
  classical
  let p : V → V := fun v => if hv : v = r then r else (hG.exists_cover_of_ne_root hv).choose
  refine ⟨reverseDigraph (Digraph.parentDigraph r p), hG.arborescence_of_parent_fn p fun v hv => ?_⟩
  simp only [p, dite_eq_right hv]
  exact hG.isDAG.adj_of_isCover (hG.exists_cover_of_ne_root hv).choose_spec

/-- Every arborescence is a multitree (at most one dipath between any two vertices). -/
theorem IsArborescence.isMultitree [Finite V] {G : Digraph V} {r : V}
    (hG : IsArborescence G r) : IsMultitree G := by
  refine ⟨hG.isDAG, fun u v p q hp hq => ?_⟩
  obtain ⟨pr, hpr⟩ := hG.isDAG.reflTransGen_iff_exists_dipath.mp (hG.reachable_from_root u)
  have hp' : G.IsDipath r v (pr ++ p.tail) := hG.isDAG.isDipath_append hpr hp
  have hq' : G.IsDipath r v (pr ++ q.tail) := hG.isDAG.isDipath_append hpr hq
  have heq : pr ++ p.tail = pr ++ q.tail :=
    (hG.unique_dipath v).unique hp' hq'
  have htail : p.tail = q.tail := List.append_cancel_left heq
  cases p with
  | nil => simp [Digraph.IsDipath] at hp
  | cons a as =>
    cases q with
    | nil => simp [Digraph.IsDipath] at hq
    | cons b bs =>
      simp only [Digraph.IsDipath, List.head?_cons, Option.some.injEq] at hp hq
      simp only [List.tail_cons] at htail
      rw [hp.2.1, hq.2.1, htail]

/-- Every multitree has no transitive edges. -/
theorem IsMultitree.noTransitive {G : Digraph V} (hG : IsMultitree G) :
    HasNoTransitiveEdge G := by
  rintro u v ⟨huv, p, hp, hlen⟩
  have heq : p = [u, v] := hG.atMostOne_dipath u v p [u, v] hp (hG.isDAG.isDipath_pair huv)
  rw [heq] at hlen
  simp at hlen

/-- Every arborescence has no transitive edges. -/
theorem IsArborescence.noTransitive [Finite V] {G : Digraph V} {r : V}
    (hG : IsArborescence G r) : HasNoTransitiveEdge G :=
  hG.isMultitree.noTransitive

/-- Every arborescence has at most `1` directed path from `r` to each vertex. -/
theorem IsArborescence.hasBoundedPathsFromRoot_one {G : Digraph V} {r : V}
    (hG : IsArborescence G r) : HasBoundedPathsFromRoot G r 1 := by
  intro v
  obtain ⟨p, -, huniq⟩ := hG.unique_dipath v
  refine ⟨{p}, by simp, fun q hq => by simp [huniq q hq]⟩

/-- In an arborescence, the ancestors of any vertex `v` are totally ordered by reachability. -/
theorem IsArborescence.ancestors_total [Finite V] {G : Digraph V} {r : V}
    (hG : IsArborescence G r) {v a b : V}
    (ha : Relation.ReflTransGen G.Adj a v) (hb : Relation.ReflTransGen G.Adj b v) :
    Relation.ReflTransGen G.Adj a b ∨ Relation.ReflTransGen G.Adj b a := by
  obtain ⟨p1, hp1⟩ := hG.isDAG.reflTransGen_iff_exists_dipath.mp (hG.reachable_from_root a)
  obtain ⟨p2, hp2⟩ := hG.isDAG.reflTransGen_iff_exists_dipath.mp ha
  obtain ⟨q1, hq1⟩ := hG.isDAG.reflTransGen_iff_exists_dipath.mp (hG.reachable_from_root b)
  obtain ⟨q2, hq2⟩ := hG.isDAG.reflTransGen_iff_exists_dipath.mp hb
  have h1 := hG.isDAG.isDipath_append hp1 hp2
  have h2 := hG.isDAG.isDipath_append hq1 hq2
  have heq : p1 ++ p2.tail = q1 ++ q2.tail := (hG.unique_dipath v).unique h1 h2
  have ha_mem : a ∈ p1 ++ p2.tail := List.mem_append_left _ (List.mem_of_getLast? hp1.2.2.1)
  have hb_mem : b ∈ p1 ++ p2.tail := heq ▸ List.mem_append_left _ (List.mem_of_getLast? hq1.2.2.1)
  have hchain_total : ∀ {l : List V}, l.IsChain G.Adj → ∀ x ∈ l, ∀ y ∈ l,
      Relation.ReflTransGen G.Adj x y ∨ Relation.ReflTransGen G.Adj y x := by
    intro l
    induction l with
    | nil => intro _ _ hx; simp at hx
    | cons c cs ih =>
      intro hch x hx y hy
      have hreach_from_head : ∀ {z : V}, z ∈ c :: cs → Relation.ReflTransGen G.Adj c z := by
        intro z hz
        cases cs with
        | nil =>
          simp only [List.mem_singleton] at hz
          subst hz
          exact .refl
        | cons d ds =>
          have hlst := List.getLast?_eq_some_getLast (List.cons_ne_nil c (d :: ds))
          exact (mem_isDipath_reach ⟨hG.isDAG.nodup_of_isChain hch, rfl, hlst, hch⟩ hz).1
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact Or.inl (hreach_from_head hy)
      · rcases List.mem_cons.mp hy with rfl | hy'
        · exact Or.inr (hreach_from_head hx)
        · exact ih hch.tail x hx' y hy'
  exact hchain_total h1.2.2.2 a ha_mem b hb_mem

/-- In an arborescence, distinct children of `u` have disjoint descendant sets. -/
theorem IsArborescence.disjoint_descendants_children [Fintype V] {G : Digraph V} {r : V}
    (hG : IsArborescence G r) {u c₁ c₂ : V}
    (hc₁ : G.Adj u c₁) (hc₂ : G.Adj u c₂) (hne : c₁ ≠ c₂) :
    Disjoint (descendants G c₁) (descendants G c₂) := by
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  have h1 : Relation.ReflTransGen G.Adj c₁ v := mem_descendants.mp hv₁
  have h2 : Relation.ReflTransGen G.Adj c₂ v := mem_descendants.mp hv₂
  rcases hG.ancestors_total h1 h2 with h12 | h21
  · have htr : Relation.TransGen G.Adj c₁ c₂ :=
      (hG.isDAG.transGen_iff_reflTransGen_ne).mpr ⟨h12, hne⟩
    obtain ⟨w, hcw, hwc₂⟩ := Relation.TransGen.tail'_iff.mp htr
    have hneq_r : c₂ ≠ r := fun hr => (hG.root_unique r).mpr rfl u (hr ▸ hc₂)
    have hwu : w = u := (hG.existsUnique_parent hneq_r).unique hwc₂ hc₂
    subst hwu
    exact hG.isDAG.irrefl w (Relation.TransGen.head'_iff.mpr ⟨c₁, hc₁, hcw⟩)
  · have htr : Relation.TransGen G.Adj c₂ c₁ :=
      (hG.isDAG.transGen_iff_reflTransGen_ne).mpr ⟨h21, hne.symm⟩
    obtain ⟨w, hcw, hwc₁⟩ := Relation.TransGen.tail'_iff.mp htr
    have hneq_r : c₁ ≠ r := fun hr => (hG.root_unique r).mpr rfl u (hr ▸ hc₁)
    have hwu : w = u := (hG.existsUnique_parent hneq_r).unique hwc₁ hc₁
    subst hwu
    exact hG.isDAG.irrefl w (Relation.TransGen.head'_iff.mpr ⟨c₂, hc₂, hcw⟩)

/-- In any DAG, `descendants G u = insert u ((children G u).biUnion (descendants G))`. -/
theorem IsDAG.descendants_eq_insert_biUnion_children [Fintype V] [DecidableEq V]
    {G : Digraph V} (_hG : IsDAG G) (u : V) :
    descendants G u = insert u ((children G u).biUnion (descendants G)) := by
  ext v
  simp only [mem_descendants, Finset.mem_insert, Finset.mem_biUnion, mem_children]
  constructor
  · intro h
    rcases Relation.ReflTransGen.cases_head h with rfl | ⟨c, huc, hcv⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨c, huc, hcv⟩
  · rintro (rfl | ⟨c, huc, hcv⟩)
    · exact .refl
    · exact .head huc hcv

/-- Every two vertices in an arborescence have a unique least common ancestor. -/
theorem IsArborescence.exists_lca [Finite V] {G : Digraph V} {r : V}
    (hG : IsArborescence G r) (s t : V) :
    ∃ v : V, Relation.ReflTransGen G.Adj v s ∧ Relation.ReflTransGen G.Adj v t ∧
      ∀ w : V, Relation.ReflTransGen G.Adj w s → Relation.ReflTransGen G.Adj w t →
        Relation.ReflTransGen G.Adj w v := by
  let _ := Fintype.ofFinite V
  classical
  let CA : Finset V := ancestors G s ∩ ancestors G t
  have hne : CA.Nonempty := ⟨r, Finset.mem_inter.mpr
    ⟨mem_ancestors.mpr (hG.reachable_from_root s), mem_ancestors.mpr (hG.reachable_from_root t)⟩⟩
  obtain ⟨v, hvCA, hmax⟩ := hG.isDAG.exists_maximal_in_finset hne
  have hvs : Relation.ReflTransGen G.Adj v s := mem_ancestors.mp (Finset.mem_inter.mp hvCA).1
  have hvt : Relation.ReflTransGen G.Adj v t := mem_ancestors.mp (Finset.mem_inter.mp hvCA).2
  refine ⟨v, hvs, hvt, fun w hws hwt => ?_⟩
  rcases hG.ancestors_total hws hvs with hwv | hvw
  · exact hwv
  · by_cases hEq : w = v
    · exact hEq ▸ .refl
    · exact absurd hvw (hmax w (Finset.mem_inter.mpr ⟨mem_ancestors.mpr hws,
        mem_ancestors.mpr hwt⟩) hEq)

end Arborescence

/-! ## Induced Subgraphs, Multitrees, and Separator Splits -/

section MultitreesAndSplits

variable {V : Type*}

/-- Reachability inside `inducedDigraph G (descendants G w)` equals reachability in `G`. -/
theorem induced_descendants_reflTransGen_iff [Fintype V] {G : Digraph V} {w : V}
    (x y : descendants G w) :
    Relation.ReflTransGen (inducedDigraph G (descendants G w)).Adj x y ↔
      Relation.ReflTransGen G.Adj x.1 y.1 := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ hbc ih => exact ih.tail hbc
  · intro h
    have haux : ∀ {a b : V}, Relation.ReflTransGen G.Adj a b →
        ∀ (ha : a ∈ descendants G w) (hb : b ∈ descendants G w),
          Relation.ReflTransGen (inducedDigraph G (descendants G w)).Adj ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro a b hab
      induction hab with
      | refl => intro ha hb; exact .refl
      | @tail b c hab hbc ih =>
        intro ha hc
        have hb : b ∈ descendants G w :=
          mem_descendants.mpr ((mem_descendants.mp ha).trans hab)
        exact (ih ha hb).tail hbc
    exact haux h x.2 y.2

/-- Path queries on `inducedDigraph G (descendants G w)` agree with `pathQuery G`. -/
theorem split_descendants_pathQuery_eq [Fintype V] {G : Digraph V} {w : V}
    (x y : descendants G w) :
    pathQuery (inducedDigraph G (descendants G w)) x y = pathQuery G x.1 y.1 :=
  pathQuery_eq_iff.mpr (induced_descendants_reflTransGen_iff x y)

/-- Reachability inside `inducedDigraph G (univ \ descendants G w)` equals reachability in `G`. -/
theorem induced_compl_descendants_reflTransGen_iff [Fintype V] [DecidableEq V]
    {G : Digraph V} {w : V}
    (x y : (Finset.univ \ descendants G w : Finset V)) :
    Relation.ReflTransGen (inducedDigraph G (Finset.univ \ descendants G w)).Adj x y ↔
      Relation.ReflTransGen G.Adj x.1 y.1 := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ hbc ih => exact ih.tail hbc
  · intro h
    have haux : ∀ {a b : V}, Relation.ReflTransGen G.Adj a b →
        ∀ (ha : a ∈ Finset.univ \ descendants G w) (hb : b ∈ Finset.univ \ descendants G w),
          Relation.ReflTransGen (inducedDigraph G (Finset.univ \ descendants G w)).Adj
            ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro a b hab
      induction hab with
      | refl => intro ha hb; exact .refl
      | @tail b c hab hbc ih =>
        intro ha hc
        have hnot : b ∉ descendants G w := fun hbw =>
          (Finset.mem_sdiff.mp hc).2 (mem_descendants.mpr ((mem_descendants.mp hbw).tail hbc))
        have hb : b ∈ Finset.univ \ descendants G w :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hnot⟩
        exact (ih ha hb).tail hbc
    exact haux h x.2 y.2

/-- Path queries on `inducedDigraph G (univ \ descendants G w)` agree with `pathQuery G`. -/
theorem split_compl_pathQuery_eq [Fintype V] [DecidableEq V] {G : Digraph V} {w : V}
    (x y : (Finset.univ \ descendants G w : Finset V)) :
    pathQuery (inducedDigraph G (Finset.univ \ descendants G w)) x y = pathQuery G x.1 y.1 :=
  pathQuery_eq_iff.mpr (induced_compl_descendants_reflTransGen_iff x y)

/-- In any finite DAG, `inducedDigraph G (descendants G w)` is a rooted DAG with root `w`. -/
theorem split_descendants_isRootedDAG [Fintype V] {G : Digraph V} (hG : IsDAG G) (w : V) :
    IsRootedDAG (inducedDigraph G (descendants G w)) ⟨w, mem_descendants.mpr .refl⟩ := by
  refine ⟨hG.induced (descendants G w), fun x => ?_⟩
  constructor
  · intro hxroot
    have hreach : Relation.ReflTransGen (inducedDigraph G (descendants G w)).Adj
        ⟨w, mem_descendants.mpr .refl⟩ x :=
      (induced_descendants_reflTransGen_iff _ _).mpr (mem_descendants.mp x.2)
    rcases Relation.ReflTransGen.cases_tail hreach with hEq | ⟨y, -, hyx⟩
    · exact hEq
    · exact absurd hyx (hxroot y)
  · intro hx y hyx
    subst hx
    have hwy : Relation.ReflTransGen G.Adj w y.1 := mem_descendants.mp y.2
    exact hG.irrefl w (Relation.TransGen.tail'_iff.mpr ⟨y.1, hwy, hyx⟩)

/-- In a finite rooted DAG with root `r`, for any `w ≠ r`, `inducedDigraph G (univ \ D(w))` is a
rooted DAG with root `r`. -/
theorem split_compl_isRootedDAG [Fintype V] [DecidableEq V] {G : Digraph V} {r w : V}
    (hG : IsRootedDAG G r) (hw : w ≠ r) :
    have hr : r ∈ Finset.univ \ descendants G w :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, fun h =>
        hw (hG.isDAG.antisymm_reflTransGen (mem_descendants.mp h) (hG.reachable_from_root w))⟩
    IsRootedDAG (inducedDigraph G (Finset.univ \ descendants G w)) ⟨r, hr⟩ := by
  intro hr
  refine ⟨hG.isDAG.induced _, fun x => ?_⟩
  constructor
  · intro hxroot
    have hreach : Relation.ReflTransGen (inducedDigraph G (Finset.univ \ descendants G w)).Adj
        ⟨r, hr⟩ x :=
      (induced_compl_descendants_reflTransGen_iff _ _).mpr (hG.reachable_from_root x.1)
    rcases Relation.ReflTransGen.cases_tail hreach with hEq | ⟨y, -, hyx⟩
    · exact hEq
    · exact absurd hyx (hxroot y)
  · intro hx y hyx
    subst hx
    exact (hG.root_unique r).mpr rfl y.1 hyx

/-- Maximum degree is preserved by passing to any induced subgraph. -/
theorem MaxDegreeLe.induced [Fintype V] {G : Digraph V} {d : ℕ}
    (hdeg : MaxDegreeLe G d) (S : Finset V) :
    MaxDegreeLe (inducedDigraph G S) d := by
  intro v
  classical
  have hin : inDegree (inducedDigraph G S) v ≤ inDegree G v.1 := by
    refine Finset.card_le_card_of_injOn Subtype.val (fun u hu => ?_)
      (fun _ _ _ _ h => Subtype.ext h)
    have hmem : (inducedDigraph G S).Adj u v := mem_parents.mp (Finset.mem_coe.mp hu)
    exact Finset.mem_coe.mpr (mem_parents.mpr hmem)
  have hout : outDegree (inducedDigraph G S) v ≤ outDegree G v.1 := by
    refine Finset.card_le_card_of_injOn Subtype.val (fun u hu => ?_)
      (fun _ _ _ _ h => Subtype.ext h)
    have hmem : (inducedDigraph G S).Adj v u := mem_children.mp (Finset.mem_coe.mp hu)
    exact Finset.mem_coe.mpr (mem_children.mpr hmem)
  exact (Nat.add_le_add hin hout).trans (hdeg v.1)

/-- Bounded paths from the root are preserved in `inducedDigraph G (descendants G w)`. -/
theorem split_descendants_hasBoundedPaths [Fintype V] {G : Digraph V} {r w : V} {c : ℕ}
    (hG : IsRootedDAG G r) (hbd : HasBoundedPathsFromRoot G r c) :
    HasBoundedPathsFromRoot (inducedDigraph G (descendants G w))
      ⟨w, mem_descendants.mpr .refl⟩ c := by
  classical
  obtain ⟨pw, hpw⟩ := hG.isDAG.reflTransGen_iff_exists_dipath.mp (hG.reachable_from_root w)
  intro v
  obtain ⟨P, hPcard, hPmem⟩ := hbd v.1
  let lift : List (descendants G w) → List V := fun q => pw ++ (q.map Subtype.val).tail
  have hlift_inj : ∀ q₁ q₂ : List (descendants G w),
      (inducedDigraph G (descendants G w)).IsDipath ⟨w, mem_descendants.mpr .refl⟩ v q₁ →
      (inducedDigraph G (descendants G w)).IsDipath ⟨w, mem_descendants.mpr .refl⟩ v q₂ →
      lift q₁ = lift q₂ → q₁ = q₂ := by
    intro q₁ q₂ hq₁ hq₂ hEq
    have htail : (q₁.map Subtype.val).tail = (q₂.map Subtype.val).tail :=
      List.append_cancel_left hEq
    cases q₁ with
    | nil => simp [Digraph.IsDipath] at hq₁
    | cons a as =>
      cases q₂ with
      | nil => simp [Digraph.IsDipath] at hq₂
      | cons b bs =>
        simp only [Digraph.IsDipath, List.head?_cons, Option.some.injEq] at hq₁ hq₂
        simp only [List.map_cons, List.tail_cons] at htail
        have hts : as = bs := List.map_injective_iff.mpr Subtype.val_injective htail
        rw [hq₁.2.1, hq₂.2.1, hts]
  let good : Finset (List V) := P.filter fun p =>
    ∃ q : List (descendants G w),
      (inducedDigraph G (descendants G w)).IsDipath ⟨w, mem_descendants.mpr .refl⟩ v q ∧
        lift q = p
  refine ⟨good.attach.image (fun x => (Finset.mem_filter.mp x.2).2.choose), ?_, ?_⟩
  · calc (good.attach.image _).card
        ≤ good.attach.card := Finset.card_image_le
      _ = good.card := Finset.card_attach
      _ ≤ P.card := Finset.card_filter_le _ _
      _ ≤ c := hPcard
  · intro q hq
    have hmap : G.IsDipath w v.1 (q.map Subtype.val) := isDipath_induced_map hq
    have happ : G.IsDipath r v.1 (lift q) := hG.isDAG.isDipath_append hpw hmap
    have hmem : lift q ∈ good := Finset.mem_filter.mpr ⟨hPmem _ happ, q, hq, rfl⟩
    refine Finset.mem_image.mpr ⟨⟨lift q, hmem⟩, Finset.mem_attach _ _, ?_⟩
    have hspec := (Finset.mem_filter.mp hmem).2.choose_spec
    exact hlift_inj _ q hspec.1 hq hspec.2

/-- Bounded paths from the root are preserved in `inducedDigraph G (univ \ descendants G w)`. -/
theorem split_compl_hasBoundedPaths [Fintype V] [DecidableEq V] {G : Digraph V} {r w : V} {c : ℕ}
    (hG : IsRootedDAG G r) (hw : w ≠ r) (hbd : HasBoundedPathsFromRoot G r c) :
    have hr : r ∈ Finset.univ \ descendants G w :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, fun h =>
        hw (hG.isDAG.antisymm_reflTransGen (mem_descendants.mp h) (hG.reachable_from_root w))⟩
    HasBoundedPathsFromRoot (inducedDigraph G (Finset.univ \ descendants G w)) ⟨r, hr⟩ c := by
  intro hr v
  classical
  obtain ⟨P, hPcard, hPmem⟩ := hbd v.1
  let good : Finset (List V) := P.filter fun p =>
    ∃ q : List (Finset.univ \ descendants G w : Finset V),
      q.map Subtype.val = p
  refine ⟨good.attach.image (fun x => (Finset.mem_filter.mp x.2).2.choose), ?_, ?_⟩
  · calc (good.attach.image _).card
        ≤ good.attach.card := Finset.card_image_le
      _ = good.card := Finset.card_attach
      _ ≤ P.card := Finset.card_filter_le _ _
      _ ≤ c := hPcard
  · intro q hq
    have hmap : G.IsDipath r v.1 (q.map Subtype.val) := isDipath_induced_map hq
    have hmem : q.map Subtype.val ∈ good := Finset.mem_filter.mpr ⟨hPmem _ hmap, q, rfl⟩
    refine Finset.mem_image.mpr ⟨⟨q.map Subtype.val, hmem⟩, Finset.mem_attach _ _, ?_⟩
    have hspec := (Finset.mem_filter.mp hmem).2.choose_spec
    exact List.map_injective_iff.mpr Subtype.val_injective hspec

/-- Gluing spanning arborescences on `V₁ = D(w)` (root `w`) and `V₂ = V \ D(w)` (root `r`) with
a parent edge `(u, w)` (`u ∈ V₂`, `G.Adj u w`) produces a spanning arborescence of `G` at `r`. -/
theorem glue_arborescence [Fintype V] [DecidableEq V] {G : Digraph V} {r w u : V}
    (hG : IsRootedDAG G r) (hw : w ≠ r) (huw : G.Adj u w)
    (T₁ : Digraph (descendants G w))
    (hT₁_le : T₁ ≤ inducedDigraph G (descendants G w))
    (hT₁ : IsArborescence T₁ ⟨w, mem_descendants.mpr .refl⟩)
    (T₂ : Digraph (Finset.univ \ descendants G w : Finset V))
    (hT₂_le : T₂ ≤ inducedDigraph G (Finset.univ \ descendants G w))
    (hT₂ : IsArborescence T₂ ⟨r, Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, fun h =>
      hw (hG.isDAG.antisymm_reflTransGen (mem_descendants.mp h) (hG.reachable_from_root w))⟩⟩) :
    let T : Digraph V := {
      Adj := fun a b =>
        (∃ (ha : a ∈ descendants G w) (hb : b ∈ descendants G w), T₁.Adj ⟨a, ha⟩ ⟨b, hb⟩) ∨
        (∃ (ha : a ∈ Finset.univ \ descendants G w) (hb : b ∈ Finset.univ \ descendants G w),
          T₂.Adj ⟨a, ha⟩ ⟨b, hb⟩) ∨
        (a = u ∧ b = w)
    }
    T ≤ G ∧ IsArborescence T r := by
  intro T
  have hu_not : u ∉ descendants G w := fun h =>
    hG.isDAG.irrefl w (Relation.TransGen.tail'_iff.mpr ⟨u, mem_descendants.mp h, huw⟩)
  have hu2 : u ∈ Finset.univ \ descendants G w := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu_not⟩
  have hle : T ≤ G := by
    rintro a b (⟨ha, hb, h⟩ | ⟨ha, hb, h⟩ | ⟨rfl, rfl⟩)
    · exact hT₁_le h
    · exact hT₂_le h
    · exact huw
  refine ⟨hle, isArborescence_iff_reverse_isInArborescence.mpr ?_⟩
  have hIn₁ := isArborescence_iff_reverse_isInArborescence.mp hT₁
  have hIn₂ := isArborescence_iff_reverse_isInArborescence.mp hT₂
  refine ⟨?_, ?_, ?_⟩
  · intro a har
    exact (hG.root_unique r).mpr rfl a (hle har)
  · intro v hv
    by_cases hv1 : v ∈ descendants G w
    · by_cases hvw : v = w
      · subst hvw
        refine ⟨u, Or.inr (Or.inr ⟨rfl, rfl⟩), fun a ha => ?_⟩
        rcases ha with ⟨ha1, hb1, h1⟩ | ⟨-, hv2, -⟩ | ⟨rfl, -⟩
        · exact absurd h1 (hIn₁.not_adj_root ⟨a, ha1⟩)
        · exact absurd hv1 (Finset.mem_sdiff.mp hv2).2
        · rfl
      · obtain ⟨a, ha, huniq⟩ :=
          hIn₁.existsUnique_adj ⟨v, hv1⟩ (fun h => hvw (congrArg Subtype.val h))
        refine ⟨a.1, Or.inl ⟨a.2, hv1, ha⟩, fun b hb => ?_⟩
        rcases hb with ⟨hb1, hv1', h1⟩ | ⟨-, hv2, -⟩ | ⟨-, hvw'⟩
        · exact congrArg Subtype.val (huniq ⟨b, hb1⟩ h1)
        · exact absurd hv1 (Finset.mem_sdiff.mp hv2).2
        · exact absurd hvw' hvw
    · have hv2 : v ∈ Finset.univ \ descendants G w :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv1⟩
      obtain ⟨a, ha, huniq⟩ := hIn₂.existsUnique_adj ⟨v, hv2⟩ (fun h => hv (congrArg Subtype.val h))
      refine ⟨a.1, Or.inr (Or.inl ⟨a.2, hv2, ha⟩), fun b hb => ?_⟩
      rcases hb with ⟨-, hv1', -⟩ | ⟨hb2, hv2', h2⟩ | ⟨-, rfl⟩
      · exact absurd hv1' hv1
      · exact congrArg Subtype.val (huniq ⟨b, hb2⟩ h2)
      · exact absurd (mem_descendants.mpr .refl) hv1
  · have hlift₂ : ∀ x : (Finset.univ \ descendants G w : Finset V),
        Relation.ReflTransGen (reverseDigraph T).Adj x.1 r := by
      intro x
      have hr := hIn₂.reachable x
      have haux : ∀ {a b : (Finset.univ \ descendants G w : Finset V)},
          Relation.ReflTransGen (reverseDigraph T₂).Adj a b →
          Relation.ReflTransGen (reverseDigraph T).Adj a.1 b.1 := by
        intro a b hab
        induction hab with
        | refl => exact .refl
        | tail _ hbc ih => exact ih.tail (Or.inr (Or.inl ⟨_, _, hbc⟩))
      exact haux hr
    have hlift₁ : ∀ x : descendants G w,
        Relation.ReflTransGen (reverseDigraph T).Adj x.1 w := by
      intro x
      have hr := hIn₁.reachable x
      have haux : ∀ {a b : descendants G w},
          Relation.ReflTransGen (reverseDigraph T₁).Adj a b →
          Relation.ReflTransGen (reverseDigraph T).Adj a.1 b.1 := by
        intro a b hab
        induction hab with
        | refl => exact .refl
        | tail _ hbc ih => exact ih.tail (Or.inl ⟨_, _, hbc⟩)
      exact haux hr
    intro v
    by_cases hv1 : v ∈ descendants G w
    · exact ((hlift₁ ⟨v, hv1⟩).tail (Or.inr (Or.inr ⟨rfl, rfl⟩))).trans (hlift₂ ⟨u, hu2⟩)
    · exact hlift₂ ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv1⟩⟩

/-- Reversing all edges of a multitree yields a multitree. -/
theorem IsMultitree.reverse {G : Digraph V} (hG : IsMultitree G) :
    IsMultitree (reverseDigraph G) := by
  refine ⟨hG.isDAG.reverse, fun u v p q hp hq => ?_⟩
  have hrev := hG.atMostOne_dipath v u p.reverse q.reverse
    (isDipath_reverse.mp hp) (isDipath_reverse.mp hq)
  exact List.reverse_injective hrev

/-- In a multitree, the subgraph induced by `descendants G v` is an arborescence rooted at `v`
(`main.tex:252-254`). -/
theorem IsMultitree.induced_descendants_isArborescence [Fintype V] {G : Digraph V}
    (hG : IsMultitree G) (v : V) :
    IsArborescence (inducedDigraph G (descendants G v)) ⟨v, mem_descendants.mpr .refl⟩ := by
  have hroot := split_descendants_isRootedDAG hG.isDAG v
  refine ⟨hroot, fun x => ?_⟩
  obtain ⟨p, hp⟩ := hroot.isDAG.reflTransGen_iff_exists_dipath.mp (hroot.reachable_from_root x)
  refine ⟨p, hp, fun q hq => ?_⟩
  have hEq : q.map Subtype.val = p.map Subtype.val :=
    hG.atMostOne_dipath v x.1 _ _ (isDipath_induced_map hq) (isDipath_induced_map hp)
  exact List.map_injective_iff.mpr Subtype.val_injective hEq

/-- In an arborescence, the induced subgraph on `descendants G u` is an arborescence rooted at
`u`. -/
theorem IsArborescence.induced_descendants [Fintype V] {G : Digraph V} {r : V}
    (hG : IsArborescence G r) (u : V) :
    IsArborescence (inducedDigraph G (descendants G u)) ⟨u, mem_descendants.mpr .refl⟩ :=
  hG.isMultitree.induced_descendants_isArborescence u

/-- Passing from an arborescence of height `≤ h + 1` to the subtree of a child of `r` drops the
height bound to `≤ h`. -/
theorem IsArborescence.heightLe_child_subtree [Fintype V] {G : Digraph V} {r c : V} {h : ℕ}
    (hG : IsArborescence G r) (hrc : G.Adj r c) (hh : HeightLe G (h + 1)) :
    HeightLe (inducedDigraph G (descendants G c)) h := by
  intro x y p hp
  have hpG : G.IsDipath x.1 y.1 (p.map Subtype.val) := isDipath_induced_map hp
  obtain ⟨pr, hpr⟩ := hG.isDAG.reflTransGen_iff_exists_dipath.mp (mem_descendants.mp x.2)
  have hfull : G.IsDipath r y.1 (r :: (pr ++ (p.map Subtype.val).tail)) :=
    hG.isDAG.isDipath_cons hrc (hG.isDAG.isDipath_append hpr hpG)
  have hlen := hh r y.1 _ hfull
  have hpr_pos : 1 ≤ pr.length := by
    cases pr with
    | nil => simp [Digraph.IsDipath] at hpr
    | cons _ _ => simp
  have hp_pos : 1 ≤ p.length := by
    cases p with
    | nil => simp [Digraph.IsDipath] at hp
    | cons _ _ => simp
  simp only [List.length_cons, List.length_append, List.length_tail, List.length_map] at hlen
  omega

/-- Removing `descendants G r` from an upward-closed set `R` of a DAG preserves all remaining
roots. -/
theorem induced_compl_roots_iff {G : Digraph V}
    {R : Finset V} (hclosed : ∀ x ∈ R, ∀ u : V, G.Adj u x → u ∈ R)
    (x : R) :
    IsRoot (inducedDigraph G R) x ↔ IsRoot G x.1 := by
  constructor
  · intro hx u hux
    exact hx ⟨u, hclosed x.1 x.2 u hux⟩ hux
  · intro hx u hux
    exact hx u.1 hux

/-- The complement of `descendants G r` in an upward-closed set `R` stays upward-closed. -/
theorem upward_closed_sdiff_descendants [Fintype V] [DecidableEq V] {G : Digraph V}
    {R : Finset V} (hclosed : ∀ x ∈ R, ∀ u : V, G.Adj u x → u ∈ R) (r : V) :
    ∀ x ∈ R \ descendants G r, ∀ u : V, G.Adj u x → u ∈ R \ descendants G r := by
  intro x hx u hux
  rcases Finset.mem_sdiff.mp hx with ⟨hxR, hxD⟩
  refine Finset.mem_sdiff.mpr ⟨hclosed x hxR u hux, fun huD => hxD ?_⟩
  exact mem_descendants.mpr ((mem_descendants.mp huD).tail hux)

end MultitreesAndSplits

/-! ## Almost-Trees -/

section AlmostTrees

variable {V : Type*}

/-- Every almost-tree rooted at `r` is a rooted DAG with unique root `r`. -/
theorem IsAlmostTree.isRootedDAG [Finite V] {G : Digraph V} {r : V}
    (hG : IsAlmostTree G r) : IsRootedDAG G r := by
  obtain ⟨T, s, t, hT, -, heq⟩ := hG.exists_decomp
  refine ⟨hG.isDAG, fun v => ?_⟩
  constructor
  · intro hv
    exact (hT.root_unique v).mp fun u huv => hv u (heq ▸ Or.inl huv)
  · intro hvr u huv
    subst hvr
    rw [heq] at huv
    rcases huv with hT_ur | ⟨rfl, rfl⟩
    · exact (hT.root_unique v).mpr rfl u hT_ur
    · have hle : T ≤ G := fun _ _ h => heq ▸ Or.inl h
      have hreach : Relation.ReflTransGen G.Adj v u :=
        reflTransGen_mono hle (hT.reachable_from_root u)
      exact hG.isDAG.irrefl v (Relation.TransGen.tail'_iff.mpr ⟨u, hreach, heq ▸ Or.inr ⟨rfl, rfl⟩⟩)

/-- In an almost-tree `G = T ⊔ singleEdge s t`, the cross-edge endpoints `s` and `t` are
incomparable in `T`. -/
theorem IsAlmostTree.crossEdge_incomparable {G T : Digraph V} {r s t : V}
    (hG : IsAlmostTree G r) (hT : IsArborescence T r) (hnot : ¬T.Adj s t)
    (heq : G = T ⊔ singleEdge s t) :
    ¬Relation.ReflTransGen T.Adj s t ∧ ¬Relation.ReflTransGen T.Adj t s := by
  have hle : T ≤ G := fun _ _ h => heq ▸ Or.inl h
  have hstG : G.Adj s t := heq ▸ Or.inr ⟨rfl, rfl⟩
  constructor
  · intro hst
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp hst with heq_ts | htr
    · exact hG.isDAG.not_adj_self s (heq_ts ▸ hstG)
    · obtain ⟨p, hp⟩ := hT.isDAG.reflTransGen_iff_exists_dipath.mp hst
      have hpG : G.IsDipath s t p := isDipath_mono hle hp
      have hlen : 2 < p.length := by
        cases p with
        | nil => simp [Digraph.IsDipath] at hp
        | cons a as =>
          cases as with
          | nil =>
            simp only [Digraph.IsDipath, List.head?_cons, List.getLast?_singleton,
              Option.some.injEq] at hp
            exact absurd (hp.2.1.symm.trans hp.2.2.1) (fun h => hT.isDAG.irrefl s (h ▸ htr))
          | cons b bs =>
            cases bs with
            | nil =>
              simp only [Digraph.IsDipath, List.head?_cons, List.getLast?_cons_cons,
                List.getLast?_singleton, Option.some.injEq, List.isChain_cons_cons] at hp
              rcases hp with ⟨-, rfl, rfl, h1, -⟩
              exact absurd h1 hnot
            | cons _ _ => simp
      exact hG.noTransitive s t ⟨hstG, p, hpG, hlen⟩
  · intro hts
    have htsG : Relation.ReflTransGen G.Adj t s := reflTransGen_mono hle hts
    exact hG.isDAG.irrefl s (Relation.TransGen.head'_iff.mpr ⟨t, hstG, htsG⟩)

/-- Every almost-tree has at most `2` directed paths from `r` to every vertex (`c = 2`,
`main.tex:663, 891`). -/
theorem IsAlmostTree.hasBoundedPathsFromRoot_two [Finite V] {G : Digraph V} {r : V}
    (hG : IsAlmostTree G r) : HasBoundedPathsFromRoot G r 2 := by
  classical
  obtain ⟨T, s, t, hT, -, heq⟩ := hG.exists_decomp
  intro v
  obtain ⟨p0, -, huniq0⟩ := hT.unique_dipath v
  obtain ⟨ps, -, huniqs⟩ := hT.unique_dipath s
  by_cases htv : Relation.ReflTransGen T.Adj t v
  · obtain ⟨ptv, hptv⟩ := hT.isDAG.reflTransGen_iff_exists_dipath.mp htv
    let p1 : List V := ps ++ ptv
    refine ⟨{p0, p1}, Finset.card_le_two, fun p hp => ?_⟩
    by_cases hTch : p.IsChain T.Adj
    · have hpT : T.IsDipath r v p := ⟨hp.1, hp.2.1, hp.2.2.1, hTch⟩
      simp [huniq0 p hpT]
    · have hsplit : ∀ {l : List V}, l.IsChain G.Adj → ¬l.IsChain T.Adj →
          ∃ a b : List V, l = a ++ b ∧ a ≠ [] ∧ b ≠ [] ∧ a.getLast? = some s ∧
            b.head? = some t ∧ a.IsChain T.Adj ∧ b.IsChain T.Adj := by
        intro l
        induction l with
        | nil => intro _ h; exact absurd List.isChain_nil h
        | cons x xs ih =>
          intro hGch hnotT
          cases xs with
          | nil => exact absurd (List.isChain_singleton x) hnotT
          | cons y ys =>
            rw [List.isChain_cons_cons] at hGch hnotT
            by_cases hxyT : T.Adj x y
            · have hnotTail : ¬(y :: ys).IsChain T.Adj := fun h => hnotT ⟨hxyT, h⟩
              obtain ⟨a, b, hab, hane, hbne, halst, hbhd, haT, hbT⟩ := ih hGch.2 hnotTail
              refine ⟨x :: a, b, by rw [hab]; rfl, List.cons_ne_nil x a, hbne, ?_, hbhd, ?_, hbT⟩
              · cases a with
                | nil => exact absurd rfl hane
                | cons a0 as => simpa [List.getLast?_cons_cons] using halst
              · cases a with
                | nil => exact absurd rfl hane
                | cons a0 as =>
                  have ha0 : a0 = y := by
                    have := congrArg List.head? hab
                    simp at this
                    exact this.symm
                  subst ha0
                  exact List.isChain_cons_cons.mpr ⟨hxyT, haT⟩
            · have hstxy : x = s ∧ y = t := by
                have h := hGch.1
                rw [heq] at h
                exact h.resolve_left hxyT
              rcases hstxy with ⟨hxs, hyt⟩
              have htailT : (y :: ys).IsChain T.Adj := by
                by_contra hbad
                obtain ⟨a', b', hab', -, -, ha'lst, -, -, -⟩ := ih hGch.2 hbad
                have hs_mem : s ∈ y :: ys := by
                  rw [hab']
                  exact List.mem_append_left _ (List.mem_of_getLast? ha'lst)
                have hts : Relation.ReflTransGen G.Adj y s := by
                  have hlst := List.getLast?_eq_some_getLast (List.cons_ne_nil y ys)
                  exact (mem_isDipath_reach ⟨hG.isDAG.nodup_of_isChain hGch.2, rfl, hlst,
                    hGch.2⟩ hs_mem).1
                exact hG.isDAG.irrefl s (Relation.TransGen.head'_iff.mpr ⟨y, hxs ▸ hGch.1, hts⟩)
              exact ⟨[x], y :: ys, rfl, List.cons_ne_nil _ _, List.cons_ne_nil _ _, by simp [hxs],
                by simp [hyt], List.isChain_singleton x, htailT⟩
      obtain ⟨a, b, rfl, hane, hbne, halst, hbhd, haT, hbT⟩ := hsplit hp.2.2.2 hTch
      have haDip : T.IsDipath r s a := by
        refine ⟨hT.isDAG.nodup_of_isChain haT, ?_, halst, haT⟩
        have hhd := hp.2.1
        rw [List.head?_append_of_ne_nil _ hane] at hhd
        exact hhd
      have hbDip : T.IsDipath t v b := by
        refine ⟨hT.isDAG.nodup_of_isChain hbT, hbhd, ?_, hbT⟩
        have hlst := hp.2.2.1
        rw [List.getLast?_append_of_ne_nil _ hbne] at hlst
        exact hlst
      have haEq : a = ps := huniqs a haDip
      have hbEq : b = ptv := hT.isMultitree.atMostOne_dipath t v b ptv hbDip hptv
      simp [p1, haEq, hbEq]
  · refine ⟨{p0}, by simp, fun p hp => ?_⟩
    have hTch : p.IsChain T.Adj := by
      by_contra hnotT
      have hreach_tv : Relation.ReflTransGen T.Adj t v := by
        have hex : ∀ {l : List V}, l.IsChain G.Adj → ¬l.IsChain T.Adj → l.getLast? = some v →
            Relation.ReflTransGen T.Adj t v := by
          intro l
          induction l with
          | nil => intro _ h _; exact absurd List.isChain_nil h
          | cons x xs ih =>
            intro hGch hnotT' hlst
            cases xs with
            | nil => exact absurd (List.isChain_singleton x) hnotT'
            | cons y ys =>
              rw [List.isChain_cons_cons] at hGch hnotT'
              rw [List.getLast?_cons_cons] at hlst
              by_cases htail : (y :: ys).IsChain T.Adj
              · have hnotxy : ¬T.Adj x y := fun h => hnotT' ⟨h, htail⟩
                have hstxy : x = s ∧ y = t := by
                  have h := hGch.1
                  rw [heq] at h
                  exact h.resolve_left hnotxy
                rcases hstxy with ⟨rfl, rfl⟩
                exact reflTransGen_of_isDipath
                  ⟨hT.isDAG.nodup_of_isChain htail, rfl, hlst, htail⟩
              · exact ih hGch.2 htail hlst
        exact hex hp.2.2.2 hnotT hp.2.2.1
      exact htv hreach_tv
    simp [huniq0 p ⟨hp.1, hp.2.1, hp.2.2.1, hTch⟩]

/-- For any spanning arborescence `T' ≤ G` of an almost-tree `G` rooted at `r`, there is a unique
cross-edge `(s', t')` such that `G = T' ⊔ singleEdge s' t'`, with `s', t'` incomparable in `T'`. -/
theorem IsAlmostTree.unique_crossEdge_of_arborescence [Finite V] {G T' : Digraph V} {r : V}
    (hG : IsAlmostTree G r) (hT'_le : T' ≤ G) (hT' : IsArborescence T' r) :
    ∃! e : V × V, ¬T'.Adj e.1 e.2 ∧ G = T' ⊔ singleEdge e.1 e.2 ∧
      ¬Relation.ReflTransGen T'.Adj e.1 e.2 ∧ ¬Relation.ReflTransGen T'.Adj e.2 e.1 := by
  obtain ⟨T, s, t, hT, hnotT, heq⟩ := hG.exists_decomp
  have htr : t ≠ r := fun h => by
    have hst : G.Adj s r := heq ▸ h ▸ Or.inr ⟨rfl, rfl⟩
    exact (hG.isRootedDAG.root_unique r).mpr rfl s hst
  obtain ⟨pt, hpt, hpt_uniq⟩ := hT.existsUnique_parent htr
  have hpt_ne_s : pt ≠ s := fun h => hnotT (h ▸ hpt)
  have hsame_other : ∀ v : V, v ≠ t → ∀ u : V, T'.Adj u v ↔ T.Adj u v := by
    intro v hvt u
    by_cases hvr : v = r
    · exact ⟨fun h => absurd (hvr ▸ h) ((hT'.root_unique r).mpr rfl u),
        fun h => absurd (hvr ▸ h) ((hT.root_unique r).mpr rfl u)⟩
    · constructor
      · intro huv
        have hGuv : G.Adj u v := hT'_le huv
        rw [heq] at hGuv
        exact hGuv.resolve_right fun h => hvt h.2
      · intro huv
        obtain ⟨u', hu'v, -⟩ := hT'.existsUnique_parent hvr
        have hGu'v : G.Adj u' v := hT'_le hu'v
        rw [heq] at hGu'v
        have hTu'v : T.Adj u' v := hGu'v.resolve_right fun h => hvt h.2
        have : u' = u := (hT.existsUnique_parent hvr).unique hTu'v huv
        rwa [← this]
  obtain ⟨u0, hu0t, hu0_uniq⟩ := hT'.existsUnique_parent htr
  have hGu0 : G.Adj u0 t := hT'_le hu0t
  rw [heq] at hGu0
  have hdecomp : ∀ (s' : V), (u0 = pt ∧ s' = s ∨ u0 = s ∧ s' = pt) →
      ¬T'.Adj s' t ∧ G = T' ⊔ singleEdge s' t := by
    intro s' hcase
    have hns' : ¬T'.Adj s' t := fun h => by
      have := hu0_uniq s' h
      rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hpt_ne_s this.symm
      · exact hpt_ne_s this
    refine ⟨hns', ?_⟩
    ext a b
    by_cases hbt : b = t
    · subst hbt
      simp only [Digraph.sup_adj, singleEdge_adj, and_true, heq]
      constructor
      · rintro (hTab | ⟨rfl, -⟩)
        · have hab : a = pt := hpt_uniq a hTab
          subst hab
          rcases hcase with ⟨rfl, -⟩ | ⟨-, rfl⟩
          · exact Or.inl hu0t
          · exact Or.inr rfl
        · rcases hcase with ⟨-, rfl⟩ | ⟨rfl, -⟩
          · exact Or.inr rfl
          · exact Or.inl hu0t
      · rintro (hT'at | rfl)
        · have := hu0_uniq a hT'at
          subst this
          rcases hcase with ⟨rfl, -⟩ | ⟨rfl, -⟩
          · exact Or.inl hpt
          · exact Or.inr rfl
        · rcases hcase with ⟨-, rfl⟩ | ⟨-, rfl⟩
          · exact Or.inr rfl
          · exact Or.inl hpt
    · simp only [Digraph.sup_adj, singleEdge_adj, hbt, and_false, or_false, heq]
      exact (hsame_other b hbt a).symm
  rcases hGu0 with hTu0 | ⟨rfl, -⟩
  · have hu0_eq : u0 = pt := hpt_uniq u0 hTu0
    obtain ⟨hnot, hEq'⟩ := hdecomp s (Or.inl ⟨hu0_eq, rfl⟩)
    obtain ⟨h1, h2⟩ := hG.crossEdge_incomparable hT' hnot hEq'
    refine ⟨(s, t), ⟨hnot, hEq', h1, h2⟩, ?_⟩
    rintro ⟨a, b⟩ ⟨hnotab, hEqab, -, -⟩
    have hGab : G.Adj a b := hEqab ▸ Or.inr ⟨rfl, rfl⟩
    rw [hEq'] at hGab
    rcases hGab with hT'ab | ⟨rfl, rfl⟩
    · exact absurd hT'ab hnotab
    · rfl
  · obtain ⟨hnot, hEq'⟩ := hdecomp pt (Or.inr ⟨rfl, rfl⟩)
    obtain ⟨h1, h2⟩ := hG.crossEdge_incomparable hT' hnot hEq'
    refine ⟨(pt, t), ⟨hnot, hEq', h1, h2⟩, ?_⟩
    rintro ⟨a, b⟩ ⟨hnotab, hEqab, -, -⟩
    have hGab : G.Adj a b := hEqab ▸ Or.inr ⟨rfl, rfl⟩
    rw [hEq'] at hGab
    rcases hGab with hT'ab | ⟨rfl, rfl⟩
    · exact absurd hT'ab hnotab
    · rfl

end AlmostTrees

end Papers.arxiv_2208_04216
