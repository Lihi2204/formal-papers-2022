module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neeldhara Misra, Saraswati Nanoti, "Eternal
   Vertex Cover on Bipartite and Co-Bipartite Graphs", arXiv:2201.03820,
   https://arxiv.org/abs/2201.03820. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.Graph
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.VertexCover
public import PaperLib.Combinatorics.StructuralDecomposition.Split
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Card

/-!
# Core Definitions for Eternal Vertex Cover (`arXiv:2201.03820`)

This module defines the two-player Eternal Vertex Cover (\EVC{}) and Eternal Connected Vertex
Cover (\ECVC{}) games, their invariant-family characterizations, the eternal vertex cover number
`evc`, the minimum vertex cover number `mvc` (built directly on Mathlib's
`SimpleGraph.vertexCoverNum`), co-bipartite graphs (`IsCobipartite`), the general path-shifting
guard reconfiguration lemma, and the encoded complexity-theoretic decision problems on
`Cslib.Complexity.Graph` (`arXiv:2201.03820`, Section 1–2).

## Main definitions

- `Papers.arxiv_2201_03820.IsCobipartite`: graphs whose complement is bipartite.
- `Papers.arxiv_2201_03820.IsGuardMove`: valid single-round guard reconfiguration defending an
  attacked edge.
- `Papers.arxiv_2201_03820.DefenderStrategy`, `ConnectedDefenderStrategy`: winning strategies
  against arbitrary sequences of edge attacks.
- `Papers.arxiv_2201_03820.HasEternalVertexCover`, `HasEternalConnectedVertexCover`: existence
  of a defender winning strategy with at most `k` guards.
- `Papers.arxiv_2201_03820.evc`, `mvc`: eternal and minimum vertex cover numbers of finite
  simple graphs.
- `Papers.arxiv_2201_03820.EVCInstance`, `encEVC`, `EternalVertexCover`,
  `EternalConnectedVertexCover`, `BipartiteDiamSixEVC`, `BipartiteDiamSixECVC`, `SplitEVC`,
  `SplitECVC`, `CobipartiteEVC`: computational decision problems.

## Main results

- `isCobipartite_iff_exists_cliques`: a graph is co-bipartite iff its vertices partition into two
  cliques.
- `hasEternalVertexCover_iff_exists_family`, `hasEternalConnectedVertexCover_iff_exists_family`:
  equivalence between infinite-game defender strategies and closed invariant families of covers.
- `mvc_le_evc`, `evc_le_card_sub_one`: fundamental bounds `mvc(G) ≤ evc(G) ≤ |V| - 1`.
- `isGuardMove_of_path`, `hasEternalConnectedVertexCover_of_connected_vertexCover`: path-shifting
  reconfiguration lemma yielding both Section 3 (bipartite) and split-graph upper bounds.
-/

public section

namespace Papers.arxiv_2201_03820

open Cslib.Complexity Turing.MultiTapeTM

section Cobipartite

variable {V W : Type*}

/-- A simple graph `G` is **co-bipartite** if its complement `Gᶜ` is bipartite (`arXiv:2201.03820`,
Section 2). -/
def IsCobipartite (G : SimpleGraph V) : Prop :=
  Gᶜ.IsBipartite

/-- A graph is co-bipartite if and only if its vertex set can be partitioned into two cliques
(`arXiv:2201.03820`, Section 2). -/
theorem isCobipartite_iff_exists_cliques {G : SimpleGraph V} :
    IsCobipartite G ↔
      ∃ A B : Set V, Disjoint A B ∧ A ∪ B = Set.univ ∧ G.IsClique A ∧ G.IsClique B := by
  classical
  constructor
  · rintro ⟨c⟩
    refine ⟨{v | c v = 0}, {v | c v = 1}, ?_, ?_, ?_, ?_⟩
    · rw [Set.disjoint_left]
      intro v hv0 hv1
      exact absurd (hv0.symm.trans hv1) (by decide)
    · ext v
      simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      match c v with
      | ⟨0, _⟩ => exact Or.inl rfl
      | ⟨1, _⟩ => exact Or.inr rfl
    · intro u hu v hv huv
      by_contra hn
      exact c.valid (show Gᶜ.Adj u v from ⟨huv, hn⟩) (hu.trans hv.symm)
    · intro u hu v hv huv
      by_contra hn
      exact c.valid (show Gᶜ.Adj u v from ⟨huv, hn⟩) (hu.trans hv.symm)
  · rintro ⟨A, B, hdisj, hunion, hA, hB⟩
    refine ⟨SimpleGraph.Coloring.mk (fun v => if v ∈ A then (0 : Fin 2) else 1) ?_⟩
    intro u v ⟨huv, hnot⟩
    have hu : u ∈ A ∨ u ∈ B := Set.mem_union _ _ _ |>.1 (hunion ▸ Set.mem_univ u)
    have hv : v ∈ A ∨ v ∈ B := Set.mem_union _ _ _ |>.1 (hunion ▸ Set.mem_univ v)
    by_cases huA : u ∈ A <;> by_cases hvA : v ∈ A
    · exact absurd (hA huA hvA huv) hnot
    · simp [huA, hvA]
    · simp [huA, hvA]
    · have huB : u ∈ B := hu.resolve_left huA
      have hvB : v ∈ B := hv.resolve_left hvA
      exact absurd (hB huB hvB huv) hnot

/-- Co-bipartiteness is invariant under graph isomorphism. -/
theorem isCobipartite_congr {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsCobipartite G ↔ IsCobipartite H := by
  rw [IsCobipartite, IsCobipartite]
  have ec : Gᶜ ≃g Hᶜ :=
    { toEquiv := e.toEquiv
      map_rel_iff' := by
        intro a b
        simp only [SimpleGraph.compl_adj, ne_eq]
        exact and_congr (not_congr e.toEquiv.injective.eq_iff) (not_congr e.map_rel_iff) }
  exact ⟨fun ⟨c⟩ => ⟨c.comp ec.symm.toHom⟩, fun ⟨c⟩ => ⟨c.comp ec.toHom⟩⟩

end Cobipartite

section GuardMoves

variable {V W : Type*}

/-- A valid single-round guard move in `G` from configuration `S` to configuration `S'` defending
the attacked edge `uv`: each guard either stays at its vertex or moves along an edge to a
neighbor, no two guards occupy the same vertex afterwards (`f : S ≃ S'`), and at least one guard
traverses the edge `{u, v}` (`arXiv:2201.03820`, Section 2). -/
def IsGuardMove (G : SimpleGraph V) (S S' : Finset V) (u v : V) : Prop :=
  ∃ f : S ≃ S',
    (∀ x : S, (f x : V) = x ∨ G.Adj x (f x)) ∧
    (∃ x : S, ((x : V) = u ∧ (f x : V) = v) ∨ ((x : V) = v ∧ (f x : V) = u))

/-- Unpacking characterization of `IsGuardMove`. -/
theorem isGuardMove_iff {G : SimpleGraph V} {S S' : Finset V} {u v : V} :
    IsGuardMove G S S' u v ↔
      ∃ f : S ≃ S',
        (∀ x : S, (f x : V) = x ∨ G.Adj x (f x)) ∧
        (∃ x : S, ((x : V) = u ∧ (f x : V) = v) ∨ ((x : V) = v ∧ (f x : V) = u)) :=
  Iff.rfl

/-- Defending an edge is symmetric in its endpoints. -/
theorem IsGuardMove.symm_edge {G : SimpleGraph V} {S S' : Finset V} {u v : V}
    (h : IsGuardMove G S S' u v) : IsGuardMove G S S' v u := by
  obtain ⟨f, hmove, x, hx⟩ := h
  exact ⟨f, hmove, x, hx.symm⟩

/-- A guard move preserves the number of guards. -/
theorem IsGuardMove.card_eq {G : SimpleGraph V} {S S' : Finset V} {u v : V}
    (h : IsGuardMove G S S' u v) : S.card = S'.card := by
  obtain ⟨f, -, -⟩ := h
  simpa using Fintype.card_congr f

/-- If `S` can defend `{u, v}`, then at least one endpoint lies in `S`. -/
theorem IsGuardMove.mem_left_or_right {G : SimpleGraph V} {S S' : Finset V} {u v : V}
    (h : IsGuardMove G S S' u v) : u ∈ S ∨ v ∈ S := by
  obtain ⟨_, -, x, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ := h
  · exact Or.inl x.2
  · exact Or.inr x.2

/-- If `S` moves to `S'` defending `{u, v}`, then at least one endpoint lies in `S'`. -/
theorem IsGuardMove.mem_dest_left_or_right {G : SimpleGraph V} {S S' : Finset V} {u v : V}
    (h : IsGuardMove G S S' u v) : u ∈ S' ∨ v ∈ S' := by
  obtain ⟨f, -, x, ⟨-, hv⟩ | ⟨-, hu⟩⟩ := h
  · exact Or.inr (hv ▸ (f x).2)
  · exact Or.inl (hu ▸ (f x).2)

/-- If `u ∈ S` and `v ∉ S`, then any defense of `{u, v}` moves the guard on `u` to `v`. -/
theorem IsGuardMove.dest_mem_of_notMem {G : SimpleGraph V} {S S' : Finset V} {u v : V}
    (h : IsGuardMove G S S' u v) (hv : v ∉ S) : v ∈ S' := by
  obtain ⟨f, -, x, ⟨-, hfx⟩ | ⟨hxv, -⟩⟩ := h
  · exact hfx ▸ (f x).2
  · exact absurd (hxv ▸ x.2) hv

/-- If `v ∉ S` and no neighbor of `u` lies in `S`, then after defending `{u, v}`, `u ∉ S'`. -/
theorem IsGuardMove.notMem_after_forced_move {G : SimpleGraph V} {S S' : Finset V} {u v : V}
    (h : IsGuardMove G S S' u v) (huv : u ≠ v) (hv : v ∉ S)
    (hN : ∀ w ∈ S, ¬G.Adj w u) : u ∉ S' := by
  obtain ⟨f, hmove, x, hx⟩ := h
  have hxu : (x : V) = u ∧ (f x : V) = v := by
    rcases hx with h1 | ⟨hxv, -⟩
    · exact h1
    · exact absurd (hxv ▸ x.2) hv
  intro huS'
  let y : S := f.symm ⟨u, huS'⟩
  have hfy : (f y : V) = u := congrArg Subtype.val (f.apply_symm_apply ⟨u, huS'⟩)
  have hyx : y ≠ x := by
    intro hEq
    have : (f y : V) = (f x : V) := congrArg (fun z => (f z : V)) hEq
    exact huv (hfy.symm.trans (this.trans hxu.2))
  have hyu : (y : V) ≠ u := fun hEq => hyx (Subtype.ext (hEq.trans hxu.1.symm))
  rcases hmove y with heq | hadj
  · exact hyu (heq.symm.trans hfy)
  · exact hN y y.2 (hfy ▸ hadj)

/-- Guard moves transport across graph isomorphisms. -/
theorem IsGuardMove.map_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {S S' : Finset V} {u v : V} (h : IsGuardMove G S S' u v) :
    IsGuardMove H (S.map e.toEquiv.toEmbedding) (S'.map e.toEquiv.toEmbedding) (e u) (e v) := by
  obtain ⟨f, hmove, x, hx⟩ := h
  let eS : S ≃ S.map e.toEquiv.toEmbedding :=
    { toFun := fun a => ⟨e a, Finset.mem_map.2 ⟨a, a.2, rfl⟩⟩
      invFun := fun b => ⟨e.symm b, by
        obtain ⟨a, ha, hab⟩ := Finset.mem_map.1 b.2
        simpa [← hab] using ha⟩
      left_inv := fun a => Subtype.ext (e.symm_apply_apply a)
      right_inv := fun b => Subtype.ext (e.apply_symm_apply b) }
  let eS' : S' ≃ S'.map e.toEquiv.toEmbedding :=
    { toFun := fun a => ⟨e a, Finset.mem_map.2 ⟨a, a.2, rfl⟩⟩
      invFun := fun b => ⟨e.symm b, by
        obtain ⟨a, ha, hab⟩ := Finset.mem_map.1 b.2
        simpa [← hab] using ha⟩
      left_inv := fun a => Subtype.ext (e.symm_apply_apply a)
      right_inv := fun b => Subtype.ext (e.apply_symm_apply b) }
  refine ⟨eS.symm.trans (f.trans eS'), fun y => ?_, eS x, ?_⟩
  · have hy := hmove (eS.symm y)
    have hval : e (eS.symm y : V) = (y : W) := e.apply_symm_apply y.1
    rcases hy with heq | hadj
    · left
      change e (f (eS.symm y) : V) = (y : W)
      rw [heq, hval]
    · right
      change H.Adj (y : W) (e (f (eS.symm y) : V))
      rw [← hval]
      exact e.map_rel_iff.2 hadj
  · rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      refine ⟨?_, ?_⟩
      · change e (x : V) = e u; rw [h1]
      · change e (f (eS.symm (eS x)) : V) = e v
        rw [eS.symm_apply_apply, h2]
    · right
      refine ⟨?_, ?_⟩
      · change e (x : V) = e v; rw [h1]
      · change e (f (eS.symm (eS x)) : V) = e u
        rw [eS.symm_apply_apply, h2]

/-- If both endpoints of an attacked edge `uv` have guards in `S`, they can simply exchange
positions, preserving `S`. -/
theorem isGuardMove_swap {G : SimpleGraph V} {S : Finset V} {u v : V}
    (hu : u ∈ S) (hv : v ∈ S) (hadj : G.Adj u v) : IsGuardMove G S S u v := by
  classical
  let f : S ≃ S := Equiv.swap ⟨u, hu⟩ ⟨v, hv⟩
  refine ⟨f, fun x => ?_, ⟨u, hu⟩, Or.inl ⟨rfl, ?_⟩⟩
  · by_cases hxu : x = ⟨u, hu⟩
    · subst hxu
      right
      simpa [f] using hadj
    · by_cases hxv : x = ⟨v, hv⟩
      · subst hxv
        right
        simpa [f] using hadj.symm
      · left
        simp [f, Equiv.swap_apply_of_ne_of_ne hxu hxv]
  · simp [f]

/-- Construct a guard move from an explicit function `g : V → V` that is injective on `S`, maps
`S` onto `S'`, moves every element of `S` along an edge or keeps it fixed, and sends some guard
along `{u, v}`. -/
theorem isGuardMove_of_fn [DecidableEq V] {G : SimpleGraph V} {S S' : Finset V} {u v : V}
    (g : V → V) (hinj : Set.InjOn g S) (himg : S.image g = S')
    (hmove : ∀ x ∈ S, g x = x ∨ G.Adj x (g x))
    (hdef : ∃ x ∈ S, (x = u ∧ g x = v) ∨ (x = v ∧ g x = u)) :
    IsGuardMove G S S' u v := by
  have hmem : ∀ x : S, g x ∈ S' := fun x => himg ▸ Finset.mem_image_of_mem g x.2
  let fn : S → S' := fun x => ⟨g x, hmem x⟩
  have hfn_inj : Function.Injective fn := fun a b hab =>
    Subtype.ext (hinj a.2 b.2 (congrArg Subtype.val hab))
  have hfn_surj : Function.Surjective fn := by
    intro y
    have hy : (y : V) ∈ S.image g := himg.symm ▸ y.2
    obtain ⟨x, hxS, hxg⟩ := Finset.mem_image.1 hy
    exact ⟨⟨x, hxS⟩, Subtype.ext hxg⟩
  refine ⟨Equiv.ofBijective fn ⟨hfn_inj, hfn_surj⟩, fun x => hmove x x.2, ?_⟩
  obtain ⟨x, hxS, hx⟩ := hdef
  exact ⟨⟨x, hxS⟩, hx⟩

/-- Moving a single guard along an edge `a → b` when `a ∈ S` and `b ∉ S`. -/
theorem isGuardMove_single [DecidableEq V] {G : SimpleGraph V} {S : Finset V} {a b : V}
    (ha : a ∈ S) (hb : b ∉ S) (hadj : G.Adj a b) :
    IsGuardMove G S (insert b (S.erase a)) a b := by
  let g : V → V := fun x => if x = a then b else x
  refine isGuardMove_of_fn g ?_ ?_ ?_ ⟨a, ha, Or.inl ⟨rfl, by simp [g]⟩⟩
  · intro x hx y hy hxy
    simp only [g] at hxy
    by_cases hxa : x = a <;> by_cases hya : y = a
    · exact hxa.trans hya.symm
    · rw [ite_eq_left hxa, ite_eq_right hya] at hxy
      exact absurd (hxy ▸ hy) hb
    · rw [ite_eq_right hxa, ite_eq_left hya] at hxy
      exact absurd (hxy.symm ▸ hx) hb
    · rwa [ite_eq_right hxa, ite_eq_right hya] at hxy
  · ext z
    simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_erase, g]
    constructor
    · rintro ⟨x, hxS, rfl⟩
      by_cases hxa : x = a
      · simp [hxa]
      · simp [hxa, hxS]
    · rintro (rfl | ⟨hza, hzS⟩)
      · exact ⟨a, ha, by simp⟩
      · exact ⟨z, hzS, by simp [hza]⟩
  · intro x _
    simp only [g]
    by_cases hxa : x = a
    · subst hxa; simp [hadj]
    · simp [hxa]

/-- Shifting guards along a simple path `p = [v₀, v₁, ..., v_m]` (`m ≥ 1`) where `v₀, ..., v_{m-1}`
are occupied in `S` and `v_m ∉ S`: each `v_i` moves to `v_{i+1}`, leaving `v₀` empty and `v_m`
occupied, while defending the final edge `(v_{m-1}, v_m)`. -/
theorem isGuardMove_of_path [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    {p : List V} (hlen : 2 ≤ p.length) (hnd : p.Nodup)
    (hchain : p.IsChain G.Adj)
    (hmem : ∀ i (hi : i + 1 < p.length), p[i] ∈ S)
    (hlast : p[p.length - 1]'(by omega) ∉ S) :
    IsGuardMove G S (insert (p[p.length - 1]'(by omega)) (S.erase (p[0]'(by omega))))
      (p[p.length - 2]'(by omega)) (p[p.length - 1]'(by omega)) := by
  let g : V → V := fun x =>
    if x ∈ p then
      let i := p.idxOf x
      if h : i + 1 < p.length then p[i + 1] else x
    else x
  have hmem_ne_last : ∀ x ∈ S, x ∈ p → p.idxOf x + 1 < p.length := by
    intro x hxS hxp
    have hlt : p.idxOf x < p.length := List.idxOf_lt_length_iff.2 hxp
    by_contra hge
    have heq : p.idxOf x = p.length - 1 := by omega
    have hxlast : x = p[p.length - 1]'(by omega) := by
      have := List.getElem_idxOf hlt
      simp only [heq] at this
      exact this.symm
    exact hlast (hxlast ▸ hxS)
  have hg_of_mem : ∀ (x : V) (hxS : x ∈ S) (hxp : x ∈ p),
      g x = p[p.idxOf x + 1]'(hmem_ne_last x hxS hxp) := by
    intro x hxS hxp
    simp only [g, hxp, ↓reduceIte, hmem_ne_last x hxS hxp, ↓reduceDIte]
  have hg_of_notMem : ∀ x, x ∉ p → g x = x := by
    intro x hxp
    simp only [g, hxp, ↓reduceIte]
  refine isGuardMove_of_fn g ?_ ?_ ?_ ?_
  · intro x hx y hy hxy
    by_cases hxp : x ∈ p <;> by_cases hyp : y ∈ p
    · rw [hg_of_mem x hx hxp, hg_of_mem y hy hyp] at hxy
      have hidx : p.idxOf x + 1 = p.idxOf y + 1 :=
        (List.Nodup.getElem_inj_iff hnd).1 hxy
      have heq : p.idxOf x = p.idxOf y := by omega
      have h1 : p[p.idxOf x]'(List.idxOf_lt_length_iff.2 hxp) = x :=
        List.getElem_idxOf (List.idxOf_lt_length_iff.2 hxp)
      have h2 : p[p.idxOf y]'(List.idxOf_lt_length_iff.2 hyp) = y :=
        List.getElem_idxOf (List.idxOf_lt_length_iff.2 hyp)
      have h3 : p[p.idxOf x]'(List.idxOf_lt_length_iff.2 hxp) =
          p[p.idxOf y]'(List.idxOf_lt_length_iff.2 hyp) := by simp [heq]
      exact h1.symm.trans (h3.trans h2)
    · rw [hg_of_mem x hx hxp, hg_of_notMem y hyp] at hxy
      exact absurd (hxy ▸ List.getElem_mem _) hyp
    · rw [hg_of_notMem x hxp, hg_of_mem y hy hyp] at hxy
      exact absurd (hxy.symm ▸ List.getElem_mem _) hxp
    · rwa [hg_of_notMem x hxp, hg_of_notMem y hyp] at hxy
  · ext z
    simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨x, hxS, rfl⟩
      by_cases hxp : x ∈ p
      · rw [hg_of_mem x hxS hxp]
        have hi := hmem_ne_last x hxS hxp
        by_cases hlast' : p.idxOf x + 1 = p.length - 1
        · left; simp [hlast']
        · right
          refine ⟨?_, hmem (p.idxOf x + 1) (by omega)⟩
          intro h0
          have := (List.Nodup.getElem_inj_iff hnd).1 h0
          omega
      · rw [hg_of_notMem x hxp]
        exact Or.inr ⟨fun h0 => hxp (h0 ▸ List.getElem_mem _), hxS⟩
    · rintro (rfl | ⟨hz0, hzS⟩)
      · refine ⟨p[p.length - 2]'(by omega), hmem (p.length - 2) (by omega), ?_⟩
        have hmem2 : p[p.length - 2]'(by omega) ∈ p := List.getElem_mem _
        rw [hg_of_mem _ (hmem (p.length - 2) (by omega)) hmem2]
        have hidx : p.idxOf (p[p.length - 2]'(by omega)) = p.length - 2 :=
          hnd.idxOf_getElem (p.length - 2) (by omega)
        congr 1
        omega
      · by_cases hzp : z ∈ p
        · have hklt : p.idxOf z < p.length := List.idxOf_lt_length_iff.2 hzp
          have hkpos : 0 < p.idxOf z := by
            by_contra h0
            have h0' : p.idxOf z = 0 := by omega
            have := List.getElem_idxOf hklt
            simp only [h0'] at this
            exact hz0 this.symm
          let k := p.idxOf z - 1
          have hk1 : k + 1 < p.length := by omega
          refine ⟨p[k]'(by omega), hmem k hk1, ?_⟩
          have hmemk : p[k]'(by omega) ∈ p := List.getElem_mem _
          rw [hg_of_mem _ (hmem k hk1) hmemk]
          have hidxk : p.idxOf (p[k]'(by omega)) = k := hnd.idxOf_getElem k (by omega)
          have hget : p[p.idxOf z]'hklt = z := List.getElem_idxOf hklt
          have hkeq : p.idxOf (p[k]'(by omega)) + 1 = p.idxOf z := by omega
          simpa only [hkeq] using hget
        · exact ⟨z, hzS, hg_of_notMem z hzp⟩
  · intro x hxS
    by_cases hxp : x ∈ p
    · rw [hg_of_mem x hxS hxp]
      right
      have hi := hmem_ne_last x hxS hxp
      have hadj := List.isChain_iff_getElem.1 hchain (p.idxOf x) hi
      rwa [List.getElem_idxOf (by omega)] at hadj
    · exact Or.inl (hg_of_notMem x hxp)
  · refine ⟨p[p.length - 2]'(by omega), hmem (p.length - 2) (by omega), Or.inl ⟨rfl, ?_⟩⟩
    have hmem2 : p[p.length - 2]'(by omega) ∈ p := List.getElem_mem _
    rw [hg_of_mem _ (hmem (p.length - 2) (by omega)) hmem2]
    have hidx : p.idxOf (p[p.length - 2]'(by omega)) = p.length - 2 :=
      hnd.idxOf_getElem (p.length - 2) (by omega)
    congr 1
    omega

/-- Two-guard simultaneous move: `a ↦ b` and `c ↦ d` where `a, c ∈ S` are distinct, `b, d ∉ S`
are distinct, defending `ab`. -/
theorem isGuardMove_two_disj [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    {a b c d : V} (ha : a ∈ S) (hc : c ∈ S) (hac : a ≠ c) (hbd : b ≠ d)
    (hb : b ∉ S) (hd : d ∉ S) (hab : G.Adj a b) (hcd : G.Adj c d) :
    IsGuardMove G S (insert b (insert d ((S.erase a).erase c))) a b := by
  let g : V → V := fun x => if x = a then b else if x = c then d else x
  refine isGuardMove_of_fn g ?_ ?_ ?_ ⟨a, ha, Or.inl ⟨rfl, by simp [g]⟩⟩
  · intro x hx y hy hxy
    simp only [g] at hxy
    by_cases hxa : x = a
    · rw [ite_eq_left hxa] at hxy
      by_cases hya : y = a
      · exact hxa.trans hya.symm
      · rw [ite_eq_right hya] at hxy
        by_cases hyc : y = c
        · rw [ite_eq_left hyc] at hxy; exact absurd hxy hbd
        · rw [ite_eq_right hyc] at hxy; exact absurd (hxy ▸ hy) hb
    · rw [ite_eq_right hxa] at hxy
      by_cases hxc : x = c
      · rw [ite_eq_left hxc] at hxy
        by_cases hya : y = a
        · rw [ite_eq_left hya] at hxy; exact absurd hxy.symm hbd
        · rw [ite_eq_right hya] at hxy
          by_cases hyc : y = c
          · exact hxc.trans hyc.symm
          · rw [ite_eq_right hyc] at hxy; exact absurd (hxy ▸ hy) hd
      · rw [ite_eq_right hxc] at hxy
        by_cases hya : y = a
        · rw [ite_eq_left hya] at hxy; exact absurd (hxy.symm ▸ hx) hb
        · rw [ite_eq_right hya] at hxy
          by_cases hyc : y = c
          · rw [ite_eq_left hyc] at hxy; exact absurd (hxy.symm ▸ hx) hd
          · rwa [ite_eq_right hyc] at hxy
  · ext z
    simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_erase, g]
    constructor
    · rintro ⟨x, hxS, rfl⟩
      by_cases hxa : x = a
      · rw [ite_eq_left hxa]; exact Or.inl rfl
      · rw [ite_eq_right hxa]
        by_cases hxc : x = c
        · rw [ite_eq_left hxc]; exact Or.inr (Or.inl rfl)
        · rw [ite_eq_right hxc]; exact Or.inr (Or.inr ⟨hxc, hxa, hxS⟩)
    · rintro (rfl | rfl | ⟨hzc, hza, hzS⟩)
      · exact ⟨a, ha, by simp⟩
      · exact ⟨c, hc, by simp [hac.symm]⟩
      · exact ⟨z, hzS, by simp [hza, hzc]⟩
  · intro x _
    simp only [g]
    by_cases hxa : x = a
    · subst hxa; simp [hab]
    · by_cases hxc : x = c
      · subst hxc; simp [hxa, hcd]
      · simp [hxa, hxc]

/-- Shifting along a 3-vertex path `c → a → b` (so `a` and `c` are occupied, `b ∉ S`), defending
the edge `ab`. -/
theorem isGuardMove_chain2 [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    {c a b : V} (hc : c ∈ S) (ha : a ∈ S) (hca : c ≠ a) (hb : b ∉ S)
    (hca_adj : G.Adj c a) (hab_adj : G.Adj a b) :
    IsGuardMove G S (insert b (S.erase c)) a b := by
  have hcb : c ≠ b := fun h => hb (h ▸ hc)
  have hab : a ≠ b := hab_adj.ne
  have hnd : ([c, a, b] : List V).Nodup := by simp [hca, hcb, hab]
  have hch : ([c, a, b] : List V).IsChain G.Adj := by simp [hca_adj, hab_adj]
  have hmem : ∀ i (hi : i + 1 < ([c, a, b] : List V).length), ([c, a, b] : List V)[i] ∈ S := by
    intro i hi
    match i with
    | 0 => exact hc
    | 1 => exact ha
  simpa using isGuardMove_of_path (G := G) (S := S) (p := [c, a, b]) (by simp) hnd hch hmem hb

/-- Shifting along a 4-vertex path `d → c → a → b` (with `d, c, a ∈ S` distinct, `b ∉ S`),
defending the edge `ab`. -/
theorem isGuardMove_chain3 [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    {d c a b : V} (hd : d ∈ S) (hc : c ∈ S) (ha : a ∈ S)
    (hdc : d ≠ c) (hda : d ≠ a) (hca : c ≠ a) (hb : b ∉ S)
    (hdc_adj : G.Adj d c) (hca_adj : G.Adj c a) (hab_adj : G.Adj a b) :
    IsGuardMove G S (insert b (S.erase d)) a b := by
  have hdb : d ≠ b := fun h => hb (h ▸ hd)
  have hcb : c ≠ b := fun h => hb (h ▸ hc)
  have hab : a ≠ b := hab_adj.ne
  have hnd : ([d, c, a, b] : List V).Nodup := by simp [hdc, hda, hdb, hca, hcb, hab]
  have hch : ([d, c, a, b] : List V).IsChain G.Adj := by simp [hdc_adj, hca_adj, hab_adj]
  have hmem : ∀ i (hi : i + 1 < ([d, c, a, b] : List V).length),
      ([d, c, a, b] : List V)[i] ∈ S := by
    intro i hi
    match i with
    | 0 => exact hd
    | 1 => exact hc
    | 2 => exact ha
  simpa using isGuardMove_of_path (G := G) (S := S) (p := [d, c, a, b]) (by simp) hnd hch hmem hb

/-- Simultaneous 2-step chain `c → a → b` and independent move `e → f` (where `a, c, e ∈ S` are
distinct, `b, f ∉ S` are distinct), defending `ab`. -/
theorem isGuardMove_chain2_and_single [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    {c a b e f : V} (hc : c ∈ S) (ha : a ∈ S) (he : e ∈ S)
    (hca : c ≠ a) (hce : c ≠ e) (hae : a ≠ e)
    (hb : b ∉ S) (hf : f ∉ S) (hbf : b ≠ f)
    (hca_adj : G.Adj c a) (hab_adj : G.Adj a b) (hef_adj : G.Adj e f) :
    IsGuardMove G S (insert b (insert f ((S.erase c).erase e))) a b := by
  let g : V → V := fun x => if x = a then b else if x = c then a else if x = e then f else x
  have hba : b ≠ a := hab_adj.ne.symm
  have hfa : f ≠ a := fun h => hf (h ▸ ha)
  refine isGuardMove_of_fn g ?_ ?_ ?_ ⟨a, ha, Or.inl ⟨rfl, by simp [g]⟩⟩
  · intro x hx y hy hxy
    simp only [g] at hxy
    by_cases hxa : x = a
    · rw [ite_eq_left hxa] at hxy
      by_cases hya : y = a
      · exact hxa.trans hya.symm
      · rw [ite_eq_right hya] at hxy
        by_cases hyc : y = c
        · rw [ite_eq_left hyc] at hxy; exact absurd hxy hba
        · rw [ite_eq_right hyc] at hxy
          by_cases hye : y = e
          · rw [ite_eq_left hye] at hxy; exact absurd hxy hbf
          · rw [ite_eq_right hye] at hxy; exact absurd (hxy ▸ hy) hb
    · rw [ite_eq_right hxa] at hxy
      by_cases hxc : x = c
      · rw [ite_eq_left hxc] at hxy
        by_cases hya : y = a
        · rw [ite_eq_left hya] at hxy; exact absurd hxy.symm hba
        · rw [ite_eq_right hya] at hxy
          by_cases hyc : y = c
          · exact hxc.trans hyc.symm
          · rw [ite_eq_right hyc] at hxy
            by_cases hye : y = e
            · rw [ite_eq_left hye] at hxy; exact absurd hxy.symm hfa
            · rw [ite_eq_right hye] at hxy; exact absurd hxy.symm hya
      · rw [ite_eq_right hxc] at hxy
        by_cases hxe : x = e
        · rw [ite_eq_left hxe] at hxy
          by_cases hya : y = a
          · rw [ite_eq_left hya] at hxy; exact absurd hxy.symm hbf
          · rw [ite_eq_right hya] at hxy
            by_cases hyc : y = c
            · rw [ite_eq_left hyc] at hxy; exact absurd hxy hfa
            · rw [ite_eq_right hyc] at hxy
              by_cases hye : y = e
              · exact hxe.trans hye.symm
              · rw [ite_eq_right hye] at hxy; exact absurd (hxy ▸ hy) hf
        · rw [ite_eq_right hxe] at hxy
          by_cases hya : y = a
          · rw [ite_eq_left hya] at hxy; exact absurd (hxy.symm ▸ hx) hb
          · rw [ite_eq_right hya] at hxy
            by_cases hyc : y = c
            · rw [ite_eq_left hyc] at hxy; exact absurd hxy hxa
            · rw [ite_eq_right hyc] at hxy
              by_cases hye : y = e
              · rw [ite_eq_left hye] at hxy; exact absurd (hxy.symm ▸ hx) hf
              · rwa [ite_eq_right hye] at hxy
  · ext z
    simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_erase, g]
    constructor
    · rintro ⟨x, hxS, rfl⟩
      by_cases hxa : x = a
      · rw [ite_eq_left hxa]; exact Or.inl rfl
      · rw [ite_eq_right hxa]
        by_cases hxc : x = c
        · rw [ite_eq_left hxc]; exact Or.inr (Or.inr ⟨hae, hca.symm, ha⟩)
        · rw [ite_eq_right hxc]
          by_cases hxe : x = e
          · rw [ite_eq_left hxe]; exact Or.inr (Or.inl rfl)
          · rw [ite_eq_right hxe]; exact Or.inr (Or.inr ⟨hxe, hxc, hxS⟩)
    · rintro (rfl | rfl | ⟨hze, hzc, hzS⟩)
      · exact ⟨a, ha, by simp⟩
      · exact ⟨e, he, by simp [hae.symm, hce.symm]⟩
      · by_cases hza : z = a
        · subst hza; exact ⟨c, hc, by simp [hca]⟩
        · exact ⟨z, hzS, by simp [hza, hzc, hze]⟩
  · intro x _
    simp only [g]
    by_cases hxa : x = a
    · subst hxa; simp [hab_adj]
    · by_cases hxc : x = c
      · subst hxc; simp [hxa, hca_adj]
      · by_cases hxe : x = e
        · subst hxe; simp [hxa, hxc, hef_adj]
        · simp [hxa, hxc, hxe]

end GuardMoves

section Strategies

variable {V W : Type*}

/-- A winning defender strategy for **Eternal Vertex Cover** on `G` using at most `k` guards:
starting from `init`, the defender responds to every finite sequence of edge attacks with valid
guard moves (`arXiv:2201.03820`, Section 1–2). -/
structure DefenderStrategy (G : SimpleGraph V) (k : ℕ) where
  /-- Initial placement of guards. -/
  init : Finset V
  /-- Guard configuration after a finite sequence of attacks. -/
  step : List (V × V) → Finset V
  /-- The initial configuration uses at most `k` guards. -/
  init_card_le : init.card ≤ k
  /-- Before any attack, the guards occupy `init`. -/
  step_nil : step [] = init
  /-- Every attack on an edge of `G` after any valid attack history is defended by a valid move. -/
  valid : ∀ (h : List (V × V)) (u v : V),
    (∀ e ∈ h, G.Adj e.1 e.2) → G.Adj u v →
      IsGuardMove G (step h) (step (h ++ [(u, v)])) u v

/-- A winning defender strategy for **Eternal Connected Vertex Cover** on `G` using at most `k`
guards: every reachable configuration induces a connected subgraph of `G` (`arXiv:2201.03820`,
Section 1.1 & Section 3). -/
structure ConnectedDefenderStrategy (G : SimpleGraph V) (k : ℕ) extends
    DefenderStrategy G k where
  /-- Every configuration reached along a valid attack history induces a connected subgraph. -/
  connected : ∀ h : List (V × V), (∀ e ∈ h, G.Adj e.1 e.2) →
    (G.induce (step h : Set V)).Connected

/-- Every configuration visited by a defender strategy uses at most `k` guards. -/
theorem DefenderStrategy.step_card_le {G : SimpleGraph V} {k : ℕ} (σ : DefenderStrategy G k) :
    ∀ h : List (V × V), (∀ e ∈ h, G.Adj e.1 e.2) → (σ.step h).card ≤ k := by
  intro h
  induction h using List.reverseRecOn with
  | nil =>
    intro _
    rw [σ.step_nil]
    exact σ.init_card_le
  | append_singleton h e ih =>
    intro hvalid
    have hprev : ∀ e' ∈ h, G.Adj e'.1 e'.2 := fun e' he' => hvalid e' (List.mem_append_left _ he')
    have he : G.Adj e.1 e.2 := hvalid e (List.mem_append_right _ List.mem_cons_self)
    have hmv := σ.valid h e.1 e.2 hprev he
    rw [← hmv.card_eq]
    exact ih hprev

/-- Every configuration visited by a defender strategy is a vertex cover of `G`. -/
theorem DefenderStrategy.isVertexCover {G : SimpleGraph V} {k : ℕ} (σ : DefenderStrategy G k)
    (h : List (V × V)) (hvalid : ∀ e ∈ h, G.Adj e.1 e.2) :
    G.IsVertexCover (σ.step h : Set V) := by
  intro u v huv
  exact (σ.valid h u v hvalid huv).mem_left_or_right

/-- A defender strategy defends against every infinite sequence of edge attacks. -/
theorem DefenderStrategy.defends_infinite {G : SimpleGraph V} {k : ℕ} (σ : DefenderStrategy G k)
    (attacks : ℕ → V × V) (hatt : ∀ t, G.Adj (attacks t).1 (attacks t).2) :
    ∀ t : ℕ,
      (σ.step ((List.range t).map attacks)).card ≤ k ∧
      IsGuardMove G (σ.step ((List.range t).map attacks))
        (σ.step ((List.range (t + 1)).map attacks)) (attacks t).1 (attacks t).2 := by
  intro t
  have hvalid : ∀ e ∈ (List.range t).map attacks, G.Adj e.1 e.2 := by
    intro e he
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 he
    exact hatt i
  refine ⟨σ.step_card_le _ hvalid, ?_⟩
  rw [List.range_succ, List.map_append, List.map_singleton]
  exact σ.valid _ _ _ hvalid (hatt t)

/-- An invariant family of guard configurations of size at most `k` closed under defending every
edge attack. -/
def IsEternalVertexCoverFamily (G : SimpleGraph V) (k : ℕ) (F : Set (Finset V)) : Prop :=
  F.Nonempty ∧
  (∀ S ∈ F, S.card ≤ k) ∧
  (∀ S ∈ F, ∀ u v, G.Adj u v → ∃ S' ∈ F, IsGuardMove G S S' u v)

/-- Unpacking characterization of `IsEternalVertexCoverFamily`. -/
theorem isEternalVertexCoverFamily_iff {G : SimpleGraph V} {k : ℕ} {F : Set (Finset V)} :
    IsEternalVertexCoverFamily G k F ↔
      F.Nonempty ∧ (∀ S ∈ F, S.card ≤ k) ∧
        (∀ S ∈ F, ∀ u v, G.Adj u v → ∃ S' ∈ F, IsGuardMove G S S' u v) :=
  Iff.rfl

/-- Every invariant eternal vertex cover family is nonempty. -/
theorem IsEternalVertexCoverFamily.nonempty {G : SimpleGraph V} {k : ℕ} {F : Set (Finset V)}
    (hF : IsEternalVertexCoverFamily G k F) : F.Nonempty := hF.1

/-- Every member of an invariant eternal vertex cover family has size at most `k`. -/
theorem IsEternalVertexCoverFamily.card_le {G : SimpleGraph V} {k : ℕ} {F : Set (Finset V)}
    (hF : IsEternalVertexCoverFamily G k F) {S : Finset V} (hS : S ∈ F) : S.card ≤ k :=
  hF.2.1 S hS

/-- Every member of an invariant eternal vertex cover family defends every attack within `F`. -/
theorem IsEternalVertexCoverFamily.defend {G : SimpleGraph V} {k : ℕ} {F : Set (Finset V)}
    (hF : IsEternalVertexCoverFamily G k F) {S : Finset V} (hS : S ∈ F) {u v : V}
    (huv : G.Adj u v) : ∃ S' ∈ F, IsGuardMove G S S' u v :=
  hF.2.2 S hS u v huv

/-- Every member of an invariant eternal vertex cover family is a vertex cover of `G`. -/
theorem IsEternalVertexCoverFamily.isVertexCover {G : SimpleGraph V} {k : ℕ}
    {F : Set (Finset V)} (hF : IsEternalVertexCoverFamily G k F) {S : Finset V} (hS : S ∈ F) :
    G.IsVertexCover (S : Set V) := by
  intro u v huv
  obtain ⟨_, -, hmv⟩ := hF.2.2 S hS u v huv
  exact hmv.mem_left_or_right

/-- An invariant family of connected eternal vertex covers of size at most `k`. -/
def IsEternalConnectedVertexCoverFamily (G : SimpleGraph V) (k : ℕ) (F : Set (Finset V)) : Prop :=
  IsEternalVertexCoverFamily G k F ∧ ∀ S ∈ F, (G.induce (S : Set V)).Connected

/-- Unpacking characterization of `IsEternalConnectedVertexCoverFamily`. -/
theorem isEternalConnectedVertexCoverFamily_iff {G : SimpleGraph V} {k : ℕ}
    {F : Set (Finset V)} :
    IsEternalConnectedVertexCoverFamily G k F ↔
      IsEternalVertexCoverFamily G k F ∧ ∀ S ∈ F, (G.induce (S : Set V)).Connected :=
  Iff.rfl

/-- `G` admits an eternal vertex cover of size at most `k`. -/
def HasEternalVertexCover (G : SimpleGraph V) (k : ℕ) : Prop :=
  Nonempty (DefenderStrategy G k)

/-- `G` admits an eternal connected vertex cover of size at most `k`. -/
def HasEternalConnectedVertexCover (G : SimpleGraph V) (k : ℕ) : Prop :=
  Nonempty (ConnectedDefenderStrategy G k)

/-- Every eternal connected vertex cover is an eternal vertex cover. -/
theorem HasEternalConnectedVertexCover.hasEternalVertexCover {G : SimpleGraph V} {k : ℕ}
    (h : HasEternalConnectedVertexCover G k) : HasEternalVertexCover G k :=
  let ⟨σ⟩ := h
  ⟨σ.toDefenderStrategy⟩

/-- Monotonicity of `HasEternalVertexCover` in the guard budget. -/
theorem HasEternalVertexCover.mono {G : SimpleGraph V} {k₁ k₂ : ℕ}
    (h : HasEternalVertexCover G k₁) (hk : k₁ ≤ k₂) : HasEternalVertexCover G k₂ :=
  let ⟨σ⟩ := h
  ⟨{ σ with init_card_le := σ.init_card_le.trans hk }⟩

/-- Monotonicity of `HasEternalConnectedVertexCover` in the guard budget. -/
theorem HasEternalConnectedVertexCover.mono {G : SimpleGraph V} {k₁ k₂ : ℕ}
    (h : HasEternalConnectedVertexCover G k₁) (hk : k₁ ≤ k₂) :
    HasEternalConnectedVertexCover G k₂ :=
  let ⟨σ⟩ := h
  ⟨{ σ with init_card_le := σ.init_card_le.trans hk }⟩

/-- Equivalence between infinite-game defender strategies and closed invariant families of
configurations. -/
theorem hasEternalVertexCover_iff_exists_family {G : SimpleGraph V} {k : ℕ} :
    HasEternalVertexCover G k ↔ ∃ F : Set (Finset V), IsEternalVertexCoverFamily G k F := by
  classical
  constructor
  · rintro ⟨σ⟩
    refine ⟨{S | ∃ h : List (V × V), (∀ e ∈ h, G.Adj e.1 e.2) ∧ σ.step h = S}, ?_, ?_, ?_⟩
    · exact ⟨σ.init, [], by simp, σ.step_nil⟩
    · rintro S ⟨h, hvalid, rfl⟩
      exact σ.step_card_le h hvalid
    · rintro S ⟨h, hvalid, rfl⟩ u v huv
      refine ⟨σ.step (h ++ [(u, v)]), ⟨h ++ [(u, v)], ?_, rfl⟩, σ.valid h u v hvalid huv⟩
      intro e he
      rcases List.mem_append.1 he with heh | hee
      · exact hvalid e heh
      · rw [List.mem_singleton.1 hee]
        exact huv
  · rintro ⟨F, ⟨S₀, hS₀⟩, hcard, hdef⟩
    let nextCfg (S : Finset V) (e : V × V) : Finset V :=
      if h : S ∈ F ∧ G.Adj e.1 e.2 then (hdef S h.1 e.1 e.2 h.2).choose else S
    let stepFn : List (V × V) → Finset V := fun h => h.foldl nextCfg S₀
    have hstep_mem : ∀ h : List (V × V), (∀ e ∈ h, G.Adj e.1 e.2) → stepFn h ∈ F := by
      intro h
      induction h using List.reverseRecOn with
      | nil => intro _; exact hS₀
      | append_singleton h e ih =>
        intro hvalid
        have hprev : ∀ e' ∈ h, G.Adj e'.1 e'.2 :=
          fun e' he' => hvalid e' (List.mem_append_left _ he')
        have he : G.Adj e.1 e.2 := hvalid e (List.mem_append_right _ List.mem_cons_self)
        have hS : stepFn h ∈ F := ih hprev
        simp only [stepFn, List.foldl_append, List.foldl_cons, List.foldl_nil]
        change nextCfg (stepFn h) e ∈ F
        simp only [nextCfg, hS, he, and_self, ↓reduceDIte]
        exact (hdef (stepFn h) hS e.1 e.2 he).choose_spec.1
    refine ⟨⟨S₀, stepFn, hcard S₀ hS₀, rfl, fun h u v hvalid huv => ?_⟩⟩
    have hS : stepFn h ∈ F := hstep_mem h hvalid
    simp only [stepFn, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change IsGuardMove G (stepFn h) (nextCfg (stepFn h) (u, v)) u v
    simp only [nextCfg, hS, huv, and_self, ↓reduceDIte]
    exact (hdef (stepFn h) hS u v huv).choose_spec.2

/-- Equivalence between connected defender strategies and closed invariant families of connected
vertex covers. -/
theorem hasEternalConnectedVertexCover_iff_exists_family {G : SimpleGraph V} {k : ℕ} :
    HasEternalConnectedVertexCover G k ↔
      ∃ F : Set (Finset V), IsEternalConnectedVertexCoverFamily G k F := by
  classical
  constructor
  · rintro ⟨σ⟩
    refine ⟨{S | ∃ h : List (V × V), (∀ e ∈ h, G.Adj e.1 e.2) ∧ σ.step h = S}, ⟨?_, ?_, ?_⟩, ?_⟩
    · exact ⟨σ.init, [], by simp, σ.step_nil⟩
    · rintro S ⟨h, hvalid, rfl⟩
      exact σ.step_card_le h hvalid
    · rintro S ⟨h, hvalid, rfl⟩ u v huv
      refine ⟨σ.step (h ++ [(u, v)]), ⟨h ++ [(u, v)], ?_, rfl⟩, σ.valid h u v hvalid huv⟩
      intro e he
      rcases List.mem_append.1 he with heh | hee
      · exact hvalid e heh
      · rw [List.mem_singleton.1 hee]
        exact huv
    · rintro S ⟨h, hvalid, rfl⟩
      exact σ.connected h hvalid
  · rintro ⟨F, ⟨⟨S₀, hS₀⟩, hcard, hdef⟩, hconn⟩
    let nextCfg (S : Finset V) (e : V × V) : Finset V :=
      if h : S ∈ F ∧ G.Adj e.1 e.2 then (hdef S h.1 e.1 e.2 h.2).choose else S
    let stepFn : List (V × V) → Finset V := fun h => h.foldl nextCfg S₀
    have hstep_mem : ∀ h : List (V × V), (∀ e ∈ h, G.Adj e.1 e.2) → stepFn h ∈ F := by
      intro h
      induction h using List.reverseRecOn with
      | nil => intro _; exact hS₀
      | append_singleton h e ih =>
        intro hvalid
        have hprev : ∀ e' ∈ h, G.Adj e'.1 e'.2 :=
          fun e' he' => hvalid e' (List.mem_append_left _ he')
        have he : G.Adj e.1 e.2 := hvalid e (List.mem_append_right _ List.mem_cons_self)
        have hS : stepFn h ∈ F := ih hprev
        simp only [stepFn, List.foldl_append, List.foldl_cons, List.foldl_nil]
        change nextCfg (stepFn h) e ∈ F
        simp only [nextCfg, hS, he, and_self, ↓reduceDIte]
        exact (hdef (stepFn h) hS e.1 e.2 he).choose_spec.1
    refine ⟨⟨⟨S₀, stepFn, hcard S₀ hS₀, rfl, fun h u v hvalid huv => ?_⟩,
      fun h hvalid => hconn _ (hstep_mem h hvalid)⟩⟩
    have hS : stepFn h ∈ F := hstep_mem h hvalid
    simp only [stepFn, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change IsGuardMove G (stepFn h) (nextCfg (stepFn h) (u, v)) u v
    simp only [nextCfg, hS, huv, and_self, ↓reduceDIte]
    exact (hdef (stepFn h) hS u v huv).choose_spec.2

private theorem hasEternalVertexCover_of_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (iso : G ≃g H) {k : ℕ} (h : HasEternalVertexCover G k) : HasEternalVertexCover H k := by
  rw [hasEternalVertexCover_iff_exists_family] at h ⊢
  obtain ⟨F, ⟨S₀, hS₀⟩, hcard, hdef⟩ := h
  refine ⟨(fun S : Finset V => S.map iso.toEquiv.toEmbedding) '' F,
    ⟨S₀.map iso.toEquiv.toEmbedding, S₀, hS₀, rfl⟩, ?_, ?_⟩
  · rintro _ ⟨S, hS, rfl⟩
    simpa using hcard S hS
  · rintro _ ⟨S, hS, rfl⟩ u v huv
    have huv' : G.Adj (iso.symm u) (iso.symm v) := iso.symm.map_rel_iff.2 huv
    obtain ⟨S', hS', hmv⟩ := hdef S hS (iso.symm u) (iso.symm v) huv'
    refine ⟨S'.map iso.toEquiv.toEmbedding, ⟨S', hS', rfl⟩, ?_⟩
    simpa using hmv.map_iso iso

/-- Existence of an eternal vertex cover is invariant under graph isomorphism. -/
theorem hasEternalVertexCover_congr {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {k : ℕ} : HasEternalVertexCover G k ↔ HasEternalVertexCover H k :=
  ⟨hasEternalVertexCover_of_iso e, hasEternalVertexCover_of_iso e.symm⟩

private theorem hasEternalConnectedVertexCover_of_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (iso : G ≃g H) {k : ℕ} (h : HasEternalConnectedVertexCover G k) :
    HasEternalConnectedVertexCover H k := by
  rw [hasEternalConnectedVertexCover_iff_exists_family] at h ⊢
  obtain ⟨F, ⟨⟨S₀, hS₀⟩, hcard, hdef⟩, hconn⟩ := h
  refine ⟨(fun S : Finset V => S.map iso.toEquiv.toEmbedding) '' F,
    ⟨⟨S₀.map iso.toEquiv.toEmbedding, S₀, hS₀, rfl⟩, ?_, ?_⟩, ?_⟩
  · rintro _ ⟨S, hS, rfl⟩
    simpa using hcard S hS
  · rintro _ ⟨S, hS, rfl⟩ u v huv
    have huv' : G.Adj (iso.symm u) (iso.symm v) := iso.symm.map_rel_iff.2 huv
    obtain ⟨S', hS', hmv⟩ := hdef S hS (iso.symm u) (iso.symm v) huv'
    refine ⟨S'.map iso.toEquiv.toEmbedding, ⟨S', hS', rfl⟩, ?_⟩
    simpa using hmv.map_iso iso
  · rintro _ ⟨S, hS, rfl⟩
    have hSconn := hconn S hS
    let subIso : G.induce (S : Set V) ≃g
        H.induce ((S.map iso.toEquiv.toEmbedding : Finset W) : Set W) :=
      { toFun := fun x =>
          ⟨iso x.1, Finset.mem_coe.2 (Finset.mem_map.2 ⟨x.1, Finset.mem_coe.1 x.2, rfl⟩)⟩
        invFun := fun y => ⟨iso.symm y.1, by
          have hy : y.1 ∈ S.map iso.toEquiv.toEmbedding := Finset.mem_coe.1 y.2
          obtain ⟨a, ha, hay⟩ := Finset.mem_map.1 hy
          change iso a = y.1 at hay
          rw [← hay, iso.symm_apply_apply]
          exact Finset.mem_coe.2 ha⟩
        left_inv := fun x => Subtype.ext (iso.symm_apply_apply x.1)
        right_inv := fun y => Subtype.ext (iso.apply_symm_apply y.1)
        map_rel_iff' := fun {a b} => iso.map_rel_iff }
    exact hSconn.map subIso.toHom subIso.surjective

/-- Existence of an eternal connected vertex cover is invariant under graph isomorphism. -/
theorem hasEternalConnectedVertexCover_congr {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {k : ℕ} : HasEternalConnectedVertexCover G k ↔ HasEternalConnectedVertexCover H k :=
  ⟨hasEternalConnectedVertexCover_of_iso e, hasEternalConnectedVertexCover_of_iso e.symm⟩

private theorem defend_outside_edge [DecidableEq V] {G : SimpleGraph V} {K₀ : Finset V}
    (hconn : (G.induce (K₀ : Set V)).Connected)
    {x w u v : V} (hxK : x ∉ K₀) (hwK : w ∈ K₀) (hxw : G.Adj x w)
    (huK : u ∈ K₀) (hv : v ∉ insert x K₀) (huv : G.Adj u v) :
    IsGuardMove G (insert x K₀) (insert v K₀) u v := by
  have hvK : v ∉ K₀ := fun h => hv (Finset.mem_insert_of_mem h)
  have hxv : x ≠ v := fun h => hv (h ▸ Finset.mem_insert_self x K₀)
  obtain ⟨q⟩ := hconn ⟨w, hwK⟩ ⟨u, huK⟩
  let qp := q.toPath
  let inner : List V := qp.1.support.map Subtype.val
  have hinner_nd : inner.Nodup := qp.2.support_nodup.map Subtype.val_injective
  have hinner_mem : ∀ z ∈ inner, z ∈ K₀ := by
    intro z hz
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hz
    exact a.2
  have hx_not_inner : x ∉ inner := fun h => hxK (hinner_mem x h)
  have hv_not_inner : v ∉ inner := fun h => hvK (hinner_mem v h)
  have hinner_ne : inner ≠ [] := by
    simp only [inner, ne_eq, List.map_eq_nil_iff]
    exact SimpleGraph.Walk.support_ne_nil qp.1
  have hinner_pos : 0 < inner.length := List.length_pos_iff.2 hinner_ne
  let p : List V := x :: (inner ++ [v])
  have hp_len_eq : p.length = inner.length + 2 := by
    simp [p]
  have hp_len : 2 ≤ p.length := by omega
  have hp_nd : p.Nodup := by
    rw [List.nodup_cons]
    refine ⟨by simp [hx_not_inner, hxv], ?_⟩
    rw [List.nodup_append]
    refine ⟨hinner_nd, List.nodup_singleton v, ?_⟩
    intro a ha b hb hab
    rw [List.mem_singleton.1 hb] at hab
    exact hv_not_inner (hab ▸ ha)
  have hinner_chain : inner.IsChain G.Adj :=
    List.isChain_map_of_isChain Subtype.val (fun _ _ h => h) qp.1.isChain_adj_support
  have hinner_head : inner.head hinner_ne = w := by
    have h0 : qp.1.support.head (SimpleGraph.Walk.support_ne_nil qp.1) = ⟨w, hwK⟩ :=
      SimpleGraph.Walk.head_support qp.1
    rw [show inner.head hinner_ne = (qp.1.support.head (SimpleGraph.Walk.support_ne_nil qp.1)).1
      from List.head_map .., h0]
  have hinner_last : inner.getLast hinner_ne = u := by
    have h0 : qp.1.support.getLast (SimpleGraph.Walk.support_ne_nil qp.1) = ⟨u, huK⟩ :=
      SimpleGraph.Walk.getLast_support qp.1
    have hmap : inner.getLast hinner_ne =
        (qp.1.support.getLast (SimpleGraph.Walk.support_ne_nil qp.1)).1 :=
      List.getLast_map ..
    rw [hmap, h0]
  have hp_chain : p.IsChain G.Adj := by
    have h1 : (x :: inner).IsChain G.Adj := by
      cases h_eq : inner with
      | nil => exact absurd h_eq hinner_ne
      | cons a rest =>
        have haw : a = w := by simpa [h_eq] using hinner_head
        rw [List.isChain_cons_cons]
        exact ⟨haw ▸ hxw, h_eq ▸ hinner_chain⟩
    have h2 : (x :: inner) ≠ [] := List.cons_ne_nil _ _
    have hlast_eq : (x :: inner).getLast h2 = u := by
      rw [List.getLast_cons hinner_ne]
      exact hinner_last
    have hcat : p = (x :: inner) ++ [v] := rfl
    rw [hcat]
    exact List.IsChain.append h1 (List.isChain_singleton v) (by
      intro a ha b hb
      rw [Option.mem_def, List.getLast?_eq_some_getLast h2] at ha
      rw [Option.mem_def, List.head?_cons] at hb
      obtain rfl := Option.some_injective _ ha
      obtain rfl := Option.some_injective _ hb
      rwa [hlast_eq])
  have hp_mem : ∀ i (hi : i + 1 < p.length), p[i] ∈ insert x K₀ := by
    intro i hi
    cases i with
    | zero => simp [p]
    | succ j =>
      have hj : j < inner.length := by omega
      have hget : p[j + 1] = inner[j] := by
        simp [p, List.getElem_append_left hj]
      rw [hget]
      exact Finset.mem_insert_of_mem (hinner_mem _ (List.getElem_mem hj))
  have hp_last_eq : p[p.length - 1]'(by omega) = v := by
    have h1 : p[inner.length + 1]'(by omega) = v := by
      simp [p, List.getElem_append_right (le_refl inner.length)]
    convert h1 using 2
    omega
  have hp_penult_eq : p[p.length - 2]'(by omega) = u := by
    have h0 : p[inner.length]'(by omega) = p[(inner.length - 1) + 1]'(by omega) := by
      congr 1; omega
    have h1 : p[(inner.length - 1) + 1]'(by omega) = inner[inner.length - 1]'(by omega) := by
      simp [p, List.getElem_append_left (by omega : inner.length - 1 < inner.length)]
    have h2 : p[p.length - 2]'(by omega) = p[inner.length]'(by omega) := by
      congr 1; omega
    rw [h2, h0, h1, ← List.getLast_eq_getElem hinner_ne]
    exact hinner_last
  have hp_head_eq : p[0]'(by omega) = x := rfl
  have hmv := isGuardMove_of_path (G := G) (S := insert x K₀) (p := p)
    hp_len hp_nd hp_chain hp_mem (by rw [hp_last_eq]; exact hv)
  rwa [hp_last_eq, hp_penult_eq, hp_head_eq, Finset.erase_insert hxK] at hmv

/-- **Master Path-Shifting Lemma**: if `K₀` is a vertex cover of `G` inducing a connected subgraph,
and there exists at least one vertex outside `K₀` adjacent to `K₀`, then the family
`{insert x K₀ | x ∉ K₀ ∧ ∃ w ∈ K₀, G.Adj x w}` is a valid invariant family of connected eternal
vertex covers of size `K₀.card + 1`. -/
theorem hasEternalConnectedVertexCover_of_connected_vertexCover
    {G : SimpleGraph V} {K₀ : Finset V}
    (hvc : G.IsVertexCover (K₀ : Set V)) (hconn : (G.induce (K₀ : Set V)).Connected)
    (hExt : ∃ x, x ∉ K₀ ∧ ∃ w ∈ K₀, G.Adj x w) :
    HasEternalConnectedVertexCover G (K₀.card + 1) := by
  classical
  rw [hasEternalConnectedVertexCover_iff_exists_family]
  let F : Set (Finset V) := {S | ∃ x, x ∉ K₀ ∧ (∃ w ∈ K₀, G.Adj x w) ∧ S = insert x K₀}
  refine ⟨F, ⟨?_, ?_, ?_⟩, ?_⟩
  · obtain ⟨x, hx, hw⟩ := hExt
    exact ⟨insert x K₀, x, hx, hw, rfl⟩
  · rintro _ ⟨x, hx, -, rfl⟩
    rw [Finset.card_insert_of_notMem hx]
  · rintro _ ⟨x, hxK, ⟨w, hwK, hxw⟩, rfl⟩ u v huv
    by_cases hu : u ∈ insert x K₀
    · by_cases hv : v ∈ insert x K₀
      · exact ⟨insert x K₀, ⟨x, hxK, ⟨w, hwK, hxw⟩, rfl⟩, isGuardMove_swap hu hv huv⟩
      · have huK : u ∈ K₀ := by
          rcases Finset.mem_insert.1 hu with rfl | huK
          · rcases hvc huv with h1 | h2
            · exact absurd h1 hxK
            · exact absurd (Finset.mem_insert_of_mem h2) hv
          · exact huK
        have hvK : v ∉ K₀ := fun h => hv (Finset.mem_insert_of_mem h)
        exact ⟨insert v K₀, ⟨v, hvK, ⟨u, huK, huv.symm⟩, rfl⟩,
          defend_outside_edge hconn hxK hwK hxw huK hv huv⟩
    · have hvK : v ∈ K₀ := by
        rcases hvc huv with h1 | h2
        · exact absurd (Finset.mem_insert_of_mem h1) hu
        · exact h2
      have huK : u ∉ K₀ := fun h => hu (Finset.mem_insert_of_mem h)
      exact ⟨insert u K₀, ⟨u, huK, ⟨v, hvK, huv⟩, rfl⟩,
        (defend_outside_edge hconn hxK hwK hxw hvK hu huv.symm).symm_edge⟩
  · rintro _ ⟨x, -, ⟨w, hwK, hxw⟩, rfl⟩
    have hw_ins : w ∈ ((insert x K₀ : Finset V) : Set V) :=
      Finset.mem_coe.2 (Finset.mem_insert_of_mem hwK)
    have hpre : (G.induce ((insert x K₀ : Finset V) : Set V)).Preconnected := by
      have reachK : ∀ z : ((insert x K₀ : Finset V) : Set V),
          (G.induce ((insert x K₀ : Finset V) : Set V)).Reachable z ⟨w, hw_ins⟩ := by
        intro z
        rcases Finset.mem_insert.1 (Finset.mem_coe.1 z.2) with hzx | hzK
        · have hadj : (G.induce ((insert x K₀ : Finset V) : Set V)).Adj z ⟨w, hw_ins⟩ := by
            change G.Adj z.1 w
            rwa [hzx]
          exact hadj.reachable
        · obtain ⟨q⟩ := hconn ⟨z.1, hzK⟩ ⟨w, hwK⟩
          let inc : G.induce (K₀ : Set V) →g G.induce ((insert x K₀ : Finset V) : Set V) :=
            ⟨fun y => ⟨y.1, Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_coe.1 y.2))⟩,
              fun h => h⟩
          exact ⟨q.map inc⟩
      intro a b
      exact (reachK a).trans (reachK b).symm
    have : Nonempty ((insert x K₀ : Finset V) : Set V) := ⟨⟨w, hw_ins⟩⟩
    exact ⟨hpre⟩

end Strategies

section FiniteNumbers

variable {V W : Type*}

/-- Every finite graph admits an eternal vertex cover using all `|V|` vertices (guards swap across
any attacked edge). -/
theorem hasEternalVertexCover_natCard [Finite V] (G : SimpleGraph V) :
    HasEternalVertexCover G (Nat.card V) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rw [hasEternalVertexCover_iff_exists_family]
  refine ⟨{Finset.univ}, ⟨Finset.univ, rfl⟩, ?_, ?_⟩
  · rintro S rfl
    rw [Finset.card_univ, Nat.card_eq_fintype_card]
  · rintro S rfl u v huv
    exact ⟨Finset.univ, rfl, isGuardMove_swap (Finset.mem_univ u) (Finset.mem_univ v) huv⟩

/-- The **eternal vertex cover number** `evc(G)` of a finite simple graph `G`: the minimum number
of guards with which the defender has a winning strategy (`arXiv:2201.03820`, Section 1–2). -/
noncomputable def evc [Finite V] (G : SimpleGraph V) : ℕ :=
  @Nat.find (HasEternalVertexCover G) (Classical.decPred _)
    ⟨Nat.card V, hasEternalVertexCover_natCard G⟩

/-- The **minimum vertex cover number** `mvc(G)` of a simple graph `G`, defined directly
from Mathlib's `SimpleGraph.vertexCoverNum` (`arXiv:2201.03820`, Section 2). -/
noncomputable def mvc (G : SimpleGraph V) : ℕ :=
  G.vertexCoverNum.toNat

/-- `evc(G) ≤ k` if and only if `G` admits an eternal vertex cover of size at most `k`. -/
theorem evc_le_iff [Finite V] {G : SimpleGraph V} {k : ℕ} :
    evc G ≤ k ↔ HasEternalVertexCover G k := by
  constructor
  · intro h
    exact (@Nat.find_spec (HasEternalVertexCover G) (Classical.decPred _)
      ⟨Nat.card V, hasEternalVertexCover_natCard G⟩).mono h
  · intro h
    exact @Nat.find_min' (HasEternalVertexCover G) (Classical.decPred _)
      ⟨Nat.card V, hasEternalVertexCover_natCard G⟩ k h

/-- `G` admits an eternal vertex cover of size `evc(G)`. -/
theorem hasEternalVertexCover_evc [Finite V] (G : SimpleGraph V) :
    HasEternalVertexCover G (evc G) :=
  evc_le_iff.1 le_rfl

/-- `mvc(G) ≤ k` if and only if `G` has a finite vertex cover of cardinality at most `k`. -/
theorem mvc_le_iff [Finite V] {G : SimpleGraph V} {k : ℕ} :
    mvc G ≤ k ↔ ∃ S : Finset V, G.IsVertexCover (S : Set V) ∧ S.card ≤ k := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  unfold mvc
  constructor
  · intro h
    obtain ⟨s, hs_card, hs⟩ := G.vertexCoverNum_exists
    refine ⟨s.toFinset, by simpa using hs, ?_⟩
    rw [← Set.coe_toFinset s, Set.encard_coe_eq_coe_finsetCard] at hs_card
    have : s.toFinset.card = G.vertexCoverNum.toNat := by
      rw [← hs_card, ENat.toNat_natCast]
    omega
  · rintro ⟨S, hS, hk⟩
    have hle := hS.vertexCoverNum_le
    rw [Set.encard_coe_eq_coe_finsetCard] at hle
    exact (ENat.toNat_le_of_le_natCast hle).trans hk

/-- `G` has a vertex cover of cardinality `mvc(G)`. -/
theorem exists_vertexCover_card_eq_mvc [Finite V] (G : SimpleGraph V) :
    ∃ S : Finset V, G.IsVertexCover (S : Set V) ∧ S.card = mvc G := by
  obtain ⟨S, hS, hle⟩ := mvc_le_iff.1 (le_rfl : mvc G ≤ mvc G)
  have hge : mvc G ≤ S.card := mvc_le_iff.2 ⟨S, hS, le_rfl⟩
  exact ⟨S, hS, le_antisymm hle hge⟩

/-- Every vertex cover has size at least `mvc(G)`. -/
theorem mvc_le_card_of_isVertexCover [Finite V] {G : SimpleGraph V} {S : Finset V}
    (hS : G.IsVertexCover (S : Set V)) : mvc G ≤ S.card :=
  mvc_le_iff.2 ⟨S, hS, le_rfl⟩

/-- **Lower bound**: `mvc(G) ≤ evc(G)` (`arXiv:2201.03820`, Section 1). -/
theorem mvc_le_evc [Finite V] (G : SimpleGraph V) : mvc G ≤ evc G := by
  obtain ⟨F, hF⟩ := hasEternalVertexCover_iff_exists_family.1 (hasEternalVertexCover_evc G)
  obtain ⟨S, hS⟩ := hF.1
  exact (mvc_le_card_of_isVertexCover (hF.isVertexCover hS)).trans (hF.2.1 S hS)

/-- **Upper bound for nonempty finite graphs**: `evc(G) ≤ |V| - 1` (`arXiv:2201.03820`, Section 4,
line 1920): keeping all vertices except one occupied defends every attack. -/
theorem evc_le_card_sub_one [Finite V] [Nonempty V] (G : SimpleGraph V) :
    evc G ≤ Nat.card V - 1 := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rw [evc_le_iff, hasEternalVertexCover_iff_exists_family]
  refine ⟨{S | ∃ v : V, S = Finset.univ.erase v}, ?_, ?_, ?_⟩
  · obtain ⟨v₀⟩ := ‹Nonempty V›
    exact ⟨Finset.univ.erase v₀, v₀, rfl⟩
  · rintro _ ⟨v, rfl⟩
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Nat.card_eq_fintype_card]
  · rintro _ ⟨x, rfl⟩ u v huv
    by_cases hux : u = x
    · subst hux
      refine ⟨Finset.univ.erase v, ⟨v, rfl⟩, ?_⟩
      have hmv := isGuardMove_single (G := G) (S := Finset.univ.erase u)
        (a := v) (b := u) (Finset.mem_erase.2 ⟨huv.ne', Finset.mem_univ v⟩)
        (Finset.notMem_erase u _) huv.symm
      have heq : insert u ((Finset.univ.erase u).erase v) = Finset.univ.erase v := by
        ext z
        simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_univ, and_true]
        by_cases hzu : z = u
        · subst hzu; simp [huv.ne]
        · simp [hzu]
      rw [heq] at hmv
      exact hmv.symm_edge
    · by_cases hvx : v = x
      · subst hvx
        refine ⟨Finset.univ.erase u, ⟨u, rfl⟩, ?_⟩
        have hmv := isGuardMove_single (G := G) (S := Finset.univ.erase v)
          (a := u) (b := v) (Finset.mem_erase.2 ⟨hux, Finset.mem_univ u⟩)
          (Finset.notMem_erase v _) huv
        have heq : insert v ((Finset.univ.erase v).erase u) = Finset.univ.erase u := by
          ext z
          simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_univ, and_true]
          by_cases hzv : z = v
          · subst hzv; simp [huv.ne']
          · simp [hzv]
        rwa [heq] at hmv
      · exact ⟨Finset.univ.erase x, ⟨x, rfl⟩,
          isGuardMove_swap (Finset.mem_erase.2 ⟨hux, Finset.mem_univ u⟩)
            (Finset.mem_erase.2 ⟨hvx, Finset.mem_univ v⟩) huv⟩

/-- `evc` is invariant under graph isomorphism. -/
theorem evc_congr [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    evc G = evc H := by
  apply le_antisymm
  · exact evc_le_iff.2 ((hasEternalVertexCover_congr e).2 (hasEternalVertexCover_evc H))
  · exact evc_le_iff.2 ((hasEternalVertexCover_congr e).1 (hasEternalVertexCover_evc G))

/-- `mvc` is invariant under graph isomorphism. -/
theorem mvc_congr {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    mvc G = mvc H := by
  simp [mvc, SimpleGraph.vertexCoverNum_congr e]

/-- In an edgeless graph, `evc(⊥) = 0`. -/
theorem evc_bot [Finite V] : evc (⊥ : SimpleGraph V) = 0 := by
  apply Nat.le_zero.1
  rw [evc_le_iff, hasEternalVertexCover_iff_exists_family]
  exact ⟨{∅}, ⟨∅, rfl⟩, fun _ h => by simp [Set.mem_singleton_iff.1 h],
    fun _ _ _ _ hadj => False.elim hadj⟩

/-- In a complete graph `K_n`, `mvc(⊤) = n - 1`. -/
theorem mvc_top [Finite V] : mvc (⊤ : SimpleGraph V) = Nat.card V - 1 := by
  unfold mvc
  rw [SimpleGraph.vertexCoverNum_top, ENat.card_eq_coe_natCard]
  rw [← ENat.natCast_one, ← ENat.natCast_sub, ENat.toNat_natCast]

/-- In a complete graph `K_n`, `evc(⊤) = n - 1`. -/
theorem evc_top [Finite V] : evc (⊤ : SimpleGraph V) = Nat.card V - 1 := by
  rcases isEmpty_or_nonempty V with hE | hN
  · have hbot : (⊤ : SimpleGraph V) = ⊥ := by
      ext u v; exact isEmptyElim u
    rw [hbot, evc_bot, Nat.card_eq_zero.2 (Or.inl hE)]
  · exact le_antisymm (evc_le_card_sub_one ⊤) (mvc_top (V := V) ▸ mvc_le_evc ⊤)

private theorem lift_guardMove_left [DecidableEq V] {G : SimpleGraph V}
    {A B : Finset V} (hdisj : Disjoint A B)
    {SA SA' : Finset (A : Set V)} {SB : Finset (B : Set V)}
    {u v : (A : Set V)} (hmv : IsGuardMove (G.induce (A : Set V)) SA SA' u v) :
    IsGuardMove G (SA.map (Function.Embedding.subtype _) ∪ SB.map (Function.Embedding.subtype _))
      (SA'.map (Function.Embedding.subtype _) ∪ SB.map (Function.Embedding.subtype _)) u.1 v.1 := by
  obtain ⟨f, hmove, x, hx⟩ := hmv
  let liftA (T : Finset (A : Set V)) : Finset V := T.map (Function.Embedding.subtype _)
  let liftB (T : Finset (B : Set V)) : Finset V := T.map (Function.Embedding.subtype _)
  let g : V → V := fun z =>
    if hz : z ∈ A then
      if hS : ⟨z, Finset.mem_coe.2 hz⟩ ∈ SA then (f ⟨⟨z, Finset.mem_coe.2 hz⟩, hS⟩).1.1 else z
    else z
  have hsubA : ∀ z ∈ liftA SA, ∃ hz : z ∈ A, ⟨z, Finset.mem_coe.2 hz⟩ ∈ SA := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hz
    exact ⟨Finset.mem_coe.1 a.2, ha⟩
  have hnotA : ∀ z ∈ liftB SB, z ∉ A := by
    intro z hz hA
    obtain ⟨b, -, rfl⟩ := Finset.mem_map.1 hz
    exact Finset.disjoint_left.1 hdisj hA (Finset.mem_coe.1 b.2)
  refine isGuardMove_of_fn g ?_ ?_ ?_ ?_
  · intro a ha b hb hab
    rcases Finset.mem_union.1 ha with ha1 | ha2 <;>
      rcases Finset.mem_union.1 hb with hb1 | hb2
    · obtain ⟨haA, haS⟩ := hsubA a ha1
      obtain ⟨hbA, hbS⟩ := hsubA b hb1
      simp only [g, haA, haS, hbA, hbS, ↓reduceDIte] at hab
      have hfeq : f ⟨⟨a, Finset.mem_coe.2 haA⟩, haS⟩ = f ⟨⟨b, Finset.mem_coe.2 hbA⟩, hbS⟩ :=
        Subtype.ext (Subtype.ext hab)
      exact congrArg (fun t => (t.1 : V)) (f.injective hfeq)
    · obtain ⟨haA, haS⟩ := hsubA a ha1
      have hbNA := hnotA b hb2
      simp only [g, haA, haS, hbNA, ↓reduceDIte] at hab
      exact absurd (hab ▸ Finset.mem_coe.1 (f ⟨⟨a, Finset.mem_coe.2 haA⟩, haS⟩).1.2) hbNA
    · obtain ⟨hbA, hbS⟩ := hsubA b hb1
      have haNA := hnotA a ha2
      simp only [g, hbA, hbS, haNA, ↓reduceDIte] at hab
      exact absurd (hab.symm ▸ Finset.mem_coe.1 (f ⟨⟨b, Finset.mem_coe.2 hbA⟩, hbS⟩).1.2) haNA
    · have haNA := hnotA a ha2
      have hbNA := hnotA b hb2
      simpa only [g, haNA, hbNA, ↓reduceDIte] using hab
  · ext z
    simp only [Finset.mem_image, Finset.mem_union]
    constructor
    · rintro ⟨a, ha1 | ha2, rfl⟩
      · obtain ⟨haA, haS⟩ := hsubA a ha1
        simp only [g, haA, haS, ↓reduceDIte]
        exact Or.inl (Finset.mem_map.2 ⟨(f ⟨⟨a, Finset.mem_coe.2 haA⟩, haS⟩).1,
          (f ⟨⟨a, Finset.mem_coe.2 haA⟩, haS⟩).2, rfl⟩)
      · have haNA := hnotA a ha2
        simp only [g, haNA, ↓reduceDIte]
        exact Or.inr ha2
    · rintro (hz1 | hz2)
      · obtain ⟨a', ha', rfl⟩ := Finset.mem_map.1 hz1
        let pre := f.symm ⟨a', ha'⟩
        have hpreA : pre.1.1 ∈ A := Finset.mem_coe.1 pre.1.2
        refine ⟨pre.1.1, Or.inl (Finset.mem_map.2 ⟨pre.1, pre.2, rfl⟩), ?_⟩
        simp only [g, hpreA, pre.2, ↓reduceDIte]
        exact congrArg (fun t => (t.1 : V)) (f.apply_symm_apply ⟨a', ha'⟩)
      · exact ⟨z, Or.inr hz2, by simp [g, hnotA z hz2]⟩
  · intro a ha
    rcases Finset.mem_union.1 ha with ha1 | ha2
    · obtain ⟨haA, haS⟩ := hsubA a ha1
      simp only [g, haA, haS, ↓reduceDIte]
      rcases hmove ⟨⟨a, Finset.mem_coe.2 haA⟩, haS⟩ with heq | hadj
      · exact Or.inl (congrArg Subtype.val heq)
      · exact Or.inr hadj
    · left
      simp only [g, hnotA a ha2, ↓reduceDIte]
  · have hxA : x.1.1 ∈ A := Finset.mem_coe.1 x.1.2
    refine ⟨x.1.1, Finset.mem_union_left _ (Finset.mem_map.2 ⟨x.1, x.2, rfl⟩), ?_⟩
    simp only [g, hxA, x.2, ↓reduceDIte]
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
    · exact Or.inr ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩

/-- `evc` of a disjoint union of two graphs is at most the sum of their `evc` values. -/
theorem evc_le_sum_of_no_cross_edges [Finite V] {G : SimpleGraph V}
    {A B : Finset V} (hdisj : Disjoint A B) (hunion : ∀ v : V, v ∈ A ∨ v ∈ B)
    (hnocross : ∀ a ∈ A, ∀ b ∈ B, ¬G.Adj a b) :
    evc G ≤ evc (G.induce (A : Set V)) + evc (G.induce (B : Set V)) := by
  classical
  rw [evc_le_iff, hasEternalVertexCover_iff_exists_family]
  obtain ⟨FA, hFA⟩ := hasEternalVertexCover_iff_exists_family.1
    (hasEternalVertexCover_evc (G.induce (A : Set V)))
  obtain ⟨FB, hFB⟩ := hasEternalVertexCover_iff_exists_family.1
    (hasEternalVertexCover_evc (G.induce (B : Set V)))
  let liftA (SA : Finset (A : Set V)) : Finset V := SA.map (Function.Embedding.subtype _)
  let liftB (SB : Finset (B : Set V)) : Finset V := SB.map (Function.Embedding.subtype _)
  let F : Set (Finset V) :=
    {S | ∃ SA ∈ FA, ∃ SB ∈ FB, S = liftA SA ∪ liftB SB}
  have hdisj_lift : ∀ SA SB, Disjoint (liftA SA) (liftB SB) := by
    intro SA SB
    rw [Finset.disjoint_left]
    intro x hxA hxB
    obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hxA
    obtain ⟨b, -, hab⟩ := Finset.mem_map.1 hxB
    exact Finset.disjoint_left.1 hdisj (Finset.mem_coe.1 a.2)
      (by
        have hEq : b.1 = a.1 := hab
        rw [← hEq]
        exact Finset.mem_coe.1 b.2)
  refine ⟨F, ?_, ?_, ?_⟩
  · obtain ⟨SA, hSA⟩ := hFA.1
    obtain ⟨SB, hSB⟩ := hFB.1
    exact ⟨liftA SA ∪ liftB SB, SA, hSA, SB, hSB, rfl⟩
  · rintro _ ⟨SA, hSA, SB, hSB, rfl⟩
    rw [Finset.card_union_of_disjoint (hdisj_lift SA SB), Finset.card_map, Finset.card_map]
    exact Nat.add_le_add (hFA.2.1 SA hSA) (hFB.2.1 SB hSB)
  · rintro _ ⟨SA, hSA, SB, hSB, rfl⟩ u v huv
    rcases hunion u with huA | huB <;> rcases hunion v with hvA | hvB
    · obtain ⟨SA', hSA', hmv⟩ := hFA.2.2 SA hSA ⟨u, huA⟩ ⟨v, hvA⟩ huv
      exact ⟨liftA SA' ∪ liftB SB, ⟨SA', hSA', SB, hSB, rfl⟩,
        lift_guardMove_left hdisj hmv⟩
    · exact absurd huv (hnocross u huA v hvB)
    · exact absurd huv.symm (hnocross v hvA u huB)
    · obtain ⟨SB', hSB', hmv⟩ := hFB.2.2 SB hSB ⟨u, huB⟩ ⟨v, hvB⟩ huv
      refine ⟨liftA SA ∪ liftB SB', ⟨SA, hSA, SB', hSB', rfl⟩, ?_⟩
      have hcomm : liftA SA ∪ liftB SB = liftB SB ∪ liftA SA := Finset.union_comm _ _
      have hcomm' : liftA SA ∪ liftB SB' = liftB SB' ∪ liftA SA := Finset.union_comm _ _
      rw [hcomm, hcomm']
      exact lift_guardMove_left hdisj.symm hmv

end FiniteNumbers

section DecisionProblems

/-- An encoded instance `(graph, k)` of **Eternal Vertex Cover** (or **Eternal Connected Vertex
Cover**), following `Cslib.Complexity.VertexCoverInstance` (`arXiv:2201.03820`, Section 2). -/
@[ext]
structure EVCInstance where
  /-- The input undirected graph. -/
  graph : Graph
  /-- The maximum number of available guards. -/
  k : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of `EVCInstance` as a framed pair `(graph, k)`. -/
enc_structure encEVC : EVCInstance where
  graph : encGraph,
  k : encNat

/-- The **Eternal Vertex Cover** decision problem: `(G, k)` is a yes-instance iff the simple graph
induced on `G`'s declared vertices admits an eternal vertex cover of size at most `k`. -/
def EternalVertexCover : Set EVCInstance :=
  {x | HasEternalVertexCover x.graph.induced x.k}

/-- The **Eternal Connected Vertex Cover** decision problem: `(G, k)` is a yes-instance iff the
simple graph induced on `G`'s declared vertices admits an eternal connected vertex cover of size
at most `k`. -/
def EternalConnectedVertexCover : Set EVCInstance :=
  {x | HasEternalConnectedVertexCover x.graph.induced x.k}

/-- **Eternal Vertex Cover** restricted to bipartite graphs of diameter six (`ediam = 6`). -/
def BipartiteDiamSixEVC : Set EVCInstance :=
  {x | x.graph.induced.IsBipartite ∧ x.graph.induced.ediam = 6 ∧ x ∈ EternalVertexCover}

/-- **Eternal Connected Vertex Cover** restricted to bipartite graphs of diameter six
(`ediam = 6`). -/
def BipartiteDiamSixECVC : Set EVCInstance :=
  {x | x.graph.induced.IsBipartite ∧ x.graph.induced.ediam = 6 ∧ x ∈ EternalConnectedVertexCover}

/-- **Eternal Vertex Cover** restricted to split graphs (`SimpleGraph.IsSplit`). -/
def SplitEVC : Set EVCInstance :=
  {x | x.graph.induced.IsSplit ∧ x ∈ EternalVertexCover}

/-- **Eternal Connected Vertex Cover** restricted to split graphs (`SimpleGraph.IsSplit`). -/
def SplitECVC : Set EVCInstance :=
  {x | x.graph.induced.IsSplit ∧ x ∈ EternalConnectedVertexCover}

/-- **Eternal Vertex Cover** restricted to co-bipartite graphs (`IsCobipartite`). -/
def CobipartiteEVC : Set EVCInstance :=
  {x | IsCobipartite x.graph.induced ∧ x ∈ EternalVertexCover}

/-- Membership characterization for `EternalVertexCover`. -/
theorem mem_eternalVertexCover_iff {x : EVCInstance} :
    x ∈ EternalVertexCover ↔ HasEternalVertexCover x.graph.induced x.k :=
  Iff.rfl

/-- Membership characterization for `EternalConnectedVertexCover`. -/
theorem mem_eternalConnectedVertexCover_iff {x : EVCInstance} :
    x ∈ EternalConnectedVertexCover ↔ HasEternalConnectedVertexCover x.graph.induced x.k :=
  Iff.rfl

/-- Membership characterization for `BipartiteDiamSixEVC`. -/
theorem mem_bipartiteDiamSixEVC_iff {x : EVCInstance} :
    x ∈ BipartiteDiamSixEVC ↔
      x.graph.induced.IsBipartite ∧ x.graph.induced.ediam = 6 ∧ x ∈ EternalVertexCover :=
  Iff.rfl

/-- Membership characterization for `BipartiteDiamSixECVC`. -/
theorem mem_bipartiteDiamSixECVC_iff {x : EVCInstance} :
    x ∈ BipartiteDiamSixECVC ↔
      x.graph.induced.IsBipartite ∧ x.graph.induced.ediam = 6 ∧
        x ∈ EternalConnectedVertexCover :=
  Iff.rfl

/-- Membership characterization for `SplitEVC`. -/
theorem mem_splitEVC_iff {x : EVCInstance} :
    x ∈ SplitEVC ↔ x.graph.induced.IsSplit ∧ x ∈ EternalVertexCover :=
  Iff.rfl

/-- Membership characterization for `SplitECVC`. -/
theorem mem_splitECVC_iff {x : EVCInstance} :
    x ∈ SplitECVC ↔ x.graph.induced.IsSplit ∧ x ∈ EternalConnectedVertexCover :=
  Iff.rfl

/-- Membership characterization for `CobipartiteEVC`. -/
theorem mem_cobipartiteEVC_iff {x : EVCInstance} :
    x ∈ CobipartiteEVC ↔ IsCobipartite x.graph.induced ∧ x ∈ EternalVertexCover :=
  Iff.rfl

end DecisionProblems

end Papers.arxiv_2201_03820
