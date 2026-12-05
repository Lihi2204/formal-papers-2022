module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Chudnovsky, Paul Seymour, "Proof of a
   conjecture of Plummer and Zha", arXiv:2201.11505, https://arxiv.org/abs/2201.11505, DOI:
   https://doi.org/10.1002/jgt.22926. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_11505.Cutsets

import PaperLib.Combinatorics.SimpleGraph.OddGirth
import TauCeti.Combinatorics.SimpleGraph.Paths

/-!
# Induced Paths, Cycle Gluing, Five-Hole Jumps, and Component Cutsets

Shared walk, induced-path, induced-cycle, 5-hole numbering, jump, cutset-component, and
degree-at-most-two coloring-extension infrastructure for `arXiv:2201.11505`.

## Main declarations

- Walks & paths: `interiorVerts_reverse`, `isInducedPath_reverse`, `isInducedCycle_reverse`,
  `mem_interiorVerts_iff_of_isPath`, `interiorVerts_length_three`, `exists_isInducedPath_of_walk`,
  `exists_isInducedPath_interior_subset`, `exists_isInducedPath_between_sets_min`,
  `exists_isInducedPath_between_sets`.
- Gluing, pentagraphs, jumps & cutsets: `isInducedCycle_append_reverse`,
  `IsPentagraph.even_length_add_of_isInducedPath`, `IsPentagraph.length_add_eq_five_of_odd`,
  `IsPentagraph.not_adj_of_commonNeighbor`, `IsPentagraph.eq_of_two_commonNeighbors`,
  `IsPentagraph.isInducedCycle_eq_five_of_isCycle_five`,
  `IsPentagraph.exists_fiveHole_of_not_isBipartite`, `IsPentagraph.unique_neighbor_in_fiveHole`,
  `fiveHole_cycle_order`, `IsSTJump.three_le_length`, `IsLocalJump.odd_length`,
  `IsSTJump.isShortJump_iff_no_other_neighbor`, `IsShortJump.isLocalJump`,
  `exists_two_components_of_not_preconnected`, `colorable_three_of_degree_le_two`.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2201_11505

open SimpleGraph

/-! ### 1. Walk, `interiorVerts`, `IsInducedPath`, and `IsInducedCycle` API -/

section WalkPathsAPI

variable {V : Type*} {G : SimpleGraph V}

private lemma isChordless_reverse {u v : V} {p : G.Walk u v} (hp : p.IsChordless) :
    p.reverse.IsChordless := by
  rw [Walk.isChordless_iff_forall_mem_edges]; intro x y hx hy hadj
  rw [Walk.support_reverse, List.mem_reverse] at hx hy
  simpa [Walk.edges_reverse] using hp.mem_edges hx hy hadj

/-- Reversing a walk preserves its set of internal vertices. -/
@[simp] lemma interiorVerts_reverse {u v : V} (p : G.Walk u v) :
    interiorVerts p.reverse = interiorVerts p := by
  ext x
  have h2 : p.support.dropLast.tail = p.support.tail.dropLast := by
    cases p.support with | nil => simp | cons _ t => cases t <;> simp
  rw [mem_interiorVerts_iff, mem_interiorVerts_iff, Walk.support_reverse, List.tail_reverse,
    List.dropLast_reverse, List.mem_reverse, h2]

/-- Reversing a walk preserves `IsInducedPath`. -/
lemma isInducedPath_reverse {u v : V} (p : G.Walk u v) :
    IsInducedPath p.reverse ↔ IsInducedPath p := by
  have h : ∀ {a b : V} (q : G.Walk a b), IsInducedPath q → IsInducedPath q.reverse := fun q hq ↦
    isInducedPath_iff.mpr ⟨(isInducedPath_iff.mp hq).1.reverse,
      isChordless_reverse (isInducedPath_iff.mp hq).2⟩
  exact ⟨fun hp ↦ by simpa using h p.reverse hp, h p⟩

/-- Reversing a closed walk preserves `IsInducedCycle`. -/
lemma isInducedCycle_reverse {u : V} (c : G.Walk u u) :
    IsInducedCycle c.reverse ↔ IsInducedCycle c := by
  have h : ∀ {a : V} (q : G.Walk a a), IsInducedCycle q → IsInducedCycle q.reverse := fun q hq ↦
    isInducedCycle_iff.mpr ⟨(isInducedCycle_iff.mp hq).1.reverse,
      isChordless_reverse (isInducedCycle_iff.mp hq).2⟩
  exact ⟨fun hc ↦ by simpa using h c.reverse hc, h c⟩

/-- For a simple path `p`, `x ∈ interiorVerts p` iff `x ∈ p.support` and `x ≠ u, x ≠ v`. -/
lemma mem_interiorVerts_iff_of_isPath {u v x : V} {p : G.Walk u v} (hp : p.IsPath) :
    x ∈ interiorVerts p ↔ x ∈ p.support ∧ x ≠ u ∧ x ≠ v := by
  rw [interiorVerts_eq_of_isPath hp]
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]

/-- Any vertex of a simple path `p` distinct from both endpoints lies in `interiorVerts p`. -/
lemma mem_interiorVerts_of_mem_support_ne {u v x : V} {p : G.Walk u v} (hp : p.IsPath)
    (hx : x ∈ p.support) (hxu : x ≠ u) (hxv : x ≠ v) : x ∈ interiorVerts p :=
  (mem_interiorVerts_iff_of_isPath hp).mpr ⟨hx, hxu, hxv⟩

/-- Every vertex of `w.support` distinct from both endpoints lies in `interiorVerts w`. -/
lemma mem_interiorVerts_of_mem_support_ne_walk {u v x : V} {w : G.Walk u v}
    (hx : x ∈ w.support) (hxu : x ≠ u) (hxv : x ≠ v) : x ∈ interiorVerts w := by
  rw [mem_interiorVerts_iff]; cases w with
  | nil => exact absurd (Walk.mem_support_nil_iff.mp hx) hxu
  | cons _ q =>
    rw [Walk.support_cons, List.mem_cons] at hx; have hxq := hx.resolve_left hxu
    have hconcat : q.support.dropLast ++ [v] = q.support := by simp
    rw [← hconcat, List.mem_append, List.mem_singleton] at hxq
    rw [Walk.support_cons, List.tail_cons]; exact hxq.resolve_right hxv

/-- Every internal vertex of a walk belongs to `p.support`. -/
lemma interiorVerts_subset_support {u v : V} (p : G.Walk u v) :
    interiorVerts p ⊆ {x : V | x ∈ p.support} := fun _ hx ↦ mem_support_of_mem_interiorVerts hx

/-- Any walk between distinct nonadjacent vertices has length at least $2$. -/
lemma two_le_length_of_isInducedPath_of_not_adj {u v : V} (p : G.Walk u v)
    (hne : u ≠ v) (hnadj : ¬ G.Adj u v) : 2 ≤ p.length := by
  by_contra! hlt; rcases (by omega : p.length = 0 ∨ p.length = 1) with h0 | h1
  · exact hne (Walk.eq_of_length_eq_zero h0)
  · exact hnadj (Walk.adj_of_length_eq_one h1)

/-- Every induced path of length at least $2$ has distinct nonadjacent endpoints. -/
lemma IsInducedPath.ne_and_not_adj_of_two_le_length {u v : V} {p : G.Walk u v}
    (hp : IsInducedPath p) (hlen : 2 ≤ p.length) : u ≠ v ∧ ¬ G.Adj u v := by
  rw [isInducedPath_iff] at hp; refine ⟨fun heq ↦ ?_, fun hadj ↦ ?_⟩
  · subst heq; have h0 := Walk.length_eq_zero_iff.mpr (Walk.isPath_iff_nil.mp hp.1); omega
  · have h1 := hp.1.length_eq_one_of_mem_edges
      (hp.2.mem_edges p.start_mem_support p.end_mem_support hadj); omega

/-- Any walk of length at least $2$ has at least one internal vertex. -/
lemma nonempty_interiorVerts_of_two_le_length {u v : V} {p : G.Walk u v}
    (hlen : 2 ≤ p.length) : (interiorVerts p).Nonempty := by
  cases p with | nil => simp at hlen | cons h₁ q => cases q with
    | nil => simp at hlen | cons h₂ r =>
      refine ⟨(Walk.cons h₁ (Walk.cons h₂ r)).snd, ?_⟩
      rw [mem_interiorVerts_iff, Walk.support_cons, List.tail_cons, Walk.support_cons,
        List.dropLast_cons_of_ne_nil (Walk.support_ne_nil r)]; exact List.mem_cons_self

/-- Decomposition of the internal vertices of a walk of length $2$. -/
lemma interiorVerts_length_two {u v : V} {p : G.Walk u v} (hlen : p.length = 2) :
    ∃ a : V, interiorVerts p = {a} ∧ G.Adj u a ∧ G.Adj a v := by
  cases p with | nil => simp at hlen | cons h₁ q => cases q with
    | nil => simp at hlen | cons h₂ r => cases r with | cons _ _ => simp at hlen | nil =>
      exact ⟨_, by ext x; simp [mem_interiorVerts_iff], h₁, h₂⟩

/-- Decomposition of the internal vertices and edges of a simple path of length $3$. -/
lemma interiorVerts_length_three {u v : V} {p : G.Walk u v} (_hp : p.IsPath)
    (hlen : p.length = 3) :
    ∃ a b : V, a ≠ b ∧ a ∈ interiorVerts p ∧ b ∈ interiorVerts p ∧
      interiorVerts p = {a, b} ∧ G.Adj u a ∧ G.Adj a b ∧ G.Adj b v := by
  cases p with | nil => simp at hlen | cons h₁ q => cases q with
    | nil => simp at hlen | cons h₂ r => cases r with
      | nil => simp at hlen | cons h₃ s => cases s with | cons _ _ => simp at hlen | nil =>
        refine ⟨_, _, h₂.ne, ?_, ?_, ?_, h₁, h₂, h₃⟩ <;>
          first | (ext x; simp [mem_interiorVerts_iff]) | simp [mem_interiorVerts_iff]

/-- Shortcutting repeated vertices and chords converts any walk `w : G.Walk u v` into an induced
path `p : G.Walk u v` of at most the same length, supported on `w.support` and with internal
vertices in `interiorVerts w`. -/
theorem exists_isInducedPath_of_walk {u v : V} (w : G.Walk u v) :
    ∃ p : G.Walk u v, IsInducedPath p ∧ p.length ≤ w.length ∧
      {x : V | x ∈ p.support} ⊆ {x : V | x ∈ w.support} ∧
      interiorVerts p ⊆ interiorVerts w := by
  classical
  have hmain : ∀ n : ℕ, ∀ {a b : V} (q : G.Walk a b), q.length = n → ∃ p : G.Walk a b,
      IsInducedPath p ∧ p.length ≤ q.length ∧ ∀ z ∈ p.support, z ∈ q.support := by
    intro n; induction n using Nat.strong_induction_on with | ind n ih =>
    intro a b q hqn; by_cases hpath : q.IsPath
    · by_cases hchord : q.IsChordless
      · exact ⟨q, isInducedPath_iff.mpr ⟨hpath, hchord⟩, le_rfl, fun _ hz ↦ hz⟩
      · rw [Walk.isChordless_iff_forall_mem_edges] at hchord; push Not at hchord
        rcases hchord with ⟨x, y, hx, hy, hadj, hnedge⟩
        have hij_ne : q.support.idxOf x ≠ q.support.idxOf y := fun heq ↦
          hadj.ne (by rw [← q.getVert_support_idxOf hx, ← q.getVert_support_idxOf hy, heq])
        wlog hij : q.support.idxOf x < q.support.idxOf y generalizing x y
        · exact this y x hy hx hadj.symm (Sym2.eq_swap ▸ hnedge) hij_ne.symm (by omega)
        set i := q.support.idxOf x; set j := q.support.idxOf y
        have hj_lt : j < q.length + 1 := q.length_support ▸ List.idxOf_lt_length_of_mem hy
        have hij2 : i + 2 ≤ j := by
          by_contra! hlt; have hji : j = i + 1 := by omega
          have hi_edges : i < q.edges.length := by simpa [hji] using hj_lt
          have hedge := Walk.getElem_edges (p := q) (i := i) hi_edges
          rw [q.getVert_support_idxOf hx, ← hji, q.getVert_support_idxOf hy] at hedge
          exact hnedge (hedge ▸ List.getElem_mem hi_edges)
        let q' : G.Walk a b := ((q.take i).copy rfl (q.getVert_support_idxOf hx)).append
          (Walk.cons hadj ((q.drop j).copy (q.getVert_support_idxOf hy) rfl))
        have hq'len : q'.length < n := by
          have htake : (q.take i).length = i := by simp; omega
          simp only [q', Walk.length_append, Walk.length_copy, Walk.length_cons,
            Walk.drop_length, htake]; omega
        obtain ⟨p, hp, hplen, hpsupp⟩ := ih q'.length hq'len q' rfl
        refine ⟨p, hp, by omega, fun z hz ↦ ?_⟩
        have hz' := hpsupp z hz
        simp only [q', Walk.mem_support_append_iff, Walk.support_copy, Walk.support_cons,
          List.mem_cons, Walk.support_take, Walk.drop_support_eq_support_drop_min] at hz'
        rcases hz' with hz1 | rfl | hz2
        · exact List.take_subset _ _ hz1
        · exact hx
        · exact List.drop_subset _ _ hz2
    · have hlt : q.bypass.length < n := by
        have hle := q.length_bypass_le_length; by_contra! hge
        exact hpath (q.length_le_bypass_length_iff.mp (hqn.symm ▸ hge) ▸ q.bypass_isPath)
      obtain ⟨p, hp, hplen, hpsupp⟩ := ih q.bypass.length hlt q.bypass rfl
      exact ⟨p, hp, by omega, fun z hz ↦ q.support_bypass_subset_support (hpsupp z hz)⟩
  obtain ⟨p, hp, hplen, hpsupp⟩ := hmain w.length w rfl
  refine ⟨p, hp, hplen, fun z hz ↦ hpsupp z hz, fun z hz ↦ ?_⟩
  obtain ⟨hzp, hzu, hzv⟩ := (mem_interiorVerts_iff_of_isPath (isInducedPath_iff.mp hp).1).mp hz
  exact mem_interiorVerts_of_mem_support_ne_walk (hpsupp z hzp) hzu hzv

/-- Two distinct nonadjacent vertices `u, v` joined via adjacent vertices `a, b ∈ S` connected in
`G.induce S` are joined by an induced path of length at least $2$ with interior in `S`. -/
lemma exists_isInducedPath_interior_subset (S : Set V) {u v : V} (hne : u ≠ v)
    (hnadj : ¬ G.Adj u v) {a b : V} (ha : a ∈ S) (hb : b ∈ S) (hua : G.Adj u a)
    (hbv : G.Adj b v) (hreach : (G.induce S).Reachable ⟨a, ha⟩ ⟨b, hb⟩) :
    ∃ p : G.Walk u v, IsInducedPath p ∧ 2 ≤ p.length ∧ interiorVerts p ⊆ S := by
  obtain ⟨q⟩ := hreach
  have ha_eq : (Embedding.induce (G := G) S).toHom ⟨a, ha⟩ = a := rfl
  have hb_eq : (Embedding.induce (G := G) S).toHom ⟨b, hb⟩ = b := rfl
  let q' : G.Walk a b := (q.map (Embedding.induce (G := G) S).toHom).copy ha_eq hb_eq
  let w : G.Walk u v := Walk.cons hua (q'.concat hbv)
  have hw_int : interiorVerts w ⊆ S := by
    intro x hx
    rw [mem_interiorVerts_iff, Walk.support_cons, List.tail_cons, Walk.support_concat,
      List.dropLast_concat] at hx
    dsimp only [q'] at hx; rw [Walk.support_copy, Walk.support_map, List.mem_map] at hx
    rcases hx with ⟨y, _, rfl⟩; exact y.2
  obtain ⟨p, hp, _, _, hpint⟩ := exists_isInducedPath_of_walk w
  exact ⟨p, hp, two_le_length_of_isInducedPath_of_not_adj p hne hnadj, hpint.trans hw_int⟩

private lemma snd_eq_of_adj_of_minimal_walk {T₁ T₂ S : Set V} {u v w x : V}
    {p : G.Walk u v} (hp : p.IsPath)
    (hmin : ∀ (u' v' : V) (p' : G.Walk u' v'),
      u' ∈ T₁ → v' ∈ T₂ → interiorVerts p' ⊆ S → p.length ≤ p'.length)
    (hw : w ∈ T₁) (hv : v ∈ T₂) (hint : interiorVerts p ⊆ S)
    (hx : x ∈ interiorVerts p) (hwx : G.Adj w x) : x = p.snd := by
  classical
  by_contra hxsnd
  obtain ⟨hxsupp, hxu, _⟩ := (mem_interiorVerts_iff_of_isPath hp).mp hx
  let q₁ := p.takeUntil x hxsupp; let q₂ := p.dropUntil x hxsupp
  have hspec : q₁.append q₂ = p := p.take_spec hxsupp
  have hlen : q₁.length + q₂.length = p.length := by rw [← Walk.length_append, hspec]
  have hq₁pos : 1 ≤ q₁.length := by
    by_contra! h0; exact hxu (Walk.eq_of_length_eq_zero (by omega : q₁.length = 0)).symm
  have hq₁ne1 : q₁.length ≠ 1 := fun h1 ↦ by
    have hsnd : p.snd = q₁.getVert 1 := by
      have happ := Walk.getVert_append' q₁ q₂ 1; rwa [hspec, h1] at happ
    exact hxsnd (hsnd.trans (by rw [← h1, Walk.getVert_length])).symm
  have hp'int : interiorVerts (Walk.cons hwx q₂) ⊆ S := by
    intro y hy; rw [mem_interiorVerts_iff, Walk.support_cons, List.tail_cons] at hy
    have hyq₂ : y ∈ q₂.support := List.dropLast_subset _ hy
    have hyv : y ≠ v := by
      rintro rfl; have hnd := (hp.dropUntil hxsupp).support_nodup
      rw [← (by simp : q₂.support.dropLast ++ [y] = q₂.support), List.nodup_append] at hnd
      exact hnd.2.2 y hy y (List.mem_singleton_self y) rfl
    have hyu : y ≠ u := (em (y = x)).elim (fun h ↦ h ▸ hxu)
      fun h ↦ ((hspec ▸ hp).ne_of_mem_support_of_append h q₁.start_mem_support hyq₂).symm
    exact hint (mem_interiorVerts_of_mem_support_ne hp
      (Walk.support_dropUntil_subset_support p hxsupp hyq₂) hyu hyv)
  have hle := hmin w v (Walk.cons hwx q₂) hw hv hp'int; rw [Walk.length_cons] at hle; omega

/-- Minimal-length induced path between two anticomplete disjoint sets `T₁, T₂` joined through a
connected subgraph `G.induce S`: any vertex of `T₁ \ {u}` adjacent to an internal vertex of `p`
can only be adjacent to `p.snd`, and symmetrically for `T₂ \ {v}` and `p.penultimate`. -/
lemma exists_isInducedPath_between_sets_min {T₁ T₂ S : Set V} (hd₁₂ : Disjoint T₁ T₂)
    (hanti : ∀ x ∈ T₁, ∀ y ∈ T₂, ¬ G.Adj x y) {u₀ v₀ a b : V} (hu₀ : u₀ ∈ T₁)
    (hv₀ : v₀ ∈ T₂) (ha : a ∈ S) (hb : b ∈ S) (hua : G.Adj u₀ a) (hbv : G.Adj b v₀)
    (hreach : (G.induce S).Reachable ⟨a, ha⟩ ⟨b, hb⟩) :
    ∃ u ∈ T₁, ∃ v ∈ T₂, ∃ p : G.Walk u v, IsInducedPath p ∧ 2 ≤ p.length ∧
      interiorVerts p ⊆ S ∧
      (∀ w ∈ T₁, w ≠ u → ∀ x ∈ interiorVerts p, G.Adj w x → x = p.snd) ∧
      (∀ w ∈ T₂, w ≠ v → ∀ x ∈ interiorVerts p, G.Adj w x → x = p.penultimate) := by
  let L : Set ℕ := {n : ℕ | ∃ (u v : V) (p : G.Walk u v),
    u ∈ T₁ ∧ v ∈ T₂ ∧ interiorVerts p ⊆ S ∧ p.length = n}
  have hL : L.Nonempty := by
    obtain ⟨p₀, _, _, hp₀int⟩ := exists_isInducedPath_interior_subset S
      (fun (h : u₀ = v₀) ↦ Set.disjoint_left.mp hd₁₂ hu₀ (h ▸ hv₀))
      (hanti u₀ hu₀ v₀ hv₀) ha hb hua hbv hreach
    exact ⟨p₀.length, u₀, v₀, p₀, hu₀, hv₀, hp₀int, rfl⟩
  obtain ⟨u, v, p₀, hu, hv, hp₀int, hlen₀⟩ := Nat.sInf_mem hL
  obtain ⟨p, hp, hplen, _, hpint⟩ := exists_isInducedPath_of_walk p₀
  have hint : interiorVerts p ⊆ S := hpint.trans hp₀int
  have hmin : ∀ (u' v' : V) (p' : G.Walk u' v'),
      u' ∈ T₁ → v' ∈ T₂ → interiorVerts p' ⊆ S → p.length ≤ p'.length := fun u' v' p' hu' hv' hi ↦
    (hplen.trans hlen₀.le).trans (Nat.sInf_le ⟨u', v', p', hu', hv', hi, rfl⟩)
  have htwo : 2 ≤ p.length := two_le_length_of_isInducedPath_of_not_adj p
    (fun (h : u = v) ↦ Set.disjoint_left.mp hd₁₂ hu (h ▸ hv)) (hanti u hu v hv)
  have hpath : p.IsPath := (isInducedPath_iff.mp hp).1
  refine ⟨u, hu, v, hv, p, hp, htwo, hint,
    fun w hw _ x hx hwx ↦ snd_eq_of_adj_of_minimal_walk hpath hmin hw hv hint hx hwx, ?_⟩
  intro w hw _ x hx hwx
  have hmin_rev : ∀ (u' v' : V) (p' : G.Walk u' v'),
      u' ∈ T₂ → v' ∈ T₁ → interiorVerts p' ⊆ S → p.reverse.length ≤ p'.length :=
    fun u' v' p' hu' hv' hi ↦ by simpa using hmin v' u' p'.reverse hv' hu' (by simpa using hi)
  simpa [Walk.snd_reverse] using snd_eq_of_adj_of_minimal_walk hpath.reverse hmin_rev hw hu
    (by simpa using hint) (by simpa using hx) hwx

/-- When vertices of `S` each have at most one neighbor in `T₁` and at most one neighbor in `T₂`,
a minimal-length induced path between `T₁` and `T₂` through `S` has no edge from `T₁ \ {u}` or
`T₂ \ {v}` to its interior. -/
lemma exists_isInducedPath_between_sets {T₁ T₂ S : Set V} (hd₁₂ : Disjoint T₁ T₂)
    (hanti : ∀ x ∈ T₁, ∀ y ∈ T₂, ¬ G.Adj x y)
    (huniq₁ : ∀ x ∈ S, ∀ y₁ ∈ T₁, ∀ y₂ ∈ T₁, G.Adj x y₁ → G.Adj x y₂ → y₁ = y₂)
    (huniq₂ : ∀ x ∈ S, ∀ y₁ ∈ T₂, ∀ y₂ ∈ T₂, G.Adj x y₁ → G.Adj x y₂ → y₁ = y₂)
    {u₀ v₀ a b : V} (hu₀ : u₀ ∈ T₁) (hv₀ : v₀ ∈ T₂) (ha : a ∈ S) (hb : b ∈ S)
    (hua : G.Adj u₀ a) (hbv : G.Adj b v₀)
    (hreach : (G.induce S).Reachable ⟨a, ha⟩ ⟨b, hb⟩) :
    ∃ u ∈ T₁, ∃ v ∈ T₂, ∃ p : G.Walk u v, IsInducedPath p ∧ 2 ≤ p.length ∧
      interiorVerts p ⊆ S ∧
      (∀ w ∈ T₁, w ≠ u → ∀ x ∈ interiorVerts p, ¬ G.Adj w x) ∧
      (∀ w ∈ T₂, w ≠ v → ∀ x ∈ interiorVerts p, ¬ G.Adj w x) := by
  obtain ⟨u, hu, v, hv, p, hp, htwo, hint, hmin₁, hmin₂⟩ :=
    exists_isInducedPath_between_sets_min hd₁₂ hanti hu₀ hv₀ ha hb hua hbv hreach
  have hnotnil : ¬ p.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
  refine ⟨u, hu, v, hv, p, hp, htwo, hint, ?_, ?_⟩
  · intro w hw hwu x hx hwx; obtain rfl := hmin₁ w hw hwu x hx hwx
    exact hwu (huniq₁ p.snd (hint hx) w hw u hu hwx.symm (p.adj_snd hnotnil).symm)
  · intro w hw hwv x hx hwx; obtain rfl := hmin₂ w hw hwv x hx hwx
    exact hwv (huniq₂ p.penultimate (hint hx) w hw v hv hwx.symm (p.adj_penultimate hnotnil))

end WalkPathsAPI

/-! ### 2. Cycle-Gluing and Pentagraph Tools -/

section CycleGluingAndPentagraphs

variable {V : Type*} {G : SimpleGraph V}

/-- Gluing two internally anticomplete induced paths `P, Q : G.Walk u v` of length at least $2$
produces an induced cycle `P.append Q.reverse` of length `P.length + Q.length`. -/
lemma isInducedCycle_append_reverse {u v : V} {P Q : G.Walk u v} (hP : IsInducedPath P)
    (hQ : IsInducedPath Q) (hP2 : 2 ≤ P.length) (hQ2 : 2 ≤ Q.length)
    (hanti : IsAnticomplete G (interiorVerts P) (interiorVerts Q)) :
    IsInducedCycle (P.append Q.reverse) ∧ (P.append Q.reverse).length = P.length + Q.length := by
  have hP' := isInducedPath_iff.mp hP
  have hQr'' := isInducedPath_iff.mp ((isInducedPath_reverse Q).mpr hQ)
  have hdisj : P.support.tail.Disjoint Q.reverse.support.tail := by
    rw [List.disjoint_left]; intro x hxP hxQ
    have hxu : x ≠ u := fun h ↦ hP'.1.start_notMem_tail_support (h ▸ hxP)
    have hxv : x ≠ v := fun h ↦ hQr''.1.start_notMem_tail_support (h ▸ hxQ)
    exact Set.disjoint_left.mp (isAnticomplete_iff.mp hanti).1
      (mem_interiorVerts_of_mem_support_ne hP'.1 (List.mem_of_mem_tail hxP) hxu hxv)
      (interiorVerts_reverse Q ▸
        mem_interiorVerts_of_mem_support_ne hQr''.1 (List.mem_of_mem_tail hxQ) hxv hxu)
  have hcyc := Walk.IsPath.isCycle_append hP'.1 hQr''.1 hdisj (Or.inl (by omega))
  have hchord : (P.append Q.reverse).IsChordless := by
    rw [Walk.isChordless_iff_forall_mem_edges]
    have hcross : ∀ {a b : V}, a ∈ P.support → a ∉ Q.reverse.support →
        b ∉ P.support → b ∈ Q.reverse.support → G.Adj a b → False := fun haP haQ hbP hbQ hadj ↦
      (isAnticomplete_iff.mp hanti).2 (mem_interiorVerts_of_mem_support_ne hP'.1 haP
        (by rintro rfl; exact haQ Q.reverse.end_mem_support)
        (by rintro rfl; exact haQ Q.reverse.start_mem_support)) (interiorVerts_reverse Q ▸
        mem_interiorVerts_of_mem_support_ne hQr''.1 hbQ
          (by rintro rfl; exact hbP P.end_mem_support)
          (by rintro rfl; exact hbP P.start_mem_support)) hadj
    intro x y hx hy hadj
    rw [Walk.mem_support_append_iff] at hx hy; rw [Walk.edges_append, List.mem_append]
    by_cases hxP : x ∈ P.support <;> by_cases hyP : y ∈ P.support
    · exact Or.inl (hP'.2.mem_edges hxP hyP hadj)
    · exact (em (x ∈ Q.reverse.support)).elim
        (fun hxQ ↦ Or.inr (hQr''.2.mem_edges hxQ (hy.resolve_left hyP) hadj))
        (fun hxQ ↦ False.elim (hcross hxP hxQ hyP (hy.resolve_left hyP) hadj))
    · exact (em (y ∈ Q.reverse.support)).elim
        (fun hyQ ↦ Or.inr (hQr''.2.mem_edges (hx.resolve_left hxP) hyQ hadj))
        (fun hyQ ↦ False.elim (hcross hyP hyQ hxP (hx.resolve_left hxP) hadj.symm))
    · exact Or.inr (hQr''.2.mem_edges (hx.resolve_left hxP) (hy.resolve_left hyP) hadj)
  exact ⟨isInducedCycle_iff.mpr ⟨hcyc, hchord⟩, by simp⟩

/-- In a pentagraph, gluing two internally anticomplete induced paths `P, Q : G.Walk u v` of
length at least $2$ with `6 ≤ P.length + Q.length` produces a sum of lengths that is even. -/
lemma IsPentagraph.even_length_add_of_isInducedPath (hG : IsPentagraph G) {u v : V}
    {P Q : G.Walk u v} (hP : IsInducedPath P) (hQ : IsInducedPath Q) (hP2 : 2 ≤ P.length)
    (hQ2 : 2 ≤ Q.length) (h6 : 6 ≤ P.length + Q.length)
    (hanti : IsAnticomplete G (interiorVerts P) (interiorVerts Q)) :
    Even (P.length + Q.length) := by
  obtain ⟨hc, hlen⟩ := isInducedCycle_append_reverse hP hQ hP2 hQ2 hanti
  simpa [hlen] using hG.even_length_of_isInducedCycle_of_six_le hc (by omega)

/-- In a pentagraph, gluing two internally anticomplete induced paths `P, Q : G.Walk u v` of
length at least $2$ whose lengths sum to an odd number forces `P.length + Q.length = 5`. -/
lemma IsPentagraph.length_add_eq_five_of_odd (hG : IsPentagraph G) {u v : V}
    {P Q : G.Walk u v} (hP : IsInducedPath P) (hQ : IsInducedPath Q) (hP2 : 2 ≤ P.length)
    (hQ2 : 2 ≤ Q.length) (hodd : Odd (P.length + Q.length))
    (hanti : IsAnticomplete G (interiorVerts P) (interiorVerts Q)) :
    P.length + Q.length = 5 := by
  obtain ⟨hc, hlen⟩ := isInducedCycle_append_reverse hP hQ hP2 hQ2 hanti
  have h5 := hG.length_eq_five_of_isInducedCycle_of_odd hc (by simpa [hlen] using hodd); omega

/-- A pentagraph is triangle-free: two vertices with a common neighbor are nonadjacent. -/
lemma IsPentagraph.not_adj_of_commonNeighbor (hG : IsPentagraph G) {x y z : V}
    (hxy : G.Adj x y) (hyz : G.Adj y z) : ¬ G.Adj x z := by
  intro hxz
  let c : G.Walk x x := Walk.cons hxy (Walk.cons hyz (Walk.cons hxz.symm Walk.nil))
  have hc : c.IsCycle := by
    rw [Walk.cons_isCycle_iff]
    exact ⟨by simp [hxy.ne.symm, hyz.ne, hxz.ne.symm], by simp [hxy.ne.symm, hyz.ne, hxz.ne]⟩
  have h5 := hG.five_le_length_of_isCycle hc; simp [c] at h5

/-- In a pentagraph, two distinct vertices have at most one common neighbor. -/
lemma IsPentagraph.eq_of_two_commonNeighbors (hG : IsPentagraph G) {u v x y : V}
    (hne : u ≠ v) (hxu : G.Adj x u) (hxv : G.Adj x v) (hyu : G.Adj y u) (hyv : G.Adj y v) :
    x = y := by
  by_contra hxy
  let c : G.Walk u u :=
    Walk.cons hxu.symm (Walk.cons hxv (Walk.cons hyv.symm (Walk.cons hyu Walk.nil)))
  have hc : c.IsCycle := by
    rw [Walk.cons_isCycle_iff]
    exact ⟨by simp [hxv.ne, hxy, hxu.ne, hyv.ne.symm, hne.symm, hyu.ne],
      by simp [hne, hxy, hxu.ne.symm, hyu.ne.symm]⟩
  have h5 := hG.five_le_length_of_isCycle hc; simp [c] at h5

private lemma isCycle_exists_odd_isCycle_lt_of_not_isChordless {u : V} {c : G.Walk u u}
    (hc : c.IsCycle) (hodd : Odd c.length) (hnc : ¬ c.IsChordless) :
    ∃ (v : V) (d : G.Walk v v), d.IsCycle ∧ Odd d.length ∧ d.length < c.length := by
  classical
  rw [Walk.isChordless_iff_forall_mem_edges] at hnc; push Not at hnc
  rcases hnc with ⟨x, y, hx, hy, hadj, hnedge⟩
  let c' := c.rotate x hx; have hlen' : c'.length = c.length := Walk.length_rotate c x hx
  have hy' : y ∈ c'.support := by
    rw [← Walk.cons_tail_support c, List.mem_cons] at hy
    exact List.mem_of_mem_tail ((Walk.support_rotate c x hx).mem_iff.mpr
      (hy.elim (fun h ↦ h ▸ c.end_mem_tail_support hc.not_nil) id))
  have hnedge' : s(x, y) ∉ c'.edges := by rwa [(Walk.rotate_edges c x hx).mem_iff]
  let p₁ := c'.takeUntil y hy'; let p₂ := c'.dropUntil y hy'
  have hspec : p₁.append p₂ = c' := c'.take_spec hy'
  have hsum : p₁.length + p₂.length = c'.length := by rw [← Walk.length_append, hspec]
  have hlen2 : ∀ {a b : V} (p : G.Walk a b), G.Adj a b → s(a, b) ∉ p.edges → 2 ≤ p.length := by
    intro a b p hab hne; by_contra! hlt
    rcases (by omega : p.length = 0 ∨ p.length = 1) with h0 | h1
    · exact hab.ne (Walk.eq_of_length_eq_zero h0)
    · have hed := p.mk_start_snd_mem_edges (Walk.not_nil_iff_lt_length.mpr (by omega))
      rw [(by simpa [h1] using p.getVert_length : p.snd = b)] at hed; exact hne hed
  have hp₁2 : 2 ≤ p₁.length := hlen2 p₁ hadj
    fun h ↦ hnedge' (by rw [← hspec, Walk.edges_append]; exact List.mem_append_left _ h)
  have hp₂2 : 2 ≤ p₂.length := hlen2 p₂ hadj.symm fun h ↦ hnedge'
    (by rw [← hspec, Walk.edges_append]; exact List.mem_append_right _ (Sym2.eq_swap ▸ h))
  rcases Nat.even_or_odd p₁.length with hp₁_even | hp₁_odd
  · obtain ⟨v, d, hd, hdodd, hdle, _⟩ := Walk.exists_isCycle_odd_length_le
      (w := Walk.cons hadj.symm p₁) (by rw [Walk.length_cons]; exact hp₁_even.add_one)
    exact ⟨v, d, hd, hdodd, by rw [Walk.length_cons] at hdle; omega⟩
  · have hp₂_even : Even p₂.length := by
      obtain ⟨a, ha⟩ := hp₁_odd; obtain ⟨b, hb⟩ := hlen'.symm ▸ hodd; exact ⟨b - a, by omega⟩
    obtain ⟨v, d, hd, hdodd, hdle, _⟩ := Walk.exists_isCycle_odd_length_le
      (w := Walk.cons hadj p₂) (by rw [Walk.length_cons]; exact hp₂_even.add_one)
    exact ⟨v, d, hd, hdodd, by rw [Walk.length_cons] at hdle; omega⟩

/-- Every cycle of length $5$ in a pentagraph is an induced cycle. -/
lemma IsPentagraph.isInducedCycle_eq_five_of_isCycle_five (hG : IsPentagraph G) {u : V}
    {c : G.Walk u u} (hc : c.IsCycle) (hlen : c.length = 5) : IsInducedCycle c := by
  rw [isInducedCycle_iff]; refine ⟨hc, ?_⟩; by_contra hnc
  obtain ⟨_, d, hd, _, hdlt⟩ :=
    isCycle_exists_odd_isCycle_lt_of_not_isChordless hc (hlen ▸ by decide) hnc
  have h5 := hG.five_le_length_of_isCycle hd; omega

private lemma isFiveHole_of_isInducedCycle_five {u : V} {c : G.Walk u u}
    (hc : IsInducedCycle c) (hlen : c.length = 5) :
    IsFiveHole G {x : V | x ∈ c.support} := by
  rw [isInducedCycle_iff] at hc
  let C : Set V := {x : V | x ∈ c.support}
  let f : Fin 5 → C := fun i ↦ ⟨c.getVert i.val, c.getVert_mem_support i.val⟩
  have hinj : ∀ {a b : Fin 5}, c.getVert a.val = c.getVert b.val → a = b := fun {a b} heq ↦
    Fin.ext (hc.1.getVert_injOn' (by rw [hlen]; exact Nat.le_sub_one_of_lt a.isLt)
      (by rw [hlen]; exact Nat.le_sub_one_of_lt b.isLt) heq)
  have hbij : Function.Bijective f := by
    refine ⟨fun i j hij ↦ hinj (congrArg Subtype.val hij), ?_⟩
    rintro ⟨x, hx⟩; obtain ⟨i, rfl, hile⟩ := Walk.mem_support_iff_exists_getVert.mp hx
    by_cases hi5 : i < 5
    · exact ⟨⟨i, hi5⟩, rfl⟩
    · exact ⟨0, Subtype.ext (by
        dsimp [f]; rw [show i = 5 by omega, ← hlen, Walk.getVert_length, Walk.getVert_zero])⟩
  have hsucc : ∀ a : Fin 5, G.Adj (c.getVert a.val) (c.getVert (a + 1).val) := by
    intro a; by_cases ha4 : a = 4
    · subst ha4; simpa [Walk.penultimate, hlen] using c.adj_penultimate hc.1.not_nil
    · have ha4' : a.val < 4 := by
        have := a.isLt; have : a.val ≠ 4 := fun h ↦ ha4 (Fin.ext h); omega
      rw [Fin.val_add, Fin.val_one, Nat.mod_eq_of_lt (by omega)]
      exact c.adj_getVert_succ (by omega)
  have hcyc_succ : ∀ a : Fin 5, (cycleGraph 5).Adj a (a + 1) := by decide
  have hcyc_adj : ∀ a b : Fin 5, (cycleGraph 5).Adj a b → a = b + 1 ∨ b = a + 1 := by decide
  have iso : cycleGraph 5 ≃g G.induce C :=
    { Equiv.ofBijective f hbij with
      map_rel_iff' := by
        intro i j; refine ⟨fun hij ↦ ?_, fun hij ↦ ?_⟩
        · have hedge := hc.2.mem_edges
            (c.getVert_mem_support i.val) (c.getVert_mem_support j.val) hij
          obtain ⟨k, hk, he⟩ := (Walk.mk_mem_edges_iff_exists c).mp hedge
          let k₀ : Fin 5 := ⟨k, hlen ▸ hk⟩
          have hk1 : c.getVert (k₀ + 1).val = c.getVert (k + 1) := by
            by_cases hk4 : k = 4
            · rw [show k₀ + 1 = 0 by exact Fin.ext (by simp [k₀, hk4]), Fin.val_zero,
                Walk.getVert_zero, hk4, show 4 + 1 = c.length by omega, Walk.getVert_length]
            · have hk4' : k < 4 := by have : k < 5 := hlen ▸ hk; omega
              rw [Fin.val_add, Fin.val_one, show k₀.val = k from rfl, Nat.mod_eq_of_lt (by omega)]
          have hstep : ∀ a b : Fin 5, c.getVert k = c.getVert a.val →
              c.getVert (k + 1) = c.getVert b.val → (cycleGraph 5).Adj a b := fun a b hka hkb ↦ by
            rw [hinj (show c.getVert a.val = c.getVert k₀.val from hka.symm),
              hinj (hkb.symm.trans hk1.symm)]
            exact hcyc_succ k₀
          rcases Sym2.eq_iff.mp he with ⟨hki, hkj⟩ | ⟨hkj, hki⟩
          · exact hstep i j hki hkj
          · exact (hstep j i hkj hki).symm
        · rcases hcyc_adj i j hij with rfl | rfl
          · exact (hsucc j).symm
          · exact hsucc i }
  exact isFiveHole_iff.mpr ⟨iso.symm⟩

/-- Every non-bipartite pentagraph contains a hole of length $5$. -/
theorem IsPentagraph.exists_fiveHole_of_not_isBipartite (hG : IsPentagraph G)
    (hnb : ¬ G.IsBipartite) : ∃ C : Set V, IsFiveHole G C := by
  obtain ⟨u, c, hc, hodd, heq⟩ := SimpleGraph.exists_eoddGirth_eq_length hnb
  have hchord : c.IsChordless := by
    by_contra hnc
    obtain ⟨_, d, hd, hdodd, hdlt⟩ := isCycle_exists_odd_isCycle_lt_of_not_isChordless hc hodd hnc
    have hle : G.eoddGirth ≤ d.length := hd.eoddGirth_le_length hdodd; rw [heq] at hle
    exact not_lt_of_ge (ENat.natCast_le_natCast.mp hle) hdlt
  have hcind : IsInducedCycle c := isInducedCycle_iff.mpr ⟨hc, hchord⟩
  refine ⟨{x : V | x ∈ c.support}, isFiveHole_of_isInducedCycle_five hcind ?_⟩
  exact hG.length_eq_five_of_isInducedCycle_of_odd hcind hodd

private lemma cycleGraph5_commonNeighbor {i j : Fin 5} (hne : i ≠ j)
    (hnadj : ¬ (cycleGraph 5).Adj i j) :
    ∃ k : Fin 5, (cycleGraph 5).Adj i k ∧ (cycleGraph 5).Adj k j := by
  revert i j hne hnadj; decide

/-- In a pentagraph, no vertex outside a $5$-hole `C` has more than one neighbor in `C`. -/
lemma IsPentagraph.unique_neighbor_in_fiveHole (hG : IsPentagraph G) {C : Set V}
    (hC : IsFiveHole G C) {v x y : V} (hv : v ∉ C) (hx : x ∈ C) (hy : y ∈ C)
    (hvx : G.Adj v x) (hvy : G.Adj v y) : x = y := by
  by_contra hxy; obtain ⟨e⟩ := isFiveHole_iff.mp hC
  let i := e ⟨x, hx⟩; let j := e ⟨y, hy⟩
  have hij : i ≠ j := fun h ↦ hxy (congrArg Subtype.val (e.injective h))
  by_cases hadj : (cycleGraph 5).Adj i j
  · exact hG.not_adj_of_commonNeighbor hvx (e.map_adj_iff.mp hadj) hvy
  · obtain ⟨k, hik, hkj⟩ := cycleGraph5_commonNeighbor hij hadj
    have hzx : G.Adj (e.symm k).1 x := by
      simpa using e.symm.map_adj_iff.mpr (by simpa [i] using hik.symm :
        (cycleGraph 5).Adj k (e ⟨x, hx⟩))
    have hzy : G.Adj (e.symm k).1 y := by
      simpa using e.symm.map_adj_iff.mpr (by simpa [j] using hkj :
        (cycleGraph 5).Adj k (e ⟨y, hy⟩))
    exact hv (hG.eq_of_two_commonNeighbors hxy hvx hvy hzx hzy ▸ (e.symm k).2)

end CycleGluingAndPentagraphs

/-! ### 3. Five-Hole Numbering and Jump Basics -/

section FiveHoleJumps

variable {V : Type*} {G : SimpleGraph V}

/-- Cyclic ordering of a $5$-hole `C` as an equivalence `Fin 5 ≃ C` preserving adjacency from
`SimpleGraph.cycleGraph 5`. -/
lemma fiveHole_cycle_order {C : Set V} (hC : IsFiveHole G C) :
    ∃ e : Fin 5 ≃ C, ∀ i j : Fin 5, G.Adj (e i).1 (e j).1 ↔ (cycleGraph 5).Adj i j := by
  obtain ⟨e⟩ := isFiveHole_iff.mp hC; exact ⟨e.symm.toEquiv, fun i j ↦ e.symm.map_adj_iff⟩

private lemma isInducedPath_two {u a v : V} (hua : G.Adj u a) (hav : G.Adj a v)
    (hne : u ≠ v) (hnuv : ¬ G.Adj u v) :
    IsInducedPath (Walk.cons hua (Walk.cons hav Walk.nil)) := by
  rw [isInducedPath_iff]; refine ⟨by simp [hua.ne, hav.ne, hne],
    Walk.isChordless_iff_forall_mem_edges.mpr fun x y hx hy hadj ↦ ?_⟩
  simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
    or_false] at hx hy
  simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false,
    Sym2.eq_iff]
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    (try exact absurd rfl hadj.ne) <;> (try exact absurd hadj hnuv) <;>
    (try exact absurd hadj.symm hnuv) <;> simp

private lemma isInducedPath_three {u a b v : V} (hua : G.Adj u a) (hab : G.Adj a b)
    (hbv : G.Adj b v) (hne : u ≠ v) (hub : u ≠ b) (hav : a ≠ v)
    (hnuv : ¬ G.Adj u v) (hnub : ¬ G.Adj u b) (hnav : ¬ G.Adj a v) :
    IsInducedPath (Walk.cons hua (Walk.cons hab (Walk.cons hbv Walk.nil))) := by
  rw [isInducedPath_iff]; refine ⟨by simp [hua.ne, hab.ne, hbv.ne, hne, hub, hav],
    Walk.isChordless_iff_forall_mem_edges.mpr fun x y hx hy hadj ↦ ?_⟩
  simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
    or_false] at hx hy
  simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false,
    Sym2.eq_iff]
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
    (try exact absurd rfl hadj.ne) <;> (try exact absurd hadj hnuv) <;>
    (try exact absurd hadj.symm hnuv) <;> (try exact absurd hadj hnub) <;>
    (try exact absurd hadj.symm hnub) <;> (try exact absurd hadj hnav) <;>
    (try exact absurd hadj.symm hnav) <;> simp

private lemma cycleGraph5_jump_vertices {i j : Fin 5} (hne : i ≠ j)
    (hnadj : ¬ (cycleGraph 5).Adj i j) :
    ∃ k a b : Fin 5, k ≠ i ∧ k ≠ j ∧ a ≠ i ∧ a ≠ j ∧ b ≠ i ∧ b ≠ j ∧ a ≠ b ∧
      a ≠ k ∧ b ≠ k ∧ (cycleGraph 5).Adj i k ∧ (cycleGraph 5).Adj k j ∧
      (cycleGraph 5).Adj i a ∧ (cycleGraph 5).Adj a b ∧ (cycleGraph 5).Adj b j ∧
      ¬ (cycleGraph 5).Adj i b ∧ ¬ (cycleGraph 5).Adj a j := by
  revert i j hne hnadj; decide

private lemma isFiveHole_two_paths {C : Set V} (hC : IsFiveHole G C) {s t : V}
    (hs : s ∈ C) (ht : t ∈ C) (hne : s ≠ t) (hnadj : ¬ G.Adj s t) :
    ∃ (c a b : V) (R Q : G.Walk s t),
      c ∈ C ∧ a ∈ C ∧ b ∈ C ∧ c ≠ s ∧ c ≠ t ∧ a ≠ s ∧ a ≠ t ∧ b ≠ s ∧ b ≠ t ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ G.Adj c s ∧ G.Adj c t ∧
      IsInducedPath R ∧ R.length = 2 ∧ interiorVerts R = {c} ∧
      IsInducedPath Q ∧ Q.length = 3 ∧ interiorVerts Q = {a, b} := by
  obtain ⟨e⟩ := isFiveHole_iff.mp hC; let i := e ⟨s, hs⟩; let j := e ⟨t, ht⟩
  have hij : i ≠ j := fun h ↦ hne (congrArg Subtype.val (e.injective h))
  have hnij : ¬ (cycleGraph 5).Adj i j := fun h ↦ hnadj (e.map_adj_iff.mp h)
  obtain ⟨k, x, y, hki, hkj, hxi, hxj, hyi, hyj, hxy, hxk, hyk,
      hik, hkj_adj, hix, hxy_adj, hyj_adj, hnib, hnaj⟩ := cycleGraph5_jump_vertices hij hnij
  let c := (e.symm k).1; let a := (e.symm x).1; let b := (e.symm y).1
  have hval_ne : ∀ {p q : Fin 5}, p ≠ q → (e.symm p).1 ≠ (e.symm q).1 :=
    fun h heq ↦ h (e.symm.injective (Subtype.ext heq))
  have hes : (e.symm i).1 = s := congrArg Subtype.val (e.symm_apply_apply ⟨s, hs⟩)
  have het : (e.symm j).1 = t := congrArg Subtype.val (e.symm_apply_apply ⟨t, ht⟩)
  have hadj_sc : G.Adj s c := by simpa [c, i, hes] using e.symm.map_adj_iff.mpr hik
  have hadj_ct : G.Adj c t := by simpa [c, j, het] using e.symm.map_adj_iff.mpr hkj_adj
  have hadj_sa : G.Adj s a := by simpa [a, i, hes] using e.symm.map_adj_iff.mpr hix
  have hadj_ab : G.Adj a b := e.symm.map_adj_iff.mpr hxy_adj
  have hadj_bt : G.Adj b t := by simpa [b, j, het] using e.symm.map_adj_iff.mpr hyj_adj
  have hn_sb : ¬ G.Adj s b := fun h ↦ hnib (e.symm.map_adj_iff.mp (by simpa [b, hes] using h))
  have hn_at : ¬ G.Adj a t := fun h ↦ hnaj (e.symm.map_adj_iff.mp (by simpa [a, het] using h))
  have hsb_ne : s ≠ b := (hes ▸ hval_ne hyi).symm; have hat_ne : a ≠ t := het ▸ hval_ne hxj
  let R := Walk.cons hadj_sc (Walk.cons hadj_ct Walk.nil)
  let Q := Walk.cons hadj_sa (Walk.cons hadj_ab (Walk.cons hadj_bt Walk.nil))
  exact ⟨c, a, b, R, Q, (e.symm k).2, (e.symm x).2, (e.symm y).2,
    hes ▸ hval_ne hki, het ▸ hval_ne hkj, hes ▸ hval_ne hxi, hat_ne,
    hsb_ne.symm, het ▸ hval_ne hyj, hval_ne hxy, hval_ne hxk, hval_ne hyk,
    hadj_sc.symm, hadj_ct, isInducedPath_two hadj_sc hadj_ct hne hnadj, rfl,
    by ext z; simp [R, mem_interiorVerts_iff],
    isInducedPath_three hadj_sa hadj_ab hadj_bt hne hsb_ne hat_ne hnadj hn_sb hn_at, rfl,
    by ext z; simp [Q, mem_interiorVerts_iff]⟩

private lemma isLocalJumpAcross_of_no_other_neighbor {C : Set V} {c s t : V} {P : G.Walk s t}
    (hP : IsSTJump G C P) (hcC : c ∈ C) (hcs : G.Adj c s) (hct : G.Adj c t)
    (hno : ∀ w ∈ C, w ≠ s → w ≠ t → ∀ x ∈ interiorVerts P, ¬ G.Adj w x) :
    IsLocalJumpAcross G C c P := by
  rw [isLocalJumpAcross_iff, isJumpAcross_iff]
  refine ⟨⟨hP, hcC, hcs, hct⟩, fun w hw x hx hadj ↦ ?_⟩
  simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hw
  exact hno w hw.1 hw.2.2.1 hw.2.2.2 x hx hadj

/-- In a pentagraph, every $s$-$t$ jump over a $5$-hole has length at least $3$. -/
lemma IsSTJump.three_le_length (hG : IsPentagraph G) {C : Set V} (hC : IsFiveHole G C)
    {s t : V} {P : G.Walk s t} (hP : IsSTJump G C P) : 3 ≤ P.length := by
  rcases isSTJump_iff.mp hP with ⟨hs, ht, hne, hnadj, _, hint⟩
  have h2 := two_le_length_of_isInducedPath_of_not_adj P hne hnadj; by_contra! hlt
  obtain ⟨a, ha_int, hsa, hat⟩ := interiorVerts_length_two (by omega : P.length = 2)
  exact hne (hG.unique_neighbor_in_fiveHole hC
    (hint (by rw [ha_int]; exact Set.mem_singleton a)) hs ht hsa.symm hat)

/-- In a pentagraph, every local jump over a $5$-hole has odd length. -/
lemma IsLocalJump.odd_length (hG : IsPentagraph G) {C : Set V} (hC : IsFiveHole G C)
    {s t : V} {P : G.Walk s t} (hP : IsLocalJump G C P) : Odd P.length := by
  obtain ⟨c, hloc⟩ := isLocalJump_iff.mp hP
  rcases isLocalJumpAcross_iff.mp hloc with ⟨hcross, hno⟩
  rcases isJumpAcross_iff.mp hcross with ⟨hST, _, hcs, hct⟩
  rcases isSTJump_iff.mp hST with ⟨hs, ht, hne, hnadj, hP_ind, hint⟩
  obtain ⟨c', a, b, _, Q, _, haC, hbC, _, _, has, hat, hbs, hbt, _, hac, hbc,
      hc's, hc't, _, _, _, hQ_ind, hQ_len, hQ_int⟩ := isFiveHole_two_paths hC hs ht hne hnadj
  have hcc' : c = c' := hG.eq_of_two_commonNeighbors hne hcs hct hc's hc't
  have hP3 := hST.three_le_length hG hC
  have hantiQ : IsAnticomplete G (interiorVerts P) (interiorVerts Q) := by
    rw [isAnticomplete_iff]
    refine ⟨Set.disjoint_left.mpr fun x hxP hxQ ↦ ?_, fun x hx y hy hadj ↦ ?_⟩
    · rw [hQ_int] at hxQ; rcases hxQ with rfl | rfl <;> exact hint hxP (by assumption)
    · rw [hQ_int] at hy; rcases hy with rfl | rfl
      · exact hno (by simp [haC, hcc', hac, has, hat]) hx hadj.symm
      · exact hno (by simp [hbC, hcc', hbc, hbs, hbt]) hx hadj.symm
  have heven := hG.even_length_add_of_isInducedPath hP_ind hQ_ind (by omega) (by omega)
    (by omega) hantiQ
  rw [hQ_len] at heven; obtain ⟨k, hk⟩ := heven; exact ⟨k - 2, by omega⟩

/-- In a pentagraph, an $s$-$t$ jump `P` over a $5$-hole `C` is short (`P.length = 3`) if and only
if no vertex of `C \ {s, t}` has a neighbor in `interiorVerts P`. -/
lemma IsSTJump.isShortJump_iff_no_other_neighbor (hG : IsPentagraph G) {C : Set V}
    (hC : IsFiveHole G C) {s t : V} {P : G.Walk s t} (hP : IsSTJump G C P) :
    IsShortJump G C P ↔ ∀ w ∈ C, w ≠ s → w ≠ t → ∀ x ∈ interiorVerts P, ¬ G.Adj w x := by
  rw [isShortJump_iff]; rcases isSTJump_iff.mp hP with ⟨hs, ht, hne, hnadj, hP_ind, hint⟩
  constructor
  · rintro ⟨_, hlen3⟩ w hw hws hwt x hx hwx
    obtain ⟨a, b, _, _, _, hint_eq, hsa, _, hbt⟩ :=
      interiorVerts_length_three (isInducedPath_iff.mp hP_ind).1 hlen3
    rw [hint_eq] at hx; rcases hx with rfl | rfl
    · exact hws (hG.unique_neighbor_in_fiveHole hC (hint (by rw [hint_eq]; simp)) hw hs
        hwx.symm hsa.symm)
    · exact hwt (hG.unique_neighbor_in_fiveHole hC (hint (by rw [hint_eq]; simp)) hw ht
        hwx.symm hbt)
  · intro hno; refine ⟨hP, ?_⟩
    obtain ⟨c, _, _, R, _, hcC, _, _, hcs, hct, _, _, _, _, _, _, _, hR_cs, hR_ct,
        hR_ind, hR_len, hR_int, _⟩ := isFiveHole_two_paths hC hs ht hne hnadj
    have hP_odd := (isLocalJump_iff.mpr
      ⟨c, isLocalJumpAcross_of_no_other_neighbor hP hcC hR_cs hR_ct hno⟩).odd_length hG hC
    have hP3 := hP.three_le_length hG hC
    have hantiR : IsAnticomplete G (interiorVerts P) (interiorVerts R) := by
      rw [isAnticomplete_iff]
      refine ⟨Set.disjoint_left.mpr fun x hxP hxR ↦ ?_, fun x hx y hy hadj ↦ ?_⟩
      · rw [hR_int] at hxR; exact hint hxP (hxR ▸ hcC)
      · rw [hR_int] at hy; rw [hy] at hadj; exact hno c hcC hcs hct x hx hadj.symm
    have hsum_odd : Odd (P.length + R.length) := by
      rw [hR_len]; obtain ⟨k, hk⟩ := hP_odd; exact ⟨k + 1, by omega⟩
    have h5 := hG.length_add_eq_five_of_odd hP_ind hR_ind (by omega) (by omega) hsum_odd hantiR
    omega

/-- In a pentagraph, every short jump over a $5$-hole is a local jump (and a short jump across
some vertex of the $5$-hole). -/
lemma IsShortJump.isLocalJump (hG : IsPentagraph G) {C : Set V} (hC : IsFiveHole G C)
    {s t : V} {P : G.Walk s t} (hP : IsShortJump G C P) :
    IsLocalJump G C P ∧ ∃ c : V, IsShortJumpAcross G C c P := by
  have hST := (isShortJump_iff.mp hP).1
  rcases isSTJump_iff.mp hST with ⟨hs, ht, hne, hnadj, _, _⟩
  obtain ⟨c, _, _, _, _, hcC, _, _, _, _, _, _, _, _, _, _, _, hcs, hct, _⟩ :=
    isFiveHole_two_paths hC hs ht hne hnadj
  exact ⟨isLocalJump_iff.mpr ⟨c, isLocalJumpAcross_of_no_other_neighbor hST hcC hcs hct
    ((hST.isShortJump_iff_no_other_neighbor hG hC).mp hP)⟩, c,
    by rw [isShortJumpAcross_iff, isJumpAcross_iff]
       exact ⟨⟨hST, hcC, hcs, hct⟩, (isShortJump_iff.mp hP).2⟩⟩

end FiveHoleJumps

/-! ### 4. Cutsets, Components, and Degree-at-Most-Two Coloring Extension -/

section CutsetsAndColoring

variable {V : Type*} {G : SimpleGraph V}

/-- Every connected component `A` of `G.induce Sᶜ` is contained in `Sᶜ` and is anticomplete to
the union of all other components `Sᶜ \ Subtype.val '' A.supp`. -/
lemma isAnticomplete_connectedComponent_compl {S : Set V}
    (A : (G.induce Sᶜ).ConnectedComponent) :
    Subtype.val '' A.supp ⊆ Sᶜ ∧
      IsAnticomplete G (Subtype.val '' A.supp) (Sᶜ \ Subtype.val '' A.supp) := by
  refine ⟨by rintro x ⟨u, _, rfl⟩; exact u.2, ?_⟩
  rw [isAnticomplete_iff]; refine ⟨Set.disjoint_left.mpr fun _ hx h ↦ h.2 hx, ?_⟩
  rintro x ⟨u, hu, rfl⟩ y ⟨hyS, hny⟩ hadj
  exact hny ⟨⟨y, hyS⟩, A.mem_supp_of_adj_mem_supp hu (hadj : (G.induce Sᶜ).Adj u ⟨y, hyS⟩), rfl⟩

/-- When `G.induce Sᶜ` is disconnected, there exist two distinct components `A₁ ≠ A₂`, both with
nonempty vertex images in `Sᶜ`, disjoint from each other and from `S`, such that `A₁` is
anticomplete to `Sᶜ \ Subtype.val '' A₁.supp`. -/
lemma exists_two_components_of_not_preconnected {S : Set V}
    (hdisc : ¬ (G.induce Sᶜ).Preconnected) :
    ∃ A₁ A₂ : (G.induce Sᶜ).ConnectedComponent, A₁ ≠ A₂ ∧
      (Subtype.val '' A₁.supp).Nonempty ∧ (Subtype.val '' A₂.supp).Nonempty ∧
      Disjoint (Subtype.val '' A₁.supp) S ∧ Disjoint (Subtype.val '' A₂.supp) S ∧
      Disjoint (Subtype.val '' A₁.supp) (Subtype.val '' A₂.supp) ∧
      IsAnticomplete G (Subtype.val '' A₁.supp) (Sᶜ \ Subtype.val '' A₁.supp) := by
  rcases (by simpa [SimpleGraph.Preconnected] using hdisc :
    ∃ u₁ u₂ : (Sᶜ : Set V), ¬ (G.induce Sᶜ).Reachable u₁ u₂) with ⟨u₁, u₂, hnreach⟩
  let A₁ := (G.induce Sᶜ).connectedComponentMk u₁; let A₂ := (G.induce Sᶜ).connectedComponentMk u₂
  have hne : A₁ ≠ A₂ := fun h ↦ hnreach (ConnectedComponent.exact h)
  obtain ⟨hsub₁, hanti⟩ := isAnticomplete_connectedComponent_compl A₁
  obtain ⟨hsub₂, _⟩ := isAnticomplete_connectedComponent_compl A₂
  refine ⟨A₁, A₂, hne, ⟨u₁.1, u₁, ConnectedComponent.connectedComponentMk_mem, rfl⟩,
    ⟨u₂.1, u₂, ConnectedComponent.connectedComponentMk_mem, rfl⟩,
    Set.disjoint_left.mpr fun _ hx ↦ hsub₁ hx, Set.disjoint_left.mpr fun _ hx ↦ hsub₂ hx,
    ?_, hanti⟩
  rw [Set.disjoint_left]; rintro _ ⟨a₁, ha₁, rfl⟩ ⟨a₂, ha₂, heq⟩
  obtain rfl : a₂ = a₁ := Subtype.ext heq
  exact hne (ConnectedComponent.eq_of_common_vertex ha₁ ha₂)

/-- Extending a $3$-coloring of `G \ {v}` to `G` whenever the neighbor set of `v` has cardinality
at most $2$ in `ℕ∞` (requiring no global finiteness on `V`). -/
lemma colorable_three_of_encard_neighborSet_le_two {v : V}
    (hdeg : (G.neighborSet v).encard ≤ 2)
    (hcol : (G.induce ({v}ᶜ : Set V)).Colorable 3) : G.Colorable 3 := by
  classical
  obtain ⟨c⟩ := hcol
  have hfin : (G.neighborSet v).Finite :=
    Set.encard_ne_top_iff.mp (ne_top_of_le_ne_top (by simp) hdeg)
  let N := hfin.toFinset
  have hNcard : N.card ≤ 2 := Nat.cast_le.mp
    ((by simpa [N] using hfin.encard_eq_coe_toFinset_card.symm :
      (N.card : ℕ∞) = (G.neighborSet v).encard).symm ▸ hdeg)
  let used : Finset (Fin 3) := N.image (fun w ↦ if hw : w ≠ v then c ⟨w, hw⟩ else 0)
  have hused : used.card < (Finset.univ : Finset (Fin 3)).card := by
    have hle : used.card ≤ N.card := Finset.card_image_le
    simp only [Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨a, _, ha_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hused
  refine ⟨Coloring.mk (fun w ↦ if hw : w = v then a else c ⟨w, hw⟩) ?_⟩
  intro x y hxy; split_ifs with hx hy hy
  · exact absurd hy (hx ▸ hxy.ne.symm)
  · exact fun heq ↦ ha_not (heq ▸ Finset.mem_image.mpr
      ⟨y, hfin.mem_toFinset.mpr (by simpa [hx] using hxy), by simp [hy]⟩)
  · exact fun heq ↦ ha_not (heq.symm ▸ Finset.mem_image.mpr
      ⟨x, hfin.mem_toFinset.mpr (by simpa [hy] using hxy.symm), by simp [hx]⟩)
  · exact c.valid (by simpa using hxy : (G.induce ({v}ᶜ : Set V)).Adj ⟨x, hx⟩ ⟨y, hy⟩)

/-- Extending a $3$-coloring of `G \ {v}` to `G` on a finite vertex type when `v` has at most $2$
neighbors (`(G.neighborSet v).ncard ≤ 2`). -/
lemma colorable_three_of_ncard_neighborSet_le_two [Finite V] {v : V}
    (hdeg : (G.neighborSet v).ncard ≤ 2)
    (hcol : (G.induce ({v}ᶜ : Set V)).Colorable 3) : G.Colorable 3 :=
  colorable_three_of_encard_neighborSet_le_two
    (by rw [← (G.neighborSet v).toFinite.cast_ncard_eq]; exact Nat.cast_le.mpr hdeg) hcol

/-- Extending a $3$-coloring of `G \ {v}` to `G` whenever `v` has degree at most $2$. -/
lemma colorable_three_of_degree_le_two {v : V} [Fintype (G.neighborSet v)]
    (hdeg : G.degree v ≤ 2) (hcol : (G.induce ({v}ᶜ : Set V)).Colorable 3) : G.Colorable 3 := by
  rw [← ncard_neighborSet] at hdeg
  exact colorable_three_of_encard_neighborSet_le_two
    (by rw [← (G.neighborSet v).toFinite.cast_ncard_eq]; exact Nat.cast_le.mpr hdeg) hcol

end CutsetsAndColoring

end Papers.arxiv_2201_11505
