module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Castanho, Mário Pereira,
   "Auto-active Verification of Graph Algorithms, Written in OCaml", arXiv:2207.09854,
   https://arxiv.org/abs/2207.09854. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_09854.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup

/-!
# Breadth-First Path Checking and Altered Path Checking

This module formalizes Section 4.3 (*Path checking*, `main.tex:672-770`) of Daniel Castanho
and Mário Pereira, *Auto-active Verification of Graph Algorithms, Written in OCaml*
(`arXiv:2207.09854`):

1. The ghost function `intermediate_value` and its existential lemma (`main.tex:728-756`),
   locating a boundary edge `u' → v'` along any path from a vertex satisfying `p` to one
   falsifying `p`.
2. The original OCamlgraph BFS path-checking algorithm (`path.ml`, `main.tex:674-760`),
   including the soundness, frontier-closedness, and completeness invariants
   (`main.tex:691, 700-702, 712-714`), lexicographic termination, soundness and completeness
   against `GraphModel.HasPath`, and the caching `PathChecker` wrapper (`main.tex:674`).
3. The alternative BFS implementation (`altered_path.ml`, `main.tex:763`) using a `marked`
   set and ghost `visited` set, proving queue-visited disjointness, queue distinctness,
   queue-length bound `q.length ≤ g.dom.card`, single-measure termination, soundness,
   completeness, and extensional equivalence with `checkPath`.

## Main definitions

* `PathBoundary`, `intermediateValue`: ghost path-splitting function (`main.tex:728-739`).
* `BfsInv`, `bfsStep`, `checkPath`, `PathChecker`, `PathChecker.create`,
  `PathChecker.checkPath`: original BFS invariants, single-step transition, path checker,
  and cached checker (`main.tex:674-760`).
* `enqueueUnmarked`, `AlteredBfsInv`, `alteredBfsStep`, `alteredCheckPath`: alternative BFS
  with `marked` table and ghost `visited` set (`main.tex:763`).

## Main results

* `intermediateValue_spec`, `intermediate_value`: verification of the ghost function and
  discrete intermediate-value lemma on paths (`main.tex:735-756`).
* `BfsInv.completeness_invariant`: proof of the completeness invariant via `intermediate_value`
  (`main.tex:700-702, 718-760`).
* `checkPath_eq_true_iff`, `PathChecker.checkPath_snd_eq_true_iff`: soundness and
  completeness of original and cached BFS (`main.tex:694-760`).
* `AlteredBfsInv.queue_length_le_card`, `alteredCheckPath_eq_true_iff`,
  `alteredCheckPath_eq_checkPath`: queue-size bound, soundness, completeness, and
  equivalence of the altered BFS (`main.tex:763`).
-/

public section

namespace Papers.arxiv_2207_09854

variable {V G : Type*}

/-! ### Section 4.3: Ghost Function and Lemma `intermediate_value` (`main.tex:728-756`) -/

/-- Output record `(u', v', s₁, s₂)` of `intermediate_value` (`main.tex:735-739`): a boundary
edge `src → dst` splitting a path into `prefixPath` (from `u` to `src`) and `suffixPath`
(from `dst` to `v`). -/
@[ext]
structure PathBoundary (V : Type*) where
  /-- Source vertex `u'` satisfying the predicate `p`. -/
  src : V
  /-- Target vertex `v'` falsifying the predicate `p`. -/
  dst : V
  /-- Path prefix `s₁` from `u` to `src`. -/
  prefixPath : List V
  /-- Path suffix `s₂` from `dst` to `v`. -/
  suffixPath : List V

/-- Ghost function `intermediate_value` (`main.tex:728-739`): recursively scans the path `s`
from `u` (where `p u = true`) to `v` (where `p v = false`) to locate the first edge crossing
from `p = true` to `p = false`. -/
def intermediateValue (g : GraphModel V) (p : V → Bool) :
    (u v : V) → (s : List V) → p u = true → p v = false → g.IsPath u s v → PathBoundary V
  | u, v, [], hu, hv, hpath =>
    have heq : u = v := (g.isPath_nil_iff u v).mp hpath
    absurd (heq ▸ hu) (by simp [hv])
  | u, v, x :: xs, _, hv, hpath =>
    if hx : p x = false then
      ⟨u, x, [], xs⟩
    else
      have hxt : p x = true := by
        cases hpx : p x
        · exact absurd hpx hx
        · rfl
      have hcons := (g.isPath_cons_iff u x xs v).mp hpath
      let r := intermediateValue g p x v xs hxt hv hcons.2.2
      ⟨r.src, r.dst, x :: r.prefixPath, r.suffixPath⟩

/-- One-step equation for `intermediateValue` when the next vertex `x` already falsifies `p`. -/
theorem intermediateValue_cons_of_eq_false (g : GraphModel V) (p : V → Bool)
    (u v x : V) (xs : List V) (hu : p u = true) (hv : p v = false)
    (hpath : g.IsPath u (x :: xs) v) (hx : p x = false) :
    intermediateValue g p u v (x :: xs) hu hv hpath = ⟨u, x, [], xs⟩ := by
  simp [intermediateValue, hx]

/-- One-step equation for `intermediateValue` when the next vertex `x` satisfies `p`. -/
theorem intermediateValue_cons_of_eq_true (g : GraphModel V) (p : V → Bool)
    (u v x : V) (xs : List V) (hu : p u = true) (hv : p v = false)
    (hpath : g.IsPath u (x :: xs) v) (hx : p x = true) :
    let r := intermediateValue g p x v xs hx hv ((g.isPath_cons_iff u x xs v).mp hpath).2.2
    intermediateValue g p u v (x :: xs) hu hv hpath =
      ⟨r.src, r.dst, x :: r.prefixPath, r.suffixPath⟩ := by
  simp [intermediateValue, hx]

/-- Postcondition of the ghost function `intermediate_value` (`main.tex:735-739`). -/
theorem intermediateValue_spec (g : GraphModel V) (p : V → Bool) :
    ∀ (u v : V) (s : List V) (hu : p u = true) (hv : p v = false) (hpath : g.IsPath u s v),
      let r := intermediateValue g p u v s hu hv hpath
      p r.src = true ∧ p r.dst = false ∧
      g.IsPath u r.prefixPath r.src ∧ g.IsPath r.dst r.suffixPath v ∧ g.Edge r.src r.dst
  | u, v, [], hu, hv, hpath =>
    have heq : u = v := (g.isPath_nil_iff u v).mp hpath
    absurd (heq ▸ hu) (by simp [hv])
  | u, v, x :: xs, hu, hv, hpath => by
    have hcons := (g.isPath_cons_iff u x xs v).mp hpath
    dsimp only [intermediateValue]
    split_ifs with hx
    · exact ⟨hu, hx, (g.isPath_nil_iff u u).mpr rfl, hcons.2.2, hcons.1⟩
    · have hxt : p x = true := by
        cases hpx : p x
        · exact absurd hpx hx
        · rfl
      have ih := intermediateValue_spec g p x v xs hxt hv hcons.2.2
      refine ⟨ih.1, ih.2.1, ?_, ih.2.2.2.1, ih.2.2.2.2⟩
      exact (g.isPath_cons_iff u x _ _).mpr ⟨hcons.1, hcons.2.1, ih.2.2.1⟩

/-- Auxiliary lemma `intermediate_value` (`main.tex:752-756`), proved via the ghost function
`intermediateValue` (`main.tex:760`). -/
theorem intermediate_value (g : GraphModel V) (p : V → Bool) (u v : V) (s : List V)
    (hu : p u = true) (hv : p v = false) (hpath : g.IsPath u s v) :
    ∃ u' v' s₁ s₂, p u' = true ∧ p v' = false ∧
      g.IsPath u s₁ u' ∧ g.IsPath v' s₂ v ∧ g.Edge u' v' := by
  let r := intermediateValue g p u v s hu hv hpath
  exact ⟨r.src, r.dst, r.prefixPath, r.suffixPath,
    intermediateValue_spec g p u v s hu hv hpath⟩

/-! ### Section 4.3: Original BFS Path Checking (`path.ml`, `main.tex:674-760`) -/

/-- Loop invariants of the original OCamlgraph BFS path checker (`main.tex:691, 712-714`). -/
structure BfsInv (g : GraphModel V) (v₁ v₂ : V) (q : List V) (visited : Finset V) : Prop where
  /-- Every queued vertex lies in `g.dom`. -/
  queue_subset_dom : ∀ u ∈ q, u ∈ g.dom
  /-- Every visited vertex lies in `g.dom`. -/
  visited_subset_dom : visited ⊆ g.dom
  /-- Soundness invariant (`main.tex:691`): every queued vertex is reachable from `v₁`. -/
  queue_reachable : ∀ v' ∈ q, g.HasPath v₁ v'
  /-- Target vertex `v₂` has not yet been marked visited. -/
  target_not_visited : v₂ ∉ visited
  /-- Start vertex `v₁` is either already visited or still in the queue. -/
  start_tracked : v₁ ∈ visited ∨ v₁ ∈ q
  /-- Frontier/closedness invariant (`main.tex:712-714`): every successor of a visited vertex
  is either in the queue or already visited. -/
  frontier_closed : ∀ v ∈ visited, ∀ s, g.Edge v s → s ∈ q ∨ s ∈ visited

namespace BfsInv

/-- **Completeness invariant (`main.tex:700-702, 718-760`)**: if there is a path from `v₁` to
`v₂`, then there exists an unvisited intermediate vertex `w` in the queue `q` from which `v₂`
is reachable. Proved by the exact case split and `intermediate_value` argument of §4.3. -/
theorem completeness_invariant {g : GraphModel V} {v₁ v₂ : V}
    {q : List V} {visited : Finset V}
    (hInv : BfsInv g v₁ v₂ q visited) (hpath : g.HasPath v₁ v₂) :
    ∃ w, w ∈ q ∧ g.HasPath w v₂ ∧ w ∉ visited := by
  classical
  by_cases hv₁ : v₁ ∈ visited
  · obtain ⟨s, hs⟩ := (g.hasPath_iff v₁ v₂).mp hpath
    let p : V → Bool := fun x => decide (x ∈ visited)
    have hpu : p v₁ = true := by simp [p, hv₁]
    have hpv : p v₂ = false := by simp [p, hInv.target_not_visited]
    obtain ⟨u', w, _, s₂, hu', hw, _, hpath₂, hed⟩ :=
      intermediate_value g p v₁ v₂ s hpu hpv hs
    have huVis : u' ∈ visited := by simpa [p] using hu'
    have hwNotVis : w ∉ visited := by simpa [p] using hw
    have hwQ : w ∈ q := by
      rcases hInv.frontier_closed u' huVis w hed with hq | hvis
      · exact hq
      · exact absurd hvis hwNotVis
    exact ⟨w, hwQ, (g.hasPath_iff w v₂).mpr ⟨s₂, hpath₂⟩, hwNotVis⟩
  · rcases hInv.start_tracked with hvis | hq
    · exact absurd hvis hv₁
    · exact ⟨v₁, hq, hpath, hv₁⟩

end BfsInv

/-- Single expansion step of the original BFS (`path.ml`, `main.tex:676, 763`): returns
`Sum.inl b` upon termination (`false` if `q` is empty, `true` if the popped head equals `v₂`),
or `Sum.inr (q', visited')` for the next queue and visited set. -/
def bfsStep [DecidableEq V] (ops : GraphOps V G) (g : G) (v₂ : V)
    (q : List V) (visited : Finset V) : Sum Bool (List V × Finset V) :=
  match q with
  | [] => Sum.inl false
  | v :: rest =>
    if ops.vertex.equal v v₂ then Sum.inl true
    else if v ∈ visited then Sum.inr (rest, visited)
    else Sum.inr (rest ++ ops.succ g v, insert v visited)

/-- `bfsStep` on an empty queue terminates with `false`. -/
@[simp]
theorem bfsStep_nil [DecidableEq V] (ops : GraphOps V G) (g : G) (v₂ : V) (visited : Finset V) :
    bfsStep ops g v₂ [] visited = Sum.inl false := by
  rfl

/-- `bfsStep` equation on a nonempty queue. -/
theorem bfsStep_cons [DecidableEq V] (ops : GraphOps V G) (g : G) (v₂ v : V)
    (rest : List V) (visited : Finset V) :
    bfsStep ops g v₂ (v :: rest) visited =
      if ops.vertex.equal v v₂ then Sum.inl true
      else if v ∈ visited then Sum.inr (rest, visited)
      else Sum.inr (rest ++ ops.succ g v, insert v visited) := by
  rfl

private def bfsLoop [DecidableEq V] (ops : GraphOps V G) (g : G) (v₂ : V)
    (q : List V) (visited : Finset V) (hq : ∀ u ∈ q, u ∈ (ops.model g).dom) : Bool :=
  match q with
  | [] => false
  | v :: rest =>
    if ops.vertex.equal v v₂ then true
    else if v ∈ visited then
      bfsLoop ops g v₂ rest visited (fun u hu => hq u (List.mem_cons_of_mem v hu))
    else
      have hvDom : v ∈ (ops.model g).dom := hq v List.mem_cons_self
      have hq' : ∀ u ∈ rest ++ ops.succ g v, u ∈ (ops.model g).dom := by
        intro u hu
        rcases List.mem_append.mp hu with hrest | hsucc
        · exact hq u (List.mem_cons_of_mem v hrest)
        · exact ops.mem_dom_of_mem_succ g hvDom hsucc
      bfsLoop ops g v₂ (rest ++ ops.succ g v) (insert v visited) hq'
termination_by (((ops.model g).dom \ visited).card, q.length)
decreasing_by
  · exact Prod.Lex.right _ (by simp)
  · refine Prod.Lex.left _ _ ?_
    have hvSdiff : v ∈ (ops.model g).dom \ visited :=
      Finset.mem_sdiff.mpr ⟨hvDom, ‹v ∉ visited›⟩
    have hsub : (ops.model g).dom \ insert v visited =
        ((ops.model g).dom \ visited).erase v := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      tauto
    rw [hsub]
    exact Finset.card_erase_lt_of_mem hvSdiff

private theorem bfsLoop_spec [DecidableEq V] (ops : GraphOps V G) (g : G) (v₁ v₂ : V)
    (hv₁ : v₁ ∈ (ops.model g).dom) :
    ∀ (q : List V) (visited : Finset V)
      (hq : ∀ u ∈ q, u ∈ (ops.model g).dom)
      (_hInv : BfsInv (ops.model g) v₁ v₂ q visited),
      bfsLoop ops g v₂ q visited hq = true ↔ (ops.model g).HasPath v₁ v₂
  | [], visited, hq, hInv => by
    rw [bfsLoop.eq_def]
    simp only [Bool.false_eq_true, false_iff]
    intro hpath
    obtain ⟨w, hwQ, _, _⟩ := hInv.completeness_invariant hpath
    cases hwQ
  | v :: rest, visited, hq, hInv => by
    rw [bfsLoop.eq_def]
    dsimp only
    by_cases hveq : ops.vertex.equal v v₂ = true
    · simp only [hveq, ↓reduceIte, true_iff]
      have hv2 : v = v₂ := (ops.vertex.equal_iff v v₂).mp hveq
      exact hv2 ▸ hInv.queue_reachable v List.mem_cons_self
    · have hne : v ≠ v₂ := fun h => hveq ((ops.vertex.equal_iff v v₂).mpr h)
      have hfalse : ops.vertex.equal v v₂ = false := (ops.vertex.equal_eq_false_iff v v₂).mpr hne
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
      by_cases hv : v ∈ visited
      · simp only [hv, ↓reduceIte]
        have hInv' : BfsInv (ops.model g) v₁ v₂ rest visited := by
          refine ⟨fun u hu => hq u (List.mem_cons_of_mem v hu), hInv.visited_subset_dom,
            fun u hu => hInv.queue_reachable u (List.mem_cons_of_mem v hu),
            hInv.target_not_visited, ?_, ?_⟩
          · rcases hInv.start_tracked with hvis | hq1
            · exact Or.inl hvis
            · rcases List.mem_cons.mp hq1 with h1 | hrest
              · exact Or.inl (h1 ▸ hv)
              · exact Or.inr hrest
          · intro u hu s hus
            rcases hInv.frontier_closed u hu s hus with hqs | hvis
            · rcases List.mem_cons.mp hqs with hsv | hrest
              · exact Or.inr (hsv ▸ hv)
              · exact Or.inl hrest
            · exact Or.inr hvis
        exact bfsLoop_spec ops g v₁ v₂ hv₁ rest visited
          (fun u hu => hq u (List.mem_cons_of_mem v hu)) hInv'
      · simp only [hv, ↓reduceIte]
        have hvDom : v ∈ (ops.model g).dom := hq v List.mem_cons_self
        have hq' : ∀ u ∈ rest ++ ops.succ g v, u ∈ (ops.model g).dom := by
          intro u hu
          rcases List.mem_append.mp hu with hrest | hsucc
          · exact hq u (List.mem_cons_of_mem v hrest)
          · exact ops.mem_dom_of_mem_succ g hvDom hsucc
        have hInv' : BfsInv (ops.model g) v₁ v₂ (rest ++ ops.succ g v) (insert v visited) := by
          refine ⟨hq', Finset.insert_subset hvDom hInv.visited_subset_dom, ?_, ?_, ?_, ?_⟩
          · intro u hu
            rcases List.mem_append.mp hu with hrest | hsucc
            · exact hInv.queue_reachable u (List.mem_cons_of_mem v hrest)
            · have hed : (ops.model g).Edge v u :=
                (GraphModel.edge_iff _ _ _).mpr ((ops.mem_succ_iff g v hvDom u).mp hsucc)
              exact (ops.model g).hasPath_step hv₁
                (hInv.queue_reachable v List.mem_cons_self) hed
          · intro hmem
            rcases Finset.mem_insert.mp hmem with h2 | hvis
            · exact hne h2.symm
            · exact hInv.target_not_visited hvis
          · rcases hInv.start_tracked with hvis | hq1
            · exact Or.inl (Finset.mem_insert_of_mem hvis)
            · rcases List.mem_cons.mp hq1 with h1 | hrest
              · exact Or.inl (h1 ▸ Finset.mem_insert_self v visited)
              · exact Or.inr (List.mem_append_left _ hrest)
          · intro u hu s hus
            rcases Finset.mem_insert.mp hu with huv | hvis
            · subst huv
              have hsSucc : s ∈ ops.succ g u :=
                (ops.mem_succ_iff g u hvDom s).mpr ((GraphModel.edge_iff _ _ _).mp hus)
              exact Or.inl (List.mem_append_right rest hsSucc)
            · rcases hInv.frontier_closed u hvis s hus with hqs | hsvis
              · rcases List.mem_cons.mp hqs with hsv | hrest
                · exact Or.inr (hsv ▸ Finset.mem_insert_self v visited)
                · exact Or.inl (List.mem_append_left _ hrest)
              · exact Or.inr (Finset.mem_insert_of_mem hsvis)
        exact bfsLoop_spec ops g v₁ v₂ hv₁ (rest ++ ops.succ g v) (insert v visited) hq' hInv'
termination_by q visited _ _ => (((ops.model g).dom \ visited).card, q.length)
decreasing_by
  · exact Prod.Lex.right _ (by simp)
  · refine Prod.Lex.left _ _ ?_
    have hvSdiff : v ∈ (ops.model g).dom \ visited :=
      Finset.mem_sdiff.mpr ⟨hq v List.mem_cons_self, hv⟩
    have hsub : (ops.model g).dom \ insert v visited =
        ((ops.model g).dom \ visited).erase v := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      tauto
    rw [hsub]
    exact Finset.card_erase_lt_of_mem hvSdiff

/-- Breadth-first path checking (`check_path`, `path.ml`, `main.tex:674-760`). -/
def checkPath (ops : GraphOps V G) (g : G) (v₁ v₂ : V) (hv₁ : v₁ ∈ (ops.model g).dom) : Bool :=
  let : DecidableEq V := ops.vertex.toDecidableEq
  bfsLoop ops g v₂ [v₁] ∅ (fun u hu => by rcases List.mem_singleton.mp hu with rfl; exact hv₁)

/-- **Soundness and completeness of `check_path` (`main.tex:694-760`)**: `checkPath` returns
`true` iff there exists a path from `v₁` to `v₂` in `ops.model g`. -/
theorem checkPath_eq_true_iff (ops : GraphOps V G) (g : G) (v₁ v₂ : V)
    (hv₁ : v₁ ∈ (ops.model g).dom) :
    checkPath ops g v₁ v₂ hv₁ = true ↔ (ops.model g).HasPath v₁ v₂ := by
  let : DecidableEq V := ops.vertex.toDecidableEq
  dsimp only [checkPath]
  refine bfsLoop_spec ops g v₁ v₂ hv₁ [v₁] ∅ _ ⟨?_, Finset.empty_subset _, ?_,
    Finset.notMem_empty _, Or.inr List.mem_cons_self, ?_⟩
  · intro u hu
    rcases List.mem_singleton.mp hu with rfl
    exact hv₁
  · intro v' hv'
    rcases List.mem_singleton.mp hv' with hv'eq
    rw [hv'eq]
    exact (ops.model g).hasPath_refl v₁
  · intro v hv
    exact absurd hv (Finset.notMem_empty _)

/-- Cached path checker (`Path.Check.path_checker`, `main.tex:674`): pairs a graph with a
sound cache of previously answered reachability queries. -/
structure PathChecker (ops : GraphOps V G) where
  /-- Underlying graph (`pc.graph`). -/
  graph : G
  /-- Memoized reachability results for previously queried vertex pairs. -/
  cache : List ((V × V) × Bool)
  /-- Cache soundness invariant: every cached entry matches `GraphModel.HasPath`. -/
  cache_sound : ∀ v₁ v₂ b, ((v₁, v₂), b) ∈ cache → (b = true ↔ (ops.model graph).HasPath v₁ v₂)

namespace PathChecker

/-- Create a fresh `PathChecker` with an empty cache (`Path.Check.create`, `main.tex:413`). -/
def create (ops : GraphOps V G) (g : G) : PathChecker ops where
  graph := g
  cache := []
  cache_sound _ _ _ h := absurd h List.not_mem_nil

/-- Underlying graph of `PathChecker.create ops g` is `g`. -/
@[simp]
theorem create_graph (ops : GraphOps V G) (g : G) :
    (create ops g).graph = g := by
  rfl

private def lookupCache (cV : Comparable V) (v₁ v₂ : V) :
    List ((V × V) × Bool) → Option Bool
  | [] => none
  | ((a, b), res) :: rest =>
    if cV.equal a v₁ && cV.equal b v₂ then some res else lookupCache cV v₁ v₂ rest

private theorem mem_of_lookupCache_eq_some (cV : Comparable V) (v₁ v₂ : V) :
    ∀ {l : List ((V × V) × Bool)} {res : Bool},
      lookupCache cV v₁ v₂ l = some res → ((v₁, v₂), res) ∈ l
  | [], _, h => by simp [lookupCache] at h
  | ((a, b), r) :: rest, res, h => by
    dsimp only [lookupCache] at h
    split_ifs at h with heq
    · simp only [Bool.and_eq_true, cV.equal_iff] at heq
      rcases heq with ⟨rfl, rfl⟩
      simp only [Option.some.injEq] at h
      subst h
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_of_lookupCache_eq_some cV v₁ v₂ h)

/-- Query reachability using the cache, running `checkPath` on a cache miss and recording
the answer (`main.tex:414, 674`). -/
def checkPath {ops : GraphOps V G} (pc : PathChecker ops) (v₁ v₂ : V)
    (hv₁ : v₁ ∈ (ops.model pc.graph).dom) : PathChecker ops × Bool :=
  match lookupCache ops.vertex v₁ v₂ pc.cache with
  | some b => (pc, b)
  | none =>
    let res := Papers.arxiv_2207_09854.checkPath ops pc.graph v₁ v₂ hv₁
    let pc' : PathChecker ops :=
      { graph := pc.graph
        cache := ((v₁, v₂), res) :: pc.cache
        cache_sound := fun a b r hr => by
          rcases List.mem_cons.mp hr with hhead | htail
          · rcases Prod.mk.inj hhead with ⟨hp, hr'⟩
            rcases Prod.mk.inj hp with ⟨ha, hb⟩
            rw [ha, hb, hr']
            exact checkPath_eq_true_iff ops pc.graph v₁ v₂ hv₁
          · exact pc.cache_sound a b r htail }
    (pc', res)

/-- `PathChecker.checkPath` leaves `pc.graph` unchanged. -/
theorem checkPath_fst_graph {ops : GraphOps V G} (pc : PathChecker ops) (v₁ v₂ : V)
    (hv₁ : v₁ ∈ (ops.model pc.graph).dom) :
    (pc.checkPath v₁ v₂ hv₁).1.graph = pc.graph := by
  dsimp only [PathChecker.checkPath]
  cases lookupCache ops.vertex v₁ v₂ pc.cache <;> rfl

/-- Soundness and completeness of the cached path checker (`main.tex:674-760`). -/
theorem checkPath_snd_eq_true_iff {ops : GraphOps V G} (pc : PathChecker ops) (v₁ v₂ : V)
    (hv₁ : v₁ ∈ (ops.model pc.graph).dom) :
    (pc.checkPath v₁ v₂ hv₁).2 = true ↔ (ops.model pc.graph).HasPath v₁ v₂ := by
  dsimp only [PathChecker.checkPath]
  cases h : lookupCache ops.vertex v₁ v₂ pc.cache with
  | some b => exact pc.cache_sound v₁ v₂ b (mem_of_lookupCache_eq_some ops.vertex v₁ v₂ h)
  | none => exact checkPath_eq_true_iff ops pc.graph v₁ v₂ hv₁

end PathChecker

/-! ### Section 4.3: Alternative BFS Path Checking (`altered_path.ml`, `main.tex:763`) -/

/-- Enqueue only unmarked successors, marking each newly queued vertex (`main.tex:763`). -/
def enqueueUnmarked [DecidableEq V] : List V → List V → Finset V → List V × Finset V
  | [], q, marked => (q, marked)
  | w :: ws, q, marked =>
    if w ∈ marked then enqueueUnmarked ws q marked
    else enqueueUnmarked ws (q ++ [w]) (insert w marked)

/-- `enqueueUnmarked` on an empty successor list leaves `(q, marked)` unchanged. -/
@[simp]
theorem enqueueUnmarked_nil [DecidableEq V] (q : List V) (marked : Finset V) :
    enqueueUnmarked [] q marked = (q, marked) := by
  rfl

/-- `enqueueUnmarked` equation on a cons successor list. -/
theorem enqueueUnmarked_cons [DecidableEq V] (w : V) (ws q : List V) (marked : Finset V) :
    enqueueUnmarked (w :: ws) q marked =
      if w ∈ marked then enqueueUnmarked ws q marked
      else enqueueUnmarked ws (q ++ [w]) (insert w marked) := by
  rfl

/-- Stronger loop invariants of the alternative BFS (`altered_path.ml`, `main.tex:763`):
`visited` and `q` are disjoint, all vertices in `q` are distinct, and `marked` is the
disjoint union of `visited` and the vertices in `q`. -/
structure AlteredBfsInv (g : GraphModel V) (v₁ v₂ : V)
    (q : List V) (marked visited : Finset V) : Prop where
  /-- Every queued vertex lies in `g.dom`. -/
  queue_subset_dom : ∀ u ∈ q, u ∈ g.dom
  /-- Every marked vertex lies in `g.dom`. -/
  marked_subset_dom : marked ⊆ g.dom
  /-- Disjointness of `visited` and `q` (`main.tex:763`). -/
  disjoint_visited_queue : ∀ x ∈ q, x ∉ visited
  /-- Distinctness of all elements in `q` (`main.tex:763`). -/
  queue_nodup : q.Nodup
  /-- Exact partition `marked = visited ∪ q`. -/
  mem_marked_iff : ∀ x, x ∈ marked ↔ x ∈ visited ∨ x ∈ q
  /-- Soundness invariant: every queued vertex is reachable from `v₁`. -/
  queue_reachable : ∀ v' ∈ q, g.HasPath v₁ v'
  /-- Target vertex `v₂` has not yet been popped into `visited`. -/
  target_not_visited : v₂ ∉ visited
  /-- Start vertex `v₁` is marked. -/
  start_marked : v₁ ∈ marked
  /-- Frontier/closedness invariant: every successor of a visited vertex is marked. -/
  frontier_closed : ∀ v ∈ visited, ∀ s, g.Edge v s → s ∈ marked

namespace AlteredBfsInv

/-- Every `AlteredBfsInv` implies the original `BfsInv` (and hence the completeness invariant). -/
theorem toBfsInv {g : GraphModel V} {v₁ v₂ : V}
    {q : List V} {marked visited : Finset V}
    (h : AlteredBfsInv g v₁ v₂ q marked visited) :
    BfsInv g v₁ v₂ q visited where
  queue_subset_dom := h.queue_subset_dom
  visited_subset_dom x hx := h.marked_subset_dom ((h.mem_marked_iff x).mpr (Or.inl hx))
  queue_reachable := h.queue_reachable
  target_not_visited := h.target_not_visited
  start_tracked := (h.mem_marked_iff v₁).mp h.start_marked
  frontier_closed v hv s hvs := ((h.mem_marked_iff s).mp (h.frontier_closed v hv s hvs)).symm

/-- **Queue-size efficiency bound (`main.tex:763`)**: because `visited` and `q` are disjoint
and `q` has no duplicates, `q.length + visited.card ≤ g.dom.card`, and in particular the queue
never grows larger than the number of vertices in the graph. -/
theorem queue_length_add_visited_le_card {g : GraphModel V} {v₁ v₂ : V}
    {q : List V} {marked visited : Finset V}
    (h : AlteredBfsInv g v₁ v₂ q marked visited) :
    q.length + visited.card ≤ g.dom.card := by
  classical
  have hdisj : Disjoint visited q.toFinset := by
    rw [Finset.disjoint_right]
    intro x hx
    exact h.disjoint_visited_queue x (List.mem_toFinset.mp hx)
  have hmarked : marked = visited ∪ q.toFinset := by
    ext x
    simp only [h.mem_marked_iff, Finset.mem_union, List.mem_toFinset]
  have hqcard : q.toFinset.card = q.length := List.toFinset_card_of_nodup h.queue_nodup
  have hunion : marked.card = visited.card + q.toFinset.card := by
    rw [hmarked, Finset.card_union_of_disjoint hdisj]
  have hle : marked.card ≤ g.dom.card := Finset.card_le_card h.marked_subset_dom
  omega

/-- Direct queue-size bound (`main.tex:763`): `q.length ≤ g.dom.card`. -/
theorem queue_length_le_card {g : GraphModel V} {v₁ v₂ : V}
    {q : List V} {marked visited : Finset V}
    (h : AlteredBfsInv g v₁ v₂ q marked visited) :
    q.length ≤ g.dom.card :=
  le_trans (Nat.le_add_right _ _) h.queue_length_add_visited_le_card

end AlteredBfsInv

private theorem enqueueUnmarked_structural [DecidableEq V] (dom : Finset V) :
    ∀ (succs q : List V) (marked visited : Finset V),
      (∀ w ∈ succs, w ∈ dom) →
      (∀ u ∈ q, u ∈ dom) →
      marked ⊆ dom →
      (∀ x ∈ q, x ∉ visited) →
      q.Nodup →
      (∀ x, x ∈ marked ↔ x ∈ visited ∨ x ∈ q) →
      let res := enqueueUnmarked succs q marked
      (∀ u ∈ res.1, u ∈ dom) ∧
      res.2 ⊆ dom ∧
      (∀ x ∈ res.1, x ∉ visited) ∧
      res.1.Nodup ∧
      (∀ x, x ∈ res.2 ↔ x ∈ visited ∨ x ∈ res.1) ∧
      marked ⊆ res.2 ∧
      (∀ w ∈ succs, w ∈ res.2) ∧
      (∀ u ∈ res.1, u ∈ q ∨ u ∈ succs)
  | [], q, marked, visited, _, hqDom, hmDom, hDisj, hNodup, hEq => by
    simp only [enqueueUnmarked]
    exact ⟨hqDom, hmDom, hDisj, hNodup, hEq, Finset.Subset.rfl,
      fun _ h => absurd h List.not_mem_nil, fun _ hu => Or.inl hu⟩
  | w :: ws, q, marked, visited, hsDom, hqDom, hmDom, hDisj, hNodup, hEq => by
    have hwDom : w ∈ dom := hsDom w List.mem_cons_self
    have hwsDom : ∀ x ∈ ws, x ∈ dom := fun x hx => hsDom x (List.mem_cons_of_mem w hx)
    dsimp only [enqueueUnmarked]
    by_cases hwm : w ∈ marked
    · simp only [hwm, ↓reduceIte]
      have ih := enqueueUnmarked_structural dom ws q marked visited hwsDom hqDom hmDom
        hDisj hNodup hEq
      refine ⟨ih.1, ih.2.1, ih.2.2.1, ih.2.2.2.1, ih.2.2.2.2.1, ih.2.2.2.2.2.1, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with hxw | hmem
        · exact hxw ▸ ih.2.2.2.2.2.1 hwm
        · exact ih.2.2.2.2.2.2.1 x hmem
      · intro u hu
        rcases ih.2.2.2.2.2.2.2 u hu with hq | hws
        · exact Or.inl hq
        · exact Or.inr (List.mem_cons_of_mem w hws)
    · simp only [hwm, ↓reduceIte]
      have hwNotVis : w ∉ visited := fun h => hwm ((hEq w).mpr (Or.inl h))
      have hwNotQ : w ∉ q := fun h => hwm ((hEq w).mpr (Or.inr h))
      have hqDom' : ∀ u ∈ q ++ [w], u ∈ dom := by
        intro u hu
        rcases List.mem_append.mp hu with hq | hsing
        · exact hqDom u hq
        · rcases List.mem_singleton.mp hsing with rfl
          exact hwDom
      have hmDom' : insert w marked ⊆ dom := Finset.insert_subset hwDom hmDom
      have hDisj' : ∀ x ∈ q ++ [w], x ∉ visited := by
        intro x hx
        rcases List.mem_append.mp hx with hq | hsing
        · exact hDisj x hq
        · rcases List.mem_singleton.mp hsing with rfl
          exact hwNotVis
      have hNodup' : (q ++ [w]).Nodup := by
        rw [List.nodup_append]
        refine ⟨hNodup, List.nodup_singleton w, ?_⟩
        intro a ha b hb hab
        rcases List.mem_singleton.mp hb with rfl
        subst hab
        exact hwNotQ ha
      have hEq' : ∀ x, x ∈ insert w marked ↔ x ∈ visited ∨ x ∈ q ++ [w] := by
        intro x
        simp only [Finset.mem_insert, List.mem_append, List.mem_singleton, hEq x]
        tauto
      have ih := enqueueUnmarked_structural dom ws (q ++ [w]) (insert w marked) visited
        hwsDom hqDom' hmDom' hDisj' hNodup' hEq'
      refine ⟨ih.1, ih.2.1, ih.2.2.1, ih.2.2.2.1, ih.2.2.2.2.1,
        Finset.Subset.trans (Finset.subset_insert w marked) ih.2.2.2.2.2.1, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with hxw | hmem
        · exact ih.2.2.2.2.2.1 (hxw ▸ Finset.mem_insert_self w marked)
        · exact ih.2.2.2.2.2.2.1 x hmem
      · intro u hu
        rcases ih.2.2.2.2.2.2.2 u hu with hq | hws
        · rcases List.mem_append.mp hq with hq0 | hsing
          · exact Or.inl hq0
          · rcases List.mem_singleton.mp hsing with rfl
            exact Or.inr List.mem_cons_self
        · exact Or.inr (List.mem_cons_of_mem w hws)

/-- Single expansion step of the altered BFS (`altered_path.ml`, `main.tex:763`): returns
`Sum.inl b` upon termination, or `Sum.inr (q', marked', visited')`. -/
def alteredBfsStep [DecidableEq V] (ops : GraphOps V G) (g : G) (v₂ : V)
    (q : List V) (marked visited : Finset V) : Sum Bool (List V × Finset V × Finset V) :=
  match q with
  | [] => Sum.inl false
  | v :: rest =>
    if ops.vertex.equal v v₂ then Sum.inl true
    else
      let (q', marked') := enqueueUnmarked (ops.succ g v) rest marked
      Sum.inr (q', marked', insert v visited)

/-- `alteredBfsStep` on an empty queue terminates with `false`. -/
@[simp]
theorem alteredBfsStep_nil [DecidableEq V] (ops : GraphOps V G) (g : G) (v₂ : V)
    (marked visited : Finset V) :
    alteredBfsStep ops g v₂ [] marked visited = Sum.inl false := by
  rfl

/-- `alteredBfsStep` equation on a nonempty queue. -/
theorem alteredBfsStep_cons [DecidableEq V] (ops : GraphOps V G) (g : G) (v₂ v : V)
    (rest : List V) (marked visited : Finset V) :
    alteredBfsStep ops g v₂ (v :: rest) marked visited =
      if ops.vertex.equal v v₂ then Sum.inl true
      else
        let (q', marked') := enqueueUnmarked (ops.succ g v) rest marked
        Sum.inr (q', marked', insert v visited) := by
  rfl

private def alteredBfsLoop [DecidableEq V] (ops : GraphOps V G) (g : G) (v₂ : V)
    (q : List V) (marked visited : Finset V)
    (hq : ∀ u ∈ q, u ∈ (ops.model g).dom)
    (hdisj : ∀ x ∈ q, x ∉ visited)
    (hnodup : q.Nodup)
    (heq : ∀ x, x ∈ marked ↔ x ∈ visited ∨ x ∈ q)
    (hmdom : marked ⊆ (ops.model g).dom) : Bool :=
  match q with
  | [] => false
  | v :: rest =>
    if ops.vertex.equal v v₂ then true
    else
      have hvDom : v ∈ (ops.model g).dom := hq v List.mem_cons_self
      have hvNotVis : v ∉ visited := hdisj v List.mem_cons_self
      have hvNotRest : v ∉ rest := (List.nodup_cons.mp hnodup).1
      have hRestNodup : rest.Nodup := (List.nodup_cons.mp hnodup).2
      have hDisjRest : ∀ x ∈ rest, x ∉ insert v visited := by
        intro x hx hmem
        rcases Finset.mem_insert.mp hmem with rfl | hvis
        · exact hvNotRest hx
        · exact hdisj x (List.mem_cons_of_mem v hx) hvis
      have hEqRest : ∀ x, x ∈ marked ↔ x ∈ insert v visited ∨ x ∈ rest := by
        intro x
        simp only [heq x, Finset.mem_insert, List.mem_cons]
        tauto
      have hSpec := enqueueUnmarked_structural (ops.model g).dom (ops.succ g v) rest marked
        (insert v visited)
        (fun w hw => ops.mem_dom_of_mem_succ g hvDom hw)
        (fun u hu => hq u (List.mem_cons_of_mem v hu))
        hmdom hDisjRest hRestNodup hEqRest
      let res := enqueueUnmarked (ops.succ g v) rest marked
      alteredBfsLoop ops g v₂ res.1 res.2 (insert v visited)
        hSpec.1 hSpec.2.2.1 hSpec.2.2.2.1 hSpec.2.2.2.2.1 hSpec.2.1
termination_by ((ops.model g).dom \ visited).card
decreasing_by
  have hvSdiff : v ∈ (ops.model g).dom \ visited := Finset.mem_sdiff.mpr ⟨hvDom, hvNotVis⟩
  have hsub : (ops.model g).dom \ insert v visited =
      ((ops.model g).dom \ visited).erase v := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
    tauto
  rw [hsub]
  exact Finset.card_erase_lt_of_mem hvSdiff

private theorem alteredBfsLoop_spec [DecidableEq V] (ops : GraphOps V G) (g : G) (v₁ v₂ : V)
    (hv₁ : v₁ ∈ (ops.model g).dom) :
    ∀ (q : List V) (marked visited : Finset V)
      (hq : ∀ u ∈ q, u ∈ (ops.model g).dom)
      (hdisj : ∀ x ∈ q, x ∉ visited)
      (hnodup : q.Nodup)
      (heq : ∀ x, x ∈ marked ↔ x ∈ visited ∨ x ∈ q)
      (hmdom : marked ⊆ (ops.model g).dom)
      (_hInv : AlteredBfsInv (ops.model g) v₁ v₂ q marked visited),
      alteredBfsLoop ops g v₂ q marked visited hq hdisj hnodup heq hmdom = true ↔
        (ops.model g).HasPath v₁ v₂
  | [], marked, visited, hq, hdisj, hnodup, heq, hmdom, hInv => by
    rw [alteredBfsLoop.eq_def]
    simp only [Bool.false_eq_true, false_iff]
    intro hpath
    obtain ⟨w, hwQ, _, _⟩ := hInv.toBfsInv.completeness_invariant hpath
    cases hwQ
  | v :: rest, marked, visited, hq, hdisj, hnodup, heq, hmdom, hInv => by
    rw [alteredBfsLoop.eq_def]
    dsimp only
    by_cases hveq : ops.vertex.equal v v₂ = true
    · simp only [hveq, ↓reduceIte, true_iff]
      have hv2 : v = v₂ := (ops.vertex.equal_iff v v₂).mp hveq
      exact hv2 ▸ hInv.queue_reachable v List.mem_cons_self
    · have hne : v ≠ v₂ := fun h => hveq ((ops.vertex.equal_iff v v₂).mpr h)
      have hfalse : ops.vertex.equal v v₂ = false := (ops.vertex.equal_eq_false_iff v v₂).mpr hne
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
      have hvDom : v ∈ (ops.model g).dom := hq v List.mem_cons_self
      have hvNotVis : v ∉ visited := hdisj v List.mem_cons_self
      have hvNotRest : v ∉ rest := (List.nodup_cons.mp hnodup).1
      have hRestNodup : rest.Nodup := (List.nodup_cons.mp hnodup).2
      have hDisjRest : ∀ x ∈ rest, x ∉ insert v visited := by
        intro x hx hmem
        rcases Finset.mem_insert.mp hmem with rfl | hvis
        · exact hvNotRest hx
        · exact hdisj x (List.mem_cons_of_mem v hx) hvis
      have hEqRest : ∀ x, x ∈ marked ↔ x ∈ insert v visited ∨ x ∈ rest := by
        intro x
        simp only [heq x, Finset.mem_insert, List.mem_cons]
        tauto
      have hSpec := enqueueUnmarked_structural (ops.model g).dom (ops.succ g v) rest marked
        (insert v visited)
        (fun w hw => ops.mem_dom_of_mem_succ g hvDom hw)
        (fun u hu => hq u (List.mem_cons_of_mem v hu))
        hmdom hDisjRest hRestNodup hEqRest
      have hReach' : ∀ u ∈ (enqueueUnmarked (ops.succ g v) rest marked).1,
          (ops.model g).HasPath v₁ u := by
        intro u hu
        rcases hSpec.2.2.2.2.2.2.2 u hu with hrest | hsucc
        · exact hInv.queue_reachable u (List.mem_cons_of_mem v hrest)
        · exact (ops.model g).hasPath_step hv₁ (hInv.queue_reachable v List.mem_cons_self)
            ((GraphModel.edge_iff _ _ _).mpr ((ops.mem_succ_iff g v hvDom u).mp hsucc))
      have hInv' : AlteredBfsInv (ops.model g) v₁ v₂
          (enqueueUnmarked (ops.succ g v) rest marked).1
          (enqueueUnmarked (ops.succ g v) rest marked).2
          (insert v visited) := by
        refine ⟨hSpec.1, hSpec.2.1, hSpec.2.2.1, hSpec.2.2.2.1, hSpec.2.2.2.2.1,
          hReach', ?_, hSpec.2.2.2.2.2.1 hInv.start_marked, ?_⟩
        · intro hmem
          rcases Finset.mem_insert.mp hmem with h2 | hvis
          · exact hne h2.symm
          · exact hInv.target_not_visited hvis
        · intro u hu s hus
          rcases Finset.mem_insert.mp hu with huv | hvis
          · subst huv
            exact hSpec.2.2.2.2.2.2.1 s
              ((ops.mem_succ_iff g u hvDom s).mpr ((GraphModel.edge_iff _ _ _).mp hus))
          · exact hSpec.2.2.2.2.2.1 (hInv.frontier_closed u hvis s hus)
      exact alteredBfsLoop_spec ops g v₁ v₂ hv₁
        (enqueueUnmarked (ops.succ g v) rest marked).1
        (enqueueUnmarked (ops.succ g v) rest marked).2
        (insert v visited) _ _ _ _ _ hInv'
termination_by _ _ visited _ _ _ _ _ _ => ((ops.model g).dom \ visited).card
decreasing_by
  have hvSdiff : v ∈ (ops.model g).dom \ visited := Finset.mem_sdiff.mpr ⟨hvDom, hvNotVis⟩
  have hsub : (ops.model g).dom \ insert v visited =
      ((ops.model g).dom \ visited).erase v := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
    tauto
  rw [hsub]
  exact Finset.card_erase_lt_of_mem hvSdiff

/-- Alternative breadth-first path checking (`altered_path.ml`, `main.tex:763`) using a
`marked` table to keep `visited` and `q` disjoint and `q` duplicate-free. -/
def alteredCheckPath (ops : GraphOps V G) (g : G) (v₁ v₂ : V)
    (hv₁ : v₁ ∈ (ops.model g).dom) : Bool :=
  let : DecidableEq V := ops.vertex.toDecidableEq
  alteredBfsLoop ops g v₂ [v₁] {v₁} ∅
    (fun u hu => by rcases List.mem_singleton.mp hu with rfl; exact hv₁)
    (fun _ _ h => Finset.notMem_empty _ h)
    (List.nodup_singleton v₁)
    (fun x => by simp)
    (Finset.singleton_subset_iff.mpr hv₁)

/-- **Soundness and completeness of `altered_path` (`main.tex:763`)**: `alteredCheckPath`
returns `true` iff there exists a path from `v₁` to `v₂` in `ops.model g`. -/
theorem alteredCheckPath_eq_true_iff (ops : GraphOps V G) (g : G) (v₁ v₂ : V)
    (hv₁ : v₁ ∈ (ops.model g).dom) :
    alteredCheckPath ops g v₁ v₂ hv₁ = true ↔ (ops.model g).HasPath v₁ v₂ := by
  let : DecidableEq V := ops.vertex.toDecidableEq
  dsimp only [alteredCheckPath]
  refine alteredBfsLoop_spec ops g v₁ v₂ hv₁ [v₁] {v₁} ∅ _ _ _ _ _
    ⟨?_, Finset.singleton_subset_iff.mpr hv₁, fun _ _ h => Finset.notMem_empty _ h,
      List.nodup_singleton v₁, fun x => by simp, ?_, Finset.notMem_empty _,
      Finset.mem_singleton_self v₁, ?_⟩
  · intro u hu
    rcases List.mem_singleton.mp hu with rfl
    exact hv₁
  · intro v' hv'
    rcases List.mem_singleton.mp hv' with hv'eq
    rw [hv'eq]
    exact (ops.model g).hasPath_refl v₁
  · intro v hv
    exact absurd hv (Finset.notMem_empty _)

/-- Extensional equivalence of the original and altered BFS implementations (`main.tex:763`). -/
theorem alteredCheckPath_eq_checkPath (ops : GraphOps V G) (g : G) (v₁ v₂ : V)
    (hv₁ : v₁ ∈ (ops.model g).dom) :
    alteredCheckPath ops g v₁ v₂ hv₁ = checkPath ops g v₁ v₂ hv₁ := by
  apply Bool.eq_iff_iff.mpr
  rw [alteredCheckPath_eq_true_iff, checkPath_eq_true_iff]

end Papers.arxiv_2207_09854
