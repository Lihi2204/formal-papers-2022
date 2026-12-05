module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Domagoj Vrgoč, "Evaluating regular path
   queries under the all-shortest paths semantics", arXiv:2204.11137,
   https://arxiv.org/abs/2204.11137. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_11137.Defs
public import Papers.arxiv_2204_11137.LabelledBFS
public import Mathlib.Data.Fintype.Card

import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

/-!
# Edge-Labelled Smart-Backtracking Enumeration and Exact Shortest-Path Counting

Provides the edge-labelled DFS smart-backtracking enumeration engine and exact counting theorem
on top of `LabelledBFS.lean`, used by `RPQEval.lean` to prove Algorithms 4 and 5 and Theorems 4–5:

- `LEnumEvent`, `LEnumMode`, `LSmartEnumState`, `lEnumStep`, `lEnumTrace`: atomic `O(1)`-per-step
  smart-backtracking enumerator over an edge-labelled shortest-path predecessor DAG.
- `lDagPathsAux_spec`: soundness, completeness, and uniqueness (`Nodup`) of labelled DAG unfolding,
  faithfully distinguishing parallel edges carrying distinct labels.
- `lEnumTrace_next_path`, `lSmartEnum_full_run`: output-linear delay `≤ 2 · s.outputSize + 2` per
  emitted `LPathSeq`, `1`-step termination, and total step bound `≤ 4 · |O| + 1` for any list of
  reachable target vertices.
- `lBfsRun_numPaths_eq_length`, `lCountBfsRun_correct`: exact equality between `numPaths`
  computed by counting BFS (`alg:count`) and the number of distinct shortest labelled paths.
-/

public section

namespace Papers.arxiv_2204_11137

/-! ## 1. Edge-Labelled Smart-Backtracking DFS Enumerator -/

/-- Atomic events emitted by the edge-labelled smart-backtracking path enumerator. -/
inductive LEnumEvent (V : Type*) (α : Type*)
  /-- Internal constant-time transition. -/
  | silent : LEnumEvent V α
  /-- Write the starting vertex `n₁` of the current path. -/
  | writeStart (u : V) : LEnumEvent V α
  /-- Write one labelled step `(aᵢ, nᵢ₊₁)` of the current path. -/
  | writeStep (a : α) (w : V) : LEnumEvent V α
  /-- End-of-path delimiter completing the current path. -/
  | endPath : LEnumEvent V α
  /-- Enumeration finished; no more shortest paths exist. -/
  | done : LEnumEvent V α
deriving DecidableEq

/-- Execution mode of the edge-labelled smart-backtracking enumerator. -/
inductive LEnumMode (V : Type*) (α : Type*)
  /-- Ready to pop the next fork or next target. -/
  | idle : LEnumMode V α
  /-- Descending from `u` towards `v`, having accumulated suffix steps `steps` from `u`. -/
  | descending (u : V) (steps : List (α × V)) : LEnumMode V α
  /-- Ready to emit the starting node `u` followed by `steps`. -/
  | emitStart (u : V) (steps : List (α × V)) : LEnumMode V α
  /-- Writing out the remaining `(a, w)` labelled steps one per atomic transition. -/
  | emitSteps (rem : List (α × V)) : LEnumMode V α
  /-- Terminal halted state. -/
  | halted : LEnumMode V α
deriving DecidableEq

/-- Concrete state of the edge-labelled smart-backtracking DFS enumerator. -/
structure LSmartEnumState (V : Type*) (α : Type*) where
  /-- Remaining reachable target vertices. -/
  targets : List V
  /-- Fork stack storing `(u, stepsFromU, remainingPreds)` with `remainingPreds ≠ []`. -/
  forks : List (V × List (α × V) × List (α × V))
  /-- Current execution mode. -/
  mode : LEnumMode V α
deriving DecidableEq

/-- Initial edge-labelled enumerator state for a list of target vertices. -/
def lSmartEnumInit {V α : Type*} (targets : List V) : LSmartEnumState V α :=
  ⟨targets, [], .idle⟩

/-- One atomic `O(1)` transition of the edge-labelled smart-backtracking enumerator. -/
def lEnumStep {V α : Type*} [DecidableEq V] (v : V) (predsOf : V → List (α × V))
    (st : LSmartEnumState V α) : LEnumEvent V α × LSmartEnumState V α :=
  match st.mode with
  | .halted => (.done, st)
  | .idle =>
    match st.forks with
    | (u, steps, (a, p) :: ps) :: rest =>
      let forks' := if ps.isEmpty then rest else (u, steps, ps) :: rest
      (.silent, ⟨st.targets, forks', .descending p ((a, u) :: steps)⟩)
    | (_, _, []) :: rest =>
      (.silent, ⟨st.targets, rest, .idle⟩)
    | [] =>
      match st.targets with
      | t :: ts => (.silent, ⟨ts, [], .descending t []⟩)
      | [] => (.done, ⟨[], [], .halted⟩)
  | .descending u steps =>
    if u = v then
      (.silent, ⟨st.targets, st.forks, .emitStart u steps⟩)
    else
      match predsOf u with
      | (a, p) :: ps =>
        let forks' := if ps.isEmpty then st.forks else (u, steps, ps) :: st.forks
        (.silent, ⟨st.targets, forks', .descending p ((a, u) :: steps)⟩)
      | [] => (.done, ⟨[], [], .halted⟩)
  | .emitStart u steps =>
    (.writeStart u, ⟨st.targets, st.forks, .emitSteps steps⟩)
  | .emitSteps rem =>
    match rem with
    | (a, w) :: xs => (.writeStep a w, ⟨st.targets, st.forks, .emitSteps xs⟩)
    | [] => (.endPath, ⟨st.targets, st.forks, .idle⟩)

/-- Run `lEnumStep` for `k` atomic steps. -/
def lEnumTrace {V α : Type*} [DecidableEq V] (v : V) (predsOf : V → List (α × V)) :
    ℕ → LSmartEnumState V α → List (LEnumEvent V α) × LSmartEnumState V α
  | 0, st => ([], st)
  | k + 1, st =>
    let (ev, st₁) := lEnumStep v predsOf st
    let (evs, st₂) := lEnumTrace v predsOf k st₁
    (ev :: evs, st₂)

/-- Decode an edge-labelled event stream into the list of completed `LPathSeq` outputs. -/
def decodeLPaths {V α : Type*} :
    List (LEnumEvent V α) → Option (LPathSeq V α) → List (LPathSeq V α)
  | [], _ => []
  | .silent :: rest, cur => decodeLPaths rest cur
  | .writeStart u :: rest, _ => decodeLPaths rest (some ⟨u, []⟩)
  | .writeStep a w :: rest, some s => decodeLPaths rest (some ⟨s.start, s.steps ++ [(a, w)]⟩)
  | .writeStep _ _ :: rest, none => decodeLPaths rest none
  | .endPath :: rest, some s => s :: decodeLPaths rest none
  | .endPath :: rest, none => decodeLPaths rest none
  | .done :: _, _ => []

@[simp]
theorem decodeLPaths_nil {V α : Type*} (cur : Option (LPathSeq V α)) :
    decodeLPaths ([] : List (LEnumEvent V α)) cur = [] := by
  rfl

@[simp]
theorem decodeLPaths_cons_silent {V α : Type*} (rest : List (LEnumEvent V α))
    (cur : Option (LPathSeq V α)) :
    decodeLPaths (.silent :: rest) cur = decodeLPaths rest cur := by
  rfl

@[simp]
theorem decodeLPaths_cons_writeStart {V α : Type*} (u : V) (rest : List (LEnumEvent V α))
    (cur : Option (LPathSeq V α)) :
    decodeLPaths (.writeStart u :: rest) cur = decodeLPaths rest (some ⟨u, []⟩) := by
  rfl

@[simp]
theorem decodeLPaths_cons_writeStep_some {V α : Type*} (a : α) (w : V)
    (rest : List (LEnumEvent V α)) (s : LPathSeq V α) :
    decodeLPaths (.writeStep a w :: rest) (some s) =
      decodeLPaths rest (some ⟨s.start, s.steps ++ [(a, w)]⟩) := by
  rfl

@[simp]
theorem decodeLPaths_cons_writeStep_none {V α : Type*} (a : α) (w : V)
    (rest : List (LEnumEvent V α)) :
    decodeLPaths (.writeStep a w :: rest) none = decodeLPaths rest none := by
  rfl

@[simp]
theorem decodeLPaths_cons_endPath_some {V α : Type*} (rest : List (LEnumEvent V α))
    (s : LPathSeq V α) :
    decodeLPaths (.endPath :: rest) (some s) = s :: decodeLPaths rest none := by
  rfl

@[simp]
theorem decodeLPaths_cons_endPath_none {V α : Type*} (rest : List (LEnumEvent V α)) :
    decodeLPaths (.endPath :: rest) none = decodeLPaths rest none := by
  rfl

@[simp]
theorem decodeLPaths_cons_done {V α : Type*} (rest : List (LEnumEvent V α))
    (cur : Option (LPathSeq V α)) :
    decodeLPaths (.done :: rest) cur = [] := by
  rfl

/-- Predicate certifying that `(isReach, distOf, predsOf)` is a valid edge-labelled shortest-path
predecessor DAG for `(G, v)`. -/
structure IsShortestLPathDag {V α : Type*} (G : Cslib.LTS V α) (v : V)
    (isReach : V → Prop) (distOf : V → ℕ) (predsOf : V → List (α × V)) : Prop where
  /-- Source `v` is marked reachable. -/
  reach_source : isReach v
  /-- Exact shortest-path distances. -/
  dist_spec : ∀ u, isReach u → HasShortestLDist G v u (distOf u)
  /-- Predecessor lists have no duplicate `(label, pred)` pairs. -/
  preds_nodup : ∀ u, isReach u → (predsOf u).Nodup
  /-- Exact predecessor characterization: `(p, a, u) ∈ E` and `dist(v, p) = dist(v, u) - 1`. -/
  mem_preds_iff : ∀ u, isReach u → ∀ a p,
    (a, p) ∈ predsOf u ↔ G.Tr p a u ∧ 0 < distOf u ∧ HasShortestLDist G v p (distOf u - 1)

/-- Pure recursive DFS unfolding of all shortest labelled paths from `v` through `u` followed
by `steps`. -/
def lDagPathsAux {V α : Type*} [DecidableEq V] (predsOf : V → List (α × V)) (v : V) :
    ℕ → V → List (α × V) → List (LPathSeq V α)
  | 0, u, steps => if u = v then [⟨v, steps⟩] else []
  | fuel + 1, u, steps =>
    if u = v then [⟨v, steps⟩]
    else (predsOf u).flatMap fun e ↦ lDagPathsAux predsOf v fuel e.2 ((e.1, u) :: steps)

theorem isShortestLPathDag_lBfsRun {V α : Type*} [Fintype V] [DecidableEq V]
    (G : GraphDB V α) (v : V) :
    IsShortestLPathDag G.toLTS v
      (fun u ↦ ((lBfsRun G v).visited u).isSome = true)
      (fun u ↦ match (lBfsRun G v).visited u with | some e => e.depth | none => 0)
      (fun u ↦ match (lBfsRun G v).visited u with | some e => e.preds | none => []) where
  reach_source := by simp [lBfsRun_visited_source]
  dist_spec u hu := by
    obtain ⟨eu, heu⟩ := Option.isSome_iff_exists.mp hu
    simpa [heu] using lBfsRun_dist G v u eu heu
  preds_nodup u hu := by
    obtain ⟨eu, heu⟩ := Option.isSome_iff_exists.mp hu
    simpa [heu] using lBfsRun_preds_nodup G v u eu heu
  mem_preds_iff u hu a p := by
    obtain ⟨eu, heu⟩ := Option.isSome_iff_exists.mp hu
    simpa [heu] using lBfsRun_mem_preds_iff G v u eu heu a p

private theorem lDag_pred_reach {V α : Type*} {G : Cslib.LTS V α} {v : V}
    {isReach : V → Prop} {distOf : V → ℕ} {predsOf : V → List (α × V)}
    (hdag : IsShortestLPathDag G v isReach distOf predsOf)
    (hreach_all : ∀ u, LReachable G v u → isReach u)
    {u : V} {e : α × V} (hu : isReach u) (he : e ∈ predsOf u) :
    isReach e.2 ∧ distOf e.2 + 1 = distOf u ∧ G.Tr e.2 e.1 u := by
  obtain ⟨htr, hpos, hdp⟩ := (hdag.mem_preds_iff u hu e.1 e.2).mp he
  obtain ⟨pp, _⟩ := hdp.exists_path
  have hpr : isReach e.2 := hreach_all e.2 (lReachable_iff.mpr ⟨pp⟩)
  have hdeq : distOf e.2 = distOf u - 1 := hasShortestLDist_unique (hdag.dist_spec e.2 hpr) hdp
  exact ⟨hpr, by omega, htr⟩

private theorem lDag_preds_nonempty {V α : Type*} {G : Cslib.LTS V α} {v : V}
    {isReach : V → Prop} {distOf : V → ℕ} {predsOf : V → List (α × V)}
    (hdag : IsShortestLPathDag G v isReach distOf predsOf)
    {u : V} (hu : isReach u) (hne : u ≠ v) : predsOf u ≠ [] := by
  have hdu := hdag.dist_spec u hu
  have hpos : 0 < distOf u := by
    by_contra h0
    have hz : distOf u = 0 := by omega
    rw [hz, hasShortestLDist_zero_iff] at hdu
    exact hne hdu
  obtain ⟨p, hp⟩ := hdu.exists_path
  obtain ⟨w, p', a, htr, hpeq⟩ := LPath.exists_snoc_of_length_pos p (by omega)
  have hp'_len : p'.length = distOf u - 1 := by
    rw [hpeq, LPath.length_snoc] at hp
    omega
  have hshort : IsShortestLPath G (p'.snoc a htr) := by
    rw [← hpeq, isShortestLPath_iff]
    exact fun q ↦ hp ▸ hdu.le_length q
  have hdw : HasShortestLDist G v w (distOf u - 1) :=
    hasShortestLDist_pred_of_snoc htr hshort hp'_len
  have hw_mem : (a, w) ∈ predsOf u := (hdag.mem_preds_iff u hu a w).mpr ⟨htr, hpos, hdw⟩
  exact List.ne_nil_of_mem hw_mem

/-- Exact soundness, completeness, and uniqueness (`Nodup`) of `lDagPathsAux` for target `u`. -/
theorem lDagPathsAux_spec {V α : Type*} [DecidableEq V] {G : Cslib.LTS V α} {v : V}
    {isReach : V → Prop} {distOf : V → ℕ} {predsOf : V → List (α × V)}
    (hdag : IsShortestLPathDag G v isReach distOf predsOf)
    (hreach_all : ∀ u, LReachable G v u → isReach u) :
    ∀ (d : ℕ) (u : V) (tail : List (α × V)),
      isReach u → distOf u = d →
      (lDagPathsAux predsOf v d u tail).Nodup ∧
      (∀ s, s ∈ lDagPathsAux predsOf v d u tail ↔
        ∃ p : LPath G v u, IsShortestLPath G p ∧ ⟨v, p.toSeq.steps ++ tail⟩ = s) := by
  intro d
  induction d with
  | zero =>
    intro u tail hu hdu
    have huv : u = v := hasShortestLDist_zero_iff.mp (hdu ▸ hdag.dist_spec u hu)
    subst huv
    simp only [lDagPathsAux, ↓reduceIte, List.nodup_singleton, List.mem_singleton, true_and]
    intro s
    constructor
    · rintro rfl
      exact ⟨.nil u, isShortestLPath_iff.mpr fun _ ↦ by simp, by simp⟩
    · rintro ⟨p, hsp, rfl⟩
      have hlen0 : p.length = 0 := by
        simpa only [LPath.length_nil, Nat.le_zero] using (isShortestLPath_iff.mp hsp) (.nil u)
      cases p with
      | nil _ => simp
      | cons _ _ _ => simp at hlen0
  | succ k ih =>
    intro u tail hu hdu
    have huv : u ≠ v := by
      intro hEq; subst hEq
      have := hasShortestLDist_unique (hdag.dist_spec u hu) (hasShortestLDist_self G u)
      omega
    simp only [lDagPathsAux, huv, ↓reduceIte]
    constructor
    · rw [List.nodup_flatMap]
      refine ⟨fun e he ↦ ?_, ?_⟩
      · obtain ⟨hpr, hdp, _⟩ := lDag_pred_reach hdag hreach_all hu he
        exact (ih e.2 ((e.1, u) :: tail) hpr (by omega)).1
      · refine (hdag.preds_nodup u hu).imp_of_mem ?_
        intro e₁ e₂ he₁ he₂ hne s hs₁ hs₂
        obtain ⟨hpr₁, hdp₁, _⟩ := lDag_pred_reach hdag hreach_all hu he₁
        obtain ⟨hpr₂, hdp₂, _⟩ := lDag_pred_reach hdag hreach_all hu he₂
        obtain ⟨gp₁, _, hseq₁⟩ := (ih e₁.2 ((e₁.1, u) :: tail) hpr₁ (by omega)).2 s |>.mp hs₁
        obtain ⟨gp₂, _, hseq₂⟩ := (ih e₂.2 ((e₂.1, u) :: tail) hpr₂ (by omega)).2 s |>.mp hs₂
        have hEqSteps := congrArg LPathSeq.steps (hseq₁.trans hseq₂.symm)
        have hEq2 : gp₁.toSeq.steps ++ [(e₁.1, u)] = gp₂.toSeq.steps ++ [(e₂.1, u)] := by
          have h1 : gp₁.toSeq.steps ++ (e₁.1, u) :: tail =
              (gp₁.toSeq.steps ++ [(e₁.1, u)]) ++ tail := by simp
          have h2 : gp₂.toSeq.steps ++ (e₂.1, u) :: tail =
              (gp₂.toSeq.steps ++ [(e₂.1, u)]) ++ tail := by simp
          exact List.append_cancel_right (h1.symm.trans (hEqSteps.trans h2))
        have hlast := congrArg List.getLast? hEq2
        simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
          List.getLast?_singleton, Option.some.injEq, Prod.mk.injEq] at hlast
        have ha_eq : e₁.1 = e₂.1 := hlast.1
        have hsteps_eq : gp₁.toSeq.steps = gp₂.toSeq.steps := by
          rw [ha_eq] at hEq2
          exact List.append_cancel_right hEq2
        have hseq_eq : gp₁.toSeq = gp₂.toSeq := by
          exact LPathSeq.ext (by simp) hsteps_eq
        have htgt := congrArg LPathSeq.target hseq_eq
        rw [LPath.toSeq_target, LPath.toSeq_target] at htgt
        exact hne (Prod.ext ha_eq htgt)
    · intro s
      rw [List.mem_flatMap]
      constructor
      · rintro ⟨e, he, hs⟩
        obtain ⟨hpr, hdp, htr⟩ := lDag_pred_reach hdag hreach_all hu he
        obtain ⟨gp, hsp, hseq⟩ := (ih e.2 ((e.1, u) :: tail) hpr (by omega)).2 s |>.mp hs
        have hgp_len : gp.length = k :=
          hasShortestLDist_unique (hasShortestLDist_of_isShortestLPath hsp)
            (by
              have hdpeq : distOf e.2 = k := by omega
              exact hdpeq ▸ hdag.dist_spec e.2 hpr)
        refine ⟨gp.snoc e.1 htr,
          isShortestLPath_snoc_of_dist hgp_len (hdu ▸ hdag.dist_spec u hu) htr, ?_⟩
        simpa [LPath.toSeq_snoc, List.append_assoc] using hseq
      · rintro ⟨gp, hsp, rfl⟩
        have hgp_len : gp.length = k + 1 :=
          hasShortestLDist_unique (hasShortestLDist_of_isShortestLPath hsp)
            (hdu ▸ hdag.dist_spec u hu)
        obtain ⟨p, gp', a, htr, hpeq⟩ := LPath.exists_snoc_of_length_pos gp (by omega)
        have hgp'_len : gp'.length = k := by
          rw [hpeq, LPath.length_snoc] at hgp_len
          omega
        have hdp : HasShortestLDist G v p k :=
          hasShortestLDist_pred_of_snoc htr (hpeq ▸ hsp) hgp'_len
        have hp_mem : (a, p) ∈ predsOf u :=
          (hdag.mem_preds_iff u hu a p).mpr ⟨htr, by omega, by simpa [hdu] using hdp⟩
        obtain ⟨hpr, hdp_eq, _⟩ := lDag_pred_reach hdag hreach_all hu hp_mem
        dsimp only at hpr hdp_eq
        refine ⟨(a, p), hp_mem, (ih p ((a, u) :: tail) hpr (by omega)).2 _ |>.mpr
          ⟨gp', isShortestLPath_iff.mpr (fun q ↦ hgp'_len ▸ hdp.le_length q), ?_⟩⟩
        rw [hpeq, LPath.toSeq_snoc, List.append_assoc, List.singleton_append]

/-- Specification of the remaining shortest labelled paths queued in an `.idle`
`LSmartEnumState`. -/
def lSmartEnumRemaining {V α : Type*} [DecidableEq V] (v : V) (distOf : V → ℕ)
    (predsOf : V → List (α × V)) (st : LSmartEnumState V α) : List (LPathSeq V α) :=
  st.forks.flatMap (fun f ↦ f.2.2.flatMap fun e ↦
      lDagPathsAux predsOf v (distOf e.2) e.2 ((e.1, f.1) :: f.2.1)) ++
    st.targets.flatMap fun t ↦ lDagPathsAux predsOf v (distOf t) t []

/-- Validity invariant for an `.idle` edge-labelled smart-backtracking enumerator state. -/
def LSmartEnumValid {V α : Type*} (isReach : V → Prop) (st : LSmartEnumState V α) : Prop :=
  st.mode = .idle ∧
  (∀ t ∈ st.targets, isReach t) ∧
  (∀ f ∈ st.forks, f.2.2 ≠ [] ∧ ∀ e ∈ f.2.2, isReach e.2)

theorem lSmartEnumRemaining_init {V α : Type*} [DecidableEq V] (v : V) (distOf : V → ℕ)
    (predsOf : V → List (α × V)) (targets : List V) :
    lSmartEnumRemaining v distOf predsOf (lSmartEnumInit targets) =
      targets.flatMap fun t ↦ lDagPathsAux predsOf v (distOf t) t [] := by
  simp [lSmartEnumRemaining, lSmartEnumInit]

theorem lSmartEnumValid_of_init {V α : Type*} {isReach : V → Prop} {targets : List V}
    (h : ∀ t ∈ targets, isReach t) : LSmartEnumValid isReach (lSmartEnumInit (α := α) targets) :=
  ⟨rfl, h, fun _ hf ↦ by cases hf⟩

private theorem lEnumTrace_add {V α : Type*} [DecidableEq V] (v : V) (predsOf : V → List (α × V))
    (k₁ k₂ : ℕ) (st : LSmartEnumState V α) :
    lEnumTrace v predsOf (k₁ + k₂) st =
      let r₁ := lEnumTrace v predsOf k₁ st
      let r₂ := lEnumTrace v predsOf k₂ r₁.2
      (r₁.1 ++ r₂.1, r₂.2) := by
  induction k₁ generalizing st with
  | zero => simp [lEnumTrace]
  | succ m ih =>
    rw [Nat.succ_add]
    simp only [lEnumTrace]
    rw [ih (lEnumStep v predsOf st).2]
    simp

private theorem decodeLPaths_emitSteps {V α : Type*} (u : V) (acc rem : List (α × V))
    (rest : List (LEnumEvent V α)) :
    decodeLPaths (rem.map (fun e ↦ LEnumEvent.writeStep e.1 e.2) ++ LEnumEvent.endPath :: rest)
      (some ⟨u, acc⟩) = ⟨u, acc ++ rem⟩ :: decodeLPaths rest none := by
  induction rem generalizing acc with
  | nil => simp
  | cons e xs ih =>
    rcases e with ⟨a, w⟩
    simp only [List.map_cons, List.cons_append, decodeLPaths_cons_writeStep_some]
    rw [ih (acc ++ [(a, w)]), List.append_assoc, List.singleton_append]

private theorem lEnumTrace_emitSteps {V α : Type*} [DecidableEq V] (v : V)
    (predsOf : V → List (α × V)) (targets : List V)
    (forks : List (V × List (α × V) × List (α × V))) (rem : List (α × V)) :
    lEnumTrace v predsOf (rem.length + 1) ⟨targets, forks, .emitSteps rem⟩ =
      (rem.map (fun e ↦ LEnumEvent.writeStep e.1 e.2) ++ [LEnumEvent.endPath],
        ⟨targets, forks, .idle⟩) := by
  induction rem with
  | nil => rfl
  | cons e xs ih =>
    rcases e with ⟨a, w⟩
    have hlen : ((a, w) :: xs).length + 1 = 1 + (xs.length + 1) := by simp; omega
    rw [hlen, lEnumTrace_add]
    have hstep1 : lEnumTrace v predsOf 1 ⟨targets, forks, .emitSteps ((a, w) :: xs)⟩ =
        ([.writeStep a w], ⟨targets, forks, .emitSteps xs⟩) := rfl
    rw [hstep1]
    dsimp only
    rw [ih]
    rfl

private theorem lEnumTrace_descending {V α : Type*} [DecidableEq V] {G : Cslib.LTS V α} {v : V}
    {isReach : V → Prop} {distOf : V → ℕ} {predsOf : V → List (α × V)}
    (hdag : IsShortestLPathDag G v isReach distOf predsOf)
    (hreach_all : ∀ u, LReachable G v u → isReach u) :
    ∀ (d : ℕ) (u : V) (steps : List (α × V)) (targets : List V)
      (forks : List (V × List (α × V) × List (α × V))),
      isReach u → distOf u = d →
      (∀ t ∈ targets, isReach t) →
      (∀ f ∈ forks, f.2.2 ≠ [] ∧ ∀ e ∈ f.2.2, isReach e.2) →
      ∃ (π : LPathSeq V α) (st' : LSmartEnumState V α) (evs : List (LEnumEvent V α)),
        lEnumTrace v predsOf (d + (d + steps.length + 1) + 2)
          ⟨targets, forks, .descending u steps⟩ = (evs, st') ∧
        LSmartEnumValid isReach st' ∧
        decodeLPaths evs none = [π] ∧
        π.outputSize = d + steps.length + 1 ∧
        π :: lSmartEnumRemaining v distOf predsOf st' =
          lDagPathsAux predsOf v d u steps ++
            lSmartEnumRemaining v distOf predsOf ⟨targets, forks, .idle⟩ := by
  intro d
  induction d with
  | zero =>
    intro u steps targets forks hu hdu htg hfk
    have huv : u = v := hasShortestLDist_zero_iff.mp (hdu ▸ hdag.dist_spec u hu)
    subst huv
    refine ⟨⟨u, steps⟩, ⟨targets, forks, .idle⟩,
      .silent :: .writeStart u ::
        (steps.map (fun e ↦ LEnumEvent.writeStep e.1 e.2) ++ [LEnumEvent.endPath]),
      ?_, ?_, ?_, ?_, ?_⟩
    · have hsteps : 0 + (0 + steps.length + 1) + 2 = 1 + (1 + (steps.length + 1)) := by omega
      rw [hsteps, lEnumTrace_add]
      have hstep1 : lEnumTrace u predsOf 1 ⟨targets, forks, .descending u steps⟩ =
          ([.silent], ⟨targets, forks, .emitStart u steps⟩) := by
        simp [lEnumTrace, lEnumStep]
      rw [hstep1]
      dsimp only
      rw [lEnumTrace_add]
      have hstep2 : lEnumTrace u predsOf 1 ⟨targets, forks, .emitStart u steps⟩ =
          ([.writeStart u], ⟨targets, forks, .emitSteps steps⟩) := rfl
      rw [hstep2]
      dsimp only
      rw [lEnumTrace_emitSteps]
      rfl
    · exact ⟨rfl, htg, hfk⟩
    · simpa using decodeLPaths_emitSteps u [] steps []
    · simp
    · simp [lDagPathsAux]
  | succ k ih =>
    intro u steps targets forks hu hdu htg hfk
    have huv : u ≠ v := by
      intro hEq; subst hEq
      have := hasShortestLDist_unique (hdag.dist_spec u hu) (hasShortestLDist_self G u)
      omega
    have hne : predsOf u ≠ [] := lDag_preds_nonempty hdag hu huv
    cases hps : predsOf u with
    | nil => exact absurd hps hne
    | cons ep ps =>
      rcases ep with ⟨a, p⟩
      have hp_mem : (a, p) ∈ predsOf u := by rw [hps]; exact List.mem_cons_self ..
      obtain ⟨hpr, hdp, _⟩ := lDag_pred_reach hdag hreach_all hu hp_mem
      let forks₁ := if ps.isEmpty then forks else (u, steps, ps) :: forks
      have hfk₁ : ∀ f ∈ forks₁, f.2.2 ≠ [] ∧ ∀ e ∈ f.2.2, isReach e.2 := by
        intro f hf
        dsimp only [forks₁] at hf
        split_ifs at hf with hempty
        · exact hfk f hf
        · simp only [List.mem_cons] at hf
          rcases hf with rfl | hf
          · refine ⟨?_, fun e he ↦ ?_⟩
            · intro hnil; exact hempty (List.isEmpty_iff.mpr hnil)
            · have heu : e ∈ predsOf u := by rw [hps]; exact List.mem_cons_of_mem (a, p) he
              exact (lDag_pred_reach hdag hreach_all hu heu).1
          · exact hfk f hf
      have hrem₁ : lSmartEnumRemaining v distOf predsOf ⟨targets, forks₁, .idle⟩ =
          ps.flatMap (fun e ↦ lDagPathsAux predsOf v k e.2 ((e.1, u) :: steps)) ++
            lSmartEnumRemaining v distOf predsOf ⟨targets, forks, .idle⟩ := by
        dsimp only [forks₁, lSmartEnumRemaining]
        split_ifs with hempty
        · have hnil : ps = [] := List.isEmpty_iff.mp hempty
          simp [hnil]
        · simp only [List.flatMap_cons, List.append_assoc]
          congr 1
          refine List.flatMap_congr fun e he ↦ ?_
          have heu : e ∈ predsOf u := by rw [hps]; exact List.mem_cons_of_mem (a, p) he
          obtain ⟨_, hde, _⟩ := lDag_pred_reach hdag hreach_all hu heu
          have hdek : distOf e.2 = k := by omega
          rw [hdek]
      obtain ⟨π, st', evs', htr', hval', hdec', hlen', hrem'⟩ :=
        ih p ((a, u) :: steps) targets forks₁ hpr (by dsimp only at hdp; omega) htg hfk₁
      refine ⟨π, st', .silent :: evs', ?_, hval', ?_, ?_, ?_⟩
      · have hsteps : k + 1 + (k + 1 + steps.length + 1) + 2 =
            1 + (k + (k + ((a, u) :: steps).length + 1) + 2) := by
          simp only [List.length_cons]; omega
        rw [hsteps, lEnumTrace_add]
        have hstep1 : lEnumTrace v predsOf 1 ⟨targets, forks, .descending u steps⟩ =
            ([.silent], ⟨targets, forks₁, .descending p ((a, u) :: steps)⟩) := by
          simp [lEnumTrace, lEnumStep, huv, hps, forks₁]
        rw [hstep1]
        dsimp only
        rw [htr']
        rfl
      · simpa using hdec'
      · simp only [List.length_cons] at hlen'
        omega
      · rw [hrem', hrem₁]
        simp only [lDagPathsAux, huv, ↓reduceIte, hps, List.flatMap_cons, List.append_assoc]

/-- **Single-burst output-linear delay lemma (edge-labelled)**: from any valid `.idle` state,
`lEnumStep` emits the next shortest labelled path `π` in at most `2 · π.outputSize + 2` atomic
steps, and halts in `1` step once all outputs have been emitted. -/
theorem lEnumTrace_next_path {V α : Type*} [DecidableEq V] {G : Cslib.LTS V α} {v : V}
    {isReach : V → Prop} {distOf : V → ℕ} {predsOf : V → List (α × V)}
    (hdag : IsShortestLPathDag G v isReach distOf predsOf)
    (hreach_all : ∀ u, LReachable G v u → isReach u)
    (st : LSmartEnumState V α) (hval : LSmartEnumValid isReach st) :
    match lSmartEnumRemaining v distOf predsOf st with
    | [] => lEnumStep v predsOf st = (.done, ⟨[], [], .halted⟩)
    | π :: rest =>
      ∃ (delay : ℕ) (st' : LSmartEnumState V α) (evs : List (LEnumEvent V α)),
        delay ≤ 2 * π.outputSize + 2 ∧
        lEnumTrace v predsOf delay st = (evs, st') ∧
        LSmartEnumValid isReach st' ∧
        decodeLPaths evs none = [π] ∧
        lSmartEnumRemaining v distOf predsOf st' = rest := by
  rcases st with ⟨targets, forks, mode⟩
  rcases hval with ⟨rfl, htg, hfk⟩
  cases forks with
  | nil =>
    cases targets with
    | nil => simp [lSmartEnumRemaining, lEnumStep]
    | cons t ts =>
      have ht : isReach t := htg t (List.mem_cons_self ..)
      have hts : ∀ x ∈ ts, isReach x := fun x hx ↦ htg x (List.mem_cons_of_mem t hx)
      obtain ⟨π, st', evs, htr, hval', hdec, hlen, hrem⟩ :=
        lEnumTrace_descending hdag hreach_all (distOf t) t [] ts [] ht rfl hts
          (fun _ hf ↦ by cases hf)
      have hrem_eq : lSmartEnumRemaining v distOf predsOf ⟨t :: ts, [], .idle⟩ =
          π :: lSmartEnumRemaining v distOf predsOf st' := by
        rw [hrem]; simp [lSmartEnumRemaining]
      rw [hrem_eq]
      refine ⟨1 + (distOf t + (distOf t + ([] : List (α × V)).length + 1) + 2), st',
        .silent :: evs, ?_, ?_, hval', ?_, rfl⟩
      · simp only [List.length_nil] at hlen ⊢
        omega
      · rw [lEnumTrace_add]
        have hstep1 : lEnumTrace v predsOf 1 ⟨t :: ts, [], .idle⟩ =
            ([.silent], ⟨ts, [], .descending t []⟩) := by
          simp [lEnumTrace, lEnumStep]
        rw [hstep1]
        dsimp only
        rw [htr]
        rfl
      · simpa using hdec
  | cons f restForks =>
    rcases f with ⟨u, steps, ps⟩
    have hf := hfk (u, steps, ps) (List.mem_cons_self ..)
    obtain ⟨hps_ne, hps_reach⟩ := hf
    cases ps with
    | nil => exact absurd rfl hps_ne
    | cons ep ps' =>
      rcases ep with ⟨a, p⟩
      have hp : isReach p := hps_reach (a, p) (List.mem_cons_self ..)
      let forks₁ := if ps'.isEmpty then restForks else (u, steps, ps') :: restForks
      have hfk₁ : ∀ g ∈ forks₁, g.2.2 ≠ [] ∧ ∀ e ∈ g.2.2, isReach e.2 := by
        intro g hg
        dsimp only [forks₁] at hg
        split_ifs at hg with hempty
        · exact hfk g (List.mem_cons_of_mem _ hg)
        · simp only [List.mem_cons] at hg
          rcases hg with rfl | hg
          · refine ⟨?_, fun e he ↦ hps_reach e (List.mem_cons_of_mem (a, p) he)⟩
            intro hnil; exact hempty (List.isEmpty_iff.mpr hnil)
          · exact hfk g (List.mem_cons_of_mem _ hg)
      obtain ⟨π, st', evs, htr, hval', hdec, hlen, hrem⟩ :=
        lEnumTrace_descending hdag hreach_all (distOf p) p ((a, u) :: steps) targets forks₁ hp rfl
          htg hfk₁
      have hrem_eq : lSmartEnumRemaining v distOf predsOf
          ⟨targets, (u, steps, (a, p) :: ps') :: restForks, .idle⟩ =
          π :: lSmartEnumRemaining v distOf predsOf st' := by
        rw [hrem]
        dsimp only [lSmartEnumRemaining, forks₁]
        split_ifs with hempty
        · have hnil : ps' = [] := List.isEmpty_iff.mp hempty
          simp [hnil, List.append_assoc]
        · simp [List.append_assoc]
      rw [hrem_eq]
      refine ⟨1 + (distOf p + (distOf p + ((a, u) :: steps).length + 1) + 2), st',
        .silent :: evs, ?_, ?_, hval', ?_, rfl⟩
      · simp only [List.length_cons] at hlen ⊢
        omega
      · rw [lEnumTrace_add]
        have hstep1 : lEnumTrace v predsOf 1
            ⟨targets, (u, steps, (a, p) :: ps') :: restForks, .idle⟩ =
            ([.silent], ⟨targets, forks₁, .descending p ((a, u) :: steps)⟩) := by
          simp [lEnumTrace, lEnumStep, forks₁]
        rw [hstep1]
        dsimp only
        rw [htr]
        rfl
      · simpa using hdec

/-- Full enumeration theorem for the edge-labelled smart-backtracking enumerator on ANY valid
shortest-path DAG and ANY list of reachable targets: worst-case delay `≤ 2 · s.outputSize + 2`,
`1`-step termination, and total steps `≤ 4 · |O| + 1`. -/
theorem lSmartEnum_full_run {V α : Type*} [DecidableEq V] {G : Cslib.LTS V α} {v : V}
    {isReach : V → Prop} {distOf : V → ℕ} {predsOf : V → List (α × V)}
    (hdag : IsShortestLPathDag G v isReach distOf predsOf)
    (hreach_all : ∀ u, LReachable G v u → isReach u)
    (st : LSmartEnumState V α) (hval : LSmartEnumValid isReach st) :
    ∃ (bursts : List (LPathSeq V α × ℕ)),
      bursts.map Prod.fst = lSmartEnumRemaining v distOf predsOf st ∧
      (∀ b ∈ bursts, b.2 ≤ 2 * b.1.outputSize + 2) ∧
      (lEnumTrace v predsOf ((bursts.map Prod.snd).sum + 1) st).2 = ⟨[], [], .halted⟩ ∧
      (bursts.map Prod.snd).sum + 1 ≤
        4 * LPathSeq.totalOutputSize (lSmartEnumRemaining v distOf predsOf st) + 1 := by
  suffices hrec : ∀ (n : ℕ) (st : LSmartEnumState V α),
      LSmartEnumValid isReach st →
      (lSmartEnumRemaining v distOf predsOf st).length = n →
      ∃ (bursts : List (LPathSeq V α × ℕ)),
        bursts.map Prod.fst = lSmartEnumRemaining v distOf predsOf st ∧
        (∀ b ∈ bursts, b.2 ≤ 2 * b.1.outputSize + 2) ∧
        (lEnumTrace v predsOf ((bursts.map Prod.snd).sum + 1) st).2 = ⟨[], [], .halted⟩ ∧
        (bursts.map Prod.snd).sum + 1 ≤
          4 * LPathSeq.totalOutputSize (lSmartEnumRemaining v distOf predsOf st) + 1 from
    hrec (lSmartEnumRemaining v distOf predsOf st).length st hval rfl
  intro n
  induction n with
  | zero =>
    intro st hval hlen
    have hnil : lSmartEnumRemaining v distOf predsOf st = [] := List.eq_nil_of_length_eq_zero hlen
    have hnext := lEnumTrace_next_path hdag hreach_all st hval
    rw [hnil] at hnext
    refine ⟨[], by simp [hnil], (fun _ h ↦ by cases h), ?_,
      by simp [LPathSeq.totalOutputSize_eq_sum, hnil]⟩
    simp [lEnumTrace, hnext]
  | succ m ih =>
    intro st hval hlen
    have hnext := lEnumTrace_next_path hdag hreach_all st hval
    cases hrem : lSmartEnumRemaining v distOf predsOf st with
    | nil => simp [hrem] at hlen
    | cons π rest =>
      rw [hrem] at hnext hlen
      obtain ⟨delay, st', evs, hdelay, htr, hval', _, hrem'⟩ := hnext
      have hlen' : (lSmartEnumRemaining v distOf predsOf st').length = m := by
        rw [hrem']
        simpa using hlen
      obtain ⟨restBursts, hmap, hdel, hhalt, htot⟩ := ih st' hval' hlen'
      refine ⟨(π, delay) :: restBursts, ?_, ?_, ?_, ?_⟩
      · simp [hmap, hrem']
      · intro b hb
        simp only [List.mem_cons] at hb
        rcases hb with rfl | hb
        · exact hdelay
        · exact hdel b hb
      · simp only [List.map_cons, List.sum_cons]
        rw [Nat.add_assoc, lEnumTrace_add, htr]
        simpa using hhalt
      · have hπpos : 1 ≤ π.outputSize := by rw [LPathSeq.outputSize_eq]; omega
        simp only [List.map_cons, List.sum_cons, LPathSeq.totalOutputSize_eq_sum] at htot ⊢
        rw [hrem'] at htot
        omega

/-! ## 2. Exact Counting Theorem (`numPaths` = Number of Shortest Labelled Paths) -/

/-- Exact shortest-path counting theorem for `lBfsRun G v`: for every visited vertex `w` with
entry `ew`, `ew.numPaths` equals the exact length of `lDagPathsAux predsOf v ew.depth w tail`
(and hence the exact number of distinct shortest labelled paths from `v` to `w`). -/
theorem lBfsRun_numPaths_eq_length {V α : Type*} [Fintype V] [DecidableEq V]
    (G : GraphDB V α) (v : V) :
    let s := lBfsRun G v
    let predsOf := fun u ↦ match s.visited u with | some e => e.preds | none => []
    ∀ (d : ℕ) (w : V) (ew : LBfsEntry V α) (tail : List (α × V)),
      s.visited w = some ew → ew.depth = d →
      ew.numPaths = (lDagPathsAux predsOf v d w tail).length := by
  intro s predsOf d
  induction d with
  | zero =>
    intro w ew tail hw hdep
    have hdist := lBfsRun_dist G v w ew hw
    rw [hdep, hasShortestLDist_zero_iff] at hdist
    subst hdist
    have hsrc := lBfsRun_visited_source G w
    change s.visited w = some ⟨0, [], 1⟩ at hsrc
    rw [hsrc, Option.some.injEq] at hw
    subst hw
    simp [lDagPathsAux]
  | succ k ih =>
    intro w ew tail hw hdep
    have hne_v : w ≠ v := by
      intro hEq; subst hEq
      have hsrc := lBfsRun_visited_source G w
      change s.visited w = some ⟨0, [], 1⟩ at hsrc
      rw [hsrc, Option.some.injEq] at hw
      subst hw
      simp at hdep
    have hsum := lBfsRun_numPaths_eq_sum G v w ew hw (by omega)
    change ew.numPaths = (ew.preds.map fun e ↦
      match s.visited e.2 with | some ep => ep.numPaths | none => 0).sum at hsum
    rw [hsum]
    simp only [lDagPathsAux, hne_v, ↓reduceIte, predsOf, hw, List.length_flatMap]
    congr 1
    refine List.map_congr_left fun e he ↦ ?_
    obtain ⟨_, _, hdp⟩ := (lBfsRun_mem_preds_iff G v w ew hw e.1 e.2).mp he
    have hdp' : HasShortestLDist G.toLTS v e.2 k := by simpa [hdep] using hdp
    obtain ⟨pp, _⟩ := hdp'.exists_path
    have hp_vis : (s.visited e.2).isSome :=
      (lBfsRun_visited_iff_reachable G v e.2).mpr (lReachable_iff.mpr ⟨pp⟩)
    obtain ⟨ep, hep⟩ := Option.isSome_iff_exists.mp hp_vis
    have hdep_p : ep.depth = k := hasShortestLDist_unique (lBfsRun_dist G v e.2 ep hep) hdp'
    simpa [hep] using ih e.2 ep ((e.1, w) :: tail) hep hdep_p

/-- Exact correctness of `lCountBfsRun` (the low-memory counting BFS engine for Algorithm 5):
it runs in `≤ 3 |V| + |E| + 1` steps, visits precisely the reachable vertices, and for every
visited vertex `w` outputs `(d, cnt)` where `d` is the shortest distance and `cnt` equals the
exact number of distinct shortest labelled paths from `v` to `w`. -/
theorem lCountBfsRun_correct {V α : Type*} [Fintype V] [DecidableEq V]
    (G : GraphDB V α) (v : V) :
    (lCountBfsRun G v).steps ≤ 3 * Fintype.card V + G.edgeCount + 1 ∧
    (∀ w, ((lCountBfsRun G v).visited w).isSome ↔ LReachable G.toLTS v w) ∧
    (∀ w d cnt, (lCountBfsRun G v).visited w = some (d, cnt) →
      HasShortestLDist G.toLTS v w d ∧
      ∃ paths : List (LPathSeq V α),
        paths.Nodup ∧ paths.length = cnt ∧
        (∀ s, s ∈ paths ↔ ∃ p : LPath G.toLTS v w, IsShortestLPath G.toLTS p ∧ p.toSeq = s)) := by
  obtain ⟨hsteps, _, _, hvis⟩ := lCountBfsRun_eq_proj G v
  refine ⟨hsteps, ?_, ?_⟩
  · intro w
    rw [hvis w]
    simpa using lBfsRun_visited_iff_reachable G v w
  · intro w d cnt hw
    rw [hvis w, Option.map_eq_some_iff] at hw
    obtain ⟨ew, hew, hpair⟩ := hw
    have hd : ew.depth = d := by simpa using congrArg Prod.fst hpair
    have hcnt : ew.numPaths = cnt := by simpa using congrArg Prod.snd hpair
    refine ⟨hd ▸ lBfsRun_dist G v w ew hew, ?_⟩
    let predsOf := fun u ↦ match (lBfsRun G v).visited u with | some e => e.preds | none => []
    have hdag := isShortestLPathDag_lBfsRun G v
    have hreach_all : ∀ u, LReachable G.toLTS v u → ((lBfsRun G v).visited u).isSome = true :=
      fun u hu ↦ (lBfsRun_visited_iff_reachable G v u).mpr hu
    have hspec := lDagPathsAux_spec hdag hreach_all d w [] (by simp [hew]) (by simp [hew, hd])
    have hlen := lBfsRun_numPaths_eq_length G v d w ew [] hew hd
    refine ⟨lDagPathsAux predsOf v d w [], hspec.1, by rw [← hlen, hcnt], fun s ↦ ?_⟩
    rw [hspec.2 s]
    constructor <;> rintro ⟨p, hsp, hs⟩
    · refine ⟨p, hsp, ?_⟩
      exact LPathSeq.ext (by simp [← hs]) (by simpa using congrArg LPathSeq.steps hs)
    · refine ⟨p, hsp, ?_⟩
      exact LPathSeq.ext (by simp [← hs]) (by simp [← hs])

end Papers.arxiv_2204_11137

end
