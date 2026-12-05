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
public import Papers.arxiv_2204_11137.UnlabelledBFS
public import Mathlib.Data.Fintype.Card

import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

/-!
# Smart-Backtracking DFS Enumeration, Theorem 2, and Corollary 3

Formalizes the DFS DAG-enumeration phase of Algorithm 2 (`alg:plain`), Theorem 2 (`theo:enum`,
`main.tex:309-314`), and Corollary 3 (`main.tex:324-329`) from Domagoj Vrgoč,
*"Evaluating regular path queries under the all-shortest paths semantics"* (`arXiv:2204.11137`):

- `EnumEvent`, `EnumMode`, `SmartEnumState`, `enumStep`, `enumTrace`: atomic constant-time-per-step
  fork-stack backtracking machine (`main.tex:313`).
- `dagPathsAux_spec`: soundness, completeness, and uniqueness (`Nodup`) of the DAG path unfolding.
- `enumTrace_next_path`, `smartEnum_full_run`: exact worst-case output-linear delay
  `≤ 2 · π.length + 2` per emitted shortest path `π`, `1`-step termination, and total step bound
  `≤ 4 · |O| + 1`.
- `theorem_enum_all_shortest_paths`: **Theorem 2 (`theo:enum`)** (`O(|V| + |E| + |O|)` total time).
- `corollary_output_linear_delay`: **Corollary 3** (`O(|V| + |E|)` preprocessing + output-linear
  delay).
-/

public section

namespace Papers.arxiv_2204_11137

/-! ## 1. Smart-Backtracking DFS Enumeration Machine (`main.tex:309-329`) -/

/-- Atomic events emitted by the smart-backtracking shortest-path enumerator. -/
inductive EnumEvent (V : Type*)
  /-- Internal constant-time step (pop fork/target, descend one DAG edge, or begin emit). -/
  | silent : EnumEvent V
  /-- Output one vertex of the current shortest path. -/
  | writeNode (u : V) : EnumEvent V
  /-- End-of-path delimiter completing the current shortest path. -/
  | endPath : EnumEvent V
  /-- Enumeration finished; no more shortest paths exist. -/
  | done : EnumEvent V
deriving DecidableEq

/-- Execution mode of the smart-backtracking enumerator. -/
inductive EnumMode (V : Type*)
  /-- Ready to pick the next fork from `forks` or next target from `targets`. -/
  | idle : EnumMode V
  /-- Descending from vertex `u` towards `v`, having accumulated shortest-path suffix `suffix`. -/
  | descending (u : V) (suffix : List V) : EnumMode V
  /-- Writing out the vertices of the completed shortest path one symbol per step. -/
  | emitting (rem : List V) : EnumMode V
  /-- Terminal halted state. -/
  | halted : EnumMode V
deriving DecidableEq

/-- Concrete state of the smart-backtracking DFS enumerator (`main.tex:313`). -/
structure SmartEnumState (V : Type*) where
  /-- Remaining target vertices to enumerate shortest paths for. -/
  targets : List V
  /-- Fork stack storing `(suffixFromU, remainingPreds)` with `remainingPreds ≠ []`. -/
  forks : List (List V × List V)
  /-- Current atomic mode. -/
  mode : EnumMode V
deriving DecidableEq

/-- Initial enumerator state for a list of reachable target vertices. -/
def smartEnumInit {V : Type*} (targets : List V) : SmartEnumState V :=
  ⟨targets, [], .idle⟩

/-- One atomic `O(1)` transition of the smart-backtracking DFS enumerator. -/
def enumStep {V : Type*} [DecidableEq V] (v : V) (predsOf : V → List V)
    (st : SmartEnumState V) : EnumEvent V × SmartEnumState V :=
  match st.mode with
  | .halted => (.done, st)
  | .idle =>
    match st.forks with
    | (suf, p :: ps) :: rest =>
      let forks' := if ps.isEmpty then rest else (suf, ps) :: rest
      (.silent, ⟨st.targets, forks', .descending p (p :: suf)⟩)
    | (_, []) :: rest =>
      (.silent, ⟨st.targets, rest, .idle⟩)
    | [] =>
      match st.targets with
      | t :: ts => (.silent, ⟨ts, [], .descending t [t]⟩)
      | [] => (.done, ⟨[], [], .halted⟩)
  | .descending u suf =>
    if u = v then
      (.silent, ⟨st.targets, st.forks, .emitting suf⟩)
    else
      match predsOf u with
      | p :: ps =>
        let forks' := if ps.isEmpty then st.forks else (suf, ps) :: st.forks
        (.silent, ⟨st.targets, forks', .descending p (p :: suf)⟩)
      | [] => (.done, ⟨[], [], .halted⟩)
  | .emitting rem =>
    match rem with
    | x :: xs => (.writeNode x, ⟨st.targets, st.forks, .emitting xs⟩)
    | [] => (.endPath, ⟨st.targets, st.forks, .idle⟩)

/-- Run `enumStep` for `k` atomic steps, collecting emitted events in chronological order
and returning the final state. -/
def enumTrace {V : Type*} [DecidableEq V] (v : V) (predsOf : V → List V) :
    ℕ → SmartEnumState V → List (EnumEvent V) × SmartEnumState V
  | 0, st => ([], st)
  | k + 1, st =>
    let (ev, st₁) := enumStep v predsOf st
    let (evs, st₂) := enumTrace v predsOf k st₁
    (ev :: evs, st₂)

/-- Decode a full event stream into the list of completed paths delimited by `EnumEvent.endPath`. -/
def decodePaths {V : Type*} : List (EnumEvent V) → List V → List (List V)
  | [], _ => []
  | .silent :: rest, cur => decodePaths rest cur
  | .writeNode u :: rest, cur => decodePaths rest (cur ++ [u])
  | .endPath :: rest, cur => cur :: decodePaths rest []
  | .done :: _, _ => []

/-- Predicate certifying that `(isReach, distOf, predsOf)` is a valid shortest-path predecessor DAG
for `(G, v)`. -/
structure IsShortestPathDag {V : Type*} (G : Digraph V) (v : V)
    (isReach : V → Prop) (distOf : V → ℕ) (predsOf : V → List V) : Prop where
  /-- The source vertex `v` is marked reachable. -/
  reach_source : isReach v
  /-- `distOf u` equals the exact shortest distance from `v` to `u`. -/
  dist_spec : ∀ u, isReach u → HasShortestGDist G v u (distOf u)
  /-- Each predecessor list has no duplicate entries. -/
  preds_nodup : ∀ u, isReach u → (predsOf u).Nodup
  /-- Exact predecessor characterization: `(p, u) ∈ E` and `dist(v, p) = dist(v, u) - 1`. -/
  mem_preds_iff : ∀ u, isReach u → ∀ p,
    p ∈ predsOf u ↔ G.Adj p u ∧ 0 < distOf u ∧ HasShortestGDist G v p (distOf u - 1)

/-- Pure recursive DFS unfolding of all shortest paths ending with suffix `suf` from `u` down
to `v` in a predecessor DAG. -/
def dagPathsAux {V : Type*} [DecidableEq V] (predsOf : V → List V) (v : V) :
    ℕ → V → List V → List (List V)
  | 0, u, suf => if u = v then [suf] else []
  | fuel + 1, u, suf =>
    if u = v then [suf]
    else (predsOf u).flatMap fun p ↦ dagPathsAux predsOf v fuel p (p :: suf)

private theorem isShortestPathDag_bfsRun {V : Type*} [Fintype V] [DecidableEq V]
    (G : AdjGraph V) (v : V) :
    IsShortestPathDag G.toDigraph v
      (fun u ↦ ((bfsRun G v).visited u).isSome)
      (fun u ↦ match (bfsRun G v).visited u with | some e => e.depth | none => 0)
      (fun u ↦ match (bfsRun G v).visited u with | some e => e.preds | none => []) where
  reach_source := by simp [bfsRun_visited_source]
  dist_spec u hu := by
    obtain ⟨eu, heu⟩ := Option.isSome_iff_exists.mp hu
    simpa [heu] using bfsRun_dist G v u eu heu
  preds_nodup u hu := by
    obtain ⟨eu, heu⟩ := Option.isSome_iff_exists.mp hu
    simpa [heu] using bfsRun_preds_nodup G v u eu heu
  mem_preds_iff u hu p := by
    obtain ⟨eu, heu⟩ := Option.isSome_iff_exists.mp hu
    simpa [heu] using bfsRun_mem_preds_iff G v u eu heu p

private theorem dag_pred_reach {V : Type*} {G : Digraph V} {v : V}
    {isReach : V → Prop} {distOf : V → ℕ} {predsOf : V → List V}
    (hdag : IsShortestPathDag G v isReach distOf predsOf)
    (hreach_all : ∀ u, GReachable G v u → isReach u)
    {u p : V} (hu : isReach u) (hp : p ∈ predsOf u) :
    isReach p ∧ distOf p + 1 = distOf u ∧ G.Adj p u := by
  obtain ⟨hadj, hpos, hdp⟩ := (hdag.mem_preds_iff u hu p).mp hp
  obtain ⟨pp, _⟩ := hdp.exists_path
  have hpr : isReach p := hreach_all p (gReachable_iff.mpr ⟨pp⟩)
  have hdeq : distOf p = distOf u - 1 := hasShortestGDist_unique (hdag.dist_spec p hpr) hdp
  exact ⟨hpr, by omega, hadj⟩

private theorem dag_preds_nonempty {V : Type*} {G : Digraph V} {v : V}
    {isReach : V → Prop} {distOf : V → ℕ} {predsOf : V → List V}
    (hdag : IsShortestPathDag G v isReach distOf predsOf)
    {u : V} (hu : isReach u) (hne : u ≠ v) : predsOf u ≠ [] := by
  have hdu := hdag.dist_spec u hu
  have hpos : 0 < distOf u := by
    by_contra h0
    have hz : distOf u = 0 := by omega
    rw [hz, hasShortestGDist_zero_iff] at hdu
    exact hne hdu
  obtain ⟨p, hp⟩ := hdu.exists_path
  obtain ⟨w, p', hadj, hpeq⟩ := GPath.exists_snoc_of_length_pos p (by omega)
  have hp'_len : p'.length = distOf u - 1 := by
    rw [hpeq, GPath.length_snoc] at hp
    omega
  have hshort : IsShortestGPath G (p'.snoc hadj) := by
    rw [← hpeq, isShortestGPath_iff]
    exact fun q ↦ hp ▸ hdu.le_length q
  have hdw : HasShortestGDist G v w (distOf u - 1) :=
    hasShortestGDist_pred_of_snoc hadj hshort hp'_len
  have hw_mem : w ∈ predsOf u := (hdag.mem_preds_iff u hu w).mpr ⟨hadj, hpos, hdw⟩
  exact List.ne_nil_of_mem hw_mem

/-- Exact correctness and uniqueness (`Nodup`) of `dagPathsAux` for a single target `u`:
`dagPathsAux predsOf v (distOf u) u (u :: tail)` enumerates `p.nodes ++ tail` for every
shortest `GPath G v u` precisely once. -/
theorem dagPathsAux_spec {V : Type*} [DecidableEq V] {G : Digraph V} {v : V}
    {isReach : V → Prop} {distOf : V → ℕ} {predsOf : V → List V}
    (hdag : IsShortestPathDag G v isReach distOf predsOf)
    (hreach_all : ∀ u, GReachable G v u → isReach u) :
    ∀ (d : ℕ) (u : V) (tail : List V),
      isReach u → distOf u = d →
      (dagPathsAux predsOf v d u (u :: tail)).Nodup ∧
      (∀ l, l ∈ dagPathsAux predsOf v d u (u :: tail) ↔
        ∃ p : GPath G v u, IsShortestGPath G p ∧ p.nodes ++ tail = l) := by
  intro d
  induction d with
  | zero =>
    intro u tail hu hdu
    have huv : u = v := hasShortestGDist_zero_iff.mp (hdu ▸ hdag.dist_spec u hu)
    subst huv
    simp only [dagPathsAux, ↓reduceIte, List.nodup_singleton, List.mem_singleton, true_and]
    intro l
    constructor
    · rintro rfl
      exact ⟨.nil u, isShortestGPath_iff.mpr fun _ ↦ by simp, by simp⟩
    · rintro ⟨p, hsp, rfl⟩
      have hlen0 : p.length = 0 := by
        simpa only [GPath.length_nil, Nat.le_zero] using (isShortestGPath_iff.mp hsp) (.nil u)
      cases p with
      | nil _ => simp
      | cons _ _ => simp at hlen0
  | succ k ih =>
    intro u tail hu hdu
    have huv : u ≠ v := by
      intro hEq; subst hEq
      have := hasShortestGDist_unique (hdag.dist_spec u hu) (hasShortestGDist_self G u)
      omega
    simp only [dagPathsAux, huv, ↓reduceIte]
    constructor
    · rw [List.nodup_flatMap]
      refine ⟨fun p hp ↦ ?_, ?_⟩
      · obtain ⟨hpr, hdp, _⟩ := dag_pred_reach hdag hreach_all hu hp
        exact (ih p (u :: tail) hpr (by omega)).1
      · refine (hdag.preds_nodup u hu).imp_of_mem ?_
        intro p₁ p₂ hp₁ hp₂ hne l hl₁ hl₂
        obtain ⟨hpr₁, hdp₁, _⟩ := dag_pred_reach hdag hreach_all hu hp₁
        obtain ⟨hpr₂, hdp₂, _⟩ := dag_pred_reach hdag hreach_all hu hp₂
        obtain ⟨gp₁, _, hnodes₁⟩ := (ih p₁ (u :: tail) hpr₁ (by omega)).2 l |>.mp hl₁
        obtain ⟨gp₂, _, hnodes₂⟩ := (ih p₂ (u :: tail) hpr₂ (by omega)).2 l |>.mp hl₂
        have hEqNodes : gp₁.nodes = gp₂.nodes :=
          List.append_cancel_right (hnodes₁.trans hnodes₂.symm)
        have hlast := congrArg List.getLast? hEqNodes
        rw [GPath.nodes_getLast, GPath.nodes_getLast, Option.some.injEq] at hlast
        exact hne hlast
    · intro l
      rw [List.mem_flatMap]
      constructor
      · rintro ⟨p, hp, hl⟩
        obtain ⟨hpr, hdp, hadj⟩ := dag_pred_reach hdag hreach_all hu hp
        obtain ⟨gp, hsp, hnodes⟩ := (ih p (u :: tail) hpr (by omega)).2 l |>.mp hl
        have hgp_len : gp.length = k :=
          hasShortestGDist_unique (hasShortestGDist_of_isShortestGPath hsp)
            (by
              have hdpeq : distOf p = k := by omega
              exact hdpeq ▸ hdag.dist_spec p hpr)
        refine ⟨gp.snoc hadj,
          isShortestGPath_snoc_of_dist hgp_len (hdu ▸ hdag.dist_spec u hu) hadj, ?_⟩
        simpa [GPath.nodes_snoc, List.append_assoc] using hnodes
      · rintro ⟨gp, hsp, rfl⟩
        have hgp_len : gp.length = k + 1 :=
          hasShortestGDist_unique (hasShortestGDist_of_isShortestGPath hsp)
            (hdu ▸ hdag.dist_spec u hu)
        obtain ⟨p, gp', hadj, hpeq⟩ := GPath.exists_snoc_of_length_pos gp (by omega)
        have hgp'_len : gp'.length = k := by
          rw [hpeq, GPath.length_snoc] at hgp_len
          omega
        have hdp : HasShortestGDist G v p k :=
          hasShortestGDist_pred_of_snoc hadj (hpeq ▸ hsp) hgp'_len
        have hp_mem : p ∈ predsOf u :=
          (hdag.mem_preds_iff u hu p).mpr ⟨hadj, by omega, by simpa [hdu] using hdp⟩
        obtain ⟨hpr, hdp_eq, _⟩ := dag_pred_reach hdag hreach_all hu hp_mem
        refine ⟨p, hp_mem, (ih p (u :: tail) hpr (by omega)).2 _ |>.mpr
          ⟨gp', isShortestGPath_iff.mpr (fun q ↦ hgp'_len ▸ hdp.le_length q), ?_⟩⟩
        rw [hpeq, GPath.nodes_snoc, List.append_assoc, List.singleton_append]

/-- Specification of the remaining shortest paths queued in an `.idle` `SmartEnumState`. -/
def smartEnumRemaining {V : Type*} [DecidableEq V] (v : V) (distOf : V → ℕ)
    (predsOf : V → List V) (st : SmartEnumState V) : List (List V) :=
  st.forks.flatMap (fun f ↦ f.2.flatMap fun p ↦ dagPathsAux predsOf v (distOf p) p (p :: f.1)) ++
    st.targets.flatMap fun t ↦ dagPathsAux predsOf v (distOf t) t [t]

/-- Validity invariant for an `.idle` smart-backtracking enumerator state. -/
def SmartEnumValid {V : Type*} (isReach : V → Prop) (st : SmartEnumState V) : Prop :=
  st.mode = .idle ∧
  (∀ t ∈ st.targets, isReach t) ∧
  (∀ f ∈ st.forks, f.1 ≠ [] ∧ f.2 ≠ [] ∧ ∀ p ∈ f.2, isReach p)

private theorem enumTrace_add {V : Type*} [DecidableEq V] (v : V) (predsOf : V → List V)
    (k₁ k₂ : ℕ) (st : SmartEnumState V) :
    enumTrace v predsOf (k₁ + k₂) st =
      let r₁ := enumTrace v predsOf k₁ st
      let r₂ := enumTrace v predsOf k₂ r₁.2
      (r₁.1 ++ r₂.1, r₂.2) := by
  induction k₁ generalizing st with
  | zero => simp [enumTrace]
  | succ m ih =>
    rw [Nat.succ_add]
    simp only [enumTrace]
    rw [ih (enumStep v predsOf st).2]
    simp

private theorem decodePaths_write_end {V : Type*} (rem acc : List V) (rest : List (EnumEvent V)) :
    decodePaths (rem.map EnumEvent.writeNode ++ EnumEvent.endPath :: rest) acc =
      (acc ++ rem) :: decodePaths rest [] := by
  induction rem generalizing acc with
  | nil => simp [decodePaths]
  | cons x xs ih =>
    simp only [List.map_cons, List.cons_append, decodePaths]
    rw [ih (acc ++ [x]), List.append_assoc, List.singleton_append]

private theorem enumTrace_emitting {V : Type*} [DecidableEq V] (v : V) (predsOf : V → List V)
    (targets : List V) (forks : List (List V × List V)) (rem : List V) :
    enumTrace v predsOf (rem.length + 1) ⟨targets, forks, .emitting rem⟩ =
      (rem.map EnumEvent.writeNode ++ [EnumEvent.endPath], ⟨targets, forks, .idle⟩) := by
  induction rem with
  | nil => rfl
  | cons x xs ih =>
    have hlen : (x :: xs).length + 1 = 1 + (xs.length + 1) := by simp; omega
    rw [hlen, enumTrace_add]
    have hstep1 : enumTrace v predsOf 1 ⟨targets, forks, .emitting (x :: xs)⟩ =
        ([.writeNode x], ⟨targets, forks, .emitting xs⟩) := rfl
    rw [hstep1]
    dsimp only
    rw [ih]
    rfl

private theorem enumTrace_descending {V : Type*} [DecidableEq V] {G : Digraph V} {v : V}
    {isReach : V → Prop} {distOf : V → ℕ} {predsOf : V → List V}
    (hdag : IsShortestPathDag G v isReach distOf predsOf)
    (hreach_all : ∀ u, GReachable G v u → isReach u) :
    ∀ (d : ℕ) (u : V) (suf : List V) (targets : List V) (forks : List (List V × List V)),
      isReach u → distOf u = d → suf ≠ [] →
      (∀ t ∈ targets, isReach t) →
      (∀ f ∈ forks, f.1 ≠ [] ∧ f.2 ≠ [] ∧ ∀ p ∈ f.2, isReach p) →
      ∃ (π : List V) (st' : SmartEnumState V) (evs : List (EnumEvent V)),
        enumTrace v predsOf (d + (d + suf.length) + 2) ⟨targets, forks, .descending u suf⟩ =
          (evs, st') ∧
        SmartEnumValid isReach st' ∧
        decodePaths evs [] = [π] ∧
        π.length = d + suf.length ∧
        π :: smartEnumRemaining v distOf predsOf st' =
          dagPathsAux predsOf v d u suf ++
            smartEnumRemaining v distOf predsOf ⟨targets, forks, .idle⟩ := by
  intro d
  induction d with
  | zero =>
    intro u suf targets forks hu hdu _ htg hfk
    have huv : u = v := hasShortestGDist_zero_iff.mp (hdu ▸ hdag.dist_spec u hu)
    subst huv
    refine ⟨suf, ⟨targets, forks, .idle⟩,
      .silent :: (suf.map EnumEvent.writeNode ++ [EnumEvent.endPath]), ?_, ?_, ?_, ?_, ?_⟩
    · have hsteps : 0 + (0 + suf.length) + 2 = 1 + (suf.length + 1) := by omega
      rw [hsteps, enumTrace_add]
      have hstep1 : enumTrace u predsOf 1 ⟨targets, forks, .descending u suf⟩ =
          ([.silent], ⟨targets, forks, .emitting suf⟩) := by
        simp [enumTrace, enumStep]
      rw [hstep1]
      dsimp only
      rw [enumTrace_emitting]
      rfl
    · exact ⟨rfl, htg, hfk⟩
    · simp only [decodePaths]
      simpa [decodePaths] using decodePaths_write_end suf [] []
    · omega
    · simp [dagPathsAux]
  | succ k ih =>
    intro u suf targets forks hu hdu hsuf htg hfk
    have huv : u ≠ v := by
      intro hEq; subst hEq
      have := hasShortestGDist_unique (hdag.dist_spec u hu) (hasShortestGDist_self G u)
      omega
    have hne : predsOf u ≠ [] := dag_preds_nonempty hdag hu huv
    cases hps : predsOf u with
    | nil => exact absurd hps hne
    | cons p ps =>
      have hp_mem : p ∈ predsOf u := by rw [hps]; exact List.mem_cons_self ..
      obtain ⟨hpr, hdp, _⟩ := dag_pred_reach hdag hreach_all hu hp_mem
      let forks₁ := if ps.isEmpty then forks else (suf, ps) :: forks
      have hfk₁ : ∀ f ∈ forks₁, f.1 ≠ [] ∧ f.2 ≠ [] ∧ ∀ q ∈ f.2, isReach q := by
        intro f hf
        dsimp only [forks₁] at hf
        split_ifs at hf with hempty
        · exact hfk f hf
        · simp only [List.mem_cons] at hf
          rcases hf with rfl | hf
          · refine ⟨hsuf, ?_, fun q hq ↦ ?_⟩
            · intro hnil
              exact hempty (List.isEmpty_iff.mpr hnil)
            · have hqu : q ∈ predsOf u := by rw [hps]; exact List.mem_cons_of_mem p hq
              exact (dag_pred_reach hdag hreach_all hu hqu).1
          · exact hfk f hf
      have hrem₁ : smartEnumRemaining v distOf predsOf ⟨targets, forks₁, .idle⟩ =
          ps.flatMap (fun q ↦ dagPathsAux predsOf v k q (q :: suf)) ++
            smartEnumRemaining v distOf predsOf ⟨targets, forks, .idle⟩ := by
        dsimp only [forks₁, smartEnumRemaining]
        split_ifs with hempty
        · have hnil : ps = [] := List.isEmpty_iff.mp hempty
          simp [hnil]
        · simp only [List.flatMap_cons, List.append_assoc]
          congr 1
          refine List.flatMap_congr fun q hq ↦ ?_
          have hqu : q ∈ predsOf u := by rw [hps]; exact List.mem_cons_of_mem p hq
          obtain ⟨_, hdq, _⟩ := dag_pred_reach hdag hreach_all hu hqu
          have hdqk : distOf q = k := by omega
          rw [hdqk]
      obtain ⟨π, st', evs', htr', hval', hdec', hlen', hrem'⟩ :=
        ih p (p :: suf) targets forks₁ hpr (by omega) (List.cons_ne_nil p suf) htg hfk₁
      refine ⟨π, st', .silent :: evs', ?_, hval', ?_, ?_, ?_⟩
      · have hsteps : k + 1 + (k + 1 + suf.length) + 2 = 1 + (k + (k + (p :: suf).length) + 2) := by
          simp only [List.length_cons]; omega
        rw [hsteps, enumTrace_add]
        have hstep1 : enumTrace v predsOf 1 ⟨targets, forks, .descending u suf⟩ =
            ([.silent], ⟨targets, forks₁, .descending p (p :: suf)⟩) := by
          simp [enumTrace, enumStep, huv, hps, forks₁]
        rw [hstep1]
        dsimp only
        rw [htr']
        rfl
      · simpa [decodePaths] using hdec'
      · simp only [List.length_cons] at hlen'
        omega
      · rw [hrem', hrem₁]
        simp only [dagPathsAux, huv, ↓reduceIte, hps, List.flatMap_cons, List.append_assoc]

/-- **Single-burst output-linear delay lemma**: from any valid `.idle` state `st` whose remaining
output is `π :: rest`, `enumStep` emits `π` and returns to a valid `.idle` state `st'` in at most
`2 · π.length + 2` atomic steps; when no outputs remain, `enumStep` halts in `1` atomic step. -/
theorem enumTrace_next_path {V : Type*} [DecidableEq V] {G : Digraph V} {v : V}
    {isReach : V → Prop} {distOf : V → ℕ} {predsOf : V → List V}
    (hdag : IsShortestPathDag G v isReach distOf predsOf)
    (hreach_all : ∀ u, GReachable G v u → isReach u)
    (st : SmartEnumState V) (hval : SmartEnumValid isReach st) :
    match smartEnumRemaining v distOf predsOf st with
    | [] => enumStep v predsOf st = (.done, ⟨[], [], .halted⟩)
    | π :: rest =>
      ∃ (delay : ℕ) (st' : SmartEnumState V) (evs : List (EnumEvent V)),
        delay ≤ 2 * π.length + 2 ∧
        enumTrace v predsOf delay st = (evs, st') ∧
        SmartEnumValid isReach st' ∧
        decodePaths evs [] = [π] ∧
        smartEnumRemaining v distOf predsOf st' = rest := by
  rcases st with ⟨targets, forks, mode⟩
  rcases hval with ⟨rfl, htg, hfk⟩
  cases forks with
  | nil =>
    cases targets with
    | nil =>
      simp [smartEnumRemaining, enumStep]
    | cons t ts =>
      have ht : isReach t := htg t (List.mem_cons_self ..)
      have hts : ∀ x ∈ ts, isReach x := fun x hx ↦ htg x (List.mem_cons_of_mem t hx)
      obtain ⟨π, st', evs, htr, hval', hdec, hlen, hrem⟩ :=
        enumTrace_descending hdag hreach_all (distOf t) t [t] ts [] ht rfl
          (List.cons_ne_nil t []) hts (fun _ hf ↦ by cases hf)
      have hrem_eq : smartEnumRemaining v distOf predsOf ⟨t :: ts, [], .idle⟩ =
          π :: smartEnumRemaining v distOf predsOf st' := by
        rw [hrem]
        simp [smartEnumRemaining]
      rw [hrem_eq]
      refine ⟨1 + (distOf t + (distOf t + [t].length) + 2), st', .silent :: evs, ?_, ?_, hval',
        ?_, rfl⟩
      · simp only [List.length_singleton] at hlen ⊢
        omega
      · rw [enumTrace_add]
        have hstep1 : enumTrace v predsOf 1 ⟨t :: ts, [], .idle⟩ =
            ([.silent], ⟨ts, [], .descending t [t]⟩) := by
          simp [enumTrace, enumStep]
        rw [hstep1]
        dsimp only
        rw [htr]
        rfl
      · simpa [decodePaths] using hdec
  | cons f restForks =>
    rcases f with ⟨suf, ps⟩
    have hf := hfk (suf, ps) (List.mem_cons_self ..)
    obtain ⟨hsuf, hps_ne, hps_reach⟩ := hf
    cases ps with
    | nil => exact absurd rfl hps_ne
    | cons p ps' =>
      have hp : isReach p := hps_reach p (List.mem_cons_self ..)
      let forks₁ := if ps'.isEmpty then restForks else (suf, ps') :: restForks
      have hfk₁ : ∀ g ∈ forks₁, g.1 ≠ [] ∧ g.2 ≠ [] ∧ ∀ q ∈ g.2, isReach q := by
        intro g hg
        dsimp only [forks₁] at hg
        split_ifs at hg with hempty
        · exact hfk g (List.mem_cons_of_mem _ hg)
        · simp only [List.mem_cons] at hg
          rcases hg with rfl | hg
          · refine ⟨hsuf, ?_, fun q hq ↦ hps_reach q (List.mem_cons_of_mem p hq)⟩
            intro hnil
            exact hempty (List.isEmpty_iff.mpr hnil)
          · exact hfk g (List.mem_cons_of_mem _ hg)
      obtain ⟨π, st', evs, htr, hval', hdec, hlen, hrem⟩ :=
        enumTrace_descending hdag hreach_all (distOf p) p (p :: suf) targets forks₁ hp rfl
          (List.cons_ne_nil p suf) htg hfk₁
      have hrem_eq : smartEnumRemaining v distOf predsOf ⟨targets, (suf, p :: ps') :: restForks,
          .idle⟩ = π :: smartEnumRemaining v distOf predsOf st' := by
        rw [hrem]
        dsimp only [smartEnumRemaining, forks₁]
        split_ifs with hempty
        · have hnil : ps' = [] := List.isEmpty_iff.mp hempty
          simp [hnil, List.append_assoc]
        · simp [List.append_assoc]
      rw [hrem_eq]
      have hsuf_pos : 1 ≤ suf.length := List.length_pos_of_ne_nil hsuf
      refine ⟨1 + (distOf p + (distOf p + (p :: suf).length) + 2), st', .silent :: evs, ?_, ?_,
        hval', ?_, rfl⟩
      · simp only [List.length_cons] at hlen ⊢
        omega
      · rw [enumTrace_add]
        have hstep1 : enumTrace v predsOf 1 ⟨targets, (suf, p :: ps') :: restForks, .idle⟩ =
            ([.silent], ⟨targets, forks₁, .descending p (p :: suf)⟩) := by
          simp [enumTrace, enumStep, forks₁]
        rw [hstep1]
        dsimp only
        rw [htr]
        rfl
      · simpa [decodePaths] using hdec

/-- Full enumeration theorem for `SmartEnumMachine` on any valid shortest-path DAG and target list:
emits `smartEnumRemaining` with worst-case delay `≤ 2 · π.length + 2` per path, termination delay
`1`, and total steps `≤ 4 · |O| + 1`. -/
theorem smartEnum_full_run {V : Type*} [DecidableEq V] {G : Digraph V} {v : V}
    {isReach : V → Prop} {distOf : V → ℕ} {predsOf : V → List V}
    (hdag : IsShortestPathDag G v isReach distOf predsOf)
    (hreach_all : ∀ u, GReachable G v u → isReach u)
    (st : SmartEnumState V) (hval : SmartEnumValid isReach st)
    (hpos_len : ∀ π ∈ smartEnumRemaining v distOf predsOf st, 1 ≤ π.length) :
    ∃ (bursts : List (List V × ℕ)),
      bursts.map Prod.fst = smartEnumRemaining v distOf predsOf st ∧
      (∀ b ∈ bursts, b.2 ≤ 2 * b.1.length + 2) ∧
      (enumTrace v predsOf ((bursts.map Prod.snd).sum + 1) st).2 = ⟨[], [], .halted⟩ ∧
      (bursts.map Prod.snd).sum + 1 ≤
        4 * gPathOutputSize (smartEnumRemaining v distOf predsOf st) + 1 := by
  suffices hrec : ∀ (n : ℕ) (st : SmartEnumState V),
      SmartEnumValid isReach st →
      (smartEnumRemaining v distOf predsOf st).length = n →
      (∀ π ∈ smartEnumRemaining v distOf predsOf st, 1 ≤ π.length) →
      ∃ (bursts : List (List V × ℕ)),
        bursts.map Prod.fst = smartEnumRemaining v distOf predsOf st ∧
        (∀ b ∈ bursts, b.2 ≤ 2 * b.1.length + 2) ∧
        (enumTrace v predsOf ((bursts.map Prod.snd).sum + 1) st).2 = ⟨[], [], .halted⟩ ∧
        (bursts.map Prod.snd).sum + 1 ≤
          4 * gPathOutputSize (smartEnumRemaining v distOf predsOf st) + 1 from
    hrec (smartEnumRemaining v distOf predsOf st).length st hval rfl hpos_len
  intro n
  induction n with
  | zero =>
    intro st hval hlen _
    have hnil : smartEnumRemaining v distOf predsOf st = [] := List.eq_nil_of_length_eq_zero hlen
    have hnext := enumTrace_next_path hdag hreach_all st hval
    rw [hnil] at hnext
    refine ⟨[], by simp [hnil], (fun _ h ↦ by cases h), ?_, by simp [gPathOutputSize_eq_sum, hnil]⟩
    simp [enumTrace, hnext]
  | succ m ih =>
    intro st hval hlen hpos
    have hnext := enumTrace_next_path hdag hreach_all st hval
    cases hrem : smartEnumRemaining v distOf predsOf st with
    | nil => simp [hrem] at hlen
    | cons π rest =>
      rw [hrem] at hnext hlen hpos
      obtain ⟨delay, st', evs, hdelay, htr, hval', _, hrem'⟩ := hnext
      have hlen' : (smartEnumRemaining v distOf predsOf st').length = m := by
        rw [hrem']
        simpa using hlen
      have hpos' : ∀ q ∈ smartEnumRemaining v distOf predsOf st', 1 ≤ q.length := by
        intro q hq
        rw [hrem'] at hq
        exact hpos q (List.mem_cons_of_mem π hq)
      obtain ⟨restBursts, hmap, hdel, hhalt, htot⟩ := ih st' hval' hlen' hpos'
      refine ⟨(π, delay) :: restBursts, ?_, ?_, ?_, ?_⟩
      · simp [hmap, hrem']
      · intro b hb
        simp only [List.mem_cons] at hb
        rcases hb with rfl | hb
        · exact hdelay
        · exact hdel b hb
      · simp only [List.map_cons, List.sum_cons]
        rw [Nat.add_assoc, enumTrace_add, htr]
        simpa using hhalt
      · have hπpos : 1 ≤ π.length := hpos π (List.mem_cons_self ..)
        simp only [List.map_cons, List.sum_cons, gPathOutputSize_eq_sum] at htot ⊢
        rw [hrem'] at htot
        omega

/-! ## 2. Theorem 2 (`theo:enum`) and Corollary 3 (`main.tex:309-329`) -/

/-- Exact list of all shortest paths enumerated by Algorithm 2 on `(G, v)`. -/
def alg2AllShortestPaths {V : Type*} [Fintype V] [DecidableEq V]
    (G : AdjGraph V) (v : V) : List (List V) :=
  let s := bfsRun G v
  let distOf := fun u ↦ match s.visited u with | some e => e.depth | none => 0
  let predsOf := fun u ↦ match s.visited u with | some e => e.preds | none => []
  smartEnumRemaining v distOf predsOf (smartEnumInit (bfsReachedList s))

/-- Exact correctness and uniqueness (`Nodup`) of the shortest-path list produced by Algorithm 2. -/
theorem alg2AllShortestPaths_spec {V : Type*} [Fintype V] [DecidableEq V]
    (G : AdjGraph V) (v : V) :
    (alg2AllShortestPaths G v).Nodup ∧
    (∀ l, l ∈ alg2AllShortestPaths G v ↔ IsShortestGPathNodes G.toDigraph v l) := by
  let s := bfsRun G v
  let isReach : V → Prop := fun u ↦ (s.visited u).isSome = true
  let distOf := fun u ↦ match s.visited u with | some e => e.depth | none => 0
  let predsOf := fun u ↦ match s.visited u with | some e => e.preds | none => []
  have hdag := isShortestPathDag_bfsRun G v
  have hreach_all : ∀ u, GReachable G.toDigraph v u → isReach u :=
    fun u hu ↦ (bfsRun_visited_iff_reachable G v u).mpr hu
  have hspec_t : ∀ t ∈ bfsReachedList s,
      (dagPathsAux predsOf v (distOf t) t [t]).Nodup ∧
      (∀ l, l ∈ dagPathsAux predsOf v (distOf t) t [t] ↔
        ∃ p : GPath G.toDigraph v t, IsShortestGPath G.toDigraph p ∧ p.nodes = l) := by
    intro t ht
    have htr : isReach t := hreach_all t ((bfsRun_mem_reachedList_iff G v t).mp ht)
    simpa using dagPathsAux_spec hdag hreach_all (distOf t) t [] htr rfl
  change ((bfsReachedList s).flatMap fun t ↦ dagPathsAux predsOf v (distOf t) t [t]).Nodup ∧
    ∀ l, l ∈ (bfsReachedList s).flatMap (fun t ↦ dagPathsAux predsOf v (distOf t) t [t]) ↔
      IsShortestGPathNodes G.toDigraph v l
  constructor
  · rw [List.nodup_flatMap]
    refine ⟨fun t ht ↦ (hspec_t t ht).1, ?_⟩
    refine (bfsRun_reachedList_nodup G v).imp_of_mem ?_
    intro t₁ t₂ ht₁ ht₂ hne l hl₁ hl₂
    obtain ⟨p₁, _, hp₁⟩ := (hspec_t t₁ ht₁).2 l |>.mp hl₁
    obtain ⟨p₂, _, hp₂⟩ := (hspec_t t₂ ht₂).2 l |>.mp hl₂
    have hlast := congrArg List.getLast? (hp₁.trans hp₂.symm)
    rw [GPath.nodes_getLast, GPath.nodes_getLast, Option.some.injEq] at hlast
    exact hne hlast
  · intro l
    rw [List.mem_flatMap, isShortestGPathNodes_iff]
    constructor
    · rintro ⟨t, ht, hl⟩
      obtain ⟨p, hsp, rfl⟩ := (hspec_t t ht).2 l |>.mp hl
      exact ⟨t, p, hsp, rfl⟩
    · rintro ⟨t, p, hsp, rfl⟩
      have ht : t ∈ bfsReachedList s :=
        (bfsRun_mem_reachedList_iff G v t).mpr (gReachable_iff.mpr ⟨p⟩)
      exact ⟨t, ht, ((hspec_t t ht).2 p.nodes).mpr ⟨p, hsp, rfl⟩⟩

private theorem alg2_enum_bursts {V : Type*} [Fintype V] [DecidableEq V]
    (G : AdjGraph V) (v : V) :
    let s := bfsRun G v
    let predsOf := fun u ↦ match s.visited u with | some e => e.preds | none => []
    let out := alg2AllShortestPaths G v
    ∃ (bursts : List (List V × ℕ)),
      bursts.map Prod.fst = out ∧
      (∀ b ∈ bursts, b.2 ≤ 2 * b.1.length + 2) ∧
      (enumTrace v predsOf ((bursts.map Prod.snd).sum + 1)
        (smartEnumInit (bfsReachedList s))).2 = ⟨[], [], .halted⟩ ∧
      (bursts.map Prod.snd).sum + 1 ≤ 4 * gPathOutputSize out + 1 := by
  let s := bfsRun G v
  let isReach : V → Prop := fun u ↦ (s.visited u).isSome = true
  let distOf := fun u ↦ match s.visited u with | some e => e.depth | none => 0
  let predsOf := fun u ↦ match s.visited u with | some e => e.preds | none => []
  have hdag := isShortestPathDag_bfsRun G v
  have hreach_all : ∀ u, GReachable G.toDigraph v u → isReach u :=
    fun u hu ↦ (bfsRun_visited_iff_reachable G v u).mpr hu
  have hval : SmartEnumValid isReach (smartEnumInit (bfsReachedList s)) := by
    refine ⟨rfl, fun t ht ↦ hreach_all t ((bfsRun_mem_reachedList_iff G v t).mp ht), ?_⟩
    intro _ hf; cases hf
  have hspec := alg2AllShortestPaths_spec G v
  have hpos : ∀ π ∈ smartEnumRemaining v distOf predsOf (smartEnumInit (bfsReachedList s)),
      1 ≤ π.length := by
    intro π hπ
    obtain ⟨_, p, _, rfl⟩ := isShortestGPathNodes_iff.mp (hspec.2 π |>.mp hπ)
    rw [GPath.nodes_length]
    omega
  exact smartEnum_full_run hdag hreach_all (smartEnumInit (bfsReachedList s)) hval hpos

/-- **Theorem 2 (`theo:enum`, Folklore, `main.tex:309-314`)**:
Given a directed graph `G = (V, E)` and a source node `v ∈ V`, Algorithm 2 solves
`Enumerate all shortest paths` (producing every shortest path from `v` to every reachable node
precisely once) in total time `≤ 3 |V| + |E| + 4 |O| + 2` (`O(|V| + |E| + |O|)`), where
`|O| = gPathOutputSize out` is the total number of nodes across all shortest paths. -/
theorem theorem_enum_all_shortest_paths {V : Type*} [Fintype V] [DecidableEq V]
    (G : AdjGraph V) (v : V) :
    let s := bfsRun G v
    let predsOf := fun u ↦ match s.visited u with | some e => e.preds | none => []
    let out := alg2AllShortestPaths G v
    ∃ (bursts : List (List V × ℕ)),
      out.Nodup ∧
      (∀ l, l ∈ out ↔ IsShortestGPathNodes G.toDigraph v l) ∧
      bursts.map Prod.fst = out ∧
      (enumTrace v predsOf ((bursts.map Prod.snd).sum + 1)
        (smartEnumInit (bfsReachedList s))).2 = ⟨[], [], .halted⟩ ∧
      s.steps + ((bursts.map Prod.snd).sum + 1) ≤
        3 * Fintype.card V + G.edgeCount + 4 * gPathOutputSize out + 2 := by
  have hspec := alg2AllShortestPaths_spec G v
  obtain ⟨bursts, hmap, _, hhalt, htot⟩ := alg2_enum_bursts G v
  have hbfs := bfsRun_steps_le G v
  refine ⟨bursts, hspec.1, hspec.2, hmap, hhalt, ?_⟩
  omega

/-- **Corollary 3 (`main.tex:324-329`)**:
The problem `Enumerate all shortest paths` can be solved with `O(|V| + |E|)` preprocessing
(`≤ 3 |V| + |E| + 1` steps building the `Visited` DAG) and **output-linear delay**
(each emitted shortest path `π` is produced in at most `2 · π.length + 2` atomic steps,
followed by `1`-step termination, with every shortest path produced precisely once). -/
theorem corollary_output_linear_delay {V : Type*} [Fintype V] [DecidableEq V]
    (G : AdjGraph V) (v : V) :
    let s := bfsRun G v
    let predsOf := fun u ↦ match s.visited u with | some e => e.preds | none => []
    let out := alg2AllShortestPaths G v
    s.steps ≤ 3 * Fintype.card V + G.edgeCount + 1 ∧
    ∃ (bursts : List (List V × ℕ)),
      out.Nodup ∧
      (∀ l, l ∈ out ↔ IsShortestGPathNodes G.toDigraph v l) ∧
      bursts.map Prod.fst = out ∧
      (∀ b ∈ bursts, b.2 ≤ 2 * b.1.length + 2) ∧
      (enumTrace v predsOf ((bursts.map Prod.snd).sum + 1)
        (smartEnumInit (bfsReachedList s))).2 = ⟨[], [], .halted⟩ := by
  have hspec := alg2AllShortestPaths_spec G v
  obtain ⟨bursts, hmap, hdel, hhalt, _⟩ := alg2_enum_bursts G v
  exact ⟨bfsRun_steps_le G v, bursts, hspec.1, hspec.2, hmap, hdel, hhalt⟩

end Papers.arxiv_2204_11137

end
