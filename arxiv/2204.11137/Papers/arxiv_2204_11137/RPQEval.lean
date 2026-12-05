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
public import Papers.arxiv_2204_11137.LabelledEnum
public import Mathlib.Data.Fintype.Prod

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

/-!
# Regular Path Query Evaluation under All-Shortest Paths Semantics (§4)

Formalizes Section 4 of Vrgoč (`arXiv:2204.11137`), covering single-shortest RPQ evaluation
(Algorithm 3), all-shortest RPQ evaluation (Algorithm 4, Theorem 4, multi-accepting-state
`bestDist` lifting, and Theorem 5), shortest-path counting (Algorithm 5), and two-way RPQs
(2RPQs):

- `alg3State`, `alg3Witness`, `alg3_correct`: Algorithm 3 (`alg:search`, `main.tex:353-381`),
  working even for ambiguous single-accepting-state automata (`main.tex:451`).
- `filterMinAcceptAux`, `filterMinAccept`: single linear `bestDist` dictionary pass over the
  BFS-ordered reached list lifting the single-accepting-state assumption (`main.tex:454`).
- `projectLEnumEvent`, `alg4SinglePaths`, `theorem_rpq_all_shortest_correct`: Algorithm 4
  (`alg:paths`, `main.tex:385-423`) and Theorem 4 (`theo:corr`, `main.tex:443-448`).
- `alg4MultiPaths`, `theorem_rpq_all_shortest_multi_accept`: multi-accepting-state Algorithm 4.
- `theorem_rpq_complexity_unambiguous`, `theorem_rpq_complexity_deterministic`,
  `theorem_rpq_complexity_any_regex`: Theorem 5 (`main.tex:458-461`) in automaton-parameterized
  combined complexity (`O(|A| · (|V| + |E|) + |O|)` / output-linear delay) and arbitrary-regex
  data complexity.
- `alg5State`, `alg5SingleCount`, `alg5_correct`, `alg5MultiCount`, `alg5_multi_accept_correct`:
  Algorithm 5 (`alg:count`, `main.tex:478-514`).
-/

public section

namespace Papers.arxiv_2204_11137

open Cslib

/-! ## 1. Product-Graph Event Projection and Multi-Accept Distance Characterization -/

/-- Project a streaming edge-labelled enumeration event on `G_×` onto `G` in `O(1)` time. -/
def projectLEnumEvent {V Q α : Type*} : LEnumEvent (V × Q) α → LEnumEvent V α
  | .silent => .silent
  | .writeStart x => .writeStart x.1
  | .writeStep a x => .writeStep a x.1
  | .endPath => .endPath
  | .done => .done

theorem decodeLPaths_map_projectLEnumEvent {V Q α : Type*} (evs : List (LEnumEvent (V × Q) α))
    (acc : Option (LPathSeq (V × Q) α)) :
    decodeLPaths (evs.map projectLEnumEvent) (acc.map projectLPathSeq) =
      (decodeLPaths evs acc).map projectLPathSeq := by
  induction evs generalizing acc with
  | nil => simp
  | cons ev rest ih =>
    cases ev with
    | silent =>
      simpa [projectLEnumEvent] using ih acc
    | writeStart x =>
      have hacc : some (⟨x.1, []⟩ : LPathSeq V α) =
          (some (⟨x, []⟩ : LPathSeq (V × Q) α)).map projectLPathSeq := by
        simp [Option.map, LPathSeq.ext_iff]
      simpa [projectLEnumEvent, hacc] using ih (some ⟨x, []⟩)
    | writeStep a x =>
      cases acc with
      | none =>
        simpa [projectLEnumEvent] using ih none
      | some p =>
        rcases p with ⟨u, steps⟩
        have hacc : some (⟨u.1, steps.map (fun e ↦ (e.1, e.2.1)) ++ [(a, x.1)]⟩ : LPathSeq V α) =
            (some (⟨u, steps ++ [(a, x)]⟩ : LPathSeq (V × Q) α)).map projectLPathSeq := by
          simp [Option.map, LPathSeq.ext_iff]
        simpa [projectLEnumEvent, hacc] using ih (some ⟨u, steps ++ [(a, x)]⟩)
    | endPath =>
      cases acc with
      | none =>
        simpa [projectLEnumEvent] using ih none
      | some p =>
        simpa [projectLEnumEvent] using ih none
    | done =>
      simp [projectLEnumEvent]

/-- Reachability of some accepting `(v', qf)` in `G_×` characterizes `v' ∈ ⟦q⟧_G` for any
`FinNFA` recognizing `q.regex` (with arbitrarily many accepting states). -/
theorem exists_accept_reachable_product_iff_mem_rpqEval {V Q α : Type*}
    {G : GraphDB V α} {A : FinNFA Q α} {q : RPQ V α}
    (hacc : A.accepts = q.regex.matches') (v' : V) :
    (∃ qf, A.isAccept qf = true ∧
      LReachable (productGraph G A).toLTS (q.source, A.start) (v', qf)) ↔
      v' ∈ rpqEval G.toLTS q := by
  rw [mem_rpqEval_iff]
  constructor
  · rintro ⟨qf, hqf, hreach⟩
    obtain ⟨p⟩ := lReachable_iff.mp hreach
    refine ⟨projectProductPath p, ?_⟩
    rw [← hacc, FinNFA.mem_accepts_iff_exists_path]
    exact ⟨qf, hqf, ⟨productPathRun p⟩⟩
  · rintro ⟨p, hp⟩
    rw [← hacc, FinNFA.mem_accepts_iff_exists_path] at hp
    obtain ⟨qf, hqf, ⟨r⟩⟩ := hp
    exact ⟨qf, hqf, lReachable_iff.mpr ⟨liftProductPath p r⟩⟩

/-- Shortest matching distance in `G` equals the minimum shortest distance in `G_×` over all
accepting states `qf` of `A` (`main.tex:454`). -/
theorem hasShortestMatchingDist_iff_min_product {V Q α : Type*}
    {G : GraphDB V α} {A : FinNFA Q α} (v v' : V) (d : ℕ) :
    HasShortestMatchingDist G.toLTS A.accepts v v' d ↔
      (∃ qf, A.isAccept qf = true ∧
        HasShortestLDist (productGraph G A).toLTS (v, A.start) (v', qf) d) ∧
      (∀ qf d', A.isAccept qf = true →
        HasShortestLDist (productGraph G A).toLTS (v, A.start) (v', qf) d' → d ≤ d') := by
  classical
  rw [hasShortestMatchingDist_iff]
  constructor
  · rintro ⟨⟨p, hpA, hplen⟩, hmin⟩
    rw [FinNFA.mem_accepts_iff_exists_path] at hpA
    obtain ⟨qf, hqf, ⟨r⟩⟩ := hpA
    refine ⟨⟨qf, hqf, hasShortestLDist_iff.mpr ⟨⟨liftProductPath p r, ?_⟩, fun p' ↦ ?_⟩⟩, ?_⟩
    · rw [← projectProductPath_length, project_liftProductPath, hplen]
    · have hp' : (projectProductPath p').label ∈ A.accepts := by
        rw [FinNFA.mem_accepts_iff_exists_path]
        exact ⟨qf, hqf, ⟨productPathRun p'⟩⟩
      simpa using hmin (projectProductPath p') hp'
    · intro qf' d' hqf' hd'
      obtain ⟨p', hp'len⟩ := hd'.exists_path
      have hp' : (projectProductPath p').label ∈ A.accepts := by
        rw [FinNFA.mem_accepts_iff_exists_path]
        exact ⟨qf', hqf', ⟨productPathRun p'⟩⟩
      simpa [hp'len] using hmin (projectProductPath p') hp'
  · rintro ⟨⟨qf, hqf, hd⟩, hmin_q⟩
    obtain ⟨p, hplen⟩ := hd.exists_path
    refine ⟨⟨projectProductPath p, ?_, by simpa using hplen⟩, fun π hπ ↦ ?_⟩
    · rw [FinNFA.mem_accepts_iff_exists_path]
      exact ⟨qf, hqf, ⟨productPathRun p⟩⟩
    · rw [FinNFA.mem_accepts_iff_exists_path] at hπ
      obtain ⟨qf', hqf', ⟨r⟩⟩ := hπ
      have hex : ∃ n : ℕ, ∃ p' : LPath (productGraph G A).toLTS (v, A.start) (v', qf'),
          p'.length = n := ⟨(liftProductPath π r).length, liftProductPath π r, rfl⟩
      let d' := Nat.find hex
      have hd'_spec : HasShortestLDist (productGraph G A).toLTS (v, A.start) (v', qf') d' :=
        hasShortestLDist_iff.mpr ⟨Nat.find_spec hex, fun p' ↦ Nat.find_min' hex ⟨p', rfl⟩⟩
      have hle1 : d ≤ d' := hmin_q qf' d' hqf' hd'_spec
      have hle2 : d' ≤ π.length := by
        have hlen : (liftProductPath π r).length = π.length := by
          rw [← projectProductPath_length, project_liftProductPath]
        simpa [hlen] using hd'_spec.le_length (liftProductPath π r)
      omega

private theorem lBfsRun_reachedList_pairwise_mono {V α : Type*} [Fintype V] [DecidableEq V]
    (G : GraphDB V α) (v : V) :
    (lBfsReachedList (lBfsRun G v)).Pairwise
      (fun x y ↦
        (match (lBfsRun G v).visited x with | some e => e.depth | none => 0) ≤
        (match (lBfsRun G v).visited y with | some e => e.depth | none => 0)) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  have hmem_i : (lBfsReachedList (lBfsRun G v))[i] ∈ lBfsReachedList (lBfsRun G v) :=
    List.getElem_mem hi
  have hmem_j : (lBfsReachedList (lBfsRun G v))[j] ∈ lBfsReachedList (lBfsRun G v) :=
    List.getElem_mem hj
  have hvis_i : ((lBfsRun G v).visited ((lBfsReachedList (lBfsRun G v))[i])).isSome :=
    (lBfsRun_visited_iff_reachable G v _).mpr ((lBfsRun_mem_reachedList_iff G v _).mp hmem_i)
  have hvis_j : ((lBfsRun G v).visited ((lBfsReachedList (lBfsRun G v))[j])).isSome :=
    (lBfsRun_visited_iff_reachable G v _).mpr ((lBfsRun_mem_reachedList_iff G v _).mp hmem_j)
  obtain ⟨ei, hei⟩ := Option.isSome_iff_exists.mp hvis_i
  obtain ⟨ej, hej⟩ := Option.isSome_iff_exists.mp hvis_j
  simp only [hei, hej]
  exact lBfsRun_reachedList_mono G v i j (Nat.le_of_lt hij) hj ei ej hei hej

/-! ## 2. Algorithm 3 (`alg:search`, `main.tex:353-381`): Single-Shortest RPQ Evaluation -/

/-- State produced by Algorithm 3 (`alg:search`): single-predecessor BFS on `G_×` starting at
`(q.source, A.start)` (`main.tex:353-381`). -/
def alg3State {V Q α : Type*} [Fintype V] [Fintype Q] [DecidableEq V] [DecidableEq Q]
    (G : GraphDB V α) (A : FinNFA Q α) (q : RPQ V α) : LSingleBfsState (V × Q) α :=
  lSingleBfsRun (productGraph G A) (q.source, A.start)

/-- Shortest matching path witness reconstructed by Algorithm 3 (`alg:search`) for candidate
answer node `v'` using single accepting state `qF` (`main.tex:366-369`). -/
def alg3Witness {V Q α : Type*} [Fintype V] [Fintype Q] [DecidableEq V] [DecidableEq Q]
    (G : GraphDB V α) (A : FinNFA Q α) (q : RPQ V α) (qF : Q) (v' : V) :
    Option (LPathSeq V α) :=
  match (alg3State G A q).visited (v', qF) with
  | none => none
  | some (d, _) =>
    some (projectLPathSeq (reconstructSingleLPath (alg3State G A q).visited d (v', qF) []))

/-- Correctness and complexity of Algorithm 3 (`alg:search`, `main.tex:353-383`): for ANY
single-accepting-state `FinNFA` `A` recognizing `q.regex` (even if `A` is ambiguous, per
`main.tex:451`), Algorithm 3 runs in `≤ 3 |V| |Q| + |E_×| + 1` steps, finds precisely
`v' ∈ ⟦q⟧_G`, and reconstructs a shortest `q.regex`-matching path witnessing each `v'`. -/
theorem alg3_correct {V Q α : Type*} [Fintype V] [Fintype Q] [DecidableEq V] [DecidableEq Q]
    (G : GraphDB V α) (A : FinNFA Q α) (q : RPQ V α) (qF : Q)
    (hacc : A.accepts = q.regex.matches') (hsingle : A.HasSingleAccept qF) :
    (alg3State G A q).steps ≤
      3 * (Fintype.card V * Fintype.card Q) + (productGraph G A).edgeCount + 1 ∧
    (∀ v', (alg3Witness G A q qF v').isSome ↔ v' ∈ rpqEval G.toLTS q) ∧
    (∀ v' s, alg3Witness G A q qF v' = some s →
      ∃ p : LPath G.toLTS q.source v',
        IsShortestMatchingPath G.toLTS q.regex.matches' p ∧ p.toSeq = s) := by
  obtain ⟨hsteps, hvis, hrec⟩ := lSingleBfs_correct (productGraph G A) (q.source, A.start)
  refine ⟨?_, ?_, ?_⟩
  · simpa [alg3State, Fintype.card_prod] using hsteps
  · intro v'
    unfold alg3Witness alg3State
    cases hv : (lSingleBfsRun (productGraph G A) (q.source, A.start)).visited (v', qF) with
    | none =>
      have hnot := (hvis (v', qF)).not.mp (by simp [hv])
      simp [(reachable_product_iff_mem_rpqEval hacc hsingle v').not.mp hnot]
    | some p =>
      have hreach := (hvis (v', qF)).mp (by simp [hv])
      simp [(reachable_product_iff_mem_rpqEval hacc hsingle v').mp hreach]
  · intro v' s hs
    unfold alg3Witness alg3State at hs
    cases hv : (lSingleBfsRun (productGraph G A) (q.source, A.start)).visited (v', qF) with
    | none => simp [hv] at hs
    | some dp =>
      rcases dp with ⟨d, prev⟩
      simp only [hv, Option.some.injEq] at hs
      obtain ⟨p, hsp, hlen, hseq⟩ := hrec (v', qF) d prev hv
      have hdist_prod : HasShortestLDist (productGraph G A).toLTS (q.source, A.start) (v', qF) d :=
        hlen ▸ hasShortestLDist_of_isShortestLPath hsp
      have hdist_m : HasShortestMatchingDist G.toLTS A.accepts q.source v' d :=
        (hasShortestLDist_product_iff_matching hsingle q.source v' d).mp hdist_prod
      refine ⟨projectProductPath p, ?_, ?_⟩
      · rw [isShortestMatchingPath_iff, ← hacc]
        refine ⟨?_, fun p' hp' ↦ ?_⟩
        · rw [FinNFA.mem_accepts_iff_exists_path]
          exact ⟨qF, ((FinNFA.hasSingleAccept_iff A qF).mp hsingle qF).mpr rfl, ⟨productPathRun p⟩⟩
        · have hle := (hasShortestMatchingDist_iff.mp hdist_m).2 p' hp'
          simpa [hlen] using hle
      · rw [projectProductPath_toSeq, ← hseq, hs]

/-- Step bound for Algorithm 3 on a general finite NFA: `≤ 3 |V| |Q| + |E| |δ| + 1`. -/
theorem alg3State_steps_le {V Q α : Type*} [Fintype V] [Fintype Q] [Fintype α]
    [DecidableEq V] [DecidableEq Q] (G : GraphDB V α) (A : FinNFA Q α) (q : RPQ V α) :
    (alg3State G A q).steps ≤
      3 * (Fintype.card V * Fintype.card Q) + G.edgeCount * A.transCount + 1 := by
  have h1 := (lSingleBfs_correct (productGraph G A) (q.source, A.start)).1
  have h2 := productGraph_edgeCount_le G A
  rw [Fintype.card_prod] at h1
  change (alg3State G A q).steps ≤ _ at h1
  omega

/-- Step bound for Algorithm 3 on a deterministic automaton: `≤ 3 |V| |Q| + |E| |Q| + 1`. -/
theorem alg3State_steps_le_of_deterministic {V Q α : Type*} [Fintype V] [Fintype Q]
    [DecidableEq V] [DecidableEq Q] (G : GraphDB V α) (A : FinNFA Q α) (q : RPQ V α)
    (hdet : A.IsDeterministic) :
    (alg3State G A q).steps ≤
      3 * (Fintype.card V * Fintype.card Q) + G.edgeCount * Fintype.card Q + 1 := by
  have h1 := (lSingleBfs_correct (productGraph G A) (q.source, A.start)).1
  have h2 := productGraph_edgeCount_le_of_deterministic G A hdet
  rw [Fintype.card_prod] at h1
  change (alg3State G A q).steps ≤ _ at h1
  omega

/-! ## 3. Multi-Accepting-State `bestDist` Dictionary Pass (`main.tex:454`) -/

/-- Single linear pass over a depth-sorted list of product vertices `(u, q)` maintaining the
`bestDist` dictionary of `main.tex:454`: records the shortest depth at which each `u` is first
reached via any accepting state, and keeps precisely the accepting pairs achieving that minimum
depth. -/
def filterMinAcceptAux {V Q : Type*} [DecidableEq V] (isAccept : Q → Bool)
    (depthOf : V × Q → ℕ) :
    List (V × Q) → (V → Option ℕ) → List (V × Q) → List (V × Q) × (V → Option ℕ)
  | [], best, acc => (acc.reverse, best)
  | (u, q) :: rest, best, acc =>
    if isAccept q then
      let d := depthOf (u, q)
      match best u with
      | none =>
        filterMinAcceptAux isAccept depthOf rest
          (Function.update best u (some d)) ((u, q) :: acc)
      | some d0 =>
        if d = d0 then
          filterMinAcceptAux isAccept depthOf rest best ((u, q) :: acc)
        else
          filterMinAcceptAux isAccept depthOf rest best acc
    else
      filterMinAcceptAux isAccept depthOf rest best acc

/-- Top-level `bestDist` dictionary pass starting from an empty dictionary. -/
def filterMinAccept {V Q : Type*} [DecidableEq V] (isAccept : Q → Bool)
    (depthOf : V × Q → ℕ) (xs : List (V × Q)) : List (V × Q) × (V → Option ℕ) :=
  filterMinAcceptAux isAccept depthOf xs (fun _ ↦ none) []

private theorem filterMinAcceptAux_spec {V Q : Type*} [DecidableEq V]
    (isAccept : Q → Bool) (depthOf : V × Q → ℕ) :
    ∀ (xs : List (V × Q)) (best : V → Option ℕ) (acc : List (V × Q)),
      xs.Pairwise (fun x y ↦ depthOf x ≤ depthOf y) →
      (∀ u d0, best u = some d0 → ∀ x ∈ xs, x.1 = u → isAccept x.2 = true → d0 ≤ depthOf x) →
      let res := filterMinAcceptAux isAccept depthOf xs best acc
      (∀ u d0, best u = some d0 → res.2 u = some d0) ∧
      (∀ u, best u = none →
        (∀ d, res.2 u = some d ↔
          (∃ q, (u, q) ∈ xs ∧ isAccept q = true ∧ depthOf (u, q) = d) ∧
          (∀ q, (u, q) ∈ xs → isAccept q = true → d ≤ depthOf (u, q)))) ∧
      ∃ added : List (V × Q),
        res.1 = acc.reverse ++ added ∧
        added.Sublist xs ∧
        (∀ x, x ∈ added ↔ x ∈ xs ∧ isAccept x.2 = true ∧ res.2 x.1 = some (depthOf x)) := by
  intro xs
  induction xs with
  | nil =>
    intro best acc _ _
    refine ⟨fun _ _ h ↦ h, fun u _ d ↦ ?_, [], by simp [filterMinAcceptAux], List.Sublist.slnil,
      fun x ↦ by simp⟩
    simp [filterMinAcceptAux, *]
  | cons hd rest ih =>
    rcases hd with ⟨u, q⟩
    intro best acc hpair hble
    rw [List.pairwise_cons] at hpair
    obtain ⟨hle_rest, hpair_rest⟩ := hpair
    by_cases hacc : isAccept q = true
    · cases hbu : best u with
      | none =>
        let d := depthOf (u, q)
        let best' := Function.update best u (some d)
        have hble' : ∀ w d0, best' w = some d0 →
            ∀ x ∈ rest, x.1 = w → isAccept x.2 = true → d0 ≤ depthOf x := by
          intro w d0 hw x hx hxw hxacc
          by_cases hwu : w = u
          · subst hwu
            simp only [best', Function.update_self, Option.some.injEq] at hw
            subst hw
            exact hle_rest x hx
          · simp only [best', Function.update_of_ne hwu] at hw
            exact hble w d0 hw x (List.mem_cons_of_mem _ hx) hxw hxacc
        obtain ⟨hpres, hnone, added, hres1, hsub, hmem⟩ :=
          ih best' ((u, q) :: acc) hpair_rest hble'
        have hres_eq : filterMinAcceptAux isAccept depthOf ((u, q) :: rest) best acc =
            filterMinAcceptAux isAccept depthOf rest best' ((u, q) :: acc) := by
          simp [filterMinAcceptAux, hacc, hbu, d, best']
        rw [hres_eq]
        have hres2_u : (filterMinAcceptAux isAccept depthOf rest best' ((u, q) :: acc)).2 u =
            some d := hpres u d (by simp [best'])
        refine ⟨?_, ?_, (u, q) :: added, ?_, List.Sublist.cons_cons (u, q) hsub, ?_⟩
        · intro w d0 hw
          have hwu : w ≠ u := by intro hEq; subst hEq; rw [hbu] at hw; cases hw
          exact hpres w d0 (by simp [best', Function.update_of_ne hwu, hw])
        · intro w hbw d'
          by_cases hwu : w = u
          · subst hwu
            rw [hres2_u, Option.some.injEq]
            constructor
            · rintro rfl
              refine ⟨⟨q, List.mem_cons_self .., hacc, rfl⟩, fun q' hq' hq'acc ↦ ?_⟩
              simp only [List.mem_cons, Prod.mk.injEq, true_and] at hq'
              rcases hq' with rfl | hq'
              · exact le_rfl
              · exact hle_rest (w, q') hq'
            · rintro ⟨⟨q', hq', hq'acc, hdq'⟩, hmin⟩
              have h1 : d' ≤ d := hmin q (List.mem_cons_self ..) hacc
              have h2 : d ≤ d' := by
                simp only [List.mem_cons, Prod.mk.injEq, true_and] at hq'
                rcases hq' with rfl | hq'
                · exact le_of_eq hdq'
                · exact hdq' ▸ hle_rest (w, q') hq'
              omega
          · have hbw' : best' w = none := by simp [best', Function.update_of_ne hwu, hbw]
            rw [hnone w hbw' d']
            constructor
            · rintro ⟨⟨q', hq', hq'acc, hdq'⟩, hmin⟩
              refine ⟨⟨q', List.mem_cons_of_mem _ hq', hq'acc, hdq'⟩, fun q'' hq'' hq''acc ↦ ?_⟩
              simp only [List.mem_cons, Prod.mk.injEq] at hq''
              rcases hq'' with ⟨hwu', _⟩ | hq''
              · exact absurd hwu' hwu
              · exact hmin q'' hq'' hq''acc
            · rintro ⟨⟨q', hq', hq'acc, hdq'⟩, hmin⟩
              simp only [List.mem_cons, Prod.mk.injEq] at hq'
              rcases hq' with ⟨hwu', _⟩ | hq'
              · exact absurd hwu' hwu
              · exact ⟨⟨q', hq', hq'acc, hdq'⟩,
                  fun q'' hq'' hq''acc ↦ hmin q'' (List.mem_cons_of_mem _ hq'') hq''acc⟩
        · simpa [List.reverse_cons, List.append_assoc] using hres1
        · intro x
          simp only [List.mem_cons]
          constructor
          · rintro (rfl | hx)
            · exact ⟨Or.inl rfl, hacc, hres2_u⟩
            · obtain ⟨hx_rest, hx_acc, hx_best⟩ := (hmem x).mp hx
              exact ⟨Or.inr hx_rest, hx_acc, hx_best⟩
          · rintro ⟨rfl | hx_rest, hx_acc, hx_best⟩
            · exact Or.inl rfl
            · exact Or.inr ((hmem x).mpr ⟨hx_rest, hx_acc, hx_best⟩)
      | some d0 =>
        have hble' : ∀ w d1, best w = some d1 →
            ∀ x ∈ rest, x.1 = w → isAccept x.2 = true → d1 ≤ depthOf x :=
          fun w d1 hw x hx hxw hxacc ↦ hble w d1 hw x (List.mem_cons_of_mem _ hx) hxw hxacc
        by_cases hdeq : depthOf (u, q) = d0
        · obtain ⟨hpres, hnone, added, hres1, hsub, hmem⟩ :=
            ih best ((u, q) :: acc) hpair_rest hble'
          have hres_eq : filterMinAcceptAux isAccept depthOf ((u, q) :: rest) best acc =
              filterMinAcceptAux isAccept depthOf rest best ((u, q) :: acc) := by
            simp [filterMinAcceptAux, hacc, hbu, hdeq]
          rw [hres_eq]
          have hres2_u : (filterMinAcceptAux isAccept depthOf rest best ((u, q) :: acc)).2 u =
              some d0 := hpres u d0 hbu
          refine ⟨hpres, ?_, (u, q) :: added, ?_, List.Sublist.cons_cons (u, q) hsub, ?_⟩
          · intro w hbw d'
            have hwu : w ≠ u := by intro hEq; subst hEq; rw [hbu] at hbw; cases hbw
            rw [hnone w hbw d']
            constructor
            · rintro ⟨⟨q', hq', hq'acc, hdq'⟩, hmin⟩
              refine ⟨⟨q', List.mem_cons_of_mem _ hq', hq'acc, hdq'⟩, fun q'' hq'' hq''acc ↦ ?_⟩
              simp only [List.mem_cons, Prod.mk.injEq] at hq''
              rcases hq'' with ⟨hwu', _⟩ | hq''
              · exact absurd hwu' hwu
              · exact hmin q'' hq'' hq''acc
            · rintro ⟨⟨q', hq', hq'acc, hdq'⟩, hmin⟩
              simp only [List.mem_cons, Prod.mk.injEq] at hq'
              rcases hq' with ⟨hwu', _⟩ | hq'
              · exact absurd hwu' hwu
              · exact ⟨⟨q', hq', hq'acc, hdq'⟩,
                  fun q'' hq'' hq''acc ↦ hmin q'' (List.mem_cons_of_mem _ hq'') hq''acc⟩
          · simpa [List.reverse_cons, List.append_assoc] using hres1
          · intro x
            simp only [List.mem_cons]
            constructor
            · rintro (rfl | hx)
              · exact ⟨Or.inl rfl, hacc, by simpa [hdeq] using hres2_u⟩
              · obtain ⟨hx_rest, hx_acc, hx_best⟩ := (hmem x).mp hx
                exact ⟨Or.inr hx_rest, hx_acc, hx_best⟩
            · rintro ⟨rfl | hx_rest, hx_acc, hx_best⟩
              · exact Or.inl rfl
              · exact Or.inr ((hmem x).mpr ⟨hx_rest, hx_acc, hx_best⟩)
        · obtain ⟨hpres, hnone, added, hres1, hsub, hmem⟩ := ih best acc hpair_rest hble'
          have hres_eq : filterMinAcceptAux isAccept depthOf ((u, q) :: rest) best acc =
              filterMinAcceptAux isAccept depthOf rest best acc := by
            simp [filterMinAcceptAux, hacc, hbu, hdeq]
          rw [hres_eq]
          have hres2_u : (filterMinAcceptAux isAccept depthOf rest best acc).2 u = some d0 :=
            hpres u d0 hbu
          refine ⟨hpres, ?_, added, hres1, List.Sublist.cons (u, q) hsub, ?_⟩
          · intro w hbw d'
            have hwu : w ≠ u := by intro hEq; subst hEq; rw [hbu] at hbw; cases hbw
            rw [hnone w hbw d']
            constructor
            · rintro ⟨⟨q', hq', hq'acc, hdq'⟩, hmin⟩
              refine ⟨⟨q', List.mem_cons_of_mem _ hq', hq'acc, hdq'⟩, fun q'' hq'' hq''acc ↦ ?_⟩
              simp only [List.mem_cons, Prod.mk.injEq] at hq''
              rcases hq'' with ⟨hwu', _⟩ | hq''
              · exact absurd hwu' hwu
              · exact hmin q'' hq'' hq''acc
            · rintro ⟨⟨q', hq', hq'acc, hdq'⟩, hmin⟩
              simp only [List.mem_cons, Prod.mk.injEq] at hq'
              rcases hq' with ⟨hwu', _⟩ | hq'
              · exact absurd hwu' hwu
              · exact ⟨⟨q', hq', hq'acc, hdq'⟩,
                  fun q'' hq'' hq''acc ↦ hmin q'' (List.mem_cons_of_mem _ hq'') hq''acc⟩
          · intro x
            rw [hmem x]
            constructor
            · rintro ⟨hx_rest, hx_acc, hx_best⟩
              exact ⟨List.mem_cons_of_mem _ hx_rest, hx_acc, hx_best⟩
            · rintro ⟨hx, hx_acc, hx_best⟩
              simp only [List.mem_cons] at hx
              rcases hx with rfl | hx_rest
              · rw [hres2_u, Option.some.injEq] at hx_best
                exact absurd hx_best.symm hdeq
              · exact ⟨hx_rest, hx_acc, hx_best⟩
    · have hble' : ∀ w d1, best w = some d1 →
          ∀ x ∈ rest, x.1 = w → isAccept x.2 = true → d1 ≤ depthOf x :=
        fun w d1 hw x hx hxw hxacc ↦ hble w d1 hw x (List.mem_cons_of_mem _ hx) hxw hxacc
      obtain ⟨hpres, hnone, added, hres1, hsub, hmem⟩ := ih best acc hpair_rest hble'
      have hres_eq : filterMinAcceptAux isAccept depthOf ((u, q) :: rest) best acc =
          filterMinAcceptAux isAccept depthOf rest best acc := by
        simp [filterMinAcceptAux, hacc]
      rw [hres_eq]
      refine ⟨hpres, ?_, added, hres1, List.Sublist.cons (u, q) hsub, ?_⟩
      · intro w hbw d'
        rw [hnone w hbw d']
        constructor
        · rintro ⟨⟨q', hq', hq'acc, hdq'⟩, hmin⟩
          refine ⟨⟨q', List.mem_cons_of_mem _ hq', hq'acc, hdq'⟩, fun q'' hq'' hq''acc ↦ ?_⟩
          simp only [List.mem_cons, Prod.mk.injEq] at hq''
          rcases hq'' with ⟨rfl, rfl⟩ | hq''
          · exact absurd hq''acc hacc
          · exact hmin q'' hq'' hq''acc
        · rintro ⟨⟨q', hq', hq'acc, hdq'⟩, hmin⟩
          simp only [List.mem_cons, Prod.mk.injEq] at hq'
          rcases hq' with ⟨rfl, rfl⟩ | hq'
          · exact absurd hq'acc hacc
          · exact ⟨⟨q', hq', hq'acc, hdq'⟩,
              fun q'' hq'' hq''acc ↦ hmin q'' (List.mem_cons_of_mem _ hq'') hq''acc⟩
      · intro x
        rw [hmem x]
        constructor
        · rintro ⟨hx_rest, hx_acc, hx_best⟩
          exact ⟨List.mem_cons_of_mem _ hx_rest, hx_acc, hx_best⟩
        · rintro ⟨hx, hx_acc, hx_best⟩
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx_rest
          · exact absurd hx_acc hacc
          · exact ⟨hx_rest, hx_acc, hx_best⟩

/-- Exact specification of `filterMinAccept` on any depth-monotone list `xs`. -/
theorem filterMinAccept_spec {V Q : Type*} [DecidableEq V] (isAccept : Q → Bool)
    (depthOf : V × Q → ℕ) (xs : List (V × Q))
    (hpair : xs.Pairwise (fun x y ↦ depthOf x ≤ depthOf y)) :
    let res := filterMinAccept isAccept depthOf xs
    res.1.Sublist xs ∧
    (∀ u d, res.2 u = some d ↔
      (∃ q, (u, q) ∈ xs ∧ isAccept q = true ∧ depthOf (u, q) = d) ∧
      (∀ q, (u, q) ∈ xs → isAccept q = true → d ≤ depthOf (u, q))) ∧
    (∀ x, x ∈ res.1 ↔ x ∈ xs ∧ isAccept x.2 = true ∧ res.2 x.1 = some (depthOf x)) := by
  obtain ⟨_, hnone, added, hres1, hsub, hmem⟩ :=
    filterMinAcceptAux_spec isAccept depthOf xs (fun _ ↦ none) [] hpair (fun _ _ h ↦ by cases h)
  simp only [List.reverse_nil, List.nil_append] at hres1
  refine ⟨hres1 ▸ hsub, fun u d ↦ hnone u rfl d, fun x ↦ ?_⟩
  simpa [filterMinAccept, hres1] using hmem x

/-! ## 4. Algorithm 4 (`alg:paths`, `main.tex:385-423`) and Theorems 4–5 -/

/-- BFS phase of Algorithm 4 (`alg:paths`): runs `lBfsRun` on `G_×` from `(q.source, A.start)`. -/
def alg4BfsState {V Q α : Type*} [Fintype V] [Fintype Q] [DecidableEq V] [DecidableEq Q]
    (G : GraphDB V α) (A : FinNFA Q α) (q : RPQ V α) : LBfsState (V × Q) α :=
  lBfsRun (productGraph G A) (q.source, A.start)

/-- Accepting product targets selected by single-accepting-state Algorithm 4 (`alg:paths`,
line 10: `q == q_F`, `main.tex:400`). -/
def alg4SingleTargets {V Q α : Type*} [Fintype V] [Fintype Q] [DecidableEq V] [DecidableEq Q]
    (G : GraphDB V α) (A : FinNFA Q α) (q : RPQ V α) (qF : Q) : List (V × Q) :=
  (lBfsReachedList (alg4BfsState G A q)).filter fun x ↦ x.2 == qF

/-- Accepting product targets selected by multi-accepting-state Algorithm 4 using the `bestDist`
dictionary pass (`main.tex:454`). -/
def alg4MultiTargets {V Q α : Type*} [Fintype V] [Fintype Q] [DecidableEq V] [DecidableEq Q]
    (G : GraphDB V α) (A : FinNFA Q α) (q : RPQ V α) : List (V × Q) :=
  let s := alg4BfsState G A q
  (filterMinAccept A.isAccept
    (fun x ↦ match s.visited x with | some e => e.depth | none => 0)
    (lBfsReachedList s)).1

/-- Projected labelled shortest paths enumerated by Algorithm 4 from a given list of product
targets `targets`. -/
def alg4EnumPaths {V Q α : Type*} [Fintype V] [Fintype Q] [DecidableEq V] [DecidableEq Q]
    (G : GraphDB V α) (A : FinNFA Q α) (q : RPQ V α) (targets : List (V × Q)) :
    List (LPathSeq V α) :=
  let s := alg4BfsState G A q
  let distOf := fun x ↦ match s.visited x with | some e => e.depth | none => 0
  let predsOf := fun x ↦ match s.visited x with | some e => e.preds | none => []
  (lSmartEnumRemaining (q.source, A.start) distOf predsOf (lSmartEnumInit targets)).map
    projectLPathSeq

/-- Single-accepting-state Algorithm 4 output list (`alg:paths`, `main.tex:385-423`). -/
def alg4SinglePaths {V Q α : Type*} [Fintype V] [Fintype Q] [DecidableEq V] [DecidableEq Q]
    (G : GraphDB V α) (A : FinNFA Q α) (q : RPQ V α) (qF : Q) : List (LPathSeq V α) :=
  alg4EnumPaths G A q (alg4SingleTargets G A q qF)

/-- Multi-accepting-state Algorithm 4 output list (`main.tex:454`). -/
def alg4MultiPaths {V Q α : Type*} [Fintype V] [Fintype Q] [DecidableEq V] [DecidableEq Q]
    (G : GraphDB V α) (A : FinNFA Q α) (q : RPQ V α) : List (LPathSeq V α) :=
  alg4EnumPaths G A q (alg4MultiTargets G A q)

theorem alg4BfsState_eq {V Q α : Type*} [Fintype V] [Fintype Q] [DecidableEq V] [DecidableEq Q]
    (G : GraphDB V α) (A : FinNFA Q α) (q : RPQ V α) :
    alg4BfsState G A q = lBfsRun (productGraph G A) (q.source, A.start) := by rfl

theorem alg4SingleTargets_eq {V Q α : Type*} [Fintype V] [Fintype Q] [DecidableEq V] [DecidableEq Q]
    (G : GraphDB V α) (A : FinNFA Q α) (q : RPQ V α) (qF : Q) :
    alg4SingleTargets G A q qF =
      (lBfsReachedList (lBfsRun (productGraph G A) (q.source, A.start))).filter fun x ↦
        x.2 == qF := by rfl

theorem alg4EnumPaths_eq {V Q α : Type*} [Fintype V] [Fintype Q] [DecidableEq V] [DecidableEq Q]
    (G : GraphDB V α) (A : FinNFA Q α) (q : RPQ V α) (targets : List (V × Q)) :
    alg4EnumPaths G A q targets =
      (lSmartEnumRemaining (q.source, A.start)
        (fun x ↦ match (lBfsRun (productGraph G A) (q.source, A.start)).visited x with
          | some e => e.depth | none => 0)
        (fun x ↦ match (lBfsRun (productGraph G A) (q.source, A.start)).visited x with
          | some e => e.preds | none => [])
        (lSmartEnumInit targets)).map projectLPathSeq := by rfl

theorem alg4SinglePaths_eq {V Q α : Type*} [Fintype V] [Fintype Q] [DecidableEq V] [DecidableEq Q]
    (G : GraphDB V α) (A : FinNFA Q α) (q : RPQ V α) (qF : Q) :
    alg4SinglePaths G A q qF = alg4EnumPaths G A q (alg4SingleTargets G A q qF) := by rfl

private theorem alg4MultiTargets_spec {V Q α : Type*} [Fintype V] [Fintype Q]
    [DecidableEq V] [DecidableEq Q] (G : GraphDB V α) (A : FinNFA Q α) (q : RPQ V α) :
    (alg4MultiTargets G A q).Nodup ∧
    (∀ x ∈ alg4MultiTargets G A q, ((alg4BfsState G A q).visited x).isSome = true) ∧
    (∀ v' qf, (v', qf) ∈ alg4MultiTargets G A q ↔
      A.isAccept qf = true ∧
      ∃ d, HasShortestMatchingDist G.toLTS A.accepts q.source v' d ∧
        HasShortestLDist (productGraph G A).toLTS (q.source, A.start) (v', qf) d) := by
  let s := lBfsRun (productGraph G A) (q.source, A.start)
  let depthOf : V × Q → ℕ := fun x ↦ match s.visited x with | some e => e.depth | none => 0
  have hpair_raw := lBfsRun_reachedList_pairwise_mono (productGraph G A) (q.source, A.start)
  have hpair : (lBfsReachedList s).Pairwise (fun x y ↦ depthOf x ≤ depthOf y) := by
    refine hpair_raw.imp fun {x y} h ↦ ?_
    dsimp only [depthOf, s]
    cases h1 : (lBfsRun (productGraph G A) (q.source, A.start)).visited x <;>
      cases h2 : (lBfsRun (productGraph G A) (q.source, A.start)).visited y <;>
      simp only [h1, h2] at h ⊢ <;>
      exact h
  obtain ⟨hsub, hbest, hmem⟩ := filterMinAccept_spec A.isAccept depthOf (lBfsReachedList s) hpair
  have hnodup : (alg4MultiTargets G A q).Nodup :=
    hsub.nodup (lBfsRun_reachedList_nodup (productGraph G A) (q.source, A.start))
  have hvis_mem : ∀ x ∈ alg4MultiTargets G A q, ((alg4BfsState G A q).visited x).isSome = true := by
    intro x hx
    exact (lBfsRun_visited_iff_reachable (productGraph G A) (q.source, A.start) x).mpr
      ((lBfsRun_mem_reachedList_iff (productGraph G A) (q.source, A.start) x).mp (hsub.subset hx))
  refine ⟨hnodup, hvis_mem, fun v' qf ↦ ?_⟩
  have hchar := hmem (v', qf)
  change (v', qf) ∈ alg4MultiTargets G A q ↔ _ at hchar
  rw [hchar]
  constructor
  · rintro ⟨hreach_mem, hqf_acc, hbest_eq⟩
    have hreach := (lBfsRun_mem_reachedList_iff (productGraph G A) (q.source, A.start) _).mp
      hreach_mem
    have hvis := (lBfsRun_visited_iff_reachable (productGraph G A) (q.source, A.start) _).mpr hreach
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hvis
    have hd_eq : depthOf (v', qf) = e.depth := by simp [depthOf, s, he]
    rw [hd_eq, hbest] at hbest_eq
    obtain ⟨_, hmin⟩ := hbest_eq
    have hd_prod : HasShortestLDist (productGraph G A).toLTS (q.source, A.start) (v', qf) e.depth :=
      lBfsRun_dist (productGraph G A) (q.source, A.start) (v', qf) e he
    refine ⟨hqf_acc, e.depth, ?_, hd_prod⟩
    rw [hasShortestMatchingDist_iff_min_product]
    refine ⟨⟨qf, hqf_acc, hd_prod⟩, fun qf' d' hqf'_acc hd' ↦ ?_⟩
    obtain ⟨p', _⟩ := hd'.exists_path
    have hreach' : LReachable (productGraph G A).toLTS (q.source, A.start) (v', qf') :=
      lReachable_iff.mpr ⟨p'⟩
    have hmem' := (lBfsRun_mem_reachedList_iff (productGraph G A) (q.source, A.start) _).mpr hreach'
    have hvis' := (lBfsRun_visited_iff_reachable (productGraph G A) (q.source, A.start) _).mpr
      hreach'
    obtain ⟨e', he'⟩ := Option.isSome_iff_exists.mp hvis'
    have hd'_eq : e'.depth = d' :=
      hasShortestLDist_unique (lBfsRun_dist (productGraph G A) (q.source, A.start) _ e' he') hd'
    have hle := hmin qf' hmem' hqf'_acc
    simpa [depthOf, s, he', hd'_eq] using hle
  · rintro ⟨hqf_acc, d, hdm, hd_prod⟩
    obtain ⟨p, _⟩ := hd_prod.exists_path
    have hreach : LReachable (productGraph G A).toLTS (q.source, A.start) (v', qf) :=
      lReachable_iff.mpr ⟨p⟩
    have hmem_r := (lBfsRun_mem_reachedList_iff (productGraph G A) (q.source, A.start) _).mpr hreach
    have hvis := (lBfsRun_visited_iff_reachable (productGraph G A) (q.source, A.start) _).mpr hreach
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hvis
    have hed : e.depth = d :=
      hasShortestLDist_unique (lBfsRun_dist (productGraph G A) (q.source, A.start) _ e he) hd_prod
    have hdep_eq : depthOf (v', qf) = d := by simp [depthOf, s, he, hed]
    refine ⟨hmem_r, hqf_acc, ?_⟩
    rw [hdep_eq, hbest]
    refine ⟨⟨qf, hmem_r, hqf_acc, hdep_eq⟩, fun qf' hmem' hqf'_acc ↦ ?_⟩
    have hreach' := (lBfsRun_mem_reachedList_iff (productGraph G A) (q.source, A.start) _).mp hmem'
    have hvis' := (lBfsRun_visited_iff_reachable (productGraph G A) (q.source, A.start) _).mpr
      hreach'
    obtain ⟨e', he'⟩ := Option.isSome_iff_exists.mp hvis'
    have hd' := lBfsRun_dist (productGraph G A) (q.source, A.start) (v', qf') e' he'
    have hmin_q := ((hasShortestMatchingDist_iff_min_product q.source v' d).mp hdm).2
    simpa [depthOf, s, he'] using hmin_q qf' e'.depth hqf'_acc hd'

private abbrev Alg4EnumResult {V Q α : Type*} [Fintype V] [Fintype Q]
    [DecidableEq V] [DecidableEq Q]
    (G : GraphDB V α) (A : FinNFA Q α) (q : RPQ V α) (targets : List (V × Q)) : Prop :=
  let s := alg4BfsState G A q
  let predsOf := fun x ↦ match s.visited x with | some e => e.preds | none => []
  let paths := alg4EnumPaths G A q targets
  paths.Nodup ∧
  (∀ π : LPathSeq V α, π ∈ paths ↔
    IsShortestMatchingPathSeq G.toLTS q.regex.matches' q.source π) ∧
  (∀ v' : V, v' ∈ rpqEval G.toLTS q ↔ ∃ π ∈ paths, π.target = v') ∧
  ∃ (bursts : List (LPathSeq V α × ℕ)),
    bursts.map Prod.fst = paths ∧
    (∀ b ∈ bursts, b.2 ≤ 2 * b.1.outputSize + 2) ∧
    (lEnumTrace (q.source, A.start) predsOf ((bursts.map Prod.snd).sum + 1)
      (lSmartEnumInit targets)).2 = ⟨[], [], .halted⟩ ∧
    (bursts.map Prod.snd).sum + 1 ≤ 4 * LPathSeq.totalOutputSize paths + 1

private theorem alg4_enum_core {V Q α : Type*} [Fintype V] [Fintype Q]
    [DecidableEq V] [DecidableEq Q]
    (G : GraphDB V α) (A : FinNFA Q α) (q : RPQ V α) (targets : List (V × Q))
    (hacc : A.accepts = q.regex.matches') (hunamb : A.IsUnambiguous)
    (ht_nodup : targets.Nodup)
    (ht_spec : ∀ v' qf, (v', qf) ∈ targets ↔
      A.isAccept qf = true ∧
      ∃ d, HasShortestMatchingDist G.toLTS A.accepts q.source v' d ∧
        HasShortestLDist (productGraph G A).toLTS (q.source, A.start) (v', qf) d) :
    Alg4EnumResult G A q targets := by
  let s := lBfsRun (productGraph G A) (q.source, A.start)
  let distOf : V × Q → ℕ := fun x ↦ match s.visited x with | some e => e.depth | none => 0
  let predsOf : V × Q → List (α × (V × Q)) :=
    fun x ↦ match s.visited x with | some e => e.preds | none => []
  have hdag : IsShortestLPathDag (productGraph G A).toLTS (q.source, A.start)
      (fun u ↦ (s.visited u).isSome = true) distOf predsOf := by
    convert isShortestLPathDag_lBfsRun (productGraph G A) (q.source, A.start) using 1
    · funext u; dsimp only [distOf, s]
      cases (lBfsRun (productGraph G A) (q.source, A.start)).visited u <;> rfl
    · funext u; dsimp only [predsOf, s]
      cases (lBfsRun (productGraph G A) (q.source, A.start)).visited u <;> rfl
  have hreach_all : ∀ u, LReachable (productGraph G A).toLTS (q.source, A.start) u →
      (s.visited u).isSome = true :=
    fun u hu ↦ (lBfsRun_visited_iff_reachable (productGraph G A) (q.source, A.start) u).mpr hu
  have ht_vis : ∀ x ∈ targets, (s.visited x).isSome = true := by
    intro x hx
    rcases x with ⟨v', qf⟩
    obtain ⟨_, d, _, hd_prod⟩ := (ht_spec v' qf).mp hx
    obtain ⟨p, _⟩ := hd_prod.exists_path
    exact hreach_all (v', qf) (lReachable_iff.mpr ⟨p⟩)
  let rawPaths := lSmartEnumRemaining (q.source, A.start) distOf predsOf (lSmartEnumInit targets)
  have hraw_eq : rawPaths = targets.flatMap fun t ↦ lDagPathsAux predsOf (q.source, A.start)
      (distOf t) t [] :=
    lSmartEnumRemaining_init (q.source, A.start) distOf predsOf targets
  have hraw_mem : ∀ sx, sx ∈ rawPaths ↔
      ∃ t ∈ targets, ∃ p : LPath (productGraph G A).toLTS (q.source, A.start) t,
        IsShortestLPath (productGraph G A).toLTS p ∧ p.toSeq = sx := by
    intro sx
    rw [hraw_eq, List.mem_flatMap]
    constructor
    · rintro ⟨t, ht, hsx⟩
      have hsp := lDagPathsAux_spec hdag hreach_all (distOf t) t [] (ht_vis t ht) rfl
      obtain ⟨p, hp_short, hp_seq⟩ := (hsp.2 sx).mp hsx
      refine ⟨t, ht, p, hp_short, ?_⟩
      exact LPathSeq.ext (by simp [← hp_seq]) (by simpa using congrArg LPathSeq.steps hp_seq)
    · rintro ⟨t, ht, p, hp_short, rfl⟩
      have hsp := lDagPathsAux_spec hdag hreach_all (distOf t) t [] (ht_vis t ht) rfl
      refine ⟨t, ht, (hsp.2 p.toSeq).mpr ⟨p, hp_short, ?_⟩⟩
      exact LPathSeq.ext (by simp) (by simp)
  have hraw_nodup : rawPaths.Nodup := by
    rw [hraw_eq, List.nodup_flatMap]
    refine ⟨fun t ht ↦ (lDagPathsAux_spec hdag hreach_all (distOf t) t [] (ht_vis t ht) rfl).1, ?_⟩
    refine ht_nodup.imp_of_mem fun {t₁ t₂} ht₁ ht₂ hne sx hsx₁ hsx₂ ↦ ?_
    obtain ⟨p₁, _, hp₁⟩ := ((lDagPathsAux_spec hdag hreach_all (distOf t₁) t₁ []
      (ht_vis t₁ ht₁) rfl).2 sx).mp hsx₁
    obtain ⟨p₂, _, hp₂⟩ := ((lDagPathsAux_spec hdag hreach_all (distOf t₂) t₂ []
      (ht_vis t₂ ht₂) rfl).2 sx).mp hsx₂
    have h1 : p₁.toSeq = sx :=
      LPathSeq.ext (by simp [← hp₁]) (by simpa using congrArg LPathSeq.steps hp₁)
    have h2 : p₂.toSeq = sx :=
      LPathSeq.ext (by simp [← hp₂]) (by simpa using congrArg LPathSeq.steps hp₂)
    have htgt := congrArg LPathSeq.target (h1.trans h2.symm)
    rw [LPath.toSeq_target, LPath.toSeq_target] at htgt
    exact hne htgt
  have hpaths_nodup : (alg4EnumPaths G A q targets).Nodup := by
    change (rawPaths.map projectLPathSeq).Nodup
    rw [List.nodup_map_iff_inj_on hraw_nodup]
    intro sx₁ hsx₁ sx₂ hsx₂ hproj
    obtain ⟨⟨v₁, q₁⟩, ht₁, p₁, _, rfl⟩ := (hraw_mem sx₁).mp hsx₁
    obtain ⟨⟨v₂, q₂⟩, ht₂, p₂, _, rfl⟩ := (hraw_mem sx₂).mp hsx₂
    obtain ⟨hq₁, _⟩ := (ht_spec v₁ q₁).mp ht₁
    obtain ⟨hq₂, _⟩ := (ht_spec v₂ q₂).mp ht₂
    rw [← projectProductPath_toSeq, ← projectProductPath_toSeq] at hproj
    have hv : v₁ = v₂ := by
      have htgt := congrArg LPathSeq.target hproj
      rw [LPath.toSeq_target, LPath.toSeq_target] at htgt
      exact htgt
    subst hv
    have hp_eq : projectProductPath p₁ = projectProductPath p₂ :=
      LPath.toSeq_injective hproj
    obtain ⟨hq_eq, hpeq⟩ := productPath_eq_of_project_eq hunamb hq₁ hq₂ p₁ p₂ hp_eq
    subst hq_eq
    simpa using congrArg LPath.toSeq hpeq
  have hpaths_mem : ∀ π : LPathSeq V α, π ∈ alg4EnumPaths G A q targets ↔
      IsShortestMatchingPathSeq G.toLTS q.regex.matches' q.source π := by
    intro π
    change π ∈ rawPaths.map projectLPathSeq ↔ _
    rw [List.mem_map, isShortestMatchingPathSeq_iff]
    constructor
    · rintro ⟨sx, hsx, rfl⟩
      obtain ⟨⟨v', qf⟩, ht, p, hp_short, rfl⟩ := (hraw_mem sx).mp hsx
      obtain ⟨hqf_acc, d, hdm, hd_prod⟩ := (ht_spec v' qf).mp ht
      have hplen : p.length = d :=
        hasShortestLDist_unique (hasShortestLDist_of_isShortestLPath hp_short) hd_prod
      refine ⟨v', projectProductPath p, ?_, projectProductPath_toSeq p⟩
      rw [isShortestMatchingPath_iff, ← hacc]
      refine ⟨?_, fun p' hp' ↦ ?_⟩
      · rw [FinNFA.mem_accepts_iff_exists_path]
        exact ⟨qf, hqf_acc, ⟨productPathRun p⟩⟩
      · have hle := (hasShortestMatchingDist_iff.mp hdm).2 p' hp'
        simpa [hplen] using hle
    · rintro ⟨v', p, hsp, rfl⟩
      obtain ⟨hpL, hpmin⟩ := isShortestMatchingPath_iff.mp hsp
      have hdm : HasShortestMatchingDist G.toLTS A.accepts q.source v' p.length :=
        hasShortestMatchingDist_iff.mpr ⟨⟨p, hacc ▸ hpL, rfl⟩, fun p' hp' ↦ hpmin p' (hacc ▸ hp')⟩
      have hpA : p.label ∈ A.accepts := hacc ▸ hpL
      rw [FinNFA.mem_accepts_iff_exists_path] at hpA
      obtain ⟨qf, hqf_acc, ⟨r⟩⟩ := hpA
      have hd_prod : HasShortestLDist (productGraph G A).toLTS (q.source, A.start) (v', qf)
          p.length := by
        rw [hasShortestLDist_iff]
        refine ⟨⟨liftProductPath p r, by rw [← projectProductPath_length, project_liftProductPath]⟩,
          fun p' ↦ ?_⟩
        have hp' : (projectProductPath p').label ∈ q.regex.matches' := by
          rw [← hacc, FinNFA.mem_accepts_iff_exists_path]
          exact ⟨qf, hqf_acc, ⟨productPathRun p'⟩⟩
        simpa using hpmin (projectProductPath p') hp'
      have ht : (v', qf) ∈ targets := (ht_spec v' qf).mpr ⟨hqf_acc, p.length, hdm, hd_prod⟩
      have hlp_short : IsShortestLPath (productGraph G A).toLTS (liftProductPath p r) := by
        rw [isShortestLPath_iff]
        intro p'
        have hlen : (liftProductPath p r).length = p.length := by
          rw [← projectProductPath_length, project_liftProductPath]
        rw [hlen]
        exact hd_prod.le_length p'
      refine ⟨(liftProductPath p r).toSeq,
        (hraw_mem _).mpr ⟨(v', qf), ht, liftProductPath p r, hlp_short, rfl⟩, ?_⟩
      rw [← projectProductPath_toSeq, project_liftProductPath]
  have hval : LSmartEnumValid (fun u ↦ (s.visited u).isSome = true)
      (lSmartEnumInit (α := α) targets) :=
    lSmartEnumValid_of_init (α := α) ht_vis
  obtain ⟨rawBursts, hrmap, hrdel, hrhalt, hrtot⟩ :=
    lSmartEnum_full_run hdag hreach_all (lSmartEnumInit targets) hval
  have htot_eq : LPathSeq.totalOutputSize (alg4EnumPaths G A q targets) =
      LPathSeq.totalOutputSize rawPaths := by
    change LPathSeq.totalOutputSize (rawPaths.map projectLPathSeq) = _
    simp [LPathSeq.totalOutputSize_eq_sum, List.map_map, Function.comp_def]
  refine ⟨hpaths_nodup, hpaths_mem, ?_,
    rawBursts.map fun b ↦ (projectLPathSeq b.1, b.2), ?_, ?_, ?_, ?_⟩
  · intro v'
    constructor
    · intro hv'
      rw [mem_rpqEval_iff] at hv'
      have hex : ∃ n : ℕ, ∃ p : LPath G.toLTS q.source v',
          p.label ∈ q.regex.matches' ∧ p.length = n := by
        obtain ⟨p, hp⟩ := hv'
        exact ⟨p.length, p, hp, rfl⟩
      classical
      obtain ⟨p, hpL, hplen⟩ := Nat.find_spec hex
      have hsp : IsShortestMatchingPath G.toLTS q.regex.matches' p :=
        isShortestMatchingPath_iff.mpr ⟨hpL, fun p' hp' ↦ hplen ▸ Nat.find_min' hex ⟨p', hp', rfl⟩⟩
      exact ⟨p.toSeq,
        (hpaths_mem p.toSeq).mpr (isShortestMatchingPathSeq_iff.mpr ⟨v', p, hsp, rfl⟩),
        LPath.toSeq_target p⟩
    · rintro ⟨π, hπ, rfl⟩
      obtain ⟨v', p, hsp, rfl⟩ := isShortestMatchingPathSeq_iff.mp ((hpaths_mem π).mp hπ)
      rw [LPath.toSeq_target, mem_rpqEval_iff]
      exact ⟨p, (isShortestMatchingPath_iff.mp hsp).1⟩
  · rw [List.map_map]
    have hcomp :
        (Prod.fst ∘ fun b : LPathSeq (V × Q) α × ℕ ↦ (projectLPathSeq b.1, b.2)) =
          projectLPathSeq ∘ Prod.fst := rfl
    rw [hcomp, ← List.map_map, hrmap]
    unfold alg4EnumPaths
    dsimp only
    congr 2
  · intro b hb
    rw [List.mem_map] at hb
    obtain ⟨rb, hrb, rfl⟩ := hb
    simpa using hrdel rb hrb
  · simp only [List.map_map, Function.comp_def]
    convert hrhalt using 3
    funext x
    dsimp only [predsOf, s, alg4BfsState]
  · simpa [List.map_map, Function.comp_def, htot_eq] using hrtot

/-- **Theorem 4** (`theo:corr`, `main.tex:443-448`): if `A` recognizes `q.regex`, is unambiguous,
and has a single accepting state `qF`, then Algorithm 4 (`alg:paths`) returns, for every
`v' ∈ ⟦q⟧_G`, every shortest `q.regex`-matching path from `q.source` to `v'` **precisely once**,
with BFS preprocessing `≤ 3 |V| |Q| + |E_×| + 1`, target scan `≤ |V| |Q|`, per-path delay
`≤ 2 · π.outputSize + 2`, and total enumeration steps `≤ 4 |O| + 1`. -/
theorem theorem_rpq_all_shortest_correct {V Q α : Type*} [Fintype V] [Fintype Q]
    [DecidableEq V] [DecidableEq Q]
    (G : GraphDB V α) (A : FinNFA Q α) (q : RPQ V α) (qF : Q)
    (hacc : A.accepts = q.regex.matches') (hunamb : A.IsUnambiguous)
    (hsingle : A.HasSingleAccept qF) :
    let s := alg4BfsState G A q
    let predsOf := fun x ↦ match s.visited x with | some e => e.preds | none => []
    let paths := alg4SinglePaths G A q qF
    s.steps + (lBfsReachedList s).length ≤
      4 * (Fintype.card V * Fintype.card Q) + (productGraph G A).edgeCount + 1 ∧
    paths.Nodup ∧
    (∀ π : LPathSeq V α, π ∈ paths ↔
      IsShortestMatchingPathSeq G.toLTS q.regex.matches' q.source π) ∧
    (∀ v' : V, v' ∈ rpqEval G.toLTS q ↔ ∃ π ∈ paths, π.target = v') ∧
    ∃ (bursts : List (LPathSeq V α × ℕ)),
      bursts.map Prod.fst = paths ∧
      (∀ b ∈ bursts, b.2 ≤ 2 * b.1.outputSize + 2) ∧
      (lEnumTrace (q.source, A.start) predsOf ((bursts.map Prod.snd).sum + 1)
        (lSmartEnumInit (alg4SingleTargets G A q qF))).2 = ⟨[], [], .halted⟩ ∧
      (bursts.map Prod.snd).sum + 1 ≤ 4 * LPathSeq.totalOutputSize paths + 1 := by
  have ht_nodup : (alg4SingleTargets G A q qF).Nodup :=
    (lBfsRun_reachedList_nodup (productGraph G A) (q.source, A.start)).filter _
  have ht_spec : ∀ v' qf, (v', qf) ∈ alg4SingleTargets G A q qF ↔
      A.isAccept qf = true ∧
      ∃ d, HasShortestMatchingDist G.toLTS A.accepts q.source v' d ∧
        HasShortestLDist (productGraph G A).toLTS (q.source, A.start) (v', qf) d := by
    intro v' qf
    have hsing := (FinNFA.hasSingleAccept_iff A qF).mp hsingle qf
    unfold alg4SingleTargets alg4BfsState
    simp only [List.mem_filter, beq_iff_eq, lBfsRun_mem_reachedList_iff, hsing]
    constructor
    · rintro ⟨hreach, rfl⟩
      have hvis := (lBfsRun_visited_iff_reachable (productGraph G A) (q.source, A.start) _).mpr
        hreach
      obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hvis
      have hd := lBfsRun_dist (productGraph G A) (q.source, A.start) (v', qf) e he
      exact ⟨rfl, e.depth,
        (hasShortestLDist_product_iff_matching hsingle q.source v' e.depth).mp hd, hd⟩
    · rintro ⟨rfl, d, _, hd⟩
      obtain ⟨p, _⟩ := hd.exists_path
      exact ⟨lReachable_iff.mpr ⟨p⟩, rfl⟩
  have hcore := alg4_enum_core G A q (alg4SingleTargets G A q qF) hacc hunamb ht_nodup ht_spec
  have hsteps := lBfsRun_steps_le (productGraph G A) (q.source, A.start)
  have hlen : (lBfsReachedList (lBfsRun (productGraph G A) (q.source, A.start))).length ≤
      Fintype.card V * Fintype.card Q := by
    have h1 := (lBfsRun_reachedList_nodup (productGraph G A) (q.source, A.start)).length_le_card
    simpa [Fintype.card_prod] using h1
  rw [Fintype.card_prod] at hsteps
  refine ⟨?_, hcore⟩
  change (lBfsRun (productGraph G A) (q.source, A.start)).steps +
    (lBfsReachedList (lBfsRun (productGraph G A) (q.source, A.start))).length ≤ _
  omega

/-- Multi-accepting-state lifting of Algorithm 4 (`main.tex:454`): using the `bestDist` dictionary
pass `alg4MultiTargets`, any unambiguous `FinNFA` `A` (with arbitrarily many accepting states)
returns every shortest `q.regex`-matching path precisely once, with preprocessing
`≤ 4 |V| |Q| + |E_×| + |V| + 1`, per-path delay `≤ 2 · π.outputSize + 2`, and total enumeration
steps `≤ 4 |O| + 1`. -/
theorem theorem_rpq_all_shortest_multi_accept {V Q α : Type*} [Fintype V] [Fintype Q]
    [DecidableEq V] [DecidableEq Q]
    (G : GraphDB V α) (A : FinNFA Q α) (q : RPQ V α)
    (hacc : A.accepts = q.regex.matches') (hunamb : A.IsUnambiguous) :
    let s := alg4BfsState G A q
    let predsOf := fun x ↦ match s.visited x with | some e => e.preds | none => []
    let paths := alg4MultiPaths G A q
    s.steps + (Fintype.card V + (lBfsReachedList s).length) ≤
      4 * (Fintype.card V * Fintype.card Q) + (productGraph G A).edgeCount + Fintype.card V + 1 ∧
    paths.Nodup ∧
    (∀ π : LPathSeq V α, π ∈ paths ↔
      IsShortestMatchingPathSeq G.toLTS q.regex.matches' q.source π) ∧
    (∀ v' : V, v' ∈ rpqEval G.toLTS q ↔ ∃ π ∈ paths, π.target = v') ∧
    ∃ (bursts : List (LPathSeq V α × ℕ)),
      bursts.map Prod.fst = paths ∧
      (∀ b ∈ bursts, b.2 ≤ 2 * b.1.outputSize + 2) ∧
      (lEnumTrace (q.source, A.start) predsOf ((bursts.map Prod.snd).sum + 1)
        (lSmartEnumInit (alg4MultiTargets G A q))).2 = ⟨[], [], .halted⟩ ∧
      (bursts.map Prod.snd).sum + 1 ≤ 4 * LPathSeq.totalOutputSize paths + 1 := by
  obtain ⟨ht_nodup, _, ht_spec⟩ := alg4MultiTargets_spec G A q
  have hcore := alg4_enum_core G A q (alg4MultiTargets G A q) hacc hunamb ht_nodup ht_spec
  have hsteps := lBfsRun_steps_le (productGraph G A) (q.source, A.start)
  have hlen : (lBfsReachedList (lBfsRun (productGraph G A) (q.source, A.start))).length ≤
      Fintype.card V * Fintype.card Q := by
    have h1 := (lBfsRun_reachedList_nodup (productGraph G A) (q.source, A.start)).length_le_card
    simpa [Fintype.card_prod] using h1
  rw [Fintype.card_prod] at hsteps
  refine ⟨?_, hcore⟩
  change (lBfsRun (productGraph G A) (q.source, A.start)).steps +
    (Fintype.card V +
      (lBfsReachedList (lBfsRun (productGraph G A) (q.source, A.start))).length) ≤ _
  omega

/-- **Theorem 5** (`main.tex:458-461`, automaton-parameterized combined complexity): given an
unambiguous `FinNFA` `A` of size `|A| = |Q| + |δ|` recognizing `q.regex`, `All-shortest RPQ eval`
is solved with preprocessing `≤ 5 |A| (|V| + |E|) + 1`, output-linear delay
`≤ 2 · π.outputSize + 2` per emitted path, and total steps
`≤ 5 |A| (|V| + |E|) + 4 |O| + 2`. -/
theorem theorem_rpq_complexity_unambiguous {V Q α : Type*} [Fintype V] [Fintype Q] [Fintype α]
    [DecidableEq V] [DecidableEq Q]
    (G : GraphDB V α) (A : FinNFA Q α) (q : RPQ V α)
    (hacc : A.accepts = q.regex.matches') (hunamb : A.IsUnambiguous) :
    let s := alg4BfsState G A q
    let preSteps := s.steps + (Fintype.card V + (lBfsReachedList s).length)
    let paths := alg4MultiPaths G A q
    preSteps ≤ 5 * A.size * (Fintype.card V + G.edgeCount) + 1 ∧
    paths.Nodup ∧
    (∀ π : LPathSeq V α, π ∈ paths ↔
      IsShortestMatchingPathSeq G.toLTS q.regex.matches' q.source π) ∧
    ∃ (bursts : List (LPathSeq V α × ℕ)),
      bursts.map Prod.fst = paths ∧
      (∀ b ∈ bursts, b.2 ≤ 2 * b.1.outputSize + 2) ∧
      preSteps + ((bursts.map Prod.snd).sum + 1) ≤
        5 * A.size * (Fintype.card V + G.edgeCount) + 4 * LPathSeq.totalOutputSize paths + 2 := by
  obtain ⟨hpre, hnodup, hmem, _, bursts, hmap, hdel, _, htot⟩ :=
    theorem_rpq_all_shortest_multi_accept G A q hacc hunamb
  have hQpos : 1 ≤ Fintype.card Q := Fintype.card_pos_iff.mpr ⟨A.start⟩
  have hE : (productGraph G A).edgeCount ≤ G.edgeCount * A.transCount :=
    productGraph_edgeCount_le G A
  have hpre_bound :
      (alg4BfsState G A q).steps +
        (Fintype.card V + (lBfsReachedList (alg4BfsState G A q)).length) ≤
        5 * A.size * (Fintype.card V + G.edgeCount) + 1 := by
    rw [FinNFA.size_eq]
    have hV1 : Fintype.card V ≤ Fintype.card V * Fintype.card Q :=
      Nat.le_mul_of_pos_right _ hQpos
    nlinarith
  refine ⟨hpre_bound, hnodup, hmem, bursts, hmap, hdel, ?_⟩
  omega

/-- **Theorem 5** (`main.tex:458-461`, deterministic-automaton form, independent of `|α|`): given a
deterministic `FinNFA` `A` with `|Q|` states recognizing `q.regex`, `All-shortest RPQ eval` is
solved with preprocessing `≤ 5 |Q| (|V| + |E|) + 1`, output-linear delay `≤ 2 · π.outputSize + 2`,
and total steps `≤ 5 |Q| (|V| + |E|) + 4 |O| + 2`. -/
theorem theorem_rpq_complexity_deterministic {V Q α : Type*} [Fintype V] [Fintype Q]
    [DecidableEq V] [DecidableEq Q]
    (G : GraphDB V α) (A : FinNFA Q α) (q : RPQ V α)
    (hacc : A.accepts = q.regex.matches') (hdet : A.IsDeterministic) :
    let s := alg4BfsState G A q
    let preSteps := s.steps + (Fintype.card V + (lBfsReachedList s).length)
    let paths := alg4MultiPaths G A q
    preSteps ≤ 5 * Fintype.card Q * (Fintype.card V + G.edgeCount) + 1 ∧
    paths.Nodup ∧
    (∀ π : LPathSeq V α, π ∈ paths ↔
      IsShortestMatchingPathSeq G.toLTS q.regex.matches' q.source π) ∧
    ∃ (bursts : List (LPathSeq V α × ℕ)),
      bursts.map Prod.fst = paths ∧
      (∀ b ∈ bursts, b.2 ≤ 2 * b.1.outputSize + 2) ∧
      preSteps + ((bursts.map Prod.snd).sum + 1) ≤
        5 * Fintype.card Q * (Fintype.card V + G.edgeCount) +
          4 * LPathSeq.totalOutputSize paths + 2 := by
  obtain ⟨hpre, hnodup, hmem, _, bursts, hmap, hdel, _, htot⟩ :=
    theorem_rpq_all_shortest_multi_accept G A q hacc hdet.isUnambiguous
  have hQpos : 1 ≤ Fintype.card Q := Fintype.card_pos_iff.mpr ⟨A.start⟩
  have hE : (productGraph G A).edgeCount ≤ G.edgeCount * Fintype.card Q :=
    productGraph_edgeCount_le_of_deterministic G A hdet
  have hpre_bound :
      (alg4BfsState G A q).steps +
        (Fintype.card V + (lBfsReachedList (alg4BfsState G A q)).length) ≤
        5 * Fintype.card Q * (Fintype.card V + G.edgeCount) + 1 := by
    have hV1 : Fintype.card V ≤ Fintype.card V * Fintype.card Q :=
      Nat.le_mul_of_pos_right _ hQpos
    nlinarith
  refine ⟨hpre_bound, hnodup, hmem, bursts, hmap, hdel, ?_⟩
  omega

/-- **Theorem 5** (`main.tex:458-461`, arbitrary-regex data-complexity form): for ANY regular
expression `r : RegularExpression α`, there exists a query-dependent constant `C` (independent of
the graph database `G` and source vertex `v`) such that for every finite graph database `G` and
source `v`, `All-shortest RPQ eval` for `q = (v, r, ?x)` is solved with preprocessing
`≤ C · (|V| + |E|) + 1`, output-linear delay `≤ 2 · π.outputSize + 2`, and total steps
`≤ C · (|V| + |E|) + 4 |O| + 2`. -/
theorem theorem_rpq_complexity_any_regex {α : Type} (r : RegularExpression α) :
    ∃ (Q : Type) (_ : Fintype Q) (_ : DecidableEq Q) (A : FinNFA Q α),
      A.IsDeterministic ∧ A.accepts = r.matches' ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : GraphDB V α) (v : V),
        let q : RPQ V α := ⟨v, r⟩
        let s := alg4BfsState G A q
        let preSteps := s.steps + (Fintype.card V + (lBfsReachedList s).length)
        let paths := alg4MultiPaths G A q
        preSteps ≤ 5 * Fintype.card Q * (Fintype.card V + G.edgeCount) + 1 ∧
        paths.Nodup ∧
        (∀ π : LPathSeq V α, π ∈ paths ↔
          IsShortestMatchingPathSeq G.toLTS r.matches' v π) ∧
        ∃ (bursts : List (LPathSeq V α × ℕ)),
          bursts.map Prod.fst = paths ∧
          (∀ b ∈ bursts, b.2 ≤ 2 * b.1.outputSize + 2) ∧
          preSteps + ((bursts.map Prod.snd).sum + 1) ≤
            5 * Fintype.card Q * (Fintype.card V + G.edgeCount) +
              4 * LPathSeq.totalOutputSize paths + 2 := by
  obtain ⟨Q, hfin, hdec, A, hdet, _, hacc⟩ := FinNFA.exists_finDFA_of_regex r
  refine ⟨Q, hfin, hdec, A, hdet, hacc, ?_⟩
  intro V _ _ G v
  exact theorem_rpq_complexity_deterministic G A ⟨v, r⟩ hacc hdet

/-! ## 5. Algorithm 5 (`alg:count`, `main.tex:478-514`): Counting All-Shortest Paths -/

/-- Low-memory state produced by Algorithm 5 (`alg:count`): counting BFS on `G_×` starting at
`(q.source, A.start)`, storing only `(depth, numPaths)` without `prevList`. -/
def alg5State {V Q α : Type*} [Fintype V] [Fintype Q] [DecidableEq V] [DecidableEq Q]
    (G : GraphDB V α) (A : FinNFA Q α) (q : RPQ V α) : LCountBfsState (V × Q) α :=
  lCountBfsRun (productGraph G A) (q.source, A.start)

/-- Shortest matching path count returned by single-accepting-state Algorithm 5 (`alg:count`)
for vertex `v'` (`0` if `v' ∉ ⟦q⟧_G`). -/
def alg5SingleCount {V Q α : Type*} [Fintype V] [Fintype Q] [DecidableEq V] [DecidableEq Q]
    (G : GraphDB V α) (A : FinNFA Q α) (q : RPQ V α) (qF : Q) (v' : V) : ℕ :=
  match (alg5State G A q).visited (v', qF) with
  | some (_, cnt) => cnt
  | none => 0

/-- Correctness and complexity of Algorithm 5 (`alg:count`, `main.tex:478-516`) for a
single-accepting-state unambiguous `FinNFA` `A`: runs in `≤ 3 |V| |Q| + |E_×| + 1` steps,
returns a positive count iff `v' ∈ ⟦q⟧_G`, and computes the exact cardinality of shortest
`q.regex`-matching paths from `q.source` to every `v'`. -/
theorem alg5_correct {V Q α : Type*} [Fintype V] [Fintype Q] [DecidableEq V] [DecidableEq Q]
    (G : GraphDB V α) (A : FinNFA Q α) (q : RPQ V α) (qF : Q)
    (hacc : A.accepts = q.regex.matches') (hunamb : A.IsUnambiguous)
    (hsingle : A.HasSingleAccept qF) :
    (alg5State G A q).steps ≤
      3 * (Fintype.card V * Fintype.card Q) + (productGraph G A).edgeCount + 1 ∧
    (∀ v', 0 < alg5SingleCount G A q qF v' ↔ v' ∈ rpqEval G.toLTS q) ∧
    (∀ v', ∃ paths : List (LPathSeq V α),
      paths.Nodup ∧ paths.length = alg5SingleCount G A q qF v' ∧
      (∀ s, s ∈ paths ↔ ∃ p : LPath G.toLTS q.source v',
        IsShortestMatchingPath G.toLTS q.regex.matches' p ∧ p.toSeq = s)) := by
  obtain ⟨hsteps, hvis, hcnt_spec⟩ := lCountBfsRun_correct (productGraph G A) (q.source, A.start)
  have hpath_spec : ∀ v', ∃ paths : List (LPathSeq V α),
      paths.Nodup ∧ paths.length = alg5SingleCount G A q qF v' ∧
      (∀ s, s ∈ paths ↔ ∃ p : LPath G.toLTS q.source v',
        IsShortestMatchingPath G.toLTS q.regex.matches' p ∧ p.toSeq = s) := by
    intro v'
    unfold alg5SingleCount
    cases hv : (alg5State G A q).visited (v', qF) with
    | none =>
      refine ⟨[], List.nodup_nil, rfl, fun s ↦ ?_⟩
      simp only [List.not_mem_nil, false_iff, not_exists, not_and]
      intro p hsp _
      have hv'_in : v' ∈ rpqEval G.toLTS q :=
        mem_rpqEval_iff.mpr ⟨p, (isShortestMatchingPath_iff.mp hsp).1⟩
      have hreach := (reachable_product_iff_mem_rpqEval hacc hsingle v').mpr hv'_in
      have his := (hvis (v', qF)).mpr hreach
      change ((alg5State G A q).visited (v', qF)).isSome at his
      simp [hv] at his
    | some dc =>
      rcases dc with ⟨d, cnt⟩
      obtain ⟨hd, raw, hraw_nodup, hraw_len, hraw_mem⟩ := hcnt_spec (v', qF) d cnt hv
      have hdm := (hasShortestLDist_product_iff_matching hsingle q.source v' d).mp hd
      refine ⟨raw.map projectLPathSeq, ?_, by simp [hraw_len], fun s ↦ ?_⟩
      · rw [List.nodup_map_iff_inj_on hraw_nodup]
        intro sx₁ hsx₁ sx₂ hsx₂ hproj
        obtain ⟨p₁, _, rfl⟩ := (hraw_mem sx₁).mp hsx₁
        obtain ⟨p₂, _, rfl⟩ := (hraw_mem sx₂).mp hsx₂
        rw [← projectProductPath_toSeq, ← projectProductPath_toSeq] at hproj
        have hp_eq := LPath.toSeq_injective hproj
        have hsing := (FinNFA.hasSingleAccept_iff A qF).mp hsingle
        obtain ⟨_, hpeq⟩ := productPath_eq_of_project_eq hunamb ((hsing qF).mpr rfl)
          ((hsing qF).mpr rfl) p₁ p₂ hp_eq
        simpa using congrArg LPath.toSeq hpeq
      · rw [List.mem_map]
        constructor
        · rintro ⟨sx, hsx, rfl⟩
          obtain ⟨p, hsp, rfl⟩ := (hraw_mem sx).mp hsx
          have hplen : p.length = d :=
            hasShortestLDist_unique (hasShortestLDist_of_isShortestLPath hsp) hd
          refine ⟨projectProductPath p, ?_, projectProductPath_toSeq p⟩
          rw [isShortestMatchingPath_iff, ← hacc]
          refine ⟨?_, fun p' hp' ↦ ?_⟩
          · rw [FinNFA.mem_accepts_iff_exists_path]
            exact ⟨qF, ((FinNFA.hasSingleAccept_iff A qF).mp hsingle qF).mpr rfl,
              ⟨productPathRun p⟩⟩
          · simpa [hplen] using (hasShortestMatchingDist_iff.mp hdm).2 p' hp'
        · rintro ⟨p, hsp, rfl⟩
          obtain ⟨hpL, hpmin⟩ := isShortestMatchingPath_iff.mp hsp
          have hpA : p.label ∈ A.accepts := hacc ▸ hpL
          rw [FinNFA.mem_accepts_iff_exists_path] at hpA
          obtain ⟨qf, hqf, ⟨r⟩⟩ := hpA
          have hqf_eq : qf = qF := ((FinNFA.hasSingleAccept_iff A qF).mp hsingle qf).mp hqf
          subst hqf_eq
          have hlp_short : IsShortestLPath (productGraph G A).toLTS (liftProductPath p r) := by
            rw [isShortestLPath_iff]
            intro p'
            have hlen : (liftProductPath p r).length = p.length := by
              rw [← projectProductPath_length, project_liftProductPath]
            rw [hlen]
            have hp' : (projectProductPath p').label ∈ q.regex.matches' := by
              rw [← hacc, FinNFA.mem_accepts_iff_exists_path]
              exact ⟨qf, hqf, ⟨productPathRun p'⟩⟩
            simpa using hpmin (projectProductPath p') hp'
          refine ⟨(liftProductPath p r).toSeq,
            (hraw_mem _).mpr ⟨liftProductPath p r, hlp_short, rfl⟩, ?_⟩
          rw [← projectProductPath_toSeq, project_liftProductPath]
  refine ⟨?_, ?_, hpath_spec⟩
  · simpa [alg5State, Fintype.card_prod] using hsteps
  · intro v'
    obtain ⟨paths, _, hlen, hmem⟩ := hpath_spec v'
    rw [← hlen, List.length_pos_iff_exists_mem]
    constructor
    · rintro ⟨s, hs⟩
      obtain ⟨p, hsp, _⟩ := (hmem s).mp hs
      exact mem_rpqEval_iff.mpr ⟨p, (isShortestMatchingPath_iff.mp hsp).1⟩
    · intro hv'
      rw [mem_rpqEval_iff] at hv'
      have hex : ∃ n : ℕ, ∃ p : LPath G.toLTS q.source v',
          p.label ∈ q.regex.matches' ∧ p.length = n := by
        obtain ⟨p, hp⟩ := hv'
        exact ⟨p.length, p, hp, rfl⟩
      classical
      obtain ⟨p, hpL, hplen⟩ := Nat.find_spec hex
      have hsp : IsShortestMatchingPath G.toLTS q.regex.matches' p :=
        isShortestMatchingPath_iff.mpr ⟨hpL, fun p' hp' ↦ hplen ▸ Nat.find_min' hex ⟨p', hp', rfl⟩⟩
      exact ⟨p.toSeq, (hmem p.toSeq).mpr ⟨p, hsp, rfl⟩⟩

/-- Queue-ordered reached list of `LCountBfsState`. -/
def lCountBfsReachedList {V α : Type*} (s : LCountBfsState V α) : List V :=
  (List.range s.qTail).map s.qArr

/-- Multi-accepting-state Algorithm 5 count for vertex `v'`: sums `numPaths` over all minimum-depth
accepting pairs `(v', qf)` selected by `filterMinAccept` on the low-memory counting BFS state. -/
def alg5MultiCount {V Q α : Type*} [Fintype V] [Fintype Q] [DecidableEq V] [DecidableEq Q]
    (G : GraphDB V α) (A : FinNFA Q α) (q : RPQ V α) (v' : V) : ℕ :=
  let s := alg5State G A q
  let depthOf := fun x ↦ match s.visited x with | some (d, _) => d | none => 0
  let minTargets := (filterMinAccept A.isAccept depthOf (lCountBfsReachedList s)).1
  ((minTargets.filter fun x ↦ x.1 == v').map fun x ↦
    match s.visited x with | some (_, cnt) => cnt | none => 0).sum

/-- Multi-accepting-state correctness of Algorithm 5 (`alg:count` + `bestDist`): for ANY
unambiguous `FinNFA` `A`, `alg5MultiCount G A q v'` equals the exact number of distinct shortest
`q.regex`-matching paths from `q.source` to `v'`. -/
theorem alg5_multi_accept_correct {V Q α : Type*} [Fintype V] [Fintype Q]
    [DecidableEq V] [DecidableEq Q]
    (G : GraphDB V α) (A : FinNFA Q α) (q : RPQ V α)
    (hacc : A.accepts = q.regex.matches') (hunamb : A.IsUnambiguous) :
    (alg5State G A q).steps ≤
      3 * (Fintype.card V * Fintype.card Q) + (productGraph G A).edgeCount + 1 ∧
    (∀ v', ∃ paths : List (LPathSeq V α),
      paths.Nodup ∧ paths.length = alg5MultiCount G A q v' ∧
      (∀ s, s ∈ paths ↔ ∃ p : LPath G.toLTS q.source v',
        IsShortestMatchingPath G.toLTS q.regex.matches' p ∧ p.toSeq = s)) := by
  obtain ⟨hsteps, hqArr, hqTail, hvis_eq⟩ :=
    lCountBfsRun_eq_proj (productGraph G A) (q.source, A.start)
  have hreach_eq : lCountBfsReachedList (alg5State G A q) =
      lBfsReachedList (alg4BfsState G A q) := by
    rw [lCountBfsReachedList, lBfsReachedList_eq_map]
    simp [alg5State, alg4BfsState, hqArr, hqTail]
  have hdepth_eq :
      (fun x ↦ match (alg5State G A q).visited x with | some (d, _) => d | none => 0) =
      (fun x ↦ match (alg4BfsState G A q).visited x with | some e => e.depth | none => 0) := by
    funext x
    change (match (lCountBfsRun (productGraph G A) (q.source, A.start)).visited x with
      | some (d, _) => d | none => 0) =
      (match (lBfsRun (productGraph G A) (q.source, A.start)).visited x with
        | some e => e.depth | none => 0)
    rw [hvis_eq x]
    cases (lBfsRun (productGraph G A) (q.source, A.start)).visited x <;> rfl
  have htargets_eq :
      (filterMinAccept A.isAccept
        (fun x ↦ match (alg5State G A q).visited x with | some (d, _) => d | none => 0)
        (lCountBfsReachedList (alg5State G A q))).1 = alg4MultiTargets G A q := by
    rw [hreach_eq, hdepth_eq]
    rfl
  refine ⟨by simpa [alg5State, Fintype.card_prod] using hsteps, fun v' ↦ ?_⟩
  obtain ⟨ht_nodup, ht_vis, ht_spec⟩ := alg4MultiTargets_spec G A q
  let s4 := lBfsRun (productGraph G A) (q.source, A.start)
  let distOf : V × Q → ℕ := fun x ↦ match s4.visited x with | some e => e.depth | none => 0
  let predsOf : V × Q → List (α × (V × Q)) :=
    fun x ↦ match s4.visited x with | some e => e.preds | none => []
  let vTargets := (alg4MultiTargets G A q).filter fun x ↦ x.1 == v'
  have hdag : IsShortestLPathDag (productGraph G A).toLTS (q.source, A.start)
      (fun u ↦ (s4.visited u).isSome = true) distOf predsOf := by
    convert isShortestLPathDag_lBfsRun (productGraph G A) (q.source, A.start) using 1
    · funext u; dsimp only [distOf, s4]
      cases (lBfsRun (productGraph G A) (q.source, A.start)).visited u <;> rfl
    · funext u; dsimp only [predsOf, s4]
      cases (lBfsRun (productGraph G A) (q.source, A.start)).visited u <;> rfl
  have hreach_all : ∀ u, LReachable (productGraph G A).toLTS (q.source, A.start) u →
      (s4.visited u).isSome = true :=
    fun u hu ↦ (lBfsRun_visited_iff_reachable (productGraph G A) (q.source, A.start) u).mpr hu
  let raw := vTargets.flatMap fun t ↦ lDagPathsAux predsOf (q.source, A.start) (distOf t) t []
  have hraw_mem : ∀ sx, sx ∈ raw ↔
      ∃ t ∈ vTargets, ∃ p : LPath (productGraph G A).toLTS (q.source, A.start) t,
        IsShortestLPath (productGraph G A).toLTS p ∧ p.toSeq = sx := by
    intro sx
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨t, ht, hsx⟩
      have ht_m : t ∈ alg4MultiTargets G A q := (List.mem_filter.mp ht).1
      have hsp := lDagPathsAux_spec hdag hreach_all (distOf t) t [] (ht_vis t ht_m) rfl
      obtain ⟨p, hp_short, hp_seq⟩ := (hsp.2 sx).mp hsx
      refine ⟨t, ht, p, hp_short, ?_⟩
      exact LPathSeq.ext (by simp [← hp_seq]) (by simpa using congrArg LPathSeq.steps hp_seq)
    · rintro ⟨t, ht, p, hp_short, rfl⟩
      have ht_m : t ∈ alg4MultiTargets G A q := (List.mem_filter.mp ht).1
      have hsp := lDagPathsAux_spec hdag hreach_all (distOf t) t [] (ht_vis t ht_m) rfl
      refine ⟨t, ht, (hsp.2 p.toSeq).mpr ⟨p, hp_short, LPathSeq.ext (by simp) (by simp)⟩⟩
  have hraw_nodup : raw.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun t ht ↦ (lDagPathsAux_spec hdag hreach_all (distOf t) t []
      (ht_vis t (List.mem_filter.mp ht).1) rfl).1, ?_⟩
    refine (ht_nodup.filter _).imp_of_mem fun {t₁ t₂} ht₁ ht₂ hne sx hsx₁ hsx₂ ↦ ?_
    obtain ⟨p₁, _, hp₁⟩ := ((lDagPathsAux_spec hdag hreach_all (distOf t₁) t₁ []
      (ht_vis t₁ (List.mem_filter.mp ht₁).1) rfl).2 sx).mp hsx₁
    obtain ⟨p₂, _, hp₂⟩ := ((lDagPathsAux_spec hdag hreach_all (distOf t₂) t₂ []
      (ht_vis t₂ (List.mem_filter.mp ht₂).1) rfl).2 sx).mp hsx₂
    have h1 : p₁.toSeq = sx :=
      LPathSeq.ext (by simp [← hp₁]) (by simpa using congrArg LPathSeq.steps hp₁)
    have h2 : p₂.toSeq = sx :=
      LPathSeq.ext (by simp [← hp₂]) (by simpa using congrArg LPathSeq.steps hp₂)
    have htgt := congrArg LPathSeq.target (h1.trans h2.symm)
    rw [LPath.toSeq_target, LPath.toSeq_target] at htgt
    exact hne htgt
  refine ⟨raw.map projectLPathSeq, ?_, ?_, ?_⟩
  · rw [List.nodup_map_iff_inj_on hraw_nodup]
    intro sx₁ hsx₁ sx₂ hsx₂ hproj
    obtain ⟨⟨v₁, q₁⟩, ht₁, p₁, _, rfl⟩ := (hraw_mem sx₁).mp hsx₁
    obtain ⟨⟨v₂, q₂⟩, ht₂, p₂, _, rfl⟩ := (hraw_mem sx₂).mp hsx₂
    obtain ⟨hq₁, _⟩ := (ht_spec v₁ q₁).mp (List.mem_filter.mp ht₁).1
    obtain ⟨hq₂, _⟩ := (ht_spec v₂ q₂).mp (List.mem_filter.mp ht₂).1
    rw [← projectProductPath_toSeq, ← projectProductPath_toSeq] at hproj
    have hv : v₁ = v₂ := by
      have htgt := congrArg LPathSeq.target hproj
      rw [LPath.toSeq_target, LPath.toSeq_target] at htgt
      exact htgt
    subst hv
    obtain ⟨hq_eq, hpeq⟩ := productPath_eq_of_project_eq hunamb hq₁ hq₂ p₁ p₂
      (LPath.toSeq_injective hproj)
    subst hq_eq
    simpa using congrArg LPath.toSeq hpeq
  · unfold alg5MultiCount
    dsimp only
    rw [htargets_eq]
    change (raw.map projectLPathSeq).length = _
    rw [List.length_map]
    simp only [raw, List.length_flatMap]
    congr 1
    refine List.map_congr_left fun t ht ↦ ?_
    have ht_m : t ∈ alg4MultiTargets G A q := (List.mem_filter.mp ht).1
    obtain ⟨et, het⟩ := Option.isSome_iff_exists.mp (ht_vis t ht_m)
    change (lBfsRun (productGraph G A) (q.source, A.start)).visited t = some et at het
    have hlen := lBfsRun_numPaths_eq_length (productGraph G A) (q.source, A.start)
      et.depth t et [] het rfl
    have hct : (alg5State G A q).visited t = some (et.depth, et.numPaths) := by
      change (lCountBfsRun (productGraph G A) (q.source, A.start)).visited t = _
      rw [hvis_eq t, het]
      rfl
    have hdt : distOf t = et.depth := by simp [distOf, s4, het]
    rw [hdt, hct]
    dsimp only
    convert hlen.symm using 2
    congr 1
    funext u; dsimp only [predsOf, s4]
    cases (lBfsRun (productGraph G A) (q.source, A.start)).visited u <;> rfl
  · intro s
    rw [List.mem_map]
    constructor
    · rintro ⟨sx, hsx, rfl⟩
      obtain ⟨⟨u, qf⟩, ht, p, hsp, rfl⟩ := (hraw_mem sx).mp hsx
      have hu : u = v' := by simpa using (List.mem_filter.mp ht).2
      subst hu
      obtain ⟨hqf_acc, d, hdm, hd_prod⟩ := (ht_spec u qf).mp (List.mem_filter.mp ht).1
      have hplen : p.length = d :=
        hasShortestLDist_unique (hasShortestLDist_of_isShortestLPath hsp) hd_prod
      refine ⟨projectProductPath p, ?_, projectProductPath_toSeq p⟩
      rw [isShortestMatchingPath_iff, ← hacc]
      refine ⟨?_, fun p' hp' ↦ ?_⟩
      · rw [FinNFA.mem_accepts_iff_exists_path]
        exact ⟨qf, hqf_acc, ⟨productPathRun p⟩⟩
      · simpa [hplen] using (hasShortestMatchingDist_iff.mp hdm).2 p' hp'
    · rintro ⟨p, hsp, rfl⟩
      obtain ⟨hpL, hpmin⟩ := isShortestMatchingPath_iff.mp hsp
      have hdm : HasShortestMatchingDist G.toLTS A.accepts q.source v' p.length :=
        hasShortestMatchingDist_iff.mpr ⟨⟨p, hacc ▸ hpL, rfl⟩, fun p' hp' ↦ hpmin p' (hacc ▸ hp')⟩
      have hpA : p.label ∈ A.accepts := hacc ▸ hpL
      rw [FinNFA.mem_accepts_iff_exists_path] at hpA
      obtain ⟨qf, hqf_acc, ⟨r⟩⟩ := hpA
      have hd_prod : HasShortestLDist (productGraph G A).toLTS (q.source, A.start) (v', qf)
          p.length := by
        rw [hasShortestLDist_iff]
        refine ⟨⟨liftProductPath p r, by rw [← projectProductPath_length, project_liftProductPath]⟩,
          fun p' ↦ ?_⟩
        have hp' : (projectProductPath p').label ∈ q.regex.matches' := by
          rw [← hacc, FinNFA.mem_accepts_iff_exists_path]
          exact ⟨qf, hqf_acc, ⟨productPathRun p'⟩⟩
        simpa using hpmin (projectProductPath p') hp'
      have ht_m : (v', qf) ∈ alg4MultiTargets G A q :=
        (ht_spec v' qf).mpr ⟨hqf_acc, p.length, hdm, hd_prod⟩
      have ht : (v', qf) ∈ vTargets := List.mem_filter.mpr ⟨ht_m, by simp⟩
      have hlp_short : IsShortestLPath (productGraph G A).toLTS (liftProductPath p r) := by
        rw [isShortestLPath_iff]
        intro p'
        have hlen : (liftProductPath p r).length = p.length := by
          rw [← projectProductPath_length, project_liftProductPath]
        rw [hlen]
        exact hd_prod.le_length p'
      refine ⟨(liftProductPath p r).toSeq,
        (hraw_mem _).mpr ⟨(v', qf), ht, liftProductPath p r, hlp_short, rfl⟩, ?_⟩
      rw [← projectProductPath_toSeq, project_liftProductPath]

end Papers.arxiv_2204_11137

end
