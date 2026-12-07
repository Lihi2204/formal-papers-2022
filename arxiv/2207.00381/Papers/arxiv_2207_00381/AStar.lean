module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nils Werner, Tim Zeitz, "Combining
   Predicted and Live Traffic with Time-Dependent A* Potentials", arXiv:2207.00381,
   https://arxiv.org/abs/2207.00381, DOI: https://doi.org/10.4230/LIPIcs.ESA.2022.89. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.BigOperators
public import Papers.arxiv_2207_00381.Potentials
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Time-Dependent A* Search: Correctness, Termination, and Sharpness Counterexamples

This module formalizes the time-dependent A* search transition system and all correctness
arguments from Section 2.2, Section 3, and Appendix B (`sec:appendix:correctness`) of Werner
and Zeitz (`arXiv:2207.00381`):

* `AStarState`, `relaxDist`, `AStarStep` (with vertex reopening allowed for infeasible
  potentials), `AStarTraceFrom`, and `AStarInv`.
* `astarStep_bisim_modifiedDijkstra`: exact step-by-step bisimulation between time-dependent
  A* on `(G, w, π)` and Dijkstra's algorithm on the modified arrival-time weights $\hat{w}'$.
* `astar_target_exact_of_lowerBound` and `astar_target_exact_of_isLowerBoundFrom`: exactness
  at target settlement under localized lower bounds (even without feasibility).
* `astar_feasible_optimal_and_nodup`, `astar_feasible_pop_count_le_card`, and
  `astar_interval_feasible_optimal_and_nodup`: optimal settlement, zero reopening, and the
  polynomial $\le |V|$ extraction bound under localized or query-window Strong FIFO +
  feasibility.
* `astar_terminates_finite`: strict lexicographic decrease (`astarMeasure`) proving finite-graph
  termination for any non-negative time-dependent potential.
* `counterexample_travelTime_threshold_unsound` and
  `counterexample_strict_gt_feasibility_unsound`: concrete counterexamples documenting the
  travel-time vs. arrival-time threshold and strict `>` typos in
  `main.tex:342,345,350,953-955`.
-/

public section

open TauCeti

namespace Papers.arxiv_2207_00381

universe u

/-! ### Formal Time-Dependent A* Search Transition System -/

/-- State of time-dependent A* search: tentative arrival times `dist` ($\mathtt{D}[\cdot]$)
and open priority queue `queue`. -/
@[ext]
structure AStarState (V : Type u) where
  /-- Tentative arrival times $\mathtt{D}[u] \in \mathbb{Z} \cup \{\infty\}$. -/
  dist : V → WithTop ℤ
  /-- Vertices currently in the priority queue. -/
  queue : Set V

/-- Initial A* state for query `(s, tdep)`: `D[s] = tdep`, `D[v] = ⊤` for `v ≠ s`,
`queue = {s}` (`main.tex:268`). -/
noncomputable def AStarState.init {V : Type u} (s : V) (tdep : ℤ) : AStarState V where
  dist v := by
    classical
    exact if v = s then (tdep : WithTop ℤ) else ⊤
  queue := {s}

@[simp]
theorem AStarState.init_dist_self {V : Type u} (s : V) (tdep : ℤ) :
    (AStarState.init s tdep).dist s = (tdep : WithTop ℤ) := by
  classical
  simp [AStarState.init]

/-- Non-source vertices start at tentative arrival time `⊤`. -/
theorem AStarState.init_dist_ne {V : Type u} {s v : V} (tdep : ℤ) (h : v ≠ s) :
    (AStarState.init s tdep).dist v = ⊤ := by
  classical
  simp [AStarState.init, h]

@[simp]
theorem AStarState.init_queue {V : Type u} (s : V) (tdep : ℤ) :
    (AStarState.init s tdep).queue = {s} := by
  rfl

/-- Relax all outgoing edges from vertex `u` with tentative arrival time `du` (`main.tex:270`). -/
noncomputable def relaxDist {V : Type u} (G : Digraph V) (w : TDWeight G)
    (u : V) (du : ℤ) (dist : V → WithTop ℤ) (v : V) : WithTop ℤ := by
  classical
  exact if h : G.Adj u v then min (dist v) (arrivalEdge w h du : WithTop ℤ) else dist v

/-- Relaxation never increases any tentative arrival time. -/
theorem relaxDist_le {V : Type u} (G : Digraph V) (w : TDWeight G)
    (u : V) (du : ℤ) (dist : V → WithTop ℤ) (v : V) :
    relaxDist G w u du dist v ≤ dist v := by
  classical
  unfold relaxDist
  split_ifs with h
  · exact min_le_left _ _
  · exact le_rfl

/-- Relaxing an outgoing edge `u → v` ensures `dist'[v] ≤ arrivalEdge w h du`. -/
theorem relaxDist_le_edge {V : Type u} {G : Digraph V} (w : TDWeight G)
    {u v : V} (h : G.Adj u v) (du : ℤ) (dist : V → WithTop ℤ) :
    relaxDist G w u du dist v ≤ (arrivalEdge w h du : WithTop ℤ) := by
  classical
  unfold relaxDist
  simp [h]

/-- Relaxing from `u` leaves `dist u` unchanged whenever `dist u = ↑du` (even if `u → u` is a
self-loop, since `w ≥ 0`). -/
theorem relaxDist_self_eq {V : Type u} (G : Digraph V) (w : TDWeight G)
    (u : V) (du : ℤ) (dist : V → WithTop ℤ) (hdu : dist u = (du : WithTop ℤ)) :
    relaxDist G w u du dist u = (du : WithTop ℤ) := by
  classical
  unfold relaxDist
  split_ifs with h
  · rw [hdu]
    exact min_eq_left (WithTop.coe_le_coe.2 (le_arrivalEdge w h du))
  · exact hdu

/-- Evaluation lemma for `relaxDist` on an existing edge `u → v`. -/
theorem relaxDist_eq_of_adj {V : Type u} {G : Digraph V} (w : TDWeight G)
    {u v : V} (h : G.Adj u v) (du : ℤ) (dist : V → WithTop ℤ) :
    relaxDist G w u du dist v = min (dist v) (arrivalEdge w h du : WithTop ℤ) := by
  classical
  unfold relaxDist
  simp [h]

/-- Evaluation lemma for `relaxDist` on a non-adjacent pair `(u, v)`. -/
theorem relaxDist_eq_of_not_adj {V : Type u} {G : Digraph V} (w : TDWeight G)
    {u v : V} (h : ¬ G.Adj u v) (du : ℤ) (dist : V → WithTop ℤ) :
    relaxDist G w u du dist v = dist v := by
  classical
  unfold relaxDist
  simp [h]

/-- A single step of time-dependent A* (with reopening allowed for infeasible potentials,
`main.tex:269-271, 353`): extract `u ∈ st.queue` minimizing `potentialKey π · (st.dist ·)`,
relax all outgoing edges of `u`, and insert any improved vertex into the priority queue. -/
structure AStarStep {V : Type u} (G : Digraph V) (w : TDWeight G) (π : TDPotential V)
    (st : AStarState V) (u : V) (st' : AStarState V) : Prop where
  /-- The extracted vertex belongs to the priority queue. -/
  mem_queue : u ∈ st.queue
  /-- `u` minimizes the A* queue key $\hat{\pi}_t(v, \mathtt{D}[v])$ among all queued vertices. -/
  min_key : ∀ v ∈ st.queue, potentialKey π u (st.dist u) ≤ potentialKey π v (st.dist v)
  /-- `u` has a finite tentative arrival time `du`, and `st'.dist` relaxes outgoing edges of `u`. -/
  relax_spec : ∃ du : ℤ, st.dist u = (du : WithTop ℤ) ∧ st'.dist = relaxDist G w u du st.dist
  /-- Queue removes `u` and inserts/reopens all vertices whose tentative distance strictly
  improved. -/
  queue_eq : st'.queue = (st.queue \ {u}) ∪ {v : V | st'.dist v < st.dist v}

/-- Multi-step execution trace of time-dependent A* starting from `AStarState.init s tdep`,
recording the chronological list of extracted vertices. -/
inductive AStarTraceFrom {V : Type u} (G : Digraph V) (w : TDWeight G) (π : TDPotential V)
    (s : V) (tdep : ℤ) : List V → AStarState V → Prop
  | init : AStarTraceFrom G w π s tdep [] (AStarState.init s tdep)
  | snoc {popped : List V} {st₁ st₂ : AStarState V} {u : V} :
      AStarTraceFrom G w π s tdep popped st₁ →
      AStarStep G w π st₁ u st₂ →
      AStarTraceFrom G w π s tdep (popped ++ [u]) st₂

/-- Exact step-by-step bisimulation between time-dependent A* on `(G, w, π)` and Dijkstra's
algorithm on modified arrival-time weights $\hat{w}'$ (`main.tex:883-890`): under Strong FIFO,
the shifted tentative distances `D'[v] = potentialKey π v (st.dist v)` update by relaxing
`modifiedArrivalEdge w π` with the exact same minimum-key extraction and queue transitions. -/
theorem astarStep_bisim_modifiedDijkstra {V : Type u} {G : Digraph V} {w : TDWeight G}
    {π : TDPotential V} (hπ : IsStrongFIFO π) {st st' : AStarState V} {u : V}
    (hstep : AStarStep G w π st u st') :
    let D := fun v ↦ potentialKey π v (st.dist v)
    let D' := fun v ↦ potentialKey π v (st'.dist v)
    ∃ du : ℤ, st.dist u = (du : WithTop ℤ) ∧
    (∀ v ∈ st.queue, D u ≤ D v) ∧
    (∀ v : V, D' v =
      (by
        classical
        exact if h : G.Adj u v then
          min (D v) (modifiedArrivalEdge w π h (potentialArrival π u du) : WithTop ℤ)
        else D v)) ∧
    st'.queue = (st.queue \ {u}) ∪ {v : V | D' v < D v} := by
  classical
  obtain ⟨du, hdu, hdist⟩ := hstep.relax_spec
  have hmono : ∀ v : V, StrictMono (potentialKey π v) := by
    intro v x y hxy
    cases x with
    | top => exact absurd hxy (not_lt_of_ge (le_top : y ≤ ⊤))
    | coe a =>
      cases y with
      | top =>
        rw [potentialKey_coe, potentialKey_top]
        exact WithTop.coe_lt_top (potentialArrival π v a)
      | coe b =>
        simp only [potentialKey_coe, WithTop.coe_lt_coe]
        exact isStrongFIFO_iff_strictMono.1 hπ v (WithTop.coe_lt_coe.1 hxy)
  refine ⟨du, hdu, hstep.min_key, ?_, ?_⟩
  · intro v
    dsimp only
    rw [hdist]
    unfold relaxDist
    split_ifs with h
    · rw [modifiedArrivalEdge_apply w hπ h du]
      cases hv : st.dist v with
      | top => simp
      | coe dv =>
        simp only [← WithTop.coe_min, potentialKey_coe, WithTop.coe_eq_coe]
        exact (isStrongFIFO_iff_strictMono.1 hπ v).monotone.map_min
    · rfl
  · rw [hstep.queue_eq]
    congr 1
    ext v
    exact ((hmono v).lt_iff_lt).symm

/-! ### Core A* Invariant -/

/-- Core A* loop invariant maintained from `AStarState.init s tdep`. -/
structure AStarInv {V : Type u} (G : Digraph V) (w : TDWeight G) (s : V) (tdep : ℤ)
    (st : AStarState V) : Prop where
  /-- Source distance equals `tdep`. -/
  dist_source : st.dist s = (tdep : WithTop ℤ)
  /-- Every tentative arrival time upper-bounds the true earliest arrival time. -/
  arrival_le : ∀ v : V, tdArrival G w s v tdep ≤ st.dist v
  /-- Every queued vertex has a finite tentative arrival time. -/
  queue_finite : ∀ v ∈ st.queue, st.dist v ≠ ⊤
  /-- Every finite vertex outside the queue has all outgoing edges relaxed. -/
  relaxed : ∀ ⦃a b : V⦄ (h : G.Adj a b) (da : ℤ),
    st.dist a = (da : WithTop ℤ) → a ∉ st.queue → st.dist b ≤ (arrivalEdge w h da : WithTop ℤ)

/-- `AStarState.init s tdep` satisfies `AStarInv`. -/
theorem astarInv_init {V : Type u} (G : Digraph V) (w : TDWeight G) (s : V) (tdep : ℤ) :
    AStarInv G w s tdep (AStarState.init s tdep) where
  dist_source := AStarState.init_dist_self s tdep
  arrival_le v := by
    classical
    by_cases hvs : v = s
    · subst hvs; simp
    · rw [AStarState.init_dist_ne tdep hvs]; exact le_top
  queue_finite v hv := by
    rw [AStarState.init_queue, Set.mem_singleton_iff] at hv
    subst hv
    simp
  relaxed a _ _ da hda ha := by
    rw [AStarState.init_queue, Set.mem_singleton_iff] at ha
    rw [AStarState.init_dist_ne tdep ha] at hda
    exact absurd hda WithTop.top_ne_coe

/-- `AStarInv` is preserved by every `AStarStep` in a FIFO digraph. -/
theorem astarInv_step {V : Type u} {G : Digraph V} {w : TDWeight G} (hw : IsFIFO G w)
    {π : TDPotential V} {s u : V} {tdep : ℤ} {st st' : AStarState V}
    (hinv : AStarInv G w s tdep st) (hstep : AStarStep G w π st u st') :
    AStarInv G w s tdep st' := by
  obtain ⟨du, hdu, hdist⟩ := hstep.relax_spec
  have harr_le : ∀ v : V, tdArrival G w s v tdep ≤ st'.dist v := by
    intro v
    rw [hdist]
    classical
    unfold relaxDist
    split_ifs with h
    · refine le_min (hinv.arrival_le v) ?_
      have hu_le : tdArrival G w s u tdep ≤ (du : WithTop ℤ) := by
        rw [← hdu]; exact hinv.arrival_le u
      cases hu_eq : tdArrival G w s u tdep with
      | top =>
        rw [hu_eq] at hu_le
        exact absurd (top_unique hu_le) WithTop.coe_ne_top
      | coe au =>
        rw [hu_eq, WithTop.coe_le_coe] at hu_le
        obtain ⟨p, hp⟩ := exists_walk_tdArrival_eq hu_eq
        calc tdArrival G w s v tdep
            ≤ (arrivalTime w (ArrowWalk.cons p ⟨h⟩) tdep : WithTop ℤ) :=
              tdArrival_le_arrivalTime w _ tdep
          _ = (arrivalEdge w h au : WithTop ℤ) := by rw [arrivalTime_cons, hp]
          _ ≤ (arrivalEdge w h du : WithTop ℤ) :=
              WithTop.coe_le_coe.2 (arrivalEdge_mono hw h hu_le)
    · exact hinv.arrival_le v
  refine ⟨?_, harr_le, ?_, ?_⟩
  · apply le_antisymm
    · rw [hdist, ← hinv.dist_source]
      exact relaxDist_le G w u du st.dist s
    · simpa using harr_le s
  · intro v hv
    rw [hstep.queue_eq] at hv
    rcases hv with ⟨hvq, _⟩ | hlt
    · intro htop
      have hle : st'.dist v ≤ st.dist v := hdist ▸ relaxDist_le G w u du st.dist v
      rw [htop] at hle
      exact hinv.queue_finite v hvq (top_unique hle)
    · exact ne_of_lt (lt_of_lt_of_le hlt le_top)
  · intro a b h da hda ha
    by_cases hau : a = u
    · subst hau
      have hda_eq : da = du := by
        have hself : st'.dist a = (du : WithTop ℤ) := by
          rw [hdist]
          exact relaxDist_self_eq G w a du st.dist hdu
        rw [hself, WithTop.coe_eq_coe] at hda
        exact hda.symm
      subst hda_eq
      rw [hdist]
      exact relaxDist_le_edge w h da st.dist
    · have ha_not_lt : ¬ (st'.dist a < st.dist a) := fun hlt ↦
        ha (hstep.queue_eq ▸ Or.inr hlt)
      have ha_le : st'.dist a ≤ st.dist a := hdist ▸ relaxDist_le G w u du st.dist a
      have ha_eq : st'.dist a = st.dist a := le_antisymm ha_le (le_of_not_gt ha_not_lt)
      have ha_not_q : a ∉ st.queue := fun hq ↦ ha (hstep.queue_eq ▸ Or.inl ⟨hq, hau⟩)
      have hprev := hinv.relaxed h da (ha_eq ▸ hda) ha_not_q
      exact le_trans (hdist ▸ relaxDist_le G w u du st.dist b) hprev

/-- `AStarInv` holds at the end of every `AStarTraceFrom`. -/
theorem astarInv_trace {V : Type u} {G : Digraph V} {w : TDWeight G} (hw : IsFIFO G w)
    {π : TDPotential V} {s : V} {tdep : ℤ} {popped : List V} {st : AStarState V}
    (htr : AStarTraceFrom G w π s tdep popped st) :
    AStarInv G w s tdep st := by
  induction htr with
  | init => exact astarInv_init G w s tdep
  | snoc _ hstep ih => exact astarInv_step hw ih hstep

/-- Key frontier lemma: if `st` satisfies `AStarInv`, `p` is a prefix-optimal walk from `s` to `x`,
and `st.dist x > arrivalTime w p tdep`, then some prefix `p₁` of `p` ends at a queued vertex
`v ∈ st.queue` with `st.dist v = arrivalTime w p₁ tdep`. -/
theorem exists_optimal_queued_prefix {V : Type u} {G : Digraph V} {w : TDWeight G}
    {s x : V} {tdep : ℤ} {st : AStarState V} (hinv : AStarInv G w s tdep st)
    (p : ArrowWalk G.AdjHom s x) (hp : IsPrefixOptimal w tdep p)
    (hsub : (arrivalTime w p tdep : WithTop ℤ) < st.dist x) :
    ∃ (v : V) (p₁ : ArrowWalk G.AdjHom s v) (p₂ : ArrowWalk G.AdjHom v x),
      ArrowWalk.comp p₁ p₂ = p ∧ v ∈ st.queue ∧
      st.dist v = (arrivalTime w p₁ tdep : WithTop ℤ) := by
  induction p with
  | nil =>
    exfalso
    have h1 : st.dist s = (tdep : WithTop ℤ) := hinv.dist_source
    change (arrivalTime w (ArrowWalk.nil (Q := G.AdjHom) s) tdep : WithTop ℤ) < st.dist s at hsub
    rw [arrivalTime_nil, h1] at hsub
    exact lt_irrefl _ hsub
  | @cons a b p' e ih =>
    have hp' : IsPrefixOptimal w tdep p' := hp.of_cons
    by_cases ha : st.dist a = (arrivalTime w p' tdep : WithTop ℤ)
    · have haq : a ∈ st.queue := by
        by_contra hanq
        have hrel := hinv.relaxed e.down (arrivalTime w p' tdep) ha hanq
        change (arrivalTime w (ArrowWalk.cons p' e) tdep : WithTop ℤ) < st.dist b at hsub
        rw [arrivalTime_cons] at hsub
        exact not_lt_of_ge hrel hsub
      exact ⟨a, p', ArrowWalk.cons (ArrowWalk.nil (Q := G.AdjHom) a) e, rfl, haq, ha⟩
    · have halt : (arrivalTime w p' tdep : WithTop ℤ) < st.dist a := by
        have hle : (arrivalTime w p' tdep : WithTop ℤ) ≤ st.dist a := by
          rw [← hp'.arrivalTime_eq]; exact hinv.arrival_le a
        exact lt_of_le_of_ne hle (Ne.symm ha)
      obtain ⟨v, p₁, p₂, heq, hvq, hvd⟩ := ih hp' halt
      refine ⟨v, p₁, ArrowWalk.cons p₂ e, ?_, hvq, hvd⟩
      change ArrowWalk.cons (ArrowWalk.comp p₁ p₂) e = ArrowWalk.cons p' e
      rw [heq]

/-! ### Exactness under Localized Lower Bound (`main.tex:350-352, 931-948, 955-958`) -/

/-- **Theorem (A* Exactness under Localized Lower Bound, `main.tex:350-352, 931-948, 955-958`)**:
In a FIFO digraph, if `p` is a prefix-optimal shortest walk from `s` to `t` and the potential `π`
satisfies the lower-bound property along `p`, then whenever A* extracts the target `t`, its
tentative arrival time equals the exact shortest arrival time `tdArrival G w s t tdep`. -/
theorem astar_target_exact_of_lowerBound {V : Type u} {G : Digraph V} {w : TDWeight G}
    (hw : IsFIFO G w) {π : TDPotential V} {s t : V} {tdep : ℤ} {popped : List V}
    {st st' : AStarState V}
    (htr : AStarTraceFrom G w π s tdep popped st)
    (hstep : AStarStep G w π st t st')
    (p : ArrowWalk G.AdjHom s t) (hp : IsPrefixOptimal w tdep p)
    (hlb : IsLowerBoundAlongWalk G w π t tdep p) :
    st.dist t = tdArrival G w s t tdep := by
  have hinv := astarInv_trace hw htr
  obtain ⟨dt, hdt, _⟩ := hstep.relax_spec
  apply le_antisymm _ (hinv.arrival_le t)
  by_contra hnotle
  have hsub : (arrivalTime w p tdep : WithTop ℤ) < st.dist t := by
    rw [← hp.arrivalTime_eq]
    exact lt_of_not_ge hnotle
  obtain ⟨v, p₁, p₂, heq, hvq, hvd⟩ := exists_optimal_queued_prefix hinv p hp hsub
  have hlb_v : IsLowerBoundAt G w π t v (arrivalTime w p₁ tdep) :=
    (heq ▸ hlb).of_comp_left.at_end
  have hkey_le : potentialKey π t (st.dist t) ≤ potentialKey π v (st.dist v) :=
    hstep.min_key v hvq
  rw [hdt, hvd, potentialKey_coe, potentialKey_coe, WithTop.coe_le_coe] at hkey_le
  have hdist_le : (π v (arrivalTime w p₁ tdep) : ℕ∞) ≤
      (travelTime w p₂ (arrivalTime w p₁ tdep) : ℕ∞) :=
    le_trans (isLowerBoundAt_iff.1 hlb_v) (tdDist_le_travelTime w p₂ (arrivalTime w p₁ tdep))
  have hpi_le : π v (arrivalTime w p₁ tdep) ≤ travelTime w p₂ (arrivalTime w p₁ tdep) :=
    ENat.natCast_le_natCast.1 hdist_le
  have harr_p : arrivalTime w p tdep =
      arrivalTime w p₁ tdep + (travelTime w p₂ (arrivalTime w p₁ tdep) : ℤ) := by
    rw [← heq, arrivalTime_comp, arrivalTime_eq_add_travelTime]
  rw [hdt, WithTop.coe_lt_coe] at hsub
  rw [potentialArrival_eq, potentialArrival_eq] at hkey_le
  omega

/-- Corollary using `IsLowerBoundFrom G w π s t tdep` (`main.tex:350, 955` repaired). -/
theorem astar_target_exact_of_isLowerBoundFrom {V : Type u} {G : Digraph V} {w : TDWeight G}
    (hw : IsFIFO G w) {π : TDPotential V} {s t : V} {tdep : ℤ} {popped : List V}
    {st st' : AStarState V}
    (htr : AStarTraceFrom G w π s tdep popped st)
    (hstep : AStarStep G w π st t st')
    (hlb : IsLowerBoundFrom G w π s t tdep) :
    st.dist t = tdArrival G w s t tdep := by
  have hinv := astarInv_trace hw htr
  obtain ⟨dt, hdt, _⟩ := hstep.relax_spec
  cases hd : tdDist G w s t tdep with
  | top =>
    have hle := hinv.arrival_le t
    rw [tdArrival_eq, hd, addENat_top, hdt] at hle
    exact absurd (top_unique hle) WithTop.coe_ne_top
  | coe d =>
    obtain ⟨p, _, hpOpt, _⟩ := exists_simple_prefixOptimal_walk hw hd
    exact astar_target_exact_of_lowerBound hw htr hstep p hpOpt (hlb.along_prefixOptimal hpOpt)

/-! ### Optimal Settlement and $\le |V|$ Bound under Strong FIFO + Feasibility -/

/-- Under localized Strong FIFO and feasibility from `(s, tdep)`, EVERY extracted vertex `u`
already has its exact optimal arrival time `tdArrival G w s u tdep` (`main.tex:345-347, 918,
954`). -/
theorem astar_step_exact_of_feasibleFrom {V : Type u} {G : Digraph V} {w : TDWeight G}
    (hw : IsFIFO G w) {π : TDPotential V} {s u : V} {tdep : ℤ} {popped : List V}
    {st st' : AStarState V}
    (htr : AStarTraceFrom G w π s tdep popped st)
    (hstep : AStarStep G w π st u st')
    (hsfifo : ∀ (v : V) (av : ℤ), tdArrival G w s v tdep = (av : WithTop ℤ) →
      IsStrongFIFOFrom π v av)
    (hf : IsFeasibleFrom G w π s tdep) :
    st.dist u = tdArrival G w s u tdep := by
  have hinv := astarInv_trace hw htr
  obtain ⟨du, hdu, _⟩ := hstep.relax_spec
  apply le_antisymm _ (hinv.arrival_le u)
  by_contra hnotle
  cases hd : tdDist G w s u tdep with
  | top =>
    have hle := hinv.arrival_le u
    rw [tdArrival_eq, hd, addENat_top, hdu] at hle
    exact absurd (top_unique hle) WithTop.coe_ne_top
  | coe d =>
    obtain ⟨p, _, hpOpt, _⟩ := exists_simple_prefixOptimal_walk hw hd
    have hsub : (arrivalTime w p tdep : WithTop ℤ) < st.dist u := by
      rw [← hpOpt.arrivalTime_eq]
      exact lt_of_not_ge hnotle
    obtain ⟨v, p₁, p₂, heq, hvq, hvd⟩ := exists_optimal_queued_prefix hinv p hpOpt hsub
    have hpot_le : potentialArrival π v (arrivalTime w p₁ tdep) ≤
        potentialArrival π u (arrivalTime w p tdep) := by
      have hwalk := potentialArrival_le_along_walk hf.toOn p₂ (arrivalTime w p₁ tdep)
        (fun q₁ _ _ _ ↦ by
          have h1 := tdArrival_le_arrivalTime w (ArrowWalk.comp p₁ q₁) tdep
          rwa [arrivalTime_comp] at h1)
      rwa [← arrivalTime_comp, heq] at hwalk
    have hstrict : potentialArrival π u (arrivalTime w p tdep) <
        potentialArrival π u du := by
      have hsf := isStrongFIFOFrom_iff_strictMonoOn.1 (hsfifo u _ hpOpt.arrivalTime_eq)
      rw [hdu, WithTop.coe_lt_coe] at hsub
      exact hsf (Set.mem_Ici.2 (le_refl _)) (Set.mem_Ici.2 hsub.le) hsub
    have hmin := hstep.min_key v hvq
    rw [hdu, hvd, potentialKey_coe, potentialKey_coe, WithTop.coe_le_coe] at hmin
    exact not_lt_of_ge hmin (lt_of_le_of_lt hpot_le hstrict)

/-- **Theorem (Feasible Time-Dependent A* No-Reopening, `main.tex:347, 918, 954`)**:
Under localized Strong FIFO and feasibility from `(s, tdep)`, every settled vertex has exact
optimal arrival time and no vertex is ever settled twice (`popped.Nodup`). -/
theorem astar_feasible_optimal_and_nodup {V : Type u} {G : Digraph V} {w : TDWeight G}
    (hw : IsFIFO G w) {π : TDPotential V} {s : V} {tdep : ℤ} {popped : List V}
    {st : AStarState V}
    (htr : AStarTraceFrom G w π s tdep popped st)
    (hsfifo : ∀ (v : V) (av : ℤ), tdArrival G w s v tdep = (av : WithTop ℤ) →
      IsStrongFIFOFrom π v av)
    (hf : IsFeasibleFrom G w π s tdep) :
    popped.Nodup ∧ (∀ v ∈ popped, st.dist v = tdArrival G w s v tdep ∧ v ∉ st.queue) := by
  induction htr with
  | init =>
    exact ⟨List.nodup_nil, fun _ h ↦ absurd h List.not_mem_nil⟩
  | @snoc popped' st₁ st₂ u htr' hstep ih =>
    obtain ⟨du, _, hdist⟩ := hstep.relax_spec
    have hu_opt : st₁.dist u = tdArrival G w s u tdep :=
      astar_step_exact_of_feasibleFrom hw htr' hstep hsfifo hf
    have hinv₂ := astarInv_step hw (astarInv_trace hw htr') hstep
    have hu_not_mem : u ∉ popped' := fun hmem ↦ (ih.2 u hmem).2 hstep.mem_queue
    have hu_opt₂ : st₂.dist u = tdArrival G w s u tdep :=
      le_antisymm (le_trans (hdist ▸ relaxDist_le G w u du st₁.dist u) hu_opt.le)
        (hinv₂.arrival_le u)
    have hdist_stay : ∀ v ∈ popped', st₂.dist v = st₁.dist v := by
      intro v hv
      apply le_antisymm (hdist ▸ relaxDist_le G w u du st₁.dist v)
      rw [(ih.2 v hv).1]
      exact hinv₂.arrival_le v
    refine ⟨?_, ?_⟩
    · rw [List.nodup_append]
      refine ⟨ih.1, List.nodup_singleton u, ?_⟩
      intro x hx y hy hxy
      rw [List.mem_singleton] at hy
      subst hy; subst hxy
      exact hu_not_mem hx
    · intro v hv
      rw [List.mem_append, List.mem_singleton] at hv
      rcases hv with hv | rfl
      · refine ⟨by rw [hdist_stay v hv, (ih.2 v hv).1], ?_⟩
        rw [hstep.queue_eq]
        rintro (⟨hq, _⟩ | hlt)
        · exact (ih.2 v hv).2 hq
        · rw [Set.mem_ofPred_eq, hdist_stay v hv] at hlt
          exact lt_irrefl _ hlt
      · refine ⟨hu_opt₂, ?_⟩
        rw [hstep.queue_eq]
        rintro (⟨_, hne⟩ | hlt)
        · exact hne rfl
        · rw [Set.mem_ofPred_eq, hu_opt₂, hu_opt] at hlt
          exact lt_irrefl _ hlt

/-- Finite-graph polynomial pop-count bound for feasible time-dependent A*:
`popped.length ≤ Fintype.card V` (`main.tex:347`). -/
theorem astar_feasible_pop_count_le_card {V : Type u} [Fintype V] {G : Digraph V} {w : TDWeight G}
    (hw : IsFIFO G w) {π : TDPotential V} {s : V} {tdep : ℤ} {popped : List V}
    {st : AStarState V}
    (htr : AStarTraceFrom G w π s tdep popped st)
    (hsfifo : ∀ (v : V) (av : ℤ), tdArrival G w s v tdep = (av : WithTop ℤ) →
      IsStrongFIFOFrom π v av)
    (hf : IsFeasibleFrom G w π s tdep) :
    popped.length ≤ Fintype.card V :=
  (astar_feasible_optimal_and_nodup hw htr hsfifo hf).1.length_le_card

private theorem mem_popped_of_finite_not_queue {V : Type u} {G : Digraph V} {w : TDWeight G}
    {π : TDPotential V} {s : V} {tdep : ℤ} {pop : List V} {st : AStarState V}
    (htr : AStarTraceFrom G w π s tdep pop st) {v : V}
    (hfin : st.dist v ≠ ⊤) (hnq : v ∉ st.queue) : v ∈ pop := by
  induction htr with
  | init =>
    by_cases hvs : v = s
    · subst hvs; exact absurd (Set.mem_singleton v) hnq
    · exact absurd (AStarState.init_dist_ne tdep hvs) hfin
  | @snoc pop' stA stB wv _ hstepA ihA =>
    rw [List.mem_append, List.mem_singleton]
    by_cases hvw : v = wv
    · exact Or.inr hvw
    · refine Or.inl (ihA ?_ ?_)
      · intro htop
        have hlt : stB.dist v < stA.dist v := by
          rw [htop]; exact lt_top_iff_ne_top.2 hfin
        exact hnq (hstepA.queue_eq ▸ Or.inr hlt)
      · intro hqA
        exact hnq (hstepA.queue_eq ▸ Or.inl ⟨hqA, hvw⟩)

/-- **Query-Window Feasible A* Theorem** (directly used by Multi-Metric Potentials in §3.1):
If `π` is feasible on `[τ', τ'']` with `τ' ≤ tdep`, `tdArrival G w s t tdep ≤ ↑τ''`,
`π t τ = 0` on `[τ', τ'']`, and Strong FIFO on `[τ', ∞)`, then in any execution where `t` has
not yet been popped prior to the final step, every popped vertex already has exact optimal
arrival time and no vertex is ever reopened (`popped.Nodup`). -/
theorem astar_interval_feasible_optimal_and_nodup {V : Type u} {G : Digraph V} {w : TDWeight G}
    (hw : IsFIFO G w) {π : TDPotential V} {s t : V} {tdep τ' τ'' : ℤ}
    (hlo : τ' ≤ tdep) (hhi : tdArrival G w s t tdep ≤ (τ'' : WithTop ℤ))
    (hsfifo : ∀ v : V, IsStrongFIFOFrom π v τ')
    (hf : IsFeasibleOnInterval G w π τ' τ'')
    (ht0 : ∀ τ : ℤ, τ' ≤ τ → τ ≤ τ'' → π t τ = 0)
    {popped : List V} {st : AStarState V}
    (htr : AStarTraceFrom G w π s tdep popped st)
    (hno_t : t ∉ popped) :
    popped.Nodup ∧ (∀ v ∈ popped, st.dist v = tdArrival G w s v tdep ∧ v ∉ st.queue) := by
  have ht_opt_ex : ∃ p_t : ArrowWalk G.AdjHom s t,
      IsPrefixOptimal w tdep p_t ∧ arrivalTime w p_t tdep ≤ τ'' := by
    cases hd : tdDist G w s t tdep with
    | top =>
      rw [tdArrival_eq, hd, addENat_top] at hhi
      exact absurd (top_unique hhi) WithTop.coe_ne_top
    | coe d =>
      obtain ⟨p_t, _, hpOpt, _⟩ := exists_simple_prefixOptimal_walk hw hd
      refine ⟨p_t, hpOpt, ?_⟩
      rw [hpOpt.arrivalTime_eq, WithTop.coe_le_coe] at hhi
      exact hhi
  obtain ⟨p_t, hp_t, hp_t_le⟩ := ht_opt_ex
  have hstep_opt : ∀ {pop₁ : List V} {st₁ st₂ : AStarState V} {u : V},
      AStarTraceFrom G w π s tdep pop₁ st₁ →
      AStarStep G w π st₁ u st₂ →
      t ∉ pop₁ →
      st₁.dist u = tdArrival G w s u tdep := by
    intro pop₁ st₁ st₂ u htr₁ hstep₁ hnt₁
    have hinv₁ := astarInv_trace hw htr₁
    obtain ⟨du, hdu, _⟩ := hstep₁.relax_spec
    have hkey_u_le : potentialArrival π u du ≤ τ'' := by
      by_cases hteq : st₁.dist t = (arrivalTime w p_t tdep : WithTop ℤ)
      · by_cases htq : t ∈ st₁.queue
        · have hmin := hstep₁.min_key t htq
          rw [hdu, hteq, potentialKey_coe, potentialKey_coe, WithTop.coe_le_coe,
            potentialArrival_eq π t,
            ht0 _ (le_trans hlo (le_arrivalTime w p_t tdep)) hp_t_le] at hmin
          omega
        · exfalso
          exact hnt₁ (mem_popped_of_finite_not_queue htr₁ (hteq ▸ WithTop.coe_ne_top) htq)
      · have ht_sub : (arrivalTime w p_t tdep : WithTop ℤ) < st₁.dist t := by
          have hle : (arrivalTime w p_t tdep : WithTop ℤ) ≤ st₁.dist t := by
            rw [← hp_t.arrivalTime_eq]; exact hinv₁.arrival_le t
          exact lt_of_le_of_ne hle (Ne.symm hteq)
        obtain ⟨v, q₁, q₂, heq, hvq, hvd⟩ := exists_optimal_queued_prefix hinv₁ p_t hp_t ht_sub
        have hmin := hstep₁.min_key v hvq
        rw [hdu, hvd, potentialKey_coe, potentialKey_coe, WithTop.coe_le_coe] at hmin
        have hpi_v : π v (arrivalTime w q₁ tdep) ≤ travelTime w q₂ (arrivalTime w q₁ tdep) := by
          refine potential_le_travelTime_of_isFeasibleOnInterval hf ht0 q₂
            (le_trans hlo (le_arrivalTime w q₁ tdep)) ?_
          rw [← arrivalTime_comp, heq]
          exact hp_t_le
        have harr_eq : arrivalTime w q₁ tdep + (travelTime w q₂ (arrivalTime w q₁ tdep) : ℤ) =
            arrivalTime w p_t tdep := by
          rw [← arrivalTime_eq_add_travelTime w q₂, ← arrivalTime_comp, heq]
        rw [potentialArrival_eq π v] at hmin
        omega
    have hdu_le : du ≤ τ'' := le_trans (le_potentialArrival π u du) hkey_u_le
    apply le_antisymm _ (hinv₁.arrival_le u)
    by_contra hnotle
    cases hd : tdDist G w s u tdep with
    | top =>
      have hle := hinv₁.arrival_le u
      rw [tdArrival_eq, hd, addENat_top, hdu] at hle
      exact absurd (top_unique hle) WithTop.coe_ne_top
    | coe d =>
      obtain ⟨pu, _, hpuOpt, _⟩ := exists_simple_prefixOptimal_walk hw hd
      have hsub : (arrivalTime w pu tdep : WithTop ℤ) < st₁.dist u := by
        rw [← hpuOpt.arrivalTime_eq]
        exact lt_of_not_ge hnotle
      obtain ⟨v, p₁, p₂, heq, hvq, hvd⟩ := exists_optimal_queued_prefix hinv₁ pu hpuOpt hsub
      rw [hdu, WithTop.coe_lt_coe] at hsub
      have hpu_le : arrivalTime w pu tdep ≤ τ'' := le_trans hsub.le hdu_le
      have hpot_le : potentialArrival π v (arrivalTime w p₁ tdep) ≤
          potentialArrival π u (arrivalTime w pu tdep) := by
        have hwalk := potentialArrival_le_along_walk hf.toOn p₂ (arrivalTime w p₁ tdep)
          (fun r₁ e r₂ hr ↦ by
            have h1 : τ' ≤ arrivalTime w r₁ (arrivalTime w p₁ tdep) :=
              le_trans hlo (le_trans (le_arrivalTime w p₁ tdep) (le_arrivalTime w r₁ _))
            have h2 : arrivalTime w r₁ (arrivalTime w p₁ tdep) ≤ arrivalTime w pu tdep := by
              rw [← heq, arrivalTime_comp, ← hr, arrivalTime_comp, arrivalTime_cons]
              exact le_trans (le_arrivalEdge w e.down _) (le_arrivalTime w r₂ _)
            exact ⟨h1, le_trans h2 hpu_le⟩)
        rwa [← arrivalTime_comp, heq] at hwalk
      have hstrict : potentialArrival π u (arrivalTime w pu tdep) <
          potentialArrival π u du := by
        have hsf := isStrongFIFOFrom_iff_strictMonoOn.1 (hsfifo u)
        exact hsf (Set.mem_Ici.2 (le_trans hlo (le_arrivalTime w pu tdep)))
          (Set.mem_Ici.2 (le_trans hlo (le_trans (le_arrivalTime w pu tdep) hsub.le))) hsub
      have hmin := hstep₁.min_key v hvq
      rw [hdu, hvd, potentialKey_coe, potentialKey_coe, WithTop.coe_le_coe] at hmin
      exact not_lt_of_ge hmin (lt_of_le_of_lt hpot_le hstrict)
  induction htr with
  | init =>
    exact ⟨List.nodup_nil, fun _ h ↦ absurd h List.not_mem_nil⟩
  | @snoc pop' st₁ st₂ u htr' hstep ih =>
    obtain ⟨du, _, hdist⟩ := hstep.relax_spec
    have hno_t' : t ∉ pop' := fun h ↦ hno_t (List.mem_append_left _ h)
    obtain ⟨hnodup', hprev'⟩ := ih hno_t'
    have hu_opt : st₁.dist u = tdArrival G w s u tdep := hstep_opt htr' hstep hno_t'
    have hinv₂ := astarInv_step hw (astarInv_trace hw htr') hstep
    have hu_not_mem : u ∉ pop' := fun hmem ↦ (hprev' u hmem).2 hstep.mem_queue
    have hu_opt₂ : st₂.dist u = tdArrival G w s u tdep :=
      le_antisymm (le_trans (hdist ▸ relaxDist_le G w u du st₁.dist u) hu_opt.le)
        (hinv₂.arrival_le u)
    have hdist_stay : ∀ v ∈ pop', st₂.dist v = st₁.dist v := by
      intro v hv
      apply le_antisymm (hdist ▸ relaxDist_le G w u du st₁.dist v)
      rw [(hprev' v hv).1]
      exact hinv₂.arrival_le v
    refine ⟨?_, ?_⟩
    · rw [List.nodup_append]
      refine ⟨hnodup', List.nodup_singleton u, ?_⟩
      intro x hx y hy hxy
      rw [List.mem_singleton] at hy
      subst hy; subst hxy
      exact hu_not_mem hx
    · intro v hv
      rw [List.mem_append, List.mem_singleton] at hv
      rcases hv with hv | rfl
      · refine ⟨by rw [hdist_stay v hv, (hprev' v hv).1], ?_⟩
        rw [hstep.queue_eq]
        rintro (⟨hq, _⟩ | hlt)
        · exact (hprev' v hv).2 hq
        · rw [Set.mem_ofPred_eq, hdist_stay v hv] at hlt
          exact lt_irrefl _ hlt
      · refine ⟨hu_opt₂, ?_⟩
        rw [hstep.queue_eq]
        rintro (⟨_, hne⟩ | hlt)
        · exact hne rfl
        · rw [Set.mem_ofPred_eq, hu_opt₂, hu_opt] at hlt
          exact lt_irrefl _ hlt

/-! ### Termination on Finite Graphs (`main.tex:947-949`) -/

/-- Excess arrival time of a vertex over its optimal arrival time (0 if either is `⊤`). -/
private def vertexExcess (d a : WithTop ℤ) : ℕ :=
  match d, a with
  | (x : ℤ), (y : ℤ) => (x - y).toNat
  | _, _ => 0

/-- Termination measure for time-dependent A* on a finite graph:
`(number of ∞ vertices, sum of excess arrival times over finite vertices, queue cardinality)`. -/
noncomputable def astarMeasure {V : Type u} [Fintype V] (G : Digraph V) (w : TDWeight G)
    (s : V) (tdep : ℤ) (st : AStarState V) : ℕ ×ₗ (ℕ ×ₗ ℕ) := by
  classical
  let infCount := (Finset.univ.filter fun v : V ↦ st.dist v = ⊤).card
  let excessSum := ∑ v : V, vertexExcess (st.dist v) (tdArrival G w s v tdep)
  let qCount := (Finset.univ.filter fun v : V ↦ v ∈ st.queue).card
  exact toLex (infCount, toLex (excessSum, qCount))

/-- Every `AStarStep` from an invariant state on a finite FIFO digraph strictly decreases
`astarMeasure` (`main.tex:947-949`). -/
theorem astarMeasure_strict_decrease {V : Type u} [Fintype V] {G : Digraph V} {w : TDWeight G}
    (hw : IsFIFO G w) {π : TDPotential V} {s u : V} {tdep : ℤ} {st st' : AStarState V}
    (hinv : AStarInv G w s tdep st) (hstep : AStarStep G w π st u st') :
    astarMeasure G w s tdep st' < astarMeasure G w s tdep st := by
  classical
  obtain ⟨du, _, hdist⟩ := hstep.relax_spec
  have hinv' := astarInv_step hw hinv hstep
  have hle_dist : ∀ v : V, st'.dist v ≤ st.dist v := fun v ↦
    hdist ▸ relaxDist_le G w u du st.dist v
  let infSet := Finset.univ.filter fun v : V ↦ st.dist v = ⊤
  let infSet' := Finset.univ.filter fun v : V ↦ st'.dist v = ⊤
  have hsub_inf : infSet' ⊆ infSet := by
    intro v hv
    simp only [infSet, infSet', Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    exact top_unique (hv ▸ hle_dist v)
  by_cases hinf_lt : infSet'.card < infSet.card
  · exact Prod.Lex.left _ _ hinf_lt
  · have hinf_eq : infSet' = infSet :=
      Finset.eq_of_subset_of_card_le hsub_inf (Nat.le_of_not_lt hinf_lt)
    have hinf_iff : ∀ v : V, st'.dist v = ⊤ ↔ st.dist v = ⊤ := fun v ↦ by
      have := Finset.ext_iff.1 hinf_eq v
      simpa [infSet, infSet'] using this
    let f : V → ℕ := fun v ↦ vertexExcess (st.dist v) (tdArrival G w s v tdep)
    let f' : V → ℕ := fun v ↦ vertexExcess (st'.dist v) (tdArrival G w s v tdep)
    have hf_le : ∀ v : V, f' v ≤ f v := by
      intro v
      dsimp only [f, f', vertexExcess]
      cases hv : st.dist v with
      | top =>
        have hv' : st'.dist v = ⊤ := (hinf_iff v).2 hv
        rw [hv']
      | coe d =>
        have hv'_ne : st'.dist v ≠ ⊤ := fun htop ↦
          WithTop.coe_ne_top (((hinf_iff v).1 htop ▸ hv).symm)
        cases hv' : st'.dist v with
        | top => exact absurd hv' hv'_ne
        | coe d' =>
          have hdd : d' ≤ d := WithTop.coe_le_coe.1 (hv' ▸ hv ▸ hle_dist v)
          cases ha : tdArrival G w s v tdep with
          | top => exact le_rfl
          | coe a =>
            dsimp only
            omega
    have hcard_eq : infSet'.card = infSet.card := congrArg Finset.card hinf_eq
    by_cases hstrict_v : ∃ v : V, st'.dist v < st.dist v
    · obtain ⟨v₀, hv₀⟩ := hstrict_v
      have hf_lt : f' v₀ < f v₀ := by
        dsimp only [f, f', vertexExcess]
        cases hv : st.dist v₀ with
        | top =>
          have hv' : st'.dist v₀ = ⊤ := (hinf_iff v₀).2 hv
          rw [hv, hv'] at hv₀
          exact absurd hv₀ (lt_irrefl _)
        | coe d =>
          have hv'_ne : st'.dist v₀ ≠ ⊤ := fun htop ↦
            WithTop.coe_ne_top (((hinf_iff v₀).1 htop ▸ hv).symm)
          cases hv' : st'.dist v₀ with
          | top => exact absurd hv' hv'_ne
          | coe d' =>
            have hdd : d' < d := WithTop.coe_lt_coe.1 (hv' ▸ hv ▸ hv₀)
            cases ha : tdArrival G w s v₀ tdep with
            | top =>
              have hle := hinv'.arrival_le v₀
              rw [ha, hv'] at hle
              exact absurd (top_unique hle) WithTop.coe_ne_top
            | coe a =>
              have ha_le : a ≤ d' := WithTop.coe_le_coe.1 (ha ▸ hv' ▸ hinv'.arrival_le v₀)
              dsimp only
              omega
      have hsum_lt : ∑ v : V, f' v < ∑ v : V, f v :=
        Finset.sum_lt_sum (fun v _ ↦ hf_le v) ⟨v₀, Finset.mem_univ v₀, hf_lt⟩
      change toLex (infSet'.card, toLex (∑ v : V, f' v, _)) <
        toLex (infSet.card, toLex (∑ v : V, f v, _))
      rw [hcard_eq]
      exact Prod.Lex.right _ (Prod.Lex.left _ _ hsum_lt)
    · push Not at hstrict_v
      have hdist_eq : st'.dist = st.dist :=
        funext fun v ↦ le_antisymm (hle_dist v) (hstrict_v v)
      have hsum_eq : ∑ v : V, f' v = ∑ v : V, f v := by
        congr 1; ext v; simp only [f, f', hdist_eq]
      have hq_sub : (Finset.univ.filter fun v : V ↦ v ∈ st'.queue) ⊂
          (Finset.univ.filter fun v : V ↦ v ∈ st.queue) := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨u, ?_, ?_⟩
          · simp [hstep.mem_queue]
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hstep.queue_eq, hdist_eq]
            rintro (⟨_, hne⟩ | hlt)
            · exact hne rfl
            · rw [Set.mem_ofPred_eq] at hlt
              exact lt_irrefl _ hlt
        · intro v hv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hstep.queue_eq, hdist_eq]
            at hv ⊢
          rcases hv with ⟨hq, _⟩ | hlt
          · exact hq
          · rw [Set.mem_ofPred_eq] at hlt
            exact absurd hlt (lt_irrefl _)
      change toLex (infSet'.card, toLex (∑ v : V, f' v, _)) <
        toLex (infSet.card, toLex (∑ v : V, f v, _))
      rw [hcard_eq, hsum_eq]
      exact Prod.Lex.right _ (Prod.Lex.right _ (Finset.card_lt_card hq_sub))

/-- **Theorem (Termination of Time-Dependent A* on Finite Graphs, `main.tex:947-949`)**:
On any finite FIFO digraph with any time-dependent potential `π` (even infeasible), there is no
infinite sequence of `AStarStep` transitions starting from `AStarState.init s tdep`. -/
theorem astar_terminates_finite {V : Type u} [Finite V] {G : Digraph V} {w : TDWeight G}
    (hw : IsFIFO G w) (π : TDPotential V) (s : V) (tdep : ℤ) :
    ¬ ∃ (seq : ℕ → AStarState V) (u : ℕ → V),
      seq 0 = AStarState.init s tdep ∧ ∀ n : ℕ, AStarStep G w π (seq n) (u n) (seq (n + 1)) := by
  have : Fintype V := Fintype.ofFinite V
  rintro ⟨seq, u, h0, hsteps⟩
  have hinv_all : ∀ n : ℕ, AStarInv G w s tdep (seq n) := by
    intro n
    induction n with
    | zero => rw [h0]; exact astarInv_init G w s tdep
    | succ n ih => exact astarInv_step hw ih (hsteps n)
  have hdec : ∀ n : ℕ, astarMeasure G w s tdep (seq (n + 1)) <
      astarMeasure G w s tdep (seq n) := fun n ↦
    astarMeasure_strict_decrease hw (hinv_all n) (hsteps n)
  have hS : (Set.range fun n ↦ astarMeasure G w s tdep (seq n)).Nonempty := ⟨_, 0, rfl⟩
  obtain ⟨k, hk⟩ := wellFounded_lt.min_mem _ hS
  dsimp only at hk
  exact wellFounded_lt.not_lt_min (Set.range fun n ↦ astarMeasure G w s tdep (seq n))
    (x := astarMeasure G w s tdep (seq (k + 1))) ⟨k + 1, rfl⟩ (hk ▸ hdec k)

/-! ### Threshold and Strict-Inequality Counterexamples (`main.tex:342, 345, 350, 953-955`) -/

private def threeNodeDigraph : Digraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 0 ∧ v = 2)

private def threeNodeWeight : TDWeight threeNodeDigraph :=
  fun u v _ _ ↦ if u = 0 ∧ v = 2 then 5 else 1

private theorem threeNodeWeight_isFIFO : IsFIFO threeNodeDigraph threeNodeWeight :=
  isFIFO_iff.2 fun _ _ _ ↦ isFIFOFun_const _

private theorem threeNode_dist_0_2 (τ : ℤ) :
    tdDist threeNodeDigraph threeNodeWeight 0 2 τ = 2 := by
  apply le_antisymm
  · let p : ArrowWalk threeNodeDigraph.AdjHom 0 2 :=
      ArrowWalk.cons
        (ArrowWalk.cons (ArrowWalk.nil (Q := threeNodeDigraph.AdjHom) 0) ⟨Or.inl ⟨rfl, rfl⟩⟩)
        ⟨Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    have hle := tdDist_le_travelTime threeNodeWeight p τ
    simpa [p, threeNodeWeight] using hle
  · rw [le_tdDist_iff]
    intro p
    cases p with
    | @cons u _ p' e =>
      rcases e.down with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
      · exact absurd h2 (by decide)
      · subst h1
        cases p' with
        | @cons a _ p'' e' =>
          rcases e'.down with ⟨h3, _⟩ | ⟨_, h4⟩ | ⟨_, h4⟩
          · subst h3
            have htw : travelTime threeNodeWeight
                (ArrowWalk.cons (ArrowWalk.cons p'' e') e) τ =
                travelTime threeNodeWeight p'' τ + 1 + 1 := by
              simp [threeNodeWeight]
            change ((2 : ℕ) : ℕ∞) ≤
              (travelTime threeNodeWeight (ArrowWalk.cons (ArrowWalk.cons p'' e') e) τ : ℕ∞)
            rw [htw]
            exact ENat.natCast_le_natCast.2 (by omega)
          · exact absurd h4 (by decide)
          · exact absurd h4 (by decide)
      · subst h1
        have htw : travelTime threeNodeWeight (ArrowWalk.cons p' e) τ =
            travelTime threeNodeWeight p' τ + 5 := by
          simp [threeNodeWeight]
        change ((2 : ℕ) : ℕ∞) ≤ (travelTime threeNodeWeight (ArrowWalk.cons p' e) τ : ℕ∞)
        rw [htw]
        exact ENat.natCast_le_natCast.2 (by omega)

private theorem threeNode_dist_0_1 (τ : ℤ) :
    tdDist threeNodeDigraph threeNodeWeight 0 1 τ = 1 := by
  apply le_antisymm
  · let p : ArrowWalk threeNodeDigraph.AdjHom 0 1 :=
      ArrowWalk.cons (ArrowWalk.nil (Q := threeNodeDigraph.AdjHom) 0) ⟨Or.inl ⟨rfl, rfl⟩⟩
    have hle := tdDist_le_travelTime threeNodeWeight p τ
    simpa [p, threeNodeWeight] using hle
  · rw [le_tdDist_iff]
    intro p
    cases p with
    | @cons u _ p' e =>
      rcases e.down with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
      · subst h1
        have htw : travelTime threeNodeWeight (ArrowWalk.cons p' e) τ =
            travelTime threeNodeWeight p' τ + 1 := by
          simp [threeNodeWeight]
        change (1 : ℕ∞) ≤ (travelTime threeNodeWeight (ArrowWalk.cons p' e) τ : ℕ∞)
        rw [htw]
        exact ENat.natCast_le_natCast.2 (by omega)
      · exact absurd h2 (by decide)
      · exact absurd h2 (by decide)

/-- **Counterexample to the literal travel-time threshold** in `main.tex:350, 955`
(`arXiv:2207.00381`): for departure time $\tau^{\mathrm{dep}} = 10 > 0$, a Strong-FIFO
potential $\pi_t$ (with $\pi_t(t, \cdot) = 0$) satisfying the literal travel-time lower-bound
condition $\pi_t(v, \tau) \le \mathcal{D}_w(v, t, \tau)$ at $\tau = \mathcal{D}_w(s, v,
\tau^{\mathrm{dep}})$ still allows A* to settle the target `t` with strictly suboptimal arrival
time `15 > 12`. The repaired condition requires $\tau = \tau^{\mathrm{dep}} +
\mathcal{D}_w(s, v, \tau^{\mathrm{dep}})$ (`IsLowerBoundFrom`). -/
theorem counterexample_travelTime_threshold_unsound :
    ∃ (G : Digraph (Fin 3)) (w : TDWeight G) (π : TDPotential (Fin 3))
      (s t : Fin 3) (tdep : ℤ) (popped : List (Fin 3)) (st st' : AStarState (Fin 3)),
      IsFIFO G w ∧
      IsStrongFIFO π ∧
      (∀ τ : ℤ, π t τ = 0) ∧
      0 < tdep ∧
      (∀ (v : Fin 3) (d : ℕ), tdDist G w s v tdep = d → IsLowerBoundAt G w π t v (d : ℤ)) ∧
      AStarTraceFrom G w π s tdep popped st ∧
      AStarStep G w π st t st' ∧
      tdArrival G w s t tdep < st.dist t := by
  let π : TDPotential (Fin 3) := fun v τ ↦
    if v = 1 then (if τ ≤ 5 then 0 else 100) else 0
  have hsf : IsStrongFIFO π := by
    apply isStrongFIFO_of_monotone
    intro v τ₁ τ₂ hle
    dsimp only [π]
    split_ifs <;> omega
  let st₁ : AStarState (Fin 3) :=
    { dist := relaxDist threeNodeDigraph threeNodeWeight 0 10 (AStarState.init 0 10).dist
      queue := {1, 2} }
  have hst₁_0 : st₁.dist 0 = ((10 : ℤ) : WithTop ℤ) :=
    relaxDist_self_eq threeNodeDigraph threeNodeWeight 0 10 (AStarState.init 0 10).dist
      (AStarState.init_dist_self 0 10)
  have hst₁_1 : st₁.dist 1 = ((11 : ℤ) : WithTop ℤ) := by
    have hadj : threeNodeDigraph.Adj 0 1 := Or.inl ⟨rfl, rfl⟩
    change relaxDist threeNodeDigraph threeNodeWeight 0 10 (AStarState.init 0 10).dist 1 =
      ((11 : ℤ) : WithTop ℤ)
    rw [relaxDist_eq_of_adj threeNodeWeight hadj,
      AStarState.init_dist_ne 10 (by decide : (1 : Fin 3) ≠ 0)]
    simp [arrivalEdge_eq, threeNodeWeight]
  have hst₁_2 : st₁.dist 2 = ((15 : ℤ) : WithTop ℤ) := by
    have hadj : threeNodeDigraph.Adj 0 2 := Or.inr (Or.inr ⟨rfl, rfl⟩)
    change relaxDist threeNodeDigraph threeNodeWeight 0 10 (AStarState.init 0 10).dist 2 =
      ((15 : ℤ) : WithTop ℤ)
    rw [relaxDist_eq_of_adj threeNodeWeight hadj,
      AStarState.init_dist_ne 10 (by decide : (2 : Fin 3) ≠ 0)]
    simp [arrivalEdge_eq, threeNodeWeight]
  have hstep₀ : AStarStep threeNodeDigraph threeNodeWeight π (AStarState.init 0 10) 0 st₁ := by
    refine ⟨Set.mem_singleton 0, ?_, ⟨10, AStarState.init_dist_self 0 10, rfl⟩, ?_⟩
    · intro v hv
      rw [AStarState.init_queue, Set.mem_singleton_iff] at hv
      subst hv; exact le_rfl
    · ext v
      have hv_cases : v = 0 ∨ v = 1 ∨ v = 2 := by omega
      rcases hv_cases with rfl | rfl | rfl
      · simp only [st₁, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union, Set.mem_sdiff,
          Set.mem_ofPred_eq, AStarState.init_queue, AStarState.init_dist_self]
        rw [show relaxDist threeNodeDigraph threeNodeWeight 0 10 (AStarState.init 0 10).dist 0 =
          ((10 : ℤ) : WithTop ℤ) from hst₁_0]
        simp
      · simp only [st₁, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union, Set.mem_sdiff,
          Set.mem_ofPred_eq, AStarState.init_queue,
          AStarState.init_dist_ne 10 (by decide : (1 : Fin 3) ≠ 0)]
        rw [show relaxDist threeNodeDigraph threeNodeWeight 0 10 (AStarState.init 0 10).dist 1 =
          ((11 : ℤ) : WithTop ℤ) from hst₁_1]
        simp only [true_or, true_iff]
        exact Or.inr (WithTop.coe_lt_top (11 : ℤ))
      · simp only [st₁, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union, Set.mem_sdiff,
          Set.mem_ofPred_eq, AStarState.init_queue,
          AStarState.init_dist_ne 10 (by decide : (2 : Fin 3) ≠ 0)]
        rw [show relaxDist threeNodeDigraph threeNodeWeight 0 10 (AStarState.init 0 10).dist 2 =
          ((15 : ℤ) : WithTop ℤ) from hst₁_2]
        simp only [or_true, true_iff]
        exact Or.inr (WithTop.coe_lt_top (15 : ℤ))
  let st₂ : AStarState (Fin 3) :=
    { dist := relaxDist threeNodeDigraph threeNodeWeight 2 15 st₁.dist
      queue := (st₁.queue \ {2}) ∪
        {v : Fin 3 | relaxDist threeNodeDigraph threeNodeWeight 2 15 st₁.dist v < st₁.dist v} }
  have hstep₁ : AStarStep threeNodeDigraph threeNodeWeight π st₁ 2 st₂ := by
    refine ⟨Or.inr rfl, ?_, ⟨15, hst₁_2, rfl⟩, rfl⟩
    intro v hv
    rcases hv with rfl | rfl
    · rw [hst₁_2, hst₁_1, potentialKey_coe, potentialKey_coe, WithTop.coe_le_coe]
      simp [potentialArrival_eq, π]
    · exact le_rfl
  refine ⟨threeNodeDigraph, threeNodeWeight, π, 0, 2, 10, [0], st₁, st₂,
    threeNodeWeight_isFIFO, hsf, fun _ ↦ rfl, by omega, ?_,
    AStarTraceFrom.snoc AStarTraceFrom.init hstep₀, hstep₁, ?_⟩
  · intro v d hd
    have hv_cases : v = 0 ∨ v = 1 ∨ v = 2 := by omega
    rcases hv_cases with rfl | rfl | rfl
    · rw [isLowerBoundAt_iff]; simp [π]
    · rw [threeNode_dist_0_1] at hd
      have hd1 : d = 1 := (ENat.natCast_inj.1 hd).symm
      subst hd1
      rw [isLowerBoundAt_iff]; simp [π]
    · rw [isLowerBoundAt_iff]; simp [π]
  · rw [tdArrival_eq, threeNode_dist_0_2]
    change addENat 10 ((2 : ℕ) : ℕ∞) < st₁.dist 2
    rw [addENat_coe, hst₁_2, WithTop.coe_lt_coe]
    omega

/-- **Counterexample to strict-inequality feasibility** in `main.tex:345` (`arXiv:2207.00381`):
if feasibility is required only for strict $\tau > \hat{\mathcal{D}}_w(s, u, \tau^{\mathrm{dep}})$
instead of $\tau \ge \hat{\mathcal{D}}_w(s, u, \tau^{\mathrm{dep}})$ (cf. `main.tex:954`), a
Strong-FIFO potential with $\pi_t(t, \cdot) = 0$ can violate feasibility at $\tau =
\hat{\mathcal{D}}_w(s, v, \tau^{\mathrm{dep}})$ and cause A* to settle `t` with strictly
suboptimal distance. -/
theorem counterexample_strict_gt_feasibility_unsound :
    ∃ (G : Digraph (Fin 3)) (w : TDWeight G) (π : TDPotential (Fin 3))
      (s t : Fin 3) (tdep : ℤ) (popped : List (Fin 3)) (st st' : AStarState (Fin 3)),
      IsFIFO G w ∧
      IsStrongFIFO π ∧
      (∀ τ : ℤ, π t τ = 0) ∧
      IsFeasibleOn G w π (fun u τ ↦ tdArrival G w s u tdep < (τ : WithTop ℤ)) ∧
      AStarTraceFrom G w π s tdep popped st ∧
      AStarStep G w π st t st' ∧
      tdArrival G w s t tdep < st.dist t := by
  let w : TDWeight threeNodeDigraph := fun u v _ τ ↦
    if u = 0 ∧ v = 2 then 5
    else if u = 1 ∧ v = 2 then (if τ ≤ 1 then 1 else 10)
    else 1
  have hw : IsFIFO threeNodeDigraph w := by
    rw [isFIFO_iff]
    intro u v h
    rw [isFIFOFun_iff_monotone]
    intro τ₁ τ₂ hle
    dsimp only [w]
    split_ifs <;> omega
  let π : TDPotential (Fin 3) := staticPotential (fun v ↦ if v = 1 then 10 else 0)
  have hsf : IsStrongFIFO π := isStrongFIFO_staticPotential _
  have hdist01 : tdDist threeNodeDigraph w 0 1 0 = 1 := by
    apply le_antisymm
    · let p : ArrowWalk threeNodeDigraph.AdjHom 0 1 :=
        ArrowWalk.cons (ArrowWalk.nil (Q := threeNodeDigraph.AdjHom) 0) ⟨Or.inl ⟨rfl, rfl⟩⟩
      simpa [p, w] using tdDist_le_travelTime w p 0
    · rw [le_tdDist_iff]
      intro p
      cases p with
      | @cons u _ p' e =>
        rcases e.down with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
        · subst h1
          have htw : travelTime w (ArrowWalk.cons p' e) 0 = travelTime w p' 0 + 1 := by
            simp [w]
          change (1 : ℕ∞) ≤ (travelTime w (ArrowWalk.cons p' e) 0 : ℕ∞)
          rw [htw]
          exact ENat.natCast_le_natCast.2 (by omega)
        · exact absurd h2 (by decide)
        · exact absurd h2 (by decide)
  have hdist02_le : tdDist threeNodeDigraph w 0 2 0 ≤ 2 := by
    let p : ArrowWalk threeNodeDigraph.AdjHom 0 2 :=
      ArrowWalk.cons
        (ArrowWalk.cons (ArrowWalk.nil (Q := threeNodeDigraph.AdjHom) 0) ⟨Or.inl ⟨rfl, rfl⟩⟩)
        ⟨Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    simpa [p, w] using tdDist_le_travelTime w p 0
  let st₁ : AStarState (Fin 3) :=
    { dist := relaxDist threeNodeDigraph w 0 0 (AStarState.init 0 0).dist
      queue := {1, 2} }
  have hst₁_0 : st₁.dist 0 = ((0 : ℤ) : WithTop ℤ) :=
    relaxDist_self_eq threeNodeDigraph w 0 0 (AStarState.init 0 0).dist
      (AStarState.init_dist_self 0 0)
  have hst₁_1 : st₁.dist 1 = ((1 : ℤ) : WithTop ℤ) := by
    have hadj : threeNodeDigraph.Adj 0 1 := Or.inl ⟨rfl, rfl⟩
    change relaxDist threeNodeDigraph w 0 0 (AStarState.init 0 0).dist 1 =
      ((1 : ℤ) : WithTop ℤ)
    rw [relaxDist_eq_of_adj w hadj, AStarState.init_dist_ne 0 (by decide : (1 : Fin 3) ≠ 0)]
    simp [arrivalEdge_eq, w]
  have hst₁_2 : st₁.dist 2 = ((5 : ℤ) : WithTop ℤ) := by
    have hadj : threeNodeDigraph.Adj 0 2 := Or.inr (Or.inr ⟨rfl, rfl⟩)
    change relaxDist threeNodeDigraph w 0 0 (AStarState.init 0 0).dist 2 =
      ((5 : ℤ) : WithTop ℤ)
    rw [relaxDist_eq_of_adj w hadj, AStarState.init_dist_ne 0 (by decide : (2 : Fin 3) ≠ 0)]
    simp [arrivalEdge_eq, w]
  have hstep₀ : AStarStep threeNodeDigraph w π (AStarState.init 0 0) 0 st₁ := by
    refine ⟨Set.mem_singleton 0, ?_, ⟨0, AStarState.init_dist_self 0 0, rfl⟩, ?_⟩
    · intro v hv
      rw [AStarState.init_queue, Set.mem_singleton_iff] at hv
      subst hv; exact le_rfl
    · ext v
      have hv_cases : v = 0 ∨ v = 1 ∨ v = 2 := by omega
      rcases hv_cases with rfl | rfl | rfl
      · simp only [st₁, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union, Set.mem_sdiff,
          Set.mem_ofPred_eq, AStarState.init_queue, AStarState.init_dist_self]
        rw [show relaxDist threeNodeDigraph w 0 0 (AStarState.init 0 0).dist 0 =
          ((0 : ℤ) : WithTop ℤ) from hst₁_0]
        simp
      · simp only [st₁, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union, Set.mem_sdiff,
          Set.mem_ofPred_eq, AStarState.init_queue,
          AStarState.init_dist_ne 0 (by decide : (1 : Fin 3) ≠ 0)]
        rw [show relaxDist threeNodeDigraph w 0 0 (AStarState.init 0 0).dist 1 =
          ((1 : ℤ) : WithTop ℤ) from hst₁_1]
        simp
      · simp only [st₁, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union, Set.mem_sdiff,
          Set.mem_ofPred_eq, AStarState.init_queue,
          AStarState.init_dist_ne 0 (by decide : (2 : Fin 3) ≠ 0)]
        rw [show relaxDist threeNodeDigraph w 0 0 (AStarState.init 0 0).dist 2 =
          ((5 : ℤ) : WithTop ℤ) from hst₁_2]
        simp only [or_true, true_iff]
        exact Or.inr (WithTop.coe_lt_top (5 : ℤ))
  let st₂ : AStarState (Fin 3) :=
    { dist := relaxDist threeNodeDigraph w 2 5 st₁.dist
      queue := (st₁.queue \ {2}) ∪
        {v : Fin 3 | relaxDist threeNodeDigraph w 2 5 st₁.dist v < st₁.dist v} }
  have hstep₁ : AStarStep threeNodeDigraph w π st₁ 2 st₂ := by
    refine ⟨Or.inr rfl, ?_, ⟨5, hst₁_2, rfl⟩, rfl⟩
    intro v hv
    rcases hv with rfl | rfl
    · rw [hst₁_2, hst₁_1, potentialKey_coe, potentialKey_coe, WithTop.coe_le_coe]
      simp [potentialArrival_eq, π]
    · exact le_rfl
  refine ⟨threeNodeDigraph, w, π, 0, 2, 0, [0], st₁, st₂,
    hw, hsf, fun _ ↦ by simp [π], ?_,
    AStarTraceFrom.snoc AStarTraceFrom.init hstep₀, hstep₁, ?_⟩
  · rw [isFeasibleOn_iff]
    intro u v h τ hgt
    rw [isFeasibleAt_iff]
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [π, staticPotential_apply]; split_ifs <;> omega
    · rw [tdArrival_eq, hdist01] at hgt
      change addENat 0 ((1 : ℕ) : ℕ∞) < (τ : WithTop ℤ) at hgt
      rw [addENat_coe, WithTop.coe_lt_coe] at hgt
      have hnotle : ¬ (τ ≤ 1) := by omega
      simp [π, w, hnotle]
    · simp only [π, staticPotential_apply]; split_ifs <;> omega
  · calc tdArrival threeNodeDigraph w 0 2 0
        ≤ addENat 0 ((2 : ℕ) : ℕ∞) := by rw [tdArrival_eq]; exact (addENat_le_iff 0).2 hdist02_le
      _ < st₁.dist 2 := by rw [addENat_coe, hst₁_2, WithTop.coe_lt_coe]; omega

end Papers.arxiv_2207_00381
