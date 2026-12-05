module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Václav Rozhoň, Bernhard Haeupler, Christoph
   Grunau, "A Simple Deterministic Distributed Low-Diameter Clustering", arXiv:2210.11784,
   https://arxiv.org/abs/2210.11784. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_11784.CongestStep
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring

/-!
# Full-Phase, Multi-Phase Clustering, and Network-Decomposition CONGEST Simulations

End-to-end simulation and bandwidth-validity proofs lifting `bfsProto_sim` and `stepProto_sim` to:

* `Papers.arxiv_2210_11784.phaseProto_sim`: full phase `i` (`D + 2 b² · (5 D + 3)` rounds).
* `Papers.arxiv_2210_11784.clusteringEndo_sim`, `clusteringProto_run`, `clusteringProtoOfId_run`:
  bandwidth-bounded `BitVec (5 b + 10)` Broadcast-CONGEST clustering protocol running in
  `clusteringRounds b ≤ 50 b⁶` rounds and outputting `forestOutput id (runPhases G b id active b)`.
* `Papers.arxiv_2210_11784.ndProto_isNetworkDecomposition`: bandwidth-bounded
  `BitVec (5 b + 10)` Broadcast-CONGEST network decomposition protocol running in
  `ndRounds b` rounds (`≤ 102 b⁷` for `b ≥ 1`) and outputting a valid `(b + 1)`-color network
  decomposition of strong diameter at most `8 b³`.
-/

public section

namespace Papers.arxiv_2210_11784

open Cslib.Distributed.LocalGraph

section FullSims

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-! ### Full-phase and multi-phase clustering simulations -/

/-- One full phase (`phaseRounds b` rounds, with `1 ≤ b` and `i < b`) of `phaseProto b i`
simulates `runPhase G b id i F_prev`, preserves `ndColor`, and sends only `ValidMsg b` messages. -/
theorem phaseProto_sim {b i : ℕ} (hb : 1 ≤ b) (hi : i < b) {id : V → ℕ}
    (hid : Function.Injective id) (hbits : ∀ v, id v < 2 ^ b) {active : V → Bool}
    {F_prev : ForestState V} (hinv : PhaseInvariants G b id active i F_prev)
    {x : V → ClusterNodeState} (hx : MatchesForest id F_prev x) :
    let st := (phaseProto b i).state G x (phaseRounds b)
    MatchesForest id (runPhase G b id i F_prev) st ∧
    (∀ u, (st u).ndColor = (x u).ndColor) ∧
    (∀ r < phaseRounds b, ∀ v,
      ValidMsg b ((phaseProto b i).send r ((phaseProto b i).state G x r v))) := by
  let D := phaseDepthBound b
  let t := phaseSteps b
  let F₀ := phaseInitForest G b id F_prev
  have hRD : phaseRadius b i ≤ D := phaseRadius_le_phaseDepthBound hi
  let isRootPrev : V → Bool := fun u => F_prev.alive u && (F_prev.parent u).isNone
  have hrul_prev :
      IsRulingSet (G.induce {v : V | F_prev.alive v = true}) (phaseRadius b i)
        {q | isRootPrev q.1 = true} := by
    rw [isRulingSet_iff]
    intro v
    obtain ⟨q, hqp, hed⟩ := isRulingSet_iff.1 hinv.ruling v
    refine ⟨q, ?_, hed⟩
    have hqa : F_prev.alive q.1 = true := q.2
    have hqp' : F_prev.parent q.1 = none := hqp
    exact Bool.and_eq_true_iff.2 ⟨hqa, Option.isNone_iff_eq_none.2 hqp'⟩
  obtain ⟨hF₀_alive, hF₀_valid, _, hF₀_depth, hF₀_bfs⟩ :=
    bfsForest_properties G hid hRD hrul_prev
  change F₀.alive = F_prev.alive at hF₀_alive
  change ValidForest G F₀ at hF₀_valid
  change ∀ u, F_prev.alive u = true → F₀.depth u ≤ phaseRadius b i at hF₀_depth
  change ∀ u v, F_prev.alive u = true → F_prev.alive v = true → G.Adj u v →
      F₀.depth u ≤ F₀.depth v + 1 at hF₀_bfs
  -- Stage 1 (BFS):
  let y₀ := bfsProto.state G x D
  obtain ⟨hy₀_mf, hy₀_nd, hv_bfs⟩ := bfsProto_sim G hb hid hbits hF₀_alive hx
  change MatchesForest id F₀ y₀ at hy₀_mf
  change ∀ u, (y₀ u).ndColor = (x u).ndColor at hy₀_nd
  -- Depth bound for every intermediate forest `phaseForestSeq G b id i F₀ j` (`j ≤ t`):
  have hdep_seq : ∀ j ≤ t, ∀ u, (phaseForestSeq G b id i F₀ j).alive u = true →
      (phaseForestSeq G b id i F₀ j).depth u ≤ D := by
    intro j hj u hu
    have hrc := ruling_claim G b hid i hF₀_valid
      (fun w v hw hv hadj => hF₀_bfs w v (hF₀_alive ▸ hw) (hF₀_alive ▸ hv) hadj) j
    have hu0 : F_prev.alive u = true := by
      have := phaseForestSeq_alive_mono G b id i F₀ (Nat.zero_le j) hu
      rw [phaseForestSeq_zero, hF₀_alive] at this
      exact this
    have hd0 : F₀.depth u ≤ phaseRadius b i := hF₀_depth u hu0
    have hrad_le : phaseRadius b i + 2 * j ≤ D :=
      (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hj) _).trans
        (phaseRadius_add_two_phaseSteps_le hi)
    rcases (isRed_xor_isBlue id i (phaseForestSeq G b id i F₀ j) u).2 hu with hred | hblue
    · exact (hrc.2 u hred).trans (by omega)
    · rw [hrc.1 u hblue]; omega
  -- Stage 2: iterate `stepProto b i` `t = phaseSteps b` times.
  let I := iterEndo (fun _ => stepProto b i) (stepRounds b)
  have hSR_pos : 0 < stepRounds b := stepRounds_pos b
  have hstep_init : ∀ k : ℕ, ((fun _ : ℕ => stepProto b i) k).init = _root_.id := fun _ => rfl
  have hiter : ∀ j ≤ t,
      MatchesForest id (phaseForestSeq G b id i F₀ j) (I.state G y₀ (j * stepRounds b)) ∧
      (∀ u, (I.state G y₀ (j * stepRounds b) u).ndColor = (y₀ u).ndColor) ∧
      (∀ k < j, ∀ r < stepRounds b, ∀ v,
        ValidMsg b ((stepProto b i).send r
          ((stepProto b i).state G (I.state G y₀ (k * stepRounds b)) r v))) := by
    intro j hj
    induction j with
    | zero =>
      have hst0 : I.state G y₀ (0 * stepRounds b) = y₀ := by funext u; rw [Nat.zero_mul]; rfl
      refine ⟨?_, fun u => by rw [hst0], fun k hk => by omega⟩
      rw [hst0, phaseForestSeq_zero]
      exact hy₀_mf
    | succ j ih =>
      obtain ⟨ih_mf, ih_nd, ih_val⟩ := ih (by omega)
      have hFj_valid : ValidForest G (phaseForestSeq G b id i F₀ j) :=
        validForest_phaseForestSeq G b hid i hF₀_valid j
      have hFj_dep := hdep_seq j (by omega)
      have hFj1_dep : ∀ u, (stepForest G b id i (phaseForestSeq G b id i F₀ j)).alive u = true →
          (stepForest G b id i (phaseForestSeq G b id i F₀ j)).depth u ≤ D := by
        intro u hu
        have := hdep_seq (j + 1) hj u (by rw [phaseForestSeq_succ]; exact hu)
        rwa [phaseForestSeq_succ] at this
      obtain ⟨hnext_mf, hnext_nd, hnext_val⟩ :=
        stepProto_sim G hb hid hbits hFj_valid hFj_dep hFj1_dep ih_mf
      have hsucc_eq : ∀ u, I.state G y₀ ((j + 1) * stepRounds b) u =
          (stepProto b i).state G (I.state G y₀ (j * stepRounds b)) (stepRounds b) u :=
        fun u => iterEndo_state_succ_mul (fun _ => stepProto b i) hstep_init hSR_pos y₀ j u
      refine ⟨?_, fun u => by rw [hsucc_eq u, hnext_nd u, ih_nd u], ?_⟩
      · constructor
        · intro u; rw [hsucc_eq u]; exact hnext_mf.nodeId_eq u
        · intro u; rw [hsucc_eq u, phaseForestSeq_succ]; exact hnext_mf.alive_eq u
        · intro u hu
          rw [hsucc_eq u, phaseForestSeq_succ]
          exact hnext_mf.rootId_eq u (by rwa [phaseForestSeq_succ] at hu)
        · intro u hu
          rw [hsucc_eq u, phaseForestSeq_succ]
          exact hnext_mf.parentId_eq u (by rwa [phaseForestSeq_succ] at hu)
        · intro u hu
          rw [hsucc_eq u, phaseForestSeq_succ]
          exact hnext_mf.depth_eq u (by rwa [phaseForestSeq_succ] at hu)
      · intro k hk r hr v
        by_cases hkj : k < j
        · exact ih_val k hkj r hr v
        · have hkeq : k = j := by omega
          subst hkeq
          exact hnext_val r hr v
  obtain ⟨ht_mf, ht_nd, ht_val⟩ := hiter t le_rfl
  have hv_iter : ∀ r < t * stepRounds b, ∀ v,
      ValidMsg b (I.send r (I.state G y₀ r v)) :=
    iterEndo_send_valid (fun _ => stepProto b i) hstep_init hSR_pos y₀ ht_val
  have hst_eq : ∀ u, (phaseProto b i).state G x (phaseRounds b) u =
      I.state G y₀ (t * stepRounds b) u :=
    fun u => seqEndo_state_add bfsProto rfl D I rfl x (t * stepRounds b) u
  have hv_all : ∀ r < phaseRounds b, ∀ v,
      ValidMsg b ((phaseProto b i).send r ((phaseProto b i).state G x r v)) :=
    seqEndo_send_valid bfsProto I rfl rfl x hv_bfs hv_iter
  refine ⟨?_, fun u => by rw [hst_eq u, ht_nd u, hy₀_nd u], hv_all⟩
  exact ⟨fun u => by rw [hst_eq u]; exact ht_mf.nodeId_eq u,
    fun u => by rw [hst_eq u]; exact ht_mf.alive_eq u,
    fun u hu => by rw [hst_eq u]; exact ht_mf.rootId_eq u hu,
    fun u hu => by rw [hst_eq u]; exact ht_mf.parentId_eq u hu,
    fun u hu => by rw [hst_eq u]; exact ht_mf.depth_eq u hu⟩

/-- Running `clusteringEndo b` for `clusteringRounds b` rounds from a state matching
`initForest active` produces a state matching `runPhases G b id active b`, preserves `ndColor`,
and sends only `ValidMsg b` messages (for every `b : ℕ`, including `b = 0`). -/
theorem clusteringEndo_sim {b : ℕ} {id : V → ℕ} (hid : Function.Injective id)
    (hbits : ∀ v, id v < 2 ^ b) (active : V → Bool) {x : V → ClusterNodeState}
    (hx : MatchesForest id (initForest active) x) :
    let st := (clusteringEndo b).state G x (clusteringRounds b)
    MatchesForest id (runPhases G b id active b) st ∧
    (∀ u, (st u).ndColor = (x u).ndColor) ∧
    (∀ r < clusteringRounds b, ∀ v,
      ValidMsg b ((clusteringEndo b).send r ((clusteringEndo b).state G x r v))) := by
  by_cases hb0 : b = 0
  · subst hb0
    have h0 : clusteringRounds 0 = 0 := clusteringRounds_zero
    have hst0 : (clusteringEndo 0).state G x (clusteringRounds 0) = x := by
      funext u; rw [h0]; rfl
    refine ⟨?_, fun u => by rw [hst0], fun r hr => by rw [clusteringRounds_zero] at hr; omega⟩
    rw [hst0, runPhases_zero]
    exact hx
  · have hb : 1 ≤ b := by omega
    have hcard : Fintype.card V ≤ 2 ^ b := card_le_two_pow_of_id hid hbits
    have hPR_pos : 0 < phaseRounds b := phaseRounds_pos hb
    have hphase_init : ∀ i : ℕ, (phaseProto b i).init = _root_.id := fun _ => rfl
    have hiter : ∀ m ≤ b,
        MatchesForest id (runPhases G b id active m)
          ((clusteringEndo b).state G x (m * phaseRounds b)) ∧
        (∀ u, ((clusteringEndo b).state G x (m * phaseRounds b) u).ndColor = (x u).ndColor) ∧
        (∀ k < m, ∀ r < phaseRounds b, ∀ v,
          ValidMsg b ((phaseProto b k).send r
            ((phaseProto b k).state G ((clusteringEndo b).state G x (k * phaseRounds b)) r v))) :=
      by
      intro m hm
      induction m with
      | zero =>
        refine ⟨?_, fun u => by rw [Nat.zero_mul]; rfl, fun k hk => by omega⟩
        have hst0 : (clusteringEndo b).state G x (0 * phaseRounds b) = x := by
          funext u; rw [Nat.zero_mul]; rfl
        rw [hst0, runPhases_zero]
        exact hx
      | succ m ih =>
        obtain ⟨ih_mf, ih_nd, ih_val⟩ := ih (by omega)
        have hinv_m : PhaseInvariants G b id active m (runPhases G b id active m) :=
          runPhases_invariants G hid hcard active m (by omega)
        obtain ⟨hnext_mf, hnext_nd, hnext_val⟩ :=
          phaseProto_sim G hb (by omega : m < b) hid hbits hinv_m ih_mf
        have hsucc_eq : ∀ u, (clusteringEndo b).state G x ((m + 1) * phaseRounds b) u =
            (phaseProto b m).state G ((clusteringEndo b).state G x (m * phaseRounds b))
              (phaseRounds b) u :=
          fun u => iterEndo_state_succ_mul (fun i => phaseProto b i) hphase_init hPR_pos x m u
        refine ⟨?_, fun u => by rw [hsucc_eq u, hnext_nd u, ih_nd u], ?_⟩
        · constructor
          · intro u; rw [hsucc_eq u]; exact hnext_mf.nodeId_eq u
          · intro u; rw [hsucc_eq u, runPhases_succ]; exact hnext_mf.alive_eq u
          · intro u hu
            rw [hsucc_eq u, runPhases_succ]
            exact hnext_mf.rootId_eq u (by rwa [runPhases_succ] at hu)
          · intro u hu
            rw [hsucc_eq u, runPhases_succ]
            exact hnext_mf.parentId_eq u (by rwa [runPhases_succ] at hu)
          · intro u hu
            rw [hsucc_eq u, runPhases_succ]
            exact hnext_mf.depth_eq u (by rwa [runPhases_succ] at hu)
        · intro k hk r hr v
          by_cases hkm : k < m
          · exact ih_val k hkm r hr v
          · have hkeq : k = m := by omega
            subst hkeq
            exact hnext_val r hr v
    obtain ⟨hb_mf, hb_nd, hb_val⟩ := hiter b le_rfl
    have hv_all : ∀ r < clusteringRounds b, ∀ v,
        ValidMsg b ((clusteringEndo b).send r ((clusteringEndo b).state G x r v)) :=
      iterEndo_send_valid (fun i => phaseProto b i) hphase_init hPR_pos x hb_val
    exact ⟨hb_mf, hb_nd, hv_all⟩

omit [DecidableEq V] in
private theorem clusteringProtoRaw_state_eq (b : ℕ) (x : V → ℕ × Bool) (r : ℕ) (u : V) :
    (clusteringProtoRaw b).state G x r u =
      (clusteringEndo b).state G (fun v => initNodeState (x v)) r u := by
  induction r generalizing u with
  | zero => rfl
  | succ r ih =>
    rw [BroadcastProtocol.state_succ, BroadcastProtocol.state_succ]
    change (clusteringEndo b).recv r ((clusteringProtoRaw b).state G x r u)
      ((G.neighborFinset u).val.map fun w =>
        (clusteringEndo b).send r ((clusteringProtoRaw b).state G x r w)) = _
    rw [ih u]
    congr 1
    exact Multiset.map_congr rfl fun w _ => by rw [ih w]

/-- The bandwidth-bounded `BitVec (5 b + 10)` clustering protocol `clusteringProto b` computes the
exact combinatorial clustering output `forestOutput id (runPhases G b id active b)` in
`clusteringRounds b` rounds. -/
theorem clusteringProto_run (b : ℕ) {id : V → ℕ} (hid : Function.Injective id)
    (hbits : ∀ v, id v < 2 ^ b) (active : V → Bool) (u : V) :
    (clusteringProto b).run G (fun v => (id v, active v)) (clusteringRounds b) u =
      forestOutput id (runPhases G b id active b) u := by
  let x₀ : V → ClusterNodeState := fun v => initNodeState (id v, active v)
  have hx₀ : MatchesForest id (initForest active) x₀ :=
    ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  obtain ⟨hmf, _, hvalid⟩ := clusteringEndo_sim G hid hbits active hx₀
  have hvalid_raw : ∀ r' < clusteringRounds b, ∀ v,
      ValidMsg b ((clusteringProtoRaw b).send r'
        ((clusteringProtoRaw b).state G (fun w => (id w, active w)) r' v)) := by
    intro r' hr' v
    change ValidMsg b ((clusteringEndo b).send r'
      ((clusteringProtoRaw b).state G (fun w => (id w, active w)) r' v))
    rw [clusteringProtoRaw_state_eq]
    exact hvalid r' hr' v
  rw [clusteringProto_run_eq_raw G b (fun v => (id v, active v)) (clusteringRounds b) hvalid_raw u,
    BroadcastProtocol.run]
  change (if ((clusteringProtoRaw b).state G (fun v => (id v, active v))
      (clusteringRounds b) u).alive then
    some ((clusteringProtoRaw b).state G (fun v => (id v, active v))
      (clusteringRounds b) u).rootId else none) = _
  rw [clusteringProtoRaw_state_eq, hmf.alive_eq u]
  cases ha : (runPhases G b id active b).alive u with
  | false => exact (forestOutput_of_not_alive ha).symm
  | true =>
    rw [forestOutput_of_alive ha]
    simp only [↓reduceIte]
    rw [hmf.rootId_eq u ha]

/-- Full-graph corollary for `clusteringProtoOfId b` (with all vertices active). -/
theorem clusteringProtoOfId_run (b : ℕ) {id : V → ℕ} (hid : Function.Injective id)
    (hbits : ∀ v, id v < 2 ^ b) (u : V) :
    (clusteringProtoOfId b).run G id (clusteringRounds b) u =
      forestOutput id (runPhases G b id (fun _ => true) b) u := by
  rw [clusteringProtoOfId_run_eq_clusteringProto]
  exact clusteringProto_run G b hid hbits (fun _ => true) u

/-! ### Iterated network-decomposition protocol simulation (`ndProto`) -/

/-- Uncolored vertex mask after `k` clustering iterations of network decomposition. -/
private noncomputable def ndUncolored (b : ℕ) (id : V → ℕ) : ℕ → V → Bool
  | 0, _ => true
  | k + 1, v => ndUncolored b id k v && !(runPhases G b id (ndUncolored b id k) b).alive v

/-- Partial network-decomposition color assignment after `k` iterations. -/
private noncomputable def ndColorOf (b : ℕ) (id : V → ℕ) : ℕ → V → Option ℕ
  | 0, _ => none
  | k + 1, v =>
    match ndColorOf b id k v with
    | some c => some c
    | none => if (runPhases G b id (ndUncolored G b id k) b).alive v then some k else none

omit [DecidableEq V] in
private theorem ndProtoRaw_state_eq (b : ℕ) (id : V → ℕ) (r : ℕ) (u : V) :
    (ndProtoRaw b).state G id r u =
      (iterEndo (ndIterProto b) (clusteringRounds b + 1)).state G
        (fun v => initNodeState (id v, true)) r u := by
  induction r generalizing u with
  | zero => rfl
  | succ r ih =>
    rw [BroadcastProtocol.state_succ, BroadcastProtocol.state_succ]
    change (iterEndo (ndIterProto b) (clusteringRounds b + 1)).recv r
      ((ndProtoRaw b).state G id r u)
      ((G.neighborFinset u).val.map fun w =>
        (iterEndo (ndIterProto b) (clusteringRounds b + 1)).send r
          ((ndProtoRaw b).state G id r w)) = _
    rw [ih u]
    congr 1
    exact Multiset.map_congr rfl fun w _ => by rw [ih w]

/-- One finalization round `ndFinalizeRound k` updates `ndColor` and resets uncolored vertices to
`initForest` of the remaining uncolored subset. -/
private theorem ndFinalizeRound_sim {b k : ℕ} {id : V → ℕ}
    {U : V → Bool} {col : V → Option ℕ} {y : V → ClusterNodeState}
    (hy_mf : MatchesForest id (runPhases G b id U b) y)
    (hy_col : ∀ u, (y u).ndColor = col u)
    (hnone_iff : ∀ u, col u = none ↔ U u = true) :
    let F := runPhases G b id U b
    let U' : V → Bool := fun v => U v && !F.alive v
    let col' : V → Option ℕ := fun v =>
      match col v with
      | some c => some c
      | none => if F.alive v then some k else none
    let z := (ndFinalizeRound k).state G y 1
    MatchesForest id (initForest U') z ∧
    (∀ u, (z u).ndColor = col' u) ∧
    (∀ r < 1, ∀ v,
      ValidMsg b ((ndFinalizeRound k).send r ((ndFinalizeRound k).state G y r v))) := by
  let F := runPhases G b id U b
  let U' : V → Bool := fun v => U v && !F.alive v
  have hz_eq : ∀ u, (ndFinalizeRound k).state G y 1 u =
      match col u with
      | some c => { y u with alive := false, inTree := false, ndColor := some c }
      | none =>
        if F.alive u then { y u with alive := false, inTree := false, ndColor := some k }
        else
          { y u with
            alive := true
            inTree := true
            rootId := id u
            parentId := none
            depth := 0
            ndColor := none } := by
    intro u
    change (ndFinalizeRound k).recv 0 (y u) _ = _
    change (match (y u).ndColor with
      | some c => { y u with alive := false, inTree := false, ndColor := some c }
      | none =>
        if (y u).alive then { y u with alive := false, inTree := false, ndColor := some k }
        else
          { y u with
            alive := true
            inTree := true
            rootId := (y u).nodeId
            parentId := none
            depth := 0
            ndColor := none }) = _
    rw [hy_col u, hy_mf.alive_eq u]
    cases col u with
    | some c => rfl
    | none =>
      cases F.alive u with
      | true => rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, hy_mf.nodeId_eq u]
  refine ⟨?_, ?_, fun _ _ _ => by trivial⟩
  · constructor
    · intro u
      rw [hz_eq u]
      cases col u with
      | some _ => exact hy_mf.nodeId_eq u
      | none => cases F.alive u <;> exact hy_mf.nodeId_eq u
    · intro u
      rw [hz_eq u]
      cases hc : col u with
      | some c =>
        have hUf : U u = false := Bool.eq_false_iff.2 fun h => by
          rw [(hnone_iff u).2 h] at hc; cases hc
        simp only [initForest_alive, hUf, Bool.false_and]
      | none =>
        have hUt : U u = true := (hnone_iff u).1 hc
        cases ha : F.alive u <;>
          simp only [initForest_alive, F, hUt, ha, Bool.true_and, Bool.not_true,
            Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    · intro u hu
      rw [hz_eq u]
      have hU' : U u = true ∧ F.alive u = false := by
        have := Bool.and_eq_true_iff.1 hu
        exact ⟨this.1, (Bool.not_eq_true' _).mp this.2⟩
      have hc : col u = none := (hnone_iff u).2 hU'.1
      rw [hc, hU'.2]; rfl
    · intro u hu
      rw [hz_eq u]
      have hU' : U u = true ∧ F.alive u = false := by
        have := Bool.and_eq_true_iff.1 hu
        exact ⟨this.1, (Bool.not_eq_true' _).mp this.2⟩
      have hc : col u = none := (hnone_iff u).2 hU'.1
      rw [hc, hU'.2]; rfl
    · intro u hu
      rw [hz_eq u]
      have hU' : U u = true ∧ F.alive u = false := by
        have := Bool.and_eq_true_iff.1 hu
        exact ⟨this.1, (Bool.not_eq_true' _).mp this.2⟩
      have hc : col u = none := (hnone_iff u).2 hU'.1
      rw [hc, hU'.2]; rfl
  · intro u
    rw [hz_eq u]
    dsimp only
    cases hc : col u with
    | some c => rfl
    | none =>
      cases F.alive u <;> simp

omit [DecidableEq V] in
/-- The bandwidth-bounded `BitVec (5 b + 10)` network-decomposition protocol `ndProto b` produces
a valid `(b + 1)`-color network decomposition of strong diameter at most `8 b³` in `ndRounds b`
CONGEST rounds (for every `b : ℕ`, including `b = 0`). -/
theorem ndProto_isNetworkDecomposition (b : ℕ) {id : V → ℕ} (hid : Function.Injective id)
    (hbits : ∀ v, id v < 2 ^ b) :
    IsNetworkDecomposition G (b + 1) (8 * b ^ 3) ((ndProto b).run G id (ndRounds b)) := by
  classical
  have hcard : Fintype.card V ≤ 2 ^ b := card_le_two_pow_of_id hid hbits
  let T := clusteringRounds b + 1
  have hT_pos : 0 < T := Nat.succ_pos _
  let ndIter := iterEndo (ndIterProto b) T
  let x₀ : V → ClusterNodeState := fun v => initNodeState (id v, true)
  have hndIter_init : ∀ k : ℕ, (ndIterProto b k).init = _root_.id := fun _ => rfl
  have hinv : ∀ k,
      MatchesForest id (initForest (ndUncolored G b id k)) (ndIter.state G x₀ (k * T)) ∧
      (∀ u, (ndIter.state G x₀ (k * T) u).ndColor = ndColorOf G b id k u) ∧
      (∀ u, ndColorOf G b id k u = none ↔ ndUncolored G b id k u = true) ∧
      (∀ u c, ndColorOf G b id k u = some c → c < k) ∧
      2 ^ k * (Finset.univ.filter fun v => ndUncolored G b id k v = true).card ≤ Fintype.card V ∧
      (∀ c < k, {v : V | ndColorOf G b id k v = some c} =
        {v : V | (runPhases G b id (ndUncolored G b id c) b).alive v = true}) ∧
      (∀ j < k, ∀ r < T, ∀ v,
        ValidMsg b ((ndIterProto b j).send r
          ((ndIterProto b j).state G (ndIter.state G x₀ (j * T)) r v))) := by
    intro k
    induction k with
    | zero =>
      have hst0 : ndIter.state G x₀ (0 * T) = x₀ := by funext u; rw [Nat.zero_mul]; rfl
      refine ⟨?_, fun u => by rw [hst0]; rfl, fun _ => by simp [ndColorOf, ndUncolored],
        (fun _ _ h => by cases h), by simp [ndUncolored], fun _ hc => by omega,
        fun _ hj => by omega⟩
      rw [hst0]
      exact ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
    | succ k ih =>
      obtain ⟨ih_mf, ih_col, ih_none, ih_lt, ih_card, ih_cls, ih_val⟩ := ih
      let st_k := ndIter.state G x₀ (k * T)
      obtain ⟨hFk_sub, hFk_half, _⟩ :=
        runPhases_isLowDiameterClustering G b hid hbits (ndUncolored G b id k)
      -- Clustering phase of iteration `k`:
      obtain ⟨hy_mf, hy_nd, hv_cl⟩ :=
        clusteringEndo_sim G hid hbits (ndUncolored G b id k) ih_mf
      let y := (clusteringEndo b).state G st_k (clusteringRounds b)
      have hy_col : ∀ u, (y u).ndColor = ndColorOf G b id k u := fun u =>
        (hy_nd u).trans (ih_col u)
      -- Finalization round of iteration `k`:
      obtain ⟨hz_mf, hz_col, hv_fin⟩ :=
        ndFinalizeRound_sim G (k := k) hy_mf hy_col ih_none
      have hsucc_eq : ∀ u, ndIter.state G x₀ ((k + 1) * T) u =
          (ndFinalizeRound k).state G y 1 u := fun u => by
        rw [iterEndo_state_succ_mul (ndIterProto b) hndIter_init hT_pos x₀ k u]
        exact seqEndo_state_add (clusteringEndo b) rfl (clusteringRounds b)
          (ndFinalizeRound k) rfl st_k 1 u
      have hv_k : ∀ r < T, ∀ v,
          ValidMsg b ((ndIterProto b k).send r ((ndIterProto b k).state G st_k r v)) :=
        seqEndo_send_valid (clusteringEndo b) (ndFinalizeRound k) rfl rfl st_k hv_cl hv_fin
      -- Cardinality halving bound:
      have hcard_next :
          2 ^ (k + 1) * (Finset.univ.filter fun v => ndUncolored G b id (k + 1) v = true).card ≤
            Fintype.card V := by
        let Sk := Finset.univ.filter fun v => ndUncolored G b id k v = true
        let Sk1 := Finset.univ.filter fun v => ndUncolored G b id (k + 1) v = true
        let Ak := (runPhases G b id (ndUncolored G b id k) b).aliveFinset
        have hsub : Ak ⊆ Sk := by
          intro v hv
          rw [ForestState.mem_aliveFinset] at hv
          simp only [Sk, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hFk_sub v hv
        have hsdiff : Sk1 = Sk \ Ak := by
          ext v
          simp only [Sk1, Sk, Ak, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
            ForestState.mem_aliveFinset, ndUncolored, Bool.and_eq_true_iff, Bool.not_eq_true',
            Bool.not_eq_true]
        have hle_half : 2 * Sk1.card ≤ Sk.card := by
          rw [hsdiff, Finset.card_sdiff, Finset.inter_eq_left.2 hsub]
          have hcard_le : Ak.card ≤ Sk.card := Finset.card_le_card hsub
          change Sk.card ≤ 2 * Ak.card at hFk_half
          omega
        calc
          2 ^ (k + 1) * Sk1.card = 2 ^ k * (2 * Sk1.card) := by ring
          _ ≤ 2 ^ k * Sk.card := Nat.mul_le_mul_left _ hle_half
          _ ≤ Fintype.card V := ih_card
      refine ⟨?_, fun u => by rw [hsucc_eq u]; exact hz_col u, ?_, ?_, hcard_next, ?_, ?_⟩
      · constructor
        · intro u; rw [hsucc_eq u]; exact hz_mf.nodeId_eq u
        · intro u; rw [hsucc_eq u]; exact hz_mf.alive_eq u
        · intro u hu; rw [hsucc_eq u]; exact hz_mf.rootId_eq u hu
        · intro u hu; rw [hsucc_eq u]; exact hz_mf.parentId_eq u hu
        · intro u hu; rw [hsucc_eq u]; exact hz_mf.depth_eq u hu
      · intro u
        simp only [ndColorOf, ndUncolored]
        cases hc : ndColorOf G b id k u with
        | some c =>
          have hUf : ndUncolored G b id k u = false := Bool.eq_false_iff.2 fun h => by
            rw [(ih_none u).2 h] at hc; cases hc
          simp [hUf]
        | none =>
          have hUt : ndUncolored G b id k u = true := (ih_none u).1 hc
          cases ha : (runPhases G b id (ndUncolored G b id k) b).alive u <;> simp [hUt]
      · intro u c hc
        simp only [ndColorOf] at hc
        cases hprev : ndColorOf G b id k u with
        | some c' =>
          rw [hprev] at hc
          have heq : c' = c := Option.some.inj hc
          subst heq
          exact Nat.lt_succ_of_lt (ih_lt u c' hprev)
        | none =>
          rw [hprev] at hc
          cases ha : (runPhases G b id (ndUncolored G b id k) b).alive u with
          | false => simp [ha] at hc
          | true =>
            simp only [ha, ↓reduceIte, Option.some.injEq] at hc
            omega
      · intro c hc
        by_cases hck : c < k
        · rw [← ih_cls c hck]
          ext v
          simp only [Set.mem_ofPred_eq, ndColorOf]
          cases hprev : ndColorOf G b id k v with
          | some c' => rfl
          | none =>
            cases ha : (runPhases G b id (ndUncolored G b id k) b).alive v with
            | false => simp
            | true =>
              simp only [↓reduceIte, Option.some.injEq, reduceCtorEq, iff_false]
              omega
        · have hck_eq : c = k := by omega
          subst c
          ext v
          simp only [Set.mem_ofPred_eq, ndColorOf]
          cases hprev : ndColorOf G b id k v with
          | some c' =>
            have hlt' : c' < k := ih_lt v c' hprev
            have hUf : ndUncolored G b id k v = false := Bool.eq_false_iff.2 fun h => by
              rw [(ih_none v).2 h] at hprev; cases hprev
            have haf : (runPhases G b id (ndUncolored G b id k) b).alive v = false :=
              Bool.eq_false_iff.2 fun h => by
                have := hFk_sub v h
                rw [hUf] at this; cases this
            simp only [Option.some.injEq, haf, Bool.false_eq_true, iff_false]
            omega
          | none =>
            cases ha : (runPhases G b id (ndUncolored G b id k) b).alive v <;> simp
      · intro j hj r hr v
        by_cases hjk : j < k
        · exact ih_val j hjk r hr v
        · have hjeq : j = k := by omega
          subst hjeq
          exact hv_k r hr v
  obtain ⟨_, hcol_end, hnone_end, hlt_end, hcard_end, hcls_end, hval_blocks⟩ := hinv (b + 1)
  have hvalid_all : ∀ r < ndRounds b, ∀ v,
      ValidMsg b (ndIter.send r (ndIter.state G x₀ r v)) :=
    iterEndo_send_valid (ndIterProto b) hndIter_init hT_pos x₀ hval_blocks
  -- Every vertex is colored after `b + 1` iterations because `2^(b + 1) * |U_{b+1}| ≤ |V| ≤ 2^b`.
  have hall_colored : ∀ u, ndUncolored G b id (b + 1) u = false := by
    have hzero : (Finset.univ.filter fun v => ndUncolored G b id (b + 1) v = true).card = 0 := by
      have hpow : 2 ^ b < 2 ^ (b + 1) := two_pow_lt_two_pow_succ b
      by_contra hne
      have hpos : 1 ≤ (Finset.univ.filter fun v => ndUncolored G b id (b + 1) v = true).card :=
        Nat.pos_of_ne_zero hne
      have hge : 2 ^ (b + 1) ≤
          2 ^ (b + 1) * (Finset.univ.filter fun v => ndUncolored G b id (b + 1) v = true).card :=
        Nat.le_mul_of_pos_right _ hpos
      omega
    intro u
    by_contra hne
    have ht : ndUncolored G b id (b + 1) u = true := Bool.eq_true_of_not_eq_false hne
    have hmem : u ∈ Finset.univ.filter fun v => ndUncolored G b id (b + 1) v = true := by
      simp [ht]
    have hpos : 0 < (Finset.univ.filter fun v => ndUncolored G b id (b + 1) v = true).card :=
      Finset.card_pos.2 ⟨u, hmem⟩
    omega
  -- Transport output through `ndProto_run_eq_raw`.
  have hvalid_raw : ∀ r' < ndRounds b, ∀ v,
      ValidMsg b ((ndProtoRaw b).send r' ((ndProtoRaw b).state G id r' v)) := by
    intro r' hr' v
    change ValidMsg b (ndIter.send r' ((ndProtoRaw b).state G id r' v))
    rw [ndProtoRaw_state_eq]
    exact hvalid_all r' hr' v
  have hrun_eq : ∀ u (c : Fin (b + 1)),
      (ndProto b).run G id (ndRounds b) u = c ↔ ndColorOf G b id (b + 1) u = some c.1 := by
    intro u c
    rw [ndProto_run_eq_raw G b id (ndRounds b) hvalid_raw u, BroadcastProtocol.run]
    change (match ((ndProtoRaw b).state G id (ndRounds b) u).ndColor with
      | some k => if h : k < b + 1 then ⟨k, h⟩ else ⟨0, Nat.zero_lt_succ b⟩
      | none => ⟨0, Nat.zero_lt_succ b⟩) = c ↔ _
    rw [ndProtoRaw_state_eq]
    change (match (ndIter.state G x₀ ((b + 1) * T) u).ndColor with
      | some k => if h : k < b + 1 then ⟨k, h⟩ else ⟨0, Nat.zero_lt_succ b⟩
      | none => ⟨0, Nat.zero_lt_succ b⟩) = c ↔ _
    rw [hcol_end u]
    cases hc : ndColorOf G b id (b + 1) u with
    | none =>
      have ht := (hnone_end u).1 hc
      rw [hall_colored u] at ht; cases ht
    | some k =>
      have hk : k < b + 1 := hlt_end u k hc
      dsimp only
      rw [dite_eq_left hk]
      simp [Fin.ext_iff]
  -- Each color class `c : Fin (b + 1)` equals the clustered subset of iteration `c.1`.
  rw [isNetworkDecomposition_iff]
  intro c
  have hset_eq : {v : V | (ndProto b).run G id (ndRounds b) v = c} =
      ⋃₀ clustersOfOutput (forestOutput id (runPhases G b id (ndUncolored G b id c.1) b)) := by
    rw [sUnion_clustersOfOutput]
    ext v
    simp only [Set.mem_ofPred_eq, hrun_eq v c]
    have hmem : v ∈ {w : V | ndColorOf G b id (b + 1) w = some c.1} ↔
        v ∈ {w : V | (runPhases G b id (ndUncolored G b id c.1) b).alive w = true} := by
      rw [hcls_end c.1 c.2]
    simp only [Set.mem_ofPred_eq] at hmem
    rw [hmem, forestOutput_isSome]
  have hcl := (runPhases_isLowDiameterClustering G b hid hbits (ndUncolored G b id c.1)).2.2
  exact isLowDiameterClustering_inducedComponents_of_clustering hcl hset_eq.symm

end FullSims

end Papers.arxiv_2210_11784
