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

public import Papers.arxiv_2210_11784.CongestMsg
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Multiset Aggregation Bridges and BFS Stage CONGEST Simulation

Reusable multiset-aggregation bridges, `seqEndo` / `iterEndo` message-validity combinators, and the
exact state-simulation and `ValidMsg` proof for Stage 1 (`bfsProto`) of `CongestMsg.lean`.

## Main results

* `Papers.arxiv_2210_11784.foldMinPair_map_ite_pair`, `sumPairsFor_map_fn`,
  `sumTripleFst_map_fn`, `sumTripleSnd_map_fn`, `fold_pickMinPair_unique_some`: exact bridges
  between neighbor-multiset message folds/sums and `Finset` combinators.
* `Papers.arxiv_2210_11784.seqEndo_send_valid`, `iterEndo_send_valid`: composition lemmas for
  `ValidMsg b` across sequential and iterated endomorphism protocols.
* `Papers.arxiv_2210_11784.bfsProto_sim`: `D`-round `bfsProto` computes
  `phaseInitForest G b id F_prev` while preserving `ndColor` and sending only `ValidMsg b` messages.
-/

public section

namespace Papers.arxiv_2210_11784

open Cslib.Distributed.LocalGraph

/-! ### Reusable multiset-aggregation and `seqEndo` / `iterEndo` validity helpers -/

/-- Local commutativity instance for `pickMinPair`. -/
local instance instStdCommutativePickMinPairSim : Std.Commutative pickMinPair :=
  ⟨pickMinPair_comm⟩

/-- Local associativity instance for `pickMinPair`. -/
local instance instStdAssociativePickMinPairSim : Std.Associative pickMinPair :=
  ⟨pickMinPair_assoc⟩

/-- Folding `pickMinPair` over `s.val.map f` ignores elements mapped to `none`. -/
theorem fold_pickMinPair_filter_some {V : Type*} (s : Finset V) (p : V → Bool)
    (g : V → ℕ × ℕ) :
    (s.val.map fun w => if p w then some (g w) else none).fold pickMinPair none =
      ((s.filter fun w => p w = true).val.map fun w => some (g w)).fold pickMinPair none := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.filter_insert]
    cases hpa : p a with
    | false =>
      simp only [hpa, Bool.false_eq_true, ↓reduceIte, Finset.insert_val_of_notMem ha,
        Multiset.map_cons, Multiset.fold_cons_left, pickMinPair_none_left]
      exact ih
    | true =>
      have ha' : a ∉ t.filter fun w => p w = true := fun h => ha (Finset.mem_filter.1 h).1
      simp only [hpa, ↓reduceIte, Finset.insert_val_of_notMem ha, Finset.insert_val_of_notMem ha',
        Multiset.map_cons, Multiset.fold_cons_left]
      rw [ih]

/-- Generic bridge from `foldMinPair` on a neighbor-mapped `ClusterMsg` multiset to `minById`. -/
theorem foldMinPair_map_ite_pair {V : Type*} {id : V → ℕ} (hid : Function.Injective id)
    (s : Finset V) (p : V → Bool) (rootOf : V → ℕ) :
    foldMinPair (s.val.map fun w => if p w then ClusterMsg.pair (rootOf w) (id w) else .silent) =
      (minById id (s.filter fun w => p w = true)).map fun w => (rootOf w, id w) := by
  rw [foldMinPair_eq_fold, Multiset.map_map]
  have hfn : (extractPair ∘ fun w => if p w then ClusterMsg.pair (rootOf w) (id w) else .silent) =
      fun w => if p w then some (rootOf w, id w) else none := by
    funext w
    cases hpw : p w <;>
      simp only [Function.comp_apply, hpw, Bool.false_eq_true, ↓reduceIte, extractPair_pair,
        extractPair_silent]
  rw [hfn, fold_pickMinPair_filter_some, fold_pickMinPair_map_eq_minById hid]

/-- Generic bridge from `sumPairsFor` on a neighbor-mapped `ClusterMsg` multiset to `Finset.sum`. -/
theorem sumPairsFor_map_fn {V : Type*} (s : Finset V) (a : ℕ) (f : V → ClusterMsg)
    (p : V → Bool) (target val : V → ℕ)
    (hf : ∀ w ∈ s, f w = if p w then ClusterMsg.pair (target w) (val w) else .silent) :
    sumPairsFor a (s.val.map f) =
      ∑ w ∈ s.filter fun w => p w = true ∧ target w = a, val w := by
  rw [sumPairsFor_map]
  have hcongr :
      Multiset.map
        (fun w => match f w with | .pair x c => if x = a then c else 0 | _ => 0) s.val =
      Multiset.map (fun w => if p w = true ∧ target w = a then val w else 0) s.val := by
    refine Multiset.map_congr rfl fun w hw => ?_
    rw [hf w hw]
    cases p w <;> simp
  refine (congrArg Multiset.sum hcongr).trans ?_
  change ∑ w ∈ s, (if p w = true ∧ target w = a then val w else 0) = _
  rw [Finset.sum_filter]

/-- Generic bridge from `sumTripleFst` on a neighbor-mapped `ClusterMsg` multiset to `Finset.sum`.
-/
theorem sumTripleFst_map_fn {V : Type*} (s : Finset V) (a : ℕ) (f : V → ClusterMsg)
    (p : V → Bool) (target v1 v2 : V → ℕ)
    (hf : ∀ w ∈ s, f w = if p w then ClusterMsg.triple (target w) (v1 w) (v2 w) else .silent) :
    sumTripleFst a (s.val.map f) =
      ∑ w ∈ s.filter fun w => p w = true ∧ target w = a, v1 w := by
  rw [sumTripleFst_map]
  have hcongr :
      Multiset.map
        (fun w => match f w with | .triple x c _ => if x = a then c else 0 | _ => 0) s.val =
      Multiset.map (fun w => if p w = true ∧ target w = a then v1 w else 0) s.val := by
    refine Multiset.map_congr rfl fun w hw => ?_
    rw [hf w hw]
    cases p w <;> simp
  refine (congrArg Multiset.sum hcongr).trans ?_
  change ∑ w ∈ s, (if p w = true ∧ target w = a then v1 w else 0) = _
  rw [Finset.sum_filter]

/-- Generic bridge from `sumTripleSnd` on a neighbor-mapped `ClusterMsg` multiset to `Finset.sum`.
-/
theorem sumTripleSnd_map_fn {V : Type*} (s : Finset V) (a : ℕ) (f : V → ClusterMsg)
    (p : V → Bool) (target v1 v2 : V → ℕ)
    (hf : ∀ w ∈ s, f w = if p w then ClusterMsg.triple (target w) (v1 w) (v2 w) else .silent) :
    sumTripleSnd a (s.val.map f) =
      ∑ w ∈ s.filter fun w => p w = true ∧ target w = a, v2 w := by
  rw [sumTripleSnd_map]
  have hcongr :
      Multiset.map
        (fun w => match f w with | .triple x _ d => if x = a then d else 0 | _ => 0) s.val =
      Multiset.map (fun w => if p w = true ∧ target w = a then v2 w else 0) s.val := by
    refine Multiset.map_congr rfl fun w hw => ?_
    rw [hf w hw]
    cases p w <;> simp
  refine (congrArg Multiset.sum hcongr).trans ?_
  change ∑ w ∈ s, (if p w = true ∧ target w = a then v2 w else 0) = _
  rw [Finset.sum_filter]

/-- Folding `pickMinPair` when a unique element of `s` maps to `some p` and all others map to
`none`. -/
theorem fold_pickMinPair_unique_some {V : Type*} (s : Finset V) {w₀ : V} (hw₀ : w₀ ∈ s)
    (f : V → Option (ℕ × ℕ)) {p : ℕ × ℕ} (hf₀ : f w₀ = some p)
    (hother : ∀ w ∈ s, w ≠ w₀ → f w = none) :
    (s.val.map f).fold pickMinPair none = some p := by
  classical
  have hdecomp : s.val = w₀ ::ₘ (s.erase w₀).val := by
    have hins : insert w₀ (s.erase w₀) = s := Finset.insert_erase hw₀
    have hnot : w₀ ∉ s.erase w₀ := Finset.notMem_erase w₀ s
    conv_lhs => rw [← hins]
    exact Finset.insert_val_of_notMem hnot
  rw [hdecomp, Multiset.map_cons, Multiset.fold_cons_left, hf₀]
  have hrest : ((s.erase w₀).val.map f).fold pickMinPair none = none := by
    rw [fold_pickMinPair_eq_none]
    intro x hx
    obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hx
    have hwe := Finset.mem_erase.1 hw
    exact hother w hwe.2 hwe.1
  rw [hrest, pickMinPair_none_right]

private theorem seqEndo_send {S M : Type*}
    (A B : BroadcastProtocol S S M S) (t r : ℕ) (s : S) :
    (seqEndo A t B).send r s = if r < t then A.send r s else B.send (r - t) s := by rfl

private theorem iterEndo_send {S M : Type*}
    (P : ℕ → BroadcastProtocol S S M S) (T r : ℕ) (s : S) :
    (iterEndo P T).send r s = if T = 0 then (P 0).send 0 s else (P (r / T)).send (r % T) s := by rfl

/-- `seqEndo` preserves message validity across `t + s` rounds. -/
theorem seqEndo_send_valid {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (A B : BroadcastProtocol ClusterNodeState ClusterNodeState ClusterMsg ClusterNodeState)
    (hA : A.init = id) (hB : B.init = id) {b t s : ℕ} (x : V → ClusterNodeState)
    (hvA : ∀ r < t, ∀ v, ValidMsg b (A.send r (A.state G x r v)))
    (hvB : ∀ r < s, ∀ v, ValidMsg b (B.send r (B.state G (A.state G x t) r v))) :
    ∀ r < t + s, ∀ v,
      ValidMsg b ((seqEndo A t B).send r ((seqEndo A t B).state G x r v)) := by
  intro r hr v
  rw [seqEndo_send]
  by_cases hlt : r < t
  · simp only [hlt, ↓reduceIte]
    rw [seqEndo_state_le A hA t B x (Nat.le_of_lt hlt) v]
    exact hvA r hlt v
  · have hsub : r - t < s := by omega
    simp only [hlt, ↓reduceIte]
    have hst : (seqEndo A t B).state G x r v = B.state G (A.state G x t) (r - t) v := by
      have heq : t + (r - t) = r := by omega
      conv_lhs => rw [← heq]
      exact seqEndo_state_add A hA t B hB x (r - t) v
    rw [hst]
    exact hvB (r - t) hsub v

/-- `iterEndo` preserves message validity across `m * T` rounds when each block `k < m` is valid.
-/
theorem iterEndo_send_valid {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (P : ℕ → BroadcastProtocol ClusterNodeState ClusterNodeState ClusterMsg ClusterNodeState)
    (hP : ∀ k, (P k).init = id) {b T m : ℕ} (hT : 0 < T) (x : V → ClusterNodeState)
    (hv : ∀ k < m, ∀ r < T, ∀ v,
      ValidMsg b ((P k).send r ((P k).state G ((iterEndo P T).state G x (k * T)) r v))) :
    ∀ r < m * T, ∀ v,
      ValidMsg b ((iterEndo P T).send r ((iterEndo P T).state G x r v)) := by
  intro r hr v
  have hTne : T ≠ 0 := Nat.ne_of_gt hT
  have hk : r / T < m := (Nat.div_lt_iff_lt_mul hT).2 hr
  have hrem : r % T < T := Nat.mod_lt r hT
  have hst : (iterEndo P T).state G x r v =
      (P (r / T)).state G ((iterEndo P T).state G x (r / T * T)) (r % T) v := by
    have hdiv : (r / T) * T + r % T = r := by
      rw [Nat.mul_comm]
      exact Nat.div_add_mod r T
    conv_lhs => rw [← hdiv]
    exact iterEndo_state_add P hP hT x (r / T) (Nat.le_of_lt hrem) v
  rw [iterEndo_send, ite_eq_right hTne, hst]
  exact hv (r / T) hk (r % T) hrem v

/-! ### Stage 1 (`bfsProto`) simulation -/

private theorem bfsProto_send_zero (s : ClusterNodeState) :
    bfsProto.send 0 s =
      if s.alive && s.parentId.isNone then ClusterMsg.pair s.nodeId s.nodeId else .silent := rfl

private theorem bfsProto_send_succ (r : ℕ) (s : ClusterNodeState) :
    bfsProto.send (r + 1) s =
      if s.alive && s.inTree then ClusterMsg.pair s.rootId s.nodeId else .silent := rfl

private theorem bfsProto_recv_zero (s : ClusterNodeState) (msgs : Multiset ClusterMsg) :
    bfsProto.recv 0 s msgs =
      if s.alive && s.parentId.isNone then
        { s with inTree := true, rootId := s.nodeId, parentId := none, depth := 0 }
      else if s.alive then
        match foldMinPair msgs with
        | some (rid, wid) =>
          { s with inTree := true, rootId := rid, parentId := some wid, depth := 1 }
        | none => { s with inTree := false }
      else { s with inTree := false } := rfl

private theorem bfsProto_recv_succ (r : ℕ) (s : ClusterNodeState) (msgs : Multiset ClusterMsg) :
    bfsProto.recv (r + 1) s msgs =
      if s.alive && !s.inTree then
        match foldMinPair msgs with
        | some (rid, wid) =>
          { s with inTree := true, rootId := rid, parentId := some wid, depth := r + 2 }
        | none => s
      else s := rfl

section StageSims

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] in
/-- `bfsProto` run for `D = phaseDepthBound b` rounds (with `1 ≤ b`) starting from a state
matching `F_prev` (whose roots are `D`-ruling so every alive vertex is reached) produces a state
matching `phaseInitForest G b id F_prev`, preserves `ndColor`, and sends only `ValidMsg b`
messages. -/
theorem bfsProto_sim {b : ℕ} (hb : 1 ≤ b) {id : V → ℕ} (hid : Function.Injective id)
    (hbits : ∀ v, id v < 2 ^ b) {F_prev : ForestState V}
    (halive_init : (phaseInitForest G b id F_prev).alive = F_prev.alive)
    {x : V → ClusterNodeState} (hx : MatchesForest id F_prev x) :
    let D := phaseDepthBound b
    let st := bfsProto.state G x D
    MatchesForest id (phaseInitForest G b id F_prev) st ∧
    (∀ u, (st u).ndColor = (x u).ndColor) ∧
    (∀ r < D, ∀ v, ValidMsg b (bfsProto.send r (bfsProto.state G x r v))) := by
  set D := phaseDepthBound b with hD_def
  have hD_pos : 1 ≤ D := phaseDepthBound_pos hb
  let isRootPrev : V → Bool := fun u => F_prev.alive u && (F_prev.parent u).isNone
  have hbfs0 : ∀ u, bfsIter G id F_prev.alive isRootPrev 0 u =
      if isRootPrev u then some (u, none, 0) else none := by
    intro u
    rw [bfsIter_zero]
    cases ha : F_prev.alive u <;> cases hp : F_prev.parent u <;> simp [isRootPrev, ha, hp]
  have hstep_inv : ∀ r,
      let st := bfsProto.state G x (r + 1)
      (∀ u, (st u).nodeId = id u) ∧
      (∀ u, (st u).alive = F_prev.alive u) ∧
      (∀ u, (st u).ndColor = (x u).ndColor) ∧
      (∀ u, (st u).inTree = (bfsIter G id F_prev.alive isRootPrev (r + 1) u).isSome) ∧
      (∀ u rt par d, bfsIter G id F_prev.alive isRootPrev (r + 1) u = some (rt, par, d) →
        (st u).rootId = id rt ∧ (st u).parentId = par.map id ∧ (st u).depth = d) := by
    intro r
    induction r with
    | zero =>
      have hsend0 : ∀ w, bfsProto.send 0 (x w) =
          if isRootPrev w then ClusterMsg.pair (id w) (id w) else .silent := by
        intro w
        rw [bfsProto_send_zero, hx.nodeId_eq w, hx.alive_eq w]
        cases ha : F_prev.alive w with
        | false => simp [isRootPrev, ha]
        | true =>
          have hpar := hx.parentId_eq w ha
          simp only [isRootPrev, ha, Bool.true_and, hpar]
          cases F_prev.parent w <;> simp
      have hfold0 : ∀ u,
          foldMinPair ((G.neighborFinset u).val.map fun w => bfsProto.send 0 (x w)) =
            (minById id ((G.neighborFinset u).filter fun w =>
              (bfsIter G id F_prev.alive isRootPrev 0 w).isSome)).map fun w => (id w, id w) := by
        intro u
        have hmap : ((G.neighborFinset u).val.map fun w => bfsProto.send 0 (x w)) =
            (G.neighborFinset u).val.map fun w =>
              if isRootPrev w then ClusterMsg.pair (id w) (id w) else .silent :=
          Multiset.map_congr rfl fun w _ => hsend0 w
        rw [hmap, foldMinPair_map_ite_pair hid]
        congr 2
        ext w
        simp only [Finset.mem_filter, hbfs0 w]
        cases isRootPrev w <;> simp
      have hst1 : ∀ u, bfsProto.state G x 1 u =
          if isRootPrev u then
            { x u with inTree := true, rootId := id u, parentId := none, depth := 0 }
          else if F_prev.alive u then
            match (minById id ((G.neighborFinset u).filter fun w =>
                (bfsIter G id F_prev.alive isRootPrev 0 w).isSome)).map fun w => (id w, id w) with
            | some (rid, wid) =>
              { x u with inTree := true, rootId := rid, parentId := some wid, depth := 1 }
            | none => { x u with inTree := false }
          else { x u with inTree := false } := by
        intro u
        rw [BroadcastProtocol.state_succ]
        change bfsProto.recv 0 (x u) ((G.neighborFinset u).val.map fun w => bfsProto.send 0 (x w))
          = _
        rw [bfsProto_recv_zero, hfold0 u]
        have hcond : ((x u).alive && (x u).parentId.isNone) = isRootPrev u := by
          rw [hx.alive_eq u]
          cases ha : F_prev.alive u with
          | false => simp [isRootPrev, ha]
          | true =>
            rw [hx.parentId_eq u ha]
            cases hp : F_prev.parent u <;> simp [isRootPrev, ha, hp]
        rw [hcond]
        cases hir : isRootPrev u with
        | true =>
          simp only [↓reduceIte, hx.nodeId_eq u]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hal : (x u).alive = F_prev.alive u := hx.alive_eq u
          cases ha : F_prev.alive u with
          | false =>
            have hxal : (x u).alive = false := hal.trans ha
            simp [hxal]
          | true =>
            have hxal : (x u).alive = true := hal.trans ha
            simp [hxal]
      refine ⟨fun u => ?_, fun u => ?_, fun u => ?_, fun u => ?_, fun u rt par d h => ?_⟩
      · rw [hst1 u]
        split_ifs
        · exact hx.nodeId_eq u
        · cases minById id _ <;> exact hx.nodeId_eq u
        · exact hx.nodeId_eq u
      · rw [hst1 u]
        split_ifs
        · exact hx.alive_eq u
        · cases minById id _ <;> exact hx.alive_eq u
        · exact hx.alive_eq u
      · rw [hst1 u]
        split_ifs
        · rfl
        · cases minById id _ <;> rfl
        · rfl
      · rw [hst1 u]
        conv_rhs => rw [bfsIter_succ]
        cases hir : isRootPrev u with
        | true =>
          simp [hbfs0 u, hir]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, hbfs0 u, hir]
          cases ha : F_prev.alive u with
          | false => simp
          | true =>
            simp only [↓reduceIte]
            cases hm : minById id ((G.neighborFinset u).filter fun w =>
                (bfsIter G id F_prev.alive isRootPrev 0 w).isSome) with
            | none => simp
            | some w =>
              have hw_mem := ((minById_eq_some_iff hid).1 hm).1
              simp only [Finset.mem_filter] at hw_mem
              cases hbw : bfsIter G id F_prev.alive isRootPrev 0 w with
              | none => simp [hbw] at hw_mem
              | some pw => rcases pw with ⟨_, _, _⟩; dsimp only; rw [hbw]; rfl
      · rw [hst1 u]
        rw [bfsIter_succ] at h
        cases hir : isRootPrev u with
        | true =>
          simp only [hbfs0 u, hir, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl⟩
          simp
        | false =>
          simp only [hbfs0 u, hir, Bool.false_eq_true, ↓reduceIte] at h ⊢
          cases ha : F_prev.alive u with
          | false => simp [ha] at h
          | true =>
            simp only [ha, ↓reduceIte] at h ⊢
            cases hm : minById id ((G.neighborFinset u).filter fun w =>
                (bfsIter G id F_prev.alive isRootPrev 0 w).isSome) with
            | none => simp [hm] at h
            | some w =>
              rw [hm] at h
              dsimp only at h
              have hw_mem := ((minById_eq_some_iff hid).1 hm).1
              simp only [Finset.mem_filter] at hw_mem
              cases hbw : bfsIter G id F_prev.alive isRootPrev 0 w with
              | none => simp [hbw] at hw_mem
              | some pw =>
                rcases pw with ⟨rtw, parw, dw⟩
                rw [hbw] at h
                simp only [Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl, rfl⟩
                have hrt_eq : rtw = w := by
                  rw [hbfs0 w] at hbw
                  split_ifs at hbw
                  simp only [Option.some.injEq, Prod.mk.injEq] at hbw
                  exact hbw.1.symm
                subst hrt_eq
                simp
    | succ r ih =>
      obtain ⟨ih_id, ih_alive, ih_nd, ih_in, ih_spec⟩ := ih
      set st := bfsProto.state G x (r + 1)
      let rootOf : V → ℕ := fun w =>
        match bfsIter G id F_prev.alive isRootPrev (r + 1) w with
        | some (rt, _, _) => id rt
        | none => 0
      have hsend : ∀ w, bfsProto.send (r + 1) (st w) =
          if (bfsIter G id F_prev.alive isRootPrev (r + 1) w).isSome then
            ClusterMsg.pair (rootOf w) (id w)
          else .silent := by
        intro w
        rw [bfsProto_send_succ, ih_id w, ih_alive w, ih_in w]
        cases hbw : bfsIter G id F_prev.alive isRootPrev (r + 1) w with
        | none => simp
        | some pw =>
          rcases pw with ⟨rtw, parw, dw⟩
          have hspecw := ih_spec w rtw parw dw hbw
          have hwa := (bfsIter_spec G hid (r + 1) w rtw parw dw hbw).1
          simp [hwa, hspecw.1, rootOf, hbw]
      have hfold : ∀ u,
          foldMinPair ((G.neighborFinset u).val.map fun w => bfsProto.send (r + 1) (st w)) =
            (minById id ((G.neighborFinset u).filter fun w =>
              (bfsIter G id F_prev.alive isRootPrev (r + 1) w).isSome)).map
              fun w => (rootOf w, id w) := by
        intro u
        have hmap : ((G.neighborFinset u).val.map fun w => bfsProto.send (r + 1) (st w)) =
            (G.neighborFinset u).val.map fun w =>
              if (bfsIter G id F_prev.alive isRootPrev (r + 1) w).isSome then
                ClusterMsg.pair (rootOf w) (id w)
              else .silent :=
          Multiset.map_congr rfl fun w _ => hsend w
        rw [hmap, foldMinPair_map_ite_pair hid]
      have hst_succ : ∀ u, bfsProto.state G x (r + 2) u =
          if F_prev.alive u && !(bfsIter G id F_prev.alive isRootPrev (r + 1) u).isSome then
            match (minById id ((G.neighborFinset u).filter fun w =>
                (bfsIter G id F_prev.alive isRootPrev (r + 1) w).isSome)).map
                fun w => (rootOf w, id w) with
            | some (rid, wid) =>
              { st u with inTree := true, rootId := rid, parentId := some wid, depth := r + 2 }
            | none => st u
          else st u := by
        intro u
        rw [BroadcastProtocol.state_succ]
        change bfsProto.recv (r + 1) (st u)
          ((G.neighborFinset u).val.map fun w => bfsProto.send (r + 1) (st w)) = _
        rw [bfsProto_recv_succ, hfold u]
        have hcond : ((st u).alive && !(st u).inTree) =
            (F_prev.alive u && !(bfsIter G id F_prev.alive isRootPrev (r + 1) u).isSome) := by
          rw [ih_alive u, ih_in u]
        rw [hcond]
      refine ⟨fun u => ?_, fun u => ?_, fun u => ?_, fun u => ?_, fun u rt par d h => ?_⟩
      · rw [hst_succ u]
        split_ifs
        · cases minById id _ <;> exact ih_id u
        · exact ih_id u
      · rw [hst_succ u]
        split_ifs
        · cases minById id _ <;> exact ih_alive u
        · exact ih_alive u
      · rw [hst_succ u]
        split_ifs
        · cases minById id _ <;> exact ih_nd u
        · exact ih_nd u
      · rw [hst_succ u]
        conv_rhs => rw [bfsIter_succ]
        cases hbu : bfsIter G id F_prev.alive isRootPrev (r + 1) u with
        | some pu =>
          simp only [Option.isSome_some, Bool.not_true, Bool.and_false, Bool.false_eq_true,
            ↓reduceIte]
          rw [ih_in u, hbu]; rfl
        | none =>
          simp only [Option.isSome_none, Bool.not_false, Bool.and_true]
          cases ha : F_prev.alive u with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [ih_in u, hbu]
          | true =>
            simp only [↓reduceIte]
            cases hm : minById id ((G.neighborFinset u).filter fun w =>
                (bfsIter G id F_prev.alive isRootPrev (r + 1) w).isSome) with
            | none =>
              simp only [Option.map_none]
              rw [ih_in u, hbu]
            | some w =>
              have hw_mem := ((minById_eq_some_iff hid).1 hm).1
              simp only [Finset.mem_filter] at hw_mem
              cases hbw : bfsIter G id F_prev.alive isRootPrev (r + 1) w with
              | none => simp [hbw] at hw_mem
              | some pw => rcases pw with ⟨_, _, _⟩; dsimp only; rw [hbw]; rfl
      · rw [hst_succ u]
        rw [bfsIter_succ] at h
        cases hbu : bfsIter G id F_prev.alive isRootPrev (r + 1) u with
        | some pu =>
          rw [hbu] at h
          dsimp only at h
          have heq : pu = (rt, par, d) := Option.some.inj h
          subst heq
          simp only [Option.isSome_some, Bool.not_true, Bool.and_false, Bool.false_eq_true,
            ↓reduceIte]
          exact ih_spec u rt par d hbu
        | none =>
          rw [hbu] at h
          dsimp only at h
          cases ha : F_prev.alive u with
          | false => simp [ha] at h
          | true =>
            simp only [ha, Option.isSome_none, Bool.not_false, Bool.and_true, ↓reduceIte] at h ⊢
            cases hm : minById id ((G.neighborFinset u).filter fun w =>
                (bfsIter G id F_prev.alive isRootPrev (r + 1) w).isSome) with
            | none => simp [hm] at h
            | some w =>
              rw [hm] at h
              dsimp only at h
              have hw_mem := ((minById_eq_some_iff hid).1 hm).1
              simp only [Finset.mem_filter] at hw_mem
              cases hbw : bfsIter G id F_prev.alive isRootPrev (r + 1) w with
              | none => simp [hbw] at hw_mem
              | some pw =>
                rcases pw with ⟨rtw, parw, dw⟩
                rw [hbw] at h
                simp only [Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl, rfl⟩
                simp [rootOf, hbw]
  have hD_eq : (D - 1) + 1 = D := by omega
  obtain ⟨hid_D, halive_D, hnd_D, hin_D, hspec_D⟩ := hstep_inv (D - 1)
  rw [hD_eq] at hid_D halive_D hnd_D hin_D hspec_D
  refine ⟨?_, hnd_D, ?_⟩
  · constructor
    · exact hid_D
    · intro u
      rw [halive_D u, ← halive_init]
    · intro u hu
      have hsm : (bfsIter G id F_prev.alive isRootPrev D u).isSome = true := hu
      cases hbu : bfsIter G id F_prev.alive isRootPrev D u with
      | none => simp [hbu] at hsm
      | some pu =>
        rcases pu with ⟨rt, par, d⟩
        have hsp := hspec_D u rt par d hbu
        rw [phaseInitForest_eq_bfsForest, ← hD_def, bfsForest_root_of_some G hbu]
        exact hsp.1
    · intro u hu
      have hsm : (bfsIter G id F_prev.alive isRootPrev D u).isSome = true := hu
      cases hbu : bfsIter G id F_prev.alive isRootPrev D u with
      | none => simp [hbu] at hsm
      | some pu =>
        rcases pu with ⟨rt, par, d⟩
        have hsp := hspec_D u rt par d hbu
        rw [phaseInitForest_eq_bfsForest, ← hD_def, bfsForest_parent_of_some G hbu]
        exact hsp.2.1
    · intro u hu
      have hsm : (bfsIter G id F_prev.alive isRootPrev D u).isSome = true := hu
      cases hbu : bfsIter G id F_prev.alive isRootPrev D u with
      | none => simp [hbu] at hsm
      | some pu =>
        rcases pu with ⟨rt, par, d⟩
        have hsp := hspec_D u rt par d hbu
        rw [phaseInitForest_eq_bfsForest, ← hD_def, bfsForest_depth_of_some G hbu]
        exact hsp.2.2
  · intro r hr v
    cases r with
    | zero =>
      change ValidMsg b (bfsProto.send 0 (x v))
      rw [bfsProto_send_zero, hx.nodeId_eq v]
      split_ifs
      · exact ⟨(hbits v).trans (two_pow_lt_two_pow_succ b),
          (hbits v).trans (two_pow_lt_two_pow_succ b)⟩
      · trivial
    | succ r =>
      obtain ⟨ih_id, _, _, ih_in, ih_spec⟩ := hstep_inv r
      set st := bfsProto.state G x (r + 1)
      rw [bfsProto_send_succ, ih_id v, ih_in v]
      split_ifs with hs
      · cases hbv : bfsIter G id F_prev.alive isRootPrev (r + 1) v with
        | none => simp [hbv] at hs
        | some pv =>
          rcases pv with ⟨rtv, parv, dv⟩
          rw [(ih_spec v rtv parv dv hbv).1]
          exact ⟨(hbits rtv).trans (two_pow_lt_two_pow_succ b),
            (hbits v).trans (two_pow_lt_two_pow_succ b)⟩
      · trivial

end StageSims

end Papers.arxiv_2210_11784
