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

public import Papers.arxiv_2210_11784.CongestStepA
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# One-Step CONGEST Simulation — Part B (Stages 2E–2F and `stepProto_sim`)

Exact state-simulation and `ValidMsg b` proofs for Stages 2E-up, 2E-down, 2F-notify, and 2F-down,
composed with Stages 2A–2D (`CongestStepA.lean`) into `stepProto_sim`.

## Main results

* `Papers.arxiv_2210_11784.stepProto_sim`: running `stepProto b i` for `stepRounds b = 5 D + 3`
  rounds from a state matching a valid forest `F` of depth `≤ 4 b³` (whose image
  `stepForest G b id i F` also has depth `≤ 4 b³`) yields a state matching `stepForest G b id i F`,
  preserves `ndColor`, and sends only `ValidMsg b` messages.
-/

public section

namespace Papers.arxiv_2210_11784

open Cslib.Distributed.LocalGraph

/-! ### Protocol `send`/`recv` equation lemmas for Stages 2E–2F -/

private theorem stage2EUp_send (b i r : ℕ) (s : ClusterNodeState) :
    (stage2EUp b i).send r s =
      if s.alive && !(s.rootId.testBit i) && s.depth == phaseDepthBound b - r then
        match s.parentId with
        | some pid => ClusterMsg.triple pid s.redSubSize s.redSubProp
        | none => .silent
      else .silent := rfl

private theorem stage2EUp_recv (b i r : ℕ) (s : ClusterNodeState) (msgs : Multiset ClusterMsg) :
    (stage2EUp b i).recv r s msgs =
      if s.alive && !(s.rootId.testBit i) && s.depth + 1 == phaseDepthBound b - r then
        { s with
          redSubSize := s.redSubSize + sumTripleFst s.nodeId msgs
          redSubProp := s.redSubProp + sumTripleSnd s.nodeId msgs }
      else s := rfl

private theorem stage2EDown_send (b i r : ℕ) (s : ClusterNodeState) :
    (stage2EDown b i).send r s =
      if s.alive && !(s.rootId.testBit i) && s.depth == r then
        let dec := if r = 0 then decide (s.redSubSize ≤ 2 * b * s.redSubProp) else s.accepted
        ClusterMsg.flag s.nodeId dec
      else .silent := rfl

private theorem stage2EDown_recv (b i r : ℕ) (s : ClusterNodeState) (msgs : Multiset ClusterMsg) :
    (stage2EDown b i).recv r s msgs =
      if s.alive && !(s.rootId.testBit i) then
        if r = 0 && s.depth == 0 then
          { s with accepted := decide (s.redSubSize ≤ 2 * b * s.redSubProp) }
        else if s.depth == r + 1 then
          match s.parentId with
          | some pid => { s with accepted := hasFlagTrue pid msgs }
          | none => s
        else s
      else s := rfl

private theorem stage2FNotify_send (i r : ℕ) (s : ClusterNodeState) :
    (stage2FNotify i).send r s =
      if s.alive && !(s.rootId.testBit i) then
        if s.accepted then ClusterMsg.notifyAcc s.nodeId s.rootId s.depth
        else ClusterMsg.notifyDec s.nodeId
      else .silent := rfl

private theorem stage2FNotify_recv (i r : ℕ) (s : ClusterNodeState) (msgs : Multiset ClusterMsg) :
    (stage2FNotify i).recv r s msgs =
      if s.alive && s.rootId.testBit i && s.isProposer then
        match s.bestRedNbr with
        | some (_, wid) =>
          match findNotify wid msgs with
          | some (some (rid, dep)) =>
            { s with
              rootId := rid
              parentId := some wid
              depth := dep + 1
              propOutcome := some (some (rid, dep + 1)) }
          | some none =>
            { s with alive := false, propOutcome := some none }
          | none => s
        | none => s
      else s := rfl

private theorem stage2FDown_send (r : ℕ) (s : ClusterNodeState) :
    stage2FDown.send r s =
      if s.wasBlue && s.oldDepth == r then
        match s.propOutcome with
        | none => .silent
        | some none => ClusterMsg.downDec s.nodeId
        | some (some (rid, dep)) => ClusterMsg.downAcc s.nodeId rid dep
      else .silent := rfl

private theorem stage2FDown_recv (r : ℕ) (s : ClusterNodeState) (msgs : Multiset ClusterMsg) :
    stage2FDown.recv r s msgs =
      if s.wasBlue && s.oldDepth == r + 1 then
        match s.oldParentId with
        | some pid =>
          match findDown pid msgs with
          | some none => { s with alive := false, propOutcome := some none }
          | some (some (rid, pdep)) =>
            { s with
              alive := true
              rootId := rid
              depth := pdep + 1
              propOutcome := some (some (rid, pdep + 1)) }
          | none => s
        | none => s
      else s := rfl

/-! ### Stage 2E–2F simulation proofs -/

section StagesEF

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Stage 2E-up (`D` rounds) exact state formula and message validity. -/
private theorem stage2EUp_sim {b i : ℕ} {id : V → ℕ} (hid : Function.Injective id)
    (hbits : ∀ v, id v < 2 ^ b) {F : ForestState V} (hF : ValidForest G F)
    (hdep : ∀ u, F.alive u = true → F.depth u ≤ phaseDepthBound b)
    {x : V → ClusterNodeState} (hx : MatchesForest id F x)
    (hrsz : ∀ u, (x u).redSubSize = 1)
    (hrpr : ∀ u, (x u).redSubProp = localProp G id i F u) :
    let D := phaseDepthBound b
    (∀ u, (stage2EUp b i).state G x D u =
      if isRed id i F u = true then
        { x u with
          redSubSize := (subtreeFinset F u).card
          redSubProp := subtreeProp G id i F u }
      else x u) ∧
    (∀ r < D, ∀ v, ValidMsg b ((stage2EUp b i).send r ((stage2EUp b i).state G x r v))) := by
  set D := phaseDepthBound b with hD_def
  have hcardV : Fintype.card V ≤ 2 ^ b := card_le_two_pow_of_id hid hbits
  have hinv : ∀ r ≤ D, ∀ u, (stage2EUp b i).state G x r u =
      if isRed id i F u = true ∧ D - r ≤ F.depth u then
        { x u with
          redSubSize := (subtreeFinset F u).card
          redSubProp := subtreeProp G id i F u }
      else x u := by
    intro r hr
    induction r with
    | zero =>
      intro u
      change x u = _
      by_cases hcond : isRed id i F u = true ∧ D - 0 ≤ F.depth u
      · rw [ite_eq_left hcond]
        have hau : F.alive u = true := (isRed_eq_true_iff id i F u).1 hcond.1 |>.1
        have hnochild : childrenFinset F u = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro w hw
          rw [mem_childrenFinset] at hw
          have hwd := (hF.parent_spec w u hw.1 hw.2).2.2.2
          have hle := hdep w hw.1
          omega
        have hcard : (subtreeFinset F u).card = (x u).redSubSize := by
          rw [card_subtreeFinset_eq_one_add_sum_children hF hau, hnochild, hrsz u]
          simp
        have hsp : subtreeProp G id i F u = (x u).redSubProp := by
          rw [subtreeProp_eq_sum, sum_subtreeFinset_eq_add_sum_children hF _ hau, hnochild, hrpr u]
          simp
        rw [hcard, hsp]
      · rw [ite_eq_right hcond]
    | succ r ih =>
      have ih_r := ih (by omega)
      set st := (stage2EUp b i).state G x r
      set d := D - r with hd_def
      have hd_pos : 1 ≤ d := by omega
      have hsend : ∀ w, (stage2EUp b i).send r (st w) =
          if isRed id i F w && decide (F.depth w = d) then
            ClusterMsg.triple (match F.parent w with | some p => id p | none => 0)
              (subtreeFinset F w).card (subtreeProp G id i F w)
          else .silent := by
        intro w
        rw [stage2EUp_send, ← hD_def, ← hd_def]
        cases hrw : isRed id i F w with
        | false =>
          have hnr : ((x w).alive && !((x w).rootId.testBit i)) = false :=
            (matchesForest_isRed hx w).trans hrw
          have hst : st w = x w := by rw [ih_r w, ite_eq_right (by simp [hrw])]
          rw [hst]
          simp [hnr]
        | true =>
          have haw : F.alive w = true := (isRed_eq_true_iff id i F w).1 hrw |>.1
          have hrl : ((x w).alive && !((x w).rootId.testBit i)) = true :=
            (matchesForest_isRed hx w).trans hrw
          by_cases hdw : F.depth w = d
          · have hst : st w =
                { x w with
                  redSubSize := (subtreeFinset F w).card
                  redSubProp := subtreeProp G id i F w } := by
              rw [ih_r w, ite_eq_left ⟨hrw, by omega⟩]
            have hcond_l :
                ((x w).alive && !((x w).rootId.testBit i) && ((x w).depth == d)) = true := by
              rw [hrl, hx.depth_eq w haw, hdw, beq_self_eq_true]; rfl
            rw [hst]
            change (if ((x w).alive && !((x w).rootId.testBit i) && ((x w).depth == d)) = true then
              match (x w).parentId with
              | some pid =>
                ClusterMsg.triple pid (subtreeFinset F w).card (subtreeProp G id i F w)
              | none => .silent else .silent) = _
            rw [ite_eq_left hcond_l, hx.parentId_eq w haw]
            cases hp : F.parent w with
            | none =>
              have h0 := (hF.parent_none_iff w haw).1 hp
              omega
            | some p => simp [hdw]
          · have hbeq : ((x w).depth == d) = false := by
              rw [hx.depth_eq w haw]; exact beq_false_of_ne hdw
            have hcond_f :
                ((x w).alive && !((x w).rootId.testBit i) && ((x w).depth == d)) = false := by
              rw [hrl, hbeq]; rfl
            by_cases hle : D - r ≤ F.depth w
            · have hst : st w =
                  { x w with
                    redSubSize := (subtreeFinset F w).card
                    redSubProp := subtreeProp G id i F w } := by
                rw [ih_r w, ite_eq_left ⟨hrw, hle⟩]
              rw [hst]
              change (if ((x w).alive && !((x w).rootId.testBit i) && ((x w).depth == d)) = true
                then _ else _) = _
              rw [hcond_f]; simp [hdw]
            · have hst : st w = x w := by rw [ih_r w, ite_eq_right (fun h => hle h.2)]
              rw [hst, hcond_f]; simp [hdw]
      intro u
      rw [BroadcastProtocol.state_succ]
      change (stage2EUp b i).recv r (st u)
        ((G.neighborFinset u).val.map fun w => (stage2EUp b i).send r (st w)) = _
      rw [stage2EUp_recv, ← hD_def, ← hd_def]
      cases hru : isRed id i F u with
      | false =>
        have hnr : ((x u).alive && !((x u).rootId.testBit i)) = false :=
          (matchesForest_isRed hx u).trans hru
        have hst : st u = x u := by rw [ih_r u, ite_eq_right (by simp [hru])]
        rw [hst, hnr]
        simp
      | true =>
        have hau : F.alive u = true := (isRed_eq_true_iff id i F u).1 hru |>.1
        have hrl : ((x u).alive && !((x u).rootId.testBit i)) = true :=
          (matchesForest_isRed hx u).trans hru
        by_cases hdu : F.depth u + 1 = d
        · have hst : st u = x u := by rw [ih_r u, ite_eq_right (fun h => by omega)]
          have hcond_l :
              ((x u).alive && !((x u).rootId.testBit i) && ((x u).depth + 1 == d)) = true := by
            rw [hrl, hx.depth_eq u hau, hdu, beq_self_eq_true]; rfl
          rw [hst, ite_eq_left hcond_l, ite_eq_left ⟨rfl, by omega⟩]
          have hsum1 := sumTripleFst_map_fn (G.neighborFinset u) (id u)
            (fun w => (stage2EUp b i).send r (st w))
            (fun w => isRed id i F w && decide (F.depth w = d))
            (fun w => match F.parent w with | some p => id p | none => 0)
            (fun w => (subtreeFinset F w).card)
            (fun w => subtreeProp G id i F w)
            (fun w _ => hsend w)
          have hsum2 := sumTripleSnd_map_fn (G.neighborFinset u) (id u)
            (fun w => (stage2EUp b i).send r (st w))
            (fun w => isRed id i F w && decide (F.depth w = d))
            (fun w => match F.parent w with | some p => id p | none => 0)
            (fun w => (subtreeFinset F w).card)
            (fun w => subtreeProp G id i F w)
            (fun w _ => hsend w)
          have hfilt : (G.neighborFinset u).filter (fun w =>
              (isRed id i F w && decide (F.depth w = d)) = true ∧
              (match F.parent w with | some p => id p | none => 0) = id u) =
              childrenFinset F u := by
            ext w
            simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Bool.and_eq_true_iff,
              decide_eq_true_eq, mem_childrenFinset]
            constructor
            · rintro ⟨_, ⟨hrw, hdw⟩, hpar_id⟩
              have haw : F.alive w = true := (isRed_eq_true_iff id i F w).1 hrw |>.1
              cases hp : F.parent w with
              | none =>
                have h0 := (hF.parent_none_iff w haw).1 hp
                omega
              | some p =>
                rw [hp] at hpar_id
                exact ⟨haw, by rw [hid hpar_id]⟩
            · rintro ⟨haw, hp⟩
              obtain ⟨_, hadj, hrt, hdepw⟩ := hF.parent_spec w u haw hp
              have hrw : isRed id i F w = true := by
                have hbit := (isRed_eq_true_iff id i F u).1 hru |>.2
                exact (isRed_eq_true_iff id i F w).2 ⟨haw, hrt.symm ▸ hbit⟩
              exact ⟨hadj.symm, ⟨hrw, by omega⟩, by simp [hp]⟩
          have hv1 : (x u).redSubSize +
              sumTripleFst (x u).nodeId
                ((G.neighborFinset u).val.map fun w => (stage2EUp b i).send r (st w)) =
              (subtreeFinset F u).card := by
            rw [hrsz u, hx.nodeId_eq u, hsum1, hfilt,
              ← card_subtreeFinset_eq_one_add_sum_children hF hau]
          have hv2 : (x u).redSubProp +
              sumTripleSnd (x u).nodeId
                ((G.neighborFinset u).val.map fun w => (stage2EUp b i).send r (st w)) =
              subtreeProp G id i F u := by
            rw [hrpr u, hx.nodeId_eq u, hsum2, hfilt, subtreeProp_eq_sum]
            have hrec := (sum_subtreeFinset_eq_add_sum_children hF (localProp G id i F) hau).symm
            simpa only [subtreeProp_eq_sum] using hrec
          rw [hv1, hv2]
        · have hbeq : ((x u).depth + 1 == d) = false := by
            rw [hx.depth_eq u hau]; exact beq_false_of_ne hdu
          have hcond_f :
              ((x u).alive && !((x u).rootId.testBit i) && ((x u).depth + 1 == d)) = false := by
            rw [hrl, hbeq]; rfl
          by_cases hle : D - r ≤ F.depth u
          · have hst : st u =
                { x u with
                  redSubSize := (subtreeFinset F u).card
                  redSubProp := subtreeProp G id i F u } := by
              rw [ih_r u, ite_eq_left ⟨hru, hle⟩]
            rw [hst]
            change (if ((x u).alive && !((x u).rootId.testBit i) && ((x u).depth + 1 == d)) = true
              then _ else _) = _
            rw [hcond_f, ite_eq_right Bool.false_ne_true, ite_eq_left ⟨rfl, by omega⟩]
          · have hst : st u = x u := by rw [ih_r u, ite_eq_right (fun h => hle h.2)]
            rw [hst, hcond_f, ite_eq_right Bool.false_ne_true,
              ite_eq_right (fun h => hle (by omega))]
  refine ⟨fun u => ?_, fun r hr v => ?_⟩
  · rw [hinv D le_rfl u]
    by_cases hr : isRed id i F u = true
    · rw [ite_eq_left ⟨hr, by omega⟩, ite_eq_left hr]
    · rw [ite_eq_right (fun h => hr h.1), ite_eq_right hr]
  · rw [stage2EUp_send, ← hD_def]
    cases hrv : isRed id i F v with
    | false =>
      have hnr : ((x v).alive && !((x v).rootId.testBit i)) = false :=
        (matchesForest_isRed hx v).trans hrv
      have hst : (stage2EUp b i).state G x r v = x v := by
        rw [hinv r (Nat.le_of_lt hr) v, ite_eq_right (by simp [hrv])]
      rw [hst]
      simp only [hnr, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      trivial
    | true =>
      have hav : F.alive v = true := (isRed_eq_true_iff id i F v).1 hrv |>.1
      have hrl : ((x v).alive && !((x v).rootId.testBit i)) = true :=
        (matchesForest_isRed hx v).trans hrv
      by_cases hdv : F.depth v = D - r
      · have hst : (stage2EUp b i).state G x r v =
            { x v with
              redSubSize := (subtreeFinset F v).card
              redSubProp := subtreeProp G id i F v } := by
          rw [hinv r (Nat.le_of_lt hr) v, ite_eq_left ⟨hrv, by omega⟩]
        have hcond_l :
            ((x v).alive && !((x v).rootId.testBit i) && ((x v).depth == D - r)) = true := by
          rw [hrl, hx.depth_eq v hav, hdv, beq_self_eq_true]; rfl
        rw [hst]
        change ValidMsg b (if ((x v).alive && !((x v).rootId.testBit i) &&
            ((x v).depth == D - r)) = true then
          match (x v).parentId with
          | some pid => ClusterMsg.triple pid (subtreeFinset F v).card (subtreeProp G id i F v)
          | none => .silent else .silent)
        rw [ite_eq_left hcond_l, hx.parentId_eq v hav]
        cases hp : F.parent v with
        | none => trivial
        | some p =>
          refine ⟨(hbits p).trans (two_pow_lt_two_pow_succ b),
            lt_of_le_of_lt ((Finset.card_le_univ _).trans hcardV) (two_pow_lt_two_pow_succ b),
            lt_of_le_of_lt ((subtreeProp_le_card G hF v).trans hcardV)
              (two_pow_lt_two_pow_three_add_four b)⟩
      · have hbeq : ((x v).depth == D - r) = false := by
          rw [hx.depth_eq v hav]; exact beq_false_of_ne hdv
        have hcond_f :
            ((x v).alive && !((x v).rootId.testBit i) && ((x v).depth == D - r)) = false := by
          rw [hrl, hbeq]; rfl
        by_cases hle : D - r ≤ F.depth v
        · have hst : (stage2EUp b i).state G x r v =
              { x v with
                redSubSize := (subtreeFinset F v).card
                redSubProp := subtreeProp G id i F v } := by
            rw [hinv r (Nat.le_of_lt hr) v, ite_eq_left ⟨hrv, hle⟩]
          rw [hst]
          change ValidMsg b (if ((x v).alive && !((x v).rootId.testBit i) &&
            ((x v).depth == D - r)) = true then _ else .silent)
          rw [hcond_f]; trivial
        · have hst : (stage2EUp b i).state G x r v = x v := by
            rw [hinv r (Nat.le_of_lt hr) v, ite_eq_right (fun h => hle h.2)]
          rw [hst, hcond_f]; trivial

/-- Stage 2E-down (`D` rounds, `1 ≤ b`) exact state formula and message validity. -/
private theorem stage2EDown_sim {b i : ℕ} (hb : 1 ≤ b) {id : V → ℕ} (hid : Function.Injective id)
    (hbits : ∀ v, id v < 2 ^ b) {F : ForestState V} (hF : ValidForest G F)
    (hdep : ∀ u, F.alive u = true → F.depth u ≤ phaseDepthBound b)
    {x : V → ClusterNodeState} (hx : MatchesForest id F x)
    (hrsz : ∀ u, isRed id i F u = true → (x u).redSubSize = (subtreeFinset F u).card)
    (hrpr : ∀ u, isRed id i F u = true → (x u).redSubProp = subtreeProp G id i F u) :
    let D := phaseDepthBound b
    (∀ u, (stage2EDown b i).state G x D u =
      if isRed id i F u = true then
        { x u with accepted := redGrows G b id i F (F.root u) }
      else x u) ∧
    (∀ r < D, ∀ v, ValidMsg b ((stage2EDown b i).send r ((stage2EDown b i).state G x r v))) := by
  set D := phaseDepthBound b
  have hD_pos : 1 ≤ D := phaseDepthBound_pos hb
  have hdec0 : ∀ u, isRed id i F u = true → F.depth u = 0 →
      decide ((x u).redSubSize ≤ 2 * b * (x u).redSubProp) = redGrows G b id i F (F.root u) := by
    intro u hru hd0
    have hau : F.alive u = true := (isRed_eq_true_iff id i F u).1 hru |>.1
    have hpar : F.parent u = none := (hF.parent_none_iff u hau).2 hd0
    have hrt : F.root u = u := hF.root_of_parent_none u hau hpar
    rw [hrsz u hru, hrpr u hru, subtreeFinset_eq_treeFinset hF hau hpar,
      subtreeProp_root_eq_proposedWeight G hid hF hau hpar, hrt]
    exact Bool.eq_iff_iff.2 (by rw [decide_eq_true_eq, redGrows_eq_true_iff])
  have hinv : ∀ r, ∀ u, (stage2EDown b i).state G x (r + 1) u =
      if isRed id i F u = true ∧ F.depth u ≤ r + 1 then
        { x u with accepted := redGrows G b id i F (F.root u) }
      else x u := by
    intro r
    induction r with
    | zero =>
      have hsend0 : ∀ w, (stage2EDown b i).send 0 (x w) =
          if isRed id i F w && decide (F.depth w = 0) then
            ClusterMsg.flag (id w) (redGrows G b id i F (F.root w))
          else .silent := by
        intro w
        rw [stage2EDown_send, matchesForest_isRed hx w]
        cases hrw : isRed id i F w with
        | false => simp
        | true =>
          have haw : F.alive w = true := (isRed_eq_true_iff id i F w).1 hrw |>.1
          by_cases hdw : F.depth w = 0
          · have hbeq : ((x w).depth == 0) = true := by
              rw [hx.depth_eq w haw, hdw]; rfl
            simp only [Bool.true_and, hbeq, ↓reduceIte, hx.nodeId_eq w, hdec0 w hrw hdw, hdw,
              decide_true]
          · have hbeq : ((x w).depth == 0) = false := by
              rw [hx.depth_eq w haw]; exact beq_false_of_ne hdw
            simp [hbeq, hdw]
      intro u
      rw [BroadcastProtocol.state_succ]
      change (stage2EDown b i).recv 0 (x u)
        ((G.neighborFinset u).val.map fun w => (stage2EDown b i).send 0 (x w)) = _
      rw [stage2EDown_recv]
      cases hru : isRed id i F u with
      | false =>
        have hnr : ((x u).alive && !((x u).rootId.testBit i)) = false :=
          (matchesForest_isRed hx u).trans hru
        rw [hnr]; simp
      | true =>
        have hau : F.alive u = true := (isRed_eq_true_iff id i F u).1 hru |>.1
        have hrl : ((x u).alive && !((x u).rootId.testBit i)) = true :=
          (matchesForest_isRed hx u).trans hru
        rw [ite_eq_left hrl]
        by_cases hd0 : F.depth u = 0
        · have hcond0 : (decide (0 = 0) && ((x u).depth == 0)) = true := by
            rw [hx.depth_eq u hau, hd0]; rfl
          rw [ite_eq_left hcond0, ite_eq_left ⟨rfl, by omega⟩, hdec0 u hru hd0]
        · have hcond0 : (decide (0 = 0) && ((x u).depth == 0)) = false := by
            rw [hx.depth_eq u hau, beq_false_of_ne hd0]; rfl
          rw [hcond0, ite_eq_right Bool.false_ne_true]
          by_cases hd1 : F.depth u = 1
          · have hbeq1 : ((x u).depth == 1) = true := by
              rw [hx.depth_eq u hau, hd1]; rfl
            rw [ite_eq_left hbeq1, ite_eq_left ⟨rfl, by omega⟩]
            cases hp : F.parent u with
            | none =>
              have h0 := (hF.parent_none_iff u hau).1 hp
              omega
            | some p =>
              obtain ⟨hp_a, hadj, hp_rt, hp_dep⟩ := hF.parent_spec u p hau hp
              have hp_red : isRed id i F p = true := by
                have hbit := (isRed_eq_true_iff id i F u).1 hru |>.2
                exact (isRed_eq_true_iff id i F p).2 ⟨hp_a, hp_rt ▸ hbit⟩
              have hp_mem : p ∈ G.neighborFinset u := (SimpleGraph.mem_neighborFinset G u p).2 hadj
              have hfl := hasFlagTrue_map_fn hid (G.neighborFinset u) hp_mem
                (fun w => (stage2EDown b i).send 0 (x w))
                (fun w => isRed id i F w && decide (F.depth w = 0))
                (fun w => redGrows G b id i F (F.root w))
                (fun w _ => hsend0 w)
              have hpar_id : (x u).parentId = some (id p) := by
                rw [hx.parentId_eq u hau, hp]; rfl
              rw [hpar_id]
              dsimp only
              have hpd : F.depth p = 0 := by omega
              rw [hfl, hpar_id]
              simp only [hp_red, hpd, decide_true, Bool.true_and, hp_rt]
          · have hbeq1 : ((x u).depth == 1) = false := by
              rw [hx.depth_eq u hau]; exact beq_false_of_ne hd1
            rw [ite_eq_right (by simp [hbeq1]), ite_eq_right (fun h => by omega)]
    | succ r ih =>
      set st := (stage2EDown b i).state G x (r + 1)
      have hsend : ∀ w, (stage2EDown b i).send (r + 1) (st w) =
          if isRed id i F w && decide (F.depth w = r + 1) then
            ClusterMsg.flag (id w) (redGrows G b id i F (F.root w))
          else .silent := by
        intro w
        rw [stage2EDown_send]
        cases hrw : isRed id i F w with
        | false =>
          have hnr : ((x w).alive && !((x w).rootId.testBit i)) = false :=
            (matchesForest_isRed hx w).trans hrw
          have hst : st w = x w := by rw [ih w, ite_eq_right (by simp [hrw])]
          rw [hst]
          simp [hnr]
        | true =>
          have haw : F.alive w = true := (isRed_eq_true_iff id i F w).1 hrw |>.1
          have hrl : ((x w).alive && !((x w).rootId.testBit i)) = true :=
            (matchesForest_isRed hx w).trans hrw
          by_cases hdw : F.depth w = r + 1
          · have hst : st w = { x w with accepted := redGrows G b id i F (F.root w) } := by
              rw [ih w, ite_eq_left ⟨hrw, by omega⟩]
            have hcond_l :
                ((x w).alive && !((x w).rootId.testBit i) && ((x w).depth == r + 1)) = true := by
              rw [hrl, hx.depth_eq w haw, hdw, beq_self_eq_true]; rfl
            rw [hst]
            change (if ((x w).alive && !((x w).rootId.testBit i) && ((x w).depth == r + 1)) = true
              then ClusterMsg.flag (x w).nodeId
                (if r + 1 = 0 then _ else redGrows G b id i F (F.root w)) else .silent) = _
            rw [ite_eq_left hcond_l, ite_eq_right (Nat.succ_ne_zero r), hx.nodeId_eq w]
            simp [hdw]
          · have hbeq : ((x w).depth == r + 1) = false := by
              rw [hx.depth_eq w haw]; exact beq_false_of_ne hdw
            have hcond_f :
                ((x w).alive && !((x w).rootId.testBit i) && ((x w).depth == r + 1)) = false := by
              rw [hrl, hbeq]; rfl
            by_cases hle : F.depth w ≤ r + 1
            · have hst : st w = { x w with accepted := redGrows G b id i F (F.root w) } := by
                rw [ih w, ite_eq_left ⟨hrw, hle⟩]
              rw [hst]
              change (if ((x w).alive && !((x w).rootId.testBit i) && ((x w).depth == r + 1)) = true
                then _ else _) = _
              rw [hcond_f]; simp [hdw]
            · have hst : st w = x w := by rw [ih w, ite_eq_right (fun h => hle h.2)]
              rw [hst, hcond_f]; simp [hdw]
      intro u
      rw [BroadcastProtocol.state_succ]
      change (stage2EDown b i).recv (r + 1) (st u)
        ((G.neighborFinset u).val.map fun w => (stage2EDown b i).send (r + 1) (st w)) = _
      rw [stage2EDown_recv]
      cases hru : isRed id i F u with
      | false =>
        have hnr : ((x u).alive && !((x u).rootId.testBit i)) = false :=
          (matchesForest_isRed hx u).trans hru
        have hst : st u = x u := by rw [ih u, ite_eq_right (by simp [hru])]
        rw [hst, hnr]; simp
      | true =>
        have hau : F.alive u = true := (isRed_eq_true_iff id i F u).1 hru |>.1
        have hrl : ((x u).alive && !((x u).rootId.testBit i)) = true :=
          (matchesForest_isRed hx u).trans hru
        by_cases hdu : F.depth u = r + 2
        · have hst : st u = x u := by rw [ih u, ite_eq_right (fun h => by omega)]
          have hcond0 : (decide (r + 1 = 0) && ((x u).depth == 0)) = false := by simp
          have hbeq2 : ((x u).depth == r + 1 + 1) = true := by
            rw [hx.depth_eq u hau, hdu]; exact beq_self_eq_true _
          rw [hst, ite_eq_left hrl, hcond0, ite_eq_right Bool.false_ne_true, ite_eq_left hbeq2,
            ite_eq_left ⟨rfl, by omega⟩]
          cases hp : F.parent u with
          | none =>
            have h0 := (hF.parent_none_iff u hau).1 hp
            omega
          | some p =>
            obtain ⟨hp_a, hadj, hp_rt, hp_dep⟩ := hF.parent_spec u p hau hp
            have hp_red : isRed id i F p = true := by
              have hbit := (isRed_eq_true_iff id i F u).1 hru |>.2
              exact (isRed_eq_true_iff id i F p).2 ⟨hp_a, hp_rt ▸ hbit⟩
            have hp_mem : p ∈ G.neighborFinset u := (SimpleGraph.mem_neighborFinset G u p).2 hadj
            have hfl := hasFlagTrue_map_fn hid (G.neighborFinset u) hp_mem
              (fun w => (stage2EDown b i).send (r + 1) (st w))
              (fun w => isRed id i F w && decide (F.depth w = r + 1))
              (fun w => redGrows G b id i F (F.root w))
              (fun w _ => hsend w)
            have hpar_id : (x u).parentId = some (id p) := by
              rw [hx.parentId_eq u hau, hp]; rfl
            rw [hpar_id]
            dsimp only
            have hpd : F.depth p = r + 1 := by omega
            rw [hfl, hpar_id]
            simp only [hp_red, hpd, decide_true, Bool.true_and, hp_rt]
        · have hbeq : ((x u).depth == r + 1 + 1) = false := by
            rw [hx.depth_eq u hau]; exact beq_false_of_ne hdu
          have hcond0 : (decide (r + 1 = 0) && ((x u).depth == 0)) = false := by simp
          by_cases hle : F.depth u ≤ r + 1
          · have hst : st u = { x u with accepted := redGrows G b id i F (F.root u) } := by
              rw [ih u, ite_eq_left ⟨hru, hle⟩]
            rw [hst]
            change (if ((x u).alive && !((x u).rootId.testBit i)) = true then
              if (decide (r + 1 = 0) && ((x u).depth == 0)) = true then _
              else if ((x u).depth == r + 1 + 1) = true then _ else _ else _) = _
            rw [ite_eq_left hrl, hcond0, ite_eq_right Bool.false_ne_true, hbeq,
              ite_eq_right Bool.false_ne_true, ite_eq_left ⟨rfl, by omega⟩]
          · have hst : st u = x u := by rw [ih u, ite_eq_right (fun h => hle h.2)]
            rw [hst, ite_eq_left hrl, hcond0, ite_eq_right Bool.false_ne_true, hbeq,
              ite_eq_right Bool.false_ne_true, ite_eq_right (fun h => hle (by omega))]
  refine ⟨fun u => ?_, fun r hr v => ?_⟩
  · have hD_eq : (D - 1) + 1 = D := by omega
    rw [← hD_eq, hinv (D - 1) u, hD_eq]
    by_cases hru : isRed id i F u = true
    · have hau : F.alive u = true := (isRed_eq_true_iff id i F u).1 hru |>.1
      rw [ite_eq_left ⟨hru, hdep u hau⟩, ite_eq_left hru]
    · rw [ite_eq_right (fun h => hru h.1), ite_eq_right hru]
  · cases r with
    | zero =>
      change ValidMsg b ((stage2EDown b i).send 0 (x v))
      rw [stage2EDown_send]
      by_cases h : ((x v).alive && !((x v).rootId.testBit i) && ((x v).depth == 0)) = true
      · rw [ite_eq_left h]
        change (x v).nodeId < 2 ^ (b + 1)
        rw [hx.nodeId_eq v]
        exact (hbits v).trans (two_pow_lt_two_pow_succ b)
      · rw [ite_eq_right h]; trivial
    | succ r =>
      rw [stage2EDown_send, hinv r v]
      by_cases hc : isRed id i F v = true ∧ F.depth v ≤ r + 1
      · rw [ite_eq_left hc]
        by_cases h : ((x v).alive && !((x v).rootId.testBit i) && ((x v).depth == r + 1)) = true
        · rw [ite_eq_left h]
          change (x v).nodeId < 2 ^ (b + 1)
          rw [hx.nodeId_eq v]
          exact (hbits v).trans (two_pow_lt_two_pow_succ b)
        · rw [ite_eq_right h]; trivial
      · rw [ite_eq_right hc]
        by_cases h : ((x v).alive && !((x v).rootId.testBit i) && ((x v).depth == r + 1)) = true
        · rw [ite_eq_left h]
          change (x v).nodeId < 2 ^ (b + 1)
          rw [hx.nodeId_eq v]
          exact (hbits v).trans (two_pow_lt_two_pow_succ b)
        · rw [ite_eq_right h]; trivial

/-- Expected `propOutcome` value for a blue vertex `u` after Stages 2F-notify and 2F-down. -/
private noncomputable def expectedOutcome (b : ℕ) (id : V → ℕ) (i : ℕ) (F : ForestState V)
    (u : V) : Option (Option (ℕ × ℕ)) :=
  match highestRedAdj G id i F u with
  | none => none
  | some v =>
    match bestRedNbr G id i F v with
    | none => none
    | some w =>
      if redGrows G b id i F (F.root w) then
        some (some (id (F.root w), (F.depth u - F.depth v) + F.depth w + 1))
      else some none

/-- Expected local state of a blue vertex `u` after Stage 2F-down given post-notify state `x`. -/
private noncomputable def expectedStepState (b : ℕ) (id : V → ℕ) (i : ℕ) (F : ForestState V)
    (x : ClusterNodeState) (u : V) : ClusterNodeState :=
  match expectedOutcome G b id i F u with
  | none => x
  | some none => { x with alive := false, propOutcome := some none }
  | some (some (rid, dep)) =>
    { x with
      alive := true
      rootId := rid
      depth := dep
      propOutcome := some (some (rid, dep)) }

/-- Stage 2F-notify (`1` round) exact state formula and message validity. -/
private theorem stage2FNotify_sim {b i : ℕ} {id : V → ℕ} (hid : Function.Injective id)
    (hbits : ∀ v, id v < 2 ^ b) {F : ForestState V} (hF : ValidForest G F)
    (hdep : ∀ u, F.alive u = true → F.depth u ≤ phaseDepthBound b)
    {x : V → ClusterNodeState} (hx : MatchesForest id F x)
    (hbest : ∀ u, (x u).bestRedNbr = (bestRedNbr G id i F u).map fun w => (id (F.root w), id w))
    (hprop : ∀ u, isBlue id i F u = true → (x u).isProposer = isProposerB G id i F u)
    (hacc : ∀ u, isRed id i F u = true → (x u).accepted = redGrows G b id i F (F.root u)) :
    (∀ u, (stage2FNotify i).state G x 1 u =
      if isProposerB G id i F u = true then
        match bestRedNbr G id i F u with
        | some w =>
          if redGrows G b id i F (F.root w) then
            { x u with
              rootId := id (F.root w)
              parentId := some (id w)
              depth := F.depth w + 1
              propOutcome := some (some (id (F.root w), F.depth w + 1)) }
          else { x u with alive := false, propOutcome := some none }
        | none => x u
      else x u) ∧
    (∀ r < 1, ∀ v, ValidMsg b ((stage2FNotify i).send r ((stage2FNotify i).state G x r v))) := by
  have hsend : ∀ w, (stage2FNotify i).send 0 (x w) =
      if isRed id i F w then
        if redGrows G b id i F (F.root w) then
          ClusterMsg.notifyAcc (id w) (id (F.root w)) (F.depth w)
        else ClusterMsg.notifyDec (id w)
      else .silent := by
    intro w
    rw [stage2FNotify_send, matchesForest_isRed hx w]
    cases hrw : isRed id i F w with
    | false => rfl
    | true =>
      have haw : F.alive w = true := (isRed_eq_true_iff id i F w).1 hrw |>.1
      simp only [↓reduceIte, hacc w hrw, hx.nodeId_eq w, hx.rootId_eq w haw, hx.depth_eq w haw]
  constructor
  · intro u
    rw [BroadcastProtocol.state_succ]
    change (stage2FNotify i).recv 0 (x u)
      ((G.neighborFinset u).val.map fun w => (stage2FNotify i).send 0 (x w)) = _
    rw [stage2FNotify_recv, matchesForest_isBlue hx u]
    cases hbu : isBlue id i F u with
    | false =>
      have hnp : isProposerB G id i F u = false := Bool.eq_false_iff.2 fun h => by
        have := ((isProposer_iff G id i F u).1 ((isProposerB_eq_true_iff G hF u).1 h)).1
        rw [hbu] at this; cases this
      simp [hnp]
    | true =>
      cases hpb : isProposerB G id i F u with
      | false =>
        have hp_f : (x u).isProposer = false := (hprop u hbu).trans hpb
        simp [hp_f]
      | true =>
        have hp_t : (x u).isProposer = true := (hprop u hbu).trans hpb
        rw [ite_eq_left (by simp [hp_t]), ite_eq_left rfl]
        have hbr_eq : (x u).bestRedNbr =
            (bestRedNbr G id i F u).map fun w => (id (F.root w), id w) := hbest u
        cases hbr : bestRedNbr G id i F u with
        | none =>
          have hbrn : (x u).bestRedNbr = none := by rw [hbr_eq, hbr]; rfl
          rw [hbrn]
        | some w =>
          have hspec := (bestRedNbr_eq_some_iff G hid i F u w).1 hbr
          have hw_mem : w ∈ G.neighborFinset u := (SimpleGraph.mem_neighborFinset G u w).2 hspec.1.1
          have hfn := findNotify_map_fn hid (G.neighborFinset u) hw_mem
            (fun z => (stage2FNotify i).send 0 (x z))
            (fun z => isRed id i F z)
            (fun z => redGrows G b id i F (F.root z))
            (fun z => id (F.root z))
            (fun z => F.depth z)
            (fun z _ => hsend z) hspec.1.2
          have hbrs : (x u).bestRedNbr = some (id (F.root w), id w) := by rw [hbr_eq, hbr]; rfl
          rw [hbrs]
          dsimp only
          rw [hfn]
          cases redGrows G b id i F (F.root w) <;> simp [hbrs]
  · intro r hr v
    have hr0 : r = 0 := by omega
    subst hr0
    change ValidMsg b ((stage2FNotify i).send 0 (x v))
    rw [hsend v]
    split_ifs with hrv _
    · have hav : F.alive v = true := (isRed_eq_true_iff id i F v).1 hrv |>.1
      exact ⟨(hbits v).trans (two_pow_lt_two_pow_succ b),
        (hbits (F.root v)).trans (two_pow_lt_two_pow_succ b),
        lt_of_le_of_lt (hdep v hav) (four_mul_cube_lt_two_pow b)⟩
    · exact (hbits v).trans (two_pow_lt_two_pow_succ b)
    · trivial

/-- Stage 2F-down (`D` rounds) exact state formula and message validity. -/
private theorem stage2FDown_sim {b i : ℕ} {id : V → ℕ} (hid : Function.Injective id)
    (hbits : ∀ v, id v < 2 ^ b) {F : ForestState V} (hF : ValidForest G F)
    (hdep : ∀ u, F.alive u = true → F.depth u ≤ phaseDepthBound b)
    (hdep' : ∀ u, (stepForest G b id i F).alive u = true →
      (stepForest G b id i F).depth u ≤ phaseDepthBound b)
    {x : V → ClusterNodeState}
    (hnodeId : ∀ u, (x u).nodeId = id u)
    (hwasBlue : ∀ u, (x u).wasBlue = isBlue id i F u)
    (holdDepth : ∀ u, F.alive u = true → (x u).oldDepth = F.depth u)
    (holdPar : ∀ u, F.alive u = true → (x u).oldParentId = (F.parent u).map id)
    (hprop_init : ∀ u, IsProposer G id i F u → expectedStepState G b id i F (x u) u = x u)
    (hnonprop_out : ∀ u, ¬ IsProposer G id i F u → (x u).propOutcome = none) :
    let D := phaseDepthBound b
    (∀ u, stage2FDown.state G x D u =
      if isBlue id i F u = true then expectedStepState G b id i F (x u) u else x u) ∧
    (∀ r < D, ∀ v, ValidMsg b (stage2FDown.send r (stage2FDown.state G x r v))) := by
  set D := phaseDepthBound b
  have hexp_fields : ∀ u,
      (expectedStepState G b id i F (x u) u).nodeId = id u ∧
      (expectedStepState G b id i F (x u) u).wasBlue = isBlue id i F u ∧
      (expectedStepState G b id i F (x u) u).oldDepth = (x u).oldDepth ∧
      (expectedStepState G b id i F (x u) u).oldParentId = (x u).oldParentId ∧
      (expectedStepState G b id i F (x u) u).propOutcome =
        (match expectedOutcome G b id i F u with
         | none => (x u).propOutcome
         | some o => some o) := by
    intro u
    unfold expectedStepState
    cases ho : expectedOutcome G b id i F u with
    | none => exact ⟨hnodeId u, hwasBlue u, rfl, rfl, rfl⟩
    | some o =>
      cases o with
      | none => exact ⟨hnodeId u, hwasBlue u, rfl, rfl, rfl⟩
      | some p => exact ⟨hnodeId u, hwasBlue u, rfl, rfl, rfl⟩
  have hexp_out : ∀ u, isBlue id i F u = true →
      (expectedStepState G b id i F (x u) u).propOutcome = expectedOutcome G b id i F u := by
    intro u hbu
    rw [(hexp_fields u).2.2.2.2]
    cases ho : expectedOutcome G b id i F u with
    | some o => rfl
    | none =>
      have hnp : ¬ IsProposer G id i F u := by
        intro hp
        have hhi : highestRedAdj G id i F u = some u :=
          ((isProposer_iff_highestRedAdj_eq_self G hF u).1 hp).2
        cases hbr : bestRedNbr G id i F u with
        | none =>
          have hnr := (bestRedNbr_eq_none_iff G id i F u).1 hbr
          rw [((isProposer_iff G id i F u).1 hp).2.1] at hnr; cases hnr
        | some w =>
          simp only [expectedOutcome, hhi, hbr] at ho
          cases hacc : redGrows G b id i F (F.root w) <;> simp [hacc] at ho
      exact hnonprop_out u hnp
  have hinv : ∀ r, ∀ u, stage2FDown.state G x r u =
      if isBlue id i F u = true ∧ F.depth u ≤ r then
        expectedStepState G b id i F (x u) u
      else x u := by
    intro r
    induction r with
    | zero =>
      intro u
      change x u = _
      by_cases hcond : isBlue id i F u = true ∧ F.depth u ≤ 0
      · rw [ite_eq_left hcond]
        have hbu := hcond.1
        have hd0 : F.depth u = 0 := by omega
        have hau : F.alive u = true := (isBlue_eq_true_iff id i F u).1 hbu |>.1
        have hpar : F.parent u = none := (hF.parent_none_iff u hau).2 hd0
        have hanc_only : ∀ a, IsAncestor F a u → a = u := by
          intro a h
          cases h with
          | refl _ => rfl
          | step _ hp _ => rw [hpar] at hp; cases hp
        cases hhi : highestRedAdj G id i F u with
        | none =>
          simp [expectedStepState, expectedOutcome, hhi]
        | some v =>
          have hv := (highestRedAdj_eq_some_iff G hF hbu v).1 hhi
          have hvu : v = u := hanc_only v hv.1
          subst v
          exact (hprop_init u hv.2).symm
      · rw [ite_eq_right hcond]
    | succ r ih =>
      set st := stage2FDown.state G x r
      have hsend : ∀ w, stage2FDown.send r (st w) =
          if isBlue id i F w && decide (F.depth w = r) then
            match expectedOutcome G b id i F w with
            | none => .silent
            | some none => ClusterMsg.downDec (id w)
            | some (some (rid, dep)) => ClusterMsg.downAcc (id w) rid dep
          else .silent := by
        intro w
        rw [stage2FDown_send]
        cases hbw : isBlue id i F w with
        | false =>
          have hst : st w = x w := by rw [ih w, ite_eq_right (by simp [hbw])]
          rw [hst]
          simp [hwasBlue w, hbw]
        | true =>
          have haw : F.alive w = true := (isBlue_eq_true_iff id i F w).1 hbw |>.1
          by_cases hdw : F.depth w = r
          · have hst : st w = expectedStepState G b id i F (x w) w := by
              rw [ih w, ite_eq_left ⟨hbw, by omega⟩]
            have hf := hexp_fields w
            have hcond_l : ((expectedStepState G b id i F (x w) w).wasBlue &&
                ((expectedStepState G b id i F (x w) w).oldDepth == r)) = true := by
              rw [hf.2.1, hbw, hf.2.2.1, holdDepth w haw, hdw, beq_self_eq_true]; rfl
            rw [hst, ite_eq_left hcond_l, hf.1, hexp_out w hbw]
            simp [hdw]
          · have hbeq : ((x w).oldDepth == r) = false := by
              rw [holdDepth w haw]; exact beq_false_of_ne hdw
            have hf := hexp_fields w
            by_cases hle : F.depth w ≤ r
            · have hst : st w = expectedStepState G b id i F (x w) w := by
                rw [ih w, ite_eq_left ⟨hbw, hle⟩]
              have hcond_f : ((expectedStepState G b id i F (x w) w).wasBlue &&
                  ((expectedStepState G b id i F (x w) w).oldDepth == r)) = false := by
                rw [hf.2.1, hbw, hf.2.2.1, hbeq]; rfl
              rw [hst, hcond_f]; simp [hdw]
            · have hst : st w = x w := by rw [ih w, ite_eq_right (fun h => hle h.2)]
              have hcond_f : ((x w).wasBlue && ((x w).oldDepth == r)) = false := by
                rw [hwasBlue w, hbw, hbeq]; rfl
              rw [hst, hcond_f]; simp [hdw]
      intro u
      rw [BroadcastProtocol.state_succ]
      change stage2FDown.recv r (st u)
        ((G.neighborFinset u).val.map fun w => stage2FDown.send r (st w)) = _
      rw [stage2FDown_recv]
      cases hbu : isBlue id i F u with
      | false =>
        have hst : st u = x u := by rw [ih u, ite_eq_right (by simp [hbu])]
        rw [hst]
        simp [hwasBlue u, hbu]
      | true =>
        have hau : F.alive u = true := (isBlue_eq_true_iff id i F u).1 hbu |>.1
        by_cases hdu : F.depth u = r + 1
        · have hst : st u = x u := by rw [ih u, ite_eq_right (fun h => by omega)]
          have hcond_l : ((x u).wasBlue && ((x u).oldDepth == r + 1)) = true := by
            rw [hwasBlue u, hbu, holdDepth u hau, hdu, beq_self_eq_true]; rfl
          rw [hst, ite_eq_left hcond_l, ite_eq_left ⟨rfl, by omega⟩]
          cases hp : F.parent u with
          | none =>
            have h0 := (hF.parent_none_iff u hau).1 hp
            omega
          | some p =>
            obtain ⟨hp_a, hadj, hp_rt, hp_dep⟩ := hF.parent_spec u p hau hp
            have hp_blue : isBlue id i F p = true := by
              have hbit := (isBlue_eq_true_iff id i F u).1 hbu |>.2
              exact (isBlue_eq_true_iff id i F p).2 ⟨hp_a, hp_rt ▸ hbit⟩
            have hp_mem : p ∈ G.neighborFinset u := (SimpleGraph.mem_neighborFinset G u p).2 hadj
            have hpd : F.depth p = r := by omega
            have hfd := findDown_map_fn hid (G.neighborFinset u) hp_mem
              (fun w => stage2FDown.send r (st w))
              (fun w => isBlue id i F w && decide (F.depth w = r))
              (expectedOutcome G b id i F)
              (fun w _ => hsend w)
              (by simp [hp_blue, hpd])
            have hop : (x u).oldParentId = some (id p) := by
              rw [holdPar u hau, hp]; rfl
            rw [hop]
            dsimp only
            rw [hfd]
            by_cases hpu : IsProposer G id i F u
            · have hp_hi : highestRedAdj G id i F p = none := by
                rw [highestRedAdj_eq_none_iff G hF hp_a]
                intro a ha
                have hne : a ≠ u := by
                  rintro rfl
                  have := (ha.spec hF).2.2.2
                  omega
                exact ((isProposer_iff G id i F u).1 hpu).2.2 a (IsAncestor.step hau hp ha) hne
              have hp_out : expectedOutcome G b id i F p = none := by
                simp [expectedOutcome, hp_hi]
              rw [hp_out]
              exact (hprop_init u hpu).symm
            · cases hhi : highestRedAdj G id i F u with
              | none =>
                have hp_hi : highestRedAdj G id i F p = none := by
                  rw [highestRedAdj_eq_none_iff G hF hp_a]
                  intro a ha
                  exact (highestRedAdj_eq_none_iff G hF hau).1 hhi a (IsAncestor.step hau hp ha)
                simp [expectedStepState, expectedOutcome, hhi, hp_hi]
              | some v =>
                have hv := (highestRedAdj_eq_some_iff G hF hbu v).1 hhi
                have hvu_ne : v ≠ u := by
                  rintro rfl
                  exact hpu hv.2
                have hvp : IsAncestor F v p := hv.1.of_ne_parent hvu_ne hp
                have hp_hi : highestRedAdj G id i F p = some v :=
                  (highestRedAdj_eq_some_iff G hF hp_blue v).2 ⟨hvp, hv.2⟩
                have hdv_le : F.depth v ≤ F.depth p := (hvp.spec hF).2.2.2
                simp only [expectedStepState, expectedOutcome, hhi, hp_hi]
                cases hbr : bestRedNbr G id i F v with
                | none => rfl
                | some w =>
                  cases hacc : redGrows G b id i F (F.root w) with
                  | false =>
                    simp only [hacc, Bool.false_eq_true, ↓reduceIte, hop]
                  | true =>
                    have hdep_eq : (F.depth p - F.depth v) + F.depth w + 1 + 1 =
                        (F.depth u - F.depth v) + F.depth w + 1 := by omega
                    simp only [hacc, ↓reduceIte, hdep_eq, hop]
        · have hbeq : ((x u).oldDepth == r + 1) = false := by
            rw [holdDepth u hau]; exact beq_false_of_ne hdu
          have hf := hexp_fields u
          by_cases hle : F.depth u ≤ r
          · have hst : st u = expectedStepState G b id i F (x u) u := by
              rw [ih u, ite_eq_left ⟨hbu, hle⟩]
            have hcond_f : ((expectedStepState G b id i F (x u) u).wasBlue &&
                ((expectedStepState G b id i F (x u) u).oldDepth == r + 1)) = false := by
              rw [hf.2.1, hbu, hf.2.2.1, hbeq]; rfl
            rw [hst, hcond_f, ite_eq_right Bool.false_ne_true, ite_eq_left ⟨rfl, by omega⟩]
          · have hst : st u = x u := by rw [ih u, ite_eq_right (fun h => hle h.2)]
            have hcond_f : ((x u).wasBlue && ((x u).oldDepth == r + 1)) = false := by
              rw [hwasBlue u, hbu, hbeq]; rfl
            rw [hst, hcond_f, ite_eq_right Bool.false_ne_true,
              ite_eq_right (fun h => hle (by omega))]
  refine ⟨fun u => ?_, fun r hr v => ?_⟩
  · rw [hinv D u]
    by_cases hbu : isBlue id i F u = true
    · have hau : F.alive u = true := (isBlue_eq_true_iff id i F u).1 hbu |>.1
      rw [ite_eq_left ⟨hbu, hdep u hau⟩, ite_eq_left hbu]
    · rw [ite_eq_right (fun h => hbu h.1), ite_eq_right hbu]
  · rw [stage2FDown_send]
    cases hbv : isBlue id i F v with
    | false =>
      have hst : stage2FDown.state G x r v = x v := by
        rw [hinv r v, ite_eq_right (by simp [hbv])]
      rw [hst]
      simp only [hwasBlue v, hbv, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      trivial
    | true =>
      have hav : F.alive v = true := (isBlue_eq_true_iff id i F v).1 hbv |>.1
      by_cases hdv : F.depth v = r
      · have hst : stage2FDown.state G x r v = expectedStepState G b id i F (x v) v := by
          rw [hinv r v, ite_eq_left ⟨hbv, by omega⟩]
        have hf := hexp_fields v
        have hcond_l : ((expectedStepState G b id i F (x v) v).wasBlue &&
            ((expectedStepState G b id i F (x v) v).oldDepth == r)) = true := by
          rw [hf.2.1, hbv, hf.2.2.1, holdDepth v hav, hdv, beq_self_eq_true]; rfl
        rw [hst, ite_eq_left hcond_l, hf.1, hexp_out v hbv]
        unfold expectedOutcome
        cases hhi : highestRedAdj G id i F v with
        | none => dsimp only; trivial
        | some p =>
          dsimp only
          cases hbr : bestRedNbr G id i F p with
          | none => dsimp only; trivial
          | some w =>
            dsimp only
            cases hacc : redGrows G b id i F (F.root w) with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              exact (hbits v).trans (two_pow_lt_two_pow_succ b)
            | true =>
              simp only [↓reduceIte]
              have hsf := stepForest_of_isBlue_accepted G hid hbv hhi hbr hacc
              have hsf_dep : (F.depth v - F.depth p) + F.depth w + 1 ≤ D := by
                rw [← hsf.2.2.2.1]
                exact hdep' v hsf.1
              exact ⟨(hbits v).trans (two_pow_lt_two_pow_succ b),
                (hbits (F.root w)).trans (two_pow_lt_two_pow_succ b),
                lt_of_le_of_lt hsf_dep (four_mul_cube_lt_two_pow b)⟩
      · have hbeq : ((x v).oldDepth == r) = false := by
          rw [holdDepth v hav]; exact beq_false_of_ne hdv
        have hf := hexp_fields v
        by_cases hle : F.depth v ≤ r
        · have hst : stage2FDown.state G x r v = expectedStepState G b id i F (x v) v := by
            rw [hinv r v, ite_eq_left ⟨hbv, hle⟩]
          have hcond_f : ((expectedStepState G b id i F (x v) v).wasBlue &&
              ((expectedStepState G b id i F (x v) v).oldDepth == r)) = false := by
            rw [hf.2.1, hbv, hf.2.2.1, hbeq]; rfl
          rw [hst, hcond_f]; trivial
        · have hst : stage2FDown.state G x r v = x v := by
            rw [hinv r v, ite_eq_right (fun h => hle h.2)]
          have hcond_f : ((x v).wasBlue && ((x v).oldDepth == r)) = false := by
            rw [hwasBlue v, hbv, hbeq]; rfl
          rw [hst, hcond_f]; trivial

/-! ### Composed one-step protocol simulation (`stepProto_sim`) -/

/-- `stepProto b i` run for `stepRounds b = 5 D + 3` rounds (with `1 ≤ b`) computes
`stepForest G b id i F`, preserves `ndColor`, and sends only `ValidMsg b` messages. -/
theorem stepProto_sim {b i : ℕ} (hb : 1 ≤ b) {id : V → ℕ} (hid : Function.Injective id)
    (hbits : ∀ v, id v < 2 ^ b) {F : ForestState V} (hF : ValidForest G F)
    (hdep : ∀ u, F.alive u = true → F.depth u ≤ phaseDepthBound b)
    (hdep' : ∀ u, (stepForest G b id i F).alive u = true →
      (stepForest G b id i F).depth u ≤ phaseDepthBound b)
    {x : V → ClusterNodeState} (hx : MatchesForest id F x) :
    let st := (stepProto b i).state G x (stepRounds b)
    MatchesForest id (stepForest G b id i F) st ∧
    (∀ u, (st u).ndColor = (x u).ndColor) ∧
    (∀ r < stepRounds b, ∀ v, ValidMsg b ((stepProto b i).send r ((stepProto b i).state G x r v)))
    := by
  let D := phaseDepthBound b
  let x1 := (stage2A i).state G x 1
  let x2 := (stage2B i).state G x1 D
  let x3 := (stage2C b i).state G x2 D
  let x4 := (stage2D i).state G x3 1
  let x5 := (stage2EUp b i).state G x4 D
  let x6 := (stage2EDown b i).state G x5 D
  let x7 := (stage2FNotify i).state G x6 1
  let x8 := stage2FDown.state G x7 D
  -- Stage 2A
  obtain ⟨hx1_eq, hv1⟩ := stage2A_sim G hid hbits hx
  change ∀ u, x1 u = _ at hx1_eq
  have hx1_mf : MatchesForest id F x1 :=
    ⟨fun u => by rw [hx1_eq u]; exact hx.nodeId_eq u,
     fun u => by rw [hx1_eq u]; exact hx.alive_eq u,
     fun u hu => by rw [hx1_eq u]; exact hx.rootId_eq u hu,
     fun u hu => by rw [hx1_eq u]; exact hx.parentId_eq u hu,
     fun u hu => by rw [hx1_eq u]; exact hx.depth_eq u hu⟩
  have hx1_nd : ∀ u, (x1 u).ndColor = (x u).ndColor := fun u => by rw [hx1_eq u]
  have hx1_wb : ∀ u, (x1 u).wasBlue = isBlue id i F u := fun u => by rw [hx1_eq u]
  have hx1_od : ∀ u, F.alive u = true → (x1 u).oldDepth = F.depth u := fun u hu => by
    rw [hx1_eq u]; exact hx.depth_eq u hu
  have hx1_op : ∀ u, F.alive u = true → (x1 u).oldParentId = (F.parent u).map id := fun u hu => by
    rw [hx1_eq u]; exact hx.parentId_eq u hu
  have hx1_best : ∀ u, (x1 u).bestRedNbr =
      (bestRedNbr G id i F u).map fun w => (id (F.root w), id w) := fun u => by rw [hx1_eq u]
  have hx1_sub : ∀ u, (x1 u).subSize = 1 := fun u => by rw [hx1_eq u]
  have hx1_po : ∀ u, (x1 u).propOutcome = none := fun u => by rw [hx1_eq u]
  have hx1_anc0 : ∀ u, isBlue id i F u = true → F.depth u = 0 →
      (x1 u).ancHasRedAdj = (bestRedNbr G id i F u).isSome := by
    intro u hbu hd0
    have hau : F.alive u = true := (isBlue_eq_true_iff id i F u).1 hbu |>.1
    rw [hx1_eq u]
    simp [hx.depth_eq u hau, hd0]
  have hx1_prop0 : ∀ u, isBlue id i F u = true → F.depth u = 0 →
      (x1 u).isProposer = (bestRedNbr G id i F u).isSome := by
    intro u hbu hd0
    have hau : F.alive u = true := (isBlue_eq_true_iff id i F u).1 hbu |>.1
    rw [hx1_eq u]
    simp [hx.depth_eq u hau, hd0]
  -- Stage 2B
  obtain ⟨hx2_eq, hv2⟩ := stage2B_sim G hid hbits hF hdep hx1_mf hx1_best hx1_anc0 hx1_prop0
  change ∀ u, x2 u = _ at hx2_eq
  have hx2_mf : MatchesForest id F x2 :=
    ⟨fun u => by rw [hx2_eq u]; split_ifs <;> exact hx1_mf.nodeId_eq u,
     fun u => by rw [hx2_eq u]; split_ifs <;> exact hx1_mf.alive_eq u,
     fun u hu => by rw [hx2_eq u]; split_ifs <;> exact hx1_mf.rootId_eq u hu,
     fun u hu => by rw [hx2_eq u]; split_ifs <;> exact hx1_mf.parentId_eq u hu,
     fun u hu => by rw [hx2_eq u]; split_ifs <;> exact hx1_mf.depth_eq u hu⟩
  have hx2_nd : ∀ u, (x2 u).ndColor = (x u).ndColor := fun u => by
    rw [hx2_eq u]; split_ifs <;> exact hx1_nd u
  have hx2_wb : ∀ u, (x2 u).wasBlue = isBlue id i F u := fun u => by
    rw [hx2_eq u]; split_ifs <;> exact hx1_wb u
  have hx2_od : ∀ u, F.alive u = true → (x2 u).oldDepth = F.depth u := fun u hu => by
    rw [hx2_eq u]; split_ifs <;> exact hx1_od u hu
  have hx2_op : ∀ u, F.alive u = true → (x2 u).oldParentId = (F.parent u).map id := fun u hu => by
    rw [hx2_eq u]; split_ifs <;> exact hx1_op u hu
  have hx2_best : ∀ u, (x2 u).bestRedNbr =
      (bestRedNbr G id i F u).map fun w => (id (F.root w), id w) := fun u => by
    rw [hx2_eq u]; split_ifs <;> exact hx1_best u
  have hx2_prop : ∀ u, isBlue id i F u = true →
      (x2 u).isProposer = isProposerB G id i F u := fun u hbu => by
    rw [hx2_eq u, ite_eq_left hbu]
  have hx2_sub : ∀ u, (x2 u).subSize = 1 := fun u => by
    rw [hx2_eq u]; split_ifs <;> exact hx1_sub u
  have hx2_po : ∀ u, (x2 u).propOutcome = none := fun u => by
    rw [hx2_eq u]; split_ifs <;> exact hx1_po u
  -- Stage 2C
  obtain ⟨hx3_eq, hv3⟩ := stage2C_sim G hid hbits hF hdep hx2_mf hx2_sub
  change ∀ u, x3 u = _ at hx3_eq
  have hx3_mf : MatchesForest id F x3 :=
    ⟨fun u => by rw [hx3_eq u]; split_ifs <;> exact hx2_mf.nodeId_eq u,
     fun u => by rw [hx3_eq u]; split_ifs <;> exact hx2_mf.alive_eq u,
     fun u hu => by rw [hx3_eq u]; split_ifs <;> exact hx2_mf.rootId_eq u hu,
     fun u hu => by rw [hx3_eq u]; split_ifs <;> exact hx2_mf.parentId_eq u hu,
     fun u hu => by rw [hx3_eq u]; split_ifs <;> exact hx2_mf.depth_eq u hu⟩
  have hx3_nd : ∀ u, (x3 u).ndColor = (x u).ndColor := fun u => by
    rw [hx3_eq u]; split_ifs <;> exact hx2_nd u
  have hx3_wb : ∀ u, (x3 u).wasBlue = isBlue id i F u := fun u => by
    rw [hx3_eq u]; split_ifs <;> exact hx2_wb u
  have hx3_od : ∀ u, F.alive u = true → (x3 u).oldDepth = F.depth u := fun u hu => by
    rw [hx3_eq u]; split_ifs <;> exact hx2_od u hu
  have hx3_op : ∀ u, F.alive u = true → (x3 u).oldParentId = (F.parent u).map id := fun u hu => by
    rw [hx3_eq u]; split_ifs <;> exact hx2_op u hu
  have hx3_best : ∀ u, (x3 u).bestRedNbr =
      (bestRedNbr G id i F u).map fun w => (id (F.root w), id w) := fun u => by
    rw [hx3_eq u]; split_ifs <;> exact hx2_best u
  have hx3_prop : ∀ u, isBlue id i F u = true →
      (x3 u).isProposer = isProposerB G id i F u := fun u hbu => by
    rw [hx3_eq u, ite_eq_left hbu]; exact hx2_prop u hbu
  have hx3_sub : ∀ u, isBlue id i F u = true →
      (x3 u).subSize = (subtreeFinset F u).card := fun u hbu => by
    rw [hx3_eq u, ite_eq_left hbu]
  have hx3_po : ∀ u, (x3 u).propOutcome = none := fun u => by
    rw [hx3_eq u]; split_ifs <;> exact hx2_po u
  -- Stage 2D
  obtain ⟨hx4_eq, hv4⟩ := stage2D_sim G hid hbits hF hx3_mf hx3_best hx3_prop hx3_sub
  change ∀ u, x4 u = _ at hx4_eq
  have hx4_mf : MatchesForest id F x4 :=
    ⟨fun u => by rw [hx4_eq u]; exact hx3_mf.nodeId_eq u,
     fun u => by rw [hx4_eq u]; exact hx3_mf.alive_eq u,
     fun u hu => by rw [hx4_eq u]; exact hx3_mf.rootId_eq u hu,
     fun u hu => by rw [hx4_eq u]; exact hx3_mf.parentId_eq u hu,
     fun u hu => by rw [hx4_eq u]; exact hx3_mf.depth_eq u hu⟩
  have hx4_nd : ∀ u, (x4 u).ndColor = (x u).ndColor := fun u => by rw [hx4_eq u]; exact hx3_nd u
  have hx4_wb : ∀ u, (x4 u).wasBlue = isBlue id i F u := fun u => by rw [hx4_eq u]; exact hx3_wb u
  have hx4_od : ∀ u, F.alive u = true → (x4 u).oldDepth = F.depth u := fun u hu => by
    rw [hx4_eq u]; exact hx3_od u hu
  have hx4_op : ∀ u, F.alive u = true → (x4 u).oldParentId = (F.parent u).map id := fun u hu => by
    rw [hx4_eq u]; exact hx3_op u hu
  have hx4_best : ∀ u, (x4 u).bestRedNbr =
      (bestRedNbr G id i F u).map fun w => (id (F.root w), id w) := fun u => by
    rw [hx4_eq u]; exact hx3_best u
  have hx4_prop : ∀ u, isBlue id i F u = true →
      (x4 u).isProposer = isProposerB G id i F u := fun u hbu => by
    rw [hx4_eq u]; exact hx3_prop u hbu
  have hx4_po : ∀ u, (x4 u).propOutcome = none := fun u => by rw [hx4_eq u]; exact hx3_po u
  have hx4_rsz : ∀ u, (x4 u).redSubSize = 1 := fun u => by rw [hx4_eq u]
  have hx4_rpr : ∀ u, (x4 u).redSubProp = localProp G id i F u := fun u => by rw [hx4_eq u]
  -- Stage 2E-up
  obtain ⟨hx5_eq, hv5⟩ := stage2EUp_sim G hid hbits hF hdep hx4_mf hx4_rsz hx4_rpr
  change ∀ u, x5 u = _ at hx5_eq
  have hx5_mf : MatchesForest id F x5 :=
    ⟨fun u => by rw [hx5_eq u]; split_ifs <;> exact hx4_mf.nodeId_eq u,
     fun u => by rw [hx5_eq u]; split_ifs <;> exact hx4_mf.alive_eq u,
     fun u hu => by rw [hx5_eq u]; split_ifs <;> exact hx4_mf.rootId_eq u hu,
     fun u hu => by rw [hx5_eq u]; split_ifs <;> exact hx4_mf.parentId_eq u hu,
     fun u hu => by rw [hx5_eq u]; split_ifs <;> exact hx4_mf.depth_eq u hu⟩
  have hx5_nd : ∀ u, (x5 u).ndColor = (x u).ndColor := fun u => by
    rw [hx5_eq u]; split_ifs <;> exact hx4_nd u
  have hx5_wb : ∀ u, (x5 u).wasBlue = isBlue id i F u := fun u => by
    rw [hx5_eq u]; split_ifs <;> exact hx4_wb u
  have hx5_od : ∀ u, F.alive u = true → (x5 u).oldDepth = F.depth u := fun u hu => by
    rw [hx5_eq u]; split_ifs <;> exact hx4_od u hu
  have hx5_op : ∀ u, F.alive u = true → (x5 u).oldParentId = (F.parent u).map id := fun u hu => by
    rw [hx5_eq u]; split_ifs <;> exact hx4_op u hu
  have hx5_best : ∀ u, (x5 u).bestRedNbr =
      (bestRedNbr G id i F u).map fun w => (id (F.root w), id w) := fun u => by
    rw [hx5_eq u]; split_ifs <;> exact hx4_best u
  have hx5_prop : ∀ u, isBlue id i F u = true →
      (x5 u).isProposer = isProposerB G id i F u := fun u hbu => by
    rw [hx5_eq u]; split_ifs <;> exact hx4_prop u hbu
  have hx5_po : ∀ u, (x5 u).propOutcome = none := fun u => by
    rw [hx5_eq u]; split_ifs <;> exact hx4_po u
  have hx5_rsz : ∀ u, isRed id i F u = true → (x5 u).redSubSize = (subtreeFinset F u).card :=
    fun u hru => by rw [hx5_eq u, ite_eq_left hru]
  have hx5_rpr : ∀ u, isRed id i F u = true → (x5 u).redSubProp = subtreeProp G id i F u :=
    fun u hru => by rw [hx5_eq u, ite_eq_left hru]
  -- Stage 2E-down
  obtain ⟨hx6_eq, hv6⟩ := stage2EDown_sim G hb hid hbits hF hdep hx5_mf hx5_rsz hx5_rpr
  change ∀ u, x6 u = _ at hx6_eq
  have hx6_mf : MatchesForest id F x6 :=
    ⟨fun u => by rw [hx6_eq u]; split_ifs <;> exact hx5_mf.nodeId_eq u,
     fun u => by rw [hx6_eq u]; split_ifs <;> exact hx5_mf.alive_eq u,
     fun u hu => by rw [hx6_eq u]; split_ifs <;> exact hx5_mf.rootId_eq u hu,
     fun u hu => by rw [hx6_eq u]; split_ifs <;> exact hx5_mf.parentId_eq u hu,
     fun u hu => by rw [hx6_eq u]; split_ifs <;> exact hx5_mf.depth_eq u hu⟩
  have hx6_nd : ∀ u, (x6 u).ndColor = (x u).ndColor := fun u => by
    rw [hx6_eq u]; split_ifs <;> exact hx5_nd u
  have hx6_wb : ∀ u, (x6 u).wasBlue = isBlue id i F u := fun u => by
    rw [hx6_eq u]; split_ifs <;> exact hx5_wb u
  have hx6_od : ∀ u, F.alive u = true → (x6 u).oldDepth = F.depth u := fun u hu => by
    rw [hx6_eq u]; split_ifs <;> exact hx5_od u hu
  have hx6_op : ∀ u, F.alive u = true → (x6 u).oldParentId = (F.parent u).map id := fun u hu => by
    rw [hx6_eq u]; split_ifs <;> exact hx5_op u hu
  have hx6_best : ∀ u, (x6 u).bestRedNbr =
      (bestRedNbr G id i F u).map fun w => (id (F.root w), id w) := fun u => by
    rw [hx6_eq u]; split_ifs <;> exact hx5_best u
  have hx6_prop : ∀ u, isBlue id i F u = true →
      (x6 u).isProposer = isProposerB G id i F u := fun u hbu => by
    rw [hx6_eq u]; split_ifs <;> exact hx5_prop u hbu
  have hx6_po : ∀ u, (x6 u).propOutcome = none := fun u => by
    rw [hx6_eq u]; split_ifs <;> exact hx5_po u
  have hx6_acc : ∀ u, isRed id i F u = true →
      (x6 u).accepted = redGrows G b id i F (F.root u) := fun u hru => by
    rw [hx6_eq u, ite_eq_left hru]
  -- Stage 2F-notify
  obtain ⟨hx7_eq, hv7⟩ := stage2FNotify_sim G hid hbits hF hdep hx6_mf hx6_best hx6_prop hx6_acc
  change ∀ u, x7 u = _ at hx7_eq
  have hx7_nid : ∀ u, (x7 u).nodeId = id u := fun u => by
    rw [hx7_eq u]
    split_ifs
    · cases bestRedNbr G id i F u with
      | none => exact hx6_mf.nodeId_eq u
      | some w => dsimp only; split_ifs <;> exact hx6_mf.nodeId_eq u
    · exact hx6_mf.nodeId_eq u
  have hx7_nd : ∀ u, (x7 u).ndColor = (x u).ndColor := fun u => by
    rw [hx7_eq u]
    split_ifs
    · cases bestRedNbr G id i F u with
      | none => exact hx6_nd u
      | some w => dsimp only; split_ifs <;> exact hx6_nd u
    · exact hx6_nd u
  have hx7_wb : ∀ u, (x7 u).wasBlue = isBlue id i F u := fun u => by
    rw [hx7_eq u]
    split_ifs
    · cases bestRedNbr G id i F u with
      | none => exact hx6_wb u
      | some w => dsimp only; split_ifs <;> exact hx6_wb u
    · exact hx6_wb u
  have hx7_od : ∀ u, F.alive u = true → (x7 u).oldDepth = F.depth u := fun u hu => by
    rw [hx7_eq u]
    split_ifs
    · cases bestRedNbr G id i F u with
      | none => exact hx6_od u hu
      | some w => dsimp only; split_ifs <;> exact hx6_od u hu
    · exact hx6_od u hu
  have hx7_op : ∀ u, F.alive u = true → (x7 u).oldParentId = (F.parent u).map id := fun u hu => by
    rw [hx7_eq u]
    split_ifs
    · cases bestRedNbr G id i F u with
      | none => exact hx6_op u hu
      | some w => dsimp only; split_ifs <;> exact hx6_op u hu
    · exact hx6_op u hu
  have hx7_prop_init : ∀ u, IsProposer G id i F u → expectedStepState G b id i F (x7 u) u = x7 u :=
    by
    intro u hp
    have hpb : isProposerB G id i F u = true := (isProposerB_eq_true_iff G hF u).2 hp
    have hhi : highestRedAdj G id i F u = some u :=
      ((isProposer_iff_highestRedAdj_eq_self G hF u).1 hp).2
    have hau : F.alive u = true :=
      (isBlue_eq_true_iff id i F u).1 ((isProposer_iff G id i F u).1 hp).1 |>.1
    rw [hx7_eq u, ite_eq_left hpb]
    unfold expectedStepState expectedOutcome
    rw [hhi]
    dsimp only
    cases hbr : bestRedNbr G id i F u with
    | none => rfl
    | some w =>
      dsimp only
      cases hacc : redGrows G b id i F (F.root w) with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
      | true =>
        simp only [↓reduceIte, Nat.sub_self, zero_add]
        have hal : (x6 u).alive = true := (hx6_mf.alive_eq u).trans hau
        cases hx6u : x6 u
        simp_all
  have hx7_nonprop_out : ∀ u, ¬ IsProposer G id i F u → (x7 u).propOutcome = none := fun u hnp => by
    have hpf : isProposerB G id i F u ≠ true := fun h => hnp ((isProposerB_eq_true_iff G hF u).1 h)
    rw [hx7_eq u, ite_eq_right hpf]; exact hx6_po u
  -- Stage 2F-down
  obtain ⟨hx8_eq, hv8⟩ := stage2FDown_sim G hid hbits hF hdep hdep' hx7_nid hx7_wb hx7_od hx7_op
    hx7_prop_init hx7_nonprop_out
  change ∀ u, x8 u = _ at hx8_eq
  -- Equate `(stepProto b i).state G x (stepRounds b)` with `x8` and compose `ValidMsg b`.
  set P7 := seqEndo (stage2FNotify i) 1 stage2FDown
  set P6 := seqEndo (stage2EDown b i) D P7
  set P5 := seqEndo (stage2EUp b i) D P6
  set P4 := seqEndo (stage2D i) 1 P5
  set P3 := seqEndo (stage2C b i) D P4
  set P2 := seqEndo (stage2B i) D P3
  have hst_eq : ∀ u, (stepProto b i).state G x (stepRounds b) u = x8 u := by
    intro u
    have hr_eq : stepRounds b = 1 + (D + (D + (1 + (D + (D + (1 + D)))))) :=
      stepRounds_eq_nested b
    rw [hr_eq]
    change (seqEndo (stage2A i) 1 P2).state G x (1 + (D + (D + (1 + (D + (D + (1 + D))))))) u = _
    rw [seqEndo_state_add _ rfl _ _ rfl]
    change (seqEndo (stage2B i) D P3).state G x1 (D + (D + (1 + (D + (D + (1 + D)))))) u = _
    rw [seqEndo_state_add _ rfl _ _ rfl]
    change (seqEndo (stage2C b i) D P4).state G x2 (D + (1 + (D + (D + (1 + D))))) u = _
    rw [seqEndo_state_add _ rfl _ _ rfl]
    change (seqEndo (stage2D i) 1 P5).state G x3 (1 + (D + (D + (1 + D)))) u = _
    rw [seqEndo_state_add _ rfl _ _ rfl]
    change (seqEndo (stage2EUp b i) D P6).state G x4 (D + (D + (1 + D))) u = _
    rw [seqEndo_state_add _ rfl _ _ rfl]
    change (seqEndo (stage2EDown b i) D P7).state G x5 (D + (1 + D)) u = _
    rw [seqEndo_state_add _ rfl _ _ rfl]
    change (seqEndo (stage2FNotify i) 1 stage2FDown).state G x6 (1 + D) u = _
    rw [seqEndo_state_add _ rfl _ _ rfl]
  have hvalid : ∀ r < stepRounds b, ∀ v,
      ValidMsg b ((stepProto b i).send r ((stepProto b i).state G x r v)) := by
    have h7 : ∀ r < 1 + D, ∀ v, ValidMsg b (P7.send r (P7.state G x6 r v)) :=
      seqEndo_send_valid _ _ rfl rfl x6 hv7 hv8
    have h6 : ∀ r < D + (1 + D), ∀ v, ValidMsg b (P6.send r (P6.state G x5 r v)) :=
      seqEndo_send_valid _ _ rfl rfl x5 hv6 h7
    have h5 : ∀ r < D + (D + (1 + D)), ∀ v, ValidMsg b (P5.send r (P5.state G x4 r v)) :=
      seqEndo_send_valid _ _ rfl rfl x4 hv5 h6
    have h4 : ∀ r < 1 + (D + (D + (1 + D))), ∀ v, ValidMsg b (P4.send r (P4.state G x3 r v)) :=
      seqEndo_send_valid _ _ rfl rfl x3 hv4 h5
    have h3 : ∀ r < D + (1 + (D + (D + (1 + D)))), ∀ v,
        ValidMsg b (P3.send r (P3.state G x2 r v)) :=
      seqEndo_send_valid _ _ rfl rfl x2 hv3 h4
    have h2 : ∀ r < D + (D + (1 + (D + (D + (1 + D))))), ∀ v,
        ValidMsg b (P2.send r (P2.state G x1 r v)) :=
      seqEndo_send_valid _ _ rfl rfl x1 hv2 h3
    have h1 := seqEndo_send_valid (stage2A i) P2 rfl rfl x hv1 h2
    intro r hr v
    have hr' : r < 1 + (D + (D + (1 + (D + (D + (1 + D)))))) := (stepRounds_eq_nested b) ▸ hr
    exact h1 r hr' v
  -- Verify `MatchesForest id (stepForest G b id i F) x8` using the `stepForest_of_*` lemmas.
  have hnp_blue : ∀ u, isBlue id i F u = false → isProposerB G id i F u ≠ true := fun u hnb h => by
    have := ((isProposer_iff G id i F u).1 ((isProposerB_eq_true_iff G hF u).1 h)).1
    rw [hnb] at this; cases this
  have hnp_none : ∀ u, highestRedAdj G id i F u = none → isProposerB G id i F u ≠ true :=
    fun u hhi h => by
      have := ((isProposer_iff_highestRedAdj_eq_self G hF u).1
        ((isProposerB_eq_true_iff G hF u).1 h)).2
      rw [hhi] at this; cases this
  have hx8_mf : MatchesForest id (stepForest G b id i F) x8 := by
    constructor
    · intro u
      rw [hx8_eq u]
      split_ifs
      · unfold expectedStepState
        cases expectedOutcome G b id i F u with
        | none => exact hx7_nid u
        | some o => cases o <;> exact hx7_nid u
      · exact hx7_nid u
    · intro u
      rw [hx8_eq u]
      cases hau : F.alive u with
      | false =>
        have hnb : isBlue id i F u = false := isBlue_of_not_alive id i F hau
        rw [ite_eq_right (by simp [hnb]), hx7_eq u, ite_eq_right (hnp_blue u hnb),
          stepForest_dead G b hau, hx6_mf.alive_eq u, hau]
      | true =>
        rcases (isRed_xor_isBlue id i F u).2 hau with hru | hbu
        · have hnb : isBlue id i F u = false := (isRed_xor_isBlue id i F u).1 hru
          rw [ite_eq_right (by simp [hnb]), hx7_eq u, ite_eq_right (hnp_blue u hnb),
            (stepForest_of_isRed G b hru).1, hx6_mf.alive_eq u, hau]
        · rw [ite_eq_left hbu]
          unfold expectedStepState expectedOutcome
          cases hhi : highestRedAdj G id i F u with
          | none =>
            rw [hx7_eq u, ite_eq_right (hnp_none u hhi), (stepForest_of_isBlue_none G b hbu hhi).1,
              hx6_mf.alive_eq u, hau]
          | some v =>
            have hv := ((highestRedAdj_eq_some_iff G hF hbu v).1 hhi).2
            dsimp only
            cases hbr : bestRedNbr G id i F v with
            | none =>
              have hnr := (bestRedNbr_eq_none_iff G id i F v).1 hbr
              rw [((isProposer_iff G id i F v).1 hv).2.1] at hnr; cases hnr
            | some w =>
              dsimp only
              cases hacc : redGrows G b id i F (F.root w) with
              | false =>
                rw [stepForest_of_isBlue_declined G hbu hhi hbr hacc]; rfl
              | true =>
                rw [(stepForest_of_isBlue_accepted G hid hbu hhi hbr hacc).1]; rfl
    · intro u hu'
      rw [hx8_eq u]
      have hau : F.alive u = true := stepForest_alive_imp G hu'
      rcases (isRed_xor_isBlue id i F u).2 hau with hru | hbu
      · have hnb : isBlue id i F u = false := (isRed_xor_isBlue id i F u).1 hru
        rw [ite_eq_right (by simp [hnb]), hx7_eq u, ite_eq_right (hnp_blue u hnb),
          (stepForest_of_isRed G b hru).2.1, hx6_mf.rootId_eq u hau]
      · rw [ite_eq_left hbu]
        unfold expectedStepState expectedOutcome
        cases hhi : highestRedAdj G id i F u with
        | none =>
          rw [hx7_eq u, ite_eq_right (hnp_none u hhi), (stepForest_of_isBlue_none G b hbu hhi).2.1,
            hx6_mf.rootId_eq u hau]
        | some v =>
          have hv := ((highestRedAdj_eq_some_iff G hF hbu v).1 hhi).2
          dsimp only
          cases hbr : bestRedNbr G id i F v with
          | none =>
            have hnr := (bestRedNbr_eq_none_iff G id i F v).1 hbr
            rw [((isProposer_iff G id i F v).1 hv).2.1] at hnr; cases hnr
          | some w =>
            dsimp only
            cases hacc : redGrows G b id i F (F.root w) with
            | false =>
              have hdel := stepForest_of_isBlue_declined G hbu hhi hbr hacc
              rw [hdel] at hu'; cases hu'
            | true =>
              rw [(stepForest_of_isBlue_accepted G hid hbu hhi hbr hacc).2.1]; rfl
    · intro u hu'
      rw [hx8_eq u]
      have hau : F.alive u = true := stepForest_alive_imp G hu'
      rcases (isRed_xor_isBlue id i F u).2 hau with hru | hbu
      · have hnb : isBlue id i F u = false := (isRed_xor_isBlue id i F u).1 hru
        rw [ite_eq_right (by simp [hnb]), hx7_eq u, ite_eq_right (hnp_blue u hnb),
          (stepForest_of_isRed G b hru).2.2.1, hx6_mf.parentId_eq u hau]
      · rw [ite_eq_left hbu]
        unfold expectedStepState expectedOutcome
        cases hhi : highestRedAdj G id i F u with
        | none =>
          rw [hx7_eq u, ite_eq_right (hnp_none u hhi),
            (stepForest_of_isBlue_none G b hbu hhi).2.2.1, hx6_mf.parentId_eq u hau]
        | some v =>
          have hv := ((highestRedAdj_eq_some_iff G hF hbu v).1 hhi).2
          dsimp only
          cases hbr : bestRedNbr G id i F v with
          | none =>
            have hnr := (bestRedNbr_eq_none_iff G id i F v).1 hbr
            rw [((isProposer_iff G id i F v).1 hv).2.1] at hnr; cases hnr
          | some w =>
            dsimp only
            cases hacc : redGrows G b id i F (F.root w) with
            | false =>
              have hdel := stepForest_of_isBlue_declined G hbu hhi hbr hacc
              rw [hdel] at hu'; cases hu'
            | true =>
              rw [(stepForest_of_isBlue_accepted G hid hbu hhi hbr hacc).2.2.1]
              simp only [↓reduceIte]
              by_cases huv : u = v
              · subst huv
                have hpb : isProposerB G id i F u = true :=
                  (isProposerB_eq_true_iff G hF u).2
                    ((isProposer_iff_highestRedAdj_eq_self G hF u).2 ⟨hbu, hhi⟩)
                rw [hx7_eq u, ite_eq_left hpb, hbr]
                simp only [hacc, ↓reduceIte]; rfl
              · have hpf : isProposerB G id i F u ≠ true := fun h => by
                  have h' := ((isProposer_iff_highestRedAdj_eq_self G hF u).1
                    ((isProposerB_eq_true_iff G hF u).1 h)).2
                  exact huv (Option.some.inj (h'.symm.trans hhi))
                rw [hx7_eq u, ite_eq_right hpf, ite_eq_right huv]
                exact hx6_mf.parentId_eq u hau
    · intro u hu'
      rw [hx8_eq u]
      have hau : F.alive u = true := stepForest_alive_imp G hu'
      rcases (isRed_xor_isBlue id i F u).2 hau with hru | hbu
      · have hnb : isBlue id i F u = false := (isRed_xor_isBlue id i F u).1 hru
        rw [ite_eq_right (by simp [hnb]), hx7_eq u, ite_eq_right (hnp_blue u hnb),
          (stepForest_of_isRed G b hru).2.2.2.1, hx6_mf.depth_eq u hau]
      · rw [ite_eq_left hbu]
        unfold expectedStepState expectedOutcome
        cases hhi : highestRedAdj G id i F u with
        | none =>
          rw [hx7_eq u, ite_eq_right (hnp_none u hhi),
            (stepForest_of_isBlue_none G b hbu hhi).2.2.2.1, hx6_mf.depth_eq u hau]
        | some v =>
          have hv := ((highestRedAdj_eq_some_iff G hF hbu v).1 hhi).2
          dsimp only
          cases hbr : bestRedNbr G id i F v with
          | none =>
            have hnr := (bestRedNbr_eq_none_iff G id i F v).1 hbr
            rw [((isProposer_iff G id i F v).1 hv).2.1] at hnr; cases hnr
          | some w =>
            dsimp only
            cases hacc : redGrows G b id i F (F.root w) with
            | false =>
              have hdel := stepForest_of_isBlue_declined G hbu hhi hbr hacc
              rw [hdel] at hu'; cases hu'
            | true =>
              rw [(stepForest_of_isBlue_accepted G hid hbu hhi hbr hacc).2.2.2.1]; rfl
  have hx8_nd : ∀ u, (x8 u).ndColor = (x u).ndColor := fun u => by
    rw [hx8_eq u]
    split_ifs
    · unfold expectedStepState
      cases expectedOutcome G b id i F u with
      | none => exact hx7_nd u
      | some o => cases o <;> exact hx7_nd u
    · exact hx7_nd u
  refine ⟨?_, fun u => by rw [hst_eq u]; exact hx8_nd u, hvalid⟩
  exact ⟨fun u => by rw [hst_eq u]; exact hx8_mf.nodeId_eq u,
    fun u => by rw [hst_eq u]; exact hx8_mf.alive_eq u,
    fun u hu => by rw [hst_eq u]; exact hx8_mf.rootId_eq u hu,
    fun u hu => by rw [hst_eq u]; exact hx8_mf.parentId_eq u hu,
    fun u hu => by rw [hst_eq u]; exact hx8_mf.depth_eq u hu⟩

end StagesEF

end Papers.arxiv_2210_11784
