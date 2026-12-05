module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Ghaffari, "Local Computation of
   Maximal Independent Set", arXiv:2210.01104, https://arxiv.org/abs/2210.01104. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_01104.LocalBounds
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# LCA Simulation of the `T`-Round Near-MIS LOCAL Algorithm (Lemma 2.3)

Operational Local Computation Algorithm (`LCAQueryTree`) simulating the `T`-round LOCAL algorithm
of `Papers.arxiv_2210_01104.Defs` without direct access to `G` or `ρ` (`main.tex:354-403`):

* `simInit`, `simStep1`, `simRefineStep2`, `simStep2`, `simStep4`, and `simRound`: recursive
  adaptive query tree computing `(localState G cfg ρ t v, (localState G cfg ρ (t - 1) v).pShift)`
  using only `queryAdj` and `queryRand` oracle calls.
* `eval_simRound`: exact agreement `(simRound cfg t v).eval O.lookup ρ =
    (localState G cfg ρ t v, (localState G cfg ρ (t - 1) v).pShift)` for every `AdjListOracle` `O`.
* `totalQueries_simRound_le`: deterministic query bound
  `totalQueries + 1 ≤ (Δ + 1) * (T + 1) * (2 ^ 52 + 4 * K + 8) ^ t` for `t ≤ T`.
* `nearMISLCA` and **Lemma 2.3 (`lem:LCA`, `main.tex:354-356`)**: `lemma_2_3_lca_simulation`,
  returning the exact `NearMISStatus` (`inI` / `inGammaI` / `uncovered`) of any queried vertex `v`
  in deterministic query complexity `(Δ + 2) * (Δ + 1) * (T + 1) * (2 ^ 52 + 4 * K + 8) ^ T`
  (which is `poly(Δ)` whenever `K = O(1)` and `T = O(log Δ)`).
-/

public section

namespace Papers.arxiv_2210_01104

open Finset

section QueryHelpers

variable {V : Type*}

/-- Safe random-tape query returning `randVal ρ u s` (`0` outside `1 ≤ s ≤ cfg.rounds`). -/
def queryRandSafe (cfg : LocalConfig) (u : V) (s : ℕ) :
    LCAQueryTree V cfg.maxDeg cfg.rounds cfg.precBits ℕ :=
  if h : 1 ≤ s ∧ s ≤ cfg.rounds then
    LCAQueryTree.queryRand u ⟨s - 1, by omega⟩ fun ans => LCAQueryTree.ret ans.val
  else
    LCAQueryTree.ret 0

theorem eval_queryRandSafe (cfg : LocalConfig) (adj : V → Fin cfg.maxDeg → Option V)
    (ρ : RandTape V cfg) (u : V) (s : ℕ) :
    (queryRandSafe cfg u s).eval adj ρ = randVal ρ u s := by
  unfold queryRandSafe
  split_ifs with h
  · rw [LCAQueryTree.eval_queryRand, LCAQueryTree.eval_ret, randVal_eq_of_mem ρ u h.1 h.2]
  · rw [LCAQueryTree.eval_ret, randVal_eq_zero_of_not_mem ρ u h]

theorem totalQueries_queryRandSafe_le (cfg : LocalConfig) (adj : V → Fin cfg.maxDeg → Option V)
    (ρ : RandTape V cfg) (u : V) (s : ℕ) :
    (queryRandSafe cfg u s).totalQueries adj ρ ≤ 1 := by
  unfold queryRandSafe
  split_ifs
  · rw [LCAQueryTree.totalQueries_eq, LCAQueryTree.graphQueries_queryRand,
      LCAQueryTree.randQueries_queryRand, LCAQueryTree.graphQueries_ret,
      LCAQueryTree.randQueries_ret]
  · simp

/-- Build `initRelNbrs G cfg ρ v t''` from a known neighbor set `nbrs` by querying `ρ_{t''}(u)`
for each `u ∈ nbrs`. -/
noncomputable def simInitForRound [DecidableEq V] (cfg : LocalConfig) (nbrs : Finset V) (t'' : ℕ) :
    LCAQueryTree V cfg.maxDeg cfg.rounds cfg.precBits (Finset V) :=
  (LCAQueryTree.sequence (nbrs.toList.map fun u =>
    (queryRandSafe cfg u t'').bind fun val =>
      LCAQueryTree.ret (u, belowDyadic cfg val cfg.initShift (t'' - 1)))).bind fun pairs =>
    LCAQueryTree.ret ((pairs.filter fun p => p.2).map Prod.fst).toFinset

theorem eval_simInitForRound [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (cfg : LocalConfig) (O : AdjListOracle G cfg.maxDeg) (ρ : RandTape V cfg) (v : V) {t'' : ℕ}
    (ht1 : 1 ≤ t'') (htT : t'' ≤ cfg.rounds) :
    (simInitForRound cfg (G.neighborFinset v) t'').eval O.lookup ρ =
      initRelNbrs G cfg ρ v t'' := by
  unfold simInitForRound
  rw [LCAQueryTree.eval_bind, LCAQueryTree.eval_sequence, LCAQueryTree.eval_ret]
  ext u
  simp only [List.mem_toFinset, List.mem_map, List.mem_filter, List.map_map, Function.comp_def,
    LCAQueryTree.eval_bind, eval_queryRandSafe, LCAQueryTree.eval_ret, mem_initRelNbrs]
  constructor
  · rintro ⟨⟨w, b⟩, ⟨⟨x, hx, hEq⟩, hb⟩, hwu⟩
    injection hEq with hxw hbx
    subst hxw; subst hwu; subst hbx
    rw [Finset.mem_toList, SimpleGraph.mem_neighborFinset] at hx
    exact ⟨ht1, htT, hx, by simpa [belowDyadic_eq_true_iff] using hb⟩
  · rintro ⟨_, _, hadj, hrand⟩
    refine ⟨(u, belowDyadic cfg (randVal ρ u t'') cfg.initShift (t'' - 1)),
      ⟨⟨u, Finset.mem_toList.mpr ((G.mem_neighborFinset v u).mpr hadj), rfl⟩,
        (belowDyadic_eq_true_iff cfg _ _ _).mpr hrand⟩, rfl⟩

theorem totalQueries_simInitForRound_le [DecidableEq V] (cfg : LocalConfig)
    (adj : V → Fin cfg.maxDeg → Option V) (ρ : RandTape V cfg) (nbrs : Finset V) (t'' : ℕ) :
    (simInitForRound cfg nbrs t'').totalQueries adj ρ ≤ nbrs.card := by
  unfold simInitForRound
  rw [LCAQueryTree.totalQueries_bind, LCAQueryTree.totalQueries_sequence,
    LCAQueryTree.totalQueries_ret, add_zero, List.map_map]
  calc (nbrs.toList.map (fun u =>
        ((queryRandSafe cfg u t'').bind fun val =>
          LCAQueryTree.ret
            (u, belowDyadic cfg val cfg.initShift (t'' - 1))).totalQueries adj ρ)).sum
      ≤ (nbrs.toList.map (fun _ => 1)).sum := by
        refine List.sum_le_sum fun u _ => ?_
        rw [LCAQueryTree.totalQueries_bind, LCAQueryTree.totalQueries_ret, add_zero]
        exact totalQueries_queryRandSafe_le cfg adj ρ u t''
    _ = nbrs.toList.length := by simp
    _ = nbrs.card := Finset.length_toList nbrs

/-- LCA query tree simulating Initialization (`t = 0`) for vertex `v`. -/
noncomputable def simInit [DecidableEq V] (cfg : LocalConfig) (v : V) :
    LCAQueryTree V cfg.maxDeg cfg.rounds cfg.precBits (NodeState V) :=
  (LCAQueryTree.queryAllAdj v).bind fun nbrList =>
    let nbrs := nbrList.toFinset
    (LCAQueryTree.sequence ((List.range cfg.rounds).map fun i =>
      simInitForRound cfg nbrs (i + 1))).bind fun roundSets =>
      let relNbrsFn : ℕ → Finset V := fun t'' =>
        if 1 ≤ t'' ∧ t'' ≤ cfg.rounds then roundSets.getD (t'' - 1) ∅ else ∅
      let stoppedFn : ℕ → Bool := fun t =>
        if 1 ≤ t ∧ t ≤ cfg.rounds then
          decide (2 ^ (5 * (t - 1)) + cfg.threshK < (relNbrsFn t).card)
        else false
      let sleepingFn : ℕ → Bool := fun s =>
        if 1 ≤ s ∧ s ≤ cfg.rounds then
          decide ((Finset.Icc 1 s).filter (fun t =>
            2 ^ (5 * (s - 1)) + cfg.threshK < (relNbrsFn t).card ∨
              (s < 2 * t ∧ 2 ^ (5 * (t - 1)) + cfg.threshK < (relNbrsFn t).card))).Nonempty
        else false
      LCAQueryTree.ret
        { relNbrs := relNbrsFn
          stopped := stoppedFn
          sleeping := sleepingFn
          dead := false
          joinedAt := fun _ => false
          pShift := cfg.initShift }

theorem eval_simInit [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (cfg : LocalConfig) (O : AdjListOracle G cfg.maxDeg) (ρ : RandTape V cfg) (v : V) :
    (simInit cfg v).eval O.lookup ρ = localState G cfg ρ 0 v := by
  have hnbrs : ((LCAQueryTree.queryAllAdj (Δ := cfg.maxDeg) (T := cfg.rounds)
      (B := cfg.precBits) v).eval O.lookup ρ).toFinset = G.neighborFinset v := by
    ext u
    rw [List.mem_toFinset, LCAQueryTree.mem_eval_queryAllAdj, SimpleGraph.mem_neighborFinset]
  unfold simInit
  rw [LCAQueryTree.eval_bind, LCAQueryTree.eval_bind, LCAQueryTree.eval_sequence,
    LCAQueryTree.eval_ret, hnbrs]
  have hrel :
      (fun t'' =>
        if 1 ≤ t'' ∧ t'' ≤ cfg.rounds then
          (((List.range cfg.rounds).map fun i =>
              simInitForRound cfg (G.neighborFinset v) (i + 1)).map
            fun t => t.eval O.lookup ρ).getD (t'' - 1) ∅
        else ∅) = initRelNbrs G cfg ρ v := by
    funext t''
    by_cases h : 1 ≤ t'' ∧ t'' ≤ cfg.rounds
    · simp only [h, and_self, ↓reduceIte, List.map_map, Function.comp_def]
      have hlt : t'' - 1 < ((List.range cfg.rounds).map fun i =>
          (simInitForRound cfg (G.neighborFinset v) (i + 1)).eval O.lookup ρ).length := by
        simp; omega
      rw [List.getD, List.getElem?_eq_getElem hlt, Option.getD_some, List.getElem_map,
        List.getElem_range]
      have heq : t'' - 1 + 1 = t'' := by omega
      rw [heq]
      exact eval_simInitForRound cfg O ρ v h.1 h.2
    · simp only [h, ↓reduceIte]
      ext u
      simp only [Finset.notMem_empty, mem_initRelNbrs, false_iff]
      rintro ⟨h1, h2, _⟩
      exact h ⟨h1, h2⟩
  apply NodeState.ext
  · rw [localState_zero_relNbrs]
    exact hrel
  · funext t
    rw [localState_zero_stopped]
    apply Bool.eq_iff_iff.mpr
    rw [initStopped_eq_true_iff, hrel]
    dsimp only
    split_ifs with h
    · simp [h]
    · constructor
      · intro hc; cases hc
      · rintro ⟨h1, h2, _⟩; exact (h ⟨h1, h2⟩).elim
  · funext s
    rw [localState_zero_sleeping]
    apply Bool.eq_iff_iff.mpr
    rw [initSleeping_eq_true_iff, hrel]
    dsimp only
    split_ifs with h
    · simp [Finset.filter_nonempty_iff, h]
    · constructor
      · intro hc; cases hc
      · rintro ⟨h1, h2, _⟩; exact (h ⟨h1, h2⟩).elim
  · rw [localState_zero_dead]
  · funext r
    rw [localState_zero_joinedAt]
  · rw [localState_zero_pShift]

theorem totalQueries_simInit_le [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (cfg : LocalConfig) (hΔ : ∀ v, G.degree v ≤ cfg.maxDeg)
    (O : AdjListOracle G cfg.maxDeg) (ρ : RandTape V cfg) (v : V) :
    (simInit cfg v).totalQueries O.lookup ρ ≤ cfg.maxDeg * (cfg.rounds + 1) := by
  have hnbrs : ((LCAQueryTree.queryAllAdj (Δ := cfg.maxDeg) (T := cfg.rounds)
      (B := cfg.precBits) v).eval O.lookup ρ).toFinset = G.neighborFinset v := by
    ext u
    rw [List.mem_toFinset, LCAQueryTree.mem_eval_queryAllAdj, SimpleGraph.mem_neighborFinset]
  unfold simInit
  rw [LCAQueryTree.totalQueries_bind, LCAQueryTree.totalQueries_bind,
    LCAQueryTree.totalQueries_sequence, LCAQueryTree.totalQueries_ret, add_zero, hnbrs,
    LCAQueryTree.totalQueries_eq, LCAQueryTree.graphQueries_queryAllAdj,
    LCAQueryTree.randQueries_queryAllAdj, add_zero, List.map_map]
  have hcard : (G.neighborFinset v).card ≤ cfg.maxDeg := by
    rw [G.card_neighborFinset_eq_degree]
    exact hΔ v
  have hsum :
      ((List.range cfg.rounds).map (fun i =>
        (simInitForRound cfg (G.neighborFinset v) (i + 1)).totalQueries O.lookup ρ)).sum ≤
      cfg.rounds * cfg.maxDeg := by
    calc ((List.range cfg.rounds).map (fun i =>
          (simInitForRound cfg (G.neighborFinset v) (i + 1)).totalQueries O.lookup ρ)).sum
        ≤ ((List.range cfg.rounds).map (fun _ => cfg.maxDeg)).sum := by
          refine List.sum_le_sum fun i _ => ?_
          exact (totalQueries_simInitForRound_le cfg O.lookup ρ _ (i + 1)).trans hcard
      _ = cfg.rounds * cfg.maxDeg := by simp
  calc cfg.maxDeg + ((List.range cfg.rounds).map (fun i =>
        (simInitForRound cfg (G.neighborFinset v) (i + 1)).totalQueries O.lookup ρ)).sum
      ≤ cfg.maxDeg + cfg.rounds * cfg.maxDeg := Nat.add_le_add_left hsum _
    _ = cfg.maxDeg * (cfg.rounds + 1) := by ring

end QueryHelpers

/-! ### Step 1, Step 2, and Step 4 Query Subroutines -/

section StepSubroutines

variable {V : Type*} (cfg : LocalConfig)

/-- Step 1 subroutine for round `t + 1`: check whether any neighbor `w ∈ N_r(v)` (`1 ≤ r ≤ t`)
joined `I` in round `r` (performing 0 queries if `v` is already dead or sleeping in round `t + 1`).
-/
noncomputable def simStep1 (t : ℕ)
    (oracle : (r : ℕ) → r ≤ t → V →
      LCAQueryTree V cfg.maxDeg cfg.rounds cfg.precBits (NodeState V × ℕ))
    (stPrev : NodeState V) :
    LCAQueryTree V cfg.maxDeg cfg.rounds cfg.precBits Bool :=
  if stPrev.dead then
    LCAQueryTree.ret true
  else if stPrev.sleeping (t + 1) then
    LCAQueryTree.ret false
  else
    (LCAQueryTree.sequence ((List.finRange t).map fun i =>
      (LCAQueryTree.sequence ((stPrev.relNbrs (i.val + 1)).toList.map fun w =>
        (oracle (i.val + 1) (by omega) w).bind fun res =>
          LCAQueryTree.ret (res.1.joinedAt (i.val + 1)))).bind fun bs =>
        LCAQueryTree.ret (bs.any id))).bind fun roundFlags =>
      LCAQueryTree.ret (roundFlags.any id)

theorem eval_simStep1 [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (O : AdjListOracle G cfg.maxDeg) (ρ : RandTape V cfg) (t : ℕ)
    (oracle : (r : ℕ) → r ≤ t → V →
      LCAQueryTree V cfg.maxDeg cfg.rounds cfg.precBits (NodeState V × ℕ))
    (horacle : ∀ r (hr : r ≤ t) u, (oracle r hr u).eval O.lookup ρ =
      (localState G cfg ρ r u, (localState G cfg ρ (r - 1) u).pShift))
    (v : V) :
    (simStep1 cfg t oracle (localState G cfg ρ t v)).eval O.lookup ρ =
      isDeadAfterStep1 G cfg ρ (t + 1) v := by
  unfold simStep1
  apply Bool.eq_iff_iff.mpr
  rw [isDeadAfterStep1_eq_true_iff, Nat.add_sub_cancel]
  cases hdead : (localState G cfg ρ t v).dead with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, false_or]
    cases hslp : (localState G cfg ρ t v).sleeping (t + 1) with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, true_and, LCAQueryTree.eval_bind,
        LCAQueryTree.eval_sequence, LCAQueryTree.eval_ret, List.map_map, Function.comp_def]
      rw [List.any_eq_true]
      constructor
      · rintro ⟨b, hbmem, hb⟩
        rw [List.mem_map] at hbmem
        rcases hbmem with ⟨i, -, rfl⟩
        rw [id_eq, List.any_eq_true] at hb
        rcases hb with ⟨b2, hb2mem, hb2⟩
        rw [List.mem_map] at hb2mem
        rcases hb2mem with ⟨w, hw, rfl⟩
        rw [horacle (i.val + 1) (by omega) w] at hb2
        exact ⟨i.val + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, w, Finset.mem_toList.mp hw,
          by rw [joinedInRound_eq]; exact hb2⟩
      · rintro ⟨r, hr, w, hw, hj⟩
        rw [Finset.mem_Icc] at hr
        let i : Fin t := ⟨r - 1, by omega⟩
        have hi : i.val + 1 = r := by dsimp [i]; omega
        refine ⟨true, ?_, rfl⟩
        rw [List.mem_map]
        refine ⟨i, List.mem_finRange i, ?_⟩
        rw [List.any_eq_true]
        refine ⟨true, ?_, rfl⟩
        rw [List.mem_map]
        refine ⟨w, Finset.mem_toList.mpr (by rwa [hi]), ?_⟩
        rw [horacle (i.val + 1) (by omega) w]
        simpa [hi, joinedInRound_eq] using hj

theorem totalQueries_simStep1_le (adj : V → Fin cfg.maxDeg → Option V) (ρ : RandTape V cfg)
    (t : ℕ)
    (oracle : (r : ℕ) → r ≤ t → V →
      LCAQueryTree V cfg.maxDeg cfg.rounds cfg.precBits (NodeState V × ℕ))
    (stPrev : NodeState V) (f : ℕ → ℕ)
    (hf : ∀ r (hr : r ≤ t) u, (oracle r hr u).totalQueries adj ρ ≤ f r) :
    (simStep1 cfg t oracle stPrev).totalQueries adj ρ ≤
      if stPrev.sleeping (t + 1) then 0
      else ∑ r ∈ Finset.Icc 1 t, (stPrev.relNbrs r).card * f r := by
  unfold simStep1
  cases hdead : stPrev.dead with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hslp : stPrev.sleeping (t + 1) with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, LCAQueryTree.totalQueries_bind,
        LCAQueryTree.totalQueries_sequence, LCAQueryTree.totalQueries_ret, add_zero, List.map_map,
        Function.comp_def]
      calc ((List.finRange t).map (fun i =>
            ((stPrev.relNbrs (i.val + 1)).toList.map fun w =>
              (oracle (i.val + 1) (by omega) w).totalQueries adj ρ).sum)).sum
          ≤ ((List.finRange t).map (fun i =>
              (stPrev.relNbrs (i.val + 1)).card * f (i.val + 1))).sum := by
            refine List.sum_le_sum fun i _ => ?_
            calc ((stPrev.relNbrs (i.val + 1)).toList.map fun w =>
                  (oracle (i.val + 1) (by omega) w).totalQueries adj ρ).sum
                ≤ ((stPrev.relNbrs (i.val + 1)).toList.map fun _ => f (i.val + 1)).sum :=
                  List.sum_le_sum fun w _ => hf (i.val + 1) (by omega) w
              _ = (stPrev.relNbrs (i.val + 1)).toList.length * f (i.val + 1) := by simp
              _ = (stPrev.relNbrs (i.val + 1)).card * f (i.val + 1) := by
                  rw [Finset.length_toList]
        _ = ∑ i ∈ (List.finRange t).toFinset, (stPrev.relNbrs (i.val + 1)).card * f (i.val + 1) :=
            (List.sum_toFinset _ (List.nodup_finRange t)).symm
        _ = ∑ r ∈ Finset.Icc 1 t, (stPrev.relNbrs r).card * f r := by
            cases t with
            | zero => simp
            | succ t =>
              refine Finset.sum_nbij' (fun i : Fin (t + 1) => i.val + 1)
                (fun r => ⟨min (r - 1) t, by omega⟩) ?_ ?_ ?_ ?_ ?_
              · intro i _; rw [Finset.mem_Icc]; omega
              · intro r _; simp
              · intro i _; ext; simp; omega
              · intro r hr; rw [Finset.mem_Icc] at hr; dsimp; omega
              · intro i _; rfl

/-- Inner Step 2 refinement subroutine for a single future round `t''` across past rounds `rs`. -/
noncomputable def simRefineStep2 [DecidableEq V] (t : ℕ)
    (oracle : (r : ℕ) → r ≤ t → V →
      LCAQueryTree V cfg.maxDeg cfg.rounds cfg.precBits (NodeState V × ℕ))
    (t'' : ℕ) :
    (rs : List ℕ) → (∀ r ∈ rs, r ≤ t) → Finset V × Bool →
      LCAQueryTree V cfg.maxDeg cfg.rounds cfg.precBits (Finset V × Bool × Option ℕ)
  | [], _, (curSet, curStopped) => LCAQueryTree.ret (curSet, curStopped, none)
  | r :: rs, hrs, (curSet, curStopped) =>
    if curStopped then
      LCAQueryTree.ret (curSet, true, none)
    else
      (LCAQueryTree.sequence (curSet.toList.map fun u =>
        (oracle r (hrs r List.mem_cons_self) u).bind fun res =>
          (queryRandSafe cfg u t'').bind fun val =>
            LCAQueryTree.ret (u, !res.1.dead && belowDyadic cfg val res.2 (t'' - r)))).bind
        fun pairs =>
          let nextSet := ((pairs.filter fun p => p.2).map Prod.fst).toFinset
          if 2 ^ (5 * (t'' - r)) + cfg.threshK < nextSet.card then
            LCAQueryTree.ret (nextSet, true, some r)
          else
            simRefineStep2 t oracle t'' rs
              (fun r' hr' => hrs r' (List.mem_cons_of_mem _ hr')) (nextSet, false)

theorem eval_simRefineStep2 [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (O : AdjListOracle G cfg.maxDeg) (ρ : RandTape V cfg) (t : ℕ)
    (oracle : (r : ℕ) → r ≤ t → V →
      LCAQueryTree V cfg.maxDeg cfg.rounds cfg.precBits (NodeState V × ℕ))
    (horacle : ∀ r (hr : r ≤ t) u, (oracle r hr u).eval O.lookup ρ =
      (localState G cfg ρ r u, (localState G cfg ρ (r - 1) u).pShift))
    (t'' : ℕ) (rs : List ℕ) (hrs : ∀ r ∈ rs, r ≤ t) (st : Finset V × Bool) :
    (simRefineStep2 cfg t oracle t'' rs hrs st).eval O.lookup ρ =
      refineStep2ForRound cfg ρ (fun r u => (localState G cfg ρ r u).dead)
        (fun r u => (localState G cfg ρ (r - 1) u).pShift) t'' rs st := by
  induction rs generalizing st with
  | nil =>
    rcases st with ⟨curSet, curStopped⟩
    rw [simRefineStep2, LCAQueryTree.eval_ret, refineStep2ForRound_nil]
  | cons r rs ih =>
    rcases st with ⟨curSet, curStopped⟩
    rw [simRefineStep2, refineStep2ForRound_cons]
    cases curStopped with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, LCAQueryTree.eval_bind,
        LCAQueryTree.eval_sequence]
      have hset :
          ((((curSet.toList.map fun u =>
            (oracle r (hrs r List.mem_cons_self) u).bind fun res =>
              (queryRandSafe cfg u t'').bind fun val =>
                LCAQueryTree.ret (u, !res.1.dead && belowDyadic cfg val res.2 (t'' - r))).map
            fun tree => tree.eval O.lookup ρ).filter fun p => p.2).map Prod.fst).toFinset =
          curSet.filter (fun u =>
            (!(localState G cfg ρ r u).dead &&
              belowDyadic cfg (randVal ρ u t'') (localState G cfg ρ (r - 1) u).pShift
                (t'' - r)) = true) := by
        ext u
        simp only [List.mem_toFinset, List.mem_map, List.mem_filter, List.map_map,
          Function.comp_def, LCAQueryTree.eval_bind, eval_queryRandSafe, LCAQueryTree.eval_ret,
          Finset.mem_filter, Finset.mem_toList]
        constructor
        · rintro ⟨⟨w, b⟩, ⟨⟨x, hx, hEq⟩, hb⟩, hwu⟩
          rw [horacle r (hrs r List.mem_cons_self) x] at hEq
          injection hEq with hxw hbx
          subst hxw; subst hwu; subst hbx
          exact ⟨hx, hb⟩
        · rintro ⟨hu, hcond⟩
          refine ⟨(u, !(localState G cfg ρ r u).dead &&
            belowDyadic cfg (randVal ρ u t'') (localState G cfg ρ (r - 1) u).pShift (t'' - r)),
            ⟨⟨u, hu, by rw [horacle r (hrs r List.mem_cons_self) u]⟩, hcond⟩, rfl⟩
      rw [hset]
      split_ifs with hcard
      · exact LCAQueryTree.eval_ret _ _ _
      · exact ih (fun r' hr' => hrs r' (List.mem_cons_of_mem _ hr')) _

theorem totalQueries_simRefineStep2_le [DecidableEq V] (adj : V → Fin cfg.maxDeg → Option V)
    (ρ : RandTape V cfg) (t : ℕ)
    (oracle : (r : ℕ) → r ≤ t → V →
      LCAQueryTree V cfg.maxDeg cfg.rounds cfg.precBits (NodeState V × ℕ))
    (t'' : ℕ) (rs : List ℕ) (hrs : ∀ r ∈ rs, r ≤ t) (curSet : Finset V) (curStopped : Bool)
    (f : ℕ → ℕ)
    (hf : ∀ r (hr : r ≤ t) u, (oracle r hr u).totalQueries adj ρ + 1 ≤ f r) :
    (simRefineStep2 cfg t oracle t'' rs hrs (curSet, curStopped)).totalQueries adj ρ ≤
      if curStopped then 0 else (rs.map fun r => curSet.card * f r).sum := by
  induction rs generalizing curSet curStopped with
  | nil =>
    simp [simRefineStep2]
  | cons r rs ih =>
    rw [simRefineStep2]
    cases curStopped with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, LCAQueryTree.totalQueries_bind,
        LCAQueryTree.totalQueries_sequence, List.map_cons, List.sum_cons, List.map_map]
      set pairs := (curSet.toList.map fun u =>
        ((oracle r (hrs r List.mem_cons_self) u).bind fun res =>
          (queryRandSafe cfg u t'').bind fun val =>
            LCAQueryTree.ret (u, !res.1.dead && belowDyadic cfg val res.2 (t'' - r))).eval adj ρ)
      set nextSet := ((pairs.filter fun p => p.2).map Prod.fst).toFinset
      have hsub : nextSet ⊆ curSet := by
        intro u hu
        simp only [nextSet, pairs, List.mem_toFinset, List.mem_map, List.mem_filter,
          LCAQueryTree.eval_bind, LCAQueryTree.eval_ret] at hu
        rcases hu with ⟨⟨w, b⟩, ⟨⟨x, hx, hEq⟩, _⟩, hwu⟩
        injection hEq with hxw _
        subst hxw; subst hwu
        exact Finset.mem_toList.mp hx
      have hhead :
          (curSet.toList.map (fun u =>
            ((oracle r (hrs r List.mem_cons_self) u).bind fun res =>
              (queryRandSafe cfg u t'').bind fun val =>
                LCAQueryTree.ret
                  (u, !res.1.dead && belowDyadic cfg val res.2 (t'' - r))).totalQueries
              adj ρ)).sum ≤ curSet.card * f r := by
        calc (curSet.toList.map (fun u =>
              ((oracle r (hrs r List.mem_cons_self) u).bind fun res =>
                (queryRandSafe cfg u t'').bind fun val =>
                  LCAQueryTree.ret
                    (u, !res.1.dead && belowDyadic cfg val res.2 (t'' - r))).totalQueries
                adj ρ)).sum
            ≤ (curSet.toList.map fun _ => f r).sum := by
              refine List.sum_le_sum fun u _ => ?_
              rw [LCAQueryTree.totalQueries_bind, LCAQueryTree.totalQueries_bind,
                LCAQueryTree.totalQueries_ret, add_zero]
              have h1 := totalQueries_queryRandSafe_le cfg adj ρ u t''
              have h2 := hf r (hrs r List.mem_cons_self) u
              omega
          _ = curSet.toList.length * f r := by simp
          _ = curSet.card * f r := by rw [Finset.length_toList]
      have htail :
          (if 2 ^ (5 * (t'' - r)) + cfg.threshK < nextSet.card then
            (LCAQueryTree.ret (nextSet, true, some r))
          else
            simRefineStep2 cfg t oracle t'' rs
              (fun r' hr' => hrs r' (List.mem_cons_of_mem _ hr')) (nextSet, false)).totalQueries
            adj ρ ≤ (rs.map fun r' => curSet.card * f r').sum := by
        split_ifs
        · simp
        · have hrec := ih (fun r' hr' => hrs r' (List.mem_cons_of_mem _ hr')) nextSet false
          simp only [Bool.false_eq_true, ↓reduceIte] at hrec
          refine hrec.trans (List.sum_le_sum fun r' _ => ?_)
          exact Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
      rw [LCAQueryTree.eval_sequence, List.map_map]
      exact Nat.add_le_add hhead htail

/-- Step 2 subroutine for round `t + 1`: refine `N_{t''}(v)` for every `t'' ∈ [t + 1, T]`
independently and return the updated `relNbrs`, `stopped`, and `newSleep` functions. -/
noncomputable def simStep2 [DecidableEq V] (t : ℕ)
    (oracle : (r : ℕ) → r ≤ t → V →
      LCAQueryTree V cfg.maxDeg cfg.rounds cfg.precBits (NodeState V × ℕ))
    (stPrev : NodeState V) :
    LCAQueryTree V cfg.maxDeg cfg.rounds cfg.precBits
      ((ℕ → Finset V) × (ℕ → Bool) × (ℕ → Bool)) :=
  let rCur := t + 1
  (LCAQueryTree.sequence ((List.range (cfg.rounds + 1 - rCur)).map fun i =>
    let t'' := rCur + i
    simRefineStep2 cfg t oracle t'' (step2Range rCur t'')
      (fun r hr => by have := (mem_step2Range.mp hr).2.1; omega)
      (stPrev.relNbrs t'', stPrev.stopped t''))).bind fun results =>
    let getRes : ℕ → Finset V × Bool × Option ℕ := fun t'' =>
      if rCur ≤ t'' ∧ t'' ≤ cfg.rounds then
        results.getD (t'' - rCur) (stPrev.relNbrs t'', stPrev.stopped t'', none)
      else (stPrev.relNbrs t'', stPrev.stopped t'', none)
    let newRelNbrs : ℕ → Finset V := fun t'' => (getRes t'').1
    let newStopped : ℕ → Bool := fun t'' => (getRes t'').2.1
    let newSleep : ℕ → Bool := fun s =>
      decide ((Finset.Icc rCur (min s cfg.rounds)).filter fun t'' =>
        (match (getRes t'').2.2 with
          | some r => decide (t'' ≤ s ∧ s ≤ t'' + (t'' - r))
          | none => false) = true).Nonempty
    LCAQueryTree.ret (newRelNbrs, newStopped, newSleep)

theorem eval_simStep2 [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (O : AdjListOracle G cfg.maxDeg) (ρ : RandTape V cfg) (t : ℕ)
    (oracle : (r : ℕ) → r ≤ t → V →
      LCAQueryTree V cfg.maxDeg cfg.rounds cfg.precBits (NodeState V × ℕ))
    (horacle : ∀ r (hr : r ≤ t) u, (oracle r hr u).eval O.lookup ρ =
      (localState G cfg ρ r u, (localState G cfg ρ (r - 1) u).pShift))
    (v : V) :
    let res := (simStep2 cfg t oracle (localState G cfg ρ t v)).eval O.lookup ρ
    let deadAt := fun r u => (localState G cfg ρ r u).dead
    let pShiftAt := fun r u => (localState G cfg ρ (r - 1) u).pShift
    res.1 = (fun t'' =>
      (step2ForTarget cfg ρ deadAt pShiftAt (t + 1) t''
        ((localState G cfg ρ t v).relNbrs t'') ((localState G cfg ρ t v).stopped t'')).1) ∧
    res.2.1 = (fun t'' =>
      (step2ForTarget cfg ρ deadAt pShiftAt (t + 1) t''
        ((localState G cfg ρ t v).relNbrs t'') ((localState G cfg ρ t v).stopped t'')).2.1) ∧
    res.2.2 = (fun s =>
      step2NewSleep cfg ρ deadAt pShiftAt (t + 1)
        (localState G cfg ρ t v).relNbrs (localState G cfg ρ t v).stopped s) := by
  dsimp only
  unfold simStep2
  rw [LCAQueryTree.eval_bind, LCAQueryTree.eval_sequence, LCAQueryTree.eval_ret]
  have hget : ∀ t'',
      (if t + 1 ≤ t'' ∧ t'' ≤ cfg.rounds then
        (((List.range (cfg.rounds + 1 - (t + 1))).map fun i =>
            simRefineStep2 cfg t oracle (t + 1 + i) (step2Range (t + 1) (t + 1 + i))
              (fun r hr => by have := (mem_step2Range.mp hr).2.1; omega)
              ((localState G cfg ρ t v).relNbrs (t + 1 + i),
                (localState G cfg ρ t v).stopped (t + 1 + i))).map
          fun tree => tree.eval O.lookup ρ).getD (t'' - (t + 1))
          ((localState G cfg ρ t v).relNbrs t'', (localState G cfg ρ t v).stopped t'', none)
      else ((localState G cfg ρ t v).relNbrs t'', (localState G cfg ρ t v).stopped t'', none)) =
      step2ForTarget cfg ρ (fun r u => (localState G cfg ρ r u).dead)
        (fun r u => (localState G cfg ρ (r - 1) u).pShift) (t + 1) t''
        ((localState G cfg ρ t v).relNbrs t'') ((localState G cfg ρ t v).stopped t'') := by
    intro t''
    rw [step2ForTarget_eq]
    split_ifs with hrange
    · simp only [List.map_map, Function.comp_def]
      have hlt : t'' - (t + 1) <
          ((List.range (cfg.rounds + 1 - (t + 1))).map fun i =>
            (simRefineStep2 cfg t oracle (t + 1 + i) (step2Range (t + 1) (t + 1 + i))
              (fun r hr => by have := (mem_step2Range.mp hr).2.1; omega)
              ((localState G cfg ρ t v).relNbrs (t + 1 + i),
                (localState G cfg ρ t v).stopped (t + 1 + i))).eval O.lookup ρ).length := by
        simp; omega
      rw [List.getD, List.getElem?_eq_getElem hlt, Option.getD_some, List.getElem_map,
        List.getElem_range]
      have heq : t + 1 + (t'' - (t + 1)) = t'' := by omega
      simp only [heq]
      exact eval_simRefineStep2 cfg O ρ t oracle horacle t'' _ _ _
    · rfl
  refine ⟨funext fun t'' => congrArg Prod.fst (hget t''),
    funext fun t'' => congrArg (fun x => x.2.1) (hget t''),
    funext fun s => ?_⟩
  apply Bool.eq_iff_iff.mpr
  rw [step2NewSleep_eq_true_iff]
  simp only [hget, decide_eq_true_eq, Finset.filter_nonempty_iff]
  constructor
  · rintro ⟨t'', ht'', hmatch⟩
    cases hm : (step2ForTarget cfg ρ (fun r u => (localState G cfg ρ r u).dead)
        (fun r u => (localState G cfg ρ (r - 1) u).pShift) (t + 1) t''
        ((localState G cfg ρ t v).relNbrs t'') ((localState G cfg ρ t v).stopped t'')).2.2 with
    | none => simp [hm] at hmatch
    | some r =>
      simp only [hm, decide_eq_true_eq] at hmatch
      exact ⟨t'', ht'', r, hm, hmatch⟩
  · rintro ⟨t'', ht'', r, hr, h1, h2⟩
    exact ⟨t'', ht'', by simp [hr, h1, h2]⟩

theorem totalQueries_simStep2_le [DecidableEq V] (adj : V → Fin cfg.maxDeg → Option V)
    (ρ : RandTape V cfg) (t : ℕ)
    (oracle : (r : ℕ) → r ≤ t → V →
      LCAQueryTree V cfg.maxDeg cfg.rounds cfg.precBits (NodeState V × ℕ))
    (stPrev : NodeState V) (f : ℕ → ℕ)
    (hf : ∀ r (hr : r ≤ t) u, (oracle r hr u).totalQueries adj ρ + 1 ≤ f r) :
    (simStep2 cfg t oracle stPrev).totalQueries adj ρ ≤
      ∑ r ∈ Finset.Icc 1 t,
        (∑ t'' ∈ (Finset.Icc (t + 1) cfg.rounds).filter (fun t'' =>
            r ∈ step2Range (t + 1) t'' ∧ stPrev.stopped t'' = false),
          (stPrev.relNbrs t'').card) * f r := by
  unfold simStep2
  rw [LCAQueryTree.totalQueries_bind, LCAQueryTree.totalQueries_sequence,
    LCAQueryTree.totalQueries_ret, add_zero, List.map_map]
  have h1 :
      ((List.range (cfg.rounds + 1 - (t + 1))).map (fun i =>
        (simRefineStep2 cfg t oracle (t + 1 + i) (step2Range (t + 1) (t + 1 + i))
          (fun r hr => by have := (mem_step2Range.mp hr).2.1; omega)
          (stPrev.relNbrs (t + 1 + i), stPrev.stopped (t + 1 + i))).totalQueries adj ρ)).sum ≤
      ∑ t'' ∈ Finset.Icc (t + 1) cfg.rounds,
        if stPrev.stopped t'' then 0
        else ∑ r ∈ (step2Range (t + 1) t'').toFinset, (stPrev.relNbrs t'').card * f r := by
    calc ((List.range (cfg.rounds + 1 - (t + 1))).map (fun i =>
          (simRefineStep2 cfg t oracle (t + 1 + i) (step2Range (t + 1) (t + 1 + i))
            (fun r hr => by have := (mem_step2Range.mp hr).2.1; omega)
            (stPrev.relNbrs (t + 1 + i), stPrev.stopped (t + 1 + i))).totalQueries adj ρ)).sum
        ≤ ((List.range (cfg.rounds + 1 - (t + 1))).map (fun i =>
            if stPrev.stopped (t + 1 + i) then 0
            else ∑ r ∈ (step2Range (t + 1) (t + 1 + i)).toFinset,
              (stPrev.relNbrs (t + 1 + i)).card * f r)).sum := by
          refine List.sum_le_sum fun i _ => ?_
          have hq := totalQueries_simRefineStep2_le cfg adj ρ t oracle (t + 1 + i)
            (step2Range (t + 1) (t + 1 + i))
            (fun r hr => by have := (mem_step2Range.mp hr).2.1; omega)
            (stPrev.relNbrs (t + 1 + i)) (stPrev.stopped (t + 1 + i)) f hf
          have hnodup : (step2Range (t + 1) (t + 1 + i)).Nodup :=
            (step2Range_pairwise_lt (t + 1) (t + 1 + i)).imp fun h => ne_of_lt h
          have hsum_eq :
              ((step2Range (t + 1) (t + 1 + i)).map
                fun r => (stPrev.relNbrs (t + 1 + i)).card * f r).sum =
              ∑ r ∈ (step2Range (t + 1) (t + 1 + i)).toFinset,
                (stPrev.relNbrs (t + 1 + i)).card * f r := by
            rw [List.sum_toFinset _ hnodup]
          rwa [hsum_eq] at hq
      _ = ∑ i ∈ Finset.range (cfg.rounds + 1 - (t + 1)),
            if stPrev.stopped (t + 1 + i) then 0
            else ∑ r ∈ (step2Range (t + 1) (t + 1 + i)).toFinset,
              (stPrev.relNbrs (t + 1 + i)).card * f r := by
          rw [← List.toFinset_range, List.sum_toFinset _ List.nodup_range]
      _ = ∑ t'' ∈ Finset.Icc (t + 1) cfg.rounds,
            if stPrev.stopped t'' then 0
            else ∑ r ∈ (step2Range (t + 1) t'').toFinset, (stPrev.relNbrs t'').card * f r := by
          refine Finset.sum_nbij' (fun i => t + 1 + i) (fun t'' => t'' - (t + 1)) ?_ ?_ ?_ ?_ ?_
          · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega
          · intro t'' ht''; rw [Finset.mem_Icc] at ht''; rw [Finset.mem_range]; omega
          · intro i _; omega
          · intro t'' ht''; rw [Finset.mem_Icc] at ht''; omega
          · intro i _; rfl
  refine h1.trans_eq ?_
  have hinner : ∀ t'' ∈ Finset.Icc (t + 1) cfg.rounds,
      (if stPrev.stopped t'' then 0
        else ∑ r ∈ (step2Range (t + 1) t'').toFinset, (stPrev.relNbrs t'').card * f r) =
      ∑ r ∈ Finset.Icc 1 t,
        if r ∈ step2Range (t + 1) t'' ∧ stPrev.stopped t'' = false then
          (stPrev.relNbrs t'').card * f r
        else 0 := by
    intro t'' _
    cases hst : stPrev.stopped t'' with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, and_true, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext r
      simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · intro hr
        have hrm := mem_step2Range.mp hr
        exact ⟨⟨hrm.1, by omega⟩, hr⟩
      · exact fun h => h.2
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.sum_filter, Finset.sum_mul]

/-- Step 4 subroutine for round `t + 1`: compute `(joinedNow, nextPShift)` using `0` queries when
`v` is sleeping in round `t + 1`, and otherwise querying `ρ_{t+1}(v)` and
`(simRound t w, ρ_{t+1}(w))` for each `w ∈ N_{t+1}(v)`. -/
noncomputable def simStep4 (t : ℕ)
    (oracle : (r : ℕ) → r ≤ t → V →
      LCAQueryTree V cfg.maxDeg cfg.rounds cfg.precBits (NodeState V × ℕ))
    (stPrev : NodeState V) (v : V) (d1 : Bool) :
    LCAQueryTree V cfg.maxDeg cfg.rounds cfg.precBits (Bool × ℕ) :=
  if stPrev.sleeping (t + 1) then
    LCAQueryTree.ret (false, stPrev.pShift + 1)
  else
    (queryRandSafe cfg v (t + 1)).bind fun valSelf =>
      let mkSelf := !stPrev.dead && belowDyadic cfg valSelf stPrev.pShift 0
      (LCAQueryTree.sequence ((stPrev.relNbrs (t + 1)).toList.map fun w =>
        (oracle t le_rfl w).bind fun res =>
          (queryRandSafe cfg w (t + 1)).bind fun valW =>
            LCAQueryTree.ret (!res.1.dead && belowDyadic cfg valW res.1.pShift 0))).bind
        fun marks =>
          let anyNbrMk := marks.any id
          let joinedNow := !d1 && mkSelf && !anyNbrMk
          let nextPShift :=
            if anyNbrMk then stPrev.pShift + 1 else max (stPrev.pShift - 1) 1
          LCAQueryTree.ret (joinedNow, nextPShift)

theorem eval_simStep4 [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (O : AdjListOracle G cfg.maxDeg) (ρ : RandTape V cfg) (t : ℕ)
    (oracle : (r : ℕ) → r ≤ t → V →
      LCAQueryTree V cfg.maxDeg cfg.rounds cfg.precBits (NodeState V × ℕ))
    (horacle : ∀ r (hr : r ≤ t) u, (oracle r hr u).eval O.lookup ρ =
      (localState G cfg ρ r u, (localState G cfg ρ (r - 1) u).pShift))
    (v : V) (d1 : Bool) :
    let stPrev := localState G cfg ρ t v
    let slp := stPrev.sleeping (t + 1)
    let mkSelf := isMarked G cfg ρ (t + 1) v
    let anyNbrMk : Bool :=
      decide (∃ w ∈ stPrev.relNbrs (t + 1), isMarked G cfg ρ (t + 1) w = true)
    (simStep4 cfg t oracle stPrev v d1).eval O.lookup ρ =
      (!d1 && !slp && mkSelf && !anyNbrMk,
        if slp then stPrev.pShift + 1
        else if anyNbrMk then stPrev.pShift + 1
        else max (stPrev.pShift - 1) 1) := by
  dsimp only
  unfold simStep4
  cases hslp : (localState G cfg ρ t v).sleeping (t + 1) with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.and_true,
      LCAQueryTree.eval_bind, LCAQueryTree.eval_sequence, eval_queryRandSafe,
      LCAQueryTree.eval_ret]
    have hmkSelf :
        (!(localState G cfg ρ t v).dead &&
          belowDyadic cfg (randVal ρ v (t + 1)) (localState G cfg ρ t v).pShift 0) =
        isMarked G cfg ρ (t + 1) v := by
      apply Bool.eq_iff_iff.mpr
      rw [isMarked_eq_true_iff, Nat.add_sub_cancel]
      simp [belowDyadic_eq_true_iff]
    have hany :
        (((localState G cfg ρ t v).relNbrs (t + 1)).toList.map (fun w =>
          ((oracle t le_rfl w).bind fun res =>
            (queryRandSafe cfg w (t + 1)).bind fun valW =>
              LCAQueryTree.ret (!res.1.dead && belowDyadic cfg valW res.1.pShift 0)).eval
            O.lookup ρ)).any id =
        decide (∃ w ∈ (localState G cfg ρ t v).relNbrs (t + 1),
          isMarked G cfg ρ (t + 1) w = true) := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, List.mem_map, id_eq, LCAQueryTree.eval_bind, eval_queryRandSafe,
        LCAQueryTree.eval_ret, decide_eq_true_eq]
      constructor
      · rintro ⟨_, ⟨w, hw, hEq⟩, hb⟩
        rw [horacle t le_rfl w] at hEq
        subst hEq
        refine ⟨w, Finset.mem_toList.mp hw, ?_⟩
        rw [isMarked_eq_true_iff, Nat.add_sub_cancel]
        simpa [belowDyadic_eq_true_iff] using hb
      · rintro ⟨w, hw, hmk⟩
        rw [isMarked_eq_true_iff, Nat.add_sub_cancel] at hmk
        refine ⟨true, ⟨w, Finset.mem_toList.mpr hw, ?_⟩, rfl⟩
        rw [horacle t le_rfl w]
        simp [hmk.1, belowDyadic_eq_true_iff, hmk.2]
    rw [List.map_map, hmkSelf]
    exact congrArg (fun b => (!d1 && isMarked G cfg ρ (t + 1) v && !b,
      if b = true then (localState G cfg ρ t v).pShift + 1
      else max ((localState G cfg ρ t v).pShift - 1) 1)) hany

theorem totalQueries_simStep4_le (adj : V → Fin cfg.maxDeg → Option V) (ρ : RandTape V cfg)
    (t : ℕ)
    (oracle : (r : ℕ) → r ≤ t → V →
      LCAQueryTree V cfg.maxDeg cfg.rounds cfg.precBits (NodeState V × ℕ))
    (stPrev : NodeState V) (v : V) (d1 : Bool) (f : ℕ → ℕ)
    (hf : ∀ r (hr : r ≤ t) u, (oracle r hr u).totalQueries adj ρ + 1 ≤ f r) :
    (simStep4 cfg t oracle stPrev v d1).totalQueries adj ρ ≤
      if stPrev.sleeping (t + 1) then 0
      else 1 + (stPrev.relNbrs (t + 1)).card * f t := by
  unfold simStep4
  cases hslp : stPrev.sleeping (t + 1) with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, LCAQueryTree.totalQueries_bind,
      LCAQueryTree.totalQueries_sequence, LCAQueryTree.totalQueries_ret, add_zero, List.map_map]
    refine Nat.add_le_add (totalQueries_queryRandSafe_le cfg adj ρ v (t + 1)) ?_
    calc ((stPrev.relNbrs (t + 1)).toList.map (fun w =>
          ((oracle t le_rfl w).bind fun res =>
            (queryRandSafe cfg w (t + 1)).bind fun valW =>
              LCAQueryTree.ret (!res.1.dead && belowDyadic cfg valW res.1.pShift 0)).totalQueries
            adj ρ)).sum
        ≤ ((stPrev.relNbrs (t + 1)).toList.map fun _ => f t).sum := by
          refine List.sum_le_sum fun w _ => ?_
          rw [LCAQueryTree.totalQueries_bind, LCAQueryTree.totalQueries_bind,
            LCAQueryTree.totalQueries_ret, add_zero]
          have h1 := totalQueries_queryRandSafe_le cfg adj ρ w (t + 1)
          have h2 := hf t le_rfl w
          omega
      _ = (stPrev.relNbrs (t + 1)).toList.length * f t := by simp
      _ = (stPrev.relNbrs (t + 1)).card * f t := by rw [Finset.length_toList]

end StepSubroutines

/-! ### Recursive `simRound` Simulation and Query Bound (Lemma 2.3) -/

section SimRound

variable {V : Type*} [DecidableEq V]

/-- Recursive LCA query tree simulating round `t` of the LOCAL algorithm at vertex `v`, returning
`(localState G cfg ρ t v, (localState G cfg ρ (t - 1) v).pShift)`. -/
noncomputable def simRound (cfg : LocalConfig) :
    (t : ℕ) → V → LCAQueryTree V cfg.maxDeg cfg.rounds cfg.precBits (NodeState V × ℕ)
  | 0, v => (simInit cfg v).bind fun st => LCAQueryTree.ret (st, cfg.initShift)
  | t + 1, v =>
    let oracle : (r : ℕ) → r ≤ t → V →
        LCAQueryTree V cfg.maxDeg cfg.rounds cfg.precBits (NodeState V × ℕ) :=
      fun r _ u => simRound cfg r u
    (simRound cfg t v).bind fun (stPrev, _) =>
      (simStep1 cfg t oracle stPrev).bind fun d1 =>
        (simStep2 cfg t oracle stPrev).bind fun (newRelNbrs, newStopped, newSleep) =>
          (simStep4 cfg t oracle stPrev v d1).bind fun (joinedNow, nextPShift) =>
            LCAQueryTree.ret
              ({ relNbrs := newRelNbrs
                 stopped := newStopped
                 sleeping := fun s => stPrev.sleeping s || newSleep s
                 dead := d1 || joinedNow
                 joinedAt := fun r => if r = t + 1 then joinedNow else stPrev.joinedAt r
                 pShift := nextPShift },
               stPrev.pShift)
termination_by t => t

theorem simRound_zero (cfg : LocalConfig) (v : V) :
    simRound cfg 0 v = (simInit cfg v).bind fun st => LCAQueryTree.ret (st, cfg.initShift) := by
  rw [simRound]

theorem simRound_succ (cfg : LocalConfig) (t : ℕ) (v : V) :
    simRound cfg (t + 1) v =
      let oracle : (r : ℕ) → r ≤ t → V →
          LCAQueryTree V cfg.maxDeg cfg.rounds cfg.precBits (NodeState V × ℕ) :=
        fun r _ u => simRound cfg r u
      (simRound cfg t v).bind fun (stPrev, _) =>
        (simStep1 cfg t oracle stPrev).bind fun d1 =>
          (simStep2 cfg t oracle stPrev).bind fun (newRelNbrs, newStopped, newSleep) =>
            (simStep4 cfg t oracle stPrev v d1).bind fun (joinedNow, nextPShift) =>
              LCAQueryTree.ret
                ({ relNbrs := newRelNbrs
                   stopped := newStopped
                   sleeping := fun s => stPrev.sleeping s || newSleep s
                   dead := d1 || joinedNow
                   joinedAt := fun r => if r = t + 1 then joinedNow else stPrev.joinedAt r
                   pShift := nextPShift },
                 stPrev.pShift) := by
  rw [simRound]

/-- Exact simulation fidelity: `simRound cfg t v` evaluates to
`(localState G cfg ρ t v, (localState G cfg ρ (t - 1) v).pShift)` for every adjacency-list oracle
`O` and random tape `ρ`. -/
theorem eval_simRound [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (cfg : LocalConfig) (O : AdjListOracle G cfg.maxDeg) (ρ : RandTape V cfg) (t : ℕ) (v : V) :
    (simRound cfg t v).eval O.lookup ρ =
      (localState G cfg ρ t v, (localState G cfg ρ (t - 1) v).pShift) := by
  induction t using Nat.strongRecOn generalizing v with
  | ind t ih =>
    cases t with
    | zero =>
      rw [simRound_zero, LCAQueryTree.eval_bind, eval_simInit, LCAQueryTree.eval_ret,
        Nat.zero_sub, localState_zero_pShift]
    | succ t =>
      rw [simRound_succ]
      have horacle : ∀ r (hr : r ≤ t) u, (simRound cfg r u).eval O.lookup ρ =
          (localState G cfg ρ r u, (localState G cfg ρ (r - 1) u).pShift) :=
        fun r hr u => ih r (Nat.lt_succ_of_le hr) u
      simp only [LCAQueryTree.eval_bind, LCAQueryTree.eval_ret, horacle t le_rfl v,
        eval_simStep1 cfg O ρ t (fun r _ u => simRound cfg r u) horacle v,
        eval_simStep4 cfg O ρ t (fun r _ u => simRound cfg r u) horacle v]
      have h2 := eval_simStep2 cfg O ρ t (fun r _ u => simRound cfg r u) horacle v
      dsimp only at h2
      rcases h2 with ⟨h21, h22, h23⟩
      apply Prod.ext
      · rw [localState_succ]
        dsimp only
        rw [h21, h22, h23]
        apply NodeState.ext
        · rfl
        · rfl
        · rfl
        · dsimp only; convert rfl
        · funext r; dsimp only; convert rfl
        · dsimp only; convert rfl
      · simp

/-- Per-round branching base `2 ^ 52 + 4 * K + 8` in the deterministic query recurrence for
`simRound` (`main.tex:380-403`). -/
def lcaBranchBase (cfg : LocalConfig) : ℕ :=
  2 ^ 52 + 4 * cfg.threshK + 8

theorem lcaBranchBase_eq (cfg : LocalConfig) :
    lcaBranchBase cfg = 2 ^ 52 + 4 * cfg.threshK + 8 := by
  rfl

/-- Geometric sum lemma in `ℕ`: if `2 * a ≤ C`, then
`∑ r ∈ Finset.Icc 1 t, a ^ (t - r) * C ^ r ≤ 2 * C ^ t`. -/
private theorem sum_pow_mul_pow_le {a C : ℕ} (h : 2 * a ≤ C) (t : ℕ) :
    ∑ r ∈ Finset.Icc 1 t, a ^ (t - r) * C ^ r ≤ 2 * C ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hIcc : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hhead : a ^ (t + 1 - (t + 1)) * C ^ (t + 1) = C ^ (t + 1) := by simp
    have htail :
        ∑ r ∈ Finset.Icc 1 t, a ^ (t + 1 - r) * C ^ r =
          a * ∑ r ∈ Finset.Icc 1 t, a ^ (t - r) * C ^ r := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [Finset.mem_Icc] at hr
      have hsub : t + 1 - r = (t - r) + 1 := by omega
      rw [hsub, pow_succ']
      ring
    rw [hhead, htail]
    have h2 : a * ∑ r ∈ Finset.Icc 1 t, a ^ (t - r) * C ^ r ≤ C ^ (t + 1) := by
      calc a * ∑ r ∈ Finset.Icc 1 t, a ^ (t - r) * C ^ r
          ≤ a * (2 * C ^ t) := Nat.mul_le_mul_left a ih
        _ = (2 * a) * C ^ t := by ring
        _ ≤ C * C ^ t := Nat.mul_le_mul_right _ h
        _ = C ^ (t + 1) := by rw [pow_succ']
    calc C ^ (t + 1) + a * ∑ r ∈ Finset.Icc 1 t, a ^ (t - r) * C ^ r
        ≤ C ^ (t + 1) + C ^ (t + 1) := Nat.add_le_add_left h2 _
      _ = 2 * C ^ (t + 1) := by ring

private theorem nat_le_two_pow_pred (j : ℕ) (hj : 1 ≤ j) : j ≤ 2 ^ (j - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    omega

/-- Deterministic query bound for `simRound cfg t v` (`main.tex:380-403`):
for every `t ≤ cfg.rounds`, `totalQueries + 1 ≤ (Δ + 1) * (T + 1) * (lcaBranchBase cfg) ^ t`. -/
theorem totalQueries_simRound_le [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (cfg : LocalConfig) (hΔ : ∀ v, G.degree v ≤ cfg.maxDeg)
    (O : AdjListOracle G cfg.maxDeg) (ρ : RandTape V cfg) {t : ℕ} (ht : t ≤ cfg.rounds) (v : V) :
    (simRound cfg t v).totalQueries O.lookup ρ + 1 ≤
      (cfg.maxDeg + 1) * (cfg.rounds + 1) * lcaBranchBase cfg ^ t := by
  set M := (cfg.maxDeg + 1) * (cfg.rounds + 1)
  set C := lcaBranchBase cfg
  have hMpos : 1 ≤ M := by
    dsimp [M]
    exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hCpos : 1 ≤ C := by
    dsimp [C]; rw [lcaBranchBase_eq]; omega
  induction t using Nat.strongRecOn generalizing v with
  | ind t ih =>
    cases t with
    | zero =>
      rw [simRound_zero, LCAQueryTree.totalQueries_bind, LCAQueryTree.totalQueries_ret, add_zero,
        pow_zero, mul_one]
      have h0 := totalQueries_simInit_le cfg hΔ O ρ v
      have hM : cfg.maxDeg * (cfg.rounds + 1) + 1 ≤ M := by
        dsimp [M]
        nlinarith
      omega
    | succ t =>
      rw [simRound_succ]
      have horacle : ∀ r (hr : r ≤ t) u, (simRound cfg r u).eval O.lookup ρ =
          (localState G cfg ρ r u, (localState G cfg ρ (r - 1) u).pShift) :=
        fun r _ u => eval_simRound cfg O ρ r u
      have hf : ∀ r (hr : r ≤ t) u, (simRound cfg r u).totalQueries O.lookup ρ + 1 ≤ M * C ^ r :=
        fun r hr u => ih r (Nat.lt_succ_of_le hr) (by omega) u
      have hf0 : ∀ r (hr : r ≤ t) u, (simRound cfg r u).totalQueries O.lookup ρ ≤ M * C ^ r :=
        fun r hr u => Nat.le_of_succ_le (hf r hr u)
      simp only [LCAQueryTree.totalQueries_bind, LCAQueryTree.totalQueries_ret, add_zero,
        eval_simRound cfg O ρ t v]
      have hprev := hf0 t le_rfl v
      have h1 := totalQueries_simStep1_le cfg O.lookup ρ t (fun r _ u => simRound cfg r u)
        (localState G cfg ρ t v) (fun r => M * C ^ r) hf0
      have h2 := totalQueries_simStep2_le cfg O.lookup ρ t (fun r _ u => simRound cfg r u)
        (localState G cfg ρ t v) (fun r => M * C ^ r) hf
      have h4 := totalQueries_simStep4_le cfg O.lookup ρ t (fun r _ u => simRound cfg r u)
        (localState G cfg ρ t v) v
        ((simStep1 cfg t (fun r _ u => simRound cfg r u) (localState G cfg ρ t v)).eval
          O.lookup ρ)
        (fun r => M * C ^ r) hf
      have hStep4 :
          (if (localState G cfg ρ t v).sleeping (t + 1) then 0
            else 1 + ((localState G cfg ρ t v).relNbrs (t + 1)).card * (M * C ^ t)) ≤
          1 + (2 ^ 15 + cfg.threshK) * (M * C ^ t) := by
        split_ifs with hslp
        · exact Nat.zero_le _
        · have hnslp : (localState G cfg ρ t v).sleeping (t + 1) = false :=
            Bool.eq_false_iff.mpr hslp
          have hcard := card_relNbrs_self_le G cfg ρ (by omega : 1 ≤ t + 1) ht v
            (by simpa using hnslp)
          exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hcard) 1
      have hStep12 :
          (if (localState G cfg ρ t v).sleeping (t + 1) then 0
            else ∑ r ∈ Finset.Icc 1 t, ((localState G cfg ρ t v).relNbrs r).card * (M * C ^ r)) +
          ∑ r ∈ Finset.Icc 1 t,
            (∑ t'' ∈ (Finset.Icc (t + 1) cfg.rounds).filter (fun t'' =>
                r ∈ step2Range (t + 1) t'' ∧ (localState G cfg ρ t v).stopped t'' = false),
              ((localState G cfg ρ t v).relNbrs t'').card) * (M * C ^ r) ≤
          2 * (2 ^ 50 + cfg.threshK) * (M * C ^ t) := by
        have hcomb :
            (if (localState G cfg ρ t v).sleeping (t + 1) then 0
              else ∑ r ∈ Finset.Icc 1 t, ((localState G cfg ρ t v).relNbrs r).card * (M * C ^ r)) +
            ∑ r ∈ Finset.Icc 1 t,
              (∑ t'' ∈ (Finset.Icc (t + 1) cfg.rounds).filter (fun t'' =>
                  r ∈ step2Range (t + 1) t'' ∧ (localState G cfg ρ t v).stopped t'' = false),
                ((localState G cfg ρ t v).relNbrs t'').card) * (M * C ^ r) =
            ∑ r ∈ Finset.Icc 1 t, messagesReadFromRound G cfg ρ (t + 1) r v * (M * C ^ r) := by
          have hite :
              (if (localState G cfg ρ t v).sleeping (t + 1) then 0
                else ∑ r ∈ Finset.Icc 1 t,
                  ((localState G cfg ρ t v).relNbrs r).card * (M * C ^ r)) =
              ∑ r ∈ Finset.Icc 1 t,
                (if (localState G cfg ρ t v).sleeping (t + 1) then 0
                  else ((localState G cfg ρ t v).relNbrs r).card) * (M * C ^ r) := by
            split_ifs <;> simp
          rw [hite, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [← add_mul, messagesReadFromRound_eq, Nat.add_sub_cancel]
        rw [hcomb]
        calc ∑ r ∈ Finset.Icc 1 t, messagesReadFromRound G cfg ρ (t + 1) r v * (M * C ^ r)
            ≤ ∑ r ∈ Finset.Icc 1 t,
                (2 ^ (25 * (t + 1 - r + 1)) + cfg.threshK * (t + 1 - r)) * (M * C ^ r) := by
              refine Finset.sum_le_sum fun r hr => ?_
              rw [Finset.mem_Icc] at hr
              exact Nat.mul_le_mul_right _
                (claim_2_2_messages_read G cfg ρ hr.1 (by omega) ht v)
          _ ≤ ∑ r ∈ Finset.Icc 1 t,
                ((2 ^ 50 + cfg.threshK) * M) * ((2 ^ 25) ^ (t - r) * C ^ r) := by
              refine Finset.sum_le_sum fun r hr => ?_
              rw [Finset.mem_Icc] at hr
              have hpow : 2 ^ (25 * (t + 1 - r + 1)) = 2 ^ 50 * (2 ^ 25) ^ (t - r) := by
                rw [← pow_mul, ← pow_add]
                congr 1; omega
              have hK : cfg.threshK * (t + 1 - r) ≤ cfg.threshK * (2 ^ 25) ^ (t - r) := by
                refine Nat.mul_le_mul_left _ ?_
                have h1 := nat_le_two_pow_pred (t + 1 - r) (by omega)
                have h2 : 2 ^ (t - r) ≤ (2 ^ 25) ^ (t - r) :=
                  Nat.pow_le_pow_left (by decide) (t - r)
                have hsub : t + 1 - r - 1 = t - r := by omega
                rw [hsub] at h1
                exact h1.trans h2
              have hsum_le : 2 ^ (25 * (t + 1 - r + 1)) + cfg.threshK * (t + 1 - r) ≤
                  (2 ^ 50 + cfg.threshK) * (2 ^ 25) ^ (t - r) := by
                rw [hpow, add_mul]
                exact Nat.add_le_add_left hK _
              calc (2 ^ (25 * (t + 1 - r + 1)) + cfg.threshK * (t + 1 - r)) * (M * C ^ r)
                  ≤ ((2 ^ 50 + cfg.threshK) * (2 ^ 25) ^ (t - r)) * (M * C ^ r) :=
                    Nat.mul_le_mul_right _ hsum_le
                _ = ((2 ^ 50 + cfg.threshK) * M) * ((2 ^ 25) ^ (t - r) * C ^ r) := by ring
          _ = ((2 ^ 50 + cfg.threshK) * M) *
                ∑ r ∈ Finset.Icc 1 t, (2 ^ 25) ^ (t - r) * C ^ r := by
              rw [Finset.mul_sum]
          _ ≤ ((2 ^ 50 + cfg.threshK) * M) * (2 * C ^ t) := by
              refine Nat.mul_le_mul_left _ (sum_pow_mul_pow_le ?_ t)
              dsimp [C]; rw [lcaBranchBase_eq]; omega
          _ = 2 * (2 ^ 50 + cfg.threshK) * (M * C ^ t) := by ring
      have hMCt : 1 ≤ M * C ^ t := Nat.mul_pos hMpos (Nat.one_le_pow t C hCpos)
      have hcoeff : 1 + 2 * (2 ^ 50 + cfg.threshK) + (2 ^ 15 + cfg.threshK) + 2 ≤ C := by
        dsimp [C]; rw [lcaBranchBase_eq]; omega
      calc (simRound cfg t v).totalQueries O.lookup ρ +
            ((simStep1 cfg t (fun r _ u => simRound cfg r u)
                (localState G cfg ρ t v)).totalQueries O.lookup ρ +
              ((simStep2 cfg t (fun r _ u => simRound cfg r u)
                  (localState G cfg ρ t v)).totalQueries O.lookup ρ +
                (simStep4 cfg t (fun r _ u => simRound cfg r u) (localState G cfg ρ t v) v
                  ((simStep1 cfg t (fun r _ u => simRound cfg r u)
                    (localState G cfg ρ t v)).eval O.lookup ρ)).totalQueries O.lookup ρ)) + 1
          ≤ M * C ^ t + (2 * (2 ^ 50 + cfg.threshK) * (M * C ^ t) +
              (1 + (2 ^ 15 + cfg.threshK) * (M * C ^ t))) + 1 := by
            have h12 := (Nat.add_le_add h1 h2).trans hStep12
            have h4' := h4.trans hStep4
            omega
        _ ≤ (1 + 2 * (2 ^ 50 + cfg.threshK) + (2 ^ 15 + cfg.threshK) + 2) * (M * C ^ t) := by
            nlinarith
        _ ≤ C * (M * C ^ t) := Nat.mul_le_mul_right _ hcoeff
        _ = M * C ^ (t + 1) := by rw [pow_succ']; ring

/-- Whether `st` indicates that its vertex joined `localIndepSet` during rounds `1 .. T`. -/
def joinedBeforeEnd (cfg : LocalConfig) (st : NodeState V) : Bool :=
  decide ((Finset.Icc 1 cfg.rounds).filter fun r => st.joinedAt r = true).Nonempty

omit [DecidableEq V] in
theorem joinedBeforeEnd_localState_iff [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (cfg : LocalConfig) (ρ : RandTape V cfg) (v : V) :
    joinedBeforeEnd cfg (localState G cfg ρ cfg.rounds v) = true ↔
      v ∈ localIndepSet G cfg ρ := by
  unfold joinedBeforeEnd
  rw [mem_localIndepSet]
  simp only [decide_eq_true_eq, Finset.filter_nonempty_iff]
  refine exists_congr fun r => and_congr_right fun hr => ?_
  rw [joinedInRound_eq, joinedAt_eq_of_le G cfg ρ (Finset.mem_Icc.mp hr).2 v]

/-- **Near-MIS LCA (`lem:LCA`, `main.tex:354-356`)**: adaptive query tree that determines whether
vertex `v` belongs to `I` (`inI`), `Γ(I)` (`inGammaI`), or `V \ (I ∪ Γ(I))` (`uncovered`). -/
noncomputable def nearMISLCA (cfg : LocalConfig) (v : V) :
    LCAQueryTree V cfg.maxDeg cfg.rounds cfg.precBits LCAQueryTree.NearMISStatus :=
  (simRound cfg cfg.rounds v).bind fun (stV, _) =>
    if joinedBeforeEnd cfg stV then
      LCAQueryTree.ret LCAQueryTree.NearMISStatus.inI
    else
      (LCAQueryTree.queryAllAdj v).bind fun nbrList =>
        (LCAQueryTree.sequence (nbrList.toFinset.toList.map fun u =>
          (simRound cfg cfg.rounds u).bind fun (stU, _) =>
            LCAQueryTree.ret (joinedBeforeEnd cfg stU))).bind fun flags =>
          if flags.any id then
            LCAQueryTree.ret LCAQueryTree.NearMISStatus.inGammaI
          else
            LCAQueryTree.ret LCAQueryTree.NearMISStatus.uncovered

/-- Exact output specification of `nearMISLCA`. -/
theorem eval_nearMISLCA_inI_iff [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (cfg : LocalConfig) (O : AdjListOracle G cfg.maxDeg) (ρ : RandTape V cfg) (v : V) :
    (nearMISLCA cfg v).eval O.lookup ρ = LCAQueryTree.NearMISStatus.inI ↔
      v ∈ localIndepSet G cfg ρ := by
  unfold nearMISLCA
  rw [LCAQueryTree.eval_bind, eval_simRound]
  dsimp only
  cases hI : joinedBeforeEnd cfg (localState G cfg ρ cfg.rounds v) with
  | true =>
    simp [(joinedBeforeEnd_localState_iff cfg ρ v).mp hI]
  | false =>
    have hnotI : v ∉ localIndepSet G cfg ρ := fun hv => by
      have := (joinedBeforeEnd_localState_iff cfg ρ v).mpr hv
      rw [hI] at this; cases this
    simp only [Bool.false_eq_true, ↓reduceIte, LCAQueryTree.eval_bind, LCAQueryTree.eval_sequence,
      hnotI, iff_false]
    split_ifs <;> simp

theorem eval_nearMISLCA_inGammaI_iff [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (cfg : LocalConfig) (O : AdjListOracle G cfg.maxDeg) (ρ : RandTape V cfg) (v : V) :
    (nearMISLCA cfg v).eval O.lookup ρ = LCAQueryTree.NearMISStatus.inGammaI ↔
      v ∉ localIndepSet G cfg ρ ∧ v ∈ graphNbrhd G (localIndepSet G cfg ρ) := by
  have hnbrs : ((LCAQueryTree.queryAllAdj (Δ := cfg.maxDeg) (T := cfg.rounds)
      (B := cfg.precBits) v).eval O.lookup ρ).toFinset = G.neighborFinset v := by
    ext u
    rw [List.mem_toFinset, LCAQueryTree.mem_eval_queryAllAdj, SimpleGraph.mem_neighborFinset]
  unfold nearMISLCA
  rw [LCAQueryTree.eval_bind, eval_simRound]
  dsimp only
  cases hI : joinedBeforeEnd cfg (localState G cfg ρ cfg.rounds v) with
  | true =>
    simp [(joinedBeforeEnd_localState_iff cfg ρ v).mp hI]
  | false =>
    have hnotI : v ∉ localIndepSet G cfg ρ := fun hv => by
      have := (joinedBeforeEnd_localState_iff cfg ρ v).mpr hv
      rw [hI] at this; cases this
    simp only [Bool.false_eq_true, ↓reduceIte, LCAQueryTree.eval_bind, LCAQueryTree.eval_sequence,
      hnbrs, hnotI, not_false_eq_true, true_and]
    have hany :
        (((G.neighborFinset v).toList.map fun u =>
          ((simRound cfg cfg.rounds u).bind fun x =>
            LCAQueryTree.ret (joinedBeforeEnd cfg x.1)).eval O.lookup ρ).any id) = true ↔
        v ∈ graphNbrhd G (localIndepSet G cfg ρ) := by
      rw [mem_graphNbrhd]
      simp only [List.any_eq_true, List.mem_map, id_eq, LCAQueryTree.eval_bind, eval_simRound,
        LCAQueryTree.eval_ret]
      constructor
      · rintro ⟨_, ⟨u, hu, rfl⟩, hb⟩
        exact ⟨u, (joinedBeforeEnd_localState_iff cfg ρ u).mp hb,
          (G.mem_neighborFinset v u).mp (Finset.mem_toList.mp hu)⟩
      · rintro ⟨u, huI, hadj⟩
        exact ⟨true, ⟨u, Finset.mem_toList.mpr ((G.mem_neighborFinset v u).mpr hadj),
          (joinedBeforeEnd_localState_iff cfg ρ u).mpr huI⟩, rfl⟩
    rw [List.map_map]
    dsimp only [Function.comp_def]
    split_ifs with hf
    · simp [hany.mp hf]
    · simp only [LCAQueryTree.eval_ret, reduceCtorEq, false_iff]
      exact fun hmem => hf (hany.mpr hmem)

theorem eval_nearMISLCA_uncovered_iff [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (cfg : LocalConfig) (O : AdjListOracle G cfg.maxDeg) (ρ : RandTape V cfg) (v : V) :
    (nearMISLCA cfg v).eval O.lookup ρ = LCAQueryTree.NearMISStatus.uncovered ↔
      v ∈ uncoveredSet G cfg ρ := by
  rw [mem_uncoveredSet]
  cases h : (nearMISLCA cfg v).eval O.lookup ρ with
  | inI =>
    have hI := (eval_nearMISLCA_inI_iff cfg O ρ v).mp h
    simp [hI]
  | inGammaI =>
    have hG := (eval_nearMISLCA_inGammaI_iff cfg O ρ v).mp h
    simp [hG.2]
  | uncovered =>
    have hnotI : v ∉ localIndepSet G cfg ρ := by
      intro hv
      have := (eval_nearMISLCA_inI_iff cfg O ρ v).mpr hv
      rw [h] at this; cases this
    have hnotG : v ∉ graphNbrhd G (localIndepSet G cfg ρ) := by
      intro hv
      have := (eval_nearMISLCA_inGammaI_iff cfg O ρ v).mpr ⟨hnotI, hv⟩
      rw [h] at this; cases this
    simp [hnotI, hnotG]

/-- Deterministic query complexity bound for `nearMISLCA`. -/
def nearMISQueryBound (cfg : LocalConfig) : ℕ :=
  (cfg.maxDeg + 2) * (cfg.maxDeg + 1) * (cfg.rounds + 1) * lcaBranchBase cfg ^ cfg.rounds

theorem nearMISQueryBound_eq (cfg : LocalConfig) :
    nearMISQueryBound cfg =
      (cfg.maxDeg + 2) * (cfg.maxDeg + 1) * (cfg.rounds + 1) * lcaBranchBase cfg ^ cfg.rounds := by
  rfl

/-- **Lemma 2.3 (`lem:LCA`, `main.tex:354-356`)**:
There is an adaptive LCA query tree `nearMISLCA cfg v` that, for every graph `G` with maximum
degree at most `Δ`, every adjacency-list oracle `O`, and every random tape `ρ`, computes the exact
`NearMISStatus` of `v` with respect to the `T`-round LOCAL algorithm's independent set `I` using
at most `nearMISQueryBound cfg = (Δ + 2) * (Δ + 1) * (T + 1) * (2 ^ 52 + 4 * K + 8) ^ T` total
queries (graph + random-tape queries). For constant `K` and `T = O(log Δ)`, this is `poly(Δ)`. -/
theorem lemma_2_3_lca_simulation [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (cfg : LocalConfig) (hΔ : ∀ v, G.degree v ≤ cfg.maxDeg)
    (O : AdjListOracle G cfg.maxDeg) (ρ : RandTape V cfg) (v : V) :
    ((nearMISLCA cfg v).eval O.lookup ρ = LCAQueryTree.NearMISStatus.inI ↔
        v ∈ localIndepSet G cfg ρ) ∧
    ((nearMISLCA cfg v).eval O.lookup ρ = LCAQueryTree.NearMISStatus.inGammaI ↔
        v ∉ localIndepSet G cfg ρ ∧ v ∈ graphNbrhd G (localIndepSet G cfg ρ)) ∧
    ((nearMISLCA cfg v).eval O.lookup ρ = LCAQueryTree.NearMISStatus.uncovered ↔
        v ∈ uncoveredSet G cfg ρ) ∧
    (nearMISLCA cfg v).totalQueries O.lookup ρ ≤ nearMISQueryBound cfg := by
  refine ⟨eval_nearMISLCA_inI_iff cfg O ρ v, eval_nearMISLCA_inGammaI_iff cfg O ρ v,
    eval_nearMISLCA_uncovered_iff cfg O ρ v, ?_⟩
  set B := (cfg.maxDeg + 1) * (cfg.rounds + 1) * lcaBranchBase cfg ^ cfg.rounds
  have hBpos : 1 ≤ B := by
    dsimp [B]
    have hC : 1 ≤ lcaBranchBase cfg := by rw [lcaBranchBase_eq]; omega
    exact Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.one_le_pow _ _ hC)
  have hΔleB : cfg.maxDeg ≤ B := by
    dsimp [B]
    have hC : 1 ≤ lcaBranchBase cfg := by rw [lcaBranchBase_eq]; omega
    have h1 : 1 ≤ (cfg.rounds + 1) * lcaBranchBase cfg ^ cfg.rounds :=
      Nat.mul_pos (Nat.succ_pos _) (Nat.one_le_pow _ _ hC)
    calc cfg.maxDeg ≤ cfg.maxDeg + 1 := Nat.le_succ _
      _ = (cfg.maxDeg + 1) * 1 := (mul_one _).symm
      _ ≤ (cfg.maxDeg + 1) * ((cfg.rounds + 1) * lcaBranchBase cfg ^ cfg.rounds) :=
          Nat.mul_le_mul_left _ h1
      _ = (cfg.maxDeg + 1) * (cfg.rounds + 1) * lcaBranchBase cfg ^ cfg.rounds := by ring
  have hnbrs : ((LCAQueryTree.queryAllAdj (Δ := cfg.maxDeg) (T := cfg.rounds)
      (B := cfg.precBits) v).eval O.lookup ρ).toFinset = G.neighborFinset v := by
    ext u
    rw [List.mem_toFinset, LCAQueryTree.mem_eval_queryAllAdj, SimpleGraph.mem_neighborFinset]
  unfold nearMISLCA nearMISQueryBound
  rw [LCAQueryTree.totalQueries_bind, eval_simRound]
  dsimp only
  have hv := Nat.le_of_succ_le (totalQueries_simRound_le cfg hΔ O ρ le_rfl v)
  cases hI : joinedBeforeEnd cfg (localState G cfg ρ cfg.rounds v) with
  | true =>
    simp only [↓reduceIte, LCAQueryTree.totalQueries_ret, add_zero]
    calc (simRound cfg cfg.rounds v).totalQueries O.lookup ρ
        ≤ B := hv
      _ ≤ (cfg.maxDeg + 2) * B := Nat.le_mul_of_pos_left B (by omega)
      _ = (cfg.maxDeg + 2) * (cfg.maxDeg + 1) * (cfg.rounds + 1) *
            lcaBranchBase cfg ^ cfg.rounds := by dsimp [B]; ring
  | false =>
    have hqadj :
        (LCAQueryTree.queryAllAdj (Δ := cfg.maxDeg) (T := cfg.rounds)
          (B := cfg.precBits) v).totalQueries O.lookup ρ = cfg.maxDeg := by
      rw [LCAQueryTree.totalQueries_eq, LCAQueryTree.graphQueries_queryAllAdj,
        LCAQueryTree.randQueries_queryAllAdj, add_zero]
    simp only [Bool.false_eq_true, ↓reduceIte, LCAQueryTree.totalQueries_bind,
      LCAQueryTree.totalQueries_sequence, hnbrs, hqadj, List.map_map]
    have hret : (if ((G.neighborFinset v).toList.map fun u =>
        ((simRound cfg cfg.rounds u).bind fun x =>
          LCAQueryTree.ret (joinedBeforeEnd cfg x.1)).eval O.lookup ρ).any id then
        LCAQueryTree.ret (Δ := cfg.maxDeg) (T := cfg.rounds) (B := cfg.precBits)
          LCAQueryTree.NearMISStatus.inGammaI
      else LCAQueryTree.ret LCAQueryTree.NearMISStatus.uncovered).totalQueries O.lookup ρ = 0 := by
      split_ifs <;> simp
    rw [LCAQueryTree.eval_sequence, List.map_map]
    dsimp only [Function.comp_def]
    rw [hret, add_zero]
    have hcard : (G.neighborFinset v).card ≤ cfg.maxDeg := by
      rw [G.card_neighborFinset_eq_degree]
      exact hΔ v
    have hsum :
        ((G.neighborFinset v).toList.map fun u =>
          ((simRound cfg cfg.rounds u).bind fun x =>
            LCAQueryTree.ret (joinedBeforeEnd cfg x.1)).totalQueries O.lookup ρ).sum ≤
        cfg.maxDeg * B := by
      calc ((G.neighborFinset v).toList.map fun u =>
            ((simRound cfg cfg.rounds u).bind fun x =>
              LCAQueryTree.ret (joinedBeforeEnd cfg x.1)).totalQueries O.lookup ρ).sum
          ≤ ((G.neighborFinset v).toList.map fun _ => B).sum := by
            refine List.sum_le_sum fun u _ => ?_
            rw [LCAQueryTree.totalQueries_bind, LCAQueryTree.totalQueries_ret, add_zero]
            exact Nat.le_of_succ_le (totalQueries_simRound_le cfg hΔ O ρ le_rfl u)
        _ = (G.neighborFinset v).toList.length * B := by simp
        _ = (G.neighborFinset v).card * B := by rw [Finset.length_toList]
        _ ≤ cfg.maxDeg * B := Nat.mul_le_mul_right B hcard
    calc (simRound cfg cfg.rounds v).totalQueries O.lookup ρ +
          (cfg.maxDeg + ((G.neighborFinset v).toList.map fun u =>
            ((simRound cfg cfg.rounds u).bind fun x =>
              LCAQueryTree.ret (joinedBeforeEnd cfg x.1)).totalQueries O.lookup ρ).sum)
        ≤ B + (B + cfg.maxDeg * B) := by omega
      _ = (cfg.maxDeg + 2) * B := by ring
      _ = (cfg.maxDeg + 2) * (cfg.maxDeg + 1) * (cfg.rounds + 1) *
            lcaBranchBase cfg ^ cfg.rounds := by dsimp [B]; ring

end SimRound

end Papers.arxiv_2210_01104
