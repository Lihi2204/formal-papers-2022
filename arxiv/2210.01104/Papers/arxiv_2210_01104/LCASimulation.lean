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
  using only `queryAdj`, `queryRand`, and `step` nodes.
* `eval_simRound`: exact agreement `(simRound cfg t v).eval O.lookup ρ =
    (localState G cfg ρ t v, (localState G cfg ρ (t - 1) v).pShift)` for every `AdjListOracle` `O`.
* `totalQueries_simRound_le` and `totalSteps_simRound_le`: deterministic query and computation-step
  bounds `(Δ + 1) * (T + 1) * ... * (lcaBranchBase cfg) ^ t` for `t ≤ T`.
* `nearMISLCA` and **Lemma 2.3 (`lem:LCA`, `main.tex:354-356`)**: `lemma_2_3_lca_simulation`,
  returning the exact `NearMISStatus` (`inI` / `inGammaI` / `uncovered`) of any queried vertex `v`
  in deterministic query complexity `nearMISQueryBound cfg` and total computation steps
  `nearMISStepBound cfg` (both `poly(Δ)` whenever `K = O(1)` and `T = O(log Δ)`).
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
  · rw [LCAQueryTree.eval_queryRand, LCAQueryTree.eval_ret,
      randVal_eq_of_mem (cfg := cfg) ρ u h.1 h.2]
  · rw [LCAQueryTree.eval_ret, randVal_eq_zero_of_not_mem ρ u h]

theorem totalQueries_queryRandSafe_le (cfg : LocalConfig) (adj : V → Fin cfg.maxDeg → Option V)
    (ρ : RandTape V cfg) (u : V) (s : ℕ) :
    (queryRandSafe cfg u s).totalQueries adj ρ ≤ 1 := by
  by_cases h : 1 ≤ s ∧ s ≤ cfg.rounds <;>
    simp [queryRandSafe, h, LCAQueryTree.totalQueries_eq]

theorem totalSteps_queryRandSafe_le (cfg : LocalConfig) (adj : V → Fin cfg.maxDeg → Option V)
    (ρ : RandTape V cfg) (u : V) (s : ℕ) :
    (queryRandSafe cfg u s).totalSteps adj ρ ≤ 1 := by
  by_cases h : 1 ≤ s ∧ s ≤ cfg.rounds <;>
    simp [queryRandSafe, h, LCAQueryTree.totalSteps_eq, LCAQueryTree.totalQueries_eq]

/-- Build `initRelNbrs G cfg ρ v t''` from a known neighbor set `nbrs` by querying `ρ_{t''}(u)`
for each `u ∈ nbrs`. -/
noncomputable def simInitForRound [DecidableEq V] (cfg : LocalConfig) (nbrs : Finset V) (t'' : ℕ) :
    LCAQueryTree V cfg.maxDeg cfg.rounds cfg.precBits (Finset V) :=
  (LCAQueryTree.sequence (nbrs.toList.map fun u =>
    (queryRandSafe cfg u t'').bind fun val =>
      LCAQueryTree.step (cfg.precBits + 2)
        (LCAQueryTree.ret (u, belowDyadic cfg val cfg.initShift (t'' - 1))))).bind fun pairs =>
    LCAQueryTree.step (pairs.length + 1)
      (LCAQueryTree.ret ((pairs.filter fun p => p.2).map Prod.fst).toFinset)

theorem eval_simInitForRound [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (cfg : LocalConfig) (O : AdjListOracle G cfg.maxDeg) (ρ : RandTape V cfg) (v : V) {t'' : ℕ}
    (ht1 : 1 ≤ t'') (htT : t'' ≤ cfg.rounds) :
    (simInitForRound cfg (G.neighborFinset v) t'').eval O.lookup ρ =
      initRelNbrs G cfg ρ v t'' := by
  unfold simInitForRound
  rw [LCAQueryTree.eval_bind, LCAQueryTree.eval_sequence, LCAQueryTree.eval_step,
    LCAQueryTree.eval_ret]
  ext u
  simp only [List.mem_toFinset, List.mem_map, List.mem_filter, List.map_map, Function.comp_def,
    LCAQueryTree.eval_bind, eval_queryRandSafe, LCAQueryTree.eval_step, LCAQueryTree.eval_ret,
    mem_initRelNbrs]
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
    LCAQueryTree.totalQueries_step, LCAQueryTree.totalQueries_ret, add_zero, List.map_map]
  dsimp only [Function.comp_def]
  exact (List.sum_le_sum (g := fun _ => 1) fun u _ => by
    rw [LCAQueryTree.totalQueries_bind, LCAQueryTree.totalQueries_step,
      LCAQueryTree.totalQueries_ret, add_zero]
    exact totalQueries_queryRandSafe_le cfg adj ρ u t'').trans_eq (by simp [Finset.length_toList])

theorem totalSteps_simInitForRound_le [DecidableEq V] (cfg : LocalConfig)
    (adj : V → Fin cfg.maxDeg → Option V) (ρ : RandTape V cfg) (nbrs : Finset V) (t'' : ℕ) :
    (simInitForRound cfg nbrs t'').totalSteps adj ρ ≤ nbrs.card * (cfg.precBits + 4) + 1 := by
  unfold simInitForRound
  rw [LCAQueryTree.totalSteps_bind, LCAQueryTree.totalSteps_sequence, LCAQueryTree.eval_sequence,
    LCAQueryTree.totalSteps_step, LCAQueryTree.totalSteps_ret, add_zero, List.length_map,
    List.length_map, Finset.length_toList, List.map_map]
  dsimp only [Function.comp_def]
  have hsum : (nbrs.toList.map fun u =>
        ((queryRandSafe cfg u t'').bind fun val => LCAQueryTree.step (cfg.precBits + 2)
          (LCAQueryTree.ret (u, belowDyadic cfg val cfg.initShift (t'' - 1)))).totalSteps
          adj ρ).sum ≤ nbrs.card * (cfg.precBits + 3) :=
    (List.sum_le_sum (g := fun _ => cfg.precBits + 3) fun u _ => by
      rw [LCAQueryTree.totalSteps_bind, LCAQueryTree.totalSteps_step,
        LCAQueryTree.totalSteps_ret, add_zero]
      have := totalSteps_queryRandSafe_le cfg adj ρ u t''; omega).trans_eq
      (by simp [Finset.length_toList])
  linarith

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
      LCAQueryTree.step (nbrs.card + (cfg.rounds + 1) ^ 2 + 1)
        (LCAQueryTree.ret
          { relNbrs := relNbrsFn
            stopped := stoppedFn
            sleeping := sleepingFn
            dead := false
            joinedAt := fun _ => false
            pShift := cfg.initShift })

private theorem eval_queryAllAdj_toFinset [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (cfg : LocalConfig) (O : AdjListOracle G cfg.maxDeg)
    (ρ : RandTape V cfg) (v : V) :
    ((LCAQueryTree.queryAllAdj (Δ := cfg.maxDeg) (T := cfg.rounds)
      (B := cfg.precBits) v).eval O.lookup ρ).toFinset = G.neighborFinset v := by
  ext u
  rw [List.mem_toFinset, LCAQueryTree.mem_eval_queryAllAdj, SimpleGraph.mem_neighborFinset]

theorem eval_simInit [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (cfg : LocalConfig) (O : AdjListOracle G cfg.maxDeg) (ρ : RandTape V cfg) (v : V) :
    (simInit cfg v).eval O.lookup ρ = localState G cfg ρ 0 v := by
  unfold simInit
  rw [LCAQueryTree.eval_bind, LCAQueryTree.eval_bind, LCAQueryTree.eval_sequence,
    LCAQueryTree.eval_step, LCAQueryTree.eval_ret, eval_queryAllAdj_toFinset]
  have hrel :
      (fun t'' => if 1 ≤ t'' ∧ t'' ≤ cfg.rounds then
        (((List.range cfg.rounds).map fun i =>
          simInitForRound cfg (G.neighborFinset v) (i + 1)).map
            fun t => t.eval O.lookup ρ).getD (t'' - 1) ∅ else ∅) = initRelNbrs G cfg ρ v := by
    funext t''
    by_cases h : 1 ≤ t'' ∧ t'' ≤ cfg.rounds
    · simp only [h, and_self, ↓reduceIte, List.map_map, Function.comp_def]
      have hlt : t'' - 1 < ((List.range cfg.rounds).map fun i =>
          (simInitForRound cfg (G.neighborFinset v) (i + 1)).eval O.lookup ρ).length := by
        simp; omega
      rw [List.getD, List.getElem?_eq_getElem hlt, Option.getD_some, List.getElem_map,
        List.getElem_range, show t'' - 1 + 1 = t'' by omega]
      exact eval_simInitForRound cfg O ρ v h.1 h.2
    · simp only [h, ↓reduceIte]; ext u
      simp only [Finset.notMem_empty, mem_initRelNbrs, false_iff]
      rintro ⟨h1, h2, _⟩; exact h ⟨h1, h2⟩
  apply NodeState.ext
  · rw [localState_zero_relNbrs]; exact hrel
  · funext t; rw [localState_zero_stopped]; apply Bool.eq_iff_iff.mpr
    rw [initStopped_eq_true_iff, hrel]; dsimp only
    split_ifs with h
    · simp [h]
    · exact ⟨fun hc => (by cases hc), fun ⟨h1, h2, _⟩ => (h ⟨h1, h2⟩).elim⟩
  · funext s; rw [localState_zero_sleeping]; apply Bool.eq_iff_iff.mpr
    rw [initSleeping_eq_true_iff, hrel]; dsimp only
    split_ifs with h
    · simp [Finset.filter_nonempty_iff, h]
    · exact ⟨fun hc => (by cases hc), fun ⟨h1, h2, _⟩ => (h ⟨h1, h2⟩).elim⟩
  · rw [localState_zero_dead]
  · funext r; rw [localState_zero_joinedAt]
  · rw [localState_zero_pShift]

theorem totalQueries_simInit_le [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (cfg : LocalConfig) (hΔ : ∀ v, G.degree v ≤ cfg.maxDeg)
    (O : AdjListOracle G cfg.maxDeg) (ρ : RandTape V cfg) (v : V) :
    (simInit cfg v).totalQueries O.lookup ρ ≤ cfg.maxDeg * (cfg.rounds + 1) := by
  unfold simInit
  rw [LCAQueryTree.totalQueries_bind, LCAQueryTree.totalQueries_bind,
    LCAQueryTree.totalQueries_sequence, LCAQueryTree.totalQueries_step,
    LCAQueryTree.totalQueries_ret, add_zero, eval_queryAllAdj_toFinset,
    LCAQueryTree.totalQueries_eq, LCAQueryTree.graphQueries_queryAllAdj,
    LCAQueryTree.randQueries_queryAllAdj, add_zero, List.map_map]
  dsimp only [Function.comp_def]
  have hcard : (G.neighborFinset v).card ≤ cfg.maxDeg := by
    rw [G.card_neighborFinset_eq_degree]; exact hΔ v
  have hsum :
      ((List.range cfg.rounds).map fun i =>
        (simInitForRound cfg (G.neighborFinset v) (i + 1)).totalQueries O.lookup ρ).sum ≤
      cfg.rounds * cfg.maxDeg :=
    (List.sum_le_sum fun i _ =>
      (totalQueries_simInitForRound_le cfg O.lookup ρ _ (i + 1)).trans hcard).trans_eq (by simp)
  nlinarith

theorem totalSteps_simInit_le [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (cfg : LocalConfig) (hΔ : ∀ v, G.degree v ≤ cfg.maxDeg)
    (O : AdjListOracle G cfg.maxDeg) (ρ : RandTape V cfg) (v : V) :
    (simInit cfg v).totalSteps O.lookup ρ ≤
      2 * cfg.maxDeg + cfg.rounds * (cfg.maxDeg * (cfg.precBits + 4) + 1) +
        cfg.maxDeg + (cfg.rounds + 1) ^ 2 + 1 := by
  unfold simInit
  rw [LCAQueryTree.totalSteps_bind, LCAQueryTree.totalSteps_bind,
    LCAQueryTree.totalSteps_sequence, LCAQueryTree.totalSteps_step,
    LCAQueryTree.totalSteps_ret, add_zero, eval_queryAllAdj_toFinset,
    LCAQueryTree.totalSteps_queryAllAdj, List.map_map]
  dsimp only [Function.comp_def]
  have hcard : (G.neighborFinset v).card ≤ cfg.maxDeg := by
    rw [G.card_neighborFinset_eq_degree]; exact hΔ v
  have hsum :
      ((List.range cfg.rounds).map fun i =>
        (simInitForRound cfg (G.neighborFinset v) (i + 1)).totalSteps O.lookup ρ).sum ≤
      cfg.rounds * (cfg.maxDeg * (cfg.precBits + 4) + 1) :=
    (List.sum_le_sum fun i _ => (totalSteps_simInitForRound_le cfg O.lookup ρ _ (i + 1)).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ hcard) 1)).trans_eq (by simp)
  omega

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
    LCAQueryTree.step 1 (LCAQueryTree.ret true)
  else if stPrev.sleeping (t + 1) then
    LCAQueryTree.step 1 (LCAQueryTree.ret false)
  else
    (LCAQueryTree.sequence ((List.finRange t).map fun i =>
      (LCAQueryTree.sequence ((stPrev.relNbrs (i.val + 1)).toList.map fun w =>
        (oracle (i.val + 1) (by omega) w).bind fun res =>
          LCAQueryTree.step 2 (LCAQueryTree.ret (res.1.joinedAt (i.val + 1))))).bind fun bs =>
        LCAQueryTree.step 1 (LCAQueryTree.ret (bs.any id)))).bind fun roundFlags =>
      LCAQueryTree.step (t + 1) (LCAQueryTree.ret (roundFlags.any id))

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
        LCAQueryTree.eval_sequence, LCAQueryTree.eval_step, LCAQueryTree.eval_ret,
        List.map_map, Function.comp_def]
      rw [List.any_eq_true]
      constructor
      · rintro ⟨b, hbmem, hb⟩
        rw [List.mem_map] at hbmem; rcases hbmem with ⟨i, -, rfl⟩
        rw [id_eq, List.any_eq_true] at hb; rcases hb with ⟨b2, hb2mem, hb2⟩
        rw [List.mem_map] at hb2mem; rcases hb2mem with ⟨w, hw, rfl⟩
        rw [horacle (i.val + 1) (by omega) w] at hb2
        exact ⟨i.val + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, w, Finset.mem_toList.mp hw,
          by rw [joinedInRound_eq]; exact hb2⟩
      · rintro ⟨r, hr, w, hw, hj⟩
        rw [Finset.mem_Icc] at hr
        let i : Fin t := ⟨r - 1, by omega⟩
        have hi : i.val + 1 = r := by dsimp [i]; omega
        refine ⟨true, List.mem_map.mpr ⟨i, List.mem_finRange i, ?_⟩, rfl⟩
        rw [List.any_eq_true]
        refine ⟨true, List.mem_map.mpr ⟨w, Finset.mem_toList.mpr (by rwa [hi]), ?_⟩, rfl⟩
        rw [horacle (i.val + 1) (by omega) w]; simpa [hi, joinedInRound_eq] using hj

private theorem sum_finRange_eq_sum_Icc (t : ℕ) (g : ℕ → ℕ) :
    ((List.finRange t).map fun i => g (i.val + 1)).sum = ∑ r ∈ Finset.Icc 1 t, g r := by
  rw [← List.sum_toFinset _ (List.nodup_finRange t)]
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
        LCAQueryTree.totalQueries_sequence, LCAQueryTree.totalQueries_step,
        LCAQueryTree.totalQueries_ret, add_zero, List.map_map, Function.comp_def]
      calc ((List.finRange t).map (fun i =>
            ((stPrev.relNbrs (i.val + 1)).toList.map fun w =>
              (oracle (i.val + 1) (by omega) w).totalQueries adj ρ).sum)).sum
          ≤ ((List.finRange t).map (fun i =>
              (stPrev.relNbrs (i.val + 1)).card * f (i.val + 1))).sum :=
            List.sum_le_sum fun i _ => (List.sum_le_sum fun w _ =>
              hf (i.val + 1) (by omega) w).trans_eq (by simp [Finset.length_toList])
        _ = ∑ r ∈ Finset.Icc 1 t, (stPrev.relNbrs r).card * f r :=
            sum_finRange_eq_sum_Icc t (fun r => (stPrev.relNbrs r).card * f r)

theorem totalSteps_simStep1_le (adj : V → Fin cfg.maxDeg → Option V) (ρ : RandTape V cfg)
    (t : ℕ)
    (oracle : (r : ℕ) → r ≤ t → V →
      LCAQueryTree V cfg.maxDeg cfg.rounds cfg.precBits (NodeState V × ℕ))
    (stPrev : NodeState V) (f : ℕ → ℕ)
    (hf : ∀ r (hr : r ≤ t) u, (oracle r hr u).totalSteps adj ρ + 2 ≤ f r) :
    (simStep1 cfg t oracle stPrev).totalSteps adj ρ ≤
      if stPrev.sleeping (t + 1) then 1
      else 2 * t + 1 + ∑ r ∈ Finset.Icc 1 t, (stPrev.relNbrs r).card * f r := by
  unfold simStep1
  cases hdead : stPrev.dead with
  | true => simp; split_ifs <;> omega
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hslp : stPrev.sleeping (t + 1) with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, LCAQueryTree.totalSteps_bind,
        LCAQueryTree.totalSteps_sequence, LCAQueryTree.totalSteps_step,
        LCAQueryTree.totalSteps_ret, add_zero, List.map_map, Function.comp_def]
      have hsum : ((List.finRange t).map (fun i =>
            ((stPrev.relNbrs (i.val + 1)).toList.map fun w =>
              (oracle (i.val + 1) (by omega) w).totalSteps adj ρ + 2).sum + 1)).sum ≤
          t + ∑ r ∈ Finset.Icc 1 t, (stPrev.relNbrs r).card * f r := by
        calc _ ≤ ((List.finRange t).map fun i =>
                (stPrev.relNbrs (i.val + 1)).card * f (i.val + 1) + 1).sum :=
              List.sum_le_sum fun i _ => Nat.add_le_add_right
                ((List.sum_le_sum (g := fun _ => f (i.val + 1)) fun w _ =>
                  hf (i.val + 1) (by omega) w).trans_eq (by simp [Finset.length_toList])) 1
          _ = ∑ r ∈ Finset.Icc 1 t, ((stPrev.relNbrs r).card * f r + 1) :=
              sum_finRange_eq_sum_Icc t (fun r => (stPrev.relNbrs r).card * f r + 1)
          _ = t + ∑ r ∈ Finset.Icc 1 t, (stPrev.relNbrs r).card * f r := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one]
              omega
      omega

/-- Inner Step 2 refinement subroutine for a single future round `t''` across past rounds `rs`. -/
noncomputable def simRefineStep2 [DecidableEq V] (t : ℕ)
    (oracle : (r : ℕ) → r ≤ t → V →
      LCAQueryTree V cfg.maxDeg cfg.rounds cfg.precBits (NodeState V × ℕ))
    (t'' : ℕ) :
    (rs : List ℕ) → (∀ r ∈ rs, r ≤ t) → Finset V × Bool →
      LCAQueryTree V cfg.maxDeg cfg.rounds cfg.precBits (Finset V × Bool × Option ℕ)
  | [], _, (curSet, curStopped) =>
      LCAQueryTree.step 1 (LCAQueryTree.ret (curSet, curStopped, none))
  | r :: rs, hrs, (curSet, curStopped) =>
    if curStopped then
      LCAQueryTree.step 1 (LCAQueryTree.ret (curSet, true, none))
    else
      (LCAQueryTree.sequence (curSet.toList.map fun u =>
        (oracle r (hrs r List.mem_cons_self) u).bind fun res =>
          (queryRandSafe cfg u t'').bind fun val =>
            LCAQueryTree.step (cfg.precBits + 3)
              (LCAQueryTree.ret (u, !res.1.dead && belowDyadic cfg val res.2 (t'' - r))))).bind
        fun pairs =>
          let nextSet := ((pairs.filter fun p => p.2).map Prod.fst).toFinset
          if 2 ^ (5 * (t'' - r)) + cfg.threshK < nextSet.card then
            LCAQueryTree.step 1 (LCAQueryTree.ret (nextSet, true, some r))
          else
            LCAQueryTree.step 1 (simRefineStep2 t oracle t'' rs
              (fun r' hr' => hrs r' (List.mem_cons_of_mem _ hr')) (nextSet, false))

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
    rw [simRefineStep2, LCAQueryTree.eval_step, LCAQueryTree.eval_ret, refineStep2ForRound_nil]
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
                LCAQueryTree.step (cfg.precBits + 3)
                  (LCAQueryTree.ret (u, !res.1.dead && belowDyadic cfg val res.2 (t'' - r)))).map
            fun tree => tree.eval O.lookup ρ).filter fun p => p.2).map Prod.fst).toFinset =
          curSet.filter (fun u =>
            (!(localState G cfg ρ r u).dead &&
              belowDyadic cfg (randVal ρ u t'') (localState G cfg ρ (r - 1) u).pShift
                (t'' - r)) = true) := by
        ext u
        simp only [List.mem_toFinset, List.mem_map, List.mem_filter, List.map_map,
          Function.comp_def, LCAQueryTree.eval_bind, eval_queryRandSafe, LCAQueryTree.eval_step,
          LCAQueryTree.eval_ret, Finset.mem_filter, Finset.mem_toList]
        constructor
        · rintro ⟨⟨w, b⟩, ⟨⟨x, hx, hEq⟩, hb⟩, hwu⟩
          rw [horacle r (hrs r List.mem_cons_self) x] at hEq
          injection hEq with hxw hbx; subst hxw; subst hwu; subst hbx; exact ⟨hx, hb⟩
        · rintro ⟨hu, hcond⟩
          refine ⟨(u, !(localState G cfg ρ r u).dead &&
            belowDyadic cfg (randVal ρ u t'') (localState G cfg ρ (r - 1) u).pShift (t'' - r)),
            ⟨⟨u, hu, by rw [horacle r (hrs r List.mem_cons_self) u]⟩, hcond⟩, rfl⟩
      rw [hset]
      split_ifs with hcard
      · rw [LCAQueryTree.eval_step, LCAQueryTree.eval_ret]
      · rw [LCAQueryTree.eval_step]; exact ih (fun r' hr' => hrs r' (List.mem_cons_of_mem _ hr')) _

private theorem simRefineStep2_nextSet_subset [DecidableEq V] (cfg : LocalConfig)
    (adj : V → Fin cfg.maxDeg → Option V) (ρ : RandTape V cfg) (t : ℕ)
    (oracle : (r : ℕ) → r ≤ t → V →
      LCAQueryTree V cfg.maxDeg cfg.rounds cfg.precBits (NodeState V × ℕ))
    (t'' r : ℕ) (hr : r ≤ t) (curSet : Finset V) :
    let pairs := (curSet.toList.map fun u =>
      ((oracle r hr u).bind fun res => (queryRandSafe cfg u t'').bind fun val =>
        LCAQueryTree.step (cfg.precBits + 3)
          (LCAQueryTree.ret (u, !res.1.dead && belowDyadic cfg val res.2 (t'' - r)))).eval adj ρ)
    ((pairs.filter fun p => p.2).map Prod.fst).toFinset ⊆ curSet := by
  intro pairs u hu
  simp only [pairs, List.mem_toFinset, List.mem_map, List.mem_filter,
    LCAQueryTree.eval_bind, LCAQueryTree.eval_step, LCAQueryTree.eval_ret] at hu
  rcases hu with ⟨⟨w, b⟩, ⟨⟨x, hx, hEq⟩, _⟩, hwu⟩
  injection hEq with hxw _; subst hxw; subst hwu; exact Finset.mem_toList.mp hx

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
  | nil => simp [simRefineStep2]
  | cons r rs ih =>
    rw [simRefineStep2]
    cases curStopped with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, LCAQueryTree.totalQueries_bind,
        LCAQueryTree.totalQueries_sequence, List.map_cons, List.sum_cons, List.map_map]
      have hsub := simRefineStep2_nextSet_subset cfg adj ρ t oracle t'' r
        (hrs r List.mem_cons_self) curSet
      have hhead : (curSet.toList.map fun u =>
          ((oracle r (hrs r List.mem_cons_self) u).bind fun res => (queryRandSafe cfg u t'').bind
            fun val => LCAQueryTree.step (cfg.precBits + 3) (LCAQueryTree.ret
              (u, !res.1.dead && belowDyadic cfg val res.2 (t'' - r)))).totalQueries adj ρ).sum ≤
          curSet.card * f r := by
        calc _ ≤ (curSet.toList.map fun _ => f r).sum :=
              List.sum_le_sum fun u _ => by
                rw [LCAQueryTree.totalQueries_bind, LCAQueryTree.totalQueries_bind,
                  LCAQueryTree.totalQueries_step, LCAQueryTree.totalQueries_ret, add_zero]
                have := totalQueries_queryRandSafe_le cfg adj ρ u t''
                have := hf r (hrs r List.mem_cons_self) u; omega
          _ = curSet.card * f r := by simp [Finset.length_toList]
      rw [LCAQueryTree.eval_sequence, List.map_map]
      refine Nat.add_le_add hhead ?_
      split_ifs
      · simp
      · have hrec := ih (fun r' hr' => hrs r' (List.mem_cons_of_mem _ hr'))
          ((List.map Prod.fst (List.filter (fun p => p.2)
            (List.map ((fun t => LCAQueryTree.eval adj ρ t) ∘ fun u =>
              (oracle r (hrs r List.mem_cons_self) u).bind fun res =>
                (queryRandSafe cfg u t'').bind fun val => LCAQueryTree.step (cfg.precBits + 3)
                  (LCAQueryTree.ret (u, !res.1.dead && belowDyadic cfg val res.2 (t'' - r))))
              curSet.toList))).toFinset) false
        simp only [LCAQueryTree.totalQueries_step, Bool.false_eq_true, ↓reduceIte] at hrec ⊢
        exact hrec.trans (List.sum_le_sum fun r' _ =>
          Nat.mul_le_mul_right _ (Finset.card_le_card hsub))

theorem totalSteps_simRefineStep2_le [DecidableEq V] (adj : V → Fin cfg.maxDeg → Option V)
    (ρ : RandTape V cfg) (t : ℕ)
    (oracle : (r : ℕ) → r ≤ t → V →
      LCAQueryTree V cfg.maxDeg cfg.rounds cfg.precBits (NodeState V × ℕ))
    (t'' : ℕ) (rs : List ℕ) (hrs : ∀ r ∈ rs, r ≤ t) (curSet : Finset V) (curStopped : Bool)
    (f : ℕ → ℕ)
    (hf : ∀ r (hr : r ≤ t) u, (oracle r hr u).totalSteps adj ρ + (cfg.precBits + 4) ≤ f r) :
    (simRefineStep2 cfg t oracle t'' rs hrs (curSet, curStopped)).totalSteps adj ρ ≤
      if curStopped then 1 else (rs.map fun r => curSet.card * f r + 1).sum + 1 := by
  induction rs generalizing curSet curStopped with
  | nil => cases curStopped <;> simp [simRefineStep2]
  | cons r rs ih =>
    rw [simRefineStep2]
    cases curStopped with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, LCAQueryTree.totalSteps_bind,
        LCAQueryTree.totalSteps_sequence, List.map_cons, List.sum_cons, List.map_map]
      have hsub := simRefineStep2_nextSet_subset cfg adj ρ t oracle t'' r
        (hrs r List.mem_cons_self) curSet
      have hhead : (curSet.toList.map fun u =>
          ((oracle r (hrs r List.mem_cons_self) u).bind fun res => (queryRandSafe cfg u t'').bind
            fun val => LCAQueryTree.step (cfg.precBits + 3) (LCAQueryTree.ret
              (u, !res.1.dead && belowDyadic cfg val res.2 (t'' - r)))).totalSteps adj ρ).sum ≤
          curSet.card * f r := by
        calc _ ≤ (curSet.toList.map fun _ => f r).sum :=
              List.sum_le_sum fun u _ => by
                rw [LCAQueryTree.totalSteps_bind, LCAQueryTree.totalSteps_bind,
                  LCAQueryTree.totalSteps_step, LCAQueryTree.totalSteps_ret, add_zero]
                have := totalSteps_queryRandSafe_le cfg adj ρ u t''
                have := hf r (hrs r List.mem_cons_self) u; omega
          _ = curSet.card * f r := by simp [Finset.length_toList]
      rw [LCAQueryTree.eval_sequence, List.map_map]
      refine (Nat.add_le_add hhead (?_ : _ ≤
          1 + (rs.map fun r' => curSet.card * f r' + 1).sum + 1)).trans (by omega)
      split_ifs
      · simp
      · have hrec := ih (fun r' hr' => hrs r' (List.mem_cons_of_mem _ hr'))
          ((List.map Prod.fst (List.filter (fun p => p.2)
            (List.map ((fun t => LCAQueryTree.eval adj ρ t) ∘ fun u =>
              (oracle r (hrs r List.mem_cons_self) u).bind fun res =>
                (queryRandSafe cfg u t'').bind fun val => LCAQueryTree.step (cfg.precBits + 3)
                  (LCAQueryTree.ret (u, !res.1.dead && belowDyadic cfg val res.2 (t'' - r))))
              curSet.toList))).toFinset) false
        simp only [LCAQueryTree.totalSteps_step, Bool.false_eq_true, ↓reduceIte] at hrec ⊢
        have hsum := hrec.trans (Nat.add_le_add_right (List.sum_le_sum fun r' _ =>
          Nat.add_le_add_right (Nat.mul_le_mul_right _ (Finset.card_le_card hsub)) 1) 1)
        omega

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
    LCAQueryTree.step (cfg.rounds + 1) (LCAQueryTree.ret (newRelNbrs, newStopped, newSleep))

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
  dsimp only; unfold simStep2
  rw [LCAQueryTree.eval_bind, LCAQueryTree.eval_sequence, LCAQueryTree.eval_step,
    LCAQueryTree.eval_ret]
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
    intro t''; rw [step2ForTarget_eq]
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
        List.getElem_range, show t + 1 + (t'' - (t + 1)) = t'' by omega]
      exact eval_simRefineStep2 cfg O ρ t oracle horacle t'' _ _ _
    · rfl
  refine ⟨funext fun t'' => congrArg Prod.fst (hget t''),
    funext fun t'' => congrArg (fun x => x.2.1) (hget t''), funext fun s => ?_⟩
  apply Bool.eq_iff_iff.mpr; rw [step2NewSleep_eq_true_iff]
  simp only [hget, decide_eq_true_eq, Finset.filter_nonempty_iff]
  constructor
  · rintro ⟨t'', ht'', hmatch⟩
    cases hm : (step2ForTarget cfg ρ (fun r u => (localState G cfg ρ r u).dead)
        (fun r u => (localState G cfg ρ (r - 1) u).pShift) (t + 1) t''
        ((localState G cfg ρ t v).relNbrs t'') ((localState G cfg ρ t v).stopped t'')).2.2 with
    | none => simp [hm] at hmatch
    | some r => simp only [hm, decide_eq_true_eq] at hmatch; exact ⟨t'', ht'', r, hm, hmatch⟩
  · rintro ⟨t'', ht'', r, hr, h1, h2⟩; exact ⟨t'', ht'', by simp [hr, h1, h2]⟩

private theorem list_map_add_one_sum (l : List ℕ) (g : ℕ → ℕ) :
    (l.map fun r => g r + 1).sum = (l.map g).sum + l.length := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega

private theorem sum_range_step2_eq (cfg : LocalConfig) (t : ℕ) (stPrev : NodeState V)
    (f : ℕ → ℕ) :
    (∑ i ∈ Finset.range (cfg.rounds + 1 - (t + 1)),
      if stPrev.stopped (t + 1 + i) then 0
      else ∑ r ∈ (step2Range (t + 1) (t + 1 + i)).toFinset,
        (stPrev.relNbrs (t + 1 + i)).card * f r) =
    ∑ r ∈ Finset.Icc 1 t,
      (∑ t'' ∈ (Finset.Icc (t + 1) cfg.rounds).filter (fun t'' =>
          r ∈ step2Range (t + 1) t'' ∧ stPrev.stopped t'' = false),
        (stPrev.relNbrs t'').card) * f r := by
  have h1 :
      (∑ i ∈ Finset.range (cfg.rounds + 1 - (t + 1)),
        if stPrev.stopped (t + 1 + i) then 0
        else ∑ r ∈ (step2Range (t + 1) (t + 1 + i)).toFinset,
          (stPrev.relNbrs (t + 1 + i)).card * f r) =
      ∑ t'' ∈ Finset.Icc (t + 1) cfg.rounds,
        if stPrev.stopped t'' then 0
        else ∑ r ∈ (step2Range (t + 1) t'').toFinset, (stPrev.relNbrs t'').card * f r := by
    refine Finset.sum_nbij' (fun i => t + 1 + i) (fun t'' => t'' - (t + 1)) ?_ ?_ ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega
    · intro t'' ht''; rw [Finset.mem_Icc] at ht''; rw [Finset.mem_range]; omega
    · intro i _; omega
    · intro t'' ht''; rw [Finset.mem_Icc] at ht''; omega
    · intro i _; rfl
  rw [h1]
  have hinner : ∀ t'' ∈ Finset.Icc (t + 1) cfg.rounds,
      (if stPrev.stopped t'' then 0
        else ∑ r ∈ (step2Range (t + 1) t'').toFinset, (stPrev.relNbrs t'').card * f r) =
      ∑ r ∈ Finset.Icc 1 t,
        if r ∈ step2Range (t + 1) t'' ∧ stPrev.stopped t'' = false then
          (stPrev.relNbrs t'').card * f r else 0 := by
    intro t'' _
    cases hst : stPrev.stopped t'' with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, and_true, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext r; simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨fun hr => ⟨⟨(mem_step2Range.mp hr).1, by have := (mem_step2Range.mp hr).2.1; omega⟩,
        hr⟩, fun h => h.2⟩
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.sum_filter, Finset.sum_mul]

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
    LCAQueryTree.totalQueries_step, LCAQueryTree.totalQueries_ret, add_zero, List.map_map]
  dsimp only [Function.comp_def]
  refine (le_trans ?_ (sum_range_step2_eq cfg t stPrev f).le)
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  refine List.sum_le_sum fun i _ => ?_
  have hq := totalQueries_simRefineStep2_le cfg adj ρ t oracle (t + 1 + i)
    (step2Range (t + 1) (t + 1 + i)) (fun r hr => by have := (mem_step2Range.mp hr).2.1; omega)
    (stPrev.relNbrs (t + 1 + i)) (stPrev.stopped (t + 1 + i)) f hf
  have hnodup := (step2Range_pairwise_lt (t + 1) (t + 1 + i)).imp fun h => ne_of_lt h
  rwa [← List.sum_toFinset _ hnodup] at hq

theorem totalSteps_simStep2_le [DecidableEq V] (adj : V → Fin cfg.maxDeg → Option V)
    (ρ : RandTape V cfg) (t : ℕ)
    (oracle : (r : ℕ) → r ≤ t → V →
      LCAQueryTree V cfg.maxDeg cfg.rounds cfg.precBits (NodeState V × ℕ))
    (stPrev : NodeState V) (f : ℕ → ℕ)
    (hf : ∀ r (hr : r ≤ t) u, (oracle r hr u).totalSteps adj ρ + (cfg.precBits + 4) ≤ f r) :
    (simStep2 cfg t oracle stPrev).totalSteps adj ρ ≤
      (∑ r ∈ Finset.Icc 1 t,
        (∑ t'' ∈ (Finset.Icc (t + 1) cfg.rounds).filter (fun t'' =>
            r ∈ step2Range (t + 1) t'' ∧ stPrev.stopped t'' = false),
          (stPrev.relNbrs t'').card) * f r) + (cfg.rounds + 1) ^ 2 := by
  unfold simStep2
  rw [LCAQueryTree.totalSteps_bind, LCAQueryTree.totalSteps_sequence, LCAQueryTree.totalSteps_step,
    LCAQueryTree.totalSteps_ret, add_zero, List.map_map]
  dsimp only [Function.comp_def]
  have h1 :
      ((List.range (cfg.rounds + 1 - (t + 1))).map (fun i =>
        (simRefineStep2 cfg t oracle (t + 1 + i) (step2Range (t + 1) (t + 1 + i))
          (fun r hr => by have := (mem_step2Range.mp hr).2.1; omega)
          (stPrev.relNbrs (t + 1 + i), stPrev.stopped (t + 1 + i))).totalSteps adj ρ)).sum ≤
      ∑ i ∈ Finset.range (cfg.rounds + 1 - (t + 1)),
        ((if stPrev.stopped (t + 1 + i) then 0
          else ∑ r ∈ (step2Range (t + 1) (t + 1 + i)).toFinset,
            (stPrev.relNbrs (t + 1 + i)).card * f r) + (t + 1)) := by
    rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
    refine List.sum_le_sum fun i _ => ?_
    have hs := totalSteps_simRefineStep2_le cfg adj ρ t oracle (t + 1 + i)
      (step2Range (t + 1) (t + 1 + i)) (fun r hr => by have := (mem_step2Range.mp hr).2.1; omega)
      (stPrev.relNbrs (t + 1 + i)) (stPrev.stopped (t + 1 + i)) f hf
    have hnodup : (step2Range (t + 1) (t + 1 + i)).Nodup :=
      (step2Range_pairwise_lt (t + 1) (t + 1 + i)).imp fun h => ne_of_lt h
    have hlen : (step2Range (t + 1) (t + 1 + i)).length ≤ t := by
      rw [← List.toFinset_card_of_nodup hnodup]
      exact (Finset.card_le_card fun r hr => by
        have hrm := mem_step2Range.mp (List.mem_toFinset.mp hr)
        exact Finset.mem_Icc.mpr ⟨hrm.1, Nat.lt_succ_iff.mp hrm.2.1⟩).trans_eq (by simp)
    cases hst : stPrev.stopped (t + 1 + i)
    · simp only [hst, Bool.false_eq_true, ↓reduceIte] at hs ⊢
      rw [list_map_add_one_sum, ← List.sum_toFinset _ hnodup] at hs
      omega
    · simp only [hst, ↓reduceIte] at hs ⊢; omega
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
    sum_range_step2_eq cfg t stPrev f] at h1
  have hconst : (cfg.rounds + 1 - (t + 1)) * (t + 1) + (cfg.rounds + 1) ≤ (cfg.rounds + 1) ^ 2 := by
    by_cases hlt : t + 1 ≤ cfg.rounds
    · have : (cfg.rounds + 1 - (t + 1)) * (t + 1) ≤ cfg.rounds * cfg.rounds :=
        Nat.mul_le_mul (by omega) hlt
      nlinarith
    · rw [show cfg.rounds + 1 - (t + 1) = 0 by omega, zero_mul, zero_add]; nlinarith
  omega

/-- Step 4 subroutine for round `t + 1`: compute `(joinedNow, nextPShift)` using `0` queries when
`v` is sleeping in round `t + 1`, and otherwise querying `ρ_{t+1}(v)` and
`(simRound t w, ρ_{t+1}(w))` for each `w ∈ N_{t+1}(v)`. -/
noncomputable def simStep4 (t : ℕ)
    (oracle : (r : ℕ) → r ≤ t → V →
      LCAQueryTree V cfg.maxDeg cfg.rounds cfg.precBits (NodeState V × ℕ))
    (stPrev : NodeState V) (v : V) (d1 : Bool) :
    LCAQueryTree V cfg.maxDeg cfg.rounds cfg.precBits (Bool × ℕ) :=
  if stPrev.sleeping (t + 1) then
    LCAQueryTree.step 1 (LCAQueryTree.ret (false, stPrev.pShift + 1))
  else
    (queryRandSafe cfg v (t + 1)).bind fun valSelf =>
      let mkSelf := !stPrev.dead && belowDyadic cfg valSelf stPrev.pShift 0
      (LCAQueryTree.sequence ((stPrev.relNbrs (t + 1)).toList.map fun w =>
        (oracle t le_rfl w).bind fun res =>
          (queryRandSafe cfg w (t + 1)).bind fun valW =>
            LCAQueryTree.step (cfg.precBits + 3)
              (LCAQueryTree.ret (!res.1.dead && belowDyadic cfg valW res.1.pShift 0)))).bind
        fun marks =>
          let anyNbrMk := marks.any id
          let joinedNow := !d1 && mkSelf && !anyNbrMk
          let nextPShift := if anyNbrMk then stPrev.pShift + 1 else max (stPrev.pShift - 1) 1
          LCAQueryTree.step (cfg.precBits + 3) (LCAQueryTree.ret (joinedNow, nextPShift))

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
  dsimp only; unfold simStep4
  cases hslp : (localState G cfg ρ t v).sleeping (t + 1) with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.and_true,
      LCAQueryTree.eval_bind, LCAQueryTree.eval_sequence, eval_queryRandSafe,
      LCAQueryTree.eval_step, LCAQueryTree.eval_ret]
    have hmkSelf :
        (!(localState G cfg ρ t v).dead &&
          belowDyadic cfg (randVal ρ v (t + 1)) (localState G cfg ρ t v).pShift 0) =
        isMarked G cfg ρ (t + 1) v := by
      apply Bool.eq_iff_iff.mpr; rw [isMarked_eq_true_iff, Nat.add_sub_cancel]
      simp [belowDyadic_eq_true_iff]
    have hany :
        (((localState G cfg ρ t v).relNbrs (t + 1)).toList.map (fun w =>
          ((oracle t le_rfl w).bind fun res => (queryRandSafe cfg w (t + 1)).bind fun valW =>
            LCAQueryTree.step (cfg.precBits + 3)
              (LCAQueryTree.ret (!res.1.dead && belowDyadic cfg valW res.1.pShift 0))).eval
            O.lookup ρ)).any id =
        decide (∃ w ∈ (localState G cfg ρ t v).relNbrs (t + 1),
          isMarked G cfg ρ (t + 1) w = true) := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, List.mem_map, id_eq, LCAQueryTree.eval_bind, eval_queryRandSafe,
        LCAQueryTree.eval_step, LCAQueryTree.eval_ret, decide_eq_true_eq]
      constructor
      · rintro ⟨_, ⟨w, hw, hEq⟩, hb⟩
        rw [horacle t le_rfl w] at hEq; subst hEq
        refine ⟨w, Finset.mem_toList.mp hw, ?_⟩
        rw [isMarked_eq_true_iff, Nat.add_sub_cancel]; simpa [belowDyadic_eq_true_iff] using hb
      · rintro ⟨w, hw, hmk⟩
        rw [isMarked_eq_true_iff, Nat.add_sub_cancel] at hmk
        refine ⟨true, ⟨w, Finset.mem_toList.mpr hw, ?_⟩, rfl⟩
        rw [horacle t le_rfl w]; simp [hmk.1, belowDyadic_eq_true_iff, hmk.2]
    rw [List.map_map, hmkSelf]
    exact congrArg (fun b => (!d1 && isMarked G cfg ρ (t + 1) v && !b,
      if b = true then (localState G cfg ρ t v).pShift + 1
      else max ((localState G cfg ρ t v).pShift - 1) 1)) hany

theorem totalQueries_simStep4_le (adj : V → Fin cfg.maxDeg → Option V) (ρ : RandTape V cfg)
    (t : ℕ) (oracle : (r : ℕ) → r ≤ t → V →
      LCAQueryTree V cfg.maxDeg cfg.rounds cfg.precBits (NodeState V × ℕ))
    (stPrev : NodeState V) (v : V) (d1 : Bool) (f : ℕ → ℕ)
    (hf : ∀ r (hr : r ≤ t) u, (oracle r hr u).totalQueries adj ρ + 1 ≤ f r) :
    (simStep4 cfg t oracle stPrev v d1).totalQueries adj ρ ≤
      if stPrev.sleeping (t + 1) then 0 else 1 + (stPrev.relNbrs (t + 1)).card * f t := by
  unfold simStep4
  cases hslp : stPrev.sleeping (t + 1) with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, LCAQueryTree.totalQueries_bind,
      LCAQueryTree.totalQueries_sequence, LCAQueryTree.totalQueries_step,
      LCAQueryTree.totalQueries_ret, add_zero, List.map_map, Function.comp_def]
    refine Nat.add_le_add (totalQueries_queryRandSafe_le cfg adj ρ v (t + 1)) ?_
    exact (List.sum_le_sum (g := fun _ => f t) fun w _ => by
      have := totalQueries_queryRandSafe_le cfg adj ρ w (t + 1)
      have := hf t le_rfl w; omega).trans_eq (by simp [Finset.length_toList])

theorem totalSteps_simStep4_le (adj : V → Fin cfg.maxDeg → Option V) (ρ : RandTape V cfg)
    (t : ℕ) (oracle : (r : ℕ) → r ≤ t → V →
      LCAQueryTree V cfg.maxDeg cfg.rounds cfg.precBits (NodeState V × ℕ))
    (stPrev : NodeState V) (v : V) (d1 : Bool) (f : ℕ → ℕ)
    (hf : ∀ r (hr : r ≤ t) u, (oracle r hr u).totalSteps adj ρ + (cfg.precBits + 4) ≤ f r) :
    (simStep4 cfg t oracle stPrev v d1).totalSteps adj ρ ≤
      if stPrev.sleeping (t + 1) then 1
      else cfg.precBits + 4 + (stPrev.relNbrs (t + 1)).card * f t := by
  unfold simStep4
  cases hslp : stPrev.sleeping (t + 1) with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, LCAQueryTree.totalSteps_bind,
      LCAQueryTree.totalSteps_sequence, LCAQueryTree.totalSteps_step,
      LCAQueryTree.totalSteps_ret, add_zero, List.map_map, Function.comp_def]
    have hq := totalSteps_queryRandSafe_le cfg adj ρ v (t + 1)
    have hsum : ((stPrev.relNbrs (t + 1)).toList.map fun w =>
          (oracle t le_rfl w).totalSteps adj ρ +
            ((queryRandSafe cfg w (t + 1)).totalSteps adj ρ + (cfg.precBits + 3))).sum ≤
        (stPrev.relNbrs (t + 1)).card * f t :=
      (List.sum_le_sum (g := fun _ => f t) fun w _ => by
        have := totalSteps_queryRandSafe_le cfg adj ρ w (t + 1)
        have := hf t le_rfl w; omega).trans_eq (by simp [Finset.length_toList])
    omega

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
  rw [simRound.eq_1 (cfg := cfg)]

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
@[expose] def lcaBranchBase (cfg : LocalConfig) : ℕ :=
  2 ^ 52 + 4 * cfg.threshK + 8

theorem lcaBranchBase_eq (cfg : LocalConfig) :
    lcaBranchBase cfg = 2 ^ 52 + 4 * cfg.threshK + 8 := by rfl

private theorem sum_pow_mul_pow_le {a C : ℕ} (h : 2 * a ≤ C) (t : ℕ) :
    ∑ r ∈ Finset.Icc 1 t, a ^ (t - r) * C ^ r ≤ 2 * C ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hIcc : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hhead : a ^ (t + 1 - (t + 1)) * C ^ (t + 1) = C ^ (t + 1) := by simp
    have htail : ∑ r ∈ Finset.Icc 1 t, a ^ (t + 1 - r) * C ^ r =
        a * ∑ r ∈ Finset.Icc 1 t, a ^ (t - r) * C ^ r := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r hr => ?_
      have hsub : t + 1 - r = (t - r) + 1 := by have := (Finset.mem_Icc.mp hr).2; omega
      rw [hsub, pow_succ']; ring
    have h2 : a * ∑ r ∈ Finset.Icc 1 t, a ^ (t - r) * C ^ r ≤ C ^ (t + 1) := by
      calc a * ∑ r ∈ Finset.Icc 1 t, a ^ (t - r) * C ^ r
          ≤ a * (2 * C ^ t) := Nat.mul_le_mul_left a ih
        _ = (2 * a) * C ^ t := by ring
        _ ≤ C * C ^ t := Nat.mul_le_mul_right _ h
        _ = C ^ (t + 1) := by rw [pow_succ']
    rw [hhead, htail]; omega

private theorem nat_le_two_pow_pred (j : ℕ) (hj : 1 ≤ j) : j ≤ 2 ^ (j - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ]; have := Nat.one_le_pow k 2 (by decide); omega

omit [DecidableEq V] in
private theorem step12_weighted_sum_le [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (cfg : LocalConfig) (ρ : RandTape V cfg) {t : ℕ} (ht : t + 1 ≤ cfg.rounds) (v : V) (M : ℕ) :
    (if (localState G cfg ρ t v).sleeping (t + 1) then 0
      else ∑ r ∈ Finset.Icc 1 t,
        ((localState G cfg ρ t v).relNbrs r).card * (M * lcaBranchBase cfg ^ r)) +
    ∑ r ∈ Finset.Icc 1 t,
      (∑ t'' ∈ (Finset.Icc (t + 1) cfg.rounds).filter (fun t'' =>
          r ∈ step2Range (t + 1) t'' ∧ (localState G cfg ρ t v).stopped t'' = false),
        ((localState G cfg ρ t v).relNbrs t'').card) * (M * lcaBranchBase cfg ^ r) ≤
    2 * (2 ^ 50 + cfg.threshK) * (M * lcaBranchBase cfg ^ t) := by
  set C := lcaBranchBase cfg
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
          else ∑ r ∈ Finset.Icc 1 t, ((localState G cfg ρ t v).relNbrs r).card * (M * C ^ r)) =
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
          (2 ^ (25 * (t + 1 - r + 1)) + cfg.threshK * (t + 1 - r)) * (M * C ^ r) :=
        Finset.sum_le_sum fun r hr => Nat.mul_le_mul_right _ (claim_2_2_messages_read G cfg ρ
          (Finset.mem_Icc.mp hr).1 (Nat.lt_succ_of_le (Finset.mem_Icc.mp hr).2) ht v)
    _ ≤ ∑ r ∈ Finset.Icc 1 t, ((2 ^ 50 + cfg.threshK) * M) * ((2 ^ 25) ^ (t - r) * C ^ r) := by
        refine Finset.sum_le_sum fun r hr => ?_
        rw [Finset.mem_Icc] at hr
        have hpow : 2 ^ (25 * (t + 1 - r + 1)) = 2 ^ 50 * (2 ^ 25) ^ (t - r) := by
          rw [← pow_mul, ← pow_add]; congr 1; omega
        have hpred : t + 1 - r ≤ (2 ^ 25) ^ (t - r) :=
          (nat_le_two_pow_pred (t + 1 - r) (by omega)).trans
            (by rw [show t + 1 - r - 1 = t - r by omega]; exact Nat.pow_le_pow_left (by decide) _)
        have hK : cfg.threshK * (t + 1 - r) ≤ cfg.threshK * (2 ^ 25) ^ (t - r) :=
          Nat.mul_le_mul_left _ hpred
        have hsum_le : 2 ^ (25 * (t + 1 - r + 1)) + cfg.threshK * (t + 1 - r) ≤
            (2 ^ 50 + cfg.threshK) * (2 ^ 25) ^ (t - r) := by
          rw [hpow, add_mul]; exact Nat.add_le_add_left hK _
        exact (Nat.mul_le_mul_right _ hsum_le).trans_eq (by ring)
    _ = ((2 ^ 50 + cfg.threshK) * M) * ∑ r ∈ Finset.Icc 1 t, (2 ^ 25) ^ (t - r) * C ^ r := by
        rw [Finset.mul_sum]
    _ ≤ ((2 ^ 50 + cfg.threshK) * M) * (2 * C ^ t) :=
        Nat.mul_le_mul_left _ (sum_pow_mul_pow_le (by dsimp [C]; rw [lcaBranchBase_eq]; omega) t)
    _ = 2 * (2 ^ 50 + cfg.threshK) * (M * C ^ t) := by ring

omit [DecidableEq V] in
private theorem card_relNbrs_step4_le [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (cfg : LocalConfig) (ρ : RandTape V cfg) {t : ℕ} (ht : t + 1 ≤ cfg.rounds) (v : V)
    (hslp : ¬ (localState G cfg ρ t v).sleeping (t + 1) = true) :
    ((localState G cfg ρ t v).relNbrs (t + 1)).card ≤ 2 ^ 15 + cfg.threshK :=
  card_relNbrs_self_le G cfg ρ (by omega) ht v (by simpa using Bool.eq_false_iff.mpr hslp)

/-- Deterministic query bound for `simRound cfg t v` (`main.tex:380-403`):
for every `t ≤ cfg.rounds`, `totalQueries + 1 ≤ (Δ + 1) * (T + 1) * (lcaBranchBase cfg) ^ t`. -/
theorem totalQueries_simRound_le [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (cfg : LocalConfig) (hΔ : ∀ v, G.degree v ≤ cfg.maxDeg)
    (O : AdjListOracle G cfg.maxDeg) (ρ : RandTape V cfg) {t : ℕ} (ht : t ≤ cfg.rounds) (v : V) :
    (simRound cfg t v).totalQueries O.lookup ρ + 1 ≤
      (cfg.maxDeg + 1) * (cfg.rounds + 1) * lcaBranchBase cfg ^ t := by
  set M := (cfg.maxDeg + 1) * (cfg.rounds + 1)
  set C := lcaBranchBase cfg
  have hMpos : 1 ≤ M := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hCpos : 1 ≤ C := by dsimp [C]; rw [lcaBranchBase_eq]; omega
  induction t using Nat.strongRecOn generalizing v with
  | ind t ih =>
    cases t with
    | zero =>
      rw [simRound_zero, LCAQueryTree.totalQueries_bind, LCAQueryTree.totalQueries_ret, add_zero,
        pow_zero, mul_one]
      have h0 := totalQueries_simInit_le cfg hΔ O ρ v
      have hM : cfg.maxDeg * (cfg.rounds + 1) + 1 ≤ M := by dsimp [M]; nlinarith
      omega
    | succ t =>
      rw [simRound_succ]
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
        (localState G cfg ρ t v) v ((simStep1 cfg t (fun r _ u => simRound cfg r u)
          (localState G cfg ρ t v)).eval O.lookup ρ) (fun r => M * C ^ r) hf
      have hStep4 : (if (localState G cfg ρ t v).sleeping (t + 1) then 0
            else 1 + ((localState G cfg ρ t v).relNbrs (t + 1)).card * (M * C ^ t)) ≤
          1 + (2 ^ 15 + cfg.threshK) * (M * C ^ t) := by
        split_ifs with hslp
        · exact Nat.zero_le _
        · exact Nat.add_le_add_left
            (Nat.mul_le_mul_right _ (card_relNbrs_step4_le cfg ρ ht v hslp)) 1
      have hStep12 := step12_weighted_sum_le (G := G) cfg ρ ht v M
      have hMCt : 1 ≤ M * C ^ t := Nat.mul_pos hMpos (Nat.one_le_pow t C hCpos)
      have hcoeff : 1 + 2 * (2 ^ 50 + cfg.threshK) + (2 ^ 15 + cfg.threshK) + 2 ≤ C := by
        dsimp [C]; rw [lcaBranchBase_eq]; omega
      calc _ ≤ (1 + 2 * (2 ^ 50 + cfg.threshK) + (2 ^ 15 + cfg.threshK) + 2) * (M * C ^ t) := by
            nlinarith
        _ ≤ C * (M * C ^ t) := Nat.mul_le_mul_right _ hcoeff
        _ = M * C ^ (t + 1) := by rw [pow_succ']; ring

/-- Deterministic total computation-step bound for `simRound cfg t v`: for every `t ≤ cfg.rounds`,
`totalSteps + (precBits + 10) ≤ (Δ + 1) * (T + 1) * (precBits + T + 12) * lcaBranchBase cfg ^ t`.
-/
theorem totalSteps_simRound_le [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (cfg : LocalConfig) (hΔ : ∀ v, G.degree v ≤ cfg.maxDeg)
    (O : AdjListOracle G cfg.maxDeg) (ρ : RandTape V cfg) {t : ℕ} (ht : t ≤ cfg.rounds) (v : V) :
    (simRound cfg t v).totalSteps O.lookup ρ + (cfg.precBits + 10) ≤
      (cfg.maxDeg + 1) * (cfg.rounds + 1) * (cfg.precBits + cfg.rounds + 12) *
        lcaBranchBase cfg ^ t := by
  set S := cfg.precBits + cfg.rounds + 12
  set M := (cfg.maxDeg + 1) * (cfg.rounds + 1) * S
  set C := lcaBranchBase cfg
  have hMpos : 1 ≤ M :=
    Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (by dsimp [S]; omega)
  have hCpos : 1 ≤ C := by dsimp [C]; rw [lcaBranchBase_eq]; omega
  induction t using Nat.strongRecOn generalizing v with
  | ind t ih =>
    cases t with
    | zero =>
      rw [simRound_zero, LCAQueryTree.totalSteps_bind, LCAQueryTree.totalSteps_ret, add_zero,
        pow_zero, mul_one]
      have h0 := totalSteps_simInit_le cfg hΔ O ρ v
      have hS1 : cfg.precBits + 4 ≤ S := by dsimp [S]; omega
      have h12Δ : 12 * cfg.maxDeg ≤ cfg.maxDeg * S :=
        (mul_comm 12 cfg.maxDeg).le.trans (Nat.mul_le_mul_left _ (by dsimp [S]; omega))
      have hM : cfg.maxDeg * cfg.rounds * S + 12 * cfg.maxDeg + (cfg.rounds + 1) * S ≤ M := by
        dsimp [M]; nlinarith
      have hmul : cfg.rounds * (cfg.maxDeg * (cfg.precBits + 4)) ≤ cfg.maxDeg * cfg.rounds * S :=
        (by ring : cfg.rounds * (cfg.maxDeg * (cfg.precBits + 4)) =
          cfg.maxDeg * cfg.rounds * (cfg.precBits + 4)).le.trans (Nat.mul_le_mul_left _ hS1)
      have hsq : (cfg.rounds + 1) ^ 2 + cfg.rounds + cfg.precBits + 11 ≤ (cfg.rounds + 1) * S := by
        dsimp [S]; nlinarith
      nlinarith
    | succ t =>
      rw [simRound_succ]
      have hf : ∀ r (hr : r ≤ t) u,
          (simRound cfg r u).totalSteps O.lookup ρ + (cfg.precBits + 10) ≤ M * C ^ r :=
        fun r hr u => ih r (Nat.lt_succ_of_le hr) (by omega) u
      simp only [LCAQueryTree.totalSteps_bind, LCAQueryTree.totalSteps_ret, add_zero,
        eval_simRound cfg O ρ t v]
      have hprev : (simRound cfg t v).totalSteps O.lookup ρ ≤ M * C ^ t := by
        have := hf t le_rfl v; omega
      have h1 := totalSteps_simStep1_le cfg O.lookup ρ t (fun r _ u => simRound cfg r u)
        (localState G cfg ρ t v) (fun r => M * C ^ r) (fun r hr u => by have := hf r hr u; omega)
      have h2 := totalSteps_simStep2_le cfg O.lookup ρ t (fun r _ u => simRound cfg r u)
        (localState G cfg ρ t v) (fun r => M * C ^ r) (fun r hr u => by have := hf r hr u; omega)
      have h4 := totalSteps_simStep4_le cfg O.lookup ρ t (fun r _ u => simRound cfg r u)
        (localState G cfg ρ t v) v ((simStep1 cfg t (fun r _ u => simRound cfg r u)
          (localState G cfg ρ t v)).eval O.lookup ρ) (fun r => M * C ^ r)
        (fun r hr u => by have := hf r hr u; omega)
      have hStep4 : (if (localState G cfg ρ t v).sleeping (t + 1) then 1
            else cfg.precBits + 4 + ((localState G cfg ρ t v).relNbrs (t + 1)).card * (M * C ^ t)) ≤
          cfg.precBits + 4 + (2 ^ 15 + cfg.threshK) * (M * C ^ t) := by
        split_ifs with hslp
        · omega
        · exact Nat.add_le_add_left
            (Nat.mul_le_mul_right _ (card_relNbrs_step4_le cfg ρ ht v hslp)) _
      have hStep1' : (if (localState G cfg ρ t v).sleeping (t + 1) then 1
            else 2 * t + 1 + ∑ r ∈ Finset.Icc 1 t,
              ((localState G cfg ρ t v).relNbrs r).card * (M * C ^ r)) ≤
          2 * cfg.rounds + 1 + (if (localState G cfg ρ t v).sleeping (t + 1) then 0
            else ∑ r ∈ Finset.Icc 1 t,
              ((localState G cfg ρ t v).relNbrs r).card * (M * C ^ r)) := by
        split_ifs <;> omega
      have hStep12 := step12_weighted_sum_le (G := G) cfg ρ ht v M
      have hCt : 1 ≤ C ^ t := Nat.one_le_pow t C hCpos
      have hT_le_M : (cfg.rounds + 1) ^ 2 ≤ M * C ^ t :=
        ((Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.succ_pos _))
          (show cfg.rounds + 1 ≤ S by dsimp [S]; omega)).trans_eq'
            (by dsimp [M]; ring)).trans (Nat.le_mul_of_pos_right M hCt)
      have hrest_le_2M :
          2 * cfg.rounds + 1 + (cfg.precBits + 4) + (cfg.precBits + 10) ≤ 2 * (M * C ^ t) := by
        have hS : 2 * cfg.rounds + 1 + (cfg.precBits + 4) + (cfg.precBits + 10) ≤ 2 * S := by
          dsimp [S]; omega
        have hSM : S ≤ M := by
          dsimp [M]; exact Nat.le_mul_of_pos_left S (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
        nlinarith [Nat.le_mul_of_pos_right M hCt]
      have hcoeff : 1 + 2 * (2 ^ 50 + cfg.threshK) + (2 ^ 15 + cfg.threshK) + 3 ≤ C := by
        dsimp [C]; rw [lcaBranchBase_eq]; omega
      calc _ ≤ (1 + 2 * (2 ^ 50 + cfg.threshK) + (2 ^ 15 + cfg.threshK) + 3) * (M * C ^ t) := by
            linarith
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
  unfold joinedBeforeEnd; rw [mem_localIndepSet]
  simp only [decide_eq_true_eq, Finset.filter_nonempty_iff]
  refine exists_congr fun r => and_congr_right fun hr => ?_
  rw [joinedInRound_eq, joinedAt_eq_of_le G cfg ρ (Finset.mem_Icc.mp hr).2 v]

/-- **Near-MIS LCA (`lem:LCA`, `main.tex:354-356`)**: adaptive query tree that determines whether
vertex `v` belongs to `I` (`inI`), `Γ(I)` (`inGammaI`), or `V \ (I ∪ Γ(I))` (`uncovered`). -/
noncomputable def nearMISLCA (cfg : LocalConfig) (v : V) :
    LCAQueryTree V cfg.maxDeg cfg.rounds cfg.precBits LCAQueryTree.NearMISStatus :=
  (simRound cfg cfg.rounds v).bind fun (stV, _) =>
    LCAQueryTree.step (cfg.rounds + 1) (if joinedBeforeEnd cfg stV then
      LCAQueryTree.ret LCAQueryTree.NearMISStatus.inI
    else
      (LCAQueryTree.queryAllAdj v).bind fun nbrList =>
        (LCAQueryTree.sequence (nbrList.toFinset.toList.map fun u =>
          (simRound cfg cfg.rounds u).bind fun (stU, _) =>
            LCAQueryTree.step (cfg.rounds + 1) (LCAQueryTree.ret (joinedBeforeEnd cfg stU)))).bind
          fun flags =>
            LCAQueryTree.step (flags.length + 1) (if flags.any id then
              LCAQueryTree.ret LCAQueryTree.NearMISStatus.inGammaI
            else
              LCAQueryTree.ret LCAQueryTree.NearMISStatus.uncovered))

/-- Exact output specification of `nearMISLCA`. -/
theorem eval_nearMISLCA_inI_iff [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (cfg : LocalConfig) (O : AdjListOracle G cfg.maxDeg) (ρ : RandTape V cfg) (v : V) :
    (nearMISLCA cfg v).eval O.lookup ρ = LCAQueryTree.NearMISStatus.inI ↔
      v ∈ localIndepSet G cfg ρ := by
  unfold nearMISLCA
  rw [LCAQueryTree.eval_bind, eval_simRound cfg O ρ cfg.rounds v, LCAQueryTree.eval_step]
  dsimp only
  cases hI : joinedBeforeEnd cfg (localState G cfg ρ cfg.rounds v) with
  | true => simp [(joinedBeforeEnd_localState_iff cfg ρ v).mp hI]
  | false =>
    have hnotI : v ∉ localIndepSet G cfg ρ := fun hv => by
      have := (joinedBeforeEnd_localState_iff cfg ρ v).mpr hv; rw [hI] at this; cases this
    simp only [Bool.false_eq_true, ↓reduceIte, LCAQueryTree.eval_bind, LCAQueryTree.eval_sequence,
      LCAQueryTree.eval_step, hnotI, iff_false]
    split_ifs <;> simp

theorem eval_nearMISLCA_inGammaI_iff [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (cfg : LocalConfig) (O : AdjListOracle G cfg.maxDeg) (ρ : RandTape V cfg) (v : V) :
    (nearMISLCA cfg v).eval O.lookup ρ = LCAQueryTree.NearMISStatus.inGammaI ↔
      v ∉ localIndepSet G cfg ρ ∧ v ∈ graphNbrhd G (localIndepSet G cfg ρ) := by
  unfold nearMISLCA
  rw [LCAQueryTree.eval_bind, eval_simRound, LCAQueryTree.eval_step]; dsimp only
  cases hI : joinedBeforeEnd cfg (localState G cfg ρ cfg.rounds v) with
  | true => simp [(joinedBeforeEnd_localState_iff cfg ρ v).mp hI]
  | false =>
    have hnotI : v ∉ localIndepSet G cfg ρ := fun hv => by
      have := (joinedBeforeEnd_localState_iff cfg ρ v).mpr hv; rw [hI] at this; cases this
    simp only [Bool.false_eq_true, ↓reduceIte, LCAQueryTree.eval_bind, LCAQueryTree.eval_sequence,
      LCAQueryTree.eval_step, eval_queryAllAdj_toFinset, hnotI, not_false_eq_true, true_and]
    have hany :
        (((G.neighborFinset v).toList.map fun u =>
          ((simRound cfg cfg.rounds u).bind fun x => LCAQueryTree.step (cfg.rounds + 1)
            (LCAQueryTree.ret (joinedBeforeEnd cfg x.1))).eval O.lookup ρ).any id) = true ↔
        v ∈ graphNbrhd G (localIndepSet G cfg ρ) := by
      rw [mem_graphNbrhd]
      simp only [List.any_eq_true, List.mem_map, id_eq, LCAQueryTree.eval_bind, eval_simRound,
        LCAQueryTree.eval_step, LCAQueryTree.eval_ret]
      refine ⟨fun ⟨_, ⟨u, hu, rfl⟩, hb⟩ => ⟨u, (joinedBeforeEnd_localState_iff cfg ρ u).mp hb,
        (G.mem_neighborFinset v u).mp (Finset.mem_toList.mp hu)⟩,
        fun ⟨u, huI, hadj⟩ => ⟨true, ⟨u, Finset.mem_toList.mpr ((G.mem_neighborFinset v u).mpr
          hadj), (joinedBeforeEnd_localState_iff cfg ρ u).mpr huI⟩, rfl⟩⟩
    rw [List.map_map]; dsimp only [Function.comp_def]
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
  | inI => simp [(eval_nearMISLCA_inI_iff cfg O ρ v).mp h]
  | inGammaI => simp [(eval_nearMISLCA_inGammaI_iff cfg O ρ v).mp h |>.2]
  | uncovered =>
    have hnotI : v ∉ localIndepSet G cfg ρ := fun hv => by
      have := (eval_nearMISLCA_inI_iff cfg O ρ v).mpr hv; rw [h] at this; cases this
    have hnotG : v ∉ graphNbrhd G (localIndepSet G cfg ρ) := fun hv => by
      have := (eval_nearMISLCA_inGammaI_iff cfg O ρ v).mpr ⟨hnotI, hv⟩; rw [h] at this; cases this
    simp [hnotI, hnotG]

/-- Deterministic query complexity bound for `nearMISLCA`. -/
@[expose] def nearMISQueryBound (cfg : LocalConfig) : ℕ :=
  (cfg.maxDeg + 2) * (cfg.maxDeg + 1) * (cfg.rounds + 1) * lcaBranchBase cfg ^ cfg.rounds

theorem nearMISQueryBound_eq (cfg : LocalConfig) :
    nearMISQueryBound cfg =
      (cfg.maxDeg + 2) * (cfg.maxDeg + 1) * (cfg.rounds + 1) * lcaBranchBase cfg ^ cfg.rounds := rfl

/-- Deterministic total computation-step bound for `nearMISLCA`. -/
@[expose] def nearMISStepBound (cfg : LocalConfig) : ℕ :=
  (cfg.maxDeg + 2) * (cfg.maxDeg + 1) * (cfg.rounds + 1) *
    (cfg.precBits + cfg.rounds + 12) * lcaBranchBase cfg ^ cfg.rounds

theorem nearMISStepBound_eq (cfg : LocalConfig) :
    nearMISStepBound cfg =
      (cfg.maxDeg + 2) * (cfg.maxDeg + 1) * (cfg.rounds + 1) *
        (cfg.precBits + cfg.rounds + 12) * lcaBranchBase cfg ^ cfg.rounds := rfl

theorem nearMISQueryBound_le_nearMISStepBound (cfg : LocalConfig) :
    nearMISQueryBound cfg ≤ nearMISStepBound cfg := by
  unfold nearMISQueryBound nearMISStepBound
  exact Nat.mul_le_mul_right (lcaBranchBase cfg ^ cfg.rounds)
    (Nat.le_mul_of_pos_right _ (by omega))

theorem totalQueries_nearMISLCA_le [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (cfg : LocalConfig) (hΔ : ∀ v, G.degree v ≤ cfg.maxDeg)
    (O : AdjListOracle G cfg.maxDeg) (ρ : RandTape V cfg) (v : V) :
    (nearMISLCA cfg v).totalQueries O.lookup ρ ≤ nearMISQueryBound cfg := by
  set B := (cfg.maxDeg + 1) * (cfg.rounds + 1) * lcaBranchBase cfg ^ cfg.rounds
  have hC : 1 ≤ lcaBranchBase cfg := by rw [lcaBranchBase_eq]; omega
  have h1C : 1 ≤ (cfg.rounds + 1) * lcaBranchBase cfg ^ cfg.rounds :=
    Nat.mul_pos (by omega) (Nat.one_le_pow cfg.rounds _ hC)
  have h1B : B ≤ (cfg.maxDeg + 2) * B :=
    (one_mul B).symm.trans_le (Nat.mul_le_mul_right B (by omega))
  have hΔleB : cfg.maxDeg ≤ B :=
    ((Nat.le_succ cfg.maxDeg).trans ((mul_one _).symm.trans_le
      (Nat.mul_le_mul_left (cfg.maxDeg + 1) h1C))).trans_eq (by dsimp [B]; ring)
  unfold nearMISLCA nearMISQueryBound
  rw [LCAQueryTree.totalQueries_bind, eval_simRound, LCAQueryTree.totalQueries_step]; dsimp only
  have hv := Nat.le_of_succ_le (totalQueries_simRound_le cfg hΔ O ρ le_rfl v)
  cases hI : joinedBeforeEnd cfg (localState G cfg ρ cfg.rounds v) with
  | true =>
    simp only [↓reduceIte, LCAQueryTree.totalQueries_ret, add_zero]
    exact (hv.trans h1B).trans_eq (by dsimp [B]; ring)
  | false =>
    have hqadj : (LCAQueryTree.queryAllAdj (Δ := cfg.maxDeg) (T := cfg.rounds)
        (B := cfg.precBits) v).totalQueries O.lookup ρ = cfg.maxDeg := by
      rw [LCAQueryTree.totalQueries_eq, LCAQueryTree.graphQueries_queryAllAdj,
        LCAQueryTree.randQueries_queryAllAdj, add_zero]
    simp only [Bool.false_eq_true, ↓reduceIte, LCAQueryTree.totalQueries_bind,
      LCAQueryTree.totalQueries_sequence, LCAQueryTree.totalQueries_step,
      eval_queryAllAdj_toFinset, hqadj, List.map_map, LCAQueryTree.eval_sequence]
    have hret (c : Bool) : (if c = true then LCAQueryTree.ret (Δ := cfg.maxDeg) (T := cfg.rounds)
        (B := cfg.precBits) LCAQueryTree.NearMISStatus.inGammaI
        else LCAQueryTree.ret .uncovered).totalQueries O.lookup ρ = 0 := by cases c <;> simp
    dsimp only [Function.comp_def]; rw [hret, add_zero]
    have hsum : ((G.neighborFinset v).toList.map fun u =>
          ((simRound cfg cfg.rounds u).bind fun x => LCAQueryTree.step (cfg.rounds + 1)
            (LCAQueryTree.ret (joinedBeforeEnd cfg x.1))).totalQueries O.lookup ρ).sum ≤
        cfg.maxDeg * B :=
      (List.sum_le_sum (g := fun _ => B) fun u _ => by
        rw [LCAQueryTree.totalQueries_bind, LCAQueryTree.totalQueries_step,
          LCAQueryTree.totalQueries_ret, add_zero]
        exact Nat.le_of_succ_le (totalQueries_simRound_le cfg hΔ O ρ le_rfl u)).trans
        (by simpa [Finset.length_toList, G.card_neighborFinset_eq_degree] using
          Nat.mul_le_mul_right B (hΔ v))
    exact (by omega : _ ≤ B + (B + cfg.maxDeg * B)).trans_eq (by dsimp [B]; ring)

theorem totalSteps_nearMISLCA_le [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (cfg : LocalConfig) (hΔ : ∀ v, G.degree v ≤ cfg.maxDeg)
    (O : AdjListOracle G cfg.maxDeg) (ρ : RandTape V cfg) (v : V) :
    (nearMISLCA cfg v).totalSteps O.lookup ρ ≤ nearMISStepBound cfg := by
  set B := (cfg.maxDeg + 1) * (cfg.rounds + 1) *
    (cfg.precBits + cfg.rounds + 12) * lcaBranchBase cfg ^ cfg.rounds
  have hC : 1 ≤ lcaBranchBase cfg := by rw [lcaBranchBase_eq]; omega
  have h1C : 1 ≤ (cfg.rounds + 1) * lcaBranchBase cfg ^ cfg.rounds :=
    Nat.mul_pos (by omega) (Nat.one_le_pow cfg.rounds _ hC)
  have h1B : B ≤ (cfg.maxDeg + 2) * B :=
    (one_mul B).symm.trans_le (Nat.mul_le_mul_right B (by omega))
  have hT_le_P : cfg.rounds + 1 ≤ cfg.precBits + 10 := by have := cfg.precBits_eq; omega
  have h3ΔleB : 3 * cfg.maxDeg + cfg.rounds + 2 ≤ B := by
    have hmul : (cfg.maxDeg + 1) * (cfg.precBits + cfg.rounds + 12) ≤ B :=
      ((mul_one _).symm.trans_le (Nat.mul_le_mul_left _ h1C)).trans_eq (by dsimp [B]; ring)
    nlinarith
  have hdegv : (G.neighborFinset v).card ≤ cfg.maxDeg :=
    (G.card_neighborFinset_eq_degree v).symm ▸ hΔ v
  unfold nearMISLCA nearMISStepBound
  rw [LCAQueryTree.totalSteps_bind, eval_simRound, LCAQueryTree.totalSteps_step]; dsimp only
  have hv := totalSteps_simRound_le cfg hΔ O ρ le_rfl v
  cases hI : joinedBeforeEnd cfg (localState G cfg ρ cfg.rounds v) with
  | true =>
    simp only [↓reduceIte, LCAQueryTree.totalSteps_ret, add_zero]
    exact ((by omega : (simRound cfg cfg.rounds v).totalSteps O.lookup ρ + (cfg.rounds + 1) ≤
      B).trans h1B).trans_eq (by dsimp [B]; ring)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, LCAQueryTree.totalSteps_bind,
      LCAQueryTree.totalSteps_sequence, LCAQueryTree.totalSteps_step,
      LCAQueryTree.totalSteps_queryAllAdj, LCAQueryTree.eval_sequence,
      eval_queryAllAdj_toFinset, List.length_map, List.map_map, Finset.length_toList]
    have hret (c : Bool) : (if c = true then LCAQueryTree.ret (Δ := cfg.maxDeg) (T := cfg.rounds)
        (B := cfg.precBits) LCAQueryTree.NearMISStatus.inGammaI
        else LCAQueryTree.ret .uncovered).totalSteps O.lookup ρ = 0 := by cases c <;> simp
    dsimp only [Function.comp_def]; rw [hret, add_zero]
    have hsum : ((G.neighborFinset v).toList.map fun u =>
          ((simRound cfg cfg.rounds u).bind fun x => LCAQueryTree.step (cfg.rounds + 1)
            (LCAQueryTree.ret (joinedBeforeEnd cfg x.1))).totalSteps O.lookup ρ).sum ≤
        cfg.maxDeg * B :=
      (List.sum_le_sum (g := fun _ => B) fun u _ => by
        rw [LCAQueryTree.totalSteps_bind, LCAQueryTree.totalSteps_step,
          LCAQueryTree.totalSteps_ret, add_zero]
        have hu := totalSteps_simRound_le cfg hΔ O ρ le_rfl u; omega).trans
        (by simpa [Finset.length_toList, G.card_neighborFinset_eq_degree] using
          Nat.mul_le_mul_right B (hΔ v))
    exact (by omega : _ ≤ B + (B + cfg.maxDeg * B)).trans_eq (by dsimp [B]; ring)

/-- **Lemma 2.3 (`lem:LCA`, `main.tex:354-356`)**: `nearMISLCA cfg v` deterministically computes
the `NearMISStatus` of `v` in `≤ nearMISQueryBound cfg` queries and `≤ nearMISStepBound cfg` steps
(`poly(Δ)` for `K = O(1)` and `T = O(log Δ)`). -/
theorem lemma_2_3_lca_simulation [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (cfg : LocalConfig) (hΔ : ∀ v, G.degree v ≤ cfg.maxDeg)
    (O : AdjListOracle G cfg.maxDeg) (ρ : RandTape V cfg) (v : V) :
    ((nearMISLCA cfg v).eval O.lookup ρ = LCAQueryTree.NearMISStatus.inI ↔
        v ∈ localIndepSet G cfg ρ) ∧
    ((nearMISLCA cfg v).eval O.lookup ρ = LCAQueryTree.NearMISStatus.inGammaI ↔
        v ∉ localIndepSet G cfg ρ ∧ v ∈ graphNbrhd G (localIndepSet G cfg ρ)) ∧
    ((nearMISLCA cfg v).eval O.lookup ρ = LCAQueryTree.NearMISStatus.uncovered ↔
        v ∈ uncoveredSet G cfg ρ) ∧
    (nearMISLCA cfg v).totalQueries O.lookup ρ ≤ nearMISQueryBound cfg ∧
    (nearMISLCA cfg v).totalSteps O.lookup ρ ≤ nearMISStepBound cfg :=
  ⟨eval_nearMISLCA_inI_iff cfg O ρ v, eval_nearMISLCA_inGammaI_iff cfg O ρ v,
    eval_nearMISLCA_uncovered_iff cfg O ρ v, totalQueries_nearMISLCA_le cfg hΔ O ρ v,
    totalSteps_nearMISLCA_le cfg hΔ O ρ v⟩

attribute [nolint defsWithUnderscore]
  queryRandSafe simInitForRound simInit simStep1 simRefineStep2 simStep2 simStep4 simRound
  lcaBranchBase joinedBeforeEnd nearMISLCA nearMISQueryBound nearMISStepBound

end SimRound

end Papers.arxiv_2210_01104
