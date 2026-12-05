module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Balkanski, Vasilis Gkatzelis, Xizhi
   Tan, "Strategyproof Scheduling with Predictions", arXiv:2209.04058,
   https://arxiv.org/abs/2209.04058. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_04058.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The `ScaledGreedy` Mechanism (Section 4)

Formalizes Section 4 (`sec:scaledGreedy`, `main.tex:388-608`) of Eric Balkanski, Vasilis
Gkatzelis, and Xizhi Tan, *"Strategyproof Scheduling with Predictions"* (`arXiv:2209.04058`).

## Main definitions

* `Papers.arxiv_2209_04058.ScaledGreedyState`, `scaledGreedyInit`, `scaledGreedyCandidates`,
  `scaledGreedyStepWith`, `scaledGreedyStateAt`, `scaledGreedyRun`: exact state-transition
  formalization of the `while` loop in Mechanism 2 (`mech:scaledgreedy`, `main.tex:398-421`),
  parameterized by the scalar update value so Section 5 (`ErrorTolerant.lean`) shares the same
  job-selection trace `(assigned, active)` without duplication.
* `Papers.arxiv_2209_04058.scaledGreedyAlloc`, `Papers.arxiv_2209_04058.scaledGreedyMechanism`:
  the `ScaledGreedy` allocation rule and strategyproof mechanism (`main.tex:398-421`).

## Main results

* `Papers.arxiv_2209_04058.scaledGreedy_ratio_ge_one`,
  `Papers.arxiv_2209_04058.scaledGreedy_ratio_eq_one_of_ge`: Observation 1
  (`obs:rbiggerthan1`, `main.tex:429-431`), proved at every iteration `k` of the loop.
* `Papers.arxiv_2209_04058.scaledGreedy_load_inter_le`: Lemma `lem:boundcap2`
  (`main.tex:436-439`).
* `Papers.arxiv_2209_04058.scaledGreedy_J_eq_sdiff`: Lemma `lem:jobassignment`
  (`main.tex:444-446`), `J_i = M_i \ M̂_i` when `p̂ = p`.
* `Papers.arxiv_2209_04058.scaledGreedy_load_sdiff_lt`,
  `Papers.arxiv_2209_04058.scaledGreedy_load_sdiff_le`: Lemma `lem:upperboundvalforsi`
  (`main.tex:470-472`).
* `Papers.arxiv_2209_04058.scaledGreedy_isConsistent`: Lemma `lem:consistency`
  (`main.tex:486-488`), `(2 + γ)α`-consistency for every `γ ≥ 0`.
* `Papers.arxiv_2209_04058.scaledGreedy_decreasingRatio`: Lemma `lem:decreasingratio`
  (`main.tex:499-502`).
* `Papers.arxiv_2209_04058.scaledGreedy_setAsideOpt`: Lemma `lem:setasideopt`
  (`main.tex:518-519`).
* `Papers.arxiv_2209_04058.scaledGreedy_sumMaxRatio_le`: Lemma `lem:sumscalar`
  (`main.tex:530-532`), `∑_{i : max_j r(i,j) > 1} max_j r(i,j) ≤ n / γ`.
* `Papers.arxiv_2209_04058.scaledGreedy_isRobust`: Lemma `lem:robustness`
  (`main.tex:548-550`), `(1 + 1 / γ)n`-robustness for every `γ > 0`.
* `Papers.arxiv_2209_04058.scaledGreedy_isMonotone`,
  `Papers.arxiv_2209_04058.scaledGreedy_isStrategyproof`: Lemma `lem:astrategyproof`
  (`main.tex:590-593`).
* `Papers.arxiv_2209_04058.scaledGreedy_main`: Section 4 Theorem (`main.tex:602-604`), proved
  for all `γ > 0` (strictly generalizing `γ ∈ (0, n / 2 - 1)`).
-/

public section

namespace Papers.arxiv_2209_04058

open Cslib.GameTheory.Scheduling

/-! ### State machine for the `ScaledGreedy` loop (Mechanism 2) -/

section ScaledGreedyStateDef

variable {Machine Job : Type*}

/-- Loop state of Mechanism 2 (`mech:scaledgreedy`, `main.tex:403-415`) and Mechanism 3:
`assigned j = some i` records `j ∈ J_i` (encoding disjointness of the sets `J_i` structurally),
`ratio i j` stores `r(i, j)`, and `active` stores the set `I` of machines below the `γ · MS`
threshold. -/
@[ext] structure ScaledGreedyState (Machine Job : Type*) where
  /-- `assigned j = some i` iff job `j` has been added to `J_i`. -/
  assigned : Job → Option Machine
  /-- Current scaling factors `r(i, j)`. -/
  ratio : Machine → Job → ℝ
  /-- Current active machine set `I`. -/
  active : Finset Machine

/-- The set `J_i = {j ∈ M | assigned j = some i}` of jobs assigned to machine `i` by the loop. -/
@[expose] def ScaledGreedyState.jobSet [Fintype Job] [DecidableEq Machine]
    (st : ScaledGreedyState Machine Job) (i : Machine) : Finset Job :=
  Finset.univ.filter fun j ↦ st.assigned j = some i

theorem mem_jobSet_iff [Fintype Job] [DecidableEq Machine]
    {st : ScaledGreedyState Machine Job} {i : Machine} {j : Job} :
    j ∈ st.jobSet i ↔ st.assigned j = some i := by
  simp [ScaledGreedyState.jobSet]

theorem jobSet_disjoint [Fintype Job] [DecidableEq Machine]
    (st : ScaledGreedyState Machine Job) {i₁ i₂ : Machine} (hne : i₁ ≠ i₂) :
    Disjoint (st.jobSet i₁) (st.jobSet i₂) :=
  Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
    rw [mem_jobSet_iff] at hj1 hj2
    exact hne (Option.some.inj (hj1.symm.trans hj2))

/-- Initial state before entering the `while` loop (`main.tex:403-405`):
`J_i = ∅`, `r(i, j) = max(p̂(î_j, j) / p̂(i, j), 1)`, `I = N`. -/
@[expose] noncomputable def scaledGreedyInit [Fintype Machine] (algo : AllocRule Machine Job)
    (pHat : Machine → Job → ℝ) : ScaledGreedyState Machine Job where
  assigned := fun _ ↦ none
  ratio := fun i j ↦ max (pHat (algo pHat j) j / pHat i j) 1
  active := Finset.univ

/-- Candidate set `T` (`main.tex:406,414`): pairs `(i, j)` with `j ∉ ⋃_k J_k`, `i ∈ I`,
`p̂(i, j) < p̂(î_j, j)`, and `i` minimizing `p̂(·, j)` over `I` (breaking ties by smallest machine
index). -/
noncomputable def scaledGreedyCandidates [LinearOrder Machine] [Fintype Machine] [Fintype Job]
    (algo : AllocRule Machine Job) (pHat : Machine → Job → ℝ)
    (st : ScaledGreedyState Machine Job) : Finset (Machine × Job) := by
  classical
  exact (Finset.univ ×ˢ Finset.univ).filter fun ij : Machine × Job ↦
    st.assigned ij.2 = none ∧
      ij.1 ∈ st.active ∧
      pHat ij.1 ij.2 < pHat (algo pHat ij.2) ij.2 ∧
      ∀ k ∈ st.active, pHat ij.1 ij.2 ≤ pHat k ij.2 ∧ (k < ij.1 → pHat ij.1 ij.2 < pHat k ij.2)

theorem mem_scaledGreedyCandidates_iff [LinearOrder Machine] [Fintype Machine] [Fintype Job]
    {algo : AllocRule Machine Job} {pHat : Machine → Job → ℝ}
    {st : ScaledGreedyState Machine Job} {i : Machine} {j : Job} :
    (i, j) ∈ scaledGreedyCandidates algo pHat st ↔
      st.assigned j = none ∧
        i ∈ st.active ∧
        pHat i j < pHat (algo pHat j) j ∧
        ∀ k ∈ st.active, pHat i j ≤ pHat k j ∧ (k < i → pHat i j < pHat k j) := by
  classical
  unfold scaledGreedyCandidates
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_self, true_and]

/-- If `j` is unassigned and some active machine `i ∈ st.active` has `p̂(i, j) < p̂(î_j, j)`, then
there exists an active machine `i'` with `(i', j) ∈ T` and `p̂(i', j) ≤ p̂(i, j)`. -/
theorem exists_mem_scaledGreedyCandidates [LinearOrder Machine] [Fintype Machine] [Fintype Job]
    {algo : AllocRule Machine Job} {pHat : Machine → Job → ℝ}
    {st : ScaledGreedyState Machine Job} {i : Machine} {j : Job}
    (hun : st.assigned j = none) (hi : i ∈ st.active)
    (hlt : pHat i j < pHat (algo pHat j) j) :
    ∃ i' : Machine, (i', j) ∈ scaledGreedyCandidates algo pHat st ∧ pHat i' j ≤ pHat i j := by
  classical
  have hne : st.active.Nonempty := ⟨i, hi⟩
  let minVal : ℝ := st.active.inf' hne fun k ↦ pHat k j
  let M : Finset Machine := st.active.filter fun k ↦ pHat k j = minVal
  have hM : M.Nonempty := by
    obtain ⟨k, hk, hmin⟩ := Finset.exists_mem_eq_inf' hne fun k ↦ pHat k j
    exact ⟨k, Finset.mem_filter.mpr ⟨hk, hmin.symm⟩⟩
  let i' : Machine := M.min' hM
  have hi'M : i' ∈ M := Finset.min'_mem M hM
  have hi'act : i' ∈ st.active := (Finset.mem_filter.mp hi'M).1
  have hi'val : pHat i' j = minVal := (Finset.mem_filter.mp hi'M).2
  have hle_i : pHat i' j ≤ pHat i j := by
    rw [hi'val]
    exact Finset.inf'_le (fun k ↦ pHat k j) hi
  refine ⟨i', (mem_scaledGreedyCandidates_iff).mpr ⟨hun, hi'act, hle_i.trans_lt hlt, ?_⟩, hle_i⟩
  intro k hk
  have hle_k : pHat i' j ≤ pHat k j := by
    rw [hi'val]
    exact Finset.inf'_le (fun m ↦ pHat m j) hk
  refine ⟨hle_k, fun hklt ↦ hle_k.lt_of_ne fun heq ↦ ?_⟩
  have hkM : k ∈ M := Finset.mem_filter.mpr ⟨hk, heq.symm.trans hi'val⟩
  exact not_le.mpr hklt (Finset.min'_le M k hkM)

/-- Deterministic selection of `(i*, j*) ∈ argmax_{(i,j) ∈ T} p̂(î_j, j) / p̂(i, j)`
(`main.tex:408`). -/
noncomputable def scaledGreedyPick [LinearOrder Machine] [Fintype Machine] [Fintype Job]
    (algo : AllocRule Machine Job) (pHat : Machine → Job → ℝ)
    (st : ScaledGreedyState Machine Job)
    (hT : (scaledGreedyCandidates algo pHat st).Nonempty) : Machine × Job :=
  (Finset.exists_max_image (scaledGreedyCandidates algo pHat st)
    (fun ij : Machine × Job ↦ pHat (algo pHat ij.2) ij.2 / pHat ij.1 ij.2) hT).choose

theorem scaledGreedyPick_mem [LinearOrder Machine] [Fintype Machine] [Fintype Job]
    {algo : AllocRule Machine Job} {pHat : Machine → Job → ℝ}
    {st : ScaledGreedyState Machine Job}
    (hT : (scaledGreedyCandidates algo pHat st).Nonempty) :
    scaledGreedyPick algo pHat st hT ∈ scaledGreedyCandidates algo pHat st :=
  (Finset.exists_max_image (scaledGreedyCandidates algo pHat st)
    (fun ij : Machine × Job ↦ pHat (algo pHat ij.2) ij.2 / pHat ij.1 ij.2) hT).choose_spec.1

theorem scaledGreedyPick_spec [LinearOrder Machine] [Fintype Machine] [Fintype Job]
    {algo : AllocRule Machine Job} {pHat : Machine → Job → ℝ}
    {st : ScaledGreedyState Machine Job}
    (hT : (scaledGreedyCandidates algo pHat st).Nonempty) :
    st.assigned (scaledGreedyPick algo pHat st hT).2 = none ∧
      (scaledGreedyPick algo pHat st hT).1 ∈ st.active ∧
      pHat (scaledGreedyPick algo pHat st hT).1 (scaledGreedyPick algo pHat st hT).2 <
        pHat (algo pHat (scaledGreedyPick algo pHat st hT).2)
          (scaledGreedyPick algo pHat st hT).2 ∧
      ∀ k ∈ st.active,
        pHat (scaledGreedyPick algo pHat st hT).1 (scaledGreedyPick algo pHat st hT).2 ≤
          pHat k (scaledGreedyPick algo pHat st hT).2 ∧
        (k < (scaledGreedyPick algo pHat st hT).1 →
          pHat (scaledGreedyPick algo pHat st hT).1 (scaledGreedyPick algo pHat st hT).2 <
            pHat k (scaledGreedyPick algo pHat st hT).2) :=
  mem_scaledGreedyCandidates_iff.mp (scaledGreedyPick_mem hT)

theorem scaledGreedyPick_max [LinearOrder Machine] [Fintype Machine] [Fintype Job]
    {algo : AllocRule Machine Job} {pHat : Machine → Job → ℝ}
    {st : ScaledGreedyState Machine Job}
    (hT : (scaledGreedyCandidates algo pHat st).Nonempty)
    {i : Machine} {j : Job} (hij : (i, j) ∈ scaledGreedyCandidates algo pHat st) :
    pHat (algo pHat j) j / pHat i j ≤
      pHat (algo pHat (scaledGreedyPick algo pHat st hT).2) (scaledGreedyPick algo pHat st hT).2 /
        pHat (scaledGreedyPick algo pHat st hT).1 (scaledGreedyPick algo pHat st hT).2 :=
  (Finset.exists_max_image (scaledGreedyCandidates algo pHat st)
    (fun ij : Machine × Job ↦ pHat (algo pHat ij.2) ij.2 / pHat ij.1 ij.2) hT).choose_spec.2
    (i, j) hij

/-- Next state produced by applying one loop update for a picked pair `(i*, j*)`. -/
@[expose] noncomputable def scaledGreedyUpdate [LinearOrder Machine] [Fintype Machine]
    [Nonempty Machine] [Fintype Job] (algo : AllocRule Machine Job) (pHat : Machine → Job → ℝ)
    (γ : ℝ) (updateVal : Machine → Machine → ℝ) (st : ScaledGreedyState Machine Job)
    (iStar : Machine) (jStar : Job) : ScaledGreedyState Machine Job := by
  classical
  exact
    let assigned' := Function.update st.assigned jStar (some iStar)
    { assigned := assigned'
      ratio := fun i j ↦
        if j = jStar ∧ pHat iStar jStar ≤ pHat i jStar then updateVal iStar i else st.ratio i j
      active := Finset.univ.filter fun i ↦
        (∑ j with assigned' j = some i, pHat i j) < γ * makespan pHat (algo pHat) }

theorem scaledGreedyUpdate_assigned_self [LinearOrder Machine] [Fintype Machine]
    [Nonempty Machine] [Fintype Job] (algo : AllocRule Machine Job) (pHat : Machine → Job → ℝ)
    (γ : ℝ) (u : Machine → Machine → ℝ) (st : ScaledGreedyState Machine Job)
    (iStar : Machine) (jStar : Job) :
    (scaledGreedyUpdate algo pHat γ u st iStar jStar).assigned jStar = some iStar := by
  classical
  unfold scaledGreedyUpdate
  simp

theorem scaledGreedyUpdate_assigned_ne [LinearOrder Machine] [Fintype Machine]
    [Nonempty Machine] [Fintype Job] (algo : AllocRule Machine Job) (pHat : Machine → Job → ℝ)
    (γ : ℝ) (u : Machine → Machine → ℝ) (st : ScaledGreedyState Machine Job)
    (iStar : Machine) {jStar j : Job} (hj : j ≠ jStar) :
    (scaledGreedyUpdate algo pHat γ u st iStar jStar).assigned j = st.assigned j := by
  classical
  unfold scaledGreedyUpdate
  simp [hj]

theorem scaledGreedyUpdate_ratio_pos [LinearOrder Machine] [Fintype Machine]
    [Nonempty Machine] [Fintype Job] (algo : AllocRule Machine Job) (pHat : Machine → Job → ℝ)
    (γ : ℝ) (u : Machine → Machine → ℝ) (st : ScaledGreedyState Machine Job)
    {iStar i : Machine} {jStar j : Job} (hj : j = jStar) (hle : pHat iStar jStar ≤ pHat i jStar) :
    (scaledGreedyUpdate algo pHat γ u st iStar jStar).ratio i j = u iStar i := by
  classical
  unfold scaledGreedyUpdate
  simp [hj, hle]

theorem scaledGreedyUpdate_ratio_neg [LinearOrder Machine] [Fintype Machine]
    [Nonempty Machine] [Fintype Job] (algo : AllocRule Machine Job) (pHat : Machine → Job → ℝ)
    (γ : ℝ) (u : Machine → Machine → ℝ) (st : ScaledGreedyState Machine Job)
    {iStar i : Machine} {jStar j : Job} (h : ¬ (j = jStar ∧ pHat iStar jStar ≤ pHat i jStar)) :
    (scaledGreedyUpdate algo pHat γ u st iStar jStar).ratio i j = st.ratio i j := by
  classical
  unfold scaledGreedyUpdate
  simp [h]

theorem scaledGreedyUpdate_active_iff [LinearOrder Machine] [Fintype Machine]
    [Nonempty Machine] [Fintype Job] (algo : AllocRule Machine Job) (pHat : Machine → Job → ℝ)
    (γ : ℝ) (u : Machine → Machine → ℝ) (st : ScaledGreedyState Machine Job)
    (iStar : Machine) (jStar : Job) (i : Machine) :
    i ∈ (scaledGreedyUpdate algo pHat γ u st iStar jStar).active ↔
      (∑ j ∈ (scaledGreedyUpdate algo pHat γ u st iStar jStar).jobSet i, pHat i j) <
        γ * makespan pHat (algo pHat) := by
  classical
  have hEq : (Finset.univ.filter fun j ↦
      Function.update st.assigned jStar (some iStar) j = some i) =
      (scaledGreedyUpdate algo pHat γ u st iStar jStar).jobSet i := by
    ext j
    simp only [ScaledGreedyState.jobSet, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hj : j = jStar
    · subst hj
      rw [Function.update_self, scaledGreedyUpdate_assigned_self]
    · rw [Function.update_of_ne hj, scaledGreedyUpdate_assigned_ne algo pHat γ u st iStar hj]
  conv_lhs => unfold scaledGreedyUpdate
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hEq]

/-- One iteration of the `while` loop parameterized by `updateVal iStar i` (which is `1` in
Mechanism 2, `1 / ηBar²` in literal Mechanism 3, and `if i = iStar then 1 / ηBar² else 1` in
repaired Mechanism 3). When `T` is empty, the state is left unchanged. -/
noncomputable def scaledGreedyStepWith [LinearOrder Machine] [Fintype Machine] [Nonempty Machine]
    [Fintype Job] (algo : AllocRule Machine Job) (pHat : Machine → Job → ℝ) (γ : ℝ)
    (updateVal : Machine → Machine → ℝ) (st : ScaledGreedyState Machine Job) :
    ScaledGreedyState Machine Job := by
  classical
  exact if hT : (scaledGreedyCandidates algo pHat st).Nonempty then
    let pick := scaledGreedyPick algo pHat st hT
    scaledGreedyUpdate algo pHat γ updateVal st pick.1 pick.2
  else st

theorem scaledGreedyStepWith_pos [LinearOrder Machine] [Fintype Machine] [Nonempty Machine]
    [Fintype Job] (algo : AllocRule Machine Job) (pHat : Machine → Job → ℝ) (γ : ℝ)
    (updateVal : Machine → Machine → ℝ) (st : ScaledGreedyState Machine Job)
    (hT : (scaledGreedyCandidates algo pHat st).Nonempty) :
    scaledGreedyStepWith algo pHat γ updateVal st =
      scaledGreedyUpdate algo pHat γ updateVal st
        (scaledGreedyPick algo pHat st hT).1 (scaledGreedyPick algo pHat st hT).2 := by
  classical
  unfold scaledGreedyStepWith
  exact dite_eq_left hT

theorem scaledGreedyStepWith_neg [LinearOrder Machine] [Fintype Machine] [Nonempty Machine]
    [Fintype Job] (algo : AllocRule Machine Job) (pHat : Machine → Job → ℝ) (γ : ℝ)
    (updateVal : Machine → Machine → ℝ) (st : ScaledGreedyState Machine Job)
    (hT : ¬ (scaledGreedyCandidates algo pHat st).Nonempty) :
    scaledGreedyStepWith algo pHat γ updateVal st = st := by
  classical
  unfold scaledGreedyStepWith
  exact dite_eq_right hT

/-- State after `k` iterations of the parameterized loop. -/
noncomputable def scaledGreedyStateAtWith [LinearOrder Machine] [Fintype Machine] [Nonempty Machine]
    [Fintype Job] (algo : AllocRule Machine Job) (pHat : Machine → Job → ℝ) (γ : ℝ)
    (updateVal : Machine → Machine → ℝ) (k : ℕ) : ScaledGreedyState Machine Job :=
  (scaledGreedyStepWith algo pHat γ updateVal)^[k] (scaledGreedyInit algo pHat)

theorem scaledGreedyStateAtWith_zero [LinearOrder Machine] [Fintype Machine] [Nonempty Machine]
    [Fintype Job] (algo : AllocRule Machine Job) (pHat : Machine → Job → ℝ) (γ : ℝ)
    (updateVal : Machine → Machine → ℝ) :
    scaledGreedyStateAtWith algo pHat γ updateVal 0 = scaledGreedyInit algo pHat := by
  simp [scaledGreedyStateAtWith]

theorem scaledGreedyStateAtWith_succ [LinearOrder Machine] [Fintype Machine] [Nonempty Machine]
    [Fintype Job] (algo : AllocRule Machine Job) (pHat : Machine → Job → ℝ) (γ : ℝ)
    (updateVal : Machine → Machine → ℝ) (k : ℕ) :
    scaledGreedyStateAtWith algo pHat γ updateVal (k + 1) =
      scaledGreedyStepWith algo pHat γ updateVal
        (scaledGreedyStateAtWith algo pHat γ updateVal k) :=
  Function.iterate_succ_apply' _ k _

/-- State after `k` iterations of Mechanism 2 (`ScaledGreedy`, `updateVal = fun _ _ ↦ 1`). -/
noncomputable abbrev scaledGreedyStateAt [LinearOrder Machine] [Fintype Machine]
    [Nonempty Machine] [Fintype Job] (algo : AllocRule Machine Job)
    (pHat : Machine → Job → ℝ) (γ : ℝ) (k : ℕ) : ScaledGreedyState Machine Job :=
  scaledGreedyStateAtWith algo pHat γ (fun _ _ ↦ 1) k

/-- Terminal state of Mechanism 2 (`ScaledGreedy`) after `|Job|` iterations (at which point `T` is
guaranteed empty). -/
noncomputable abbrev scaledGreedyRun [LinearOrder Machine] [Fintype Machine]
    [Nonempty Machine] [Fintype Job] (algo : AllocRule Machine Job)
    (pHat : Machine → Job → ℝ) (γ : ℝ) : ScaledGreedyState Machine Job :=
  scaledGreedyStateAt algo pHat γ (Fintype.card Job)

/-- Tie-breaking priority for Mechanism 2 and Mechanism 3 (`main.tex:416,423,636`):
(1) predicted machine `î_j = algo p̂ j` first (`prio = 0`),
(2) machine `i'` with `j ∈ J_{i'}` second (`prio = 1`),
(3) smallest machine index third (`prio = 2`). -/
@[expose] noncomputable def scaledGreedyPrio [LinearOrder Machine] [Fintype Machine]
    [Nonempty Machine] [Fintype Job] (algo : AllocRule Machine Job)
    (pHat : Machine → Job → ℝ) (γ : ℝ) (j : Job) (i : Machine) : ℕ :=
  if i = algo pHat j then 0
  else if (scaledGreedyRun algo pHat γ).assigned j = some i then 1
  else 2

theorem scaledGreedyPrio_eq_zero [LinearOrder Machine] [Fintype Machine]
    [Nonempty Machine] [Fintype Job] (algo : AllocRule Machine Job)
    (pHat : Machine → Job → ℝ) (γ : ℝ) (j : Job) :
    scaledGreedyPrio algo pHat γ j (algo pHat j) = 0 := by
  simp [scaledGreedyPrio]

theorem scaledGreedyPrio_eq_one [LinearOrder Machine] [Fintype Machine]
    [Nonempty Machine] [Fintype Job] (algo : AllocRule Machine Job)
    (pHat : Machine → Job → ℝ) (γ : ℝ) {j : Job} {i : Machine}
    (hne : i ≠ algo pHat j) (hass : (scaledGreedyRun algo pHat γ).assigned j = some i) :
    scaledGreedyPrio algo pHat γ j i = 1 := by
  simp [scaledGreedyPrio, hne, hass]

theorem scaledGreedyPrio_eq_two [LinearOrder Machine] [Fintype Machine]
    [Nonempty Machine] [Fintype Job] (algo : AllocRule Machine Job)
    (pHat : Machine → Job → ℝ) (γ : ℝ) {j : Job} {i : Machine}
    (hne : i ≠ algo pHat j) (hnot : (scaledGreedyRun algo pHat γ).assigned j ≠ some i) :
    scaledGreedyPrio algo pHat γ j i = 2 := by
  simp [scaledGreedyPrio, hne, hnot]

theorem scaledGreedyPrio_pos_of_ne [LinearOrder Machine] [Fintype Machine]
    [Nonempty Machine] [Fintype Job] (algo : AllocRule Machine Job)
    (pHat : Machine → Job → ℝ) (γ : ℝ) {j : Job} {i : Machine}
    (hne : i ≠ algo pHat j) :
    0 < scaledGreedyPrio algo pHat γ j i := by
  simp only [scaledGreedyPrio, hne, ↓reduceIte]
  split_ifs <;> omega

/-- The `ScaledGreedy` allocation rule (Mechanism 2, `mech:scaledgreedy`, `main.tex:398-421`). -/
@[expose] noncomputable def scaledGreedyAlloc [LinearOrder Machine] [Fintype Machine]
    [Nonempty Machine] [Fintype Job] (algo : AllocRule Machine Job) (γ : ℝ) :
    PredictionAllocRule Machine Job :=
  fun pHat ↦
    weightedMinAlloc (scaledGreedyRun algo pHat γ).ratio (scaledGreedyPrio algo pHat γ)

/-- The `ScaledGreedy` strategyproof mechanism pairing `scaledGreedyAlloc` with weighted
second-price payments (Mechanism 2, `mech:scaledgreedy`, `main.tex:398-421`). -/
@[expose] noncomputable def scaledGreedyMechanism [LinearOrder Machine] [Fintype Machine]
    [Nonempty Machine] [Fintype Job] (algo : AllocRule Machine Job) (γ : ℝ) :
    PredictionMechanism Machine Job :=
  fun pHat ↦
    weightedMinMechanism (scaledGreedyRun algo pHat γ).ratio (scaledGreedyPrio algo pHat γ)

end ScaledGreedyStateDef

/-! ### Loop invariants, termination, and closed-form ratio characterization -/

section LoopInvariants

variable {Machine Job : Type*} [LinearOrder Machine] [Fintype Machine] [Fintype Job]

/-- `scaledGreedyCandidates` depends only on `st.assigned` and `st.active`, not `st.ratio`. -/
theorem scaledGreedyCandidates_congr {algo : AllocRule Machine Job} {pHat : Machine → Job → ℝ}
    {st₁ st₂ : ScaledGreedyState Machine Job}
    (ha : st₁.assigned = st₂.assigned) (hi : st₁.active = st₂.active) :
    scaledGreedyCandidates algo pHat st₁ = scaledGreedyCandidates algo pHat st₂ := by
  ext ⟨i, j⟩
  simp only [mem_scaledGreedyCandidates_iff, ha, hi]

variable [Nonempty Machine]

/-- The `(assigned, active)` trace of `scaledGreedyStateAtWith` is independent of `updateVal`. -/
theorem scaledGreedyStateAtWith_assigned_active_eq (algo : AllocRule Machine Job)
    (pHat : Machine → Job → ℝ) (γ : ℝ) (u₁ u₂ : Machine → Machine → ℝ) (k : ℕ) :
    (scaledGreedyStateAtWith algo pHat γ u₁ k).assigned =
      (scaledGreedyStateAtWith algo pHat γ u₂ k).assigned ∧
    (scaledGreedyStateAtWith algo pHat γ u₁ k).active =
      (scaledGreedyStateAtWith algo pHat γ u₂ k).active := by
  classical
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    rw [scaledGreedyStateAtWith_succ, scaledGreedyStateAtWith_succ]
    set st₁ := scaledGreedyStateAtWith algo pHat γ u₁ k
    set st₂ := scaledGreedyStateAtWith algo pHat γ u₂ k
    have hT_eq : scaledGreedyCandidates algo pHat st₁ = scaledGreedyCandidates algo pHat st₂ :=
      scaledGreedyCandidates_congr ih.1 ih.2
    by_cases hT : (scaledGreedyCandidates algo pHat st₁).Nonempty
    · have hT₂ : (scaledGreedyCandidates algo pHat st₂).Nonempty := hT_eq ▸ hT
      rw [scaledGreedyStepWith_pos algo pHat γ u₁ st₁ hT,
        scaledGreedyStepWith_pos algo pHat γ u₂ st₂ hT₂]
      have hpick : scaledGreedyPick algo pHat st₁ hT = scaledGreedyPick algo pHat st₂ hT₂ := by
        unfold scaledGreedyPick
        have hEqPick : ∀ (S₁ S₂ : Finset (Machine × Job)) (h₁ : S₁.Nonempty) (h₂ : S₂.Nonempty),
            S₁ = S₂ →
              (Finset.exists_max_image S₁
                (fun ij : Machine × Job ↦ pHat (algo pHat ij.2) ij.2 / pHat ij.1 ij.2)
                h₁).choose =
              (Finset.exists_max_image S₂
                (fun ij : Machine × Job ↦ pHat (algo pHat ij.2) ij.2 / pHat ij.1 ij.2)
                h₂).choose := by
          rintro S _ h₁ h₂ rfl
          rfl
        exact hEqPick _ _ hT hT₂ hT_eq
      set pick := scaledGreedyPick algo pHat st₁ hT
      rw [← hpick]
      have hass :
          (scaledGreedyUpdate algo pHat γ u₁ st₁ pick.1 pick.2).assigned =
          (scaledGreedyUpdate algo pHat γ u₂ st₂ pick.1 pick.2).assigned := by
        funext j
        by_cases hj : j = pick.2
        · subst hj
          rw [scaledGreedyUpdate_assigned_self, scaledGreedyUpdate_assigned_self]
        · rw [scaledGreedyUpdate_assigned_ne _ _ _ _ _ _ hj,
            scaledGreedyUpdate_assigned_ne _ _ _ _ _ _ hj, ih.1]
      refine ⟨hass, ?_⟩
      ext i
      rw [scaledGreedyUpdate_active_iff, scaledGreedyUpdate_active_iff]
      have hjs :
          (scaledGreedyUpdate algo pHat γ u₁ st₁ pick.1 pick.2).jobSet i =
          (scaledGreedyUpdate algo pHat γ u₂ st₂ pick.1 pick.2).jobSet i := by
        ext j
        simp [ScaledGreedyState.jobSet, hass]
      rw [hjs]
    · have hT₂ : ¬ (scaledGreedyCandidates algo pHat st₂).Nonempty := hT_eq ▸ hT
      rw [scaledGreedyStepWith_neg algo pHat γ u₁ st₁ hT,
        scaledGreedyStepWith_neg algo pHat γ u₂ st₂ hT₂]
      exact ih

/-- Monotonicity of `assigned`: once a job is assigned to `i`, it remains assigned to `i` at all
later iterations. -/
theorem scaledGreedyStateAtWith_assigned_mono {algo : AllocRule Machine Job}
    {pHat : Machine → Job → ℝ} {γ : ℝ} {u : Machine → Machine → ℝ}
    {k : ℕ} {j : Job} {i : Machine}
    (h : (scaledGreedyStateAtWith algo pHat γ u k).assigned j = some i) :
    (scaledGreedyStateAtWith algo pHat γ u (k + 1)).assigned j = some i := by
  classical
  rw [scaledGreedyStateAtWith_succ]
  set st := scaledGreedyStateAtWith algo pHat γ u k
  by_cases hT : (scaledGreedyCandidates algo pHat st).Nonempty
  · rw [scaledGreedyStepWith_pos algo pHat γ u st hT]
    have hspec := scaledGreedyPick_spec hT
    have hne : j ≠ (scaledGreedyPick algo pHat st hT).2 := fun heq ↦ by
      rw [heq] at h
      exact Option.some_ne_none _ (h.symm.trans hspec.1)
    rw [scaledGreedyUpdate_assigned_ne _ _ _ _ _ _ hne]
    exact h
  · rw [scaledGreedyStepWith_neg algo pHat γ u st hT]
    exact h

theorem scaledGreedyStateAtWith_assigned_mono_le {algo : AllocRule Machine Job}
    {pHat : Machine → Job → ℝ} {γ : ℝ} {u : Machine → Machine → ℝ}
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {j : Job} {i : Machine}
    (h : (scaledGreedyStateAtWith algo pHat γ u k₁).assigned j = some i) :
    (scaledGreedyStateAtWith algo pHat γ u k₂).assigned j = some i := by
  induction hk with
  | refl => exact h
  | step _ ih => exact scaledGreedyStateAtWith_assigned_mono ih

/-- Every assigned pair `(i, j)` satisfies `p̂(i, j) < p̂(î_j, j)`. -/
theorem scaledGreedyStateAtWith_assigned_lt {algo : AllocRule Machine Job}
    {pHat : Machine → Job → ℝ} {γ : ℝ} {u : Machine → Machine → ℝ}
    {k : ℕ} {j : Job} {i : Machine}
    (h : (scaledGreedyStateAtWith algo pHat γ u k).assigned j = some i) :
    pHat i j < pHat (algo pHat j) j := by
  classical
  induction k with
  | zero => simp [scaledGreedyStateAtWith_zero, scaledGreedyInit] at h
  | succ k ih =>
    rw [scaledGreedyStateAtWith_succ] at h
    set st := scaledGreedyStateAtWith algo pHat γ u k
    by_cases hT : (scaledGreedyCandidates algo pHat st).Nonempty
    · rw [scaledGreedyStepWith_pos algo pHat γ u st hT] at h
      by_cases hj : j = (scaledGreedyPick algo pHat st hT).2
      · subst hj
        rw [scaledGreedyUpdate_assigned_self] at h
        have hi : i = (scaledGreedyPick algo pHat st hT).1 := (Option.some.inj h).symm
        rw [hi]
        exact (scaledGreedyPick_spec hT).2.2.1
      · rw [scaledGreedyUpdate_assigned_ne _ _ _ _ _ _ hj] at h
        exact ih h
    · rw [scaledGreedyStepWith_neg algo pHat γ u st hT] at h
      exact ih h

/-- Exact characterization of `ratio` at every iteration `k` of `scaledGreedyStateAtWith`. -/
theorem scaledGreedyStateAtWith_ratio_spec (algo : AllocRule Machine Job)
    {pHat : Machine → Job → ℝ} (hpHat : IsPositiveProfile pHat) (γ : ℝ)
    (u : Machine → Machine → ℝ) (k : ℕ) (i : Machine) (j : Job) :
    match (scaledGreedyStateAtWith algo pHat γ u k).assigned j with
    | none =>
      (scaledGreedyStateAtWith algo pHat γ u k).ratio i j =
        max (pHat (algo pHat j) j / pHat i j) 1
    | some iStar =>
      if pHat iStar j ≤ pHat i j then
        (scaledGreedyStateAtWith algo pHat γ u k).ratio i j = u iStar i
      else
        (scaledGreedyStateAtWith algo pHat γ u k).ratio i j = pHat (algo pHat j) j / pHat i j := by
  classical
  induction k with
  | zero =>
    rw [scaledGreedyStateAtWith_zero]
    rfl
  | succ k ih =>
    rw [scaledGreedyStateAtWith_succ]
    set st := scaledGreedyStateAtWith algo pHat γ u k
    by_cases hT : (scaledGreedyCandidates algo pHat st).Nonempty
    · rw [scaledGreedyStepWith_pos algo pHat γ u st hT]
      set pick := scaledGreedyPick algo pHat st hT
      have hspec := scaledGreedyPick_spec hT
      by_cases hj : j = pick.2
      · subst hj
        rw [scaledGreedyUpdate_assigned_self]
        dsimp only
        split_ifs with hle
        · exact scaledGreedyUpdate_ratio_pos _ _ _ _ _ rfl hle
        · rw [scaledGreedyUpdate_ratio_neg _ _ _ _ _ (by simp [hle])]
          have hprev := ih
          rw [hspec.1] at hprev
          rw [hprev]
          have hlt : pHat i pick.2 < pHat (algo pHat pick.2) pick.2 :=
            (lt_of_not_ge hle).trans hspec.2.2.1
          have hgt1 : 1 < pHat (algo pHat pick.2) pick.2 / pHat i pick.2 :=
            (one_lt_div (hpHat i pick.2)).mpr hlt
          exact max_eq_left hgt1.le
      · rw [scaledGreedyUpdate_assigned_ne _ _ _ _ _ _ hj,
          scaledGreedyUpdate_ratio_neg _ _ _ _ _ (by simp [hj])]
        exact ih
    · rw [scaledGreedyStepWith_neg algo pHat γ u st hT]
      exact ih

/-- **Observation 1 (`obs:rbiggerthan1`, part 1, `main.tex:429-431`)**: at every iteration `k` of
`ScaledGreedy`, `r(i, j) ≥ 1`. -/
theorem scaledGreedy_ratio_ge_one (algo : AllocRule Machine Job)
    {pHat : Machine → Job → ℝ} (hpHat : IsPositiveProfile pHat) (γ : ℝ)
    (k : ℕ) (i : Machine) (j : Job) :
    1 ≤ (scaledGreedyStateAt algo pHat γ k).ratio i j := by
  have hspec := scaledGreedyStateAtWith_ratio_spec algo hpHat γ (fun _ _ ↦ 1) k i j
  cases h : (scaledGreedyStateAt algo pHat γ k).assigned j with
  | none =>
    rw [h] at hspec
    rw [hspec]
    exact le_max_right _ _
  | some iStar =>
    rw [h] at hspec
    dsimp only at hspec
    split_ifs at hspec with hle
    · rw [hspec]
    · rw [hspec]
      have hlt : pHat i j < pHat (algo pHat j) j :=
        (lt_of_not_ge hle).trans (scaledGreedyStateAtWith_assigned_lt h)
      exact ((one_lt_div (hpHat i j)).mpr hlt).le

/-- **Observation 1 (`obs:rbiggerthan1`, part 2, `main.tex:429-431`)**: at every iteration `k` of
`ScaledGreedy`, if `p̂(i, j) ≥ p̂(î_j, j)`, then `r(i, j) = 1`. -/
theorem scaledGreedy_ratio_eq_one_of_ge (algo : AllocRule Machine Job)
    {pHat : Machine → Job → ℝ} (hpHat : IsPositiveProfile pHat) (γ : ℝ)
    (k : ℕ) {i : Machine} {j : Job} (hge : pHat (algo pHat j) j ≤ pHat i j) :
    (scaledGreedyStateAt algo pHat γ k).ratio i j = 1 := by
  have hspec := scaledGreedyStateAtWith_ratio_spec algo hpHat γ (fun _ _ ↦ 1) k i j
  cases h : (scaledGreedyStateAt algo pHat γ k).assigned j with
  | none =>
    rw [h] at hspec
    rw [hspec]
    have hdiv : pHat (algo pHat j) j / pHat i j ≤ 1 := (div_le_one (hpHat i j)).mpr hge
    exact max_eq_right hdiv
  | some iStar =>
    rw [h] at hspec
    dsimp only at hspec
    have hlt := scaledGreedyStateAtWith_assigned_lt h
    have hle : pHat iStar j ≤ pHat i j := hlt.le.trans hge
    rw [ite_eq_left hle] at hspec
    exact hspec

/-- At every iteration `k` of `ScaledGreedy`, every scalar is strictly positive (`r(i, j) > 0`),
even without positivity assumptions on `p̂`. -/
theorem scaledGreedy_ratio_pos (algo : AllocRule Machine Job)
    (pHat : Machine → Job → ℝ) (γ : ℝ) (k : ℕ) (i : Machine) (j : Job) :
    0 < (scaledGreedyStateAt algo pHat γ k).ratio i j := by
  classical
  induction k with
  | zero =>
    rw [scaledGreedyStateAt, scaledGreedyStateAtWith_zero]
    exact lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  | succ k ih =>
    rw [scaledGreedyStateAt, scaledGreedyStateAtWith_succ]
    set st := scaledGreedyStateAt algo pHat γ k
    by_cases hT : (scaledGreedyCandidates algo pHat st).Nonempty
    · rw [scaledGreedyStepWith_pos algo pHat γ (fun _ _ ↦ 1) st hT]
      by_cases hcond : j = (scaledGreedyPick algo pHat st hT).2 ∧
          pHat (scaledGreedyPick algo pHat st hT).1 (scaledGreedyPick algo pHat st hT).2 ≤
            pHat i (scaledGreedyPick algo pHat st hT).2
      · rw [scaledGreedyUpdate_ratio_pos _ _ _ _ _ hcond.1 hcond.2]
        exact zero_lt_one
      · rw [scaledGreedyUpdate_ratio_neg _ _ _ _ _ hcond]
        exact ih
    · rw [scaledGreedyStepWith_neg algo pHat γ (fun _ _ ↦ 1) st hT]
      exact ih

/-- If `i`'s job-set load at iteration `m` is strictly below `γ · MS`, then `i ∈ active m`. -/
theorem mem_active_of_jobSet_sum_lt (algo : AllocRule Machine Job)
    (pHat : Machine → Job → ℝ) (γ : ℝ) (u : Machine → Machine → ℝ) (m : ℕ) (i : Machine)
    (hlt : (∑ j ∈ (scaledGreedyStateAtWith algo pHat γ u m).jobSet i, pHat i j) <
      γ * makespan pHat (algo pHat)) :
    i ∈ (scaledGreedyStateAtWith algo pHat γ u m).active := by
  classical
  induction m with
  | zero => simp [scaledGreedyStateAtWith_zero, scaledGreedyInit]
  | succ m ih =>
    rw [scaledGreedyStateAtWith_succ] at hlt ⊢
    set st := scaledGreedyStateAtWith algo pHat γ u m
    by_cases hT : (scaledGreedyCandidates algo pHat st).Nonempty
    · rw [scaledGreedyStepWith_pos algo pHat γ u st hT] at hlt ⊢
      exact (scaledGreedyUpdate_active_iff _ _ _ _ _ _ _ _).mpr hlt
    · rw [scaledGreedyStepWith_neg algo pHat γ u st hT] at hlt ⊢
      exact ih hlt

/-- The active machine set `I` is antitone across iterations on nonnegative profiles. -/
theorem scaledGreedyStateAtWith_active_anti (algo : AllocRule Machine Job)
    {pHat : Machine → Job → ℝ} (hpHat : IsNonnegProfile pHat) (γ : ℝ)
    (u : Machine → Machine → ℝ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    (scaledGreedyStateAtWith algo pHat γ u k₂).active ⊆
      (scaledGreedyStateAtWith algo pHat γ u k₁).active := by
  classical
  induction hk with
  | refl => exact Finset.Subset.rfl
  | @step k _ ih =>
    refine Finset.Subset.trans ?_ ih
    intro i hi
    rw [scaledGreedyStateAtWith_succ] at hi
    set st := scaledGreedyStateAtWith algo pHat γ u k
    by_cases hT : (scaledGreedyCandidates algo pHat st).Nonempty
    · rw [scaledGreedyStepWith_pos algo pHat γ u st hT] at hi
      have hlt_new := (scaledGreedyUpdate_active_iff _ _ _ _ _ _ _ _).mp hi
      have hspec := scaledGreedyPick_spec hT
      have hsub : st.jobSet i ⊆
          (scaledGreedyUpdate algo pHat γ u st (scaledGreedyPick algo pHat st hT).1
            (scaledGreedyPick algo pHat st hT).2).jobSet i := by
        intro j hj
        have hstj : st.assigned j = some i := mem_jobSet_iff.mp hj
        have hne : j ≠ (scaledGreedyPick algo pHat st hT).2 := fun heq ↦ by
          rw [heq] at hstj
          exact Option.some_ne_none _ (hstj.symm.trans hspec.1)
        exact mem_jobSet_iff.mpr
          ((scaledGreedyUpdate_assigned_ne _ _ _ _ _ _ hne).trans hstj)
      have hsum_le : (∑ j ∈ st.jobSet i, pHat i j) ≤
          ∑ j ∈ (scaledGreedyUpdate algo pHat γ u st (scaledGreedyPick algo pHat st hT).1
            (scaledGreedyPick algo pHat st hT).2).jobSet i, pHat i j :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ hpHat i j
      exact mem_active_of_jobSet_sum_lt algo pHat γ u k i (lt_of_le_of_lt hsum_le hlt_new)
    · rw [scaledGreedyStepWith_neg algo pHat γ u st hT] at hi
      exact hi

/-- At any iteration `m`, if `i ∈ active m` and `γ ≥ 0`, then
`∑_{j ∈ J_i} p̂(i, j) ≤ γ · MS(p̂, x̂)`. -/
theorem jobSet_sum_le_of_mem_active (algo : AllocRule Machine Job)
    {pHat : Machine → Job → ℝ} (hpHat : IsNonnegProfile pHat) {γ : ℝ} (hγ : 0 ≤ γ)
    (u : Machine → Machine → ℝ) (m : ℕ) {i : Machine}
    (hi : i ∈ (scaledGreedyStateAtWith algo pHat γ u m).active) :
    (∑ j ∈ (scaledGreedyStateAtWith algo pHat γ u m).jobSet i, pHat i j) ≤
      γ * makespan pHat (algo pHat) := by
  classical
  induction m with
  | zero =>
    have hempty : (scaledGreedyStateAtWith algo pHat γ u 0).jobSet i = ∅ := by
      ext j; simp [ScaledGreedyState.jobSet, scaledGreedyStateAtWith_zero, scaledGreedyInit]
    rw [hempty, Finset.sum_empty]
    exact mul_nonneg hγ (makespan_nonneg hpHat (algo pHat))
  | succ m ih =>
    rw [scaledGreedyStateAtWith_succ] at hi ⊢
    set st := scaledGreedyStateAtWith algo pHat γ u m
    by_cases hT : (scaledGreedyCandidates algo pHat st).Nonempty
    · rw [scaledGreedyStepWith_pos algo pHat γ u st hT] at hi ⊢
      exact ((scaledGreedyUpdate_active_iff _ _ _ _ _ _ _ _).mp hi).le
    · rw [scaledGreedyStepWith_neg algo pHat γ u st hT] at hi ⊢
      exact ih hi

/-- Every job added to `J_i` by iteration `k` was picked at a unique step `t < k`. -/
theorem exists_step_assigned (algo : AllocRule Machine Job) (pHat : Machine → Job → ℝ) (γ : ℝ)
    (u : Machine → Machine → ℝ) {k : ℕ} {i : Machine} {j : Job}
    (h : (scaledGreedyStateAtWith algo pHat γ u k).assigned j = some i) :
    ∃ t < k,
      ∃ hT : (scaledGreedyCandidates algo pHat (scaledGreedyStateAtWith algo pHat γ u t)).Nonempty,
        scaledGreedyPick algo pHat (scaledGreedyStateAtWith algo pHat γ u t) hT = (i, j) := by
  classical
  induction k with
  | zero => simp [scaledGreedyStateAtWith_zero, scaledGreedyInit] at h
  | succ k ih =>
    rw [scaledGreedyStateAtWith_succ] at h
    set st := scaledGreedyStateAtWith algo pHat γ u k
    by_cases hT : (scaledGreedyCandidates algo pHat st).Nonempty
    · rw [scaledGreedyStepWith_pos algo pHat γ u st hT] at h
      by_cases hj : j = (scaledGreedyPick algo pHat st hT).2
      · subst hj
        rw [scaledGreedyUpdate_assigned_self] at h
        have hi : (scaledGreedyPick algo pHat st hT).1 = i := Option.some.inj h
        exact ⟨k, Nat.lt_succ_self k, hT, Prod.ext hi rfl⟩
      · rw [scaledGreedyUpdate_assigned_ne _ _ _ _ _ _ hj] at h
        obtain ⟨t, ht, hTt, hpick⟩ := ih h
        exact ⟨t, Nat.lt_succ_of_lt ht, hTt, hpick⟩
    · rw [scaledGreedyStepWith_neg algo pHat γ u st hT] at h
      obtain ⟨t, ht, hTt, hpick⟩ := ih h
      exact ⟨t, Nat.lt_succ_of_lt ht, hTt, hpick⟩

/-- Termination of the `while` loop: after `Fintype.card Job` iterations, `T` is empty. -/
theorem scaledGreedyCandidates_run_empty (algo : AllocRule Machine Job)
    (pHat : Machine → Job → ℝ) (γ : ℝ) (u : Machine → Machine → ℝ) :
    scaledGreedyCandidates algo pHat
      (scaledGreedyStateAtWith algo pHat γ u (Fintype.card Job)) = ∅ := by
  classical
  let countAssigned (k : ℕ) : ℕ :=
    (Finset.univ.filter fun j : Job ↦
      (scaledGreedyStateAtWith algo pHat γ u k).assigned j ≠ none).card
  have hstep_card : ∀ k : ℕ,
      (scaledGreedyCandidates algo pHat (scaledGreedyStateAtWith algo pHat γ u k)).Nonempty →
      countAssigned (k + 1) = countAssigned k + 1 := by
    intro k hT
    dsimp only [countAssigned]
    rw [scaledGreedyStateAtWith_succ]
    set st := scaledGreedyStateAtWith algo pHat γ u k
    rw [scaledGreedyStepWith_pos algo pHat γ u st hT]
    set pick := scaledGreedyPick algo pHat st hT
    have hnone : st.assigned pick.2 = none := (scaledGreedyPick_spec hT).1
    have hflt : (Finset.univ.filter fun j : Job ↦
          (scaledGreedyUpdate algo pHat γ u st pick.1 pick.2).assigned j ≠ none) =
        insert pick.2 (Finset.univ.filter fun j : Job ↦ st.assigned j ≠ none) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hj : j = pick.2
      · subst hj
        simp [scaledGreedyUpdate_assigned_self]
      · simp [scaledGreedyUpdate_assigned_ne _ _ _ _ _ _ hj, hj]
    have hnotmem : pick.2 ∉ Finset.univ.filter (fun j : Job ↦ st.assigned j ≠ none) := by
      simp [hnone]
    rw [hflt, Finset.card_insert_of_notMem hnotmem]
  have hfixed : ∀ k : ℕ,
      ¬ (scaledGreedyCandidates algo pHat (scaledGreedyStateAtWith algo pHat γ u k)).Nonempty →
      scaledGreedyStateAtWith algo pHat γ u (k + 1) = scaledGreedyStateAtWith algo pHat γ u k := by
    intro k hne
    rw [scaledGreedyStateAtWith_succ]
    exact scaledGreedyStepWith_neg algo pHat γ u _ hne
  have hfixed_le : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ →
      ¬ (scaledGreedyCandidates algo pHat (scaledGreedyStateAtWith algo pHat γ u k₁)).Nonempty →
      scaledGreedyStateAtWith algo pHat γ u k₂ = scaledGreedyStateAtWith algo pHat γ u k₁ := by
    intro k₁ k₂ hle hne
    induction hle with
    | refl => rfl
    | @step m _ ih => rw [hfixed m (ih ▸ hne), ih]
  by_contra hne_final
  have hT_final : (scaledGreedyCandidates algo pHat
      (scaledGreedyStateAtWith algo pHat γ u (Fintype.card Job))).Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr hne_final
  have hT_all : ∀ k ≤ Fintype.card Job,
      (scaledGreedyCandidates algo pHat (scaledGreedyStateAtWith algo pHat γ u k)).Nonempty := by
    intro k hk
    by_contra hnot
    have heq := hfixed_le hk hnot
    exact hnot (heq ▸ hT_final)
  have hcount_eq : ∀ k ≤ Fintype.card Job, countAssigned k = k := by
    intro k hk
    induction k with
    | zero => simp [countAssigned, scaledGreedyStateAtWith_zero, scaledGreedyInit]
    | succ k ih =>
      rw [hstep_card k (hT_all k (Nat.le_of_succ_le hk)), ih (Nat.le_of_succ_le hk)]
  have hfull : countAssigned (Fintype.card Job) = Fintype.card Job := hcount_eq _ le_rfl
  obtain ⟨⟨i, j⟩, hij⟩ := hT_final
  have hj_none : (scaledGreedyStateAtWith algo pHat γ u (Fintype.card Job)).assigned j = none :=
    (mem_scaledGreedyCandidates_iff.mp hij).1
  have hflt_univ : (Finset.univ.filter fun j' : Job ↦
      (scaledGreedyStateAtWith algo pHat γ u (Fintype.card Job)).assigned j' ≠ none) =
      Finset.univ := Finset.eq_univ_of_card _ hfull
  have hj_ne : (scaledGreedyStateAtWith algo pHat γ u (Fintype.card Job)).assigned j ≠ none := by
    have : j ∈ Finset.univ.filter (fun j' : Job ↦
        (scaledGreedyStateAtWith algo pHat γ u (Fintype.card Job)).assigned j' ≠ none) := by
      rw [hflt_univ]; exact Finset.mem_univ j
    exact (Finset.mem_filter.mp this).2
  exact hj_ne hj_none

/-- Strict upper bound on the predicted load of any nonempty `J_i`: for `γ ≥ 0`,
`∑_{j ∈ J_i} p̂(i, j) < (1 + γ) · MS(p̂, x̂)`. -/
theorem scaledGreedyStateAtWith_jobSet_load_lt (algo : AllocRule Machine Job)
    {pHat : Machine → Job → ℝ} (hpHat : IsNonnegProfile pHat) {γ : ℝ} (hγ : 0 ≤ γ)
    (u : Machine → Machine → ℝ) (k : ℕ) (i : Machine) :
    ((scaledGreedyStateAtWith algo pHat γ u k).jobSet i).Nonempty →
      (∑ j ∈ (scaledGreedyStateAtWith algo pHat γ u k).jobSet i, pHat i j) <
        (1 + γ) * makespan pHat (algo pHat) := by
  classical
  induction k with
  | zero =>
    intro hne
    obtain ⟨j, hj⟩ := hne
    simp [ScaledGreedyState.jobSet, scaledGreedyStateAtWith_zero, scaledGreedyInit] at hj
  | succ k ih =>
    intro hne
    rw [scaledGreedyStateAtWith_succ] at hne ⊢
    set st := scaledGreedyStateAtWith algo pHat γ u k
    by_cases hT : (scaledGreedyCandidates algo pHat st).Nonempty
    · rw [scaledGreedyStepWith_pos algo pHat γ u st hT] at hne ⊢
      set pick := scaledGreedyPick algo pHat st hT
      have hspec := scaledGreedyPick_spec hT
      have hnone : st.assigned pick.2 = none := hspec.1
      by_cases hi : pick.1 = i
      · subst hi
        have hflt : (scaledGreedyUpdate algo pHat γ u st pick.1 pick.2).jobSet pick.1 =
            insert pick.2 (st.jobSet pick.1) := by
          ext j
          simp only [mem_jobSet_iff, Finset.mem_insert]
          by_cases hj : j = pick.2
          · subst hj
            simp [scaledGreedyUpdate_assigned_self]
          · simp [scaledGreedyUpdate_assigned_ne _ _ _ _ _ _ hj, hj]
        have hnotmem : pick.2 ∉ st.jobSet pick.1 := by
          simp [mem_jobSet_iff, hnone]
        rw [hflt, Finset.sum_insert hnotmem]
        have hprev := jobSet_sum_le_of_mem_active algo hpHat hγ u k hspec.2.1
        have hlt_j : pHat pick.1 pick.2 < pHat (algo pHat pick.2) pick.2 := hspec.2.2.1
        have hle_ms : pHat (algo pHat pick.2) pick.2 ≤ makespan pHat (algo pHat) :=
          entry_le_makespan hpHat (algo pHat) pick.2
        linarith
      · have hflt : (scaledGreedyUpdate algo pHat γ u st pick.1 pick.2).jobSet i = st.jobSet i := by
          ext j
          simp only [mem_jobSet_iff]
          by_cases hj : j = pick.2
          · subst hj
            simp [scaledGreedyUpdate_assigned_self, hnone, hi]
          · simp [scaledGreedyUpdate_assigned_ne _ _ _ _ _ _ hj]
        rw [hflt] at hne ⊢
        exact ih hne
    · rw [scaledGreedyStepWith_neg algo pHat γ u st hT] at hne ⊢
      exact ih hne

/-- Non-strict version of the `J_i` load bound holding even when `J_i = ∅`. -/
theorem scaledGreedy_jobSet_load_le (algo : AllocRule Machine Job)
    {pHat : Machine → Job → ℝ} (hpHat : IsNonnegProfile pHat) {γ : ℝ} (hγ : 0 ≤ γ) (i : Machine) :
    (∑ j ∈ (scaledGreedyRun algo pHat γ).jobSet i, pHat i j) ≤
      (1 + γ) * makespan pHat (algo pHat) := by
  by_cases hne : ((scaledGreedyRun algo pHat γ).jobSet i).Nonempty
  · exact (scaledGreedyStateAtWith_jobSet_load_lt algo hpHat hγ (fun _ _ ↦ 1)
      (Fintype.card Job) i hne).le
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    exact mul_nonneg (by linarith) (makespan_nonneg hpHat (algo pHat))

end LoopInvariants

/-! ### Section 4 Analysis: Consistency, Robustness, Strategyproofness, and Main Theorem -/

section ScaledGreedyAnalysis

variable {Machine Job : Type*} [LinearOrder Machine] [Fintype Machine] [Nonempty Machine]
  [Fintype Job]

/-- **Lemma (`lem:boundcap2`, `main.tex:436-439`)**: when `p̂ = p` and `algo` is `α`-approximate,
for every machine `i`, `∑_{j ∈ M_i ∩ M̂_i} p(i, j) ≤ α * OPT(p)`. -/
theorem scaledGreedy_load_inter_le [DecidableEq Job] {algo : AllocRule Machine Job} {α : ℝ}
    {P : (Machine → Job → ℝ) → Prop} (halgo : IsApproxSchedulingAlg algo P α) (γ : ℝ)
    {p : Machine → Job → ℝ} (hP : P p) (hp : IsNonnegProfile p) (i : Machine) :
    ∑ j ∈ assignedJobs (scaledGreedyAlloc algo γ p p) i ∩ assignedJobs (algo p) i, p i j ≤
      α * optMakespan p := by
  calc ∑ j ∈ assignedJobs (scaledGreedyAlloc algo γ p p) i ∩ assignedJobs (algo p) i, p i j
      ≤ ∑ j ∈ assignedJobs (algo p) i, p i j :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun j _ _ ↦ hp i j
    _ = load p (algo p) i := rfl
    _ ≤ makespan p (algo p) := load_le_makespan p (algo p) i
    _ ≤ α * optMakespan p := halgo p hP

/-- **Lemma (`lem:jobassignment`, `main.tex:444-446`)**: when `p̂ = p` (strictly positive), for
every machine `i`, `J_i = M_i \ M̂_i`. -/
theorem scaledGreedy_J_eq_sdiff [DecidableEq Job] (algo : AllocRule Machine Job) (γ : ℝ)
    {p : Machine → Job → ℝ} (hp : IsPositiveProfile p) (i : Machine) :
    (scaledGreedyRun algo p γ).jobSet i =
      assignedJobs (scaledGreedyAlloc algo γ p p) i \ assignedJobs (algo p) i := by
  set st := scaledGreedyRun algo p γ
  have hfwd : ∀ (i₀ : Machine) (j : Job), j ∈ st.jobSet i₀ →
      scaledGreedyAlloc algo γ p p j = i₀ ∧ j ∉ assignedJobs (algo p) i₀ := by
    intro i₀ j hj
    have hass : st.assigned j = some i₀ := mem_jobSet_iff.mp hj
    have hlt_pred : p i₀ j < p (algo p j) j := scaledGreedyStateAtWith_assigned_lt hass
    have hne_pred : i₀ ≠ algo p j := fun heq ↦ by rw [heq] at hlt_pred; exact lt_irrefl _ hlt_pred
    have hnot_hat : j ∉ assignedJobs (algo p) i₀ := fun hm ↦
      hne_pred (mem_assignedJobs.mp hm).symm
    refine ⟨?_, hnot_hat⟩
    rw [scaledGreedyAlloc, weightedMinAlloc_eq_iff]
    intro k hki
    have hri₀ : st.ratio i₀ j = 1 := by
      have hspec := scaledGreedyStateAtWith_ratio_spec algo hp γ (fun _ _ ↦ 1) (Fintype.card Job)
        i₀ j
      rw [hass] at hspec
      simpa using hspec
    have hrk_ge : 1 ≤ st.ratio k j :=
      scaledGreedy_ratio_ge_one algo hp γ (Fintype.card Job) k j
    have hprio_i₀ : scaledGreedyPrio algo p γ j i₀ = 1 := by
      simp [scaledGreedyPrio, hne_pred, st, hass]
    by_cases hkpred : k = algo p j
    · subst hkpred
      have hrp : st.ratio (algo p j) j = 1 :=
        scaledGreedy_ratio_eq_one_of_ge algo hp γ (Fintype.card Job) le_rfl
      have hstrict : st.ratio i₀ j * p i₀ j < st.ratio (algo p j) j * p (algo p j) j := by
        rw [hri₀, hrp, one_mul, one_mul]; exact hlt_pred
      exact ⟨hstrict.le, fun _ ↦ hstrict⟩
    · have hprio_k : scaledGreedyPrio algo p γ j k = 2 := by
        have hnotk : st.assigned j ≠ some k := by
          rw [hass]; intro heq; exact hki (Option.some.inj heq).symm
        simp [scaledGreedyPrio, hkpred, st, hnotk]
      have hle : st.ratio i₀ j * p i₀ j ≤ st.ratio k j * p k j := by
        rw [hri₀, one_mul]
        by_cases hpk : p i₀ j ≤ p k j
        · exact hpk.trans (le_mul_of_one_le_left (hp k j).le hrk_ge)
        · have hspec := scaledGreedyStateAtWith_ratio_spec algo hp γ (fun _ _ ↦ 1)
            (Fintype.card Job) k j
          rw [hass] at hspec
          simp only [hpk, ↓reduceIte] at hspec
          rw [hspec, div_mul_cancel₀ _ (hp k j).ne']
          exact hlt_pred.le
      refine ⟨hle, fun hbetter ↦ ?_⟩
      rcases hbetter with hplt | ⟨hpeq, _⟩ <;> omega
  ext j
  rw [Finset.mem_sdiff]
  constructor
  · intro hj
    obtain ⟨halloc, hnot⟩ := hfwd i j hj
    exact ⟨mem_assignedJobs.mpr halloc, hnot⟩
  · rintro ⟨hM, hnotMhat⟩
    have halloc : scaledGreedyAlloc algo γ p p j = i := mem_assignedJobs.mp hM
    have hne_pred : i ≠ algo p j := fun heq ↦ hnotMhat (mem_assignedJobs.mpr heq.symm)
    have hprio_lt : scaledGreedyPrio algo p γ j (algo p j) <
        scaledGreedyPrio algo p γ j (scaledGreedyAlloc algo γ p p j) := by
      rw [halloc]
      simp only [scaledGreedyPrio, ↓reduceIte, hne_pred]
      split_ifs <;> omega
    have hlt := weightedMinAlloc_lt_of_prio_lt hprio_lt
    have hr_pred : st.ratio (algo p j) j = 1 :=
      scaledGreedy_ratio_eq_one_of_ge algo hp γ (Fintype.card Job) le_rfl
    rw [scaledGreedyAlloc] at halloc
    rw [halloc] at hlt
    change st.ratio i j * p i j < st.ratio (algo p j) j * p (algo p j) j at hlt
    rw [hr_pred, one_mul] at hlt
    have hr_lt : st.ratio i j < p (algo p j) j / p i j := (lt_div_iff₀ (hp i j)).mpr hlt
    cases hass : st.assigned j with
    | none =>
      have hspec := scaledGreedyStateAtWith_ratio_spec algo hp γ (fun _ _ ↦ 1) (Fintype.card Job)
        i j
      rw [hass] at hspec
      have hge : p (algo p j) j / p i j ≤ st.ratio i j := hspec ▸ le_max_left _ _
      linarith
    | some iStar =>
      have hmemStar : j ∈ st.jobSet iStar := mem_jobSet_iff.mpr hass
      have hassignStar := (hfwd iStar j hmemStar).1
      have hi_eq : iStar = i := hassignStar.symm.trans halloc
      rw [← hi_eq]
      exact hmemStar

/-- **Lemma (`lem:upperboundvalforsi`, `main.tex:470-472`, strict version for nonempty `Job`)**:
for `γ ≥ 0`, if `J_i = M_i \ M̂_i`, then `∑_{j ∈ M_i \ M̂_i} p̂(i, j) < (1 + γ) α OPT(p̂)`. -/
theorem scaledGreedy_load_sdiff_lt [DecidableEq Job] [Nonempty Job]
    {algo : AllocRule Machine Job} {α : ℝ}
    (halgo : IsApproxSchedulingAlg algo IsPositiveProfile α)
    {γ : ℝ} (hγ : 0 ≤ γ) {p pHat : Machine → Job → ℝ} (hpHat : IsPositiveProfile pHat)
    (i : Machine)
    (hJ : (scaledGreedyRun algo pHat γ).jobSet i =
      assignedJobs (scaledGreedyAlloc algo γ pHat p) i \ assignedJobs (algo pHat) i) :
    ∑ j ∈ assignedJobs (scaledGreedyAlloc algo γ pHat p) i \ assignedJobs (algo pHat) i,
        pHat i j <
      (1 + γ) * α * optMakespan pHat := by
  rw [← hJ]
  have hms_le : makespan pHat (algo pHat) ≤ α * optMakespan pHat := halgo pHat hpHat
  by_cases hne : ((scaledGreedyRun algo pHat γ).jobSet i).Nonempty
  · calc ∑ j ∈ (scaledGreedyRun algo pHat γ).jobSet i, pHat i j
        < (1 + γ) * makespan pHat (algo pHat) :=
          scaledGreedyStateAtWith_jobSet_load_lt algo hpHat.isNonnegProfile hγ (fun _ _ ↦ 1)
            (Fintype.card Job) i hne
      _ ≤ (1 + γ) * (α * optMakespan pHat) :=
          mul_le_mul_of_nonneg_left hms_le (by linarith)
      _ = (1 + γ) * α * optMakespan pHat := by ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    have hopt_pos : 0 < optMakespan pHat := optMakespan_pos hpHat
    have hms_pos : 0 < makespan pHat (algo pHat) := makespan_pos hpHat (algo pHat)
    have hα_pos : 0 < α := pos_of_mul_pos_left (hms_pos.trans_le hms_le) hopt_pos.le
    positivity

/-- Non-strict version of Lemma `lem:upperboundvalforsi` holding even when `Job` is empty. -/
theorem scaledGreedy_load_sdiff_le [DecidableEq Job] {algo : AllocRule Machine Job} {α : ℝ}
    (halgo : IsApproxSchedulingAlg algo IsPositiveProfile α)
    {γ : ℝ} (hγ : 0 ≤ γ) {p pHat : Machine → Job → ℝ} (hpHat : IsPositiveProfile pHat)
    (i : Machine)
    (hJ : (scaledGreedyRun algo pHat γ).jobSet i =
      assignedJobs (scaledGreedyAlloc algo γ pHat p) i \ assignedJobs (algo pHat) i) :
    ∑ j ∈ assignedJobs (scaledGreedyAlloc algo γ pHat p) i \ assignedJobs (algo pHat) i,
        pHat i j ≤
      (1 + γ) * α * optMakespan pHat := by
  rw [← hJ]
  calc ∑ j ∈ (scaledGreedyRun algo pHat γ).jobSet i, pHat i j
      ≤ (1 + γ) * makespan pHat (algo pHat) :=
        scaledGreedy_jobSet_load_le algo hpHat.isNonnegProfile hγ i
    _ ≤ (1 + γ) * (α * optMakespan pHat) :=
        mul_le_mul_of_nonneg_left (halgo pHat hpHat) (by linarith)
    _ = (1 + γ) * α * optMakespan pHat := by ring

/-- **Lemma (`lem:consistency`, `main.tex:486-488`)**: for any `γ ≥ 0`, `ScaledGreedy` is
`(2 + γ)α`-consistent on strictly positive profiles. -/
theorem scaledGreedy_isConsistent {algo : AllocRule Machine Job} {α : ℝ}
    (halgo : IsApproxSchedulingAlg algo IsPositiveProfile α) {γ : ℝ} (hγ : 0 ≤ γ) :
    (scaledGreedyMechanism algo γ).IsConsistentOn IsPositiveProfile ((2 + γ) * α) := by
  classical
  intro p hp
  rw [makespan_le_iff]
  intro i
  change ∑ j ∈ assignedJobs (scaledGreedyAlloc algo γ p p) i, p i j ≤
    (2 + γ) * α * optMakespan p
  have hdisj : Disjoint
      (assignedJobs (scaledGreedyAlloc algo γ p p) i ∩ assignedJobs (algo p) i)
      (assignedJobs (scaledGreedyAlloc algo γ p p) i \ assignedJobs (algo p) i) :=
    Finset.disjoint_left.mpr fun j hj1 hj2 ↦
      (Finset.mem_sdiff.mp hj2).2 (Finset.mem_inter.mp hj1).2
  have hunion :
      (assignedJobs (scaledGreedyAlloc algo γ p p) i ∩ assignedJobs (algo p) i) ∪
      (assignedJobs (scaledGreedyAlloc algo γ p p) i \ assignedJobs (algo p) i) =
      assignedJobs (scaledGreedyAlloc algo γ p p) i := by
    ext j; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  rw [← hunion, Finset.sum_union hdisj]
  have h1 := scaledGreedy_load_inter_le halgo γ hp hp.isNonnegProfile i
  have h2 := scaledGreedy_load_sdiff_le halgo hγ hp i (scaledGreedy_J_eq_sdiff algo γ hp i)
  linarith

/-- **Lemma (`lem:decreasingratio`, `main.tex:499-502`)**: for any machine `i`, job `j ∈ J_i`,
and job `j' ∉ J_i`, if `r(i, j') > 1` at termination, then
`p̂(î_j, j) / p̂(i, j) ≥ p̂(î_{j'}, j') / p̂(i, j')`. -/
theorem scaledGreedy_decreasingRatio (algo : AllocRule Machine Job)
    {pHat : Machine → Job → ℝ} (hpHat : IsPositiveProfile pHat) (γ : ℝ)
    {i : Machine} {j j' : Job}
    (hj : j ∈ (scaledGreedyRun algo pHat γ).jobSet i)
    (_hj' : j' ∉ (scaledGreedyRun algo pHat γ).jobSet i)
    (hr : 1 < (scaledGreedyRun algo pHat γ).ratio i j') :
    pHat (algo pHat j') j' / pHat i j' ≤ pHat (algo pHat j) j / pHat i j := by
  by_contra hlt_not
  have hgt : pHat (algo pHat j) j / pHat i j < pHat (algo pHat j') j' / pHat i j' :=
    not_le.mp hlt_not
  have hj_ass : (scaledGreedyRun algo pHat γ).assigned j = some i := mem_jobSet_iff.mp hj
  obtain ⟨t, ht_lt, hTt, hpick_t⟩ :=
    exists_step_assigned algo pHat γ (fun _ _ ↦ 1) hj_ass
  set st_t := scaledGreedyStateAt algo pHat γ t
  have hpick_mem := mem_scaledGreedyCandidates_iff.mp (hpick_t ▸ scaledGreedyPick_mem hTt)
  have hi_active_t : i ∈ st_t.active := hpick_mem.2.1
  have hlt_j : pHat i j < pHat (algo pHat j) j := hpick_mem.2.2.1
  have hratio_j_gt1 : 1 < pHat (algo pHat j) j / pHat i j :=
    (one_lt_div (hpHat i j)).mpr hlt_j
  have hlt_j' : pHat i j' < pHat (algo pHat j') j' :=
    (one_lt_div (hpHat i j')).mp (hratio_j_gt1.trans hgt)
  cases hass_t : st_t.assigned j' with
  | some i' =>
    obtain ⟨t', ht'_lt, hTt', hpick_t'⟩ :=
      exists_step_assigned algo pHat γ (fun _ _ ↦ 1) hass_t
    set st_t' := scaledGreedyStateAt algo pHat γ t'
    have hi_active_t' : i ∈ st_t'.active :=
      scaledGreedyStateAtWith_active_anti algo hpHat.isNonnegProfile γ (fun _ _ ↦ 1)
        ht'_lt.le hi_active_t
    have hpick'_mem := mem_scaledGreedyCandidates_iff.mp (hpick_t' ▸ scaledGreedyPick_mem hTt')
    have hle_p : pHat i' j' ≤ pHat i j' := (hpick'_mem.2.2.2 i hi_active_t').1
    have hass_final : (scaledGreedyRun algo pHat γ).assigned j' = some i' :=
      scaledGreedyStateAtWith_assigned_mono_le ht_lt.le hass_t
    have hspec := scaledGreedyStateAtWith_ratio_spec algo hpHat γ (fun _ _ ↦ 1) (Fintype.card Job)
      i j'
    rw [hass_final] at hspec
    simp only [hle_p, ↓reduceIte] at hspec
    linarith
  | none =>
    obtain ⟨i', hi'T, hi'le⟩ := exists_mem_scaledGreedyCandidates hass_t hi_active_t hlt_j'
    have hmax := scaledGreedyPick_max hTt hi'T
    rw [hpick_t] at hmax
    have hdiv_ge : pHat (algo pHat j') j' / pHat i j' ≤ pHat (algo pHat j') j' / pHat i' j' :=
      div_le_div_of_nonneg_left (hpHat (algo pHat j') j').le (hpHat i' j') hi'le
    linarith

/-- **Lemma (`lem:setasideopt`, `main.tex:518-519`)**: when `ScaledGreedy` terminates, for any
machine `i`, if there is a job `j` with `r(i, j) > 1`, then
`∑_{j' ∈ J_i} p̂(i, j') ≥ γ · MS(p̂, x̂)`. -/
theorem scaledGreedy_setAsideOpt (algo : AllocRule Machine Job)
    {pHat : Machine → Job → ℝ} (hpHat : IsPositiveProfile pHat) (γ : ℝ)
    {i : Machine} {j : Job} (hr : 1 < (scaledGreedyRun algo pHat γ).ratio i j) :
    γ * makespan pHat (algo pHat) ≤
      ∑ j' ∈ (scaledGreedyRun algo pHat γ).jobSet i, pHat i j' := by
  by_contra hlt_not
  have hlt : (∑ j' ∈ (scaledGreedyRun algo pHat γ).jobSet i, pHat i j') <
      γ * makespan pHat (algo pHat) := not_le.mp hlt_not
  have hi_act_final : i ∈ (scaledGreedyRun algo pHat γ).active :=
    mem_active_of_jobSet_sum_lt algo pHat γ (fun _ _ ↦ 1) (Fintype.card Job) i hlt
  have hlt_j : pHat i j < pHat (algo pHat j) j := by
    by_contra hge
    push Not at hge
    have h1 := scaledGreedy_ratio_eq_one_of_ge algo hpHat γ (Fintype.card Job) hge
    linarith
  cases hass : (scaledGreedyRun algo pHat γ).assigned j with
  | some i' =>
    obtain ⟨t', ht'_lt, hTt', hpick_t'⟩ :=
      exists_step_assigned algo pHat γ (fun _ _ ↦ 1) hass
    have hi_act_t' : i ∈ (scaledGreedyStateAt algo pHat γ t').active :=
      scaledGreedyStateAtWith_active_anti algo hpHat.isNonnegProfile γ (fun _ _ ↦ 1)
        ht'_lt.le hi_act_final
    have hpick'_mem := mem_scaledGreedyCandidates_iff.mp (hpick_t' ▸ scaledGreedyPick_mem hTt')
    have hle_p : pHat i' j ≤ pHat i j := (hpick'_mem.2.2.2 i hi_act_t').1
    have hspec := scaledGreedyStateAtWith_ratio_spec algo hpHat γ (fun _ _ ↦ 1) (Fintype.card Job)
      i j
    rw [hass] at hspec
    simp only [hle_p, ↓reduceIte] at hspec
    linarith
  | none =>
    obtain ⟨i', hi'T, _⟩ := exists_mem_scaledGreedyCandidates hass hi_act_final hlt_j
    rw [scaledGreedyCandidates_run_empty] at hi'T
    exact Finset.notMem_empty _ hi'T

/-- Maximum final scalar `max_{j ∈ M} r(i, j)` for machine `i` (equal to `1` if `Job` is empty). -/
noncomputable def scaledGreedyMaxRatio (algo : AllocRule Machine Job)
    (pHat : Machine → Job → ℝ) (γ : ℝ) (i : Machine) : ℝ :=
  if hJ : (Finset.univ : Finset Job).Nonempty then
    Finset.univ.sup' hJ fun j ↦ (scaledGreedyRun algo pHat γ).ratio i j
  else 1

theorem le_scaledGreedyMaxRatio (algo : AllocRule Machine Job) (pHat : Machine → Job → ℝ)
    (γ : ℝ) (i : Machine) (j : Job) :
    (scaledGreedyRun algo pHat γ).ratio i j ≤ scaledGreedyMaxRatio algo pHat γ i := by
  have hJ : (Finset.univ : Finset Job).Nonempty := ⟨j, Finset.mem_univ j⟩
  unfold scaledGreedyMaxRatio
  rw [dite_eq_left hJ]
  exact Finset.le_sup' (fun j' ↦ (scaledGreedyRun algo pHat γ).ratio i j') (Finset.mem_univ j)

theorem exists_ratio_eq_scaledGreedyMaxRatio (algo : AllocRule Machine Job)
    (pHat : Machine → Job → ℝ) (γ : ℝ) {i : Machine}
    (hgt : 1 < scaledGreedyMaxRatio algo pHat γ i) :
    ∃ j : Job, (scaledGreedyRun algo pHat γ).ratio i j = scaledGreedyMaxRatio algo pHat γ i := by
  unfold scaledGreedyMaxRatio at hgt ⊢
  split_ifs at hgt ⊢ with hJ
  · obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' hJ
      fun j' ↦ (scaledGreedyRun algo pHat γ).ratio i j'
    exact ⟨j, hj.symm⟩
  · exact absurd hgt (lt_irrefl 1)

/-- **Lemma (`lem:sumscalar`, `main.tex:530-532`)**: for any `γ > 0`, when `ScaledGreedy`
terminates, `∑_{i : max_j r(i,j) > 1} max_j r(i,j) ≤ n / γ`. -/
theorem scaledGreedy_sumMaxRatio_le (algo : AllocRule Machine Job)
    {pHat : Machine → Job → ℝ} (hpHat : IsPositiveProfile pHat) {γ : ℝ} (hγ : 0 < γ) :
    ∑ i with 1 < scaledGreedyMaxRatio algo pHat γ i, scaledGreedyMaxRatio algo pHat γ i ≤
      (Fintype.card Machine : ℝ) / γ := by
  classical
  set S : Finset Machine := Finset.univ.filter fun i ↦ 1 < scaledGreedyMaxRatio algo pHat γ i
  by_cases hSne : S.Nonempty
  · obtain ⟨i₀, hi₀⟩ := hSne
    have hi₀_gt : 1 < scaledGreedyMaxRatio algo pHat γ i₀ := (Finset.mem_filter.mp hi₀).2
    obtain ⟨j₀, _⟩ := exists_ratio_eq_scaledGreedyMaxRatio algo pHat γ hi₀_gt
    have : Nonempty Job := ⟨j₀⟩
    have hms_pos : 0 < makespan pHat (algo pHat) := makespan_pos hpHat (algo pHat)
    have hstep1 :
        ∑ i ∈ S, scaledGreedyMaxRatio algo pHat γ i * (γ * makespan pHat (algo pHat)) ≤
        ∑ i ∈ S, ∑ j ∈ (scaledGreedyRun algo pHat γ).jobSet i, pHat (algo pHat j) j := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hgt : 1 < scaledGreedyMaxRatio algo pHat γ i := (Finset.mem_filter.mp hi).2
      obtain ⟨jStar, hjStar⟩ := exists_ratio_eq_scaledGreedyMaxRatio algo pHat γ hgt
      have hrStar : 1 < (scaledGreedyRun algo pHat γ).ratio i jStar := hjStar.symm ▸ hgt
      have hnotJStar : jStar ∉ (scaledGreedyRun algo pHat γ).jobSet i := by
        intro hmem
        have hass : (scaledGreedyRun algo pHat γ).assigned jStar = some i := mem_jobSet_iff.mp hmem
        have hspec := scaledGreedyStateAtWith_ratio_spec algo hpHat γ (fun _ _ ↦ 1)
          (Fintype.card Job) i jStar
        rw [hass] at hspec
        simp only [le_rfl, ↓reduceIte] at hspec
        linarith
      have hratio_eq : (scaledGreedyRun algo pHat γ).ratio i jStar =
          pHat (algo pHat jStar) jStar / pHat i jStar := by
        have hspec := scaledGreedyStateAtWith_ratio_spec algo hpHat γ (fun _ _ ↦ 1)
          (Fintype.card Job) i jStar
        cases hass : (scaledGreedyRun algo pHat γ).assigned jStar with
        | none =>
          rw [hass] at hspec
          rw [hspec] at hrStar ⊢
          have hgt1 : 1 < pHat (algo pHat jStar) jStar / pHat i jStar := by
            by_contra hle; push Not at hle; rw [max_eq_right hle] at hrStar; linarith
          exact max_eq_left hgt1.le
        | some i' =>
          rw [hass] at hspec
          dsimp only at hspec
          split_ifs at hspec with hle
          · linarith
          · exact hspec
      have hsetAside := scaledGreedy_setAsideOpt algo hpHat γ hrStar
      have hmax_pos : 0 < scaledGreedyMaxRatio algo pHat γ i := zero_lt_one.trans hgt
      calc scaledGreedyMaxRatio algo pHat γ i * (γ * makespan pHat (algo pHat))
          ≤ scaledGreedyMaxRatio algo pHat γ i *
              ∑ j ∈ (scaledGreedyRun algo pHat γ).jobSet i, pHat i j :=
            mul_le_mul_of_nonneg_left hsetAside hmax_pos.le
        _ = ∑ j ∈ (scaledGreedyRun algo pHat γ).jobSet i,
              scaledGreedyMaxRatio algo pHat γ i * pHat i j := Finset.mul_sum _ _ _
        _ ≤ ∑ j ∈ (scaledGreedyRun algo pHat γ).jobSet i, pHat (algo pHat j) j := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hdec := scaledGreedy_decreasingRatio algo hpHat γ hj hnotJStar hrStar
            rw [← hratio_eq, hjStar] at hdec
            have := mul_le_mul_of_nonneg_right hdec (hpHat i j).le
            rwa [div_mul_cancel₀ _ (hpHat i j).ne'] at this
    have hdisj : (S : Set Machine).PairwiseDisjoint (scaledGreedyRun algo pHat γ).jobSet :=
      fun i₁ _ i₂ _ hne ↦ jobSet_disjoint _ hne
    have hstep2 :
        ∑ i ∈ S, ∑ j ∈ (scaledGreedyRun algo pHat γ).jobSet i, pHat (algo pHat j) j ≤
        (Fintype.card Machine : ℝ) * makespan pHat (algo pHat) := by
      rw [← Finset.sum_biUnion hdisj]
      calc ∑ j ∈ S.biUnion (scaledGreedyRun algo pHat γ).jobSet, pHat (algo pHat j) j
          ≤ ∑ j : Job, pHat (algo pHat j) j :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ ↦
              (hpHat (algo pHat j) j).le
        _ = totalWork pHat (algo pHat) := rfl
        _ ≤ (Fintype.card Machine : ℝ) * makespan pHat (algo pHat) :=
            totalWork_le_card_mul_makespan pHat (algo pHat)
    have hcomb := hstep1.trans hstep2
    rw [← Finset.sum_mul] at hcomb
    rw [le_div_iff₀ hγ]
    have hmul : (∑ i ∈ S, scaledGreedyMaxRatio algo pHat γ i) * γ * makespan pHat (algo pHat) ≤
        (Fintype.card Machine : ℝ) * makespan pHat (algo pHat) := by
      linarith
    exact le_of_mul_le_mul_right hmul hms_pos
  · rw [Finset.not_nonempty_iff_eq_empty.mp hSne, Finset.sum_empty]
    positivity

/-- **Lemma (`lem:robustness`, `main.tex:548-550`)**: for any `γ > 0`, `ScaledGreedy` is
`(1 + 1 / γ) n`-robust (for all nonnegative actual profiles `p` and strictly positive predictions
`p̂`). -/
theorem scaledGreedy_isRobust (algo : AllocRule Machine Job) {γ : ℝ} (hγ : 0 < γ)
    {p pHat : Machine → Job → ℝ} (hp : IsNonnegProfile p) (hpHat : IsPositiveProfile pHat) :
    makespan p (scaledGreedyAlloc algo γ pHat p) ≤
      (1 + 1 / γ) * (Fintype.card Machine : ℝ) * optMakespan p := by
  classical
  obtain ⟨σStar, hσStar⟩ := exists_makespan_eq_optMakespan p
  set σ := scaledGreedyAlloc algo γ pHat p
  set r := (scaledGreedyRun algo pHat γ).ratio
  set S1 : Finset Job := Finset.univ.filter fun j ↦ r (σStar j) j ≤ 1
  set S2 : Finset Job := Finset.univ.filter fun j ↦ ¬ r (σStar j) j ≤ 1
  have hjob : ∀ j : Job, p (σ j) j ≤ r (σStar j) j * p (σStar j) j := fun j ↦ by
    have h1 : p (σ j) j ≤ r (σ j) j * p (σ j) j :=
      le_mul_of_one_le_left (hp (σ j) j)
        (scaledGreedy_ratio_ge_one algo hpHat γ (Fintype.card Job) (σ j) j)
    have h2 : r (σ j) j * p (σ j) j ≤ r (σStar j) j * p (σStar j) j :=
      weightedMinAlloc_le r (scaledGreedyPrio algo pHat γ) p j (σStar j)
    linarith
  have hS1 : ∑ j ∈ S1, p (σ j) j ≤ (Fintype.card Machine : ℝ) * optMakespan p := by
    calc ∑ j ∈ S1, p (σ j) j
        ≤ ∑ j ∈ S1, p (σStar j) j := Finset.sum_le_sum fun j hj ↦ by
          have hr1 : r (σStar j) j ≤ 1 := (Finset.mem_filter.mp hj).2
          have := mul_le_mul_of_nonneg_right hr1 (hp (σStar j) j)
          linarith [hjob j]
      _ ≤ ∑ j : Job, p (σStar j) j :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ ↦ hp (σStar j) j
      _ = totalWork p σStar := rfl
      _ ≤ (Fintype.card Machine : ℝ) * makespan p σStar := totalWork_le_card_mul_makespan p σStar
      _ = (Fintype.card Machine : ℝ) * optMakespan p := by rw [hσStar]
  have hS2 : ∑ j ∈ S2, p (σ j) j ≤ ((Fintype.card Machine : ℝ) / γ) * optMakespan p := by
    set BigM : Finset Machine := Finset.univ.filter fun i ↦ 1 < scaledGreedyMaxRatio algo pHat γ i
    have hsub : S2 ⊆ BigM.biUnion (assignedJobs σStar) := by
      intro j hj
      have hrgt : 1 < r (σStar j) j := not_le.mp (Finset.mem_filter.mp hj).2
      have hmax : 1 < scaledGreedyMaxRatio algo pHat γ (σStar j) :=
        hrgt.trans_le (le_scaledGreedyMaxRatio algo pHat γ (σStar j) j)
      exact Finset.mem_biUnion.mpr
        ⟨σStar j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmax⟩, mem_assignedJobs.mpr rfl⟩
    have hdisj : (BigM : Set Machine).PairwiseDisjoint (assignedJobs σStar) :=
      fun i₁ _ i₂ _ hne ↦ Finset.disjoint_left.mpr fun j hj1 hj2 ↦
        hne ((mem_assignedJobs.mp hj1).symm.trans (mem_assignedJobs.mp hj2))
    calc ∑ j ∈ S2, p (σ j) j
        ≤ ∑ j ∈ S2, r (σStar j) j * p (σStar j) j := Finset.sum_le_sum fun j _ ↦ hjob j
      _ ≤ ∑ j ∈ BigM.biUnion (assignedJobs σStar), r (σStar j) j * p (σStar j) j :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦
            mul_nonneg (scaledGreedy_ratio_pos algo pHat γ (Fintype.card Job) _ _).le
              (hp (σStar j) j)
      _ = ∑ i ∈ BigM, ∑ j ∈ assignedJobs σStar i, r (σStar j) j * p (σStar j) j :=
          Finset.sum_biUnion hdisj
      _ ≤ ∑ i ∈ BigM, scaledGreedyMaxRatio algo pHat γ i * optMakespan p := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hmax_nn : 0 ≤ scaledGreedyMaxRatio algo pHat γ i :=
            (zero_lt_one.trans (Finset.mem_filter.mp hi).2).le
          calc ∑ j ∈ assignedJobs σStar i, r (σStar j) j * p (σStar j) j
              = ∑ j ∈ assignedJobs σStar i, r i j * p i j :=
                Finset.sum_congr rfl fun j hj ↦ by rw [mem_assignedJobs.mp hj]
            _ ≤ ∑ j ∈ assignedJobs σStar i, scaledGreedyMaxRatio algo pHat γ i * p i j :=
                Finset.sum_le_sum fun j _ ↦
                  mul_le_mul_of_nonneg_right (le_scaledGreedyMaxRatio algo pHat γ i j) (hp i j)
            _ = scaledGreedyMaxRatio algo pHat γ i * load p σStar i :=
                (Finset.mul_sum _ _ _).symm
            _ ≤ scaledGreedyMaxRatio algo pHat γ i * makespan p σStar :=
                mul_le_mul_of_nonneg_left (load_le_makespan p σStar i) hmax_nn
            _ = scaledGreedyMaxRatio algo pHat γ i * optMakespan p := by rw [hσStar]
      _ = (∑ i ∈ BigM, scaledGreedyMaxRatio algo pHat γ i) * optMakespan p :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ ((Fintype.card Machine : ℝ) / γ) * optMakespan p :=
          mul_le_mul_of_nonneg_right (scaledGreedy_sumMaxRatio_le algo hpHat hγ)
            (optMakespan_nonneg hp)
  have hpart : ∑ j : Job, p (σ j) j = (∑ j ∈ S1, p (σ j) j) + ∑ j ∈ S2, p (σ j) j :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ r (σStar j) j ≤ 1)
      (fun j ↦ p (σ j) j)).symm
  calc makespan p σ ≤ totalWork p σ := makespan_le_totalWork hp σ
    _ = (∑ j ∈ S1, p (σ j) j) + ∑ j ∈ S2, p (σ j) j := hpart
    _ ≤ (Fintype.card Machine : ℝ) * optMakespan p +
          ((Fintype.card Machine : ℝ) / γ) * optMakespan p := add_le_add hS1 hS2
    _ = (1 + 1 / γ) * (Fintype.card Machine : ℝ) * optMakespan p := by ring

/-- **Lemma (`lem:astrategyproof`, `main.tex:590-593`)**: for every predicted instance `p̂`,
`ScaledGreedy` satisfies the Monotonicity Property. -/
theorem scaledGreedy_isMonotone (algo : AllocRule Machine Job) (γ : ℝ)
    (pHat : Machine → Job → ℝ) :
    IsMonotone (scaledGreedyAlloc algo γ pHat) :=
  weightedMinAlloc_isMonotone (scaledGreedy_ratio_pos algo pHat γ (Fintype.card Job))
    (scaledGreedyPrio algo pHat γ)

/-- **Lemma (`lem:astrategyproof`, `main.tex:590-593`)**: `ScaledGreedy` is a strategyproof
(DSIC) learning-augmented mechanism across all real profiles. -/
theorem scaledGreedy_isStrategyproof (algo : AllocRule Machine Job) (γ : ℝ) :
    (scaledGreedyMechanism algo γ).IsStrategyproof :=
  fun pHat ↦
    weightedMinMechanism_isDSIC (scaledGreedy_ratio_pos algo pHat γ (Fintype.card Job))
      (scaledGreedyPrio algo pHat γ)

/-- **Section 4 Theorem (`main.tex:602-604`)**: for any `γ > 0` (in particular any
`γ ∈ (0, n / 2 - 1)`) and any `α`-approximation scheduling algorithm `algo`, `ScaledGreedy` is
strategyproof, `(2 + γ)α`-consistent, and `(1 + 1 / γ)n`-robust on strictly positive profiles. -/
theorem scaledGreedy_main {algo : AllocRule Machine Job} {α : ℝ}
    (halgo : IsApproxSchedulingAlg algo IsPositiveProfile α) {γ : ℝ} (hγ : 0 < γ) :
    (scaledGreedyMechanism algo γ).IsStrategyproof ∧
      (scaledGreedyMechanism algo γ).IsConsistentOn IsPositiveProfile ((2 + γ) * α) ∧
      (scaledGreedyMechanism algo γ).IsRobustOn IsPositiveProfile
        ((1 + 1 / γ) * (Fintype.card Machine : ℝ)) :=
  ⟨scaledGreedy_isStrategyproof algo γ,
    scaledGreedy_isConsistent halgo hγ.le,
    fun _ _ hp hpHat ↦ scaledGreedy_isRobust algo hγ hp.isNonnegProfile hpHat⟩

end ScaledGreedyAnalysis

end Papers.arxiv_2209_04058
