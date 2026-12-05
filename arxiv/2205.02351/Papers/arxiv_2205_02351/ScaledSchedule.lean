module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nodari Vakhania, "On Preemptive Scheduling
   of Unrelated Machines Using Linear Programming", arXiv:2205.02351,
   https://arxiv.org/abs/2205.02351. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2205_02351.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Kernel-Decidable Scaled Schedule Verifier and Work-Clipping Lemmas

This module provides a pure-`ℕ` scaled-integer schedule verifier (`ScaledBlock`) for concrete
schedules on `Fin m × Fin n` with denominator `D > 0`, together with clipping-based lower-bound
lemmas used in the Section 5–7 examples and counterexamples of Nodari Vakhania, *On Preemptive
Scheduling of Unrelated Machines Using Linear Programming* (`arXiv:2205.02351`).

## Main definitions

* `Papers.«arxiv-2205.02351».ScaledBlock`: scaled integer execution block `(machine, job, start,
  stop)` representing `[start / D, stop / D)`.
* `scaledBlocksValid`, `scaledBlocksTimeSpent`, `scaledBlocksMatchesMatrix`,
  `scaledBlocksMakespanLe`, `scaledBlocksAtMostOnePerPair`: pure-`ℕ` decidable checkers.
* `scaledBlocksToSchedule`: lifts a validated list of `ScaledBlock`s into a real `Schedule`.

## Main results

* `scaledBlocksToSchedule_sound`: soundness of the pure-`ℕ` verifier under standard Lean axioms.
* `scaledBlocksToSchedule_isNoSplit`, `not_isNoSplit_of_gap`: criteria for `IsNoSplit` and its
  negation.
* `sum_machine_work_le_split`, `clip_job_duration_le_sub_release`: time-cut work-splitting
  inequalities for release-time makespan lower bounds.
-/

public section

namespace Papers.arxiv_2205_02351

open Finset

/-! ### Kernel-decidable scaled-integer schedule verifier -/

/-- A scaled integer execution block `(machine, job, start, stop)` on `Fin m` machines and
`Fin n` jobs, representing the real interval `[start / D, stop / D)` for a positive integer
denominator `D`. Pure `ℕ` arithmetic enables instant kernel verification via `decide`. -/
@[ext]
structure ScaledBlock (m n : ℕ) where
  /-- Machine executing the block. -/
  machine : Fin m
  /-- Job executed by the block. -/
  job : Fin n
  /-- Scaled integer start time (`start / D`). -/
  start : ℕ
  /-- Scaled integer completion time (`stop / D`). -/
  stop : ℕ

/-- Decidable check that a list of scaled blocks has positive durations, respects scaled release
times `rel` and machine compatibility `compat`, and is pairwise conflict-free. -/
@[expose] def scaledBlocksValid {m n : ℕ} (L : List (ScaledBlock m n)) (rel : Fin n → ℕ)
    (compat : Fin m → Fin n → Bool) : Bool :=
  match L with
  | [] => true
  | b :: tl =>
    decide (b.start < b.stop) &&
    decide (rel b.job ≤ b.start) &&
    compat b.machine b.job &&
    tl.all (fun c =>
      !(b.machine == c.machine || b.job == c.job) ||
        decide (b.stop ≤ c.start ∨ c.stop ≤ b.start)) &&
    scaledBlocksValid tl rel compat

/-- Total scaled integer time spent on `(i, j)` by a list of scaled blocks. -/
@[expose] def scaledBlocksTimeSpent {m n : ℕ} (L : List (ScaledBlock m n)) (i : Fin m)
    (j : Fin n) : ℕ :=
  (L.filter fun b => b.machine == i && b.job == j).foldr
    (fun b acc => (b.stop - b.start) + acc) 0

/-- Decidable check that `scaledBlocksTimeSpent L` equals integer matrix `T` at every `(i, j)`. -/
@[expose] def scaledBlocksMatchesMatrix {m n : ℕ} (L : List (ScaledBlock m n))
    (T : Fin m → Fin n → ℕ) : Bool :=
  (List.finRange m).all fun i =>
    (List.finRange n).all fun j => scaledBlocksTimeSpent L i j == T i j

/-- Decidable check that every scaled block finishes by `C`. -/
@[expose] def scaledBlocksMakespanLe {m n : ℕ} (L : List (ScaledBlock m n)) (C : ℕ) : Bool :=
  L.all fun b => decide (b.stop ≤ C)

/-- Decidable check that at most one block is present for each `(machine, job)` pair. -/
@[expose] def scaledBlocksAtMostOnePerPair {m n : ℕ} (L : List (ScaledBlock m n)) : Bool :=
  (List.finRange m).all fun i =>
    (List.finRange n).all fun j =>
      decide ((L.filter fun b => b.machine == i && b.job == j).length ≤ 1)

/-- Every block in a `scaledBlocksValid` list has `b.start < b.stop`. -/
theorem scaledBlocksValid_start_lt_stop {m n : ℕ} {L : List (ScaledBlock m n)}
    {rel : Fin n → ℕ} {compat : Fin m → Fin n → Bool}
    (hv : scaledBlocksValid L rel compat = true) : ∀ b ∈ L, b.start < b.stop := by
  induction L with
  | nil => intro _ hb; cases hb
  | cons b tl ih =>
    simp only [scaledBlocksValid, Bool.and_eq_true, decide_eq_true_eq] at hv
    intro c hc
    rcases List.mem_cons.mp hc with rfl | htl
    · exact hv.1.1.1.1
    · exact ih hv.2 c htl

/-- Convert a list of positive-duration scaled blocks into real execution blocks scaled by `D`. -/
noncomputable def scaledBlocksToBlocks {m n : ℕ} (D : ℕ) (hD : 0 < D) :
    (L : List (ScaledBlock m n)) → (∀ b ∈ L, b.start < b.stop) → List (Block (Fin m) (Fin n))
  | [], _ => []
  | b :: tl, h =>
    ⟨b.machine, b.job, (b.start : ℝ) / (D : ℝ), (b.stop : ℝ) / (D : ℝ),
      div_lt_div_of_pos_right (Nat.cast_lt.mpr (h b List.mem_cons_self))
        (Nat.cast_pos.mpr hD)⟩ ::
    scaledBlocksToBlocks D hD tl (fun c hc => h c (List.mem_cons_of_mem _ hc))

/-- Convert a list of positive-duration scaled blocks into a `Schedule (Fin m) (Fin n)` scaled
by `D > 0`. -/
noncomputable def scaledBlocksToSchedule {m n : ℕ} (D : ℕ) (hD : 0 < D)
    (L : List (ScaledBlock m n)) (h : ∀ b ∈ L, b.start < b.stop) : Schedule (Fin m) (Fin n) :=
  ⟨scaledBlocksToBlocks D hD L h⟩

private lemma mem_scaledBlocksToBlocks_iff {m n : ℕ} {D : ℕ} {hD : 0 < D}
    {L : List (ScaledBlock m n)} {h : ∀ b ∈ L, b.start < b.stop}
    {x : Block (Fin m) (Fin n)} :
    x ∈ scaledBlocksToBlocks D hD L h ↔
      ∃ b ∈ L, x.machine = b.machine ∧ x.job = b.job ∧
        x.start = (b.start : ℝ) / (D : ℝ) ∧ x.stop = (b.stop : ℝ) / (D : ℝ) := by
  induction L with
  | nil => simp [scaledBlocksToBlocks]
  | cons b tl ih =>
    simp only [scaledBlocksToBlocks, List.mem_cons]
    constructor
    · rintro (rfl | htl)
      · exact ⟨b, Or.inl rfl, rfl, rfl, rfl, rfl⟩
      · obtain ⟨c, hc, hm, hj, hs, he⟩ := ih.mp htl
        exact ⟨c, Or.inr hc, hm, hj, hs, he⟩
    · rintro ⟨c, rfl | hc, hm, hj, hs, he⟩
      · left; exact Block.ext hm hj hs he
      · right; exact ih.mpr ⟨c, hc, hm, hj, hs, he⟩

private lemma scaledBlocksToBlocks_pairwise {m n : ℕ} {D : ℕ} {hD : 0 < D}
    {L : List (ScaledBlock m n)} {rel : Fin n → ℕ} {compat : Fin m → Fin n → Bool}
    (hv : scaledBlocksValid L rel compat = true)
    (hpos : ∀ b ∈ L, b.start < b.stop) :
    (scaledBlocksToBlocks D hD L hpos).Pairwise fun x y =>
      (x.machine = y.machine ∨ x.job = y.job) → Disjoint x.interval y.interval := by
  induction L with
  | nil => simp [scaledBlocksToBlocks]
  | cons b tl ih =>
    simp only [scaledBlocksValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hv
    simp only [scaledBlocksToBlocks, List.pairwise_cons]
    refine ⟨fun y hy hmj => ?_, ih hv.2 _⟩
    obtain ⟨c, hc, hcm, hcj, hcs, hce⟩ := mem_scaledBlocksToBlocks_iff.mp hy
    have hdisj := hv.1.2 c hc
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne,
      decide_eq_true_eq] at hdisj
    have hord : b.stop ≤ c.start ∨ c.stop ≤ b.start := by
      rcases hdisj with ⟨hnm, hnj⟩ | hord
      · rcases hmj with hm | hj
        · exact absurd (hm.trans hcm) hnm
        · exact absurd (hj.trans hcj) hnj
      · exact hord
    have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
    have hblt : (b.start : ℝ) / (D : ℝ) < (b.stop : ℝ) / (D : ℝ) :=
      div_lt_div_of_pos_right (Nat.cast_lt.mpr hv.1.1.1.1) hDpos
    have hclt : y.start < y.stop := y.start_lt_stop
    rw [Block.interval_eq, Block.interval_eq, disjoint_Ico_iff hblt hclt]
    rcases hord with h1 | h2
    · exact Or.inl (by rw [hcs]; exact div_le_div_of_nonneg_right (Nat.cast_le.mpr h1) hDpos.le)
    · exact Or.inr (by rw [hce]; exact div_le_div_of_nonneg_right (Nat.cast_le.mpr h2) hDpos.le)

private lemma scaledBlocksToSchedule_timeSpent {m n : ℕ} (D : ℕ) (hD : 0 < D)
    (L : List (ScaledBlock m n)) (hpos : ∀ b ∈ L, b.start < b.stop) (i : Fin m) (j : Fin n) :
    (scaledBlocksToSchedule D hD L hpos).timeSpent i j =
      ((scaledBlocksTimeSpent L i j : ℕ) : ℝ) / (D : ℝ) := by
  rw [Schedule.timeSpent_eq_duration, Schedule.intervalsOn_eq_filter_map]
  dsimp only [scaledBlocksToSchedule]
  unfold scaledBlocksTimeSpent
  induction L with
  | nil => simp [scaledBlocksToBlocks]
  | cons b tl ih =>
    simp only [scaledBlocksToBlocks, List.filter_cons]
    have hle : b.start ≤ b.stop := (hpos b List.mem_cons_self).le
    let bk : Block (Fin m) (Fin n) :=
      ⟨b.machine, b.job, (b.start : ℝ) / (D : ℝ), (b.stop : ℝ) / (D : ℝ),
        div_lt_div_of_pos_right (Nat.cast_lt.mpr (hpos b List.mem_cons_self))
          (Nat.cast_pos.mpr hD)⟩
    change intervalListDuration ((List.map (fun b => (b.start, b.stop))
      (if decide (bk.machine = i ∧ bk.job = j) = true then
        bk :: (scaledBlocksToBlocks D hD tl _).filter (fun b => decide (b.machine = i ∧ b.job = j))
      else (scaledBlocksToBlocks D hD tl _).filter
        (fun b => decide (b.machine = i ∧ b.job = j))))) =
      ((List.foldr (fun b acc => b.stop - b.start + acc) 0
        (if (b.machine == i && b.job == j) = true then
          b :: tl.filter (fun b => b.machine == i && b.job == j)
        else tl.filter (fun b => b.machine == i && b.job == j)) : ℕ) : ℝ) / (D : ℝ)
    by_cases h : b.machine = i ∧ b.job = j
    · have hb : (b.machine == i && b.job == j) = true := by simp [h]
      have hdec : decide (bk.machine = i ∧ bk.job = j) = true := decide_eq_true h
      rw [hdec, hb]
      simp only [↓reduceIte, List.map_cons, intervalListDuration_cons, List.foldr_cons]
      rw [ih (fun c hc => hpos c (List.mem_cons_of_mem _ hc)), Nat.cast_add, Nat.cast_sub hle]
      dsimp only [bk]; ring
    · have hb : (b.machine == i && b.job == j) = false := by
        simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
        by_cases hm : b.machine = i
        · right; intro hj; exact h ⟨hm, hj⟩
        · left; exact hm
      have hdec : decide (bk.machine = i ∧ bk.job = j) = false := decide_eq_false h
      rw [hdec, hb]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih (fun c hc => hpos c (List.mem_cons_of_mem _ hc))

private lemma scaledBlocksToBlocks_filter_length {m n : ℕ} (D : ℕ) (hD : 0 < D)
    (L : List (ScaledBlock m n)) (hpos : ∀ b ∈ L, b.start < b.stop) (i : Fin m) (j : Fin n) :
    ((scaledBlocksToBlocks D hD L hpos).filter fun b =>
        decide (b.machine = i ∧ b.job = j)).length =
      (L.filter fun b => b.machine == i && b.job == j).length := by
  induction L with
  | nil => simp [scaledBlocksToBlocks]
  | cons b tl ih =>
    simp only [scaledBlocksToBlocks, List.filter_cons]
    let bk : Block (Fin m) (Fin n) :=
      ⟨b.machine, b.job, (b.start : ℝ) / (D : ℝ), (b.stop : ℝ) / (D : ℝ),
        div_lt_div_of_pos_right (Nat.cast_lt.mpr (hpos b List.mem_cons_self))
          (Nat.cast_pos.mpr hD)⟩
    change (if decide (bk.machine = i ∧ bk.job = j) = true then
        bk :: (scaledBlocksToBlocks D hD tl _).filter (fun b => decide (b.machine = i ∧ b.job = j))
      else (scaledBlocksToBlocks D hD tl _).filter
        (fun b => decide (b.machine = i ∧ b.job = j))).length =
      (if (b.machine == i && b.job == j) = true then
        b :: tl.filter (fun b => b.machine == i && b.job == j)
      else tl.filter (fun b => b.machine == i && b.job == j)).length
    by_cases h : b.machine = i ∧ b.job = j
    · have hb : (b.machine == i && b.job == j) = true := by simp [h]
      have hdec : decide (bk.machine = i ∧ bk.job = j) = true := decide_eq_true h
      rw [hdec, hb]
      simp only [↓reduceIte, List.length_cons]
      rw [ih (fun c hc => hpos c (List.mem_cons_of_mem _ hc))]
    · have hb : (b.machine == i && b.job == j) = false := by
        simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
        by_cases hm : b.machine = i
        · right; intro hj; exact h ⟨hm, hj⟩
        · left; exact hm
      have hdec : decide (bk.machine = i ∧ bk.job = j) = false := decide_eq_false h
      rw [hdec, hb]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih (fun c hc => hpos c (List.mem_cons_of_mem _ hc))

/-- Soundness theorem for the scaled-integer schedule verifier: if `L` passes `scaledBlocksValid`,
`scaledBlocksMatchesMatrix`, and `scaledBlocksMakespanLe` against `inst` and `d` at scale `D > 0`,
then `scaledBlocksToSchedule D hD L _` is feasible, respects `d`, and has makespan `≤ C / D`. -/
theorem scaledBlocksToSchedule_sound {m n : ℕ} {inst : UnrelatedInstance (Fin m) (Fin n)}
    {d : Distribution inst} {D : ℕ} (hD : 0 < D) {L : List (ScaledBlock m n)}
    {rel : Fin n → ℕ} {compat : Fin m → Fin n → Bool} {T : Fin m → Fin n → ℕ} {C : ℕ}
    (hrel : ∀ j, inst.release j = (rel j : ℝ) / (D : ℝ))
    (hcompat : ∀ i j, compat i j = true → inst.proc i j ≠ ⊤)
    (hT : ∀ i j, d.timeMatrix i j = (T i j : ℝ) / (D : ℝ))
    (hv : scaledBlocksValid L rel compat = true)
    (hmat : scaledBlocksMatchesMatrix L T = true)
    (hmak : scaledBlocksMakespanLe L C = true) :
    let S := scaledBlocksToSchedule D hD L (scaledBlocksValid_start_lt_stop hv)
    S.IsFeasible inst ∧ S.RespectsDistribution d ∧ S.makespan ≤ (C : ℝ) / (D : ℝ) := by
  intro S
  have hpos := scaledBlocksValid_start_lt_stop hv
  have hpw := scaledBlocksToBlocks_pairwise (hD := hD) hv hpos
  have hdisj := Schedule.pairwise_of_listPairwise
    (R := fun x y : Block (Fin m) (Fin n) => x.machine = y.machine ∨ x.job = y.job)
    (fun _ _ h => h.imp Eq.symm Eq.symm) hpw
  have hrel_comp : ∀ b ∈ L, rel b.job ≤ b.start ∧ compat b.machine b.job = true := by
    clear hpw hdisj hpos hmat hmak S
    induction L with
    | nil => intro _ hb; cases hb
    | cons b tl ih =>
      simp only [scaledBlocksValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      intro c hc
      rcases List.mem_cons.mp hc with rfl | htl
      · exact ⟨hv.1.1.1.2, hv.1.1.2⟩
      · exact ih hv.2 c htl
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hvalid : S.IsValid inst := by
    refine ⟨fun a b hab hm => hdisj a b hab (Or.inl hm),
      fun a b hab hj => hdisj a b hab (Or.inr hj), ?_, ?_⟩
    · intro x hx
      obtain ⟨b, hb, _, hbj, hxs, _⟩ := mem_scaledBlocksToBlocks_iff.mp hx
      rw [hbj, hrel b.job, hxs]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hrel_comp b hb).1) hDpos.le
    · intro x hx
      obtain ⟨b, hb, hbm, hbj, _, _⟩ := mem_scaledBlocksToBlocks_iff.mp hx
      rw [hbm, hbj]
      exact hcompat b.machine b.job (hrel_comp b hb).2
  have hresp : S.RespectsDistribution d := by
    rw [Schedule.respectsDistribution_iff]
    intro i j
    rw [scaledBlocksToSchedule_timeSpent, hT i j]
    simp only [scaledBlocksMatchesMatrix, List.all_eq_true, List.mem_finRange, true_implies,
      beq_iff_eq] at hmat
    rw [hmat i j]
  have hfeas : S.IsFeasible inst := by
    refine ⟨hvalid, fun j => ?_⟩
    calc ∑ i : Fin m, S.timeSpent i j * inst.rate i j
        = ∑ i : Fin m, d.timeMatrix i j * inst.rate i j :=
          Finset.sum_congr rfl fun i _ => by rw [(Schedule.respectsDistribution_iff S d).mp hresp]
      _ = ∑ i : Fin m, d.x i j :=
          Finset.sum_congr rfl fun i _ => (d.x_eq_timeMatrix_mul_rate i j).symm
      _ = 1 := d.sum_eq_one j
  have hms : S.makespan ≤ (C : ℝ) / (D : ℝ) := by
    simp only [scaledBlocksMakespanLe, List.all_eq_true, decide_eq_true_eq] at hmak
    rw [Schedule.makespan_le_iff]
    refine ⟨div_nonneg (Nat.cast_nonneg C) hDpos.le, fun x hx => ?_⟩
    obtain ⟨b, hb, _, _, _, hxe⟩ := mem_scaledBlocksToBlocks_iff.mp hx
    rw [hxe]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hmak b hb)) hDpos.le
  exact ⟨hfeas, hresp, hms⟩

/-- If `L` has at most one block per `(machine, job)` pair, `scaledBlocksToSchedule D hD L _`
is no-split (`IsNoSplit`). -/
theorem scaledBlocksToSchedule_isNoSplit {m n : ℕ} {inst : UnrelatedInstance (Fin m) (Fin n)}
    {D : ℕ} (hD : 0 < D) {L : List (ScaledBlock m n)} (hpos : ∀ b ∈ L, b.start < b.stop)
    (hvalid : (scaledBlocksToSchedule D hD L hpos).IsValid inst)
    (h1 : scaledBlocksAtMostOnePerPair L = true) :
    (scaledBlocksToSchedule D hD L hpos).IsNoSplit := by
  rw [hvalid.isNoSplit_iff_partsOn_le_one]
  simp only [scaledBlocksAtMostOnePerPair, List.all_eq_true, List.mem_finRange, true_implies,
    decide_eq_true_eq] at h1
  intro i j
  calc (scaledBlocksToSchedule D hD L hpos).partsOn i j
      ≤ ((scaledBlocksToSchedule D hD L hpos).intervalsOn i j).length :=
        (scaledBlocksToSchedule D hD L hpos).partsOn_le_length_intervalsOn i j
    _ = ((scaledBlocksToBlocks D hD L hpos).filter fun b =>
          decide (b.machine = i ∧ b.job = j)).length := by
        rw [Schedule.intervalsOn_eq_filter_map, List.length_map]; rfl
    _ = (L.filter fun b => b.machine == i && b.job == j).length :=
        scaledBlocksToBlocks_filter_length D hD L hpos i j
    _ ≤ 1 := h1 i j

/-- Witness criterion for `¬ S.IsNoSplit`: if machine `i` processes job `j` at times `t₁ ≤ t₂ ≤ t₃`
with `t₁, t₃ ∈ S.activeSet i j` and `t₂ ∉ S.activeSet i j`, then `¬ S.IsNoSplit`. -/
theorem not_isNoSplit_of_gap {M J : Type*} {S : Schedule M J} (i : M) (j : J)
    {t₁ t₂ t₃ : ℝ} (h12 : t₁ ≤ t₂) (h23 : t₂ ≤ t₃)
    (hm1 : t₁ ∈ S.activeSet i j) (hm3 : t₃ ∈ S.activeSet i j) (hm2 : t₂ ∉ S.activeSet i j) :
    ¬ S.IsNoSplit := by
  intro hns
  exact hm2 (((Schedule.isNoSplit_iff S).mp hns i j).out hm1 hm3 ⟨h12, h23⟩)

/-- Membership in `activeSet` of `scaledBlocksToSchedule D hD L _` from a scaled block `b ∈ L`. -/
theorem mem_scaledBlocksToSchedule_activeSet {m n : ℕ} {D : ℕ} {hD : 0 < D}
    {L : List (ScaledBlock m n)} {hpos : ∀ b ∈ L, b.start < b.stop}
    {b : ScaledBlock m n} (hb : b ∈ L) {t : ℝ}
    (ht : (b.start : ℝ) / (D : ℝ) ≤ t ∧ t < (b.stop : ℝ) / (D : ℝ)) :
    t ∈ (scaledBlocksToSchedule D hD L hpos).activeSet b.machine b.job := by
  rw [Schedule.mem_activeSet_iff]
  refine ⟨⟨b.machine, b.job, (b.start : ℝ) / (D : ℝ), (b.stop : ℝ) / (D : ℝ),
      div_lt_div_of_pos_right (Nat.cast_lt.mpr (hpos b hb)) (Nat.cast_pos.mpr hD)⟩,
    mem_scaledBlocksToBlocks_iff.mpr ⟨b, hb, rfl, rfl, rfl, rfl⟩, rfl, rfl, ht⟩

/-- Non-membership in `activeSet` of `scaledBlocksToSchedule D hD L _` when every `(i, j)` block
avoids `t`. -/
theorem not_mem_scaledBlocksToSchedule_activeSet {m n : ℕ} {D : ℕ} {hD : 0 < D}
    {L : List (ScaledBlock m n)} {hpos : ∀ b ∈ L, b.start < b.stop}
    {i : Fin m} {j : Fin n} {t : ℝ}
    (hav : ∀ b ∈ L, b.machine = i → b.job = j →
      t < (b.start : ℝ) / (D : ℝ) ∨ (b.stop : ℝ) / (D : ℝ) ≤ t) :
    t ∉ (scaledBlocksToSchedule D hD L hpos).activeSet i j := by
  rw [Schedule.mem_activeSet_iff]
  rintro ⟨x, hx, hxm, hxj, ht1, ht2⟩
  obtain ⟨b, hb, hbm, hbj, hxs, hxe⟩ := mem_scaledBlocksToBlocks_iff.mp hx
  have := hav b hb (hbm.symm.trans hxm) (hbj.symm.trans hxj)
  rw [hxs] at ht1; rw [hxe] at ht2
  rcases this with h | h <;> linarith

/-! ### Clipping helper for schedule work bounds before a release threshold `T` -/

private lemma clip_filter_sum_eq {M J : Type*} [Fintype J] [DecidableEq M] [DecidableEq J]
    (L : List (Block M J)) (A B : ℝ) (i : M) :
    ∑ j : J, intervalListDuration
        (clipIntervals A B ((L.filter fun b => decide (b.machine = i ∧ b.job = j)).map
          fun b => (b.start, b.stop))) =
      intervalListDuration
        (clipIntervals A B ((L.filter fun b => decide (b.machine = i)).map
          fun b => (b.start, b.stop))) := by
  induction L with
  | nil => simp [clipIntervals_nil]
  | cons b tl ih =>
    simp only [List.filter_cons]
    by_cases hm : b.machine = i
    · have hstep : ∀ j : J,
          intervalListDuration (clipIntervals A B
            (((if decide (b.machine = i ∧ b.job = j) = true then b :: tl.filter
                (fun c => decide (c.machine = i ∧ c.job = j))
              else tl.filter (fun c => decide (c.machine = i ∧ c.job = j))).map
              fun c => (c.start, c.stop)))) =
          (if b.job = j then max 0 (min b.stop B - max b.start A) else 0) +
          intervalListDuration (clipIntervals A B
            ((tl.filter fun c => decide (c.machine = i ∧ c.job = j)).map
              fun c => (c.start, c.stop))) := by
        intro j
        by_cases hj : b.job = j
        · simp only [hm, hj, and_self, decide_true, ↓reduceIte, List.map_cons, clipIntervals_cons]
          split_ifs with hlt
          · simp only [intervalListDuration_cons, max_eq_right (sub_nonneg.mpr hlt.le)]
          · push Not at hlt
            simp only [max_eq_left (sub_nonpos.mpr hlt), zero_add]
        · simp only [hm, hj, and_false, decide_false, Bool.false_eq_true, ↓reduceIte, zero_add]
      simp_rw [hstep]
      rw [Finset.sum_add_distrib, ih]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hm, decide_true, List.map_cons,
        clipIntervals_cons]
      split_ifs with hlt
      · simp only [intervalListDuration_cons, max_eq_right (sub_nonneg.mpr hlt.le)]
      · push Not at hlt
        simp only [max_eq_left (sub_nonpos.mpr hlt), zero_add]
    · simp only [hm, false_and, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ih

private lemma clip_filter_machine_sum_eq {M J : Type*} [Fintype M] [DecidableEq M] [DecidableEq J]
    (L : List (Block M J)) (A B : ℝ) (j : J) :
    ∑ i : M, intervalListDuration
        (clipIntervals A B ((L.filter fun b => decide (b.machine = i ∧ b.job = j)).map
          fun b => (b.start, b.stop))) =
      intervalListDuration
        (clipIntervals A B ((L.filter fun b => decide (b.job = j)).map
          fun b => (b.start, b.stop))) := by
  induction L with
  | nil => simp [clipIntervals_nil]
  | cons b tl ih =>
    simp only [List.filter_cons]
    by_cases hj : b.job = j
    · have hstep : ∀ i : M,
          intervalListDuration (clipIntervals A B
            (((if decide (b.machine = i ∧ b.job = j) = true then b :: tl.filter
                (fun c => decide (c.machine = i ∧ c.job = j))
              else tl.filter (fun c => decide (c.machine = i ∧ c.job = j))).map
              fun c => (c.start, c.stop)))) =
          (if b.machine = i then max 0 (min b.stop B - max b.start A) else 0) +
          intervalListDuration (clipIntervals A B
            ((tl.filter fun c => decide (c.machine = i ∧ c.job = j)).map
              fun c => (c.start, c.stop))) := by
        intro i
        by_cases hm : b.machine = i
        · simp only [hm, hj, and_self, decide_true, ↓reduceIte, List.map_cons, clipIntervals_cons]
          split_ifs with hlt
          · simp only [intervalListDuration_cons, max_eq_right (sub_nonneg.mpr hlt.le)]
          · push Not at hlt
            simp only [max_eq_left (sub_nonpos.mpr hlt), zero_add]
        · simp only [hm, hj, false_and, decide_false, Bool.false_eq_true, ↓reduceIte, zero_add]
      simp_rw [hstep]
      rw [Finset.sum_add_distrib, ih]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hj, decide_true, List.map_cons,
        clipIntervals_cons]
      split_ifs with hlt
      · simp only [intervalListDuration_cons, max_eq_right (sub_nonneg.mpr hlt.le)]
      · push Not at hlt
        simp only [max_eq_left (sub_nonpos.mpr hlt), zero_add]
    · simp only [hj, and_false, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ih

/-- Summing clipped `(i, j)` durations over all jobs equals the clipped duration on machine `i`. -/
theorem clip_machine_sum_eq {M J : Type*} [Fintype J]
    (S : Schedule M J) (A B : ℝ) (i : M) :
    ∑ j : J, intervalListDuration (clipIntervals A B (S.intervalsOn i j)) =
      intervalListDuration (clipIntervals A B (S.machineIntervals i)) := by
  classical
  simp_rw [Schedule.intervalsOn_eq_filter_map, Schedule.machineIntervals_eq_filter_map]
  exact clip_filter_sum_eq S.blocks A B i

/-- Summing clipped `(i, j)` durations over all machines equals the clipped duration of job `j`. -/
theorem clip_job_sum_eq {M J : Type*} [Fintype M]
    (S : Schedule M J) (A B : ℝ) (j : J) :
    ∑ i : M, intervalListDuration (clipIntervals A B (S.intervalsOn i j)) =
      intervalListDuration (clipIntervals A B (S.jobIntervals j)) := by
  classical
  simp_rw [Schedule.intervalsOn_eq_filter_map, Schedule.jobIntervals_eq_filter_map]
  exact clip_filter_machine_sum_eq S.blocks A B j

/-- Clipped duration of job `j` inside `[0, T)` is at most `T - r_j`. -/
theorem clip_job_duration_le_sub_release {M J : Type*} {inst : UnrelatedInstance M J}
    {S : Schedule M J} (hS : S.IsValid inst) (j : J) {T : ℝ} (hT : inst.release j ≤ T) :
    intervalListDuration (clipIntervals 0 T (S.jobIntervals j)) ≤ T - inst.release j := by
  have hdisj : IntervalListDisjoint (clipIntervals 0 T (S.jobIntervals j)) :=
    intervalListDisjoint_clip (hS.jobIntervals_disjoint j)
  have hsub : ∀ p ∈ clipIntervals 0 T (S.jobIntervals j), inst.release j ≤ p.1 ∧ p.2 ≤ T := by
    intro p hp
    obtain ⟨q, hq, _, rfl⟩ := mem_clipIntervals_iff.mp hp
    obtain ⟨b, hb, hbj, rfl⟩ := Schedule.mem_jobIntervals_iff.mp hq
    exact ⟨le_max_of_le_left (hbj ▸ hS.release_le b hb), min_le_right _ _⟩
  exact interval_pack_sum_le hT hdisj hsub

/-- Every clipped `(i, j)` duration is nonnegative. -/
theorem clip_intervalsOn_nonneg {M J : Type*} (S : Schedule M J) (A B : ℝ) (i : M) (j : J) :
    0 ≤ intervalListDuration (clipIntervals A B (S.intervalsOn i j)) := by
  apply intervalListDuration_nonneg
  intro p hp
  obtain ⟨_, _, hlt, rfl⟩ := mem_clipIntervals_iff.mp hp
  exact hlt

/-- Splitting total work across a machine subset `sM` at time cut `T ≤ S.makespan`. -/
theorem sum_machine_work_le_split {M J : Type*} [Fintype J]
    {inst : UnrelatedInstance M J} {S : Schedule M J}
    (hS : S.IsValid inst) (sM : Finset M) {T : ℝ} (hTC : T ≤ S.makespan) :
    ∑ i ∈ sM, ∑ j : J, S.timeSpent i j ≤
      (∑ i ∈ sM, ∑ j : J, intervalListDuration (clipIntervals 0 T (S.intervalsOn i j))) +
      (sM.card : ℝ) * (S.makespan - T) := by
  have hterm : ∀ i ∈ sM,
      ∑ j : J, S.timeSpent i j ≤
        (∑ j : J, intervalListDuration (clipIntervals 0 T (S.intervalsOn i j))) +
        (S.makespan - T) := by
    intro i _
    rw [S.sum_timeSpent_over_jobs i, clip_machine_sum_eq]
    have hsub : ∀ p ∈ S.machineIntervals i, 0 ≤ p.1 ∧ p.2 ≤ S.makespan := by
      intro p hp
      obtain ⟨b, hb, _, rfl⟩ := Schedule.mem_machineIntervals_iff.mp hp
      exact ⟨(inst.release_nonneg b.job).trans (hS.release_le b hb), Schedule.stop_le_makespan hb⟩
    have hlt : ∀ p ∈ S.machineIntervals i, p.1 < p.2 := by
      intro p hp
      obtain ⟨b, _, _, rfl⟩ := Schedule.mem_machineIntervals_iff.mp hp
      exact b.start_lt_stop
    have hsplit := intervalListDuration_clip_add (T := T) hsub hlt
    have hright := hS.clip_machine_duration_le i hTC
    linarith
  calc ∑ i ∈ sM, ∑ j : J, S.timeSpent i j
      ≤ ∑ i ∈ sM, ((∑ j : J, intervalListDuration (clipIntervals 0 T (S.intervalsOn i j))) +
          (S.makespan - T)) := Finset.sum_le_sum hterm
    _ = (∑ i ∈ sM, ∑ j : J, intervalListDuration (clipIntervals 0 T (S.intervalsOn i j))) +
        (sM.card : ℝ) * (S.makespan - T) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]

end Papers.arxiv_2205_02351
