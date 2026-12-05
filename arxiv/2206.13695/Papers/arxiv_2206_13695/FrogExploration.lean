module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandro Gallo, Caio Pena, "Critical
   Parameter of the Frog Model on Homogeneous Trees with Geometric Lifetime", arXiv:2206.13695,
   https://arxiv.org/abs/2206.13695, DOI: https://doi.org/10.1007/s10955-022-03049-4. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_13695.FrogBranching
public import Papers.arxiv_2206_13695.TwoTypeBranching

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.UniformOn
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Sequential Exploration and Monotone Coupling Domination

This module formalizes the sequential exploration state machine, uniform-$[0, 1]$ neighbor-order
decoding, inductive monotone coupling domination against the sequential two-type branching process,
and almost-sure finite extinction of the uniform-driven exploration trajectory (Subsections 2.2–2.3
of Sandro Gallo and Caio Pena, *Critical Parameter of the Frog Model on Homogeneous Trees with
Geometric Lifetime*, `arXiv:2206.13695`):

1. **Sequential exploration state machine (`ExploreState`, `exploreTraj`)**:
   tracks visited vertices, active frogs prioritized by Type 2 status (`popNextActive`), and
   step counts per vertex, proving that finite termination (`active = []`) precludes infinite
   survival (`not_mem_frogSurvives_of_active_eq_nil`).
2. **Uniform-$[0, 1]$ step decoding and Type 2-first neighbor ordering (`decodeStep`,
   `neighborOrder`)**: partitions $[0, 1]$ into survival/death and $d + 1$ equal-length bins
   ordered by Type 2 neighbors, Type 1 neighbors, and unvisited neighbors, pushing `unif01Measure`
   forward to `stepMeasure d p` (`map_decodeStep_eq`).
3. **Coupling domination and almost-sure termination (`fmbpCounts_uExploreStep_le`,
   `uExploreTraj_ae_eventually_empty`)**: proves step-by-step and inductive domination of the
   exploration Type 1 / total active counts by `ttbpTraj`, yielding almost-sure finite
   termination when $0 \le p \le \mathrm{theoremLowerBound}\,d$ ($d \ge 2$).

## Main declarations

- `Papers.arxiv_2206_13695.ExploreState`, `Papers.arxiv_2206_13695.ExploreState.used`,
  `Papers.arxiv_2206_13695.initExploreState`, `Papers.arxiv_2206_13695.popNextActive`,
  `Papers.arxiv_2206_13695.exploreStepWith`, `Papers.arxiv_2206_13695.exploreTraj`,
  `Papers.arxiv_2206_13695.not_mem_frogSurvives_of_active_eq_nil`: sequential exploration
  process on `FrogSample d` and finite-termination criterion.
- `Papers.arxiv_2206_13695.intervalBin`, `Papers.arxiv_2206_13695.decodeStep`,
  `Papers.arxiv_2206_13695.measurable_decodeStep`,
  `Papers.arxiv_2206_13695.map_decodeStep_eq`,
  `Papers.arxiv_2206_13695.neighborOrder`: measure-preserving step decoder and Type 2-first
  neighbor ordering.
- `Papers.arxiv_2206_13695.fmbpCounts`, `Papers.arxiv_2206_13695.uExploreTraj`,
  `Papers.arxiv_2206_13695.uExploreTraj_ae_eventually_empty`: uniform-driven exploration
  trajectory and almost-sure finite termination for $0 \le p \le \mathrm{theoremLowerBound}\,d$.

## Source correspondence

`arxiv.tex`:
- Subsections 2.2–2.3:
  `Papers.arxiv_2206_13695.ExploreState`, `Papers.arxiv_2206_13695.popNextActive`,
  `Papers.arxiv_2206_13695.exploreTraj`, `Papers.arxiv_2206_13695.decodeStep`,
  `Papers.arxiv_2206_13695.neighborOrder`, `Papers.arxiv_2206_13695.uExploreTraj`,
  `Papers.arxiv_2206_13695.uExploreTraj_ae_eventually_empty`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set SimpleGraph
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2206_13695

/-! ### Sequential exploration and uniform-driven coupling -/

section ExplorationAndLowerBound

instance instCountableRegularTreeBranch (d : ℕ) : Countable (RegularTreeBranch d) :=
  Function.Injective.countable (f := fun v : RegularTreeBranch d ↦
    match v with
    | .base => none
    | .branch j l => some (j, l)) fun a b h ↦ by
    cases a <;> cases b <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
    · rfl
    · rcases h with ⟨rfl, rfl⟩; rfl

/-- Finite state of the sequential frog exploration on $\mathbb{T}_d$: visited vertex set,
queue of active `(frogOrigin, currentPos)` pairs, history of stepped frog origins, and count of
dead frogs. -/
@[ext]
structure ExploreState (d : ℕ) where
  /-- Set of vertices visited so far in the sequential exploration. -/
  visited : Finset (RegularTreeBranch d)
  /-- Queue of active `(frogOrigin, currentPos)` pairs awaiting moves. -/
  active : List (RegularTreeBranch d × RegularTreeBranch d)
  /-- History list recording each frog origin stepped so far. -/
  usedList : List (RegularTreeBranch d)
  /-- Total number of frogs that have died so far. -/
  deadCount : ℕ
deriving DecidableEq

/-- Number of jumps already consumed by the frog originating at `u`. -/
def ExploreState.used {d : ℕ} (st : ExploreState d) (u : RegularTreeBranch d) : ℕ :=
  st.usedList.count u

/-- Definitional unfolding of `ExploreState.used`. -/
theorem ExploreState.used_def {d : ℕ} (st : ExploreState d) (u : RegularTreeBranch d) :
    st.used u = st.usedList.count u :=
  rfl

instance instMeasurableSpaceExploreState (d : ℕ) : MeasurableSpace (ExploreState d) := ⊤

instance instMeasurableSingletonClassExploreState (d : ℕ) :
    MeasurableSingletonClass (ExploreState d) := ⟨fun _ ↦ trivial⟩

instance instCountableExploreState (d : ℕ) : Countable (ExploreState d) :=
  Function.Injective.countable (f := fun st : ExploreState d ↦
    (st.visited, st.active, st.usedList, st.deadCount)) fun a b h ↦ by
    cases a; cases b; simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl

/-- Initial exploration state with only the root `base` visited and its single frog active. -/
def initExploreState (d : ℕ) : ExploreState d :=
  ⟨{.base}, [(.base, .base)], [], 0⟩

/-- Definitional unfolding of `initExploreState`. -/
theorem initExploreState_def (d : ℕ) :
    initExploreState d = ⟨{.base}, [(.base, .base)], [], 0⟩ :=
  rfl

/-- Choose an active Type 2 frog if any exists in `st.active`; otherwise choose the head active
frog (Subsection 2.2–2.3 priority rule). -/
def popNextActive (d : ℕ) (st : ExploreState d) :
    Option ((RegularTreeBranch d × RegularTreeBranch d) ×
      List (RegularTreeBranch d × RegularTreeBranch d)) :=
  match st.active.find? (fun p ↦ decide (2 ≤ visitedDegree d st.visited p.2)) with
  | some p => some (p, st.active.erase p)
  | none =>
    match st.active with
    | [] => none
    | p :: rest => some (p, rest)

/-- Definitional unfolding of `popNextActive`. -/
theorem popNextActive_def (d : ℕ) (st : ExploreState d) :
    popNextActive d st =
      match st.active.find? (fun p ↦ decide (2 ≤ visitedDegree d st.visited p.2)) with
      | some p => some (p, st.active.erase p)
      | none =>
        match st.active with
        | [] => none
        | p :: rest => some (p, rest) :=
  rfl

/-- `popNextActive d st = none` if and only if `st.active = []`. -/
theorem popNextActive_eq_none_iff {d : ℕ} (st : ExploreState d) :
    popNextActive d st = none ↔ st.active = [] := by
  unfold popNextActive
  cases hfind : st.active.find? (fun p ↦ decide (2 ≤ visitedDegree d st.visited p.2)) <;>
    cases hact : st.active <;> simp_all

/-- Whenever `popNextActive d st = some (p, rest)`, `st.active` is a permutation of `p :: rest`. -/
theorem popNextActive_perm {d : ℕ} {st : ExploreState d}
    {p : RegularTreeBranch d × RegularTreeBranch d}
    {rest : List (RegularTreeBranch d × RegularTreeBranch d)}
    (hpop : popNextActive d st = some (p, rest)) :
    st.active.Perm (p :: rest) := by
  unfold popNextActive at hpop
  cases hfind : st.active.find? (fun q ↦ decide (2 ≤ visitedDegree d st.visited q.2)) with
  | some p' =>
    rw [hfind] at hpop; simp only [Option.some.injEq, Prod.mk.injEq] at hpop
    rcases hpop with ⟨rfl, rfl⟩
    exact List.perm_cons_erase (List.mem_of_find?_eq_some hfind)
  | none =>
    rw [hfind] at hpop
    cases hact : st.active with
    | nil => rw [hact] at hpop; simp at hpop
    | cons q qs =>
      rw [hact] at hpop; simp only [Option.some.injEq, Prod.mk.injEq] at hpop
      rcases hpop with ⟨rfl, rfl⟩; exact List.Perm.refl _

/-- Single-step state transition of the sequential exploration given popped active frog `p`,
remaining queue `rest`, and step outcome `out`. -/
def exploreStepWith (d : ℕ) (st : ExploreState d)
    (p : RegularTreeBranch d × RegularTreeBranch d)
    (rest : List (RegularTreeBranch d × RegularTreeBranch d))
    (out : StepOutcome d) : ExploreState d :=
  let usedList' := p.1 :: st.usedList
  if out.1 then
    let w := stepNeighbor d p.2 out.2
    if w ∈ st.visited then
      ⟨st.visited, (p.1, w) :: rest, usedList', st.deadCount⟩
    else
      ⟨insert w st.visited, (p.1, w) :: (w, w) :: rest, usedList', st.deadCount⟩
  else
    ⟨st.visited, rest, usedList', st.deadCount + 1⟩

/-- Definitional unfolding of `exploreStepWith`. -/
theorem exploreStepWith_def (d : ℕ) (st : ExploreState d)
    (p : RegularTreeBranch d × RegularTreeBranch d)
    (rest : List (RegularTreeBranch d × RegularTreeBranch d))
    (out : StepOutcome d) :
    exploreStepWith d st p rest out =
      let usedList' := p.1 :: st.usedList
      if out.1 then
        let w := stepNeighbor d p.2 out.2
        if w ∈ st.visited then
          ⟨st.visited, (p.1, w) :: rest, usedList', st.deadCount⟩
        else
          ⟨insert w st.visited, (p.1, w) :: (w, w) :: rest, usedList', st.deadCount⟩
      else
        ⟨st.visited, rest, usedList', st.deadCount + 1⟩ :=
  rfl

/-- Sequential exploration trajectory on a sample configuration `ω : FrogSample d`. -/
def exploreTraj (d : ℕ) (ω : FrogSample d) : ℕ → ExploreState d
  | 0 => initExploreState d
  | n + 1 =>
    let st := exploreTraj d ω n
    match popNextActive d st with
    | none => st
    | some (p, rest) => exploreStepWith d st p rest (ω p.1 (st.used p.1))

/-- Initial state of `exploreTraj`. -/
@[simp]
theorem exploreTraj_zero (d : ℕ) (ω : FrogSample d) :
    exploreTraj d ω 0 = initExploreState d := rfl

/-- Step recurrence of `exploreTraj`. -/
@[simp]
theorem exploreTraj_succ (d : ℕ) (ω : FrogSample d) (n : ℕ) :
    exploreTraj d ω (n + 1) =
      let st := exploreTraj d ω n
      match popNextActive d st with
      | none => st
      | some (p, rest) => exploreStepWith d st p rest (ω p.1 (st.used p.1)) := rfl

private def ExploreInv (d : ℕ) (ω : FrogSample d) (st : ExploreState d) : Prop :=
  IsRootedSubtree d st.visited ∧
  (st.active.map Prod.fst).Nodup ∧
  (∀ p ∈ st.active, p.1 ∈ st.visited ∧ p.2 ∈ st.visited ∧
    frogWalkPos d ω p.1 (st.used p.1) = p.2 ∧ frogAliveBefore d ω p.1 (st.used p.1) ∧
    ∀ m ≤ st.used p.1, frogWalkPos d ω p.1 m ∈ st.visited) ∧
  (∀ u ∈ st.visited,
    (∃ p ∈ st.active, p.1 = u) ∨
      (0 < st.used u ∧ (ω u (st.used u - 1)).1 = false ∧
        ∀ m ≤ st.used u - 1, frogWalkPos d ω u m ∈ st.visited)) ∧
  (∀ u ∉ st.visited, st.used u = 0)

private lemma exploreInv_traj (d : ℕ) (ω : FrogSample d) (n : ℕ) :
    ExploreInv d ω (exploreTraj d ω n) := by
  induction n with
  | zero =>
    refine ⟨isRootedSubtree_singleton_base d, List.nodup_singleton _, ?_, ?_, fun _ _ ↦ rfl⟩
    · intro p hp; simp only [exploreTraj, initExploreState, List.mem_singleton] at hp; subst hp
      exact ⟨Finset.mem_singleton_self _, Finset.mem_singleton_self _, rfl,
        fun _ hm ↦ (Nat.not_lt_zero _ hm).elim, fun m hm ↦ by
          obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm; exact Finset.mem_singleton_self _⟩
    · intro u hu; simp only [exploreTraj, initExploreState, Finset.mem_singleton] at hu; subst hu
      exact Or.inl ⟨(.base, .base), List.mem_singleton.mpr rfl, rfl⟩
  | succ n ih =>
    simp only [exploreTraj]
    cases hpop : popNextActive d (exploreTraj d ω n) with
    | none => exact ih
    | some pr_rest =>
      rcases pr_rest with ⟨⟨u, v⟩, rest⟩
      rcases ih with ⟨hsub, hnodup, hact_inv, hvis_inv, hunused⟩
      have hperm := popNextActive_perm hpop
      rw [(hperm.map Prod.fst).nodup_iff, List.map_cons, List.nodup_cons] at hnodup
      obtain ⟨hu_vis, hv_vis, hpos_u, halive_u, hhist_u⟩ :=
        hact_inv (u, v) (hperm.mem_iff.mpr (List.mem_cons.mpr (Or.inl rfl)))
      dsimp only at hu_vis hv_vis hpos_u halive_u hhist_u
      simp only [ExploreState.used] at hpos_u halive_u hhist_u hunused
      have hrest_inv := fun p hp ↦ hact_inv p (hperm.mem_iff.mpr (List.mem_cons_of_mem _ hp))
      have hu_not_rest : ∀ p ∈ rest, p.1 ≠ u := fun p hp hpu ↦
        hnodup.1 (List.mem_map.mpr ⟨p, hp, hpu⟩)
      have hused_self : ∀ l, ((u :: l).count u) = l.count u + 1 := fun _ ↦ by simp
      have hused_ne : ∀ {z} (l : List (RegularTreeBranch d)),
          z ≠ u → (u :: l).count z = l.count z := fun _ h ↦ by simp [h.symm]
      unfold exploreStepWith; dsimp only
      split_ifs with hsurv hw_mem
      · refine ⟨hsub, by simpa using hnodup, ?_, ?_, fun z hz ↦ by
          simp only [ExploreState.used, hused_ne _ (fun h ↦ hz (h ▸ hu_vis))]; exact hunused z hz⟩
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hp_rest
          · refine ⟨hu_vis, hw_mem, ?_, ?_, ?_⟩
            · simp only [ExploreState.used, hused_self, frogWalkPos_succ, hpos_u]
            · intro m hm; simp only [ExploreState.used, hused_self] at hm
              rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
              · exact halive_u m hlt
              · exact hsurv
            · intro m hm; simp only [ExploreState.used, hused_self] at hm
              rcases Nat.le_succ_iff.mp hm with hle | rfl
              · exact hhist_u m hle
              · simpa only [ExploreState.used, frogWalkPos_succ, hpos_u] using hw_mem
          · simp only [ExploreState.used, hused_ne _ (hu_not_rest p hp_rest)]
            exact hrest_inv p hp_rest
        · intro z hz
          rcases hvis_inv z hz with ⟨p, hp, hpz⟩ | hdead
          · rcases List.mem_cons.mp (hperm.mem_iff.mp hp) with rfl | hp_rest
            · exact Or.inl ⟨(u, stepNeighbor d v (ω u _).2),
                List.mem_cons.mpr (Or.inl rfl), hpz⟩
            · exact Or.inl ⟨p, List.mem_cons_of_mem _ hp_rest, hpz⟩
          · simp only [ExploreState.used] at hdead
            have hzu : z ≠ u := fun h ↦ by
              subst h; have := hdead.2.1; have := halive_u _ (Nat.sub_lt hdead.1 Nat.one_pos)
              simp_all
            simp only [ExploreState.used, hused_ne _ hzu]; exact Or.inr hdead
      · let w := stepNeighbor d v (ω u ((exploreTraj d ω n).used u)).2
        have hwu : w ≠ u := fun h ↦ hw_mem
          (Eq.subst (motive := fun x ↦ x ∈ (exploreTraj d ω n).visited) h.symm hu_vis)
        have hw_not_rest : ∀ p ∈ rest, p.1 ≠ w := fun p hp hpw ↦ by
          have h1 := (hrest_inv p hp).1; rw [hpw] at h1; exact hw_mem h1
        refine ⟨isRootedSubtree_insert_of_adj hsub hv_vis (stepNeighbor_adj d v _), ?_, ?_, ?_, ?_⟩
        · simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or]
          refine ⟨⟨Ne.symm hwu, hnodup.1⟩, ?_, hnodup.2⟩
          intro hmem; obtain ⟨p, hp, hpw⟩ := List.mem_map.mp hmem; exact hw_not_rest p hp hpw
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · refine ⟨Finset.mem_insert_of_mem hu_vis, Finset.mem_insert_self _ _, ?_, ?_, ?_⟩
            · simp only [ExploreState.used, hused_self, frogWalkPos_succ, hpos_u]
            · intro m hm; simp only [ExploreState.used, hused_self] at hm
              rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
              · exact halive_u m hlt
              · exact hsurv
            · intro m hm; simp only [ExploreState.used, hused_self] at hm
              rcases Nat.le_succ_iff.mp hm with hle | rfl
              · exact Finset.mem_insert_of_mem (hhist_u m hle)
              · simpa only [w, ExploreState.used, frogWalkPos_succ, hpos_u] using
                  Finset.mem_insert_self w _
          · rcases List.mem_cons.mp hp' with rfl | hp_rest
            · have huw : (u :: (exploreTraj d ω n).usedList).count w = 0 := by
                rw [hused_ne _ hwu]; exact hunused w hw_mem
              refine ⟨Finset.mem_insert_self _ _, Finset.mem_insert_self _ _,
                ?_, fun m hm ↦ ?_, fun m hm ↦ ?_⟩
              · change frogWalkPos d ω w ((u :: (exploreTraj d ω n).usedList).count w) = w
                rw [huw]; rfl
              · change m < (u :: (exploreTraj d ω n).usedList).count w at hm
                rw [huw] at hm; omega
              · change m ≤ (u :: (exploreTraj d ω n).usedList).count w at hm
                rw [huw] at hm
                obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm
                exact Finset.mem_insert_self _ _
            · obtain ⟨h1, h2, h3, h4, h5⟩ := hrest_inv p hp_rest
              simp only [ExploreState.used, hused_ne _ (hu_not_rest p hp_rest)]
              exact ⟨Finset.mem_insert_of_mem h1, Finset.mem_insert_of_mem h2, h3, h4,
                fun m hm ↦ Finset.mem_insert_of_mem (h5 m hm)⟩
        · intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hzT
          · exact Or.inl ⟨(w, w), List.mem_cons_of_mem _ (List.mem_cons.mpr (Or.inl rfl)), rfl⟩
          · rcases hvis_inv z hzT with ⟨p, hp, hpz⟩ | hdead
            · rcases List.mem_cons.mp (hperm.mem_iff.mp hp) with rfl | hp_rest
              · exact Or.inl ⟨(u, w), List.mem_cons.mpr (Or.inl rfl), hpz⟩
              · exact Or.inl ⟨p, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp_rest), hpz⟩
            · simp only [ExploreState.used] at hdead
              have hzu : z ≠ u := fun h ↦ by
                subst h; have := hdead.2.1; have := halive_u _ (Nat.sub_lt hdead.1 Nat.one_pos)
                simp_all
              simp only [ExploreState.used, hused_ne _ hzu]
              exact Or.inr ⟨hdead.1, hdead.2.1, fun m hm ↦
                Finset.mem_insert_of_mem (hdead.2.2 m hm)⟩
        · intro z hz; simp only [Finset.mem_insert, not_or] at hz
          simp only [ExploreState.used, hused_ne _ (fun h : z = u ↦ hz.2 (h ▸ hu_vis))]
          exact hunused z hz.2
      · refine ⟨hsub, hnodup.2, ?_, ?_, fun z hz ↦ by
          simp only [ExploreState.used, hused_ne _ (fun h ↦ hz (h ▸ hu_vis))]; exact hunused z hz⟩
        · intro p hp
          simp only [ExploreState.used, hused_ne _ (hu_not_rest p hp)]
          exact hrest_inv p hp
        · intro z hz
          by_cases hzu : z = u
          · subst hzu; simp only [ExploreState.used, hused_self, Nat.add_sub_cancel]
            exact Or.inr ⟨Nat.succ_pos _, Bool.eq_false_iff.mpr hsurv, hhist_u⟩
          · simp only [ExploreState.used, hused_ne _ hzu]
            rcases hvis_inv z hz with ⟨p, hp, hpz⟩ | hdead
            · rcases List.mem_cons.mp (hperm.mem_iff.mp hp) with rfl | hp_rest
              · exact (hzu hpz.symm).elim
              · exact Or.inl ⟨p, hp_rest, hpz⟩
            · exact Or.inr hdead

/-- If the sequential exploration queue becomes empty at some finite step `n`, then `ω` does not
survive (`ω ∉ FrogSurvives d`). -/
theorem not_mem_frogSurvives_of_active_eq_nil {d : ℕ} {ω : FrogSample d} {n : ℕ}
    (hempty : (exploreTraj d ω n).active = []) :
    ω ∉ FrogSurvives d := by
  rcases exploreInv_traj d ω n with ⟨hsub, _, _, hvis_inv, _⟩
  set T := (exploreTraj d ω n).visited
  have hclosed : ∀ u ∈ T, ∀ v, DirectVisits d ω u v → v ∈ T := by
    intro u hu v ⟨k, halive, hpos⟩
    rcases hvis_inv u hu with ⟨p, hp, _⟩ | ⟨_, hdie, hhist⟩
    · rw [hempty] at hp; cases hp
    · have hle : k ≤ (exploreTraj d ω n).used u - 1 := by
        by_contra hgt; have := halive _ (Nat.not_le.mp hgt); simp_all
      rw [← hpos]; exact hhist k hle
  have hsub_cluster : activatedCluster d ω ⊆ ↑T := by
    intro v hv; change Relation.ReflTransGen (DirectVisits d ω) .base v at hv
    induction hv with
    | refl => exact Finset.mem_coe.mpr hsub.1
    | tail _ hab ih => exact Finset.mem_coe.mpr (hclosed _ (Finset.mem_coe.mp ih) _ hab)
  intro hsurv; exact hsurv ((Finset.finite_toSet T).subset hsub_cluster)

/-- Subdivide `[a, b)` into `n + 1` equal-length subintervals and return the index in
`Fin (n + 1)` containing `r`. -/
def intervalBin : (n : ℕ) → ℝ → ℝ → ℝ → Fin (n + 1)
  | 0, _, _, _ => 0
  | n + 1, a, b, r =>
    let mid := a + (b - a) / ((n : ℝ) + 2)
    if r < mid then 0 else (intervalBin n mid b r).succ

private lemma intervalBin_eq_iff (n : ℕ) (a b r : ℝ) (hr : a ≤ r ∧ r < b) (k : Fin (n + 1)) :
    intervalBin n a b r = k ↔
      a + (k : ℝ) * (b - a) / ((n : ℝ) + 1) ≤ r ∧
        r < a + ((k : ℝ) + 1) * (b - a) / ((n : ℝ) + 1) := by
  induction n generalizing a b with
  | zero => fin_cases k; simp [intervalBin, hr.1, hr.2]
  | succ n ih =>
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
    let mid := a + (b - a) / ((n : ℝ) + 2)
    refine Fin.cases ?_ ?_ k
    · simp only [intervalBin, Fin.val_zero, CharP.cast_eq_zero, zero_mul, zero_div, add_zero,
        zero_add, one_mul, Nat.cast_add, Nat.cast_one]
      split_ifs with hlt
      · refine ⟨fun _ ↦ ⟨hr.1, ?_⟩, fun _ ↦ rfl⟩; convert hlt using 2; ring
      · refine ⟨fun h ↦ False.elim (Fin.succ_ne_zero _ h), fun h ↦ False.elim (hlt ?_)⟩
        convert h.2 using 2; ring
    · intro j
      simp only [intervalBin]
      split_ifs with hlt
      · refine ⟨fun h ↦ False.elim (Fin.succ_ne_zero _ h.symm), fun h ↦ False.elim ?_⟩
        have hle : a + (b - a) / ((n : ℝ) + 2) ≤
            a + ((j.succ : ℝ)) * (b - a) / ((n : ℝ) + 1 + 1) := by
          simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]
          have hjn : (0 : ℝ) ≤ j := Nat.cast_nonneg _
          have hba : 0 ≤ b - a := by linarith
          have hjb : 0 ≤ (j : ℝ) * (b - a) := mul_nonneg hjn hba
          rw [add_le_add_iff_left, div_le_div_iff₀ (by linarith) (by linarith)]
          nlinarith
        have h1 : a + ((j.succ : ℝ)) * (b - a) / ((n : ℝ) + 1 + 1) ≤ r := by
          simpa [Nat.cast_add, Nat.cast_one] using h.1
        linarith
      · rw [Fin.succ_inj, ih mid b ⟨not_lt.mp hlt, hr.2⟩ j]
        have hlo : mid + (j : ℝ) * (b - mid) / ((n : ℝ) + 1) =
            a + ((j.succ : ℝ)) * (b - a) / ((n + 1 : ℕ) + 1) := by
          simp only [mid, Fin.val_succ, Nat.cast_add, Nat.cast_one]; field_simp; ring
        have hhi : mid + ((j : ℝ) + 1) * (b - mid) / ((n : ℝ) + 1) =
            a + (((j.succ : ℝ)) + 1) * (b - a) / ((n + 1 : ℕ) + 1) := by
          simp only [mid, Fin.val_succ, Nat.cast_add, Nat.cast_one]; field_simp; ring
        rw [hlo, hhi]

private lemma measurable_intervalBin (n : ℕ) (a b : ℝ) :
    Measurable (intervalBin n a b) := by
  induction n generalizing a b with
  | zero => exact measurable_const
  | succ n ih =>
    exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
      measurable_const ((Measurable.of_discrete (f := Fin.succ)).comp (ih _ _))

private lemma unif01Measure_preimage_intervalBin (d : ℕ) {a b : ℝ} (ha0 : 0 ≤ a)
    (hab : a ≤ b) (hb1 : b ≤ 1) (k : Fin (d + 1)) :
    unif01Measure {r : ℝ | a ≤ r ∧ r < b ∧ intervalBin d a b r = k} =
      ENNReal.ofReal ((b - a) / ((d : ℝ) + 1)) := by
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hd1_ne : (d : ℝ) + 1 ≠ 0 := hd1_pos.ne'
  let a₀ : ℝ := a + (k : ℝ) * (b - a) / ((d : ℝ) + 1)
  let b₀ : ℝ := a + ((k : ℝ) + 1) * (b - a) / ((d : ℝ) + 1)
  have hk1_le : (k : ℝ) + 1 ≤ (d : ℝ) + 1 := by exact_mod_cast k.2
  have ha₀_ge : a ≤ a₀ := le_add_of_nonneg_right (by positivity)
  have ha₀_le_b₀ : a₀ ≤ b₀ := by
    simp only [a₀, b₀, add_le_add_iff_left]
    rw [div_le_div_iff₀ hd1_pos hd1_pos]; nlinarith [show 0 ≤ b - a by linarith]
  have hb₀_le_b : b₀ ≤ b := by
    simp only [b₀]
    have hdiv : ((k : ℝ) + 1) * (b - a) / ((d : ℝ) + 1) ≤ b - a := by
      rw [div_le_iff₀ hd1_pos]; nlinarith [sub_nonneg.mpr hab]
    linarith
  have hset : {r : ℝ | a ≤ r ∧ r < b ∧ intervalBin d a b r = k} = Ico a₀ b₀ := by
    ext r; simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    refine ⟨fun ⟨har, hrb, hbin⟩ ↦ (intervalBin_eq_iff d a b r ⟨har, hrb⟩ k).mp hbin, ?_⟩
    rintro ⟨ha₀r, hrb₀⟩
    have har : a ≤ r := ha₀_ge.trans ha₀r
    have hrb : r < b := lt_of_lt_of_le hrb₀ hb₀_le_b
    exact ⟨har, hrb, (intervalBin_eq_iff d a b r ⟨har, hrb⟩ k).mpr ⟨ha₀r, hrb₀⟩⟩
  have hinter : Ico a₀ b₀ ∩ Icc (0 : ℝ) 1 = Ico a₀ b₀ :=
    inter_eq_left.mpr fun _ hr ↦ ⟨ha0.trans (ha₀_ge.trans hr.1), hr.2.le.trans (hb₀_le_b.trans hb1)⟩
  rw [hset, unif01Measure_def, Measure.restrict_apply measurableSet_Ico, hinter, Real.volume_Ico]
  congr 1; simp only [a₀, b₀]; field_simp; ring

/-- Decode a uniform random variable `r ∈ [0, 1]` into a `StepOutcome d` using permutation
`perm : Equiv.Perm (Fin (d + 1))`. -/
def decodeStep (d : ℕ) (p : ℝ) (perm : Equiv.Perm (Fin (d + 1))) (r : ℝ) :
    StepOutcome d :=
  if r < p then (true, perm (intervalBin d 0 p r))
  else (false, perm (intervalBin d p 1 r))

/-- Definitional unfolding of `decodeStep`. -/
theorem decodeStep_def (d : ℕ) (p : ℝ) (perm : Equiv.Perm (Fin (d + 1))) (r : ℝ) :
    decodeStep d p perm r =
      if r < p then (true, perm (intervalBin d 0 p r))
      else (false, perm (intervalBin d p 1 r)) :=
  rfl

/-- `decodeStep d p perm` is Borel measurable. -/
theorem measurable_decodeStep (d : ℕ) (p : ℝ) (perm : Equiv.Perm (Fin (d + 1))) :
    Measurable (decodeStep d p perm) :=
  Measurable.ite (measurableSet_lt measurable_id measurable_const)
    (measurable_const.prodMk
      ((Measurable.of_discrete (f := (perm : Fin (d + 1) → Fin (d + 1)))).comp
        (measurable_intervalBin d 0 p)))
    (measurable_const.prodMk
      ((Measurable.of_discrete (f := (perm : Fin (d + 1) → Fin (d + 1)))).comp
        (measurable_intervalBin d p 1)))

/-- Pushing `unif01Measure` forward along `decodeStep d p perm` produces `stepMeasure d p`
for every permutation `perm` and $p \in [0, 1]$. -/
theorem map_decodeStep_eq {d : ℕ} {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)
    (perm : Equiv.Perm (Fin (d + 1))) :
    unif01Measure.map (decodeStep d p perm) = stepMeasure d p := by
  refine Measure.ext_of_singleton fun out ↦ ?_
  rw [Measure.map_apply (measurable_decodeStep d p perm) (measurableSet_singleton out)]
  rcases out with ⟨b, j⟩
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hstep_val : stepMeasure d p {(b, j)} =
      ENNReal.ofReal ((if b then p else 1 - p) / ((d : ℝ) + 1)) := by
    have hsing : ({(b, j)} : Set (StepOutcome d)) =
        ({b} : Set Bool) ×ˢ ({j} : Set (Fin (d + 1))) := by
      ext x; simp [Prod.ext_iff]
    rw [hsing, stepMeasure_def, Measure.prod_prod]
    cases b
    · have h0 : (bernoulliMeasure true false ⟨clampUnit p, clampUnit_mem_Icc p⟩) {false} *
          (uniformOn (Set.univ : Set (Fin (d + 1)))) {j} =
          ENNReal.ofReal (1 - p) * ((d : ℝ≥0∞) + 1)⁻¹ := by
        rw [← Finset.coe_univ, Finset.uniformOn_coe_finset_apply_singleton]
        simp [← ENNReal.ofReal_coe_nnreal, unitInterval.coe_symm_eq, clampUnit_eq_self hp]
      rw [h0, ← ENNReal.ofReal_one, ← ENNReal.ofReal_natCast d,
        ← ENNReal.ofReal_add (Nat.cast_nonneg d) zero_le_one,
        ← ENNReal.ofReal_inv_of_pos hd1_pos,
        ← ENNReal.ofReal_mul (sub_nonneg.mpr hp.2), ← div_eq_mul_inv]
      rfl
    · have h1 : (bernoulliMeasure true false ⟨clampUnit p, clampUnit_mem_Icc p⟩) {true} *
          (uniformOn (Set.univ : Set (Fin (d + 1)))) {j} =
          ENNReal.ofReal p * ((d : ℝ≥0∞) + 1)⁻¹ := by
        rw [← Finset.coe_univ, Finset.uniformOn_coe_finset_apply_singleton]
        simp [← ENNReal.ofReal_coe_nnreal, clampUnit_eq_self hp]
      rw [h1, ← ENNReal.ofReal_one, ← ENNReal.ofReal_natCast d,
        ← ENNReal.ofReal_add (Nat.cast_nonneg d) zero_le_one,
        ← ENNReal.ofReal_inv_of_pos hd1_pos,
        ← ENNReal.ofReal_mul hp.1, ← div_eq_mul_inv]
      rfl
  rw [hstep_val]
  set k : Fin (d + 1) := perm.symm j
  have hunif_ico : unif01Measure = volume.restrict (Ico (0 : ℝ) 1) := by
    rw [unif01Measure_def]; exact Measure.restrict_congr_set Ico_ae_eq_Icc.symm
  cases b
  · have hpre : decodeStep d p perm ⁻¹' {(false, j)} =
        {r : ℝ | p ≤ r ∧ r < 1 ∧ intervalBin d p 1 r = k} ∪
          {r : ℝ | 1 ≤ r ∧ intervalBin d p 1 r = k} := by
      ext r; simp only [Set.mem_preimage, Set.mem_singleton_iff, decodeStep,
        Set.mem_union, Set.mem_ofPred_eq]
      constructor
      · intro hstep; split_ifs at hstep with hlt
        · exact (Bool.false_ne_true (Prod.mk.inj hstep).1.symm).elim
        · rcases lt_or_ge r 1 with hr1 | hr1
          · exact Or.inl ⟨not_lt.mp hlt, hr1,
              perm.injective (by simpa [k] using (Prod.mk.inj hstep).2)⟩
          · exact Or.inr ⟨hr1, perm.injective (by simpa [k] using (Prod.mk.inj hstep).2)⟩
      · rintro (⟨hpr, _, hbin⟩ | ⟨hr1, hbin⟩)
        · rw [ite_eq_right (fun h : r < p ↦ not_lt.mpr hpr h), hbin]; simp [k]
        · rw [ite_eq_right (fun h : r < p ↦ not_lt.mpr (hp.2.trans hr1) h), hbin]; simp [k]
    have hnull : unif01Measure {r : ℝ | 1 ≤ r ∧ intervalBin d p 1 r = k} = 0 := by
      refine measure_mono_null (t := Ici (1 : ℝ)) (fun _ hr ↦ hr.1) ?_
      rw [hunif_ico, Measure.restrict_apply measurableSet_Ici]
      have hemp : Ici (1 : ℝ) ∩ Ico 0 1 = ∅ := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ico, Set.mem_empty_iff_false,
          iff_false, not_and]
        intro hx1 hx2; linarith
      rw [hemp, measure_empty]
    have hle_sum : unif01Measure (decodeStep d p perm ⁻¹' {(false, j)}) ≤
        unif01Measure {r : ℝ | p ≤ r ∧ r < 1 ∧ intervalBin d p 1 r = k} :=
      hpre ▸ (measure_union_le _ _).trans (by rw [hnull, add_zero])
    rw [le_antisymm hle_sum (measure_mono (hpre ▸ Set.subset_union_left)),
      unif01Measure_preimage_intervalBin d hp.1 hp.2 le_rfl k]
    simp
  · have hpre : decodeStep d p perm ⁻¹' {(true, j)} =
        {r : ℝ | 0 ≤ r ∧ r < p ∧ intervalBin d 0 p r = k} ∪
          {r : ℝ | r < 0 ∧ intervalBin d 0 p r = k} := by
      ext r; simp only [Set.mem_preimage, Set.mem_singleton_iff, decodeStep,
        Set.mem_union, Set.mem_ofPred_eq]
      constructor
      · intro hstep; split_ifs at hstep with hlt
        · rcases le_or_gt 0 r with hr0 | hr0
          · exact Or.inl ⟨hr0, hlt, perm.injective (by simpa [k] using (Prod.mk.inj hstep).2)⟩
          · exact Or.inr ⟨hr0, perm.injective (by simpa [k] using (Prod.mk.inj hstep).2)⟩
        · exact (Bool.false_ne_true (Prod.mk.inj hstep).1).elim
      · rintro (⟨_, hrp, hbin⟩ | ⟨hr0, hbin⟩)
        · rw [ite_eq_left hrp, hbin]; simp [k]
        · rw [ite_eq_left (lt_of_lt_of_le hr0 hp.1), hbin]; simp [k]
    have hnull : unif01Measure {r : ℝ | r < 0 ∧ intervalBin d 0 p r = k} = 0 := by
      refine measure_mono_null (t := Iio (0 : ℝ)) (fun _ hr ↦ hr.1) ?_
      rw [hunif_ico, Measure.restrict_apply measurableSet_Iio]
      have hemp : Iio (0 : ℝ) ∩ Ico 0 1 = ∅ := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ico, Set.mem_empty_iff_false,
          iff_false, not_and]
        intro hx1 hx2; linarith
      rw [hemp, measure_empty]
    have hle_sum : unif01Measure (decodeStep d p perm ⁻¹' {(true, j)}) ≤
        unif01Measure {r : ℝ | 0 ≤ r ∧ r < p ∧ intervalBin d 0 p r = k} :=
      hpre ▸ (measure_union_le _ _).trans (by rw [hnull, add_zero])
    rw [le_antisymm hle_sum (measure_mono (hpre ▸ Set.subset_union_left)),
      unif01Measure_preimage_intervalBin d le_rfl hp.1 hp.2 k]
    simp

/-- Neighbor indices `i : Fin (d + 1)` of `v` leading to Type 2 vertices in `T`
(visited vertices with at least two visited neighbors). -/
def typeTwoIdxSet (d : ℕ) (T : Finset (RegularTreeBranch d)) (v : RegularTreeBranch d) :
    Finset (Fin (d + 1)) :=
  Finset.univ.filter fun i ↦
    stepNeighbor d v i ∈ T ∧ 2 ≤ visitedDegree d T (stepNeighbor d v i)

/-- Neighbor indices `i : Fin (d + 1)` of `v` leading to Type 1 vertices in `T`
(visited tip vertices with exactly one visited neighbor). -/
def typeOneIdxSet (d : ℕ) (T : Finset (RegularTreeBranch d)) (v : RegularTreeBranch d) :
    Finset (Fin (d + 1)) :=
  Finset.univ.filter fun i ↦
    stepNeighbor d v i ∈ T ∧ visitedDegree d T (stepNeighbor d v i) = 1

/-- Neighbor indices `i : Fin (d + 1)` of `v` leading to unvisited vertices outside `T`. -/
def unvisitedIdxSet (d : ℕ) (T : Finset (RegularTreeBranch d)) (v : RegularTreeBranch d) :
    Finset (Fin (d + 1)) :=
  Finset.univ.filter fun i ↦ stepNeighbor d v i ∉ T

private lemma card_typeTwoIdxSet {d : ℕ} {T : Finset (RegularTreeBranch d)}
    {v : RegularTreeBranch d} :
    (typeTwoIdxSet d T v).card = typeTwoNeighborCount d T v := by
  rw [typeTwoNeighborCount_def, visitedNeighbors_def]
  unfold typeTwoIdxSet
  refine Finset.card_bij (fun i _ ↦ stepNeighbor d v i)
    (fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact ⟨⟨stepNeighbor_mem_neighbors d v i, hi.1⟩, hi.2⟩)
    (fun _ _ _ _ h ↦ stepNeighbor_injective d v h)
    (fun w hw ↦ by
      simp only [Finset.mem_filter] at hw
      obtain ⟨i, rfl, _⟩ := existsUnique_stepNeighbor_of_adj
        (mem_regularTreeBranchNeighbors.mp hw.1.1)
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw.1.2, hw.2⟩, rfl⟩)

private lemma card_typeOneIdxSet {d : ℕ} {T : Finset (RegularTreeBranch d)}
    {v : RegularTreeBranch d} :
    (typeOneIdxSet d T v).card = typeOneNeighborCount d T v := by
  rw [typeOneNeighborCount_def, visitedNeighbors_def]
  unfold typeOneIdxSet
  refine Finset.card_bij (fun i _ ↦ stepNeighbor d v i)
    (fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact ⟨⟨stepNeighbor_mem_neighbors d v i, hi.1⟩, hi.2⟩)
    (fun _ _ _ _ h ↦ stepNeighbor_injective d v h)
    (fun w hw ↦ by
      simp only [Finset.mem_filter] at hw
      obtain ⟨i, rfl, _⟩ := existsUnique_stepNeighbor_of_adj
        (mem_regularTreeBranchNeighbors.mp hw.1.1)
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw.1.2, hw.2⟩, rfl⟩)

private lemma idxSets_card_sum {d : ℕ} {T : Finset (RegularTreeBranch d)}
    (hT : IsRootedSubtree d T) (hcard : 2 ≤ T.card) (v : RegularTreeBranch d) :
    (typeTwoIdxSet d T v).card + (typeOneIdxSet d T v).card + (unvisitedIdxSet d T v).card =
      d + 1 := by
  have hd21 : Disjoint (typeTwoIdxSet d T v) (typeOneIdxSet d T v) :=
    Finset.disjoint_left.mpr fun i hi1 hi2 ↦ by
      simp only [typeTwoIdxSet, typeOneIdxSet, Finset.mem_filter] at hi1 hi2; omega
  have hd210 : Disjoint (typeTwoIdxSet d T v ∪ typeOneIdxSet d T v) (unvisitedIdxSet d T v) :=
    Finset.disjoint_left.mpr fun i hi12 hi3 ↦ by
      simp only [Finset.mem_union, typeTwoIdxSet, typeOneIdxSet, unvisitedIdxSet,
        Finset.mem_filter] at hi12 hi3
      rcases hi12 with h1 | h2
      · exact hi3.2 h1.2.1
      · exact hi3.2 h2.2.1
  have huniv : typeTwoIdxSet d T v ∪ typeOneIdxSet d T v ∪ unvisitedIdxSet d T v = Finset.univ := by
    ext i; simp only [Finset.mem_union, typeTwoIdxSet, typeOneIdxSet, unvisitedIdxSet,
      Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    by_cases hmem : stepNeighbor d v i ∈ T
    · have hge1 := one_le_visitedDegree_of_isRootedSubtree hT hcard hmem
      by_cases hge2 : 2 ≤ visitedDegree d T (stepNeighbor d v i)
      · exact Or.inl (Or.inl ⟨hmem, hge2⟩)
      · exact Or.inl (Or.inr ⟨hmem, by omega⟩)
    · exact Or.inr hmem
  rw [← Finset.card_union_of_disjoint hd21, ← Finset.card_union_of_disjoint hd210, huniv,
    Finset.card_univ, Fintype.card_fin]

/-- Underlying function of `neighborOrder`, listing Type 2 neighbor indices, then Type 1
neighbor indices, then unvisited neighbor indices in increasing order. -/
def neighborOrderFn (d : ℕ) (T : Finset (RegularTreeBranch d))
    (v : RegularTreeBranch d) (r : Fin (d + 1)) : Fin (d + 1) :=
  let S₂ := typeTwoIdxSet d T v
  let S₁ := typeOneIdxSet d T v
  let S₀ := unvisitedIdxSet d T v
  if h2 : r.1 < S₂.card then (S₂.orderIsoOfFin rfl ⟨r.1, h2⟩).1
  else if h1 : r.1 < S₂.card + S₁.card then (S₁.orderIsoOfFin rfl ⟨r.1 - S₂.card, by omega⟩).1
  else if h0 : r.1 < S₂.card + S₁.card + S₀.card then
    (S₀.orderIsoOfFin rfl ⟨r.1 - (S₂.card + S₁.card), by omega⟩).1
  else r

/-- Permutation of `Fin (d + 1)` ordering the neighbors of `v` in `T` by Type 2 neighbors first,
Type 1 neighbors second, and unvisited neighbors last. -/
def neighborOrder (d : ℕ) (T : Finset (RegularTreeBranch d))
    (v : RegularTreeBranch d) : Equiv.Perm (Fin (d + 1)) :=
  if hsum : (typeTwoIdxSet d T v).card + (typeOneIdxSet d T v).card +
      (unvisitedIdxSet d T v).card = d + 1 then
    Equiv.ofBijective (neighborOrderFn d T v) (Finite.injective_iff_bijective.mp fun r₁ r₂ h ↦ by
      let S₂ := typeTwoIdxSet d T v
      let S₁ := typeOneIdxSet d T v
      let S₀ := unvisitedIdxSet d T v
      have hsum' : S₂.card + S₁.card + S₀.card = d + 1 := hsum
      have hdisj21 : ∀ x, x ∈ S₂ → x ∈ S₁ → False := fun x h1 h2 ↦ by
        simp only [S₂, S₁, typeTwoIdxSet, typeOneIdxSet, Finset.mem_filter] at h1 h2; omega
      have hdisj20 : ∀ x, x ∈ S₂ → x ∈ S₀ → False := fun x h1 h0 ↦ by
        simp only [S₂, S₀, typeTwoIdxSet, unvisitedIdxSet, Finset.mem_filter] at h1 h0
        exact h0.2 h1.2.1
      have hdisj10 : ∀ x, x ∈ S₁ → x ∈ S₀ → False := fun x h1 h0 ↦ by
        simp only [S₁, S₀, typeOneIdxSet, unvisitedIdxSet, Finset.mem_filter] at h1 h0
        exact h0.2 h1.2.1
      have hval2 : ∀ {r : Fin (d + 1)} (hr : r.1 < S₂.card),
          neighborOrderFn d T v r = (S₂.orderIsoOfFin rfl ⟨r.1, hr⟩).1 := fun hr ↦
        dite_eq_left hr
      have hval1 : ∀ {r : Fin (d + 1)} (hge : ¬ r.1 < S₂.card) (hr : r.1 < S₂.card + S₁.card),
          neighborOrderFn d T v r =
            (S₁.orderIsoOfFin rfl ⟨r.1 - S₂.card, by
              have hrlt : r.1 < d + 1 := r.2; have := hsum'; omega⟩).1 :=
        fun hge hr ↦ (dite_eq_right hge).trans (dite_eq_left hr)
      have hval0 : ∀ {r : Fin (d + 1)} (hge : ¬ r.1 < S₂.card + S₁.card),
          neighborOrderFn d T v r =
            (S₀.orderIsoOfFin rfl ⟨r.1 - (S₂.card + S₁.card), by
              have hrlt : r.1 < S₂.card + S₁.card + S₀.card := by convert r.2 using 1
              omega⟩).1 :=
        fun {r} hge ↦
          have hrlt : r.1 < S₂.card + S₁.card + S₀.card := by convert r.2 using 1
          (dite_eq_right (fun hlt2 : r.1 < S₂.card ↦
            hge (Nat.lt_of_lt_of_le hlt2 (Nat.le_add_right _ _)))).trans
            ((dite_eq_right hge).trans (dite_eq_left hrlt))
      have hr1_lt := r₁.2
      have hr2_lt := r₂.2
      by_cases h2a : r₁.1 < S₂.card <;> by_cases h2b : r₂.1 < S₂.card
      · rw [hval2 h2a, hval2 h2b] at h
        exact Fin.ext (Fin.mk.inj ((S₂.orderIsoOfFin rfl).injective (Subtype.ext h)))
      · have m1 := (S₂.orderIsoOfFin rfl ⟨r₁.1, h2a⟩).2
        rw [hval2 h2a] at h
        by_cases h1b : r₂.1 < S₂.card + S₁.card
        · rw [hval1 h2b h1b] at h; exact (hdisj21 _ m1 (h ▸ (S₁.orderIsoOfFin rfl _).2)).elim
        · rw [hval0 h1b] at h; exact (hdisj20 _ m1 (h ▸ (S₀.orderIsoOfFin rfl _).2)).elim
      · have m2 := (S₂.orderIsoOfFin rfl ⟨r₂.1, h2b⟩).2
        rw [hval2 h2b] at h
        by_cases h1a : r₁.1 < S₂.card + S₁.card
        · rw [hval1 h2a h1a] at h; exact (hdisj21 _ m2 (h.symm ▸ (S₁.orderIsoOfFin rfl _).2)).elim
        · rw [hval0 h1a] at h; exact (hdisj20 _ m2 (h.symm ▸ (S₀.orderIsoOfFin rfl _).2)).elim
      · by_cases h1a : r₁.1 < S₂.card + S₁.card <;> by_cases h1b : r₂.1 < S₂.card + S₁.card
        · rw [hval1 h2a h1a, hval1 h2b h1b] at h
          have hsub : r₁.1 - S₂.card = r₂.1 - S₂.card :=
            Fin.mk.inj ((S₁.orderIsoOfFin rfl).injective (Subtype.ext h))
          exact Fin.ext (by omega)
        · rw [hval1 h2a h1a, hval0 h1b] at h
          exact (hdisj10 _ (S₁.orderIsoOfFin rfl _).2 (h ▸ (S₀.orderIsoOfFin rfl _).2)).elim
        · rw [hval0 h1a, hval1 h2b h1b] at h
          exact (hdisj10 _ (S₁.orderIsoOfFin rfl _).2 (h.symm ▸ (S₀.orderIsoOfFin rfl _).2)).elim
        · rw [hval0 h1a, hval0 h1b] at h
          have hsub : r₁.1 - (S₂.card + S₁.card) = r₂.1 - (S₂.card + S₁.card) :=
            Fin.mk.inj ((S₀.orderIsoOfFin rfl).injective (Subtype.ext h))
          exact Fin.ext (by omega))
  else Equiv.refl _

private lemma neighborOrder_spec {d : ℕ} {T : Finset (RegularTreeBranch d)}
    (hT : IsRootedSubtree d T) (hcard : 2 ≤ T.card) {v : RegularTreeBranch d}
    (r : Fin (d + 1)) :
    (r.1 < typeTwoNeighborCount d T v →
      stepNeighbor d v (neighborOrder d T v r) ∈ T ∧
        2 ≤ visitedDegree d T (stepNeighbor d v (neighborOrder d T v r))) ∧
    (typeTwoNeighborCount d T v ≤ r.1 ∧
      r.1 < typeTwoNeighborCount d T v + typeOneNeighborCount d T v →
      stepNeighbor d v (neighborOrder d T v r) ∈ T ∧
        visitedDegree d T (stepNeighbor d v (neighborOrder d T v r)) = 1) ∧
    (typeTwoNeighborCount d T v + typeOneNeighborCount d T v ≤ r.1 →
      stepNeighbor d v (neighborOrder d T v r) ∉ T) := by
  have hsum := idxSets_card_sum hT hcard v
  have hr_lt := r.2
  have happ : neighborOrder d T v r = neighborOrderFn d T v r := by
    simp only [neighborOrder, dite_eq_left hsum, Equiv.ofBijective_apply]
  rw [happ, ← card_typeTwoIdxSet, ← card_typeOneIdxSet]
  refine ⟨fun hr ↦ ?_, fun ⟨hge, hlt⟩ ↦ ?_, fun hge ↦ ?_⟩
  · have hfn : neighborOrderFn d T v r = ((typeTwoIdxSet d T v).orderIsoOfFin rfl ⟨r.1, hr⟩).1 :=
      dite_eq_left hr
    have hmem := ((typeTwoIdxSet d T v).orderIsoOfFin rfl ⟨r.1, hr⟩).2
    rw [hfn]; simp only [typeTwoIdxSet, Finset.mem_filter] at hmem; exact hmem.2
  · have hfn : neighborOrderFn d T v r =
        ((typeOneIdxSet d T v).orderIsoOfFin rfl ⟨r.1 - (typeTwoIdxSet d T v).card, by omega⟩).1 :=
      (dite_eq_right (by omega)).trans (dite_eq_left hlt)
    have hmem :=
      ((typeOneIdxSet d T v).orderIsoOfFin rfl ⟨r.1 - (typeTwoIdxSet d T v).card, by omega⟩).2
    rw [hfn]; simp only [typeOneIdxSet, Finset.mem_filter] at hmem; exact hmem.2
  · have h0 : r.1 < (typeTwoIdxSet d T v).card + (typeOneIdxSet d T v).card +
        (unvisitedIdxSet d T v).card := by omega
    have hfn : neighborOrderFn d T v r =
        ((unvisitedIdxSet d T v).orderIsoOfFin rfl
          ⟨r.1 - ((typeTwoIdxSet d T v).card + (typeOneIdxSet d T v).card), by omega⟩).1 :=
      (dite_eq_right (by omega)).trans ((dite_eq_right (by omega)).trans (dite_eq_left h0))
    have hmem := ((unvisitedIdxSet d T v).orderIsoOfFin rfl
      ⟨r.1 - ((typeTwoIdxSet d T v).card + (typeOneIdxSet d T v).card), by omega⟩).2
    rw [hfn]; simp only [unvisitedIdxSet, Finset.mem_filter] at hmem; exact hmem.2

private def fmbpCounts (d : ℕ) (st : ExploreState d) : ℕ × ℕ :=
  ((st.active.filter (fun p ↦ decide (visitedDegree d st.visited p.2 = 1))).length,
   (st.active.filter (fun p ↦ decide (2 ≤ visitedDegree d st.visited p.2))).length)

private lemma fmbpCounts_perm {d : ℕ} {T : Finset (RegularTreeBranch d)}
    {l₁ l₂ : List (RegularTreeBranch d × RegularTreeBranch d)} (hperm : l₁.Perm l₂)
    (u1 u2 : List (RegularTreeBranch d)) (dc1 dc2 : ℕ) :
    fmbpCounts d ⟨T, l₁, u1, dc1⟩ = fmbpCounts d ⟨T, l₂, u2, dc2⟩ :=
  Prod.ext (hperm.filter _).length_eq (hperm.filter _).length_eq

private lemma popNextActive_typeTwo_priority {d : ℕ} {st : ExploreState d}
    {p : RegularTreeBranch d × RegularTreeBranch d}
    {rest : List (RegularTreeBranch d × RegularTreeBranch d)}
    (hpop : popNextActive d st = some (p, rest))
    (hnot2 : ¬ 2 ≤ visitedDegree d st.visited p.2) :
    (fmbpCounts d st).2 = 0 := by
  unfold popNextActive at hpop
  cases hfind : st.active.find? (fun q ↦ decide (2 ≤ visitedDegree d st.visited q.2)) with
  | some p' =>
    have hdec := List.find?_some hfind
    rw [hfind] at hpop; simp only [Option.some.injEq, Prod.mk.injEq] at hpop
    rcases hpop with ⟨rfl, _⟩; simp at hdec; omega
  | none =>
    have hall := List.find?_eq_none.mp hfind
    simp only [fmbpCounts, List.length_eq_zero_iff, List.filter_eq_nil_iff, decide_eq_true_eq]
    intro q hq hge2
    have hq_f := hall q hq
    simp only [decide_eq_true_eq] at hq_f
    exact hq_f hge2

private lemma fmbpCounts_sum_eq_length {d : ℕ} {st : ExploreState d}
    (hT : IsRootedSubtree d st.visited) (hcard : 2 ≤ st.visited.card)
    (hact : ∀ p ∈ st.active, p.2 ∈ st.visited) :
    (fmbpCounts d st).1 + (fmbpCounts d st).2 = st.active.length := by
  rcases st with ⟨visited, active, usedList, deadCount⟩
  dsimp only at hT hcard hact ⊢
  unfold fmbpCounts
  induction active with
  | nil => simp
  | cons p rest ih =>
    have hp : p.2 ∈ visited := hact p (List.mem_cons.mpr (Or.inl rfl))
    have hdeg1 := one_le_visitedDegree_of_isRootedSubtree hT hcard hp
    have ih' := ih (fun q hq ↦ hact q (List.mem_cons_of_mem _ hq))
    dsimp only at ih'
    simp only [List.filter_cons, List.length_cons]
    split_ifs <;> simp only [List.length_cons, decide_eq_true_eq] at * <;> omega

/-- Sequential exploration trajectory driven by a sequence of uniform $[0, 1]$ variables
`U : ℕ → ℝ` using `decodeStep` and `neighborOrder`. -/
def uExploreTraj (d : ℕ) (p : ℝ) (U : ℕ → ℝ) : ℕ → ExploreState d
  | 0 => initExploreState d
  | n + 1 =>
    let st := uExploreTraj d p U n
    match popNextActive d st with
    | none => st
    | some (pr, rest) =>
      exploreStepWith d st pr rest (decodeStep d p (neighborOrder d st.visited pr.2) (U (n + 1)))

/-- Initial state of `uExploreTraj`. -/
@[simp]
theorem uExploreTraj_zero (d : ℕ) (p : ℝ) (U : ℕ → ℝ) :
    uExploreTraj d p U 0 = initExploreState d := rfl

/-- Step recurrence of `uExploreTraj`. -/
@[simp]
theorem uExploreTraj_succ (d : ℕ) (p : ℝ) (U : ℕ → ℝ) (n : ℕ) :
    uExploreTraj d p U (n + 1) =
      let st := uExploreTraj d p U n
      match popNextActive d st with
      | none => st
      | some (pr, rest) =>
        exploreStepWith d st pr rest
          (decodeStep d p (neighborOrder d st.visited pr.2) (U (n + 1))) :=
  rfl

private lemma uExploreTraj_inv (d : ℕ) (p : ℝ) (U : ℕ → ℝ) (n : ℕ) :
    IsRootedSubtree d (uExploreTraj d p U n).visited ∧
      (uExploreTraj d p U n).active.length + (uExploreTraj d p U n).deadCount =
        (uExploreTraj d p U n).visited.card ∧
      (∀ q ∈ (uExploreTraj d p U n).active, q.2 ∈ (uExploreTraj d p U n).visited) ∧
      (uExploreTraj d p U n).visited.card ≤ (uExploreTraj d p U (n + 1)).visited.card := by
  have hstep_inv : ∀ m,
      IsRootedSubtree d (uExploreTraj d p U m).visited ∧
      (uExploreTraj d p U m).active.length + (uExploreTraj d p U m).deadCount =
        (uExploreTraj d p U m).visited.card ∧
      ∀ q ∈ (uExploreTraj d p U m).active, q.2 ∈ (uExploreTraj d p U m).visited := by
    intro m; induction m with
    | zero =>
      refine ⟨isRootedSubtree_singleton_base d, rfl, fun q hq ↦ ?_⟩
      simp only [uExploreTraj, initExploreState, List.mem_singleton] at hq
      subst hq; exact Finset.mem_singleton_self _
    | succ m ih =>
      rcases ih with ⟨hsub, hcard, hact⟩; simp only [uExploreTraj]
      cases hpop : popNextActive d (uExploreTraj d p U m) with
      | none => exact ⟨hsub, hcard, hact⟩
      | some pr_rest =>
        rcases pr_rest with ⟨⟨u, v⟩, rest⟩
        have hperm := popNextActive_perm hpop
        rw [hperm.length_eq, List.length_cons] at hcard
        have hv := hact (u, v) (hperm.mem_iff.mpr (List.mem_cons.mpr (Or.inl rfl)))
        have hrest_v := fun q hq ↦ hact q (hperm.mem_iff.mpr (List.mem_cons_of_mem _ hq))
        unfold exploreStepWith; dsimp only
        split_ifs with hsurv hw_mem
        · exact ⟨hsub, by simpa using hcard, fun q hq ↦ by
            rcases List.mem_cons.mp hq with rfl | hq_rest
            · exact hw_mem
            · exact hrest_v q hq_rest⟩
        · exact ⟨isRootedSubtree_insert_of_adj hsub hv (stepNeighbor_adj d v _),
            by simp only [List.length_cons, Finset.card_insert_of_notMem hw_mem]; omega,
            fun q hq ↦ by
              rcases List.mem_cons.mp hq with rfl | hq'
              · exact Finset.mem_insert_self _ _
              · rcases List.mem_cons.mp hq' with rfl | hq_rest
                · exact Finset.mem_insert_self _ _
                · exact Finset.mem_insert_of_mem (hrest_v q hq_rest)⟩
        · exact ⟨hsub, by dsimp only; omega, hrest_v⟩
  refine ⟨(hstep_inv n).1, (hstep_inv n).2.1, (hstep_inv n).2.2, ?_⟩
  simp only [uExploreTraj]
  cases popNextActive d (uExploreTraj d p U n) with
  | none => exact le_rfl
  | some _ => unfold exploreStepWith; dsimp only; split_ifs
              · exact le_rfl
              · exact Finset.card_le_card (Finset.subset_insert _ _)
              · exact le_rfl

private lemma uExploreTraj_card_mono {d : ℕ} {p : ℝ} {U : ℕ → ℝ} {m n : ℕ} (hmn : m ≤ n) :
    (uExploreTraj d p U m).visited.card ≤ (uExploreTraj d p U n).visited.card := by
  induction hmn with
  | refl => exact le_rfl
  | @step k _ ih => exact ih.trans (uExploreTraj_inv d p U k).2.2.2

private lemma filter_deg_insert_le {d : ℕ} {T : Finset (RegularTreeBranch d)}
    (hT : IsRootedSubtree d T) (hcard : 2 ≤ T.card) (w : RegularTreeBranch d)
    (l : List (RegularTreeBranch d × RegularTreeBranch d))
    (hl : ∀ q ∈ l, q.2 ∈ T) :
    (l.filter (fun q ↦ decide (visitedDegree d (insert w T) q.2 = 1))).length ≤
      (l.filter (fun q ↦ decide (visitedDegree d T q.2 = 1))).length := by
  induction l with
  | nil => simp
  | cons q rest ih =>
    have hqT := hl q (List.mem_cons.mpr (Or.inl rfl))
    have ih' := ih (fun x hx ↦ hl x (List.mem_cons_of_mem _ hx))
    have hdeg1 : 1 ≤ visitedDegree d T q.2 :=
      one_le_visitedDegree_of_isRootedSubtree hT hcard hqT
    have hmono : visitedDegree d T q.2 ≤ visitedDegree d (insert w T) q.2 := by
      simp only [visitedDegree_def, visitedNeighbors_def]
      exact Finset.card_le_card (Finset.subset_iff.mpr fun _ hx ↦ by
        simp only [Finset.mem_filter] at hx ⊢
        exact ⟨hx.1, Finset.mem_insert_of_mem hx.2⟩)
    by_cases h1 : visitedDegree d (insert w T) q.2 = 1 <;>
      by_cases h2 : visitedDegree d T q.2 = 1
    · simp only [List.filter_cons, h1, h2, decide_true, ↓reduceIte, List.length_cons]
      exact Nat.add_le_add_right ih' 1
    · omega
    · simp only [List.filter_cons, h1, h2, decide_true, decide_false,
        Bool.false_eq_true, ↓reduceIte, List.length_cons]
      omega
    · simp only [List.filter_cons, h1, h2, decide_false,
        Bool.false_eq_true, ↓reduceIte]
      exact ih'

private lemma intervalBin_lt_of_lt {d : ℕ} {p r : ℝ} (hp0 : 0 ≤ p) (hr0 : 0 ≤ r) (hrp : r < p)
    {m : ℕ} (hm : (intervalBin d 0 p r).1 < m) :
    r < (m : ℝ) * p / ((d : ℝ) + 1) := by
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hiff := (intervalBin_eq_iff d 0 p r ⟨hr0, hrp⟩ (intervalBin d 0 p r)).mp rfl
  have hiff2 : r < (((intervalBin d 0 p r).1 : ℝ) + 1) * p / ((d : ℝ) + 1) := by
    simpa using hiff.2
  have hk1 : (((intervalBin d 0 p r).1 : ℝ) + 1) ≤ (m : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt hm
  have hdiv : (((intervalBin d 0 p r).1 : ℝ) + 1) * p / ((d : ℝ) + 1) ≤
      (m : ℝ) * p / ((d : ℝ) + 1) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hk1 hp0) hd1_pos.le
  linarith

private lemma not_lt_of_ge_intervalBin {d : ℕ} {p r : ℝ} (hp0 : 0 ≤ p) (hr0 : 0 ≤ r) (hrp : r < p)
    {m : ℕ} (hm : m ≤ (intervalBin d 0 p r).1) :
    ¬ r < (m : ℝ) * p / ((d : ℝ) + 1) := by
  rw [not_lt]
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hiff := (intervalBin_eq_iff d 0 p r ⟨hr0, hrp⟩ (intervalBin d 0 p r)).mp rfl
  have hiff1 : ((intervalBin d 0 p r).1 : ℝ) * p / ((d : ℝ) + 1) ≤ r := by
    simpa using hiff.1
  have hkm : (m : ℝ) ≤ ((intervalBin d 0 p r).1 : ℝ) := by exact_mod_cast hm
  have hdiv : (m : ℝ) * p / ((d : ℝ) + 1) ≤
      ((intervalBin d 0 p r).1 : ℝ) * p / ((d : ℝ) + 1) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hkm hp0) hd1_pos.le
  linarith

private lemma fmbpCounts_cons_type2 {d : ℕ} {T : Finset (RegularTreeBranch d)}
    {u v : RegularTreeBranch d} {rest : List (RegularTreeBranch d × RegularTreeBranch d)}
    {ul : List (RegularTreeBranch d)} {dc : ℕ} (h2 : 2 ≤ visitedDegree d T v) :
    fmbpCounts d ⟨T, (u, v) :: rest, ul, dc⟩ =
      ((fmbpCounts d ⟨T, rest, ul, dc⟩).1, (fmbpCounts d ⟨T, rest, ul, dc⟩).2 + 1) := by
  have hne1 : ¬ visitedDegree d T v = 1 := by omega
  simp [fmbpCounts, h2, hne1]

private lemma fmbpCounts_cons_type1 {d : ℕ} {T : Finset (RegularTreeBranch d)}
    {u v : RegularTreeBranch d} {rest : List (RegularTreeBranch d × RegularTreeBranch d)}
    {ul : List (RegularTreeBranch d)} {dc : ℕ} (h1 : visitedDegree d T v = 1) :
    fmbpCounts d ⟨T, (u, v) :: rest, ul, dc⟩ =
      ((fmbpCounts d ⟨T, rest, ul, dc⟩).1 + 1, (fmbpCounts d ⟨T, rest, ul, dc⟩).2) := by
  simp [fmbpCounts, h1]

private lemma fmbpCounts_uExploreStep_le {d : ℕ} (hd : 2 ≤ d) {p : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) {st : ExploreState d}
    (hsub : IsRootedSubtree d st.visited) (hcard : d + 3 ≤ st.visited.card)
    (hact : ∀ q ∈ st.active, q.2 ∈ st.visited)
    {u v : RegularTreeBranch d} {rest : List (RegularTreeBranch d × RegularTreeBranch d)}
    (hpop : popNextActive d st = some ((u, v), rest)) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    let out := decodeStep d p (neighborOrder d st.visited v) r
    let isType2 := decide (2 ≤ visitedDegree d st.visited v)
    let a := typeTwoNeighborCount d st.visited v
    let b := typeOneNeighborCount d st.visited v
    (fmbpCounts d (exploreStepWith d st (u, v) rest out)).1 ≤
        (fmbpCountStep d p a b (fmbpCounts d st) isType2 r).1 ∧
      (fmbpCounts d (exploreStepWith d st (u, v) rest out)).1 +
        (fmbpCounts d (exploreStepWith d st (u, v) rest out)).2 =
        (fmbpCountStep d p a b (fmbpCounts d st) isType2 r).1 +
          (fmbpCountStep d p a b (fmbpCounts d st) isType2 r).2 := by
  have hd_ge : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by linarith
  have hperm := popNextActive_perm hpop
  have hv : v ∈ st.visited := hact (u, v) (hperm.mem_iff.mpr (List.mem_cons.mpr (Or.inl rfl)))
  have hv_deg1 := one_le_visitedDegree_of_isRootedSubtree hsub (by omega) hv
  have hrest_vis := fun q hq ↦ hact q (hperm.mem_iff.mpr (List.mem_cons_of_mem _ hq))
  let st' : ExploreState d := ⟨st.visited, (u, v) :: rest, st.usedList, st.deadCount⟩
  have hcnt_eq : fmbpCounts d st = fmbpCounts d st' :=
    fmbpCounts_perm hperm st.usedList st.usedList st.deadCount st.deadCount
  rw [hcnt_eq]
  set a := typeTwoNeighborCount d st.visited v
  set b := typeOneNeighborCount d st.visited v
  have hab_sum : a + b = visitedDegree d st.visited v :=
    typeTwoNeighborCount_add_typeOneNeighborCount_eq hsub (by omega) hv
  have hab_hi : a + b ≤ d + 1 := by
    rw [hab_sum, visitedDegree_def, visitedNeighbors_def]
    calc ((regularTreeBranchNeighbors v).filter (· ∈ st.visited)).card
        ≤ (regularTreeBranchNeighbors v).card := Finset.card_filter_le _ _
      _ = d + 1 := card_regularTreeBranchNeighbors v
  have htot_st := fmbpCounts_sum_eq_length hsub (by omega) hact
  rw [hperm.length_eq, List.length_cons, hcnt_eq] at htot_st
  by_cases htype2 : 2 ≤ visitedDegree d st.visited v
  · have ha_ge1 : 1 ≤ a := (one_le_typeTwoNeighborCount_of_isTypeTwo hsub hcard ⟨hv, htype2⟩).1
    have hab_ge2 : 2 ≤ a + b := by omega
    have hst'_cnt := fmbpCounts_cons_type2 (u := u) (rest := rest)
      (ul := st.usedList) (dc := st.deadCount) htype2
    rw [hst'_cnt] at htot_st ⊢
    by_cases hrp : r < p
    · set idx : Fin (d + 1) := intervalBin d 0 p r
      set w := stepNeighbor d v (neighborOrder d st.visited v idx)
      have hspec := neighborOrder_spec hsub (by omega) idx (v := v)
      by_cases hidx_a : idx.1 < a
      · have hw_t2 := hspec.1 hidx_a
        have hr_lt_a : r < (a : ℝ) * p / ((d : ℝ) + 1) := intervalBin_lt_of_lt hp.1 hr.1 hrp hidx_a
        simp only [decodeStep, exploreStepWith, fmbpCountStep_def, idx, hrp, hw_t2.1,
          hr_lt_a, htype2, decide_true, ↓reduceIte]
        rw [fmbpCounts_cons_type2 hw_t2.2]
        exact ⟨le_rfl, rfl⟩
      · have hidx_ge_a : a ≤ idx.1 := Nat.not_lt.mp hidx_a
        have hr_ge_a : ¬ r < (a : ℝ) * p / ((d : ℝ) + 1) :=
          not_lt_of_ge_intervalBin hp.1 hr.1 hrp hidx_ge_a
        by_cases hidx_ab : idx.1 < a + b
        · have hw_t1 := hspec.2.1 ⟨hidx_ge_a, hidx_ab⟩
          have hr_lt_ab : r < ((a : ℝ) + (b : ℝ)) * p / ((d : ℝ) + 1) := by
            simpa [Nat.cast_add] using intervalBin_lt_of_lt hp.1 hr.1 hrp hidx_ab
          simp only [decodeStep, exploreStepWith, fmbpCountStep_def, idx, hrp, hw_t1.1,
            hr_ge_a, hr_lt_ab, htype2, decide_true, ↓reduceIte]
          rw [fmbpCounts_cons_type1 hw_t1.2]
          simp only [fmbpCounts] at htot_st ⊢
          omega
        · have hidx_ge_ab : a + b ≤ idx.1 := Nat.not_lt.mp hidx_ab
          have hw_unvis : w ∉ st.visited := hspec.2.2 hidx_ge_ab
          have hr_ge_ab : ¬ r < ((a : ℝ) + (b : ℝ)) * p / ((d : ℝ) + 1) := by
            simpa [Nat.cast_add] using not_lt_of_ge_intervalBin hp.1 hr.1 hrp hidx_ge_ab
          have hnbr_ins := visitedNeighbors_insert_self_of_notMem hsub hv
            (stepNeighbor_adj d v _) hw_unvis
          have hw_deg_ins : visitedDegree d (insert w st.visited) w = 1 := by
            rw [visitedDegree_def, hnbr_ins, Finset.card_singleton]
          have hfilt_le := filter_deg_insert_le hsub (by omega) w rest hrest_vis
          have hsum_ins := fmbpCounts_sum_eq_length
            (st := ⟨insert w st.visited, rest, u :: st.usedList, st.deadCount⟩)
            (isRootedSubtree_insert_of_adj hsub hv (stepNeighbor_adj d v _))
            (by rw [Finset.card_insert_of_notMem hw_unvis]; omega)
            (fun q hq ↦ Finset.mem_insert_of_mem (hrest_vis q hq))
          dsimp only at hsum_ins
          simp only [decodeStep, exploreStepWith, fmbpCountStep_def, w, idx, hrp, hw_unvis,
            hr_ge_a, hr_ge_ab, htype2, decide_true, ↓reduceIte]
          rw [fmbpCounts_cons_type1 hw_deg_ins, fmbpCounts_cons_type1 hw_deg_ins]
          simp only [fmbpCounts] at hfilt_le hsum_ins htot_st ⊢
          omega
    · have hqa_le_p : (a : ℝ) * p / ((d : ℝ) + 1) ≤ p := by
        have ha_le : (a : ℝ) ≤ (d : ℝ) + 1 := by
          exact_mod_cast le_trans (Nat.le_add_right a b) hab_hi
        rw [div_le_iff₀ hd1_pos]; nlinarith [hp.1]
      have hqab_le_p : ((a : ℝ) + (b : ℝ)) * p / ((d : ℝ) + 1) ≤ p := by
        have hab_le : (a : ℝ) + (b : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast hab_hi
        rw [div_le_iff₀ hd1_pos]; nlinarith [hp.1]
      simp only [decodeStep, exploreStepWith, fmbpCountStep_def, hrp,
        not_lt_of_ge (le_trans hqa_le_p (not_lt.mp hrp)),
        not_lt_of_ge (le_trans hqab_le_p (not_lt.mp hrp)),
        htype2, decide_true, Bool.false_eq_true, ↓reduceIte]
      simp only [fmbpCounts] at htot_st ⊢
      omega
  · have hv_deg1_eq : visitedDegree d st.visited v = 1 := by omega
    have hst'_cnt := fmbpCounts_cons_type1 (u := u) (rest := rest)
      (ul := st.usedList) (dc := st.deadCount) hv_deg1_eq
    rw [hst'_cnt] at htot_st ⊢
    by_cases hrp : r < p
    · set idx : Fin (d + 1) := intervalBin d 0 p r
      set w := stepNeighbor d v (neighborOrder d st.visited v idx)
      have hspec := neighborOrder_spec hsub (by omega) idx (v := v)
      by_cases hidx0 : idx.1 = 0
      · have hw_t2 := hspec.1 (by
          have htype1 : IsTypeOneVertex d st.visited v := ⟨hv, hv_deg1_eq⟩
          have hoff1 := fmbpOffspring_eq_ttbpOffspring1 1 hsub hcard htype1
          have h01 := congrFun₂ hoff1 0 1
          rw [fmbpOffspring_def, ttbpOffspring1_def] at h01
          simp only [one_mul, div_left_inj₀ hd1_pos.ne', Nat.cast_eq_one] at h01
          omega)
        have hr_lt_q1 : r < p / ((d : ℝ) + 1) := by
          simpa using intervalBin_lt_of_lt hp.1 hr.1 hrp (by omega : idx.1 < 1)
        simp only [decodeStep, exploreStepWith, fmbpCountStep_def, idx, hrp, hw_t2.1,
          hr_lt_q1, htype2, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [fmbpCounts_cons_type2 hw_t2.2]
        simp only [fmbpCounts] at htot_st ⊢
        omega
      · have hidx_ge1 : 1 ≤ idx.1 := Nat.pos_of_ne_zero hidx0
        have hw_unvis : w ∉ st.visited := hspec.2.2 (by omega)
        have hr_ge_q1 : ¬ r < p / ((d : ℝ) + 1) := by
          simpa using not_lt_of_ge_intervalBin hp.1 hr.1 hrp hidx_ge1
        have hnbr_ins := visitedNeighbors_insert_self_of_notMem hsub hv
          (stepNeighbor_adj d v _) hw_unvis
        have hw_deg_ins : visitedDegree d (insert w st.visited) w = 1 := by
          rw [visitedDegree_def, hnbr_ins, Finset.card_singleton]
        have hfilt_le := filter_deg_insert_le hsub (by omega) w rest hrest_vis
        have hsum_ins := fmbpCounts_sum_eq_length
          (st := ⟨insert w st.visited, rest, u :: st.usedList, st.deadCount⟩)
          (isRootedSubtree_insert_of_adj hsub hv (stepNeighbor_adj d v _))
          (by rw [Finset.card_insert_of_notMem hw_unvis]; omega)
          (fun q hq ↦ Finset.mem_insert_of_mem (hrest_vis q hq))
        dsimp only at hsum_ins
        simp only [decodeStep, exploreStepWith, fmbpCountStep_def, w, idx, hrp, hw_unvis,
          hr_ge_q1, htype2, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [fmbpCounts_cons_type1 hw_deg_ins, fmbpCounts_cons_type1 hw_deg_ins]
        simp only [fmbpCounts] at hfilt_le hsum_ins htot_st ⊢
        omega
    · have hq1_le_p : p / ((d : ℝ) + 1) ≤ p := by rw [div_le_iff₀ hd1_pos]; nlinarith [hp.1]
      simp only [decodeStep, exploreStepWith, fmbpCountStep_def, hrp,
        not_lt_of_ge (le_trans hq1_le_p (not_lt.mp hrp)),
        htype2, decide_false, Bool.false_eq_true, ↓reduceIte]
      simp only [fmbpCounts] at htot_st ⊢
      omega

/-- Almost surely under `unifSeqMeasure`, the uniform-driven exploration trajectory
`uExploreTraj d p U` reaches an empty active queue in finite time whenever $d \ge 2$ and
$0 \le p \le \mathrm{theoremLowerBound}\,d$. -/
theorem uExploreTraj_ae_eventually_empty {d : ℕ} (hd : 2 ≤ d) {p : ℝ}
    (hp0 : 0 ≤ p) (hple : p ≤ theoremLowerBound d) :
    ∀ᵐ U ∂unifSeqMeasure, ∃ n : ℕ, (uExploreTraj d p U n).active = [] := by
  have hp1 : p ≤ 1 := hple.trans (theoremLowerBound_lt_one hd).le
  have hlt1 : p < 1 := lt_of_le_of_lt hple (theoremLowerBound_lt_one hd)
  have hp_mem : p ∈ Icc (0 : ℝ) 1 := ⟨hp0, hp1⟩
  have hU_icc : ∀ᵐ U ∂unifSeqMeasure, ∀ n : ℕ, U n ∈ Icc (0 : ℝ) 1 := by
    rw [ae_all_iff]; intro n
    have hmap : unifSeqMeasure.map (fun U : ℕ → ℝ ↦ U n) = unif01Measure := by
      rw [unifSeqMeasure_def]
      exact (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ unif01Measure) n).map_eq
    have h1 : unifSeqMeasure ((fun U : ℕ → ℝ ↦ U n) ⁻¹' Icc (0 : ℝ) 1) = 1 := by
      rw [← Measure.map_apply (measurable_pi_apply n) measurableSet_Icc, hmap,
        ← ENNReal.toReal_eq_one_iff, ← measureReal_def,
        unif01Measure_real_Icc le_rfl zero_le_one le_rfl]
      norm_num
    have hcompl : {U : ℕ → ℝ | U n ∉ Icc (0 : ℝ) 1} =
        ((fun U : ℕ → ℝ ↦ U n) ⁻¹' Icc (0 : ℝ) 1)ᶜ := rfl
    rw [ae_iff, hcompl, MeasureTheory.prob_compl_eq_zero_iff
      (measurableSet_Icc.preimage (measurable_pi_apply n))]
    exact h1
  have hshift_mp : ∀ k : ℕ,
      MeasurePreserving (fun U : ℕ → ℝ ↦ fun s ↦ U (k + s)) unifSeqMeasure unifSeqMeasure :=
    fun k ↦ ⟨measurable_pi_iff.mpr fun s ↦ measurable_pi_apply (k + s), by
      have hind := (iIndepFun_infinitePi (P := fun _ : ℕ ↦ unif01Measure)
        (X := fun _ (x : ℝ) ↦ x) (fun _ ↦ measurable_id)).precomp
        (g := fun s ↦ k + s) (fun _ _ h ↦ by dsimp only at h; omega)
      rw [unifSeqMeasure_def, hind.map_fun_eq_infinitePi_map (fun s ↦ measurable_pi_apply (k + s))]
      congrm Measure.infinitePi fun s ↦ ?_
      exact (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ unif01Measure) (k + s)).map_eq⟩
  have hae_shift : ∀ᵐ U ∂unifSeqMeasure, ∀ (k : ℕ) (st0 : ℕ × ℕ),
      ∃ s₀ : ℕ, (ttbpTraj d p st0 (fun s ↦ U (k + s)) s₀).1 +
        (ttbpTraj d p st0 (fun s ↦ U (k + s)) s₀).2 = 0 := by
    rw [ae_all_iff]; intro k; rw [ae_all_iff]; intro st0
    exact (hshift_mp k).quasiMeasurePreserving.ae (ttbpTraj_ae_eventually_zero hd hp0 hple st0)
  filter_upwards [hU_icc, hae_shift, ae_frequently_ge hp0 hlt1] with U hU_mem hshift hfreq_ev
  by_cases hreach : ∃ k : ℕ, d + 3 ≤ (uExploreTraj d p U k).visited.card
  · obtain ⟨k, hk⟩ := hreach
    let st0 := fmbpCounts d (uExploreTraj d p U k)
    let U' : ℕ → ℝ := fun s ↦ U (k + s)
    have hdom : ∀ s : ℕ,
        (fmbpCounts d (uExploreTraj d p U (k + s))).1 ≤ (ttbpTraj d p st0 U' s).1 ∧
          (fmbpCounts d (uExploreTraj d p U (k + s))).1 +
            (fmbpCounts d (uExploreTraj d p U (k + s))).2 ≤
            (ttbpTraj d p st0 U' s).1 + (ttbpTraj d p st0 U' s).2 := by
      intro s; induction s with
      | zero => simp [st0]
      | succ s ih =>
        have hinv_ks := uExploreTraj_inv d p U (k + s)
        have hcard_ks : d + 3 ≤ (uExploreTraj d p U (k + s)).visited.card :=
          hk.trans (uExploreTraj_card_mono (Nat.le_add_right k s))
        rw [show k + (s + 1) = (k + s) + 1 by omega]
        simp only [uExploreTraj, ttbpTraj_succ]
        cases hpop : popNextActive d (uExploreTraj d p U (k + s)) with
        | none =>
          have h0 : fmbpCounts d (uExploreTraj d p U (k + s)) = (0, 0) := by
            simp [fmbpCounts, (popNextActive_eq_none_iff _).mp hpop]
          rw [h0]; simp
        | some pr_rest =>
          rcases pr_rest with ⟨⟨u, v⟩, rest⟩
          have hperm := popNextActive_perm hpop
          have hv : v ∈ (uExploreTraj d p U (k + s)).visited :=
            hinv_ks.2.2.1 (u, v) (hperm.mem_iff.mpr (List.mem_cons.mpr (Or.inl rfl)))
          have hv_deg1 := one_le_visitedDegree_of_isRootedSubtree hinv_ks.1 (by omega) hv
          have hstep_fm := fmbpCounts_uExploreStep_le hd hp_mem hinv_ks.1 hcard_ks
            hinv_ks.2.2.1 hpop (hU_mem ((k + s) + 1))
          dsimp only at hstep_fm
          rw [show k + s + 1 = k + (s + 1) by omega] at hstep_fm
          have hact_cond : if decide (2 ≤ visitedDegree d (uExploreTraj d p U (k + s)).visited v)
              then 1 ≤ (fmbpCounts d (uExploreTraj d p U (k + s))).2
              else 1 ≤ (fmbpCounts d (uExploreTraj d p U (k + s))).1 := by
            rw [fmbpCounts_perm hperm (uExploreTraj d p U (k + s)).usedList
              (uExploreTraj d p U (k + s)).usedList
              (uExploreTraj d p U (k + s)).deadCount (uExploreTraj d p U (k + s)).deadCount]
            by_cases ht2 : 2 ≤ visitedDegree d (uExploreTraj d p U (k + s)).visited v
            · rw [ite_eq_left (decide_eq_true ht2), fmbpCounts_cons_type2 ht2]; omega
            · have ht1 : visitedDegree d (uExploreTraj d p U (k + s)).visited v = 1 := by omega
              rw [ite_eq_right (by simp [ht2]), fmbpCounts_cons_type1 ht1]; omega
          have hFM2_zero : decide (2 ≤ visitedDegree d (uExploreTraj d p U (k + s)).visited v) =
              false → (fmbpCounts d (uExploreTraj d p U (k + s))).2 = 0 := fun hdec ↦
            popNextActive_typeTwo_priority hpop
              (by simp only [decide_eq_false_iff_not] at hdec; exact hdec)
          have ha_ge1 : decide (2 ≤ visitedDegree d (uExploreTraj d p U (k + s)).visited v) =
              true → 1 ≤ typeTwoNeighborCount d (uExploreTraj d p U (k + s)).visited v := by
            intro hdec
            simp only [decide_eq_true_eq] at hdec
            exact (one_le_typeTwoNeighborCount_of_isTypeTwo hinv_ks.1 hcard_ks ⟨hv, hdec⟩).1
          have hab_ge2 : decide (2 ≤ visitedDegree d (uExploreTraj d p U (k + s)).visited v) =
              true → 2 ≤ typeTwoNeighborCount d (uExploreTraj d p U (k + s)).visited v +
              typeOneNeighborCount d (uExploreTraj d p U (k + s)).visited v := by
            intro hdec
            simp only [decide_eq_true_eq] at hdec
            rw [typeTwoNeighborCount_add_typeOneNeighborCount_eq hinv_ks.1 (by omega) hv]
            exact hdec
          have hab_hi : typeTwoNeighborCount d (uExploreTraj d p U (k + s)).visited v +
              typeOneNeighborCount d (uExploreTraj d p U (k + s)).visited v ≤ d + 1 := by
            rw [typeTwoNeighborCount_add_typeOneNeighborCount_eq hinv_ks.1 (by omega) hv,
              visitedDegree_def, visitedNeighbors_def]
            calc ((regularTreeBranchNeighbors v).filter
                    (· ∈ (uExploreTraj d p U (k + s)).visited)).card
                ≤ (regularTreeBranchNeighbors v).card := Finset.card_filter_le _ _
              _ = d + 1 := card_regularTreeBranchNeighbors v
          have hcoup := @coupling_step_le d hd p hp0 hp1 _ _ ih.1 ih.2
            (decide (2 ≤ visitedDegree d (uExploreTraj d p U (k + s)).visited v))
            hact_cond hFM2_zero _ _ ha_ge1 hab_ge2 hab_hi _ (hU_mem ((k + s) + 1))
          rw [show k + s + 1 = k + (s + 1) by omega] at hcoup
          have hU_eq : U' (s + 1) = U (k + (s + 1)) := by dsimp only [U']
          rw [hU_eq]
          have hstep1 :
              (fmbpCounts d (exploreStepWith d (uExploreTraj d p U (k + s)) (u, v) rest
                (decodeStep d p (neighborOrder d (uExploreTraj d p U (k + s)).visited v)
                  (U (k + (s + 1)))))).1 ≤
                (ttbpStep d p (ttbpTraj d p st0 U' s) (U (k + (s + 1)))).1 :=
            hstep_fm.1.trans hcoup.1
          have hstep2 :
              (fmbpCounts d (exploreStepWith d (uExploreTraj d p U (k + s)) (u, v) rest
                (decodeStep d p (neighborOrder d (uExploreTraj d p U (k + s)).visited v)
                  (U (k + (s + 1)))))).1 +
              (fmbpCounts d (exploreStepWith d (uExploreTraj d p U (k + s)) (u, v) rest
                (decodeStep d p (neighborOrder d (uExploreTraj d p U (k + s)).visited v)
                  (U (k + (s + 1)))))).2 ≤
                (ttbpStep d p (ttbpTraj d p st0 U' s) (U (k + (s + 1)))).1 +
                (ttbpStep d p (ttbpTraj d p st0 U' s) (U (k + (s + 1)))).2 := by
            linarith [hstep_fm.2, hcoup.2]
          exact ⟨hstep1, hstep2⟩
    obtain ⟨s₀, hs₀⟩ := hshift k st0
    refine ⟨k + s₀, ?_⟩
    have hinv_ks₀ := uExploreTraj_inv d p U (k + s₀)
    have hcard_ks₀ : 2 ≤ (uExploreTraj d p U (k + s₀)).visited.card := by
      have := hk.trans (uExploreTraj_card_mono (Nat.le_add_right k s₀)); omega
    have hsum_len := fmbpCounts_sum_eq_length hinv_ks₀.1 hcard_ks₀ hinv_ks₀.2.2.1
    exact List.length_eq_zero_iff.mp (by linarith [(hdom s₀).2])
  · push Not at hreach
    have hdead_le : ∀ n : ℕ, (uExploreTraj d p U n).deadCount ≤ d + 2 := fun n ↦ by
      have := (uExploreTraj_inv d p U n).2.1; have := hreach n; omega
    by_contra hall_ne; push Not at hall_ne
    have hdead_mono : ∀ m n : ℕ, m ≤ n →
        (uExploreTraj d p U m).deadCount ≤ (uExploreTraj d p U n).deadCount := by
      intro m n hmn; induction hmn with
      | refl => exact le_rfl
      | @step k _ ih =>
        refine ih.trans ?_; simp only [uExploreTraj]
        cases popNextActive d (uExploreTraj d p U k) with
        | none => exact le_rfl
        | some _ => unfold exploreStepWith; dsimp only; split_ifs <;> simp
    have hex_ge : ∀ k : ℕ, ∃ n : ℕ, k ≤ (uExploreTraj d p U n).deadCount := by
      intro k; induction k with
      | zero => exact ⟨0, Nat.zero_le _⟩
      | succ k ih =>
        obtain ⟨n₀, hn₀⟩ := ih
        obtain ⟨n₁, hUn₁, hn₁_ge⟩ := (hfreq_ev.and_eventually (eventually_ge_atTop n₀)).exists
        refine ⟨n₁ + 1, ?_⟩
        have hstep_dc : (uExploreTraj d p U n₁).deadCount + 1 ≤
            (uExploreTraj d p U (n₁ + 1)).deadCount := by
          simp only [uExploreTraj]
          cases hpop : popNextActive d (uExploreTraj d p U n₁) with
          | none => exact (hall_ne n₁ ((popNextActive_eq_none_iff _).mp hpop)).elim
          | some _ => unfold exploreStepWith decodeStep; dsimp only
                      simp only [not_lt.mpr hUn₁.1, ↓reduceIte]; simp
        have := (hdead_mono n₀ n₁ hn₁_ge).trans' hn₀; omega
    obtain ⟨n_big, hn_big⟩ := hex_ge (d + 3); have := hdead_le n_big; omega

end ExplorationAndLowerBound

end Papers.arxiv_2206_13695
