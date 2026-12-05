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

public import Papers.arxiv_2210_11784.Defs
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Metric

/-!
# Minimum-ID Selection and Combinatorial BFS Forest

Order-independent minimum-identifier selection (`pickMinPair`, `minById`) and synchronous `R`-round
BFS forest construction (`bfsIter`, `bfsForest`) from a terminal set `Q`, proving:

* Exact round-`r` distance-layer characterization (`bfsIter_isSome_iff`).
* `ValidForest`, root preservation, depth bound `≤ R`, and the BFS neighbor inequality
  `d₀(u) ≤ d₀(v) + 1` (`bfsForest_properties`, `main.tex:616`).
-/

public section

namespace Papers.arxiv_2210_11784

/-! ### Order-independent minimum-identifier selection -/

/-- Lexicographic minimum on `Option (ℕ × ℕ)` comparing the second component (sender ID) first,
then the first component (root ID), with `none` as top element. -/
@[expose] def pickMinPair : Option (ℕ × ℕ) → Option (ℕ × ℕ) → Option (ℕ × ℕ)
  | none, y => y
  | x, none => x
  | some (r₁, w₁), some (r₂, w₂) =>
    if w₁ < w₂ then some (r₁, w₁)
    else if w₂ < w₁ then some (r₂, w₂)
    else if r₁ ≤ r₂ then some (r₁, w₁)
    else some (r₂, w₂)

/-- `pickMinPair` has `none` as left identity. -/
theorem pickMinPair_none_left (y : Option (ℕ × ℕ)) : pickMinPair none y = y := rfl

/-- `pickMinPair` has `none` as right identity. -/
theorem pickMinPair_none_right (x : Option (ℕ × ℕ)) : pickMinPair x none = x := by
  cases x <;> rfl

/-- `pickMinPair` is commutative. -/
theorem pickMinPair_comm (x y : Option (ℕ × ℕ)) : pickMinPair x y = pickMinPair y x := by
  cases x with
  | none => cases y <;> rfl
  | some p₁ =>
    cases y with
    | none => rfl
    | some p₂ =>
      rcases p₁ with ⟨r₁, w₁⟩
      rcases p₂ with ⟨r₂, w₂⟩
      simp only [pickMinPair]
      split_ifs <;> first | rfl | omega | (congr 1; ext <;> omega)

/-- `pickMinPair` is associative. -/
theorem pickMinPair_assoc (x y z : Option (ℕ × ℕ)) :
    pickMinPair (pickMinPair x y) z = pickMinPair x (pickMinPair y z) := by
  cases x with
  | none => rfl
  | some p₁ =>
    cases y with
    | none => rfl
    | some p₂ =>
      cases z with
      | none => simp only [pickMinPair_none_right]
      | some p₃ =>
        rcases p₁ with ⟨r₁, w₁⟩
        rcases p₂ with ⟨r₂, w₂⟩
        rcases p₃ with ⟨r₃, w₃⟩
        dsimp only [pickMinPair]
        split_ifs <;> dsimp only [pickMinPair] <;> split_ifs <;>
          first | rfl | omega

/-- Commutativity instance for `pickMinPair` used in `Multiset.fold`. -/
local instance instStdCommutativePickMinPair : Std.Commutative pickMinPair :=
  ⟨pickMinPair_comm⟩

/-- Associativity instance for `pickMinPair` used in `Multiset.fold`. -/
local instance instStdAssociativePickMinPair : Std.Associative pickMinPair :=
  ⟨pickMinPair_assoc⟩

/-- Folding `pickMinPair` over a multiset of `Option (ℕ × ℕ)` yields `none` iff every element is
`none`. -/
theorem fold_pickMinPair_eq_none {ms : Multiset (Option (ℕ × ℕ))} :
    ms.fold pickMinPair none = none ↔ ∀ x ∈ ms, x = none := by
  induction ms using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.fold_cons_left]
    cases a with
    | none =>
      simp only [pickMinPair, ih, Multiset.mem_cons, forall_eq_or_imp, true_and]
    | some p =>
      constructor
      · intro h
        cases hs : s.fold pickMinPair none with
        | none =>
          rw [hs] at h
          simp [pickMinPair] at h
        | some q =>
          rw [hs] at h
          rcases p with ⟨r₁, w₁⟩
          rcases q with ⟨r₂, w₂⟩
          simp only [pickMinPair] at h
          split_ifs at h
      · intro h
        exact absurd (h (some p) (Multiset.mem_cons_self _ _)) (by simp)

/-- If `ms.fold pickMinPair none = some (r, w)`, then `some (r, w) ∈ ms` and every `some (r', w')`
in `ms` satisfies `w ≤ w'`. -/
theorem fold_pickMinPair_eq_some_spec {ms : Multiset (Option (ℕ × ℕ))} {r w : ℕ}
    (h : ms.fold pickMinPair none = some (r, w)) :
    some (r, w) ∈ ms ∧ ∀ r' w', some (r', w') ∈ ms → w ≤ w' := by
  induction ms using Multiset.induction_on generalizing r w with
  | empty => simp at h
  | cons a s ih =>
    rw [Multiset.fold_cons_left] at h
    cases a with
    | none =>
      simp only [pickMinPair] at h
      obtain ⟨hmem, hmin⟩ := ih h
      refine ⟨Multiset.mem_cons_of_mem hmem, fun r' w' h' => ?_⟩
      rcases Multiset.mem_cons.1 h' with hnone | hs'
      · cases hnone
      · exact hmin r' w' hs'
    | some p =>
      rcases p with ⟨r₁, w₁⟩
      cases hs : s.fold pickMinPair none with
      | none =>
        rw [hs] at h
        simp only [pickMinPair, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have hall := fold_pickMinPair_eq_none.1 hs
        refine ⟨Multiset.mem_cons_self _ _, fun r' w' h' => ?_⟩
        rcases Multiset.mem_cons.1 h' with heq | hs'
        · simp only [Option.some.injEq, Prod.mk.injEq] at heq
          omega
        · exact absurd (hall _ hs') (by simp)
      | some q =>
        rcases q with ⟨r₂, w₂⟩
        obtain ⟨hq_mem, hq_min⟩ := ih hs
        rw [hs] at h
        simp only [pickMinPair] at h
        split_ifs at h with h1 h2 h3
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          refine ⟨Multiset.mem_cons_self _ _, fun r' w' h' => ?_⟩
          rcases Multiset.mem_cons.1 h' with heq | hs'
          · simp only [Option.some.injEq, Prod.mk.injEq] at heq
            omega
          · have := hq_min r' w' hs'; omega
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          refine ⟨Multiset.mem_cons_of_mem hq_mem, fun r' w' h' => ?_⟩
          rcases Multiset.mem_cons.1 h' with heq | hs'
          · simp only [Option.some.injEq, Prod.mk.injEq] at heq
            omega
          · exact hq_min r' w' hs'
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          refine ⟨Multiset.mem_cons_self _ _, fun r' w' h' => ?_⟩
          rcases Multiset.mem_cons.1 h' with heq | hs'
          · simp only [Option.some.injEq, Prod.mk.injEq] at heq
            omega
          · have := hq_min r' w' hs'; omega
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          refine ⟨Multiset.mem_cons_of_mem hq_mem, fun r' w' h' => ?_⟩
          rcases Multiset.mem_cons.1 h' with heq | hs'
          · simp only [Option.some.injEq, Prod.mk.injEq] at heq
            omega
          · exact hq_min r' w' hs'

/-- Selecting the unique vertex of minimum `id` from a finset `s : Finset V` (using `pickMinPair`
so the selection matches the CONGEST multiset fold identically). -/
noncomputable def minById {V : Type*} (id : V → ℕ) (s : Finset V) : Option V := by
  classical
  exact
    match (s.val.map fun w => some (0, id w)).fold pickMinPair none with
    | none => none
    | some (_, m) =>
      if h : ∃ w ∈ s, id w = m then some (Classical.choose h) else none

/-- `minById id s = none` iff `s = ∅`. -/
theorem minById_eq_none_iff {V : Type*} (id : V → ℕ) (s : Finset V) :
    minById id s = none ↔ s = ∅ := by
  classical
  unfold minById
  cases hf : (s.val.map fun w => some (0, id w)).fold pickMinPair none with
  | none =>
    simp only [true_iff]
    have hall := fold_pickMinPair_eq_none.1 hf
    rw [Finset.eq_empty_iff_forall_notMem]
    intro w hw
    have hmem : (some (0, id w) : Option (ℕ × ℕ)) ∈ s.val.map fun w => some (0, id w) :=
      Multiset.mem_map.2 ⟨w, hw, rfl⟩
    exact absurd (hall _ hmem) (by simp)
  | some p =>
    rcases p with ⟨r, m⟩
    obtain ⟨hmem, _⟩ := fold_pickMinPair_eq_some_spec hf
    obtain ⟨w, hw, heq⟩ := Multiset.mem_map.1 hmem
    simp only [Option.some.injEq, Prod.mk.injEq] at heq
    have hex : ∃ w ∈ s, id w = m := ⟨w, hw, heq.2⟩
    simp only [hex, ↓reduceDIte, reduceCtorEq, false_iff]
    exact Finset.ne_empty_of_mem hw

/-- Characterization of `minById id s = some w` when `id` is injective: `w ∈ s` and `id w` is
minimal among all elements of `s`. -/
theorem minById_eq_some_iff {V : Type*} {id : V → ℕ} (hid : Function.Injective id)
    {s : Finset V} {w : V} :
    minById id s = some w ↔ w ∈ s ∧ ∀ w' ∈ s, id w ≤ id w' := by
  classical
  constructor
  · intro h
    unfold minById at h
    cases hf : (s.val.map fun z => some (0, id z)).fold pickMinPair none with
    | none => simp [hf] at h
    | some p =>
      rcases p with ⟨r, m⟩
      rw [hf] at h
      obtain ⟨hmem, hmin⟩ := fold_pickMinPair_eq_some_spec hf
      obtain ⟨z, hz, heq⟩ := Multiset.mem_map.1 hmem
      simp only [Option.some.injEq, Prod.mk.injEq] at heq
      have hex : ∃ z ∈ s, id z = m := ⟨z, hz, heq.2⟩
      simp only [hex, ↓reduceDIte, Option.some.injEq] at h
      subst h
      refine ⟨(Classical.choose_spec hex).1, fun w' hw' => ?_⟩
      rw [(Classical.choose_spec hex).2]
      exact hmin 0 (id w') (Multiset.mem_map.2 ⟨w', hw', rfl⟩)
  · rintro ⟨hw, hmin⟩
    cases hm : minById id s with
    | none =>
      rw [minById_eq_none_iff] at hm
      subst hm
      simp at hw
    | some w₀ =>
      have hspec : w₀ ∈ s ∧ ∀ w' ∈ s, id w₀ ≤ id w' := by
        unfold minById at hm
        cases hf : (s.val.map fun z => some (0, id z)).fold pickMinPair none with
        | none => simp [hf] at hm
        | some p =>
          rcases p with ⟨r, m⟩
          rw [hf] at hm
          obtain ⟨hmem, hmin'⟩ := fold_pickMinPair_eq_some_spec hf
          obtain ⟨z, hz, heq⟩ := Multiset.mem_map.1 hmem
          simp only [Option.some.injEq, Prod.mk.injEq] at heq
          have hex : ∃ z ∈ s, id z = m := ⟨z, hz, heq.2⟩
          simp only [hex, ↓reduceDIte, Option.some.injEq] at hm
          subst hm
          refine ⟨(Classical.choose_spec hex).1, fun w' hw' => ?_⟩
          rw [(Classical.choose_spec hex).2]
          exact hmin' 0 (id w') (Multiset.mem_map.2 ⟨w', hw', rfl⟩)
      have heq_id : id w₀ = id w := le_antisymm (hspec.2 w hw) (hmin w₀ hspec.1)
      have heq : w₀ = w := hid heq_id
      subst heq
      rfl

/-- Bridge from `Multiset.fold pickMinPair` on neighbor `(rootId, id)` pairs to `minById`:
whenever `id` is injective, folding `pickMinPair` over `(rootOf w, id w)` for `w ∈ s` picks the
exact vertex `minById id s`. -/
theorem fold_pickMinPair_map_eq_minById {V : Type*} {id : V → ℕ} (hid : Function.Injective id)
    (s : Finset V) (rootOf : V → ℕ) :
    (s.val.map fun w => some (rootOf w, id w)).fold pickMinPair none =
      (minById id s).map fun w => (rootOf w, id w) := by
  cases hm : minById id s with
  | none =>
    rw [minById_eq_none_iff] at hm
    subst hm
    simp
  | some w =>
    obtain ⟨hw, hmin⟩ := (minById_eq_some_iff hid).1 hm
    cases hf : (s.val.map fun z => some (rootOf z, id z)).fold pickMinPair none with
    | none =>
      have hall := fold_pickMinPair_eq_none.1 hf
      exact absurd (hall _ (Multiset.mem_map.2 ⟨w, hw, rfl⟩)) (by simp)
    | some p =>
      rcases p with ⟨r, wid⟩
      obtain ⟨hmem, hmin'⟩ := fold_pickMinPair_eq_some_spec hf
      obtain ⟨z, hz, heq⟩ := Multiset.mem_map.1 hmem
      simp only [Option.some.injEq, Prod.mk.injEq] at heq
      have hle1 : id w ≤ wid := heq.2 ▸ hmin z hz
      have hle2 : wid ≤ id w := hmin' (rootOf w) (id w) (Multiset.mem_map.2 ⟨w, hw, rfl⟩)
      have hzw : z = w := hid (heq.2.trans (le_antisymm hle2 hle1))
      subst hzw
      simp [heq.1, heq.2]

/-! ### Combinatorial BFS forest construction -/

section BFS

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Initial round-`0` BFS state: every alive terminal `u` is reached at depth `0` with itself as
root and no parent. -/
def bfsInit (alive isRoot : V → Bool) (u : V) : Option (V × Option V × ℕ) :=
  if alive u && isRoot u then some (u, none, 0) else none

/-- One synchronous BFS expansion step from round `r` to round `r + 1`, breaking parent ties by
minimum `id`. -/
noncomputable def bfsStep (id : V → ℕ) (alive : V → Bool) (r : ℕ)
    (st : V → Option (V × Option V × ℕ)) (u : V) : Option (V × Option V × ℕ) :=
  match st u with
  | some x => some x
  | none =>
    if alive u then
      let reachedNbrs := (G.neighborFinset u).filter fun w => (st w).isSome
      match minById id reachedNbrs with
      | none => none
      | some w =>
        match st w with
        | none => none
        | some (rt, _, _) => some (rt, some w, r + 1)
    else none

/-- `r`-round BFS state starting from `bfsInit alive isRoot`. -/
noncomputable def bfsIter (id : V → ℕ) (alive isRoot : V → Bool) :
    ℕ → V → Option (V × Option V × ℕ)
  | 0 => bfsInit alive isRoot
  | r + 1 => bfsStep G id alive r (bfsIter id alive isRoot r)

/-- Round-`0` equation for `bfsIter`. -/
theorem bfsIter_zero (id : V → ℕ) (alive isRoot : V → Bool) (u : V) :
    bfsIter G id alive isRoot 0 u =
      if alive u && isRoot u then some (u, none, 0) else none := by rfl

/-- Step equation for `bfsIter`. -/
theorem bfsIter_succ (id : V → ℕ) (alive isRoot : V → Bool) (r : ℕ) (u : V) :
    bfsIter G id alive isRoot (r + 1) u =
      match bfsIter G id alive isRoot r u with
      | some x => some x
      | none =>
        if alive u then
          match minById id ((G.neighborFinset u).filter fun w =>
              (bfsIter G id alive isRoot r w).isSome) with
          | none => none
          | some w =>
            match bfsIter G id alive isRoot r w with
            | none => none
            | some (rt, _, _) => some (rt, some w, r + 1)
        else none := by rfl

/-- Once a vertex is reached in `bfsIter`, its entry never changes in subsequent rounds. -/
theorem bfsIter_mono_some {id : V → ℕ} {alive isRoot : V → Bool} {r : ℕ} {u : V}
    {x : V × Option V × ℕ} (h : bfsIter G id alive isRoot r u = some x) :
    ∀ r', r ≤ r' → bfsIter G id alive isRoot r' u = some x := by
  intro r' hr'
  induction hr' with
  | refl => exact h
  | step _ ih =>
    simp only [bfsIter, bfsStep, ih]

/-- Structural invariant of `bfsIter` at every round `r`. -/
theorem bfsIter_spec {id : V → ℕ} (hid : Function.Injective id) {alive isRoot : V → Bool} :
    ∀ r u rt par d, bfsIter G id alive isRoot r u = some (rt, par, d) →
      alive u = true ∧
      d ≤ r ∧
      alive rt = true ∧ isRoot rt = true ∧
      (par = none ↔ d = 0) ∧
      (par = none → rt = u) ∧
      (∀ p, par = some p →
        G.Adj u p ∧ ∃ pp, bfsIter G id alive isRoot r p = some (rt, pp, d - 1) ∧ 1 ≤ d) ∧
      bfsIter G id alive isRoot d u = some (rt, par, d) ∧
      (∀ k < d, bfsIter G id alive isRoot k u = none) := by
  intro r
  induction r with
  | zero =>
    intro u rt par d h
    simp only [bfsIter, bfsInit] at h
    split_ifs at h with hu
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    simp only [Bool.and_eq_true] at hu
    refine ⟨hu.1, le_rfl, hu.1, hu.2, by simp, fun _ => rfl, by simp, ?_, fun k hk => by omega⟩
    simp [bfsIter, bfsInit, hu.1, hu.2]
  | succ r ih =>
    intro u rt par d h
    simp only [bfsIter, bfsStep] at h
    cases hu_prev : bfsIter G id alive isRoot r u with
    | some prev =>
      rw [hu_prev] at h
      dsimp only at h
      have hEq : prev = (rt, par, d) := Option.some.inj h
      subst hEq
      obtain ⟨ha, hle, hrt_a, hrt_r, hpn, hrpn, hps, hbd, hlt⟩ := ih u rt par d hu_prev
      refine ⟨ha, Nat.le_succ_of_le hle, hrt_a, hrt_r, hpn, hrpn, ?_, hbd, hlt⟩
      intro p hp
      obtain ⟨hadj, pp, hpp, hd1⟩ := hps p hp
      exact ⟨hadj, pp, bfsIter_mono_some G hpp (r + 1) (Nat.le_succ r), hd1⟩
    | none =>
      rw [hu_prev] at h
      dsimp only at h
      split_ifs at h with ha
      cases hm : minById id ((G.neighborFinset u).filter fun w =>
          (bfsIter G id alive isRoot r w).isSome) with
      | none => simp [hm] at h
      | some w =>
        rw [hm] at h
        dsimp only at h
        obtain ⟨hw_mem, _⟩ := (minById_eq_some_iff hid).1 hm
        simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hw_mem
        cases hw_st : bfsIter G id alive isRoot r w with
        | none => simp [hw_st] at hw_mem
        | some pw =>
          rcases pw with ⟨rtw, parw, dw⟩
          rw [hw_st] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl⟩
          obtain ⟨_, hdw_le, hrt_a, hrt_r, _, _, _, hwd, _⟩ := ih w rtw parw dw hw_st
          have hdw_eq : dw = r := by
            by_contra hne
            have hlt : dw < r := by omega
            have hreach_prev : (bfsIter G id alive isRoot (dw + 1) u).isSome := by
              simp only [bfsIter, bfsStep]
              cases hprev_u : bfsIter G id alive isRoot dw u with
              | some x => simp
              | none =>
                simp only [ha, ↓reduceIte]
                have hne_set :
                    ((G.neighborFinset u).filter fun z =>
                      (bfsIter G id alive isRoot dw z).isSome) ≠ ∅ := by
                  apply Finset.ne_empty_of_mem (a := w)
                  simp [hw_mem.1, hwd]
                cases hm2 : minById id ((G.neighborFinset u).filter fun z =>
                    (bfsIter G id alive isRoot dw z).isSome) with
                | none => exact absurd ((minById_eq_none_iff _ _).1 hm2) hne_set
                | some w2 =>
                  obtain ⟨hw2_mem, _⟩ := (minById_eq_some_iff hid).1 hm2
                  simp only [Finset.mem_filter] at hw2_mem
                  cases hw2_st : bfsIter G id alive isRoot dw w2 with
                  | none => simp [hw2_st] at hw2_mem
                  | some pw2 =>
                    rcases pw2 with ⟨_, _, _⟩
                    simp only [hw2_st, Option.isSome_some]
            cases hx : bfsIter G id alive isRoot (dw + 1) u with
            | none => simp [hx] at hreach_prev
            | some x =>
              have := bfsIter_mono_some G hx r (by omega)
              rw [hu_prev] at this
              cases this
          subst hdw_eq
          refine ⟨ha, le_rfl, hrt_a, hrt_r, by simp, by simp, ?_, ?_, ?_⟩
          · intro p hp
            have hpw : p = w := (Option.some.inj hp).symm
            subst hpw
            refine ⟨hw_mem.1, parw, ?_, by omega⟩
            simpa only [Nat.add_sub_cancel] using
              bfsIter_mono_some G hw_st (dw + 1) (Nat.le_succ dw)
          · simp only [bfsIter, bfsStep, hu_prev, ha, ↓reduceIte, hm, hw_st]
          · intro k hk
            cases hku : bfsIter G id alive isRoot k u with
            | none => rfl
            | some x =>
              have := bfsIter_mono_some G hku dw (by omega)
              rw [hu_prev] at this
              cases this

/-- A vertex is reached in `bfsIter G id alive isRoot r` iff it is alive and lies at distance at
most `r` from some alive root in `G[{v | alive v = true}]`. -/
theorem bfsIter_isSome_iff {id : V → ℕ} (hid : Function.Injective id)
    {alive isRoot : V → Bool} (r : ℕ) (u : V) :
    (bfsIter G id alive isRoot r u).isSome ↔
      ∃ hu : alive u = true, ∃ q : V, ∃ hq : alive q = true, isRoot q = true ∧
        (G.induce {v : V | alive v = true}).edist ⟨q, hq⟩ ⟨u, hu⟩ ≤ r := by
  induction r generalizing u with
  | zero =>
    simp only [bfsIter, bfsInit, Nat.cast_zero, nonpos_iff_eq_zero, SimpleGraph.edist_eq_zero_iff,
      Subtype.mk.injEq]
    constructor
    · intro h
      split_ifs at h with ha
      · simp only [Bool.and_eq_true] at ha
        exact ⟨ha.1, u, ha.1, ha.2, rfl⟩
      · simp at h
    · rintro ⟨hu, q, _, hqr, rfl⟩
      simp [hu, hqr]
  | succ r ih =>
    constructor
    · intro h
      cases hu_st : bfsIter G id alive isRoot (r + 1) u with
      | none => simp [hu_st] at h
      | some x =>
        rcases x with ⟨rt, par, d⟩
        obtain ⟨ha, hle, _, hrt_r, hpn, hrpn, hps, _, _⟩ :=
          bfsIter_spec G hid (r + 1) u rt par d hu_st
        by_cases hd0 : d = 0
        · have hpar : par = none := hpn.2 hd0
          have hrt_eq : rt = u := hrpn hpar
          exact ⟨ha, u, ha, hrt_eq ▸ hrt_r, by rw [SimpleGraph.edist_self]; exact bot_le⟩
        · cases par with
          | none => exact absurd (hpn.1 rfl) hd0
          | some p =>
            obtain ⟨hadj, pp, hpp, hd1⟩ := hps p rfl
            have hp_prev : (bfsIter G id alive isRoot r p).isSome := by
              have hpd := (bfsIter_spec G hid (r + 1) p rt pp (d - 1) hpp).2.2.2.2.2.2.2.1
              have hp_r := bfsIter_mono_some G hpd r (by omega)
              simp [hp_r]
            obtain ⟨hp_a, q, hq_a, hq_r, hed⟩ := (ih p).1 hp_prev
            refine ⟨ha, q, hq_a, hq_r, ?_⟩
            have hstep :
                (G.induce {v : V | alive v = true}).edist ⟨p, hp_a⟩ ⟨u, ha⟩ ≤ 1 :=
              le_of_eq ((SimpleGraph.edist_eq_one_iff_adj
                (G := G.induce {v : V | alive v = true})).2 hadj.symm)
            calc
              (G.induce {v : V | alive v = true}).edist ⟨q, hq_a⟩ ⟨u, ha⟩
                  ≤ (G.induce {v : V | alive v = true}).edist ⟨q, hq_a⟩ ⟨p, hp_a⟩ +
                      (G.induce {v : V | alive v = true}).edist ⟨p, hp_a⟩ ⟨u, ha⟩ :=
                    SimpleGraph.edist_triangle
              _ ≤ (r : ℕ∞) + 1 := add_le_add hed hstep
              _ = ((r + 1 : ℕ) : ℕ∞) := by push_cast; rfl
    · rintro ⟨hu, q, hq, hqr, hed⟩
      cases hval : (G.induce {v : V | alive v = true}).edist ⟨q, hq⟩ ⟨u, hu⟩ with
      | top => rw [hval] at hed; simp at hed
      | coe k =>
        rw [hval] at hed
        have hkle : k ≤ r + 1 := Nat.cast_le.1 hed
        by_cases hkr : k ≤ r
        · have hprev : (bfsIter G id alive isRoot r u).isSome :=
            (ih u).2 ⟨hu, q, hq, hqr, by rw [hval]; exact_mod_cast hkr⟩
          cases hx : bfsIter G id alive isRoot r u with
          | none => simp [hx] at hprev
          | some x => simp [bfsIter_mono_some G hx (r + 1) (Nat.le_succ r)]
        · have hkeq : k = r + 1 := by omega
          subst hkeq
          have hval' :
              (G.induce {v : V | alive v = true}).edist ⟨q, hq⟩ ⟨u, hu⟩ = (r : ℕ∞) + 1 := by
            simpa only [Nat.cast_add, Nat.cast_one] using hval
          obtain ⟨⟨w, hw_a⟩, hw_adj, hw_ed⟩ :=
            SimpleGraph.exists_adj_edist_eq_of_edist_eq_add_one hval'
          have hw_some : (bfsIter G id alive isRoot r w).isSome :=
            (ih w).2 ⟨hw_a, q, hq, hqr, le_of_eq hw_ed⟩
          simp only [bfsIter, bfsStep]
          cases hu_prev : bfsIter G id alive isRoot r u with
          | some x => simp
          | none =>
            simp only [hu, ↓reduceIte]
            have hne_set :
                ((G.neighborFinset u).filter fun z =>
                  (bfsIter G id alive isRoot r z).isSome) ≠ ∅ := by
              apply Finset.ne_empty_of_mem (a := w)
              simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
              exact ⟨hw_adj.symm, hw_some⟩
            cases hm : minById id ((G.neighborFinset u).filter fun z =>
                (bfsIter G id alive isRoot r z).isSome) with
            | none => exact absurd ((minById_eq_none_iff _ _).1 hm) hne_set
            | some w₀ =>
              obtain ⟨hw₀_mem, _⟩ := (minById_eq_some_iff hid).1 hm
              simp only [Finset.mem_filter] at hw₀_mem
              cases hw₀_st : bfsIter G id alive isRoot r w₀ with
              | none => simp [hw₀_st] at hw₀_mem
              | some pw =>
                rcases pw with ⟨_, _, _⟩
                simp only [hw₀_st, Option.isSome_some]

/-- The BFS forest produced by `R` rounds of `bfsIter`. -/
@[expose] noncomputable def bfsForest (id : V → ℕ) (alive isRoot : V → Bool) (R : ℕ) :
    ForestState V where
  alive u := (bfsIter G id alive isRoot R u).isSome
  root u := match bfsIter G id alive isRoot R u with | some (rt, _, _) => rt | none => u
  parent u := match bfsIter G id alive isRoot R u with | some (_, par, _) => par | none => none
  depth u := match bfsIter G id alive isRoot R u with | some (_, _, d) => d | none => 0

/-- Root projection of `bfsForest` when `bfsIter` reaches `u`. -/
theorem bfsForest_root_of_some {id : V → ℕ} {alive isRoot : V → Bool} {R : ℕ} {u rt : V}
    {par : Option V} {d : ℕ} (h : bfsIter G id alive isRoot R u = some (rt, par, d)) :
    (bfsForest G id alive isRoot R).root u = rt := by
  simp only [bfsForest, h]

/-- Parent projection of `bfsForest` when `bfsIter` reaches `u`. -/
theorem bfsForest_parent_of_some {id : V → ℕ} {alive isRoot : V → Bool} {R : ℕ} {u rt : V}
    {par : Option V} {d : ℕ} (h : bfsIter G id alive isRoot R u = some (rt, par, d)) :
    (bfsForest G id alive isRoot R).parent u = par := by
  simp only [bfsForest, h]

/-- Depth projection of `bfsForest` when `bfsIter` reaches `u`. -/
theorem bfsForest_depth_of_some {id : V → ℕ} {alive isRoot : V → Bool} {R : ℕ} {u rt : V}
    {par : Option V} {d : ℕ} (h : bfsIter G id alive isRoot R u = some (rt, par, d)) :
    (bfsForest G id alive isRoot R).depth u = d := by
  simp only [bfsForest, h]

/-- If `Q = {q | isRoot q.1 = true}` is `R`-ruling in `G[{v | alive v = true}]` and `R ≤ D`, then
`bfsForest G id alive isRoot D` covers all alive vertices, is a valid rooted forest with root set
`Q`, has depth at most `R` everywhere, and satisfies the BFS neighbor inequality
`depth u ≤ depth v + 1`. -/
theorem bfsForest_properties {id : V → ℕ} (hid : Function.Injective id)
    {alive isRoot : V → Bool} {R D : ℕ} (hRD : R ≤ D)
    (hrul : IsRulingSet (G.induce {v : V | alive v = true}) R {q | isRoot q.1 = true}) :
    let F := bfsForest G id alive isRoot D
    F.alive = alive ∧
    ValidForest G F ∧
    (∀ u, alive u = true → (F.parent u = none ↔ isRoot u = true)) ∧
    (∀ u, alive u = true → F.depth u ≤ R) ∧
    (∀ u v, alive u = true → alive v = true → G.Adj u v → F.depth u ≤ F.depth v + 1) := by
  have hall_reached : ∀ u, alive u = true → (bfsIter G id alive isRoot R u).isSome := by
    intro u hu
    obtain ⟨⟨q, hq⟩, hqr, hed⟩ := isRulingSet_iff.1 hrul ⟨u, hu⟩
    exact (bfsIter_isSome_iff G hid R u).2 ⟨hu, q, hq, hqr, hed⟩
  have hD_eq_R : ∀ u, bfsIter G id alive isRoot D u = bfsIter G id alive isRoot R u := by
    intro u
    cases hu : alive u with
    | false =>
      have h1 : bfsIter G id alive isRoot D u = none := by
        cases h : bfsIter G id alive isRoot D u with
        | none => rfl
        | some x =>
          have hs : (bfsIter G id alive isRoot D u).isSome = true := by simp [h]
          obtain ⟨ha, _⟩ := (bfsIter_isSome_iff G hid D u).1 hs
          rw [hu] at ha; cases ha
      have h2 : bfsIter G id alive isRoot R u = none := by
        cases h : bfsIter G id alive isRoot R u with
        | none => rfl
        | some x =>
          have hs : (bfsIter G id alive isRoot R u).isSome = true := by simp [h]
          obtain ⟨ha, _⟩ := (bfsIter_isSome_iff G hid R u).1 hs
          rw [hu] at ha; cases ha
      rw [h1, h2]
    | true =>
      cases hx : bfsIter G id alive isRoot R u with
      | none =>
        have := hall_reached u hu
        simp [hx] at this
      | some x =>
        exact bfsIter_mono_some G hx D hRD
  have halive : (bfsForest G id alive isRoot D).alive = alive := by
    funext u
    simp only [bfsForest, hD_eq_R u]
    cases hu : alive u with
    | true => exact hall_reached u hu
    | false =>
      cases h : (bfsIter G id alive isRoot R u).isSome with
      | false => rfl
      | true =>
        obtain ⟨ha, _⟩ := (bfsIter_isSome_iff G hid R u).1 h
        rw [hu] at ha; cases ha
  refine ⟨halive, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro u hu
      rw [halive] at hu ⊢
      simp only [bfsForest, hD_eq_R u]
      cases hx : bfsIter G id alive isRoot R u with
      | none => have := hall_reached u hu; simp [hx] at this
      | some x =>
        rcases x with ⟨rt, par, d⟩
        exact (bfsIter_spec G hid R u rt par d hx).2.2.1
    · intro u hu
      rw [halive] at hu
      simp only [bfsForest, hD_eq_R u]
      cases hx : bfsIter G id alive isRoot R u with
      | none => have := hall_reached u hu; simp [hx] at this
      | some x =>
        rcases x with ⟨rt, par, d⟩
        exact (bfsIter_spec G hid R u rt par d hx).2.2.2.2.1
    · intro u hu hpar
      rw [halive] at hu
      simp only [bfsForest, hD_eq_R u] at hpar ⊢
      cases hx : bfsIter G id alive isRoot R u with
      | none => have := hall_reached u hu; simp [hx] at this
      | some x =>
        rcases x with ⟨rt, par, d⟩
        rw [hx] at hpar
        exact (bfsIter_spec G hid R u rt par d hx).2.2.2.2.2.1 hpar
    · intro u p hu hpar
      rw [halive] at hu
      simp only [bfsForest, hD_eq_R u, hD_eq_R p] at hpar ⊢
      cases hx : bfsIter G id alive isRoot R u with
      | none => have := hall_reached u hu; simp [hx] at this
      | some x =>
        rcases x with ⟨rt, par, d⟩
        rw [hx] at hpar
        dsimp only at hpar ⊢
        obtain ⟨hadj, pp, hpp, hd1⟩ :=
          (bfsIter_spec G hid R u rt par d hx).2.2.2.2.2.2.1 p hpar
        rw [hpp]
        dsimp only
        exact ⟨rfl, hadj, rfl, by omega⟩
  · intro u hu
    simp only [bfsForest, hD_eq_R u]
    cases hx : bfsIter G id alive isRoot R u with
    | none => have := hall_reached u hu; simp [hx] at this
    | some x =>
      rcases x with ⟨rt, par, d⟩
      dsimp only
      obtain ⟨_, _, _, hrt_r, _, hrpn, _, _, _⟩ := bfsIter_spec G hid R u rt par d hx
      constructor
      · intro hpar
        exact (hrpn hpar) ▸ hrt_r
      · intro hir
        have h0 : bfsIter G id alive isRoot 0 u = some (u, none, 0) := by
          simp [bfsIter, bfsInit, hu, hir]
        have hR := bfsIter_mono_some G h0 R (Nat.zero_le R)
        rw [hx] at hR
        simp only [Option.some.injEq, Prod.mk.injEq] at hR
        exact hR.2.1
  · intro u hu
    simp only [bfsForest, hD_eq_R u]
    cases hx : bfsIter G id alive isRoot R u with
    | none => have := hall_reached u hu; simp [hx] at this
    | some x =>
      rcases x with ⟨rt, par, d⟩
      exact (bfsIter_spec G hid R u rt par d hx).2.1
  · intro u v hu hv hadj
    simp only [bfsForest, hD_eq_R u, hD_eq_R v]
    cases hxu : bfsIter G id alive isRoot R u with
    | none => have := hall_reached u hu; simp [hxu] at this
    | some xu =>
      cases hxv : bfsIter G id alive isRoot R v with
      | none => have := hall_reached v hv; simp [hxv] at this
      | some xv =>
        rcases xu with ⟨rtu, paru, du⟩
        rcases xv with ⟨rtv, parv, dv⟩
        dsimp only
        obtain ⟨_, _, _, _, _, _, _, _, hdu_lt⟩ := bfsIter_spec G hid R u rtu paru du hxu
        obtain ⟨_, _, _, _, _, _, _, hdv_eq, _⟩ := bfsIter_spec G hid R v rtv parv dv hxv
        by_contra hgt
        have hlt : dv + 1 < du := by omega
        have hnone : bfsIter G id alive isRoot (dv + 1) u = none := hdu_lt (dv + 1) hlt
        have hnone_dv : bfsIter G id alive isRoot dv u = none := hdu_lt dv (by omega)
        simp only [bfsIter, bfsStep, hnone_dv, hu, ↓reduceIte] at hnone
        have hne_set :
            ((G.neighborFinset u).filter fun z =>
              (bfsIter G id alive isRoot dv z).isSome) ≠ ∅ := by
          apply Finset.ne_empty_of_mem (a := v)
          simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
          exact ⟨hadj, by simp [hdv_eq]⟩
        cases hm : minById id ((G.neighborFinset u).filter fun z =>
            (bfsIter G id alive isRoot dv z).isSome) with
        | none => exact absurd ((minById_eq_none_iff _ _).1 hm) hne_set
        | some w₀ =>
          obtain ⟨hw₀_mem, _⟩ := (minById_eq_some_iff hid).1 hm
          simp only [Finset.mem_filter] at hw₀_mem
          cases hw₀_st : bfsIter G id alive isRoot dv w₀ with
          | none => simp [hw₀_st] at hw₀_mem
          | some pw =>
            rcases pw with ⟨_, _, _⟩
            rw [hm] at hnone
            dsimp only at hnone
            rw [hw₀_st] at hnone
            cases hnone

end BFS

end Papers.arxiv_2210_11784
