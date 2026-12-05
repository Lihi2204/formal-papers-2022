module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: František Mráz, Friedrich Otto,
   "Non-Returning Finite Automata With Translucent Letters", arXiv:2208.14729,
   https://arxiv.org/abs/2208.14729, DOI: https://doi.org/10.4204/EPTCS.367.10. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_14729.ClosureNFA
public import Papers.arxiv_2208_14729.Separations
public import Papers.arxiv_2208_14729.InclusionAndUnary
import Mathlib.Basic.Finite.Sum

/-!
# Theorem 17 (`L(nrDFAwtl)` Closure & Non-Closure) and Hierarchy Corollaries

This module completes Section 3 (`main.tex:1074-1128`) and the Figure 1 hierarchy separations
(`main.tex:985-1010`):
- **Theorem 17 (`ThmClosureNRDFAwtl`, `main.tex:1074-1128`)**: `L(nrDFAwtl)` is closed under
  complementation and disjoint shuffle, and is not closed under union, intersection, or
  alphabetic morphisms.
- **Figure 1 hierarchy separations**: `L(nrDFAwtl) ⊂ L(nrNFAwtl)`, and `L(NFAwtl)` and
  `L(nrDFAwtl)` are incomparable under inclusion.
-/

public section

namespace Papers.arxiv_2208_14729

open NrNFAwtl

/-! ## Non-Closure of `L(nrDFAwtl)` under Union, Intersection, and Alphabetic Morphisms -/

/-- The language `L₁ = { w ∈ {a, b}* | |w|_a = |w|_b }` (`main.tex:1082`). -/
def langEqAB : Language AB :=
  { w | w.count .a = w.count .b }

/-- The language `L₂ = { w ∈ {a, b}* | |w|_b = 2|w|_a }` (`main.tex:1083`). -/
def langTwoAB : Language AB :=
  { w | w.count .b = 2 * w.count .a }

/-- 3-state `DFAwtl` accepting `langEqAB`. -/
inductive EqABState where
  /-- Balanced state `q₀` (initial and accepting). -/ | q0
  /-- Waiting for `b` after reading `a`. -/ | needB
  /-- Waiting for `a` after reading `b`. -/ | needA
  deriving DecidableEq

/-- `Finite` instance for `EqABState`. -/
instance : Finite EqABState :=
  Finite.of_equiv (Fin 3)
    { toFun := fun | 0 => .q0 | 1 => .needB | 2 => .needA
      invFun := fun | .q0 => 0 | .needB => 1 | .needA => 2
      left_inv := fun i => by match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
      right_inv := fun s => by cases s <;> rfl }

/-- 3-state `DFAwtl` accepting `langEqAB`. -/
def eqABAuto : NFAwtl EqABState AB where
  tau
    | .q0 => ∅
    | .needB => {.a}
    | .needA => {.b}
  init := {.q0}
  accept := {.q0}
  delta
    | .q0, .a => {.needB}
    | .q0, .b => {.needA}
    | .needB, .b => {.q0}
    | .needA, .a => {.q0}
    | _, _ => ∅
  translucent_delta s c hc := by cases s <;> cases c <;> simp_all

/-- `eqABAuto` is deterministic (`DFAwtl`). -/
theorem eqABAuto_isDet : eqABAuto.IsDet := by
  rw [NFAwtl.isDet_iff]
  refine ⟨⟨.q0, rfl, fun _ h => h⟩, fun s c x hx y hy => ?_⟩
  cases s <;> cases c <;> simp_all [eqABAuto]

private theorem nfa_steps_cons_of_tau_empty {Q α : Type*} {A : NFAwtl Q α} {q : Q} {c : α}
    {rest : List α} (htau : A.tau q = ∅)
    (hsteps : A.Steps (.running q (c :: rest)) .accept) :
    ∃ q' ∈ A.delta q c, A.Steps (.running q' rest) .accept := by
  cases hsteps using Relation.ReflTransGen.head_induction_on with
  | head hstep hrest =>
    rcases hstep.cases_running with
      ⟨q₁, u, v, d, hEq, hu, _, hq₁, rfl⟩ |
      ⟨_, _, _, _, _, _, _, rfl⟩ | ⟨hw, _, _⟩ | ⟨hw, _, _⟩
    · have hu' : u = [] := by
        cases u with
        | nil => rfl
        | cons x _ =>
          have hx := hu x List.mem_cons_self
          rw [htau] at hx; exact False.elim hx
      subst hu'
      simp only [List.nil_append, List.cons.injEq] at hEq
      obtain ⟨rfl, rfl⟩ := hEq
      exact ⟨q₁, hq₁, hrest⟩
    · cases hrest using Relation.ReflTransGen.head_induction_on with
      | head hbad _ => exact False.elim (NFAwtl.not_step_reject hbad)
    · have hc := hw c List.mem_cons_self; rw [htau] at hc; exact False.elim hc
    · have hc := hw c List.mem_cons_self; rw [htau] at hc; exact False.elim hc

private theorem nfa_steps_nonacc_read {Q α : Type*} {A : NFAwtl Q α} {q : Q} {w : List α}
    (hnotacc : q ∉ A.accept) (hsteps : A.Steps (.running q w) .accept) :
    ∃ q' u v a, w = u ++ a :: v ∧ (∀ b ∈ u, b ∈ A.tau q) ∧ a ∉ A.tau q ∧
      q' ∈ A.delta q a ∧ A.Steps (.running q' (u ++ v)) .accept := by
  cases hsteps using Relation.ReflTransGen.head_induction_on with
  | head hstep hrest =>
    rcases hstep.cases_running with
      ⟨q', u, v, a, hEq, hu, ha, hq', rfl⟩ |
      ⟨_, _, _, _, _, _, _, rfl⟩ | ⟨_, hacc, _⟩ | ⟨_, _, rfl⟩
    · exact ⟨q', u, v, a, hEq, hu, ha, hq', hrest⟩
    · cases hrest using Relation.ReflTransGen.head_induction_on with
      | head hbad _ => exact False.elim (NFAwtl.not_step_reject hbad)
    · exact False.elim (hnotacc hacc)
    · cases hrest using Relation.ReflTransGen.head_induction_on with
      | head hbad _ => exact False.elim (NFAwtl.not_step_reject hbad)

private theorem eqABAuto_steps_q0_iff (w : List AB) :
    eqABAuto.Steps (.running .q0 w) .accept ↔ w.count .a = w.count .b := by
  induction hw : w.length using Nat.strong_induction_on generalizing w with
  | ind n ih =>
    subst hw
    cases w with
    | nil =>
      exact ⟨fun _ => rfl, fun _ => .head (.acceptEnd (by simp) rfl) .refl⟩
    | cons c rest =>
      constructor
      · intro hsteps
        obtain ⟨q₁, hq₁, hrest⟩ := nfa_steps_cons_of_tau_empty rfl hsteps
        cases c with
        | a =>
          simp only [eqABAuto, Set.mem_singleton_iff] at hq₁; subst hq₁
          obtain ⟨q₂, u₂, v₂, d₂, hEq₂, _, ha₂, hq₂, hrest₂⟩ :=
            nfa_steps_nonacc_read (by simp [eqABAuto]) hrest
          cases d₂ with
          | a => exact False.elim (ha₂ rfl)
          | b =>
            simp only [eqABAuto, Set.mem_singleton_iff] at hq₂; subst hq₂
            have hsub := (ih (u₂ ++ v₂).length
              (by rw [hEq₂]; simp only [List.length_append, List.length_cons]; omega)
              (u₂ ++ v₂) rfl).mp hrest₂
            rw [hEq₂]
            simp only [List.count_cons, List.count_append, beq_iff_eq, reduceCtorEq,
              ↓reduceIte] at hsub ⊢
            omega
        | b =>
          simp only [eqABAuto, Set.mem_singleton_iff] at hq₁; subst hq₁
          obtain ⟨q₂, u₂, v₂, d₂, hEq₂, _, ha₂, hq₂, hrest₂⟩ :=
            nfa_steps_nonacc_read (by simp [eqABAuto]) hrest
          cases d₂ with
          | b => exact False.elim (ha₂ rfl)
          | a =>
            simp only [eqABAuto, Set.mem_singleton_iff] at hq₂; subst hq₂
            have hsub := (ih (u₂ ++ v₂).length
              (by rw [hEq₂]; simp only [List.length_append, List.length_cons]; omega)
              (u₂ ++ v₂) rfl).mp hrest₂
            rw [hEq₂]
            simp only [List.count_cons, List.count_append, beq_iff_eq, reduceCtorEq,
              ↓reduceIte] at hsub ⊢
            omega
      · intro hcnt
        cases c with
        | a =>
          rcases NFAwtl.exists_all_or_split ({AB.a} : Set AB) rest with
            hall | ⟨u, d, v, rfl, hu, hd⟩
          · have hb0 : rest.count AB.b = 0 := List.count_eq_zero.mpr (fun hm => by
              have : AB.b = AB.a := hall .b hm; cases this)
            simp only [List.count_cons, beq_iff_eq, reduceCtorEq, ↓reduceIte, hb0] at hcnt
            omega
          · cases d with
            | a => exact False.elim (hd rfl)
            | b =>
              have h1 : eqABAuto.Step (.running .q0 ([] ++ AB.a :: (u ++ .b :: v)))
                  (.running .needB ([] ++ (u ++ .b :: v))) :=
                .read (by simp) (by simp [eqABAuto]) (by simp [eqABAuto])
              have h2 : eqABAuto.Step (.running .needB (u ++ AB.b :: v)) (.running .q0 (u ++ v)) :=
                .read hu (by simp [eqABAuto]) (by simp [eqABAuto])
              have hsub : (u ++ v).count .a = (u ++ v).count .b := by
                simp only [List.count_cons, List.count_append, beq_iff_eq, reduceCtorEq,
                  ↓reduceIte] at hcnt ⊢
                omega
              exact .head h1 (.head h2 ((ih (u ++ v).length
                (by simp only [List.length_append, List.length_cons]; omega)
                  (u ++ v) rfl).mpr hsub))
        | b =>
          rcases NFAwtl.exists_all_or_split ({AB.b} : Set AB) rest with
            hall | ⟨u, d, v, rfl, hu, hd⟩
          · have ha0 : rest.count AB.a = 0 := List.count_eq_zero.mpr (fun hm => by
              have : AB.a = AB.b := hall .a hm; cases this)
            simp only [List.count_cons, beq_iff_eq, reduceCtorEq, ↓reduceIte, ha0] at hcnt
            omega
          · cases d with
            | b => exact False.elim (hd rfl)
            | a =>
              have h1 : eqABAuto.Step (.running .q0 ([] ++ AB.b :: (u ++ .a :: v)))
                  (.running .needA ([] ++ (u ++ .a :: v))) :=
                .read (by simp) (by simp [eqABAuto]) (by simp [eqABAuto])
              have h2 : eqABAuto.Step (.running .needA (u ++ AB.a :: v)) (.running .q0 (u ++ v)) :=
                .read hu (by simp [eqABAuto]) (by simp [eqABAuto])
              have hsub : (u ++ v).count .a = (u ++ v).count .b := by
                simp only [List.count_cons, List.count_append, beq_iff_eq, reduceCtorEq,
                  ↓reduceIte] at hcnt ⊢
                omega
              exact .head h1 (.head h2 ((ih (u ++ v).length
                (by simp only [List.length_append, List.length_cons]; omega)
                  (u ++ v) rfl).mpr hsub))

/-- `langEqAB` is accepted by the `DFAwtl` `eqABAuto`. -/
theorem eqABAuto_language : eqABAuto.language = langEqAB := by
  ext w
  simp only [NFAwtl.mem_language_iff, NFAwtl.accepts_iff, langEqAB]
  constructor
  · rintro ⟨q, hq, hsteps⟩
    simp only [eqABAuto, Set.mem_singleton_iff] at hq; subst hq
    exact (eqABAuto_steps_q0_iff w).mp hsteps
  · intro h
    exact ⟨.q0, rfl, (eqABAuto_steps_q0_iff w).mpr h⟩

/-- `langEqAB ∈ L(DFAwtl)`. -/
theorem langEqAB_inDFAwtl : InDFAwtl langEqAB := by
  rw [← eqABAuto_language]
  exact inDFAwtl_of_finite eqABAuto eqABAuto_isDet

/-- 4-state `DFAwtl` accepting `langTwoAB = { w | |w|_b = 2|w|_a }`. -/
inductive TwoABState where
  /-- Balanced state `q₀` (initial and accepting). -/ | q0
  /-- Saw `a`, need two `b`s. -/ | need2B
  /-- Need one more `b` to complete a `(a, b, b)` triple. -/ | need1B
  /-- Saw `b`, waiting for `a` (then one more `b`). -/ | have1B
  deriving DecidableEq

/-- `Finite` instance for `TwoABState`. -/
instance : Finite TwoABState :=
  Finite.of_equiv (Fin 4)
    { toFun := fun | 0 => .q0 | 1 => .need2B | 2 => .need1B | 3 => .have1B
      invFun := fun | .q0 => 0 | .need2B => 1 | .need1B => 2 | .have1B => 3
      left_inv := fun i => by
        match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl
      right_inv := fun s => by cases s <;> rfl }

/-- 4-state `DFAwtl` accepting `langTwoAB`. -/
def twoABAuto : NFAwtl TwoABState AB where
  tau
    | .q0 => ∅
    | .need2B => {.a}
    | .need1B => {.a}
    | .have1B => {.b}
  init := {.q0}
  accept := {.q0}
  delta
    | .q0, .a => {.need2B}
    | .q0, .b => {.have1B}
    | .need2B, .b => {.need1B}
    | .need1B, .b => {.q0}
    | .have1B, .a => {.need1B}
    | _, _ => ∅
  translucent_delta s c hc := by cases s <;> cases c <;> simp_all

/-- `twoABAuto` is deterministic (`DFAwtl`). -/
theorem twoABAuto_isDet : twoABAuto.IsDet := by
  rw [NFAwtl.isDet_iff]
  refine ⟨⟨.q0, rfl, fun _ h => h⟩, fun s c x hx y hy => ?_⟩
  cases s <;> cases c <;> simp_all [twoABAuto]

private theorem twoABAuto_need1B_iff (w : List AB)
    (ih : ∀ m < w.length, ∀ w' : List AB, w'.length = m →
      (twoABAuto.Steps (.running .q0 w') .accept ↔ w'.count .b = 2 * w'.count .a)) :
    twoABAuto.Steps (.running .need1B w) .accept ↔ w.count .b = 2 * w.count .a + 1 := by
  constructor
  · intro hst
    cases hst using Relation.ReflTransGen.head_induction_on with
    | head hstep hrest =>
      rcases hstep.cases_running with
        ⟨q₂, u, v, d, hEq, hu, hd, hq₂, rfl⟩ |
        ⟨_, _, _, _, _, _, _, rfl⟩ | ⟨_, hacc, _⟩ | ⟨_, _, rfl⟩
      · cases d with
        | a => exact False.elim (hd rfl)
        | b =>
          simp only [twoABAuto, Set.mem_singleton_iff] at hq₂; subst hq₂
          have hsub := (ih (u ++ v).length
            (by rw [hEq]; simp only [List.length_append, List.length_cons]; omega)
            (u ++ v) rfl).mp hrest
          rw [hEq]
          simp only [List.count_append, List.count_cons, beq_iff_eq, reduceCtorEq,
            ↓reduceIte] at hsub ⊢
          omega
      · cases hrest using Relation.ReflTransGen.head_induction_on with
        | head hbad _ => exact False.elim (NFAwtl.not_step_reject hbad)
      · simp [twoABAuto] at hacc
      · cases hrest using Relation.ReflTransGen.head_induction_on with
        | head hbad _ => exact False.elim (NFAwtl.not_step_reject hbad)
  · intro hcnt
    rcases NFAwtl.exists_all_or_split ({AB.a} : Set AB) w with
      hall | ⟨u, d, v, rfl, hu, hd⟩
    · have hb0 : w.count AB.b = 0 := List.count_eq_zero.mpr (fun hm => by
        have : AB.b = AB.a := hall .b hm; cases this)
      omega
    · cases d with
      | a => exact False.elim (hd rfl)
      | b =>
        have hstep : twoABAuto.Step (.running .need1B (u ++ AB.b :: v)) (.running .q0 (u ++ v)) :=
          .read hu (by simp [twoABAuto]) (by simp [twoABAuto])
        have hsub : (u ++ v).count .b = 2 * (u ++ v).count .a := by
          simp only [List.count_append, List.count_cons, beq_iff_eq, reduceCtorEq,
            ↓reduceIte] at hcnt ⊢
          omega
        exact .head hstep ((ih (u ++ v).length
          (by simp only [List.length_append, List.length_cons]; omega) (u ++ v) rfl).mpr hsub)

private theorem twoABAuto_steps_q0_iff (w : List AB) :
    twoABAuto.Steps (.running .q0 w) .accept ↔ w.count .b = 2 * w.count .a := by
  induction hw : w.length using Nat.strong_induction_on generalizing w with
  | ind n ih =>
    subst hw
    cases w with
    | nil =>
      exact ⟨fun _ => rfl, fun _ => .head (.acceptEnd (by simp) rfl) .refl⟩
    | cons c rest =>
      constructor
      · intro hsteps
        obtain ⟨q₁, hq₁, hrest⟩ := nfa_steps_cons_of_tau_empty rfl hsteps
        cases c with
        | a =>
          simp only [twoABAuto, Set.mem_singleton_iff] at hq₁; subst hq₁
          obtain ⟨q₂, u₂, v₂, d₂, hEq₂, _, ha₂, hq₂, hrest₂⟩ :=
            nfa_steps_nonacc_read (by simp [twoABAuto]) hrest
          cases d₂ with
          | a => exact False.elim (ha₂ rfl)
          | b =>
            simp only [twoABAuto, Set.mem_singleton_iff] at hq₂; subst hq₂
            have hsub := (twoABAuto_need1B_iff (u₂ ++ v₂) (fun m hm =>
              ih m (by
                rw [hEq₂]; simp only [List.length_cons, List.length_append] at hm ⊢
                omega))).mp
              hrest₂
            rw [hEq₂]
            simp only [List.count_cons, List.count_append, beq_iff_eq, reduceCtorEq,
              ↓reduceIte] at hsub ⊢
            omega
        | b =>
          simp only [twoABAuto, Set.mem_singleton_iff] at hq₁; subst hq₁
          obtain ⟨q₂, u₂, v₂, d₂, hEq₂, _, ha₂, hq₂, hrest₂⟩ :=
            nfa_steps_nonacc_read (by simp [twoABAuto]) hrest
          cases d₂ with
          | b => exact False.elim (ha₂ rfl)
          | a =>
            simp only [twoABAuto, Set.mem_singleton_iff] at hq₂; subst hq₂
            have hsub := (twoABAuto_need1B_iff (u₂ ++ v₂) (fun m hm =>
              ih m (by
                rw [hEq₂]; simp only [List.length_cons, List.length_append] at hm ⊢
                omega))).mp
              hrest₂
            rw [hEq₂]
            simp only [List.count_cons, List.count_append, beq_iff_eq, reduceCtorEq,
              ↓reduceIte] at hsub ⊢
            omega
      · intro hcnt
        cases c with
        | a =>
          rcases NFAwtl.exists_all_or_split ({AB.a} : Set AB) rest with
            hall | ⟨u, d, v, rfl, hu, hd⟩
          · have hb0 : rest.count AB.b = 0 := List.count_eq_zero.mpr (fun hm => by
              have : AB.b = AB.a := hall .b hm; cases this)
            simp only [List.count_cons, beq_iff_eq, reduceCtorEq, ↓reduceIte, hb0] at hcnt
            omega
          · cases d with
            | a => exact False.elim (hd rfl)
            | b =>
              have h1 : twoABAuto.Step (.running .q0 ([] ++ AB.a :: (u ++ .b :: v)))
                  (.running .need2B ([] ++ (u ++ .b :: v))) :=
                .read (by simp) (by simp [twoABAuto]) (by simp [twoABAuto])
              have h2 : twoABAuto.Step (.running .need2B (u ++ AB.b :: v))
                  (.running .need1B (u ++ v)) :=
                .read hu (by simp [twoABAuto]) (by simp [twoABAuto])
              have hsub : (u ++ v).count .b = 2 * (u ++ v).count .a + 1 := by
                simp only [List.count_cons, List.count_append, beq_iff_eq, reduceCtorEq,
                  ↓reduceIte] at hcnt ⊢
                omega
              exact .head h1 (.head h2 ((twoABAuto_need1B_iff (u ++ v) (fun m hm =>
                ih m (by
                  simp only [List.length_cons, List.length_append] at hm ⊢; omega))).mpr hsub))
        | b =>
          rcases NFAwtl.exists_all_or_split ({AB.b} : Set AB) rest with
            hall | ⟨u, d, v, rfl, hu, hd⟩
          · have ha0 : rest.count AB.a = 0 := List.count_eq_zero.mpr (fun hm => by
              have : AB.a = AB.b := hall .a hm; cases this)
            simp only [List.count_cons, beq_iff_eq, reduceCtorEq, ↓reduceIte, ha0] at hcnt
          · cases d with
            | b => exact False.elim (hd rfl)
            | a =>
              have h1 : twoABAuto.Step (.running .q0 ([] ++ AB.b :: (u ++ .a :: v)))
                  (.running .have1B ([] ++ (u ++ .a :: v))) :=
                .read (by simp) (by simp [twoABAuto]) (by simp [twoABAuto])
              have h2 : twoABAuto.Step (.running .have1B (u ++ AB.a :: v))
                  (.running .need1B (u ++ v)) :=
                .read hu (by simp [twoABAuto]) (by simp [twoABAuto])
              have hsub : (u ++ v).count .b = 2 * (u ++ v).count .a + 1 := by
                simp only [List.count_cons, List.count_append, beq_iff_eq, reduceCtorEq,
                  ↓reduceIte] at hcnt ⊢
                omega
              exact .head h1 (.head h2 ((twoABAuto_need1B_iff (u ++ v) (fun m hm =>
                ih m (by
                  simp only [List.length_cons, List.length_append] at hm ⊢; omega))).mpr hsub))

/-- `langTwoAB` is accepted by the `DFAwtl` `twoABAuto`. -/
theorem twoABAuto_language : twoABAuto.language = langTwoAB := by
  ext w
  simp only [NFAwtl.mem_language_iff, NFAwtl.accepts_iff, langTwoAB]
  constructor
  · rintro ⟨q, hq, hsteps⟩
    simp only [twoABAuto, Set.mem_singleton_iff] at hq; subst hq
    exact (twoABAuto_steps_q0_iff w).mp hsteps
  · intro h
    exact ⟨.q0, rfl, (twoABAuto_steps_q0_iff w).mpr h⟩

/-- `langTwoAB ∈ L(DFAwtl)`. -/
theorem langTwoAB_inDFAwtl : InDFAwtl langTwoAB := by
  rw [← twoABAuto_language]
  exact inDFAwtl_of_finite twoABAuto twoABAuto_isDet

/-- `langEqAB + langTwoAB = langVee`. -/
theorem langEqAB_union_langTwoAB : langEqAB + langTwoAB = langVee := by
  ext w
  simp only [langEqAB, langTwoAB, mem_langVee_iff]
  constructor
  · rintro (h | h)
    · exact ⟨w.count .a, rfl, Or.inl h.symm⟩
    · exact ⟨w.count .a, rfl, Or.inr h⟩
  · rintro ⟨n, rfl, h | h⟩
    · exact Or.inl h.symm
    · exact Or.inr h

/-- The preimage language `L = { w ∈ {a,b}* | |w|_a = |w|_b } ∪ { w ∈ {a,c}* | |w|_c = 2|w|_a }`
used to disprove closure of `L(nrDFAwtl)` under alphabetic morphisms (`main.tex:1122`). -/
def langMorphSrc : Language ABC :=
  { w | ((∀ x ∈ w, x = .a ∨ x = .b) ∧ w.count .a = w.count .b) ∨
        ((∀ x ∈ w, x = .a ∨ x = .c) ∧ w.count .c = 2 * w.count .a) }

/-- The alphabetic morphism `φ : {a, b, c} → {a, b}` sending `a ↦ a`, `b ↦ b`, `c ↦ b`
(`main.tex:1123-1124`). -/
def morphABCtoAB : ABC → AB
  | .a => .a
  | .b => .b
  | .c => .b

/-- Seven-state `DFAwtl` accepting `langMorphSrc`. -/
inductive MorphSrcState where
  /-- Initial accepting state `q₀`. -/ | q0
  /-- Saw `a` from `q₀`, scanning past `a`s to see whether `b` or `c` occurs first. -/ | qDecide
  /-- Balanced `{a, b}` mode (accepting). -/ | qAB0
  /-- `{a, b}` mode waiting for `b`. -/ | qABNeedB
  /-- `{a, b}` mode waiting for `a`. -/ | qABNeedA
  /-- Balanced `{a, c}` mode (accepting). -/ | qAC0
  /-- `{a, c}` mode needing two `c`s. -/ | qACNeed2C
  /-- `{a, c}` mode needing one `c`. -/ | qACNeed1C
  /-- `{a, c}` mode having one `c`, waiting for `a`. -/ | qACHave1C
  deriving DecidableEq

/-- `Finite` instance for `MorphSrcState`. -/
instance : Finite MorphSrcState :=
  Finite.of_equiv (Fin 9)
    { toFun := fun
        | 0 => .q0 | 1 => .qDecide | 2 => .qAB0 | 3 => .qABNeedB | 4 => .qABNeedA
        | 5 => .qAC0 | 6 => .qACNeed2C | 7 => .qACNeed1C | 8 => .qACHave1C
      invFun := fun
        | .q0 => 0 | .qDecide => 1 | .qAB0 => 2 | .qABNeedB => 3 | .qABNeedA => 4
        | .qAC0 => 5 | .qACNeed2C => 6 | .qACNeed1C => 7 | .qACHave1C => 8
      left_inv := fun i => by
        match i with
        | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl
        | ⟨5, _⟩ => rfl | ⟨6, _⟩ => rfl | ⟨7, _⟩ => rfl | ⟨8, _⟩ => rfl
      right_inv := fun s => by cases s <;> rfl }

/-- 9-state `DFAwtl` accepting `langMorphSrc`. -/
def morphSrcAuto : NFAwtl MorphSrcState ABC where
  tau
    | .q0 => ∅
    | .qDecide => {.a}
    | .qAB0 => ∅
    | .qABNeedB => {.a}
    | .qABNeedA => {.b}
    | .qAC0 => ∅
    | .qACNeed2C => {.a}
    | .qACNeed1C => {.a}
    | .qACHave1C => {.c}
  init := {.q0}
  accept := {.q0, .qAB0, .qAC0}
  delta
    | .q0, .a => {.qDecide}
    | .q0, .b => {.qABNeedA}
    | .q0, .c => {.qACHave1C}
    | .qDecide, .b => {.qAB0}
    | .qDecide, .c => {.qACNeed1C}
    | .qAB0, .a => {.qABNeedB}
    | .qAB0, .b => {.qABNeedA}
    | .qABNeedB, .b => {.qAB0}
    | .qABNeedA, .a => {.qAB0}
    | .qAC0, .a => {.qACNeed2C}
    | .qAC0, .c => {.qACHave1C}
    | .qACNeed2C, .c => {.qACNeed1C}
    | .qACNeed1C, .c => {.qAC0}
    | .qACHave1C, .a => {.qACNeed1C}
    | _, _ => ∅
  translucent_delta s ch hc := by cases s <;> cases ch <;> simp_all

/-- `morphSrcAuto` is deterministic (`DFAwtl`). -/
theorem morphSrcAuto_isDet : morphSrcAuto.IsDet := by
  rw [NFAwtl.isDet_iff]
  refine ⟨⟨.q0, rfl, fun _ h => h⟩, fun s ch x hx y hy => ?_⟩
  cases s <;> cases ch <;> simp_all [morphSrcAuto]

private theorem morphSrcAuto_qAB0_iff (w : List ABC) :
    morphSrcAuto.Steps (.running .qAB0 w) .accept ↔
      (∀ x ∈ w, x = .a ∨ x = .b) ∧ w.count .a = w.count .b := by
  induction hw : w.length using Nat.strong_induction_on generalizing w with
  | ind n ih =>
    subst hw
    cases w with
    | nil =>
      exact ⟨fun _ => ⟨(fun _ h => nomatch h), rfl⟩,
        fun _ => .head (.acceptEnd (by simp) (by simp [morphSrcAuto])) .refl⟩
    | cons ch rest =>
      constructor
      · intro hsteps
        obtain ⟨q₁, hq₁, hrest⟩ := nfa_steps_cons_of_tau_empty rfl hsteps
        cases ch with
        | c => simp [morphSrcAuto] at hq₁
        | a =>
          simp only [morphSrcAuto, Set.mem_singleton_iff] at hq₁; subst hq₁
          obtain ⟨q₂, u₂, v₂, d₂, hEq₂, _, ha₂, hq₂, hrest₂⟩ :=
            nfa_steps_nonacc_read (by simp [morphSrcAuto]) hrest
          cases d₂ with
          | a => exact False.elim (ha₂ rfl)
          | c => simp [morphSrcAuto] at hq₂
          | b =>
            simp only [morphSrcAuto, Set.mem_singleton_iff] at hq₂; subst hq₂
            obtain ⟨hab, hcnt⟩ := (ih (u₂ ++ v₂).length
              (by rw [hEq₂]; simp only [List.length_append, List.length_cons]; omega)
              (u₂ ++ v₂) rfl).mp hrest₂
            rw [hEq₂]
            refine ⟨fun x hx => ?_, ?_⟩
            · rcases List.mem_cons.mp hx with rfl | hx
              · exact Or.inl rfl
              · simp only [List.mem_append, List.mem_cons] at hx
                rcases hx with hx | rfl | hx
                · exact hab x (List.mem_append_left _ hx)
                · exact Or.inr rfl
                · exact hab x (List.mem_append_right _ hx)
            · simp only [List.count_cons, List.count_append, beq_iff_eq, reduceCtorEq,
                ↓reduceIte] at hcnt ⊢
              omega
        | b =>
          simp only [morphSrcAuto, Set.mem_singleton_iff] at hq₁; subst hq₁
          obtain ⟨q₂, u₂, v₂, d₂, hEq₂, _, ha₂, hq₂, hrest₂⟩ :=
            nfa_steps_nonacc_read (by simp [morphSrcAuto]) hrest
          cases d₂ with
          | b => exact False.elim (ha₂ rfl)
          | c => simp [morphSrcAuto] at hq₂
          | a =>
            simp only [morphSrcAuto, Set.mem_singleton_iff] at hq₂; subst hq₂
            obtain ⟨hab, hcnt⟩ := (ih (u₂ ++ v₂).length
              (by rw [hEq₂]; simp only [List.length_append, List.length_cons]; omega)
              (u₂ ++ v₂) rfl).mp hrest₂
            rw [hEq₂]
            refine ⟨fun x hx => ?_, ?_⟩
            · rcases List.mem_cons.mp hx with rfl | hx
              · exact Or.inr rfl
              · simp only [List.mem_append, List.mem_cons] at hx
                rcases hx with hx | rfl | hx
                · exact hab x (List.mem_append_left _ hx)
                · exact Or.inl rfl
                · exact hab x (List.mem_append_right _ hx)
            · simp only [List.count_cons, List.count_append, beq_iff_eq, reduceCtorEq,
                ↓reduceIte] at hcnt ⊢
              omega
      · rintro ⟨hab, hcnt⟩
        have hc := hab ch List.mem_cons_self
        have hrest_ab : ∀ x ∈ rest, x = .a ∨ x = .b :=
          fun x hx => hab x (List.mem_cons_of_mem _ hx)
        rcases hc with rfl | rfl
        · rcases NFAwtl.exists_all_or_split ({ABC.a} : Set ABC) rest with
            hall | ⟨u, d, v, rfl, hu, hd⟩
          · have hb0 : rest.count ABC.b = 0 := List.count_eq_zero.mpr (fun hm => by
              have : ABC.b = ABC.a := hall .b hm; cases this)
            simp only [List.count_cons, beq_iff_eq, reduceCtorEq, ↓reduceIte, hb0] at hcnt
            omega
          · rcases hrest_ab d (by simp) with rfl | rfl
            · exact False.elim (hd rfl)
            · have h1 : morphSrcAuto.Step (.running .qAB0 ([] ++ ABC.a :: (u ++ .b :: v)))
                  (.running .qABNeedB ([] ++ (u ++ .b :: v))) :=
                .read (by simp) (by simp [morphSrcAuto]) (by simp [morphSrcAuto])
              have h2 : morphSrcAuto.Step (.running .qABNeedB (u ++ ABC.b :: v))
                  (.running .qAB0 (u ++ v)) :=
                .read hu (by simp [morphSrcAuto]) (by simp [morphSrcAuto])
              have hsub_ab : ∀ x ∈ u ++ v, x = .a ∨ x = .b := fun x hx =>
                hrest_ab x (by simp only [List.mem_append, List.mem_cons] at hx ⊢; tauto)
              have hsub_cnt : (u ++ v).count .a = (u ++ v).count .b := by
                simp only [List.count_cons, List.count_append, beq_iff_eq, reduceCtorEq,
                  ↓reduceIte] at hcnt ⊢
                omega
              exact .head h1 (.head h2 ((ih (u ++ v).length
                (by simp only [List.length_append, List.length_cons]; omega) (u ++ v) rfl).mpr
                ⟨hsub_ab, hsub_cnt⟩))
        · rcases NFAwtl.exists_all_or_split ({ABC.b} : Set ABC) rest with
            hall | ⟨u, d, v, rfl, hu, hd⟩
          · have ha0 : rest.count ABC.a = 0 := List.count_eq_zero.mpr (fun hm => by
              have : ABC.a = ABC.b := hall .a hm; cases this)
            simp only [List.count_cons, beq_iff_eq, reduceCtorEq, ↓reduceIte, ha0] at hcnt
            omega
          · rcases hrest_ab d (by simp) with rfl | rfl
            · have h1 : morphSrcAuto.Step (.running .qAB0 ([] ++ ABC.b :: (u ++ .a :: v)))
                  (.running .qABNeedA ([] ++ (u ++ .a :: v))) :=
                .read (by simp) (by simp [morphSrcAuto]) (by simp [morphSrcAuto])
              have h2 : morphSrcAuto.Step (.running .qABNeedA (u ++ ABC.a :: v))
                  (.running .qAB0 (u ++ v)) :=
                .read hu (by simp [morphSrcAuto]) (by simp [morphSrcAuto])
              have hsub_ab : ∀ x ∈ u ++ v, x = .a ∨ x = .b := fun x hx =>
                hrest_ab x (by simp only [List.mem_append, List.mem_cons] at hx ⊢; tauto)
              have hsub_cnt : (u ++ v).count .a = (u ++ v).count .b := by
                simp only [List.count_cons, List.count_append, beq_iff_eq, reduceCtorEq,
                  ↓reduceIte] at hcnt ⊢
                omega
              exact .head h1 (.head h2 ((ih (u ++ v).length
                (by simp only [List.length_append, List.length_cons]; omega) (u ++ v) rfl).mpr
                ⟨hsub_ab, hsub_cnt⟩))
            · exact False.elim (hd rfl)

private theorem morphSrcAuto_qACNeed1C_iff (w : List ABC)
    (ih : ∀ m < w.length, ∀ w' : List ABC, w'.length = m →
      (morphSrcAuto.Steps (.running .qAC0 w') .accept ↔
        (∀ x ∈ w', x = .a ∨ x = .c) ∧ w'.count .c = 2 * w'.count .a)) :
    morphSrcAuto.Steps (.running .qACNeed1C w) .accept ↔
      (∀ x ∈ w, x = .a ∨ x = .c) ∧ w.count .c = 2 * w.count .a + 1 := by
  constructor
  · intro hst
    cases hst using Relation.ReflTransGen.head_induction_on with
    | head hstep hrest =>
      rcases hstep.cases_running with
        ⟨q₂, u, v, d, hEq, hu, hd, hq₂, rfl⟩ |
        ⟨_, _, _, _, _, _, _, rfl⟩ | ⟨_, hacc, _⟩ | ⟨_, _, rfl⟩
      · cases d with
        | a => exact False.elim (hd rfl)
        | b => simp [morphSrcAuto] at hq₂
        | c =>
          simp only [morphSrcAuto, Set.mem_singleton_iff] at hq₂; subst hq₂
          obtain ⟨hac, hcnt⟩ := (ih (u ++ v).length
            (by rw [hEq]; simp only [List.length_append, List.length_cons]; omega)
            (u ++ v) rfl).mp hrest
          rw [hEq]
          refine ⟨fun x hx => ?_, ?_⟩
          · simp only [List.mem_append, List.mem_cons] at hx
            rcases hx with hx | rfl | hx
            · exact hac x (List.mem_append_left _ hx)
            · exact Or.inr rfl
            · exact hac x (List.mem_append_right _ hx)
          · simp only [List.count_append, List.count_cons, beq_iff_eq, reduceCtorEq,
              ↓reduceIte] at hcnt ⊢
            omega
      · cases hrest using Relation.ReflTransGen.head_induction_on with
        | head hbad _ => exact False.elim (NFAwtl.not_step_reject hbad)
      · simp [morphSrcAuto] at hacc
      · cases hrest using Relation.ReflTransGen.head_induction_on with
        | head hbad _ => exact False.elim (NFAwtl.not_step_reject hbad)
  · rintro ⟨hac, hcnt⟩
    rcases NFAwtl.exists_all_or_split ({ABC.a} : Set ABC) w with
      hall | ⟨u, d, v, rfl, hu, hd⟩
    · have hc0 : w.count ABC.c = 0 := List.count_eq_zero.mpr (fun hm => by
        have : ABC.c = ABC.a := hall .c hm; cases this)
      omega
    · rcases hac d (by simp) with rfl | rfl
      · exact False.elim (hd rfl)
      · have hstep : morphSrcAuto.Step (.running .qACNeed1C (u ++ ABC.c :: v))
            (.running .qAC0 (u ++ v)) :=
          .read hu (by simp [morphSrcAuto]) (by simp [morphSrcAuto])
        have hsub_ac : ∀ x ∈ u ++ v, x = .a ∨ x = .c := fun x hx =>
          hac x (by simp only [List.mem_append, List.mem_cons] at hx ⊢; tauto)
        have hsub_cnt : (u ++ v).count .c = 2 * (u ++ v).count .a := by
          simp only [List.count_append, List.count_cons, beq_iff_eq, reduceCtorEq,
            ↓reduceIte] at hcnt ⊢
          omega
        exact .head hstep ((ih (u ++ v).length
          (by simp only [List.length_append, List.length_cons]; omega) (u ++ v) rfl).mpr
          ⟨hsub_ac, hsub_cnt⟩)

private theorem morphSrcAuto_qAC0_iff (w : List ABC) :
    morphSrcAuto.Steps (.running .qAC0 w) .accept ↔
      (∀ x ∈ w, x = .a ∨ x = .c) ∧ w.count .c = 2 * w.count .a := by
  induction hw : w.length using Nat.strong_induction_on generalizing w with
  | ind n ih =>
    subst hw
    cases w with
    | nil =>
      exact ⟨fun _ => ⟨(fun _ h => nomatch h), rfl⟩,
        fun _ => .head (.acceptEnd (by simp) (by simp [morphSrcAuto])) .refl⟩
    | cons ch rest =>
      constructor
      · intro hsteps
        obtain ⟨q₁, hq₁, hrest⟩ := nfa_steps_cons_of_tau_empty rfl hsteps
        cases ch with
        | b => simp [morphSrcAuto] at hq₁
        | a =>
          simp only [morphSrcAuto, Set.mem_singleton_iff] at hq₁; subst hq₁
          obtain ⟨q₂, u₂, v₂, d₂, hEq₂, _, ha₂, hq₂, hrest₂⟩ :=
            nfa_steps_nonacc_read (by simp [morphSrcAuto]) hrest
          cases d₂ with
          | a => exact False.elim (ha₂ rfl)
          | b => simp [morphSrcAuto] at hq₂
          | c =>
            simp only [morphSrcAuto, Set.mem_singleton_iff] at hq₂; subst hq₂
            obtain ⟨hac, hcnt⟩ := (morphSrcAuto_qACNeed1C_iff (u₂ ++ v₂) (fun m hm =>
              ih m (by
                rw [hEq₂]; simp only [List.length_cons, List.length_append] at hm ⊢
                omega))).mp
              hrest₂
            rw [hEq₂]
            refine ⟨fun x hx => ?_, ?_⟩
            · rcases List.mem_cons.mp hx with rfl | hx
              · exact Or.inl rfl
              · simp only [List.mem_append, List.mem_cons] at hx
                rcases hx with hx | rfl | hx
                · exact hac x (List.mem_append_left _ hx)
                · exact Or.inr rfl
                · exact hac x (List.mem_append_right _ hx)
            · simp only [List.count_cons, List.count_append, beq_iff_eq, reduceCtorEq,
                ↓reduceIte] at hcnt ⊢
              omega
        | c =>
          simp only [morphSrcAuto, Set.mem_singleton_iff] at hq₁; subst hq₁
          obtain ⟨q₂, u₂, v₂, d₂, hEq₂, _, ha₂, hq₂, hrest₂⟩ :=
            nfa_steps_nonacc_read (by simp [morphSrcAuto]) hrest
          cases d₂ with
          | c => exact False.elim (ha₂ rfl)
          | b => simp [morphSrcAuto] at hq₂
          | a =>
            simp only [morphSrcAuto, Set.mem_singleton_iff] at hq₂; subst hq₂
            obtain ⟨hac, hcnt⟩ := (morphSrcAuto_qACNeed1C_iff (u₂ ++ v₂) (fun m hm =>
              ih m (by
                rw [hEq₂]; simp only [List.length_cons, List.length_append] at hm ⊢
                omega))).mp
              hrest₂
            rw [hEq₂]
            refine ⟨fun x hx => ?_, ?_⟩
            · rcases List.mem_cons.mp hx with rfl | hx
              · exact Or.inr rfl
              · simp only [List.mem_append, List.mem_cons] at hx
                rcases hx with hx | rfl | hx
                · exact hac x (List.mem_append_left _ hx)
                · exact Or.inl rfl
                · exact hac x (List.mem_append_right _ hx)
            · simp only [List.count_cons, List.count_append, beq_iff_eq, reduceCtorEq,
                ↓reduceIte] at hcnt ⊢
              omega
      · rintro ⟨hac, hcnt⟩
        have hc := hac ch List.mem_cons_self
        have hrest_ac : ∀ x ∈ rest, x = .a ∨ x = .c :=
          fun x hx => hac x (List.mem_cons_of_mem _ hx)
        rcases hc with rfl | rfl
        · rcases NFAwtl.exists_all_or_split ({ABC.a} : Set ABC) rest with
            hall | ⟨u, d, v, rfl, hu, hd⟩
          · have hc0 : rest.count ABC.c = 0 := List.count_eq_zero.mpr (fun hm => by
              have : ABC.c = ABC.a := hall .c hm; cases this)
            simp only [List.count_cons, beq_iff_eq, reduceCtorEq, ↓reduceIte, hc0] at hcnt
            omega
          · rcases hrest_ac d (by simp) with rfl | rfl
            · exact False.elim (hd rfl)
            · have h1 : morphSrcAuto.Step (.running .qAC0 ([] ++ ABC.a :: (u ++ .c :: v)))
                  (.running .qACNeed2C ([] ++ (u ++ .c :: v))) :=
                .read (by simp) (by simp [morphSrcAuto]) (by simp [morphSrcAuto])
              have h2 : morphSrcAuto.Step (.running .qACNeed2C (u ++ ABC.c :: v))
                  (.running .qACNeed1C (u ++ v)) :=
                .read hu (by simp [morphSrcAuto]) (by simp [morphSrcAuto])
              have hsub_ac : ∀ x ∈ u ++ v, x = .a ∨ x = .c := fun x hx =>
                hrest_ac x (by simp only [List.mem_append, List.mem_cons] at hx ⊢; tauto)
              have hsub_cnt : (u ++ v).count .c = 2 * (u ++ v).count .a + 1 := by
                simp only [List.count_cons, List.count_append, beq_iff_eq, reduceCtorEq,
                  ↓reduceIte] at hcnt ⊢
                omega
              exact .head h1 (.head h2 ((morphSrcAuto_qACNeed1C_iff (u ++ v) (fun m hm =>
                ih m (by simp only [List.length_cons, List.length_append] at hm ⊢; omega))).mpr
                ⟨hsub_ac, hsub_cnt⟩))
        · rcases NFAwtl.exists_all_or_split ({ABC.c} : Set ABC) rest with
            hall | ⟨u, d, v, rfl, hu, hd⟩
          · have ha0 : rest.count ABC.a = 0 := List.count_eq_zero.mpr (fun hm => by
              have : ABC.a = ABC.c := hall .a hm; cases this)
            simp only [List.count_cons, beq_iff_eq, reduceCtorEq, ↓reduceIte, ha0] at hcnt
          · rcases hrest_ac d (by simp) with rfl | rfl
            · have h1 : morphSrcAuto.Step (.running .qAC0 ([] ++ ABC.c :: (u ++ .a :: v)))
                  (.running .qACHave1C ([] ++ (u ++ .a :: v))) :=
                .read (by simp) (by simp [morphSrcAuto]) (by simp [morphSrcAuto])
              have h2 : morphSrcAuto.Step (.running .qACHave1C (u ++ ABC.a :: v))
                  (.running .qACNeed1C (u ++ v)) :=
                .read hu (by simp [morphSrcAuto]) (by simp [morphSrcAuto])
              have hsub_ac : ∀ x ∈ u ++ v, x = .a ∨ x = .c := fun x hx =>
                hrest_ac x (by simp only [List.mem_append, List.mem_cons] at hx ⊢; tauto)
              have hsub_cnt : (u ++ v).count .c = 2 * (u ++ v).count .a + 1 := by
                simp only [List.count_cons, List.count_append, beq_iff_eq, reduceCtorEq,
                  ↓reduceIte] at hcnt ⊢
                omega
              exact .head h1 (.head h2 ((morphSrcAuto_qACNeed1C_iff (u ++ v) (fun m hm =>
                ih m (by simp only [List.length_cons, List.length_append] at hm ⊢; omega))).mpr
                ⟨hsub_ac, hsub_cnt⟩))
            · exact False.elim (hd rfl)

/-- `morphSrcAuto` accepts `langMorphSrc`. -/
theorem morphSrcAuto_language : morphSrcAuto.language = langMorphSrc := by
  ext w
  simp only [NFAwtl.mem_language_iff, NFAwtl.accepts_iff, langMorphSrc]
  constructor
  · rintro ⟨q, hq, hsteps⟩
    simp only [morphSrcAuto, Set.mem_singleton_iff] at hq; subst hq
    cases w with
    | nil => exact Or.inl ⟨(fun _ h => nomatch h), rfl⟩
    | cons ch rest =>
      cases hsteps using Relation.ReflTransGen.head_induction_on with
      | head hstep hrest =>
        rcases hstep.cases_running with
          ⟨q₁, u, v, d, hEq, hu, _, hq₁, rfl⟩ |
          ⟨_, _, _, _, _, _, _, rfl⟩ | ⟨hw, _, _⟩ | ⟨hw, _, _⟩
        · have hu' : u = [] := by
            cases u with | nil => rfl | cons x _ => exact False.elim (hu x List.mem_cons_self)
          subst hu'
          simp only [List.nil_append, List.cons.injEq] at hEq
          obtain ⟨rfl, rfl⟩ := hEq
          cases ch with
          | a =>
            simp only [morphSrcAuto, Set.mem_singleton_iff] at hq₁; subst hq₁
            cases hrest using Relation.ReflTransGen.head_induction_on with
            | head hstep₂ hrest₂ =>
              rcases hstep₂.cases_running with
                ⟨q₂, u₂, v₂, d₂, hEq₂, hu₂, ha₂, hq₂, rfl⟩ |
                ⟨_, _, _, _, _, _, _, rfl⟩ | ⟨_, hacc, _⟩ | ⟨_, _, rfl⟩
              · cases d₂ with
                | a => exact False.elim (ha₂ rfl)
                | b =>
                  simp only [morphSrcAuto, Set.mem_singleton_iff] at hq₂; subst hq₂
                  simp only [List.nil_append] at hEq₂
                  obtain ⟨hab, hcnt⟩ := (morphSrcAuto_qAB0_iff (u₂ ++ v₂)).mp hrest₂
                  rw [hEq₂]
                  refine Or.inl ⟨fun x hx => ?_, ?_⟩
                  · rcases List.mem_cons.mp hx with rfl | hx
                    · exact Or.inl rfl
                    · simp only [List.mem_append, List.mem_cons] at hx
                      rcases hx with hx | rfl | hx
                      · exact hab x (List.mem_append_left _ hx)
                      · exact Or.inr rfl
                      · exact hab x (List.mem_append_right _ hx)
                  · simp only [List.count_cons, List.count_append, beq_iff_eq, reduceCtorEq,
                      ↓reduceIte] at hcnt ⊢
                    omega
                | c =>
                  simp only [morphSrcAuto, Set.mem_singleton_iff] at hq₂; subst hq₂
                  simp only [List.nil_append] at hEq₂
                  obtain ⟨hac, hcnt⟩ := (morphSrcAuto_qACNeed1C_iff (u₂ ++ v₂)
                    (fun _ _ w' _ => morphSrcAuto_qAC0_iff w')).mp hrest₂
                  rw [hEq₂]
                  refine Or.inr ⟨fun x hx => ?_, ?_⟩
                  · rcases List.mem_cons.mp hx with rfl | hx
                    · exact Or.inl rfl
                    · simp only [List.mem_append, List.mem_cons] at hx
                      rcases hx with hx | rfl | hx
                      · exact hac x (List.mem_append_left _ hx)
                      · exact Or.inr rfl
                      · exact hac x (List.mem_append_right _ hx)
                  · simp only [List.count_cons, List.count_append, beq_iff_eq, reduceCtorEq,
                      ↓reduceIte] at hcnt ⊢
                    omega
              · cases hrest₂ using Relation.ReflTransGen.head_induction_on with
                | head hbad _ => exact False.elim (NFAwtl.not_step_reject hbad)
              · simp [morphSrcAuto] at hacc
              · cases hrest₂ using Relation.ReflTransGen.head_induction_on with
                | head hbad _ => exact False.elim (NFAwtl.not_step_reject hbad)
          | b =>
            simp only [morphSrcAuto, Set.mem_singleton_iff] at hq₁; subst hq₁
            cases hrest using Relation.ReflTransGen.head_induction_on with
            | head hstep₂ hrest₂ =>
              rcases hstep₂.cases_running with
                ⟨q₂, u₂, v₂, d₂, hEq₂, hu₂, ha₂, hq₂, rfl⟩ |
                ⟨_, _, _, _, _, _, _, rfl⟩ | ⟨_, hacc, _⟩ | ⟨_, _, rfl⟩
              · cases d₂ with
                | b => exact False.elim (ha₂ rfl)
                | c => simp [morphSrcAuto] at hq₂
                | a =>
                  simp only [morphSrcAuto, Set.mem_singleton_iff] at hq₂; subst hq₂
                  simp only [List.nil_append] at hEq₂
                  obtain ⟨hab, hcnt⟩ := (morphSrcAuto_qAB0_iff (u₂ ++ v₂)).mp hrest₂
                  rw [hEq₂]
                  refine Or.inl ⟨fun x hx => ?_, ?_⟩
                  · rcases List.mem_cons.mp hx with rfl | hx
                    · exact Or.inr rfl
                    · simp only [List.mem_append, List.mem_cons] at hx
                      rcases hx with hx | rfl | hx
                      · exact hab x (List.mem_append_left _ hx)
                      · exact Or.inl rfl
                      · exact hab x (List.mem_append_right _ hx)
                  · simp only [List.count_cons, List.count_append, beq_iff_eq, reduceCtorEq,
                      ↓reduceIte] at hcnt ⊢
                    omega
              · cases hrest₂ using Relation.ReflTransGen.head_induction_on with
                | head hbad _ => exact False.elim (NFAwtl.not_step_reject hbad)
              · simp [morphSrcAuto] at hacc
              · cases hrest₂ using Relation.ReflTransGen.head_induction_on with
                | head hbad _ => exact False.elim (NFAwtl.not_step_reject hbad)
          | c =>
            simp only [morphSrcAuto, Set.mem_singleton_iff] at hq₁; subst hq₁
            cases hrest using Relation.ReflTransGen.head_induction_on with
            | head hstep₂ hrest₂ =>
              rcases hstep₂.cases_running with
                ⟨q₂, u₂, v₂, d₂, hEq₂, hu₂, ha₂, hq₂, rfl⟩ |
                ⟨_, _, _, _, _, _, _, rfl⟩ | ⟨_, hacc, _⟩ | ⟨_, _, rfl⟩
              · cases d₂ with
                | c => exact False.elim (ha₂ rfl)
                | b => simp [morphSrcAuto] at hq₂
                | a =>
                  simp only [morphSrcAuto, Set.mem_singleton_iff] at hq₂; subst hq₂
                  simp only [List.nil_append] at hEq₂
                  obtain ⟨hac, hcnt⟩ := (morphSrcAuto_qACNeed1C_iff (u₂ ++ v₂)
                    (fun _ _ w' _ => morphSrcAuto_qAC0_iff w')).mp hrest₂
                  rw [hEq₂]
                  refine Or.inr ⟨fun x hx => ?_, ?_⟩
                  · rcases List.mem_cons.mp hx with rfl | hx
                    · exact Or.inr rfl
                    · simp only [List.mem_append, List.mem_cons] at hx
                      rcases hx with hx | rfl | hx
                      · exact hac x (List.mem_append_left _ hx)
                      · exact Or.inl rfl
                      · exact hac x (List.mem_append_right _ hx)
                  · simp only [List.count_cons, List.count_append, beq_iff_eq, reduceCtorEq,
                      ↓reduceIte] at hcnt ⊢
                    omega
              · cases hrest₂ using Relation.ReflTransGen.head_induction_on with
                | head hbad _ => exact False.elim (NFAwtl.not_step_reject hbad)
              · simp [morphSrcAuto] at hacc
              · cases hrest₂ using Relation.ReflTransGen.head_induction_on with
                | head hbad _ => exact False.elim (NFAwtl.not_step_reject hbad)
        · cases hrest using Relation.ReflTransGen.head_induction_on with
          | head hbad _ => exact False.elim (NFAwtl.not_step_reject hbad)
        · exact False.elim (hw ch List.mem_cons_self)
        · exact False.elim (hw ch List.mem_cons_self)
  · intro hw
    refine ⟨.q0, rfl, ?_⟩
    cases w with
    | nil => exact .head (.acceptEnd (by simp) (by simp [morphSrcAuto])) .refl
    | cons ch rest =>
      rcases hw with ⟨hab, hcnt⟩ | ⟨hac, hcnt⟩
      · have hrest_ab : ∀ x ∈ rest, x = .a ∨ x = .b :=
          fun x hx => hab x (List.mem_cons_of_mem _ hx)
        rcases hab ch List.mem_cons_self with rfl | rfl
        · rcases NFAwtl.exists_all_or_split ({ABC.a} : Set ABC) rest with
            hall | ⟨u, d, v, rfl, hu, hd⟩
          · have hb0 : rest.count ABC.b = 0 := List.count_eq_zero.mpr (fun hm => by
              have : ABC.b = ABC.a := hall .b hm; cases this)
            simp only [List.count_cons, beq_iff_eq, reduceCtorEq, ↓reduceIte, hb0] at hcnt
            omega
          · rcases hrest_ab d (by simp) with rfl | rfl
            · exact False.elim (hd rfl)
            · have h1 : morphSrcAuto.Step (.running .q0 ([] ++ ABC.a :: (u ++ .b :: v)))
                  (.running .qDecide ([] ++ (u ++ .b :: v))) :=
                .read (by simp) (by simp [morphSrcAuto]) (by simp [morphSrcAuto])
              have h2 : morphSrcAuto.Step (.running .qDecide (u ++ ABC.b :: v))
                  (.running .qAB0 (u ++ v)) :=
                .read hu (by simp [morphSrcAuto]) (by simp [morphSrcAuto])
              have hsub_ab : ∀ x ∈ u ++ v, x = .a ∨ x = .b := fun x hx =>
                hrest_ab x (by simp only [List.mem_append, List.mem_cons] at hx ⊢; tauto)
              have hsub_cnt : (u ++ v).count .a = (u ++ v).count .b := by
                simp only [List.count_cons, List.count_append, beq_iff_eq, reduceCtorEq,
                  ↓reduceIte] at hcnt ⊢
                omega
              exact .head h1 (.head h2 ((morphSrcAuto_qAB0_iff (u ++ v)).mpr ⟨hsub_ab, hsub_cnt⟩))
        · rcases NFAwtl.exists_all_or_split ({ABC.b} : Set ABC) rest with
            hall | ⟨u, d, v, rfl, hu, hd⟩
          · have ha0 : rest.count ABC.a = 0 := List.count_eq_zero.mpr (fun hm => by
              have : ABC.a = ABC.b := hall .a hm; cases this)
            simp only [List.count_cons, beq_iff_eq, reduceCtorEq, ↓reduceIte, ha0] at hcnt
            omega
          · rcases hrest_ab d (by simp) with rfl | rfl
            · have h1 : morphSrcAuto.Step (.running .q0 ([] ++ ABC.b :: (u ++ .a :: v)))
                  (.running .qABNeedA ([] ++ (u ++ .a :: v))) :=
                .read (by simp) (by simp [morphSrcAuto]) (by simp [morphSrcAuto])
              have h2 : morphSrcAuto.Step (.running .qABNeedA (u ++ ABC.a :: v))
                  (.running .qAB0 (u ++ v)) :=
                .read hu (by simp [morphSrcAuto]) (by simp [morphSrcAuto])
              have hsub_ab : ∀ x ∈ u ++ v, x = .a ∨ x = .b := fun x hx =>
                hrest_ab x (by simp only [List.mem_append, List.mem_cons] at hx ⊢; tauto)
              have hsub_cnt : (u ++ v).count .a = (u ++ v).count .b := by
                simp only [List.count_cons, List.count_append, beq_iff_eq, reduceCtorEq,
                  ↓reduceIte] at hcnt ⊢
                omega
              exact .head h1 (.head h2 ((morphSrcAuto_qAB0_iff (u ++ v)).mpr ⟨hsub_ab, hsub_cnt⟩))
            · exact False.elim (hd rfl)
      · have hrest_ac : ∀ x ∈ rest, x = .a ∨ x = .c :=
          fun x hx => hac x (List.mem_cons_of_mem _ hx)
        rcases hac ch List.mem_cons_self with rfl | rfl
        · rcases NFAwtl.exists_all_or_split ({ABC.a} : Set ABC) rest with
            hall | ⟨u, d, v, rfl, hu, hd⟩
          · have hc0 : rest.count ABC.c = 0 := List.count_eq_zero.mpr (fun hm => by
              have : ABC.c = ABC.a := hall .c hm; cases this)
            simp only [List.count_cons, beq_iff_eq, reduceCtorEq, ↓reduceIte, hc0] at hcnt
            omega
          · rcases hrest_ac d (by simp) with rfl | rfl
            · exact False.elim (hd rfl)
            · have h1 : morphSrcAuto.Step (.running .q0 ([] ++ ABC.a :: (u ++ .c :: v)))
                  (.running .qDecide ([] ++ (u ++ .c :: v))) :=
                .read (by simp) (by simp [morphSrcAuto]) (by simp [morphSrcAuto])
              have h2 : morphSrcAuto.Step (.running .qDecide (u ++ ABC.c :: v))
                  (.running .qACNeed1C (u ++ v)) :=
                .read hu (by simp [morphSrcAuto]) (by simp [morphSrcAuto])
              have hsub_ac : ∀ x ∈ u ++ v, x = .a ∨ x = .c := fun x hx =>
                hrest_ac x (by simp only [List.mem_append, List.mem_cons] at hx ⊢; tauto)
              have hsub_cnt : (u ++ v).count .c = 2 * (u ++ v).count .a + 1 := by
                simp only [List.count_cons, List.count_append, beq_iff_eq, reduceCtorEq,
                  ↓reduceIte] at hcnt ⊢
                omega
              exact .head h1 (.head h2 ((morphSrcAuto_qACNeed1C_iff (u ++ v)
                (fun _ _ w' _ => morphSrcAuto_qAC0_iff w')).mpr ⟨hsub_ac, hsub_cnt⟩))
        · rcases NFAwtl.exists_all_or_split ({ABC.c} : Set ABC) rest with
            hall | ⟨u, d, v, rfl, hu, hd⟩
          · have ha0 : rest.count ABC.a = 0 := List.count_eq_zero.mpr (fun hm => by
              have : ABC.a = ABC.c := hall .a hm; cases this)
            simp only [List.count_cons, beq_iff_eq, reduceCtorEq, ↓reduceIte, ha0] at hcnt
          · rcases hrest_ac d (by simp) with rfl | rfl
            · have h1 : morphSrcAuto.Step (.running .q0 ([] ++ ABC.c :: (u ++ .a :: v)))
                  (.running .qACHave1C ([] ++ (u ++ .a :: v))) :=
                .read (by simp) (by simp [morphSrcAuto]) (by simp [morphSrcAuto])
              have h2 : morphSrcAuto.Step (.running .qACHave1C (u ++ ABC.a :: v))
                  (.running .qACNeed1C (u ++ v)) :=
                .read hu (by simp [morphSrcAuto]) (by simp [morphSrcAuto])
              have hsub_ac : ∀ x ∈ u ++ v, x = .a ∨ x = .c := fun x hx =>
                hrest_ac x (by simp only [List.mem_append, List.mem_cons] at hx ⊢; tauto)
              have hsub_cnt : (u ++ v).count .c = 2 * (u ++ v).count .a + 1 := by
                simp only [List.count_cons, List.count_append, beq_iff_eq, reduceCtorEq,
                  ↓reduceIte] at hcnt ⊢
                omega
              exact .head h1 (.head h2 ((morphSrcAuto_qACNeed1C_iff (u ++ v)
                (fun _ _ w' _ => morphSrcAuto_qAC0_iff w')).mpr ⟨hsub_ac, hsub_cnt⟩))
            · exact False.elim (hd rfl)

/-- `langMorphSrc.map morphABCtoAB = langVee` (`main.tex:1126`). -/
theorem morphABCtoAB_image_langMorphSrc :
    langMorphSrc.map morphABCtoAB = langVee := by
  have hmap_a : ∀ u : List ABC, (u.map morphABCtoAB).count .a = u.count .a := by
    intro u; induction u with
    | nil => rfl
    | cons x xs ih => cases x <;> simp [morphABCtoAB, ih]
  have hmap_b : ∀ u : List ABC, (∀ x ∈ u, x = .a ∨ x = .b) →
      (u.map morphABCtoAB).count .b = u.count .b := by
    intro u; induction u with
    | nil => intro _; rfl
    | cons x xs ih =>
      intro hab
      rcases hab x List.mem_cons_self with rfl | rfl <;>
        simp [morphABCtoAB, ih (fun y hy => hab y (List.mem_cons_of_mem _ hy))]
  have hmap_c : ∀ u : List ABC, (∀ x ∈ u, x = .a ∨ x = .c) →
      (u.map morphABCtoAB).count .b = u.count .c := by
    intro u; induction u with
    | nil => intro _; rfl
    | cons x xs ih =>
      intro hac
      rcases hac x List.mem_cons_self with rfl | rfl <;>
        simp [morphABCtoAB, ih (fun y hy => hac y (List.mem_cons_of_mem _ hy))]
  ext w
  simp only [Language.map, langMorphSrc, mem_langVee_iff]
  constructor
  · rintro ⟨u, ⟨hab, hcnt⟩ | ⟨hac, hcnt⟩, rfl⟩
    · exact ⟨u.count .a, hmap_a u, Or.inl ((hmap_b u hab).trans hcnt.symm)⟩
    · exact ⟨u.count .a, hmap_a u, Or.inr ((hmap_c u hac).trans hcnt)⟩
  · rintro ⟨n, hna, hnb | hnb⟩
    · let liftAB : AB → ABC := fun | .a => .a | .b => .b
      have h1 : ∀ u : List AB, (u.map liftAB).count .a = u.count .a := by
        intro u; induction u with
        | nil => rfl
        | cons x xs ih => cases x <;> simp [liftAB, ih]
      have h2 : ∀ u : List AB, (u.map liftAB).count .b = u.count .b := by
        intro u; induction u with
        | nil => rfl
        | cons x xs ih => cases x <;> simp [liftAB, ih]
      have h3 : ∀ u : List AB, (u.map liftAB).map morphABCtoAB = u := by
        intro u; induction u with
        | nil => rfl
        | cons x xs ih => cases x <;> simp [liftAB, morphABCtoAB, ih]
      refine ⟨w.map liftAB, Or.inl ⟨?_, ?_⟩, h3 w⟩
      · intro x hx
        obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
        cases y <;> simp [liftAB]
      · have := h1 w; have := h2 w; omega
    · let liftAC : AB → ABC := fun | .a => .a | .b => .c
      have h1 : ∀ u : List AB, (u.map liftAC).count .a = u.count .a := by
        intro u; induction u with
        | nil => rfl
        | cons x xs ih => cases x <;> simp [liftAC, ih]
      have h2 : ∀ u : List AB, (u.map liftAC).count .c = u.count .b := by
        intro u; induction u with
        | nil => rfl
        | cons x xs ih => cases x <;> simp [liftAC, ih]
      have h3 : ∀ u : List AB, (u.map liftAC).map morphABCtoAB = u := by
        intro u; induction u with
        | nil => rfl
        | cons x xs ih => cases x <;> simp [liftAC, morphABCtoAB, ih]
      refine ⟨w.map liftAC, Or.inr ⟨?_, ?_⟩, h3 w⟩
      · intro x hx
        obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
        cases y <;> simp [liftAC]
      · have := h1 w; have := h2 w; omega

/-- **Theorem 17 (`ThmClosureNRDFAwtl`, `main.tex:1074-1128`)**:
`L(nrDFAwtl)` is closed under complementation and disjoint shuffle, and is not closed under
union, intersection, or alphabetic morphisms. -/
theorem thmClosureNrDFAwtl :
    (∀ {α : Type*} {L : Language α}, InNrDFAwtl L → InNrDFAwtl Lᶜ) ∧
    (∀ {α β : Type*} {L₁ : Language α} {L₂ : Language β},
      InNrDFAwtl L₁ → InNrDFAwtl L₂ → InNrDFAwtl (disjointShuffle L₁ L₂)) ∧
    (∃ L₁ L₂ : Language AB, InNrDFAwtl L₁ ∧ InNrDFAwtl L₂ ∧ ¬ InNrDFAwtl (L₁ + L₂)) ∧
    (∃ L₁ L₂ : Language AB, InNrDFAwtl L₁ ∧ InNrDFAwtl L₂ ∧ ¬ InNrDFAwtl (L₁ ⊓ L₂)) ∧
    (∃ (L : Language ABC) (φ : ABC → AB), InNrDFAwtl L ∧ ¬ InNrDFAwtl (L.map φ)) := by
  have hL1 : InNrDFAwtl langEqAB := inDFAwtl_subset_inNrDFAwtl langEqAB_inDFAwtl
  have hL2 : InNrDFAwtl langTwoAB := inDFAwtl_subset_inNrDFAwtl langTwoAB_inDFAwtl
  have hnot_union : ¬ InNrDFAwtl (langEqAB + langTwoAB) := by
    rw [langEqAB_union_langTwoAB]; exact prop1GlobalDet
  have hnot_inter : ¬ InNrDFAwtl (langEqABᶜ ⊓ langTwoABᶜ) := by
    intro h
    have hc := inNrDFAwtl_compl h
    rw [compl_inf, compl_compl, compl_compl] at hc
    exact hnot_union hc
  have hLsrc : InNrDFAwtl langMorphSrc := by
    apply inDFAwtl_subset_inNrDFAwtl
    rw [← morphSrcAuto_language]
    exact inDFAwtl_of_finite morphSrcAuto morphSrcAuto_isDet
  refine ⟨fun h => inNrDFAwtl_compl h, fun h₁ h₂ => inNrDFAwtl_disjointShuffle h₁ h₂,
    ⟨langEqAB, langTwoAB, hL1, hL2, hnot_union⟩,
    ⟨langEqABᶜ, langTwoABᶜ, inNrDFAwtl_compl hL1, inNrDFAwtl_compl hL2, hnot_inter⟩,
    ⟨langMorphSrc, morphABCtoAB, hLsrc, ?_⟩⟩
  rw [morphABCtoAB_image_langMorphSrc]
  exact prop1GlobalDet

/-! ## Figure 1 Hierarchy Corollaries (`main.tex:985-1010`) -/

/-- `langVee` is accepted by an `NFAwtl` (and hence by an `nrNFAwtl`). -/
theorem langVee_inNrNFAwtl : InNrNFAwtl langVee := by
  rw [← langEqAB_union_langTwoAB]
  exact inNrNFAwtl_union
    (inNrDFAwtl_subset_inNrNFAwtl (inDFAwtl_subset_inNrDFAwtl langEqAB_inDFAwtl))
    (inNrDFAwtl_subset_inNrNFAwtl (inDFAwtl_subset_inNrDFAwtl langTwoAB_inDFAwtl))

/-- Figure 1 strict inclusion: `L(nrDFAwtl) ⊂ L(nrNFAwtl)` (witnessed by `L_vee`). -/
theorem inNrDFAwtl_ssubset_inNrNFAwtl :
    { L : Language AB | InNrDFAwtl L } ⊂ { L : Language AB | InNrNFAwtl L } :=
  ⟨fun _ h => inNrDFAwtl_subset_inNrNFAwtl h, fun hsub => prop1GlobalDet (hsub langVee_inNrNFAwtl)⟩

/-- Figure 1 incomparability: `L(NFAwtl)` and `L(nrDFAwtl)` are incomparable under inclusion
(`langABC ∈ L(nrDFAwtl) \ L(NFAwtl)` and `langVee ∈ L(NFAwtl) \ L(nrDFAwtl)`). -/
theorem inNFAwtl_incomparable_inNrDFAwtl :
    (∃ L : Language ABC, InNrDFAwtl L ∧ ¬ InNFAwtl L) ∧
    (∃ L : Language AB, InNFAwtl L ∧ ¬ InNrDFAwtl L) := by
  refine ⟨⟨langABC, by rw [← ex1Auto_language]; exact inNrDFAwtl_of_finite ex1Auto ex1Auto_isDet,
      langABC_not_inNFAwtl⟩,
    ⟨langVee, ?_, prop1GlobalDet⟩⟩
  -- Build an `NFAwtl` for `langEqAB ∪ langTwoAB = langVee`.
  let U : NFAwtl (EqABState ⊕ TwoABState) AB :=
    { tau := fun | .inl q => eqABAuto.tau q | .inr q => twoABAuto.tau q
      init := {.inl .q0, .inr .q0}
      accept := {.inl .q0, .inr .q0}
      delta := fun
        | .inl q, ch => Sum.inl '' eqABAuto.delta q ch
        | .inr q, ch => Sum.inr '' twoABAuto.delta q ch
      translucent_delta := fun q ch ha => by
        cases q with
        | inl q => simp [eqABAuto.translucent_delta q ch ha]
        | inr q => simp [twoABAuto.translucent_delta q ch ha] }
  have hU_inl : ∀ q w,
      U.Steps (.running (.inl q) w) .accept ↔ eqABAuto.Steps (.running q w) .accept := by
    intro q w
    constructor
    · intro h
      generalize hc : NFAwtl.Config.running (Sum.inl q : EqABState ⊕ TwoABState) w = c at h
      induction h using Relation.ReflTransGen.head_induction_on generalizing q w with
      | refl => cases hc
      | head hstep hrest ih =>
        subst hc
        rcases hstep.cases_running with
          ⟨q', u, v, ch, rfl, hu, ha, hq', rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩ |
          ⟨hw, hacc, _⟩ | ⟨_, _, rfl⟩
        · rcases hq' with ⟨r, hr, rfl⟩
          exact .head (.read hu ha hr) (ih r (u ++ v) rfl)
        · cases hrest using Relation.ReflTransGen.head_induction_on with
          | head hbad _ => exact False.elim (NFAwtl.not_step_reject hbad)
        · rcases hacc with h1 | h2
          · cases h1; exact .head (.acceptEnd hw rfl) .refl
          · cases h2
        · cases hrest using Relation.ReflTransGen.head_induction_on with
          | head hbad _ => exact False.elim (NFAwtl.not_step_reject hbad)
    · intro h
      generalize hc : NFAwtl.Config.running q w = c at h
      induction h using Relation.ReflTransGen.head_induction_on generalizing q w with
      | refl => cases hc
      | head hstep hrest ih =>
        subst hc
        rcases hstep.cases_running with
          ⟨q', u, v, ch, rfl, hu, ha, hq', rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩ |
          ⟨hw, hacc, _⟩ | ⟨_, _, rfl⟩
        · exact .head (.read hu ha ⟨q', hq', rfl⟩) (ih q' (u ++ v) rfl)
        · cases hrest using Relation.ReflTransGen.head_induction_on with
          | head hbad _ => exact False.elim (NFAwtl.not_step_reject hbad)
        · simp only [eqABAuto, Set.mem_singleton_iff] at hacc; subst hacc
          exact .head (.acceptEnd hw (Or.inl rfl)) .refl
        · cases hrest using Relation.ReflTransGen.head_induction_on with
          | head hbad _ => exact False.elim (NFAwtl.not_step_reject hbad)
  have hU_inr : ∀ q w,
      U.Steps (.running (.inr q) w) .accept ↔ twoABAuto.Steps (.running q w) .accept := by
    intro q w
    constructor
    · intro h
      generalize hc : NFAwtl.Config.running (Sum.inr q : EqABState ⊕ TwoABState) w = c at h
      induction h using Relation.ReflTransGen.head_induction_on generalizing q w with
      | refl => cases hc
      | head hstep hrest ih =>
        subst hc
        rcases hstep.cases_running with
          ⟨q', u, v, ch, rfl, hu, ha, hq', rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩ |
          ⟨hw, hacc, _⟩ | ⟨_, _, rfl⟩
        · rcases hq' with ⟨r, hr, rfl⟩
          exact .head (.read hu ha hr) (ih r (u ++ v) rfl)
        · cases hrest using Relation.ReflTransGen.head_induction_on with
          | head hbad _ => exact False.elim (NFAwtl.not_step_reject hbad)
        · rcases hacc with h1 | h2
          · cases h1
          · cases h2; exact .head (.acceptEnd hw rfl) .refl
        · cases hrest using Relation.ReflTransGen.head_induction_on with
          | head hbad _ => exact False.elim (NFAwtl.not_step_reject hbad)
    · intro h
      generalize hc : NFAwtl.Config.running q w = c at h
      induction h using Relation.ReflTransGen.head_induction_on generalizing q w with
      | refl => cases hc
      | head hstep hrest ih =>
        subst hc
        rcases hstep.cases_running with
          ⟨q', u, v, ch, rfl, hu, ha, hq', rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩ |
          ⟨hw, hacc, _⟩ | ⟨_, _, rfl⟩
        · exact .head (.read hu ha ⟨q', hq', rfl⟩) (ih q' (u ++ v) rfl)
        · cases hrest using Relation.ReflTransGen.head_induction_on with
          | head hbad _ => exact False.elim (NFAwtl.not_step_reject hbad)
        · simp only [twoABAuto, Set.mem_singleton_iff] at hacc; subst hacc
          exact .head (.acceptEnd hw (Or.inr rfl)) .refl
        · cases hrest using Relation.ReflTransGen.head_induction_on with
          | head hbad _ => exact False.elim (NFAwtl.not_step_reject hbad)
  have hU_lang : U.language = langVee := by
    rw [← langEqAB_union_langTwoAB, ← eqABAuto_language, ← twoABAuto_language]
    ext w
    simp only [Language.mem_add, NFAwtl.mem_language_iff, NFAwtl.accepts_iff]
    constructor
    · rintro ⟨q, hq, hst⟩
      rcases hq with rfl | rfl
      · exact Or.inl ⟨.q0, rfl, (hU_inl .q0 w).mp hst⟩
      · exact Or.inr ⟨.q0, rfl, (hU_inr .q0 w).mp hst⟩
    · rintro (⟨q, hq, hst⟩ | ⟨q, hq, hst⟩)
      · simp only [eqABAuto, Set.mem_singleton_iff] at hq; subst hq
        exact ⟨.inl .q0, Or.inl rfl, (hU_inl .q0 w).mpr hst⟩
      · simp only [twoABAuto, Set.mem_singleton_iff] at hq; subst hq
        exact ⟨.inr .q0, Or.inr rfl, (hU_inr .q0 w).mpr hst⟩
  rw [← hU_lang]
  exact inNFAwtl_of_finite U

end Papers.arxiv_2208_14729
