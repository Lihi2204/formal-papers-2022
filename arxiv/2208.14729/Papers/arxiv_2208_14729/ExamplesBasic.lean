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

public import Papers.arxiv_2208_14729.NormalForm

/-!
# Foundational Examples: Example 3 (`ExDFAwtl`) and Example 7 (`Ex1`)

This module formalizes:
- Example 3 (`ExDFAwtl`, `main.tex:342-365`): the 5-state `DFAwtl` `A_c` accepting
  `{ sh(w, φ(w)) | w ∈ {a, b}* }`.
- Example 7 (`Ex1`, `main.tex:489-504`): the 4-state `nrDFAwtl` accepting
  `{ a^n b^n c^n | n ≥ 0 }`.
-/

public section

namespace Papers.arxiv_2208_14729

/-! ## Example 3 (`ExDFAwtl`, `main.tex:342-365`) -/

/-- Four-letter alphabet `{a, b, a', b'}` for Example 3 (`ExDFAwtl`). -/
inductive ABPrime where
  /-- Letter `a`. -/
  | a
  /-- Letter `b`. -/
  | b
  /-- Primed letter `a'`. -/
  | a'
  /-- Primed letter `b'`. -/
  | b'
  deriving DecidableEq

/-- Embed `{a, b}` as unprimed letters in `{a, b, a', b'}`. -/
def abToUnprimed : AB → ABPrime
  | .a => .a
  | .b => .b

/-- Morphism `φ : {a, b} → {a, b, a', b'}` sending `a ↦ a'` and `b ↦ b'`. -/
def abToPrimed : AB → ABPrime
  | .a => .a'
  | .b => .b'

/-- Project a word over `{a, b, a', b'}` onto its unprimed `{a, b}` subword. -/
def projUnprimed : List ABPrime → List AB
  | [] => []
  | .a :: w => .a :: projUnprimed w
  | .b :: w => .b :: projUnprimed w
  | .a' :: w => projUnprimed w
  | .b' :: w => projUnprimed w

/-- Project a word over `{a, b, a', b'}` onto its primed `{a', b'}` subword (as `{a, b}`). -/
def projPrimed : List ABPrime → List AB
  | [] => []
  | .a :: w => projPrimed w
  | .b :: w => projPrimed w
  | .a' :: w => .a :: projPrimed w
  | .b' :: w => .b :: projPrimed w

private theorem isShuffle_abPrime_iff {u v : List AB} {w : List ABPrime} :
    IsShuffle (u.map abToUnprimed) (v.map abToPrimed) w ↔
      projUnprimed w = u ∧ projPrimed w = v := by
  constructor
  · intro h
    generalize hu : u.map abToUnprimed = u' at h
    generalize hv : v.map abToPrimed = v' at h
    induction h generalizing u v with
    | nil => cases u <;> cases v <;> simp_all [projUnprimed, projPrimed]
    | left _ ih =>
      cases u with
      | nil => simp at hu
      | cons x xs =>
        simp only [List.map_cons, List.cons.injEq] at hu
        obtain ⟨rfl, rfl⟩ := hu
        obtain ⟨h₁, h₂⟩ := ih rfl hv
        cases x <;> simp [abToUnprimed, projUnprimed, projPrimed, h₁, h₂]
    | right _ ih =>
      cases v with
      | nil => simp at hv
      | cons y ys =>
        simp only [List.map_cons, List.cons.injEq] at hv
        obtain ⟨rfl, rfl⟩ := hv
        obtain ⟨h₁, h₂⟩ := ih hu rfl
        cases y <;> simp [abToPrimed, projUnprimed, projPrimed, h₁, h₂]
  · rintro ⟨rfl, rfl⟩
    induction w with
    | nil => exact .nil
    | cons c cs ih =>
      cases c <;>
        simp only [projUnprimed, projPrimed, List.map_cons, abToUnprimed, abToPrimed]
      · exact .left ih
      · exact .left ih
      · exact .right ih
      · exact .right ih

private theorem projUnprimed_append (u v : List ABPrime) :
    projUnprimed (u ++ v) = projUnprimed u ++ projUnprimed v := by
  induction u with
  | nil => rfl
  | cons c cs ih => cases c <;> simp [projUnprimed, ih]

private theorem projPrimed_append (u v : List ABPrime) :
    projPrimed (u ++ v) = projPrimed u ++ projPrimed v := by
  induction u with
  | nil => rfl
  | cons c cs ih => cases c <;> simp [projPrimed, ih]

/-- State set `{q₀, q_a, q_a', q_b, q_b'}` for the `DFAwtl` `A_c` of Example 3. -/
inductive ExDFAwtlState where
  /-- Initial and accepting state `q₀`. -/
  | q0
  /-- Waiting for `a` (`q_a`). -/
  | qa
  /-- Waiting for `a'` (`q_a'`). -/
  | qa'
  /-- Waiting for `b` (`q_b`). -/
  | qb
  /-- Waiting for `b'` (`q_b'`). -/
  | qb'
  deriving DecidableEq

/-- `Finite` instance for `ExDFAwtlState`. -/
instance : Finite ExDFAwtlState :=
  Finite.of_equiv (Fin 5)
    { toFun := fun | 0 => .q0 | 1 => .qa | 2 => .qa' | 3 => .qb | 4 => .qb'
      invFun := fun | .q0 => 0 | .qa => 1 | .qa' => 2 | .qb => 3 | .qb' => 4
      left_inv := fun i => by
        match i with
        | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl
      right_inv := fun s => by cases s <;> rfl }

/-- The 5-state `DFAwtl` `A_c` of Example 3 (`ExDFAwtl`, `main.tex:342-365`). -/
def exDFAwtlAuto : NFAwtl ExDFAwtlState ABPrime where
  tau
    | .q0 => ∅
    | .qa => {.a', .b'}
    | .qb => {.a', .b'}
    | .qa' => {.a, .b}
    | .qb' => {.a, .b}
  init := {.q0}
  accept := {.q0}
  delta
    | .q0, .a => {.qa'}
    | .q0, .b => {.qb'}
    | .q0, .a' => {.qa}
    | .q0, .b' => {.qb}
    | .qa, .a => {.q0}
    | .qb, .b => {.q0}
    | .qa', .a' => {.q0}
    | .qb', .b' => {.q0}
    | _, _ => ∅
  translucent_delta s c hc := by
    cases s <;> cases c <;> simp_all

/-- Example 3 (`ExDFAwtl`): `A_c` is a deterministic finite automaton with translucent letters. -/
theorem exDFAwtlAuto_isDet : exDFAwtlAuto.IsDet := by
  rw [NFAwtl.isDet_iff]
  refine ⟨⟨.q0, rfl, fun _ h => h⟩, fun s c x hx y hy => ?_⟩
  cases s <;> cases c <;> simp_all [exDFAwtlAuto]

private theorem projUnprimed_eq_nil_of_mem_primed {u : List ABPrime}
    (hu : ∀ x ∈ u, x ∈ ({ABPrime.a', ABPrime.b'} : Set ABPrime)) : projUnprimed u = [] := by
  induction u with
  | nil => rfl
  | cons c cs ih =>
    have hc := hu c List.mem_cons_self
    rcases hc with rfl | rfl <;>
      exact ih (fun x hx => hu x (List.mem_cons_of_mem _ hx))

private theorem projPrimed_eq_nil_of_mem_unprimed {u : List ABPrime}
    (hu : ∀ x ∈ u, x ∈ ({ABPrime.a, ABPrime.b} : Set ABPrime)) : projPrimed u = [] := by
  induction u with
  | nil => rfl
  | cons c cs ih =>
    have hc := hu c List.mem_cons_self
    rcases hc with rfl | rfl <;>
      exact ih (fun x hx => hu x (List.mem_cons_of_mem _ hx))

private theorem exDFAwtlAuto_steps_q0_iff (w : List ABPrime) :
    exDFAwtlAuto.Steps (.running .q0 w) .accept ↔ projUnprimed w = projPrimed w := by
  induction hw : w.length using Nat.strong_induction_on generalizing w with
  | ind n ih =>
    subst hw
    cases w with
    | nil =>
      constructor
      · intro _; rfl
      · intro _; exact .head (.acceptEnd (by simp) rfl) .refl
    | cons c rest =>
      constructor
      · intro hsteps
        cases hsteps using Relation.ReflTransGen.head_induction_on with
        | head hstep hrest =>
          rcases hstep.cases_running with
            ⟨q₁, u, v, d, hEq, hu, ha, hq₁, rfl⟩ |
            ⟨_, _, _, _, _, _, _, rfl⟩ |
            ⟨hw, _, _⟩ | ⟨hw, _, _⟩
          · have hu' : u = [] := by
              cases u with | nil => rfl | cons x _ => exact False.elim (hu x List.mem_cons_self)
            subst hu'
            simp only [List.nil_append, List.cons.injEq] at hEq
            obtain ⟨rfl, rfl⟩ := hEq
            cases c with
            | a =>
              simp only [exDFAwtlAuto, Set.mem_singleton_iff] at hq₁; subst hq₁
              cases hrest using Relation.ReflTransGen.head_induction_on with
              | head hstep₂ hrest₂ =>
                rcases hstep₂.cases_running with
                  ⟨q₂, u₂, v₂, d₂, hEq₂, hu₂, ha₂, hq₂, rfl⟩ |
                  ⟨_, _, _, _, _, _, _, rfl⟩ | ⟨_, hacc, _⟩ | ⟨_, _, rfl⟩
                · cases d₂ with
                  | a => exact False.elim (ha₂ (Or.inl rfl))
                  | b => exact False.elim (ha₂ (Or.inr rfl))
                  | b' => simp [exDFAwtlAuto] at hq₂
                  | a' =>
                    simp only [exDFAwtlAuto, Set.mem_singleton_iff] at hq₂; subst hq₂
                    simp only [List.nil_append] at hEq₂
                    have hsub := (ih (u₂ ++ v₂).length
                      (by rw [hEq₂]; simp only [List.length_append, List.length_cons]; omega)
                      (u₂ ++ v₂) rfl).mp hrest₂
                    have hpu : projPrimed u₂ = [] := projPrimed_eq_nil_of_mem_unprimed hu₂
                    rw [hEq₂]
                    simp only [projUnprimed, projPrimed, projUnprimed_append, projPrimed_append,
                      hpu, List.nil_append] at hsub ⊢
                    exact congrArg (AB.a :: ·) hsub
                · cases hrest₂ using Relation.ReflTransGen.head_induction_on with
                  | head hbad _ => exact False.elim (NFAwtl.not_step_reject hbad)
                · simp [exDFAwtlAuto] at hacc
                · cases hrest₂ using Relation.ReflTransGen.head_induction_on with
                  | head hbad _ => exact False.elim (NFAwtl.not_step_reject hbad)
            | b =>
              simp only [exDFAwtlAuto, Set.mem_singleton_iff] at hq₁; subst hq₁
              cases hrest using Relation.ReflTransGen.head_induction_on with
              | head hstep₂ hrest₂ =>
                rcases hstep₂.cases_running with
                  ⟨q₂, u₂, v₂, d₂, hEq₂, hu₂, ha₂, hq₂, rfl⟩ |
                  ⟨_, _, _, _, _, _, _, rfl⟩ | ⟨_, hacc, _⟩ | ⟨_, _, rfl⟩
                · cases d₂ with
                  | a => exact False.elim (ha₂ (Or.inl rfl))
                  | b => exact False.elim (ha₂ (Or.inr rfl))
                  | a' => simp [exDFAwtlAuto] at hq₂
                  | b' =>
                    simp only [exDFAwtlAuto, Set.mem_singleton_iff] at hq₂; subst hq₂
                    simp only [List.nil_append] at hEq₂
                    have hsub := (ih (u₂ ++ v₂).length
                      (by rw [hEq₂]; simp only [List.length_append, List.length_cons]; omega)
                      (u₂ ++ v₂) rfl).mp hrest₂
                    have hpu : projPrimed u₂ = [] := projPrimed_eq_nil_of_mem_unprimed hu₂
                    rw [hEq₂]
                    simp only [projUnprimed, projPrimed, projUnprimed_append, projPrimed_append,
                      hpu, List.nil_append] at hsub ⊢
                    exact congrArg (AB.b :: ·) hsub
                · cases hrest₂ using Relation.ReflTransGen.head_induction_on with
                  | head hbad _ => exact False.elim (NFAwtl.not_step_reject hbad)
                · simp [exDFAwtlAuto] at hacc
                · cases hrest₂ using Relation.ReflTransGen.head_induction_on with
                  | head hbad _ => exact False.elim (NFAwtl.not_step_reject hbad)
            | a' =>
              simp only [exDFAwtlAuto, Set.mem_singleton_iff] at hq₁; subst hq₁
              cases hrest using Relation.ReflTransGen.head_induction_on with
              | head hstep₂ hrest₂ =>
                rcases hstep₂.cases_running with
                  ⟨q₂, u₂, v₂, d₂, hEq₂, hu₂, ha₂, hq₂, rfl⟩ |
                  ⟨_, _, _, _, _, _, _, rfl⟩ | ⟨_, hacc, _⟩ | ⟨_, _, rfl⟩
                · cases d₂ with
                  | a' => exact False.elim (ha₂ (Or.inl rfl))
                  | b' => exact False.elim (ha₂ (Or.inr rfl))
                  | b => simp [exDFAwtlAuto] at hq₂
                  | a =>
                    simp only [exDFAwtlAuto, Set.mem_singleton_iff] at hq₂; subst hq₂
                    simp only [List.nil_append] at hEq₂
                    have hsub := (ih (u₂ ++ v₂).length
                      (by rw [hEq₂]; simp only [List.length_append, List.length_cons]; omega)
                      (u₂ ++ v₂) rfl).mp hrest₂
                    have hpu : projUnprimed u₂ = [] := projUnprimed_eq_nil_of_mem_primed hu₂
                    rw [hEq₂]
                    simp only [projUnprimed, projPrimed, projUnprimed_append, projPrimed_append,
                      hpu, List.nil_append] at hsub ⊢
                    exact congrArg (AB.a :: ·) hsub
                · cases hrest₂ using Relation.ReflTransGen.head_induction_on with
                  | head hbad _ => exact False.elim (NFAwtl.not_step_reject hbad)
                · simp [exDFAwtlAuto] at hacc
                · cases hrest₂ using Relation.ReflTransGen.head_induction_on with
                  | head hbad _ => exact False.elim (NFAwtl.not_step_reject hbad)
            | b' =>
              simp only [exDFAwtlAuto, Set.mem_singleton_iff] at hq₁; subst hq₁
              cases hrest using Relation.ReflTransGen.head_induction_on with
              | head hstep₂ hrest₂ =>
                rcases hstep₂.cases_running with
                  ⟨q₂, u₂, v₂, d₂, hEq₂, hu₂, ha₂, hq₂, rfl⟩ |
                  ⟨_, _, _, _, _, _, _, rfl⟩ | ⟨_, hacc, _⟩ | ⟨_, _, rfl⟩
                · cases d₂ with
                  | a' => exact False.elim (ha₂ (Or.inl rfl))
                  | b' => exact False.elim (ha₂ (Or.inr rfl))
                  | a => simp [exDFAwtlAuto] at hq₂
                  | b =>
                    simp only [exDFAwtlAuto, Set.mem_singleton_iff] at hq₂; subst hq₂
                    simp only [List.nil_append] at hEq₂
                    have hsub := (ih (u₂ ++ v₂).length
                      (by rw [hEq₂]; simp only [List.length_append, List.length_cons]; omega)
                      (u₂ ++ v₂) rfl).mp hrest₂
                    have hpu : projUnprimed u₂ = [] := projUnprimed_eq_nil_of_mem_primed hu₂
                    rw [hEq₂]
                    simp only [projUnprimed, projPrimed, projUnprimed_append, projPrimed_append,
                      hpu, List.nil_append] at hsub ⊢
                    exact congrArg (AB.b :: ·) hsub
                · cases hrest₂ using Relation.ReflTransGen.head_induction_on with
                  | head hbad _ => exact False.elim (NFAwtl.not_step_reject hbad)
                · simp [exDFAwtlAuto] at hacc
                · cases hrest₂ using Relation.ReflTransGen.head_induction_on with
                  | head hbad _ => exact False.elim (NFAwtl.not_step_reject hbad)
          · cases hrest using Relation.ReflTransGen.head_induction_on with
            | head hbad _ => exact False.elim (NFAwtl.not_step_reject hbad)
          · exact False.elim (hw c List.mem_cons_self)
          · exact False.elim (hw c List.mem_cons_self)
      · intro hproj
        cases c with
        | a =>
          rcases NFAwtl.exists_all_or_split ({ABPrime.a, ABPrime.b} : Set ABPrime) rest with
            hall | ⟨u, d, v, rfl, hu, hd⟩
          · have hp : projPrimed rest = [] := projPrimed_eq_nil_of_mem_unprimed hall
            simp [projUnprimed, projPrimed, hp] at hproj
          · have hpu : projPrimed u = [] := projPrimed_eq_nil_of_mem_unprimed hu
            cases d with
            | a => exact False.elim (hd (Or.inl rfl))
            | b => exact False.elim (hd (Or.inr rfl))
            | b' =>
              simp [projUnprimed, projPrimed, projPrimed_append, hpu] at hproj
            | a' =>
              simp only [projUnprimed, projPrimed, projPrimed_append, hpu, List.nil_append,
                List.cons.injEq, true_and] at hproj
              have h1 : exDFAwtlAuto.Step (.running .q0 ([] ++ ABPrime.a :: (u ++ .a' :: v)))
                  (.running .qa' ([] ++ (u ++ .a' :: v))) :=
                .read (by simp) (by simp [exDFAwtlAuto]) (by simp [exDFAwtlAuto])
              have h2 : exDFAwtlAuto.Step (.running .qa' (u ++ ABPrime.a' :: v))
                  (.running .q0 (u ++ v)) :=
                .read hu (by simp [exDFAwtlAuto]) (by simp [exDFAwtlAuto])
              have hrest : exDFAwtlAuto.Steps (.running .q0 (u ++ v)) .accept :=
                (ih (u ++ v).length (by simp only [List.length_append, List.length_cons]; omega)
                  (u ++ v) rfl).mpr (by
                    rw [projUnprimed_append, projPrimed_append, hpu, List.nil_append]
                    simpa [projUnprimed_append, projUnprimed] using hproj)
              exact .head h1 (.head h2 hrest)
        | b =>
          rcases NFAwtl.exists_all_or_split ({ABPrime.a, ABPrime.b} : Set ABPrime) rest with
            hall | ⟨u, d, v, rfl, hu, hd⟩
          · have hp : projPrimed rest = [] := projPrimed_eq_nil_of_mem_unprimed hall
            simp [projUnprimed, projPrimed, hp] at hproj
          · have hpu : projPrimed u = [] := projPrimed_eq_nil_of_mem_unprimed hu
            cases d with
            | a => exact False.elim (hd (Or.inl rfl))
            | b => exact False.elim (hd (Or.inr rfl))
            | a' =>
              simp [projUnprimed, projPrimed, projPrimed_append, hpu] at hproj
            | b' =>
              simp only [projUnprimed, projPrimed, projPrimed_append, hpu, List.nil_append,
                List.cons.injEq, true_and] at hproj
              have h1 : exDFAwtlAuto.Step (.running .q0 ([] ++ ABPrime.b :: (u ++ .b' :: v)))
                  (.running .qb' ([] ++ (u ++ .b' :: v))) :=
                .read (by simp) (by simp [exDFAwtlAuto]) (by simp [exDFAwtlAuto])
              have h2 : exDFAwtlAuto.Step (.running .qb' (u ++ ABPrime.b' :: v))
                  (.running .q0 (u ++ v)) :=
                .read hu (by simp [exDFAwtlAuto]) (by simp [exDFAwtlAuto])
              have hrest : exDFAwtlAuto.Steps (.running .q0 (u ++ v)) .accept :=
                (ih (u ++ v).length (by simp only [List.length_append, List.length_cons]; omega)
                  (u ++ v) rfl).mpr (by
                    rw [projUnprimed_append, projPrimed_append, hpu, List.nil_append]
                    simpa [projUnprimed_append, projUnprimed] using hproj)
              exact .head h1 (.head h2 hrest)
        | a' =>
          rcases NFAwtl.exists_all_or_split ({ABPrime.a', ABPrime.b'} : Set ABPrime) rest with
            hall | ⟨u, d, v, rfl, hu, hd⟩
          · have hp : projUnprimed rest = [] := projUnprimed_eq_nil_of_mem_primed hall
            simp [projUnprimed, projPrimed, hp] at hproj
          · have hpu : projUnprimed u = [] := projUnprimed_eq_nil_of_mem_primed hu
            cases d with
            | a' => exact False.elim (hd (Or.inl rfl))
            | b' => exact False.elim (hd (Or.inr rfl))
            | b =>
              simp [projUnprimed, projPrimed, projUnprimed_append, hpu] at hproj
            | a =>
              simp only [projUnprimed, projPrimed, projUnprimed_append, hpu, List.nil_append,
                List.cons.injEq, true_and] at hproj
              have h1 : exDFAwtlAuto.Step (.running .q0 ([] ++ ABPrime.a' :: (u ++ .a :: v)))
                  (.running .qa ([] ++ (u ++ .a :: v))) :=
                .read (by simp) (by simp [exDFAwtlAuto]) (by simp [exDFAwtlAuto])
              have h2 : exDFAwtlAuto.Step (.running .qa (u ++ ABPrime.a :: v))
                  (.running .q0 (u ++ v)) :=
                .read hu (by simp [exDFAwtlAuto]) (by simp [exDFAwtlAuto])
              have hrest : exDFAwtlAuto.Steps (.running .q0 (u ++ v)) .accept :=
                (ih (u ++ v).length (by simp only [List.length_append, List.length_cons]; omega)
                  (u ++ v) rfl).mpr (by
                    rw [projUnprimed_append, projPrimed_append, hpu, List.nil_append]
                    simpa [projPrimed_append, projPrimed] using hproj)
              exact .head h1 (.head h2 hrest)
        | b' =>
          rcases NFAwtl.exists_all_or_split ({ABPrime.a', ABPrime.b'} : Set ABPrime) rest with
            hall | ⟨u, d, v, rfl, hu, hd⟩
          · have hp : projUnprimed rest = [] := projUnprimed_eq_nil_of_mem_primed hall
            simp [projUnprimed, projPrimed, hp] at hproj
          · have hpu : projUnprimed u = [] := projUnprimed_eq_nil_of_mem_primed hu
            cases d with
            | a' => exact False.elim (hd (Or.inl rfl))
            | b' => exact False.elim (hd (Or.inr rfl))
            | a =>
              simp [projUnprimed, projPrimed, projUnprimed_append, hpu] at hproj
            | b =>
              simp only [projUnprimed, projPrimed, projUnprimed_append, hpu, List.nil_append,
                List.cons.injEq, true_and] at hproj
              have h1 : exDFAwtlAuto.Step (.running .q0 ([] ++ ABPrime.b' :: (u ++ .b :: v)))
                  (.running .qb ([] ++ (u ++ .b :: v))) :=
                .read (by simp) (by simp [exDFAwtlAuto]) (by simp [exDFAwtlAuto])
              have h2 : exDFAwtlAuto.Step (.running .qb (u ++ ABPrime.b :: v))
                  (.running .q0 (u ++ v)) :=
                .read hu (by simp [exDFAwtlAuto]) (by simp [exDFAwtlAuto])
              have hrest : exDFAwtlAuto.Steps (.running .q0 (u ++ v)) .accept :=
                (ih (u ++ v).length (by simp only [List.length_append, List.length_cons]; omega)
                  (u ++ v) rfl).mpr (by
                    rw [projUnprimed_append, projPrimed_append, hpu, List.nil_append]
                    simpa [projPrimed_append, projPrimed] using hproj)
              exact .head h1 (.head h2 hrest)

/-- Example 3 (`ExDFAwtl`, `main.tex:361-363`):
`L(A_c) = { sh(w, φ(w)) | w ∈ {a, b}* }`. -/
theorem exDFAwtlAuto_language :
    exDFAwtlAuto.language =
      { w | ∃ u : List AB, IsShuffle (u.map abToUnprimed) (u.map abToPrimed) w } := by
  ext w
  simp only [NFAwtl.mem_language_iff, NFAwtl.accepts_iff]
  constructor
  · rintro ⟨q, hq, hsteps⟩
    simp only [exDFAwtlAuto, Set.mem_singleton_iff] at hq
    subst hq
    have hproj := (exDFAwtlAuto_steps_q0_iff w).mp hsteps
    exact ⟨projUnprimed w, isShuffle_abPrime_iff.mpr ⟨rfl, hproj.symm⟩⟩
  · rintro ⟨u, hsh⟩
    obtain ⟨h1, h2⟩ := isShuffle_abPrime_iff.mp hsh
    exact ⟨.q0, rfl, (exDFAwtlAuto_steps_q0_iff w).mpr (h1.trans h2.symm)⟩

/-- Example 3 (`ExDFAwtl`, `main.tex:355-360`): `abba'b'ab'a' ∈ L(A_c)`. -/
theorem exDFAwtlAuto_accepts_sample :
    [ABPrime.a, .b, .b, .a', .b', .a, .b', .a'] ∈ exDFAwtlAuto.language := by
  rw [NFAwtl.mem_language_iff, NFAwtl.accepts_iff]
  exact ⟨.q0, rfl, (exDFAwtlAuto_steps_q0_iff _).mpr rfl⟩

/-! ## Example 7 (`Ex1`, `main.tex:489-504`) -/

/-- Three-letter alphabet `{a, b, c}` used in Example 7, Corollary 11, Example 13, Theorem 17,
and Example 20. -/
inductive ABC where
  /-- Letter `a`. -/
  | a
  /-- Letter `b`. -/
  | b
  /-- Letter `c`. -/
  | c
  deriving DecidableEq

/-- `Finite` instance for `ABC`. -/
instance : Finite ABC :=
  Finite.of_equiv (Fin 3)
    { toFun := fun | 0 => .a | 1 => .b | 2 => .c
      invFun := fun | .a => 0 | .b => 1 | .c => 2
      left_inv := fun i => by
        match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
      right_inv := fun s => by cases s <;> rfl }

/-- The non-context-free language `{ a^n b^n c^n | n ≥ 0 }`. -/
def langABC : Language ABC :=
  { w | ∃ n : ℕ, w = List.replicate n .a ++ List.replicate n .b ++ List.replicate n .c }

/-- Membership characterization for `langABC`. -/
theorem mem_langABC_iff {w : List ABC} :
    w ∈ langABC ↔ ∃ n : ℕ, w = List.replicate n .a ++ List.replicate n .b ++ List.replicate n .c :=
  Iff.rfl

/-- State set `{q_a, q_b, q_c, q_r}` for Example 7 (`Ex1`). -/
inductive Ex1State where
  /-- State `q_a`. -/
  | qa
  /-- State `q_b`. -/
  | qb
  /-- State `q_c`. -/
  | qc
  /-- State `q_r`. -/
  | qr
  deriving DecidableEq

/-- `Finite` instance for `Ex1State`. -/
instance : Finite Ex1State :=
  Finite.of_equiv (Fin 4)
    { toFun := fun | 0 => .qa | 1 => .qb | 2 => .qc | 3 => .qr
      invFun := fun | .qa => 0 | .qb => 1 | .qc => 2 | .qr => 3
      left_inv := fun i => by
        match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl
      right_inv := fun s => by cases s <;> rfl }

/-- The 4-state `nrDFAwtl` of Example 7 (`Ex1`, `main.tex:489-504`). -/
def ex1Auto : NrNFAwtl Ex1State ABC where
  tau
    | .qa => ∅
    | .qb => {.a}
    | .qc => {.b}
    | .qr => {.c}
  init := {.qa}
  delta
    | .qa, .a => {.qb}
    | .qb, .b => {.qc}
    | .qc, .c => {.qr}
    | _, _ => ∅
  deltaEnd
    | .qa => .accept
    | .qr => .cont {.qa}
    | _ => .cont ∅
  translucent_delta s ch hc := by
    cases s <;> cases ch <;> simp_all

/-- Example 7 (`Ex1`): `ex1Auto` is deterministic (`nrDFAwtl`). -/
theorem ex1Auto_isDet : ex1Auto.IsDet := by
  rw [NrNFAwtl.isDet_iff]
  refine ⟨⟨.qa, rfl, fun _ h => h⟩, ?_, ?_⟩
  · intro s ch x hx y hy
    cases s <;> cases ch <;> simp_all [ex1Auto]
  · intro s S hEnd x hx y hy
    cases s <;> simp only [ex1Auto, EndAction.cont.injEq] at hEnd
    · cases hEnd
    · subst hEnd; exact hx.elim
    · subst hEnd; exact hx.elim
    · subst hEnd; exact hx.trans hy.symm

private theorem all_eq_replicate {α : Type*} {x : α} {u : List α} (h : ∀ y ∈ u, y = x) :
    u = List.replicate u.length x := by
  induction u with
  | nil => rfl
  | cons y ys ih =>
    have hy : y = x := h y List.mem_cons_self
    subst hy
    rw [List.length_cons, List.replicate_succ]
    exact congrArg (y :: ·) (ih (fun z hz => h z (List.mem_cons_of_mem _ hz)))

/-- One sweep of `ex1Auto` on `a^{n+1} b^{n+1} c^{n+1}`. -/
theorem ex1Auto_sweep_succ (n : ℕ) :
    ex1Auto.Sweep .qa
      (List.replicate (n + 1) .a ++ List.replicate (n + 1) .b ++ List.replicate (n + 1) .c)
      .qr (List.replicate n .a ++ List.replicate n .b ++ List.replicate n .c) := by
  rw [NrNFAwtl.sweep_iff]
  refine ⟨List.replicate n .a ++ List.replicate n .b, List.replicate n .c, ?_, ?_, by simp⟩
  · have h1 : ex1Auto.LetterStep
        ([], .qa, [] ++ .a :: (List.replicate n .a ++ .b :: List.replicate n .b ++
          .c :: List.replicate n .c))
        ([] ++ [], .qb, List.replicate n .a ++ .b :: List.replicate n .b ++
          .c :: List.replicate n .c) :=
      .read (by simp) (by simp [ex1Auto]) (by simp [ex1Auto])
    have h2 : ex1Auto.LetterStep
        ([], .qb, List.replicate n .a ++ .b :: (List.replicate n .b ++ .c :: List.replicate n .c))
        ([] ++ List.replicate n .a, .qc, List.replicate n .b ++ .c :: List.replicate n .c) :=
      .read (by simp [ex1Auto]) (by simp [ex1Auto]) (by simp [ex1Auto])
    have h3 : ex1Auto.LetterStep
        (List.replicate n .a, .qc, List.replicate n .b ++ .c :: List.replicate n .c)
        (List.replicate n .a ++ List.replicate n .b, .qr, List.replicate n .c) :=
      .read (by simp [ex1Auto]) (by simp [ex1Auto]) (by simp [ex1Auto])
    simp only [List.replicate_succ, List.cons_append, List.nil_append,
      List.append_assoc] at h1 h2 h3 ⊢
    exact .head h1 (.head h2 (.head h3 .refl))
  · intro x hx
    simp only [List.mem_replicate] at hx
    exact hx.2

/-- Example 7 (`Ex1`, `main.tex:500-501`): sweep and cycle on `aabbcc`. -/
theorem ex1Auto_aabbcc_sweep_and_cycle :
    ex1Auto.Sweep .qa [.a, .a, .b, .b, .c, .c] .qr [.a, .b, .c] ∧
    ex1Auto.Cycle .qa [.a, .a, .b, .b, .c, .c] .qa [.a, .b, .c] := by
  have hsw : ex1Auto.Sweep .qa [.a, .a, .b, .b, .c, .c] .qr [.a, .b, .c] := by
    simpa using ex1Auto_sweep_succ 1
  exact ⟨hsw, NrNFAwtl.cycle_iff.mpr ⟨.qr, {.qa}, hsw, rfl, rfl⟩⟩

/-- Example 7 (`Ex1`, `main.tex:502`): `L(ex1Auto) = { a^n b^n c^n | n ≥ 0 }`. -/
theorem ex1Auto_language : ex1Auto.language = langABC := by
  ext w
  simp only [NrNFAwtl.mem_language_iff, NrNFAwtl.accepts_iff, langABC]
  constructor
  · rintro ⟨q, hq, hsteps⟩
    simp only [ex1Auto, Set.mem_singleton_iff] at hq
    subst hq
    induction hlen : w.length using Nat.strong_induction_on generalizing w with
    | ind len ih =>
      subst hlen
      cases hsteps using Relation.ReflTransGen.head_induction_on with
      | head hstep₁ hrest₁ =>
        rcases hstep₁.cases_running with
          ⟨q₁, u₁, v₁, ch₁, rfl, hu₁, _, hq₁, rfl⟩ |
          ⟨_, _, _, _, _, _, _, rfl⟩ |
          ⟨_, _, _, hEnd, _, _⟩ |
          ⟨hw, _, _⟩ | ⟨_, _, rfl⟩
        · have hu₁' : u₁ = [] := by
            cases u₁ with | nil => rfl | cons x _ => exact False.elim (hu₁ x List.mem_cons_self)
          subst hu₁'
          cases ch₁ with
          | b => simp [ex1Auto] at hq₁
          | c => simp [ex1Auto] at hq₁
          | a =>
            simp only [ex1Auto, Set.mem_singleton_iff] at hq₁; subst hq₁
            simp only [List.nil_append] at hrest₁ ⊢
            cases hrest₁ using Relation.ReflTransGen.head_induction_on with
            | head hstep₂ hrest₂ =>
              rcases hstep₂.cases_running with
                ⟨q₂, u₂, v₂, ch₂, rfl, hu₂, ha₂, hq₂, rfl⟩ |
                ⟨_, _, _, _, _, _, _, rfl⟩ |
                ⟨_, _, _, hEnd, hq₂, _⟩ |
                ⟨_, hEnd, _⟩ | ⟨_, _, rfl⟩
              · cases ch₂ with
                | a => exact False.elim (ha₂ rfl)
                | c => simp [ex1Auto] at hq₂
                | b =>
                  simp only [ex1Auto, Set.mem_singleton_iff] at hq₂; subst hq₂
                  cases hrest₂ using Relation.ReflTransGen.head_induction_on with
                  | head hstep₃ hrest₃ =>
                    rcases hstep₃.cases_running with
                      ⟨q₃, u₃, v₃, ch₃, rfl, hu₃, ha₃, hq₃, rfl⟩ |
                      ⟨_, _, _, _, _, _, _, rfl⟩ |
                      ⟨_, _, _, hEnd, hq₃, _⟩ |
                      ⟨_, hEnd, _⟩ | ⟨_, _, rfl⟩
                    · cases ch₃ with
                      | b => exact False.elim (ha₃ rfl)
                      | a => simp [ex1Auto] at hq₃
                      | c =>
                        simp only [ex1Auto, Set.mem_singleton_iff] at hq₃; subst hq₃
                        cases hrest₃ using Relation.ReflTransGen.head_induction_on with
                        | head hstep₄ hrest₄ =>
                          rcases hstep₄.cases_running with
                            ⟨_, _, _, ch₄, _, _, _, hq₄, _⟩ |
                            ⟨_, _, _, _, _, _, _, rfl⟩ |
                            ⟨q₄, S, hv₃, hEnd, hq₄, rfl⟩ |
                            ⟨_, hEnd, _⟩ | ⟨_, hEnd, _⟩
                          · cases ch₄ <;> simp [ex1Auto] at hq₄
                          · cases hrest₄ using Relation.ReflTransGen.head_induction_on with
                            | head hbad _ => exact False.elim (NrNFAwtl.not_step_reject hbad)
                          · simp only [ex1Auto, EndAction.cont.injEq] at hEnd
                            subst hEnd
                            simp only [Set.mem_singleton_iff] at hq₄; subst hq₄
                            simp only [List.nil_append] at hrest₄
                            have hlen_lt : (u₂ ++ u₃ ++ v₃).length <
                                (ABC.a :: (u₂ ++ ABC.b :: (u₃ ++ ABC.c :: v₃))).length := by
                              simp only [List.length_append, List.length_cons]
                              omega
                            obtain ⟨m, hm⟩ := ih (u₂ ++ u₃ ++ v₃).length hlen_lt
                              (u₂ ++ u₃ ++ v₃) hrest₄ rfl
                            have hu₂_rep : u₂ = List.replicate u₂.length .a := all_eq_replicate hu₂
                            have hu₃_rep : u₃ = List.replicate u₃.length .b := all_eq_replicate hu₃
                            have hv₃_rep : v₃ = List.replicate v₃.length .c := all_eq_replicate hv₃
                            have hu₂_len : u₂.length = m := by
                              have hca : (u₂ ++ u₃ ++ v₃).count .a = m := by
                                rw [hm]; simp [List.count_replicate]
                              rw [hu₂_rep, hu₃_rep, hv₃_rep] at hca
                              simpa [List.count_replicate] using hca
                            have hu₃_len : u₃.length = m := by
                              have hcb : (u₂ ++ u₃ ++ v₃).count .b = m := by
                                rw [hm]; simp [List.count_replicate]
                              rw [hu₂_rep, hu₃_rep, hv₃_rep] at hcb
                              simpa [List.count_replicate] using hcb
                            have hv₃_len : v₃.length = m := by
                              have hcc : (u₂ ++ u₃ ++ v₃).count .c = m := by
                                rw [hm]; simp [List.count_replicate]
                              rw [hu₂_rep, hu₃_rep, hv₃_rep] at hcc
                              simpa [List.count_replicate] using hcc
                            refine ⟨m + 1, ?_⟩
                            rw [hu₂_rep, hu₃_rep, hv₃_rep, hu₂_len, hu₃_len, hv₃_len]
                            simp [List.replicate_succ, List.append_assoc]
                          · simp [ex1Auto] at hEnd
                          · simp [ex1Auto] at hEnd
                    · cases hrest₃ using Relation.ReflTransGen.head_induction_on with
                      | head hbad _ => exact False.elim (NrNFAwtl.not_step_reject hbad)
                    · simp only [ex1Auto, EndAction.cont.injEq] at hEnd; subst hEnd; exact hq₃.elim
                    · simp [ex1Auto] at hEnd
                    · cases hrest₃ using Relation.ReflTransGen.head_induction_on with
                      | head hbad _ => exact False.elim (NrNFAwtl.not_step_reject hbad)
              · cases hrest₂ using Relation.ReflTransGen.head_induction_on with
                | head hbad _ => exact False.elim (NrNFAwtl.not_step_reject hbad)
              · simp only [ex1Auto, EndAction.cont.injEq] at hEnd; subst hEnd; exact hq₂.elim
              · simp [ex1Auto] at hEnd
              · cases hrest₂ using Relation.ReflTransGen.head_induction_on with
                | head hbad _ => exact False.elim (NrNFAwtl.not_step_reject hbad)
        · cases hrest₁ using Relation.ReflTransGen.head_induction_on with
          | head hbad _ => exact False.elim (NrNFAwtl.not_step_reject hbad)
        · simp [ex1Auto] at hEnd
        · cases w with
          | nil => exact ⟨0, rfl⟩
          | cons ch _ => exact False.elim (hw ch List.mem_cons_self)
        · cases hrest₁ using Relation.ReflTransGen.head_induction_on with
          | head hbad _ => exact False.elim (NrNFAwtl.not_step_reject hbad)
  · rintro ⟨n, rfl⟩
    refine ⟨.qa, rfl, ?_⟩
    induction n with
    | zero => exact .head (.acceptEnd (by simp) rfl) .refl
    | succ n ih =>
      have hcyc : ex1Auto.Cycle .qa
          (List.replicate (n + 1) .a ++ List.replicate (n + 1) .b ++ List.replicate (n + 1) .c)
          .qa (List.replicate n .a ++ List.replicate n .b ++ List.replicate n .c) :=
        NrNFAwtl.cycle_iff.mpr ⟨.qr, {.qa}, ex1Auto_sweep_succ n, rfl, rfl⟩
      exact hcyc.toSteps.trans ih

end Papers.arxiv_2208_14729
