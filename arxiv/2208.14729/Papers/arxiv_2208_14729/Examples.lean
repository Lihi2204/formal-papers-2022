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

public import Papers.arxiv_2208_14729.InclusionAndUnary
import Mathlib.Tactic.Ring
import Mathlib.Data.List.Flatten

/-!
# Detailed Examples: Non-Semilinear Regular Intersection and Emptiness

This module formalizes:
- Example 13 (`ExExp3`, `main.tex:676-807`) and its Claim (`main.tex:784`): the 9-state
  `nrDFAwtl` `A_{ex3}` whose Parikh image is `{(2n+1, 2n+1, 2n+1) | n ≥ 0}` (hence semilinear),
  yet whose intersection with `(abc)*` is the non-semilinear language
  `L_{exp3} = { (abc)^{3^n} | n ≥ 0 }`.
- Example 20 (`ExEmptiness`, `main.tex:1178-1218`): the 6-state `nrDFAwtl` with three
  individually realizable cycles connecting `q₀` to `Accept`, yet accepting the empty language.
-/

public section

namespace Papers.arxiv_2208_14729

open NrNFAwtl

/-! ## Example 13 (`ExExp3`, `main.tex:676-807`) -/

/-- Nine-state set `{q₀, …, q₈}` for Example 13 (`ExExp3`). -/
inductive ExExp3State where
  /-- State `q₀`. -/ | q0
  /-- State `q₁`. -/ | q1
  /-- State `q₂`. -/ | q2
  /-- State `q₃`. -/ | q3
  /-- State `q₄`. -/ | q4
  /-- State `q₅`. -/ | q5
  /-- State `q₆`. -/ | q6
  /-- State `q₇`. -/ | q7
  /-- State `q₈`. -/ | q8
  deriving DecidableEq

/-- `Finite` instance for `ExExp3State`. -/
instance : Finite ExExp3State :=
  Finite.of_equiv (Fin 9)
    { toFun := fun
        | 0 => .q0 | 1 => .q1 | 2 => .q2 | 3 => .q3 | 4 => .q4
        | 5 => .q5 | 6 => .q6 | 7 => .q7 | 8 => .q8
      invFun := fun
        | .q0 => 0 | .q1 => 1 | .q2 => 2 | .q3 => 3 | .q4 => 4
        | .q5 => 5 | .q6 => 6 | .q7 => 7 | .q8 => 8
      left_inv := fun i => by
        match i with
        | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl
        | ⟨5, _⟩ => rfl | ⟨6, _⟩ => rfl | ⟨7, _⟩ => rfl | ⟨8, _⟩ => rfl
      right_inv := fun s => by cases s <;> rfl }

/-- The 9-state `nrDFAwtl` `A_{ex3}` of Example 13 (`ExExp3`, `main.tex:676-700`). -/
def exExp3Auto : NrNFAwtl ExExp3State ABC where
  tau
    | .q0 => {.a}
    | .q3 => {.b}
    | .q6 => {.a, .c}
    | _ => ∅
  init := {.q0}
  delta
    | .q0, .b => {.q1}
    | .q1, .c => {.q2}
    | .q2, .a => {.q3}
    | .q3, .c => {.q4}
    | .q4, .a => {.q5}
    | .q5, .b => {.q6}
    | .q6, .b => {.q1}
    | .q7, .a => {.q8}
    | _, _ => ∅
  deltaEnd
    | .q2 => .cont {.q7}
    | .q6 => .cont {.q0}
    | .q8 => .accept
    | _ => .cont ∅
  translucent_delta s ch hc := by
    cases s <;> cases ch <;> simp_all

/-- Example 13 (`ExExp3`): `A_{ex3}` is deterministic (`nrDFAwtl`). -/
theorem exExp3Auto_isDet : exExp3Auto.IsDet := by
  rw [NrNFAwtl.isDet_iff]
  refine ⟨⟨.q0, rfl, fun _ h => h⟩, ?_, ?_⟩
  · intro s ch x hx y hy
    cases s <;> cases ch <;> simp_all [exExp3Auto]
  · intro s S hEnd x hx y hy
    cases s <;> simp only [exExp3Auto, EndAction.cont.injEq] at hEnd
    all_goals try (cases hEnd; done)
    all_goals (subst hEnd; simp_all)

/-- Parikh map `π : {a, b, c}* → ℕ³` counting occurrences of `a`, `b`, and `c`. -/
def parikhABC (w : List ABC) : ℕ × ℕ × ℕ :=
  (w.count .a, w.count .b, w.count .c)

/-- The word `(abc)^m` over `{a, b, c}`. -/
def abcPow : ℕ → List ABC
  | 0 => []
  | m + 1 => .a :: .b :: .c :: abcPow m

/-- The non-semilinear language `L_{exp3} = { (abc)^{3^n} | n ≥ 0 }`. -/
def langExp3 : Language ABC :=
  { w | ∃ n : ℕ, w = abcPow (3 ^ n) }

/-- The regular language `(abc)*`. -/
def abcStar : Language ABC :=
  { w | ∃ m : ℕ, w = abcPow m }

private theorem abcPow_add (m n : ℕ) : abcPow (m + n) = abcPow m ++ abcPow n := by
  induction m with
  | zero => simp [abcPow]
  | succ m ih => simp [abcPow, Nat.succ_add, ih]

/-- Parity-and-balance invariant for `A_{ex3}`: for any state `s` and tape `t = x ++ u`,
if `running x s u` reaches `accept`, the remaining counts `(a, b, c)` satisfy the exact
mod-2 and balance constraints forced by the state graph of Figure 1 (`FigExExp3`). -/
private def exExp3CountInv (s : ExExp3State) (a b c : ℕ) : Prop :=
  match s with
  | .q0 => ∃ k, a = 2 * k + 1 ∧ b = 2 * k + 1 ∧ c = 2 * k + 1
  | .q1 => ∃ k, a = 2 * k + 1 ∧ b = 2 * k ∧ c = 2 * k + 1
  | .q2 => ∃ k, a = 2 * k + 1 ∧ b = 2 * k ∧ c = 2 * k
  | .q3 => ∃ k, a = 2 * k + 2 ∧ b = 2 * k + 2 ∧ c = 2 * k + 2
  | .q4 => ∃ k, a = 2 * k + 2 ∧ b = 2 * k + 2 ∧ c = 2 * k + 1
  | .q5 => ∃ k, a = 2 * k + 1 ∧ b = 2 * k + 2 ∧ c = 2 * k + 1
  | .q6 => ∃ k, a = 2 * k + 1 ∧ b = 2 * k + 1 ∧ c = 2 * k + 1
  | .q7 => a = 1 ∧ b = 0 ∧ c = 0
  | .q8 => a = 0 ∧ b = 0 ∧ c = 0

private theorem exExp3_left_nil_q7_q8 {w x u : List ABC} {s : ExExp3State}
    (h : exExp3Auto.Steps (.running [] .q0 w) (.running x s u)) :
    (s = .q7 → x = []) ∧ (s = .q8 → x = []) := by
  suffices ∀ c₁ c₂, exExp3Auto.Steps c₁ c₂ →
      (∀ x₁ s₁ u₁, c₁ = .running x₁ s₁ u₁ → (s₁ = .q7 → x₁ = []) ∧ (s₁ = .q8 → x₁ = [])) →
      (∀ x₂ s₂ u₂, c₂ = .running x₂ s₂ u₂ → (s₂ = .q7 → x₂ = []) ∧ (s₂ = .q8 → x₂ = [])) by
    exact this _ _ h
      (fun _ _ _ hc => by cases hc; exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩) x s u rfl
  intro c₁ c₂ hst
  induction hst with
  | refl => intro h1; exact h1
  | tail _ hstep ih =>
    intro h1 x₂ s₂ u₂ hc₂
    have hmid := ih h1
    subst hc₂
    cases hstep with
    | @read q₁ q₂ x₁ u₁ v ch hu ha hq₂ =>
      constructor
      · intro h7; subst h7
        cases q₁ <;> cases ch <;> simp [exExp3Auto] at hq₂
      · intro h8; subst h8
        cases q₁ <;> cases ch <;> simp [exExp3Auto] at hq₂
        have hx₁ := (hmid x₁ .q7 _ rfl).1 rfl
        have hu₁ : u₁ = [] := by
          cases u₁ with | nil => rfl | cons y _ => exact False.elim (hu y List.mem_cons_self)
        simp [hx₁, hu₁]
    | restart _ _ _ => exact ⟨fun _ => rfl, fun _ => rfl⟩

private theorem exExp3_inv_of_accept {w x u : List ABC} {s : ExExp3State}
    (hreach : exExp3Auto.Steps (.running [] .q0 w) (.running x s u))
    (hacc : exExp3Auto.Steps (.running x s u) .accept) :
    exExp3CountInv s ((x ++ u).count .a) ((x ++ u).count .b) ((x ++ u).count .c) := by
  generalize hc : Config.running x s u = c at hacc
  induction hacc using Relation.ReflTransGen.head_induction_on generalizing x s u with
  | refl => cases hc
  | head hstep hrest ih =>
    subst hc
    cases hstep with
    | @read _ s' _ u₁ v ch hu ha hs' =>
      have hreach' : exExp3Auto.Steps (.running [] .q0 w) (.running (x ++ u₁) s' v) :=
        hreach.tail (.read hu ha hs')
      have hinv := ih hreach' rfl
      have hca : (x ++ (u₁ ++ ch :: v)).count .a =
          ((x ++ u₁) ++ v).count .a + (if ch = .a then 1 else 0) := by
        simp only [List.count_append, List.count_cons, beq_iff_eq]
        split_ifs <;> omega
      have hcb : (x ++ (u₁ ++ ch :: v)).count .b =
          ((x ++ u₁) ++ v).count .b + (if ch = .b then 1 else 0) := by
        simp only [List.count_append, List.count_cons, beq_iff_eq]
        split_ifs <;> omega
      have hcc : (x ++ (u₁ ++ ch :: v)).count .c =
          ((x ++ u₁) ++ v).count .c + (if ch = .c then 1 else 0) := by
        simp only [List.count_append, List.count_cons, beq_iff_eq]
        split_ifs <;> omega
      cases s <;> cases ch <;> simp only [exExp3Auto, Set.mem_singleton_iff,
        Set.mem_empty_iff_false] at hs'
      all_goals (
        subst hs'
        simp only [reduceCtorEq, ↓reduceIte, add_zero] at hca hcb hcc
        dsimp only [exExp3CountInv] at hinv ⊢)
      · obtain ⟨k, h1, h2, h3⟩ := hinv; exact ⟨k, by omega, by omega, by omega⟩
      · obtain ⟨k, h1, h2, h3⟩ := hinv; exact ⟨k, by omega, by omega, by omega⟩
      · obtain ⟨k, h1, h2, h3⟩ := hinv; exact ⟨k + 1, by omega, by omega, by omega⟩
      · obtain ⟨k, h1, h2, h3⟩ := hinv; exact ⟨k, by omega, by omega, by omega⟩
      · obtain ⟨k, h1, h2, h3⟩ := hinv; exact ⟨k, by omega, by omega, by omega⟩
      · obtain ⟨k, h1, h2, h3⟩ := hinv; exact ⟨k, by omega, by omega, by omega⟩
      · obtain ⟨k, h1, h2, h3⟩ := hinv; exact ⟨k, by omega, by omega, by omega⟩
      · obtain ⟨h1, h2, h3⟩ := hinv; exact ⟨by omega, by omega, by omega⟩
    | rejectLetter _ _ _ =>
      cases hrest using Relation.ReflTransGen.head_induction_on with
      | head hbad _ => exact False.elim (not_step_reject hbad)
    | @restart _ s' _ _ S hw hEnd hs' =>
      have hreach' : exExp3Auto.Steps (.running [] .q0 w) (.running [] s' (x ++ u)) :=
        hreach.tail (.restart hw hEnd hs')
      have hinv := ih hreach' rfl
      simp only [List.nil_append] at hinv
      cases s <;> simp only [exExp3Auto, EndAction.cont.injEq] at hEnd
      all_goals try (cases hEnd; done)
      all_goals (subst hEnd; try exact hs'.elim)
      · simp only [Set.mem_singleton_iff] at hs'; subst hs'
        dsimp only [exExp3CountInv] at hinv ⊢
        exact ⟨0, by omega, by omega, by omega⟩
      · simp only [Set.mem_singleton_iff] at hs'; subst hs'
        exact hinv
    | acceptEnd hw hEnd =>
      cases s <;> simp only [exExp3Auto] at hEnd
      all_goals try (cases hEnd; done)
      have hx : x = [] := (exExp3_left_nil_q7_q8 hreach).2 rfl
      have hu : u = [] := by
        cases u with | nil => rfl | cons y _ => exact False.elim (hw y List.mem_cons_self)
      subst hx hu
      exact ⟨rfl, rfl, rfl⟩
    | rejectEnd _ _ =>
      cases hrest using Relation.ReflTransGen.head_induction_on with
      | head hbad _ => exact False.elim (not_step_reject hbad)

/-- Example 13 (`ExExp3`, `main.tex:742-743`):
`π(L(A_{ex3})) ⊆ { (2n + 1, 2n + 1, 2n + 1) | n ≥ 0 }`. -/
theorem exExp3_parikh_subset {w : List ABC} (hw : w ∈ exExp3Auto.language) :
    ∃ n : ℕ, parikhABC w = (2 * n + 1, 2 * n + 1, 2 * n + 1) := by
  rw [mem_language_iff, accepts_iff] at hw
  obtain ⟨q, hq, hsteps⟩ := hw
  simp only [exExp3Auto, Set.mem_singleton_iff] at hq
  subst hq
  have hinv := exExp3_inv_of_accept .refl hsteps
  simp only [List.nil_append, exExp3CountInv] at hinv
  obtain ⟨k, h1, h2, h3⟩ := hinv
  exact ⟨k, by simp [parikhABC, h1, h2, h3]⟩

/-- One 6-step block inside a sweep of `A_{ex3}` on `(abc)^3`:
`x · q₀ · (abc)^3 · rest ⊢^* x · ab · q₆ · c · rest`. -/
private theorem exExp3_q0_three (x rest : List ABC) :
    exExp3Auto.Steps (.running x .q0 (abcPow 3 ++ rest))
      (.running (x ++ [.a, .b]) .q6 (.c :: rest)) := by
  have h1 : exExp3Auto.Step (.running x .q0 ([.a] ++ .b :: (.c :: abcPow 2 ++ rest)))
      (.running (x ++ [.a]) .q1 (.c :: abcPow 2 ++ rest)) :=
    .read (by simp [exExp3Auto]) (by simp [exExp3Auto]) (by simp [exExp3Auto])
  have h2 : exExp3Auto.Step (.running (x ++ [.a]) .q1 ([] ++ .c :: (abcPow 2 ++ rest)))
      (.running ((x ++ [.a]) ++ []) .q2 (abcPow 2 ++ rest)) :=
    .read (by simp) (by simp [exExp3Auto]) (by simp [exExp3Auto])
  have h3 : exExp3Auto.Step (.running (x ++ [.a]) .q2 ([] ++ .a :: (.b :: .c :: abcPow 1 ++ rest)))
      (.running ((x ++ [.a]) ++ []) .q3 (.b :: .c :: abcPow 1 ++ rest)) :=
    .read (by simp) (by simp [exExp3Auto]) (by simp [exExp3Auto])
  have h4 : exExp3Auto.Step (.running (x ++ [.a]) .q3 ([.b] ++ .c :: (abcPow 1 ++ rest)))
      (.running ((x ++ [.a]) ++ [.b]) .q4 (abcPow 1 ++ rest)) :=
    .read (by simp [exExp3Auto]) (by simp [exExp3Auto]) (by simp [exExp3Auto])
  have h5 : exExp3Auto.Step (.running (x ++ [.a, .b]) .q4 ([] ++ .a :: (.b :: .c :: rest)))
      (.running ((x ++ [.a, .b]) ++ []) .q5 (.b :: .c :: rest)) :=
    .read (by simp) (by simp [exExp3Auto]) (by simp [exExp3Auto])
  have h6 : exExp3Auto.Step (.running (x ++ [.a, .b]) .q5 ([] ++ .b :: (.c :: rest)))
      (.running ((x ++ [.a, .b]) ++ []) .q6 (.c :: rest)) :=
    .read (by simp) (by simp [exExp3Auto]) (by simp [exExp3Auto])
  simp only [List.append_nil, List.nil_append, List.append_assoc,
    List.cons_append] at h1 h2 h3 h4 h5 h6
  exact .head (by simpa [abcPow] using h1)
    (.head h2 (.head h3 (.head (by simpa [List.append_assoc] using h4)
      (.head (by simpa [abcPow] using h5) (.head h6 .refl)))))

/-- Repeating block from `q₆` on `c · (abc)^3 · rest`:
`x · ab · q₆ · c · (abc)^3 · rest ⊢^* x · abc · ab · q₆ · c · rest`. -/
private theorem exExp3_q6_three (x rest : List ABC) :
    exExp3Auto.Steps (.running (x ++ [.a, .b]) .q6 (.c :: (abcPow 3 ++ rest)))
      (.running ((x ++ [.a, .b, .c]) ++ [.a, .b]) .q6 (.c :: rest)) := by
  have h1 : exExp3Auto.Step
      (.running (x ++ [.a, .b]) .q6 ([.c, .a] ++ .b :: (.c :: abcPow 2 ++ rest)))
      (.running ((x ++ [.a, .b]) ++ [.c, .a]) .q1 (.c :: abcPow 2 ++ rest)) :=
    .read (by simp [exExp3Auto]) (by simp [exExp3Auto]) (by simp [exExp3Auto])
  have h2 : exExp3Auto.Step
      (.running (x ++ [.a, .b, .c, .a]) .q1 ([] ++ .c :: (abcPow 2 ++ rest)))
      (.running ((x ++ [.a, .b, .c, .a]) ++ []) .q2 (abcPow 2 ++ rest)) :=
    .read (by simp) (by simp [exExp3Auto]) (by simp [exExp3Auto])
  have h3 : exExp3Auto.Step
      (.running (x ++ [.a, .b, .c, .a]) .q2 ([] ++ .a :: (.b :: .c :: abcPow 1 ++ rest)))
      (.running ((x ++ [.a, .b, .c, .a]) ++ []) .q3 (.b :: .c :: abcPow 1 ++ rest)) :=
    .read (by simp) (by simp [exExp3Auto]) (by simp [exExp3Auto])
  have h4 : exExp3Auto.Step
      (.running (x ++ [.a, .b, .c, .a]) .q3 ([.b] ++ .c :: (abcPow 1 ++ rest)))
      (.running ((x ++ [.a, .b, .c, .a]) ++ [.b]) .q4 (abcPow 1 ++ rest)) :=
    .read (by simp [exExp3Auto]) (by simp [exExp3Auto]) (by simp [exExp3Auto])
  have h5 : exExp3Auto.Step
      (.running (x ++ [.a, .b, .c, .a, .b]) .q4 ([] ++ .a :: (.b :: .c :: rest)))
      (.running ((x ++ [.a, .b, .c, .a, .b]) ++ []) .q5 (.b :: .c :: rest)) :=
    .read (by simp) (by simp [exExp3Auto]) (by simp [exExp3Auto])
  have h6 : exExp3Auto.Step
      (.running (x ++ [.a, .b, .c, .a, .b]) .q5 ([] ++ .b :: (.c :: rest)))
      (.running ((x ++ [.a, .b, .c, .a, .b]) ++ []) .q6 (.c :: rest)) :=
    .read (by simp) (by simp [exExp3Auto]) (by simp [exExp3Auto])
  simp only [List.append_nil, List.nil_append, List.append_assoc,
    List.cons_append] at h1 h2 h3 h4 h5 h6
  exact .head (by simpa [abcPow, List.append_assoc] using h1)
    (.head h2 (.head h3 (.head h4
      (.head (by simpa [abcPow] using h5) (.head (by simpa [List.append_assoc] using h6) .refl)))))

/-- Iterating the `q₆` block `k` times across `(abc)^{3k}`. -/
private theorem exExp3_q6_three_iter (k : ℕ) (x rest : List ABC) :
    exExp3Auto.Steps (.running (x ++ [.a, .b]) .q6 (.c :: (abcPow (3 * k) ++ rest)))
      (.running ((x ++ abcPow k) ++ [.a, .b]) .q6 (.c :: rest)) := by
  induction k generalizing x with
  | zero => simp only [abcPow, List.nil_append, List.append_nil]; exact .refl
  | succ k ih =>
    have hmul : 3 * (k + 1) = 3 + 3 * k := by omega
    rw [hmul, abcPow_add, List.append_assoc]
    have hstep := exExp3_q6_three x (abcPow (3 * k) ++ rest)
    have hrest := ih (x ++ [.a, .b, .c])
    have heq : (x ++ [.a, .b, .c]) ++ abcPow k = x ++ abcPow (k + 1) := by
      simp [abcPow, List.append_assoc]
    rw [heq] at hrest
    exact hstep.trans hrest

/-- One complete cycle of `A_{ex3}` on `(abc)^{3n}` (`n ≥ 1`) reduces `(abc)^{3n}` to `(abc)^n`
(`main.tex:746-762`). -/
theorem exExp3_cycle_3n {n : ℕ} (hn : 1 ≤ n) :
    exExp3Auto.Steps (.running [] .q0 (abcPow (3 * n))) (.running [] .q0 (abcPow n)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hmul : 3 * (k + 1) = 3 + 3 * k := by omega
  rw [hmul, abcPow_add]
  have h1 := exExp3_q0_three [] (abcPow (3 * k))
  have h2 := exExp3_q6_three_iter k [] []
  simp only [List.nil_append, List.append_nil] at h1 h2
  have h3 : exExp3Auto.Step (.running (abcPow k ++ [.a, .b]) .q6 [.c])
      (.running [] .q0 ((abcPow k ++ [.a, .b]) ++ [.c])) :=
    .restart (by simp [exExp3Auto]) rfl rfl
  have heq : (abcPow k ++ [.a, .b]) ++ [.c] = abcPow (k + 1) := by
    rw [show k + 1 = k + 1 from rfl, abcPow_add]
    simp [abcPow, List.append_assoc]
  rw [heq] at h3
  exact (h1.trans h2).tail h3

/-- `A_{ex3}` accepts `abc` (`main.tex:764-765`). -/
theorem exExp3_accepts_abc :
    exExp3Auto.Steps (.running [] .q0 (abcPow 1)) .accept := by
  have h1 : exExp3Auto.Step (.running [] .q0 ([.a] ++ .b :: [.c]))
      (.running ([] ++ [.a]) .q1 [.c]) :=
    .read (by simp [exExp3Auto]) (by simp [exExp3Auto]) (by simp [exExp3Auto])
  have h2 : exExp3Auto.Step (.running [.a] .q1 ([] ++ .c :: []))
      (.running ([.a] ++ []) .q2 []) :=
    .read (by simp) (by simp [exExp3Auto]) (by simp [exExp3Auto])
  have h3 : exExp3Auto.Step (.running [.a] .q2 []) (.running [] .q7 ([.a] ++ [])) :=
    .restart (by simp) rfl rfl
  have h4 : exExp3Auto.Step (.running [] .q7 ([] ++ .a :: [])) (.running ([] ++ []) .q8 []) :=
    .read (by simp) (by simp [exExp3Auto]) (by simp [exExp3Auto])
  have h5 : exExp3Auto.Step (.running [] .q8 []) .accept :=
    .acceptEnd (by simp) rfl
  simp only [List.nil_append, List.append_nil] at h1 h2 h3 h4
  exact .head (by simpa [abcPow] using h1) (.head h2 (.head h3 (.head h4 (.head h5 .refl))))

/-- Example 13 (`ExExp3`, `main.tex:766`): `L_{exp3} ⊆ L(A_{ex3})`. -/
theorem exExp3_langExp3_subset : langExp3 ≤ exExp3Auto.language := by
  rintro w ⟨n, rfl⟩
  change abcPow (3 ^ n) ∈ exExp3Auto.language
  rw [mem_language_iff, accepts_iff]
  refine ⟨.q0, rfl, ?_⟩
  induction n with
  | zero => simpa using exExp3_accepts_abc
  | succ n ih =>
    have hpow : 3 ^ (n + 1) = 3 * 3 ^ n := by ring
    rw [hpow]
    exact (exExp3_cycle_3n (Nat.one_le_pow n 3 (by omega))).trans ih

/-- The family `ab(cacabb)^n c` from `main.tex:768`. -/
def cacabbWord (n : ℕ) : List ABC :=
  [.a, .b] ++ (List.replicate n [ABC.c, .a, .c, .a, .b, .b]).flatten ++ [.c]

/-- Example 13 (`ExExp3`, `main.tex:768-774`): `ab(cacabb)^n c ∈ L(A_{ex3})` for all `n`. -/
theorem exExp3_cacabb_mem (n : ℕ) : cacabbWord n ∈ exExp3Auto.language := by
  rw [mem_language_iff, accepts_iff]
  refine ⟨.q0, rfl, ?_⟩
  have h1 : exExp3Auto.Step
      (.running [] .q0
        ([.a] ++ .b :: ((List.replicate n [ABC.c, .a, .c, .a, .b, .b]).flatten ++ [.c])))
      (.running ([] ++ [.a]) .q1
        ((List.replicate n [ABC.c, .a, .c, .a, .b, .b]).flatten ++ [.c])) :=
    .read (by simp [exExp3Auto]) (by simp [exExp3Auto]) (by simp [exExp3Auto])
  simp only [List.nil_append] at h1
  refine .head (by simpa [cacabbWord, List.append_assoc] using h1) ?_
  clear h1
  induction n with
  | zero =>
    simp only [List.replicate_zero, List.flatten_nil, List.nil_append]
    have h2 : exExp3Auto.Step (.running [.a] .q1 ([] ++ .c :: []))
        (.running ([.a] ++ []) .q2 []) :=
      .read (by simp) (by simp [exExp3Auto]) (by simp [exExp3Auto])
    have h3 : exExp3Auto.Step (.running [.a] .q2 []) (.running [] .q7 ([.a] ++ [])) :=
      .restart (by simp) rfl rfl
    have h4 : exExp3Auto.Step (.running [] .q7 ([] ++ .a :: [])) (.running ([] ++ []) .q8 []) :=
      .read (by simp) (by simp [exExp3Auto]) (by simp [exExp3Auto])
    have h5 : exExp3Auto.Step (.running [] .q8 []) .accept := .acceptEnd (by simp) rfl
    simp only [List.nil_append, List.append_nil] at h2 h3 h4
    exact .head h2 (.head h3 (.head h4 (.head h5 .refl)))
  | succ n ih =>
    set rest := (List.replicate n [ABC.c, .a, .c, .a, .b, .b]).flatten ++ [.c]
    have h2 : exExp3Auto.Step (.running [.a] .q1 ([] ++ .c :: (.a :: .c :: .a :: .b :: .b :: rest)))
        (.running ([.a] ++ []) .q2 (.a :: .c :: .a :: .b :: .b :: rest)) :=
      .read (by simp) (by simp [exExp3Auto]) (by simp [exExp3Auto])
    have h3 : exExp3Auto.Step (.running [.a] .q2 ([] ++ .a :: (.c :: .a :: .b :: .b :: rest)))
        (.running ([.a] ++ []) .q3 (.c :: .a :: .b :: .b :: rest)) :=
      .read (by simp) (by simp [exExp3Auto]) (by simp [exExp3Auto])
    have h4 : exExp3Auto.Step (.running [.a] .q3 ([] ++ .c :: (.a :: .b :: .b :: rest)))
        (.running ([.a] ++ []) .q4 (.a :: .b :: .b :: rest)) :=
      .read (by simp) (by simp [exExp3Auto]) (by simp [exExp3Auto])
    have h5 : exExp3Auto.Step (.running [.a] .q4 ([] ++ .a :: (.b :: .b :: rest)))
        (.running ([.a] ++ []) .q5 (.b :: .b :: rest)) :=
      .read (by simp) (by simp [exExp3Auto]) (by simp [exExp3Auto])
    have h6 : exExp3Auto.Step (.running [.a] .q5 ([] ++ .b :: (.b :: rest)))
        (.running ([.a] ++ []) .q6 (.b :: rest)) :=
      .read (by simp) (by simp [exExp3Auto]) (by simp [exExp3Auto])
    have h7 : exExp3Auto.Step (.running [.a] .q6 ([] ++ .b :: rest))
        (.running ([.a] ++ []) .q1 rest) :=
      .read (by simp) (by simp [exExp3Auto]) (by simp [exExp3Auto])
    simp only [List.nil_append, List.append_nil] at h2 h3 h4 h5 h6 h7
    have hstep6 : exExp3Auto.Steps
        (.running [.a] .q1 ((List.replicate (n + 1) [ABC.c, .a, .c, .a, .b, .b]).flatten ++ [.c]))
        (.running [.a] .q1 rest) := by
      simp only [List.replicate_succ, List.flatten_cons, List.cons_append, List.nil_append]
      exact .head h2 (.head h3 (.head h4 (.head h5 (.head h6 (.head h7 .refl)))))
    exact hstep6.trans ih

/-- Example 13 (`ExExp3`, `main.tex:776`):
`π(L(A_{ex3})) = { (2n + 1, 2n + 1, 2n + 1) | n ≥ 0 }`. -/
theorem exExp3_parikh_eq :
    parikhABC '' exExp3Auto.language = { p | ∃ n : ℕ, p = (2 * n + 1, 2 * n + 1, 2 * n + 1) } := by
  ext p
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact exExp3_parikh_subset hw
  · rintro ⟨n, rfl⟩
    refine ⟨cacabbWord n, exExp3_cacabb_mem n, ?_⟩
    have hcnt : ∀ ch : ABC,
        ((List.replicate n [ABC.c, .a, .c, .a, .b, .b]).flatten).count ch = 2 * n := by
      intro ch
      induction n with
      | zero => simp
      | succ n ih =>
        simp only [List.replicate_succ, List.flatten_cons, List.count_append, ih]
        cases ch <;> simp <;> omega
    simp only [parikhABC, cacabbWord, List.count_append, hcnt]
    simp only [List.count_cons, List.count_nil, beq_self_eq_true, reduceCtorEq, beq_iff_eq,
      ↓reduceIte, Prod.mk.injEq]
    omega

/-- Helper: `A_{ex3}` rejects `(abc)^0`, `(abc)^{3n+1}` for `n ≥ 1`, and `(abc)^{3n+2}`. -/
private theorem exExp3_not_accept_3n_add_1 {n : ℕ} (hn : 1 ≤ n) :
    abcPow (3 * n + 1) ∉ exExp3Auto.language := by
  rw [mem_language_iff, accepts_iff]
  rintro ⟨q, hq, hacc⟩
  simp only [exExp3Auto, Set.mem_singleton_iff] at hq
  subst hq
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hmul : 3 * (k + 1) + 1 = 3 + 3 * k + 1 := by omega
  rw [hmul, abcPow_add, abcPow_add] at hacc
  have h1 := exExp3_q0_three [] (abcPow (3 * k) ++ abcPow 1)
  have h2 := exExp3_q6_three_iter k [] (abcPow 1)
  simp only [List.nil_append] at h1 h2
  have h3 : exExp3Auto.Step
      (.running (abcPow k ++ [.a, .b]) .q6 ([.c, .a] ++ .b :: [.c]))
      (.running ((abcPow k ++ [.a, .b]) ++ [.c, .a]) .q1 [.c]) :=
    .read (by simp [exExp3Auto]) (by simp [exExp3Auto]) (by simp [exExp3Auto])
  have h4 : exExp3Auto.Step
      (.running (abcPow (k + 1) ++ [.a]) .q1 ([] ++ .c :: []))
      (.running ((abcPow (k + 1) ++ [.a]) ++ []) .q2 []) :=
    .read (by simp) (by simp [exExp3Auto]) (by simp [exExp3Auto])
  have h5 : exExp3Auto.Step
      (.running (abcPow (k + 1) ++ [.a]) .q2 [])
      (.running [] .q7 ((abcPow (k + 1) ++ [.a]) ++ [])) :=
    .restart (by simp) rfl rfl
  have h6 : exExp3Auto.Step
      (.running [] .q7 ([] ++ .a :: (.b :: .c :: (abcPow k ++ [.a]))))
      (.running ([] ++ []) .q8 (.b :: .c :: (abcPow k ++ [.a]))) :=
    .read (by simp) (by simp [exExp3Auto]) (by simp [exExp3Auto])
  have h7 : exExp3Auto.Step
      (.running [] .q8 ([] ++ .b :: (.c :: (abcPow k ++ [.a])))) .reject :=
    .rejectLetter (by simp) (by simp [exExp3Auto]) rfl
  have hmerge : (abcPow k ++ [.a, .b]) ++ [.c, .a] = abcPow (k + 1) ++ [.a] := by
    rw [abcPow_add]; simp [abcPow, List.append_assoc]
  have hmerge2 : abcPow (k + 1) ++ [.a] = .a :: .b :: .c :: (abcPow k ++ [.a]) := by
    simp [abcPow]
  simp only [List.nil_append, List.append_nil, List.append_assoc] at h3 h4 h5 h6 h7
  have hrej :
      exExp3Auto.Steps (.running [] .q0 (abcPow 3 ++ abcPow (3 * k) ++ abcPow 1)) .reject := by
    have h12 : exExp3Auto.Steps (.running [] .q0 (abcPow 3 ++ abcPow (3 * k) ++ abcPow 1))
        (.running (abcPow k ++ [.a, .b]) .q6 (.c :: abcPow 1)) := by
      rw [List.append_assoc]
      exact h1.trans h2
    have h3' : exExp3Auto.Step (.running (abcPow k ++ [.a, .b]) .q6 (.c :: abcPow 1))
        (.running (abcPow (k + 1) ++ [.a]) .q1 [.c]) := by
      rw [← hmerge]; simpa [abcPow, List.append_assoc] using h3
    have h6' : exExp3Auto.Step (.running [] .q7 (abcPow (k + 1) ++ [.a]))
        (.running [] .q8 (.b :: .c :: (abcPow k ++ [.a]))) := by
      rw [hmerge2]; exact h6
    exact h12.trans (.head h3' (.head h4 (.head h5 (.head h6' (.head h7 .refl)))))
  have hcontra := hrej.det_to_halting exExp3Auto_isDet hacc (fun _ => not_step_accept)
  cases hcontra using Relation.ReflTransGen.head_induction_on with
  | head hbad _ => exact not_step_reject hbad

private theorem exExp3_not_accept_3n_add_2 (n : ℕ) :
    abcPow (3 * n + 2) ∉ exExp3Auto.language := by
  rw [mem_language_iff, accepts_iff]
  rintro ⟨q, hq, hacc⟩
  simp only [exExp3Auto, Set.mem_singleton_iff] at hq
  subst hq
  have htail_rej : ∀ x : List ABC,
      exExp3Auto.Steps (.running x .q1 (.c :: abcPow 1)) .reject := by
    intro x
    have s1 : exExp3Auto.Step (.running x .q1 ([] ++ .c :: abcPow 1))
        (.running (x ++ []) .q2 (abcPow 1)) :=
      .read (by simp) (by simp [exExp3Auto]) (by simp [exExp3Auto])
    have s2 : exExp3Auto.Step (.running x .q2 ([] ++ .a :: [.b, .c]))
        (.running (x ++ []) .q3 [.b, .c]) :=
      .read (by simp) (by simp [exExp3Auto]) (by simp [exExp3Auto])
    have s3 : exExp3Auto.Step (.running x .q3 ([.b] ++ .c :: []))
        (.running (x ++ [.b]) .q4 []) :=
      .read (by simp [exExp3Auto]) (by simp [exExp3Auto]) (by simp [exExp3Auto])
    have s4 : exExp3Auto.Step (.running (x ++ [.b]) .q4 []) .reject :=
      .rejectEnd (by simp) rfl
    simp only [List.nil_append, List.append_nil] at s1 s2 s3
    exact .head s1 (.head (by simpa [abcPow] using s2) (.head s3 (.head s4 .refl)))
  have hrej : exExp3Auto.Steps (.running [] .q0 (abcPow (3 * n + 2))) .reject := by
    cases n with
    | zero =>
      have s0 : exExp3Auto.Step (.running [] .q0 ([.a] ++ .b :: (.c :: abcPow 1)))
          (.running ([] ++ [.a]) .q1 (.c :: abcPow 1)) :=
        .read (by simp [exExp3Auto]) (by simp [exExp3Auto]) (by simp [exExp3Auto])
      simp only [List.nil_append] at s0
      exact .head (by simpa [abcPow] using s0) (htail_rej [.a])
    | succ k =>
      have hmul : 3 * (k + 1) + 2 = 3 + 3 * k + 2 := by omega
      rw [hmul, abcPow_add, abcPow_add]
      have h1 := exExp3_q0_three [] (abcPow (3 * k) ++ abcPow 2)
      have h2 := exExp3_q6_three_iter k [] (abcPow 2)
      simp only [List.nil_append] at h1 h2
      have h3 : exExp3Auto.Step
          (.running (abcPow k ++ [.a, .b]) .q6 ([.c, .a] ++ .b :: (.c :: abcPow 1)))
          (.running ((abcPow k ++ [.a, .b]) ++ [.c, .a]) .q1 (.c :: abcPow 1)) :=
        .read (by simp [exExp3Auto]) (by simp [exExp3Auto]) (by simp [exExp3Auto])
      have h12 : exExp3Auto.Steps (.running [] .q0 (abcPow 3 ++ abcPow (3 * k) ++ abcPow 2))
          (.running (abcPow k ++ [.a, .b]) .q6 (.c :: abcPow 2)) := by
        rw [List.append_assoc]; exact h1.trans h2
      exact h12.trans (.head (by simpa [abcPow, List.append_assoc] using h3) (htail_rej _))
  have hcontra := hrej.det_to_halting exExp3Auto_isDet hacc (fun _ => not_step_accept)
  cases hcontra using Relation.ReflTransGen.head_induction_on with
  | head hbad _ => exact not_step_reject hbad

/-- **Claim inside Example 13 (`ExExp3`, `main.tex:784`)**:
`L(A_{ex3}) ∩ (abc)* = L_{exp3} = { (abc)^{3^n} | n ≥ 0 }`. -/
theorem exExp3_claim : exExp3Auto.language ⊓ abcStar = langExp3 := by
  ext w
  constructor
  · rintro ⟨hw, m, rfl⟩
    suffices ∀ m, abcPow m ∈ exExp3Auto.language → ∃ n, m = 3 ^ n by
      obtain ⟨n, rfl⟩ := this m hw
      exact ⟨n, rfl⟩
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      rcases m with _ | m
      · exfalso
        obtain ⟨n, hn⟩ := exExp3_parikh_subset hm
        simp [parikhABC, abcPow] at hn
      · have hmod := Nat.div_add_mod (m + 1) 3
        have hrem : (m + 1) % 3 = 0 ∨ (m + 1) % 3 = 1 ∨ (m + 1) % 3 = 2 := by omega
        rcases hrem with h0 | h1 | h2
        · let q := (m + 1) / 3
          have hm_eq : m + 1 = 3 * q := by omega
          have hq_pos : 1 ≤ q := by omega
          have hq_lt : q < m + 1 := by omega
          have hq_mem : abcPow q ∈ exExp3Auto.language := by
            rw [mem_language_iff, accepts_iff] at hm ⊢
            obtain ⟨s, hs, hacc⟩ := hm
            simp only [exExp3Auto, Set.mem_singleton_iff] at hs; subst hs
            rw [hm_eq] at hacc
            exact ⟨.q0, rfl, (exExp3_cycle_3n hq_pos).det_to_halting
              exExp3Auto_isDet hacc (fun _ => not_step_accept)⟩
          obtain ⟨n, hn⟩ := ih q hq_lt hq_mem
          exact ⟨n + 1, by rw [hm_eq, hn]; ring⟩
        · let q := (m + 1) / 3
          have hm_eq : m + 1 = 3 * q + 1 := by omega
          rcases Nat.eq_zero_or_pos q with hq0 | hqpos
          · exact ⟨0, by omega⟩
          · rw [hm_eq] at hm
            exact False.elim (exExp3_not_accept_3n_add_1 hqpos hm)
        · let q := (m + 1) / 3
          have hm_eq : m + 1 = 3 * q + 2 := by omega
          rw [hm_eq] at hm
          exact False.elim (exExp3_not_accept_3n_add_2 q hm)
  · intro hw
    refine ⟨exExp3_langExp3_subset hw, ?_⟩
    rcases hw with ⟨n, rfl⟩
    exact ⟨3 ^ n, rfl⟩

/-! ## Example 20 (`ExEmptiness`, `main.tex:1178-1218`) -/

/-- Six-state set `{q₀, …, q₅}` for Example 20 (`ExEmptiness`). -/
inductive ExEmptinessState where
  /-- State `q₀`. -/ | q0
  /-- State `q₁`. -/ | q1
  /-- State `q₂`. -/ | q2
  /-- State `q₃`. -/ | q3
  /-- State `q₄`. -/ | q4
  /-- State `q₅`. -/ | q5
  deriving DecidableEq

/-- `Finite` instance for `ExEmptinessState`. -/
instance : Finite ExEmptinessState :=
  Finite.of_equiv (Fin 6)
    { toFun := fun | 0 => .q0 | 1 => .q1 | 2 => .q2 | 3 => .q3 | 4 => .q4 | 5 => .q5
      invFun := fun | .q0 => 0 | .q1 => 1 | .q2 => 2 | .q3 => 3 | .q4 => 4 | .q5 => 5
      left_inv := fun i => by
        match i with
        | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
        | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl
      right_inv := fun s => by cases s <;> rfl }

/-- The 6-state `nrDFAwtl` of Example 20 (`ExEmptiness`, `main.tex:1178-1190`). -/
def exEmptinessAuto : NrNFAwtl ExEmptinessState ABC where
  tau
    | .q0 => {.b}
    | .q1 => {.c}
    | .q2 => {.c}
    | .q3 => ∅
    | .q4 => {.a}
    | .q5 => ∅
  init := {.q0}
  delta
    | .q0, .a => {.q1}
    | .q2, .b => {.q3}
    | .q4, .c => {.q5}
    | _, _ => ∅
  deltaEnd
    | .q1 => .cont {.q2}
    | .q3 => .cont {.q4}
    | .q5 => .accept
    | _ => .cont ∅
  translucent_delta s ch hc := by
    cases s <;> cases ch <;> simp_all

/-- Example 20 (`ExEmptiness`): `exEmptinessAuto` is deterministic (`nrDFAwtl`). -/
theorem exEmptinessAuto_isDet : exEmptinessAuto.IsDet := by
  rw [NrNFAwtl.isDet_iff]
  refine ⟨⟨.q0, rfl, fun _ h => h⟩, ?_, ?_⟩
  · intro s ch x hx y hy
    cases s <;> cases ch <;> simp_all [exEmptinessAuto]
  · intro s S hEnd x hx y hy
    cases s <;> simp only [exEmptinessAuto, EndAction.cont.injEq] at hEnd
    all_goals try (cases hEnd; done)
    all_goals (subst hEnd; simp_all)

/-- Example 20 (`ExEmptiness`, `main.tex:1206-1210`): the three individually realizable
cycles / accepting sweep connecting `q₀ → q₂ → q₄ → Accept`. -/
theorem exEmptinessAuto_three_patterns (i j k : ℕ) :
    exEmptinessAuto.Cycle .q0 (List.replicate i .b ++ .a :: List.replicate j .c)
      .q2 (List.replicate i .b ++ List.replicate j .c) ∧
    exEmptinessAuto.Cycle .q2 (List.replicate k .c ++ [.b]) .q4 (List.replicate k .c) ∧
    (exEmptinessAuto.Sweep .q4 (List.replicate i .a ++ [.c]) .q5 (List.replicate i .a) ∧
      exEmptinessAuto.deltaEnd .q5 = .accept) := by
  rw [cycle_iff, cycle_iff]
  refine ⟨⟨.q1, {.q2}, ?_, rfl, rfl⟩, ⟨.q3, {.q4}, ?_, rfl, rfl⟩, ⟨?_, rfl⟩⟩
  · rw [sweep_iff]
    refine ⟨List.replicate i .b, List.replicate j .c, ?_, ?_, rfl⟩
    · have h1 : exEmptinessAuto.LetterStep
          ([], .q0, List.replicate i .b ++ .a :: List.replicate j .c)
          ([] ++ List.replicate i .b, .q1, List.replicate j .c) :=
        .read (by simp [exEmptinessAuto]) (by simp [exEmptinessAuto]) (by simp [exEmptinessAuto])
      exact .head (by simpa using h1) .refl
    · intro ch hch
      simp only [List.mem_replicate] at hch
      rw [hch.2]; rfl
  · rw [sweep_iff]
    refine ⟨List.replicate k .c, [], ?_, by simp, by simp⟩
    have h1 : exEmptinessAuto.LetterStep
        ([], .q2, List.replicate k .c ++ .b :: [])
        ([] ++ List.replicate k .c, .q3, []) :=
      .read (by simp [exEmptinessAuto]) (by simp [exEmptinessAuto]) (by simp [exEmptinessAuto])
    exact .head (by simpa using h1) .refl
  · rw [sweep_iff]
    refine ⟨List.replicate i .a, [], ?_, by simp, by simp⟩
    have h1 : exEmptinessAuto.LetterStep
        ([], .q4, List.replicate i .a ++ .c :: [])
        ([] ++ List.replicate i .a, .q5, []) :=
      .read (by simp [exEmptinessAuto]) (by simp [exEmptinessAuto]) (by simp [exEmptinessAuto])
    exact .head (by simpa using h1) .refl

/-- Example 20 (`ExEmptiness`, `main.tex:1216`): `L(exEmptinessAuto) = ∅`. -/
theorem exEmptinessAuto_language : exEmptinessAuto.language = 0 := by
  ext w
  change w ∈ exEmptinessAuto.language ↔ False
  simp only [mem_language_iff, accepts_iff, iff_false]
  rintro ⟨q, hq, hsteps⟩
  simp only [exEmptinessAuto, Set.mem_singleton_iff] at hq
  subst hq
  -- Step 1 (`q₀ → q₁`): must read `a` after `b*`.
  cases hsteps using Relation.ReflTransGen.head_induction_on with
  | head hstep₁ hrest₁ =>
    cases hstep₁ with
    | rejectLetter _ _ _ =>
      cases hrest₁ using Relation.ReflTransGen.head_induction_on with
      | head hbad _ => exact not_step_reject hbad
    | restart _ hEnd hq₁ =>
      simp only [exEmptinessAuto, EndAction.cont.injEq] at hEnd; subst hEnd; exact hq₁.elim
    | acceptEnd _ hEnd => simp [exEmptinessAuto] at hEnd
    | rejectEnd _ _ =>
      cases hrest₁ using Relation.ReflTransGen.head_induction_on with
      | head hbad _ => exact not_step_reject hbad
    | @read _ q₁ _ u₁ v₁ ch₁ hu₁ ha₁ hq₁ =>
      cases ch₁ with
      | b => exact ha₁ rfl
      | c => simp [exEmptinessAuto] at hq₁
      | a =>
        simp only [exEmptinessAuto, Set.mem_singleton_iff] at hq₁; subst hq₁
        -- Step 2 (`q₁ → q₂`): `q₁` has `δ(q₁, _) = ∅`, so must restart with `v₁ ∈ c*`.
        cases hrest₁ using Relation.ReflTransGen.head_induction_on with
        | head hstep₂ hrest₂ =>
          cases hstep₂ with
          | read _ _ hq₂ => cases ‹ABC› <;> simp [exEmptinessAuto] at hq₂
          | rejectLetter _ _ _ =>
            cases hrest₂ using Relation.ReflTransGen.head_induction_on with
            | head hbad _ => exact not_step_reject hbad
          | acceptEnd _ hEnd => simp [exEmptinessAuto] at hEnd
          | rejectEnd _ hEnd => simp [exEmptinessAuto] at hEnd
          | @restart _ q₂ _ _ S₂ hv₁ hEnd₂ hq₂ =>
            simp only [exEmptinessAuto, EndAction.cont.injEq] at hEnd₂; subst hEnd₂
            simp only [Set.mem_singleton_iff] at hq₂; subst hq₂
            -- Tape is now `u₁ ++ v₁` with `u₁ ∈ b*`, `v₁ ∈ c*`.
            -- Step 3 (`q₂ → q₃`): `q₂` has `τ(q₂) = {c}` and `δ(q₂, b) = {q₃}`.
            cases hrest₂ using Relation.ReflTransGen.head_induction_on with
            | head hstep₃ hrest₃ =>
              rcases hstep₃.cases_running with
                ⟨q₃, u₃, v₃, ch₃, hEq₃, hu₃, ha₃, hq₃, rfl⟩ |
                ⟨_, _, _, _, _, _, _, rfl⟩ |
                ⟨_, S₃, _, hEnd, hq₃, rfl⟩ |
                ⟨_, hEnd, _⟩ | ⟨_, _, rfl⟩
              · cases ch₃ with
                | c => exact ha₃ rfl
                | a => simp [exEmptinessAuto] at hq₃
                | b =>
                  simp only [exEmptinessAuto, Set.mem_singleton_iff] at hq₃; subst hq₃
                  -- Step 4 (`q₃ → q₄`): `τ(q₃) = ∅`, `δ(q₃, _) = ∅`, so `v₃ = []` and restart!
                  cases hrest₃ using Relation.ReflTransGen.head_induction_on with
                  | head hstep₄ hrest₄ =>
                    rcases hstep₄.cases_running with
                      ⟨_, _, _, ch₄, _, _, _, hq₄, rfl⟩ |
                      ⟨_, _, _, _, _, _, _, rfl⟩ |
                      ⟨q₄, S₄, hv₃, hEnd₄, hq₄, rfl⟩ |
                      ⟨_, hEnd, _⟩ | ⟨_, hEnd, rfl⟩
                    · cases ch₄ <;> simp [exEmptinessAuto] at hq₄
                    · cases hrest₄ using Relation.ReflTransGen.head_induction_on with
                      | head hbad _ => exact not_step_reject hbad
                    · simp only [exEmptinessAuto, EndAction.cont.injEq] at hEnd₄; subst hEnd₄
                      simp only [Set.mem_singleton_iff] at hq₄; subst hq₄
                      have hv₃_nil : v₃ = [] := by
                        cases v₃ with
                        | nil => rfl
                        | cons x _ => exact False.elim (hv₃ x List.mem_cons_self)
                      subst hv₃_nil
                      -- From `u₁ ++ v₁ = u₃ ++ [b]` with `u₃ ∈ c*`, `u₁ ∈ b*`, `v₁ ∈ c*`,
                      -- `u₃` must be `[]`!
                      have hu₃_nil : u₃ = [] := by
                        cases u₃ with
                        | nil => rfl
                        | cons x xs =>
                          have hx : x = .c := hu₃ x List.mem_cons_self
                          subst hx
                          have hu₁_nil : u₁ = [] := by
                            cases u₁ with
                            | nil => rfl
                            | cons y _ =>
                              have hy : y = .b := hu₁ y List.mem_cons_self
                              subst hy
                              simp only [List.nil_append, List.cons_append, List.cons.injEq] at hEq₃
                              cases hEq₃.1
                          subst hu₁_nil
                          have hb_in_v₁ : ABC.b ∈ v₁ := by
                            have : ABC.b ∈ (ABC.c :: xs) ++ [ABC.b] := by simp
                            rw [← hEq₃] at this
                            simpa using this
                          have : ABC.b = ABC.c := hv₁ .b hb_in_v₁
                          cases this
                      subst hu₃_nil
                      -- Now tape is `[]` in state `q₄`, where `δ(q₄, ◁) = ∅`!
                      simp only [List.nil_append] at hrest₄
                      cases hrest₄ using Relation.ReflTransGen.head_induction_on with
                      | head hstep₅ hrest₅ =>
                        rcases hstep₅.cases_running with
                          ⟨_, u₅, _, _, hEq, _, _, _, rfl⟩ |
                          ⟨u₅, _, _, hEq, _, _, _, rfl⟩ |
                          ⟨_, _, _, hEnd, hq₅, rfl⟩ |
                          ⟨_, hEnd, _⟩ | ⟨_, _, rfl⟩
                        · cases u₅ <;> simp at hEq
                        · cases u₅ <;> simp at hEq
                        · simp only [exEmptinessAuto, EndAction.cont.injEq] at hEnd
                          subst hEnd; exact hq₅.elim
                        · simp [exEmptinessAuto] at hEnd
                        · cases hrest₅ using Relation.ReflTransGen.head_induction_on with
                          | head hbad _ => exact not_step_reject hbad
                    · simp [exEmptinessAuto] at hEnd
                    · simp [exEmptinessAuto] at hEnd
              · cases hrest₃ using Relation.ReflTransGen.head_induction_on with
                | head hbad _ => exact not_step_reject hbad
              · simp only [exEmptinessAuto, EndAction.cont.injEq] at hEnd; subst hEnd
                exact hq₃.elim
              · simp [exEmptinessAuto] at hEnd
              · cases hrest₃ using Relation.ReflTransGen.head_induction_on with
                | head hbad _ => exact not_step_reject hbad

end Papers.arxiv_2208_14729
