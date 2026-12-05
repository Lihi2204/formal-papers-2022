module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clemens Heuberger, Sarah J. Selkirk,
   Stephan Wagner, "Enumeration of Generalized Dyck Paths Based on the Height of Down-Steps
   Modulo $k$", arXiv:2204.14023 (v1), https://arxiv.org/abs/2204.14023, DOI:
   https://doi.org/10.37236/11218. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_14023.DyckStats
public import Papers.arxiv_2204_14023.GridModel
public import Papers.arxiv_2204_14023.StepExpansion

import Mathlib.Data.Fintype.BigOperators

/-!
# Parity Automaton, Odd Down-Step Decomposition, and Rightmost Return Surgery

This module develops the prefix displacement calculus, running up-step parity automaton, unique
computable Case A / Case B decomposition for $2_0$-Dyck paths having two odd-height down-steps, and
rightmost-$x$-axis-return prefix surgery supporting the Section 3.2 bijection of
`arXiv:2204.14023v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2204_14023.disp2`, `Papers.arxiv_2204_14023.IsTwoZeroPrefix`,
  `Papers.arxiv_2204_14023.isTwoZeroPrefix_iff_append`: net $2_0$-Dyck displacement
  `count .U - 2 * count .D` and compositional nonnegativity of all prefixes.
- `Papers.arxiv_2204_14023.oddDownCountAux`,
  `Papers.arxiv_2204_14023.downStepCountMod_zero_eq_oddDownCountAux`,
  `Papers.arxiv_2204_14023.downStepCountMod_eq_two_sub_two_iff`,
  `Papers.arxiv_2204_14023.oddDownCountAux_eq_two_iff`: running up-step parity counter and exact
  structural characterization of step lists with two odd down-steps.
- `Papers.arxiv_2204_14023.OddTwoDecomp`, `Papers.arxiv_2204_14023.parseOddTwo`,
  `Papers.arxiv_2204_14023.parseOddTwo_caseA`, `Papers.arxiv_2204_14023.parseOddTwo_caseB`,
  `Papers.arxiv_2204_14023.parseOddTwo_spec`: computable Case A (`[.U, .D, .U] ... [.U, .D, .U]`)
  and Case B (`[.U, .D, .D, .U]`) parser for $2_0$-Dyck paths with `downStepCountMod = ![2, n - 2]`.
- `Papers.arxiv_2204_14023.lastReturn`, `Papers.arxiv_2204_14023.surgery_lastReturn`,
  `Papers.arxiv_2204_14023.dyckHeight_succ_eq_zero_iff_getElem_eq_D`: rightmost return to $y = 0$
  on reduced prefixes, removal of the `.U` step immediately following that return, and return-step
  characterization on classical `DyckWord`s.

## Source correspondence

- `modk.tex` (lines 934–983, , Case A and Case B
  positioning of the two odd down-steps and rightmost return to the $x$-axis): `disp2`,
  `IsTwoZeroPrefix`, `oddDownCountAux`, `OddTwoDecomp`, `parseOddTwo`, `parseOddTwo_spec`,
  `lastReturn`, `surgery_lastReturn`, `dyckHeight_succ_eq_zero_iff_getElem_eq_D`.

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2204_14023

/-! ### 1. Net $2_0$-Dyck displacement and compositional prefix bounds -/

/-- Net vertical displacement `(l.count .U : ℤ) - 2 * (l.count .D : ℤ)` of a step list `l` in a
$2_0$-Dyck path. -/
def disp2 (l : List DyckStep) : ℤ :=
  (l.count .U : ℤ) - 2 * (l.count .D : ℤ)

/-- Definitional unfolding of `disp2`. -/
theorem disp2_def (l : List DyckStep) :
    disp2 l = (l.count .U : ℤ) - 2 * (l.count .D : ℤ) := by rfl

/-- The empty step list has net $2_0$-Dyck displacement `0`. -/
@[simp, grind =]
theorem disp2_nil : disp2 [] = 0 := by rfl

/-- Prepending `.U` increases `disp2` by `1`. -/
@[simp, grind =]
theorem disp2_cons_U (l : List DyckStep) : disp2 (.U :: l) = disp2 l + 1 := by
  simp [disp2]
  ring

/-- Prepending `.D` decreases `disp2` by `2`. -/
@[simp, grind =]
theorem disp2_cons_D (l : List DyckStep) : disp2 (.D :: l) = disp2 l - 2 := by
  simp [disp2]
  ring

/-- `disp2` is additive under list concatenation. -/
@[simp, grind =]
theorem disp2_append (l₁ l₂ : List DyckStep) :
    disp2 (l₁ ++ l₂) = disp2 l₁ + disp2 l₂ := by
  simp only [disp2, List.count_append, Nat.cast_add]
  ring

/-- Under two-for-one up-step expansion `expandSteps`, `disp2` is twice the classical `1_0`-Dyck
displacement `count .U - count .D`. -/
theorem disp2_expandSteps (l : List DyckStep) :
    disp2 (expandSteps l) = 2 * ((l.count .U : ℤ) - (l.count .D : ℤ)) := by
  simp only [disp2, count_U_expandSteps, count_D_expandSteps, Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- Every `IsEvenUpList` step list has even net $2_0$-Dyck displacement. -/
theorem two_dvd_disp2_of_evenUp {l : List DyckStep} (hl : IsEvenUpList l) :
    2 ∣ disp2 l := by
  have hU := two_mul_count_U_reduceEvenSteps hl
  refine ⟨((reduceEvenSteps l).count .U : ℤ) - (l.count .D : ℤ), ?_⟩
  simp only [disp2, ← hU, Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- Predicate asserting that every prefix of `l` stays weakly above $y = 0$ under $2_0$-Dyck step
displacements (`0 ≤ disp2 (l.take k)` for all `k`). -/
def IsTwoZeroPrefix (l : List DyckStep) : Prop :=
  ∀ k, 0 ≤ disp2 (l.take k)

/-- Definitional unfolding of `IsTwoZeroPrefix`. -/
theorem isTwoZeroPrefix_def (l : List DyckStep) :
    IsTwoZeroPrefix l ↔ ∀ k, 0 ≤ disp2 (l.take k) := by rfl

/-- Equivalence unfolding `IsTwoZeroPrefix l` to prefix nonnegativity of `disp2`. -/
theorem isTwoZeroPrefix_iff {l : List DyckStep} :
    IsTwoZeroPrefix l ↔ ∀ k, 0 ≤ disp2 (l.take k) := by rfl

/-- The empty step list satisfies `IsTwoZeroPrefix`. -/
@[simp]
theorem isTwoZeroPrefix_nil : IsTwoZeroPrefix [] := fun _ ↦ by simp

/-- Compositional characterization of `IsTwoZeroPrefix` on a concatenation `l₁ ++ l₂`. -/
theorem isTwoZeroPrefix_iff_append {l₁ l₂ : List DyckStep} :
    IsTwoZeroPrefix (l₁ ++ l₂) ↔
      IsTwoZeroPrefix l₁ ∧ ∀ k, 0 ≤ disp2 l₁ + disp2 (l₂.take k) := by
  constructor
  · intro h
    refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
    · by_cases hk : k ≤ l₁.length
      · have htake : (l₁ ++ l₂).take k = l₁.take k := List.take_append_of_le_length hk
        simpa [IsTwoZeroPrefix, htake] using h k
      · have htake1 : l₁.take k = l₁ := List.take_of_length_le (by omega)
        have htake2 : (l₁ ++ l₂).take l₁.length = l₁ := List.take_left
        have hlen := h l₁.length
        rwa [htake2, ← htake1] at hlen
    · have htake : (l₁ ++ l₂).take (l₁.length + k) = l₁ ++ l₂.take k := by
        rw [List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left]
      have hk := h (l₁.length + k)
      rwa [htake, disp2_append] at hk
  · rintro ⟨h₁, h₂⟩ m
    by_cases hm : m ≤ l₁.length
    · rw [List.take_append_of_le_length hm]
      exact h₁ m
    · rw [List.take_append, List.take_of_length_le (by omega), disp2_append]
      exact h₂ (m - l₁.length)

/-- Every $2_0$-Dyck path `p : GenDyckPath 2 0 n` satisfies `IsTwoZeroPrefix p.steps`. -/
theorem isTwoZeroPrefix_of_genDyckPath {n : ℕ} (p : GenDyckPath 2 0 n) :
    IsTwoZeroPrefix p.steps := by
  intro k
  have h := p.neg_t_le_height k
  rw [p.height_eq_count_up_sub] at h
  simpa [disp2] using h

/-- `IsTwoZeroPrefix l` supplies the `GenDyckPath 2 0 n` prefix height obligation `height_ge`. -/
theorem height_ge_of_isTwoZeroPrefix {l : List DyckStep} (hl : IsTwoZeroPrefix l) :
    ∀ m ≤ l.length, -(0 : ℤ) ≤ ((l.take m).map (GenDyckPath.stepDisplacement 2)).sum := by
  intro m _
  rw [GenDyckPath.sum_map_stepDisplacement]
  simpa [disp2] using hl m

/-- `IsTwoZeroPrefix l` implies `2 * (l.take k).count .D ≤ (l.take k).count .U` for all prefixes. -/
theorem count_D_le_of_isTwoZeroPrefix {l : List DyckStep} (hl : IsTwoZeroPrefix l) :
    ∀ k ≤ l.length, 2 * (l.take k).count .D ≤ (l.take k).count .U := by
  intro k _
  have h := hl k
  simp only [disp2] at h
  omega

/-- Expanding any classical `DyckWord` via `expandSteps` yields a valid $2_0$-Dyck prefix. -/
theorem isTwoZeroPrefix_expandSteps_word (w : DyckWord) :
    IsTwoZeroPrefix (expandSteps w.toList) := by
  intro k
  have h := two_mul_count_D_take_le_count_U_expandSteps w k
  simp only [disp2]
  omega

private lemma take_expandSteps_cases_local (p : List DyckStep) :
    ∀ k : ℕ, (∃ j, (expandSteps p).take k = expandSteps (p.take j)) ∨
      ∃ j, (expandSteps p).take k = expandSteps (p.take j) ++ [.U] := by
  induction p with
  | nil => exact fun _ ↦ Or.inl ⟨0, by simp⟩
  | cons s p ih =>
    cases s with
    | D =>
      intro k
      cases k with
      | zero => exact Or.inl ⟨0, by simp⟩
      | succ k' =>
        rcases ih k' with ⟨j, hj⟩ | ⟨j, hj⟩
        · exact Or.inl ⟨j + 1, by simp [hj]⟩
        · exact Or.inr ⟨j + 1, by simp [hj]⟩
    | U =>
      intro k
      match k with
      | 0 => exact Or.inl ⟨0, by simp⟩
      | 1 => exact Or.inr ⟨0, by simp⟩
      | k' + 2 =>
        rcases ih k' with ⟨j, hj⟩ | ⟨j, hj⟩
        · exact Or.inl ⟨j + 1, by simp [hj]⟩
        · exact Or.inr ⟨j + 1, by simp [hj]⟩

/-- If every prefix of `u` has at least as many `.U` steps as `.D` steps, then `expandSteps u`
satisfies `IsTwoZeroPrefix`. -/
theorem isTwoZeroPrefix_expandSteps_of_count_le {u : List DyckStep}
    (hu : ∀ j, (u.take j).count .D ≤ (u.take j).count .U) :
    IsTwoZeroPrefix (expandSteps u) := by
  intro k
  rcases take_expandSteps_cases_local u k with ⟨j, hj⟩ | ⟨j, hj⟩
  · rw [hj, disp2_expandSteps]
    have h := hu j
    omega
  · rw [hj, disp2_append, disp2_expandSteps]
    have h := hu j
    have hU : disp2 [.U] = 1 := by simp
    rw [hU]
    omega

/-! ### 2. Parity automaton and computable two-odd-down-step decomposition -/

/-- Two-state parity automaton counting `.D` steps preceded by an odd number of `.U` steps when
started in `.U`-parity state `b` (`false` = even, `true` = odd). -/
def oddDownCountAux : Bool → List DyckStep → ℕ
  | _, [] => 0
  | b, .U :: rest => oddDownCountAux (!b) rest
  | false, .D :: rest => oddDownCountAux false rest
  | true, .D :: rest => 1 + oddDownCountAux true rest

/-- Definitional unfolding of `oddDownCountAux`. -/
theorem oddDownCountAux_def (b : Bool) (l : List DyckStep) :
    oddDownCountAux b l = match b, l with
      | _, [] => 0
      | b, .U :: rest => oddDownCountAux (!b) rest
      | false, .D :: rest => oddDownCountAux false rest
      | true, .D :: rest => 1 + oddDownCountAux true rest := by
  rcases l with _ | ⟨_ | _, _⟩ <;> cases b <;> rfl

/-- `oddDownCountAux` on the empty list is `0`. -/
@[simp, grind =]
theorem oddDownCountAux_nil (b : Bool) : oddDownCountAux b [] = 0 := by rfl

/-- Reading `.U` flips the running parity state of `oddDownCountAux`. -/
@[simp, grind =]
theorem oddDownCountAux_cons_U (b : Bool) (rest : List DyckStep) :
    oddDownCountAux b (.U :: rest) = oddDownCountAux (!b) rest := by rfl

/-- Reading `.D` in even parity state `false` leaves `oddDownCountAux` unchanged. -/
@[simp, grind =]
theorem oddDownCountAux_false_cons_D (rest : List DyckStep) :
    oddDownCountAux false (.D :: rest) = oddDownCountAux false rest := by rfl

/-- Reading `.D` in odd parity state `true` increments `oddDownCountAux` by `1`. -/
@[simp, grind =]
theorem oddDownCountAux_true_cons_D (rest : List DyckStep) :
    oddDownCountAux true (.D :: rest) = 1 + oddDownCountAux true rest := by rfl

private lemma oddDownCountAux_evenUp_append {L : List DyckStep} (hL : IsEvenUpList L)
    (rest : List DyckStep) :
    oddDownCountAux false (L ++ rest) = oddDownCountAux false rest := by
  obtain ⟨l, rfl⟩ := isEvenUpList_iff_exists_expandSteps.mp hL
  induction l with
  | nil => simp
  | cons s l ih => cases s <;> simpa using ih

private lemma oddDownCountAux_eq_zero_iff_evenUp {l : List DyckStep}
    (heven : l.count .U % 2 = 0) :
    oddDownCountAux false l = 0 ↔ IsEvenUpList l := by
  match l with
  | [] => simp
  | [.U] => simp at heven
  | .U :: .D :: rest => simp
  | .D :: rest =>
    have hrest : rest.count .U % 2 = 0 := by simpa using heven
    simpa using oddDownCountAux_eq_zero_iff_evenUp hrest
  | .U :: .U :: rest =>
    have hrest : rest.count .U % 2 = 0 := by
      simp only [List.count_cons_self] at heven
      omega
    simpa using oddDownCountAux_eq_zero_iff_evenUp hrest

private lemma oddDownCountAux_true_eq_zero_iff {l : List DyckStep}
    (hodd : l.count .U % 2 = 1) :
    oddDownCountAux true l = 0 ↔ ∃ R, IsEvenUpList R ∧ l = .U :: R := by
  cases l with
  | nil => simp at hodd
  | cons s rest =>
    cases s with
    | D => simp
    | U =>
      have hrest : rest.count .U % 2 = 0 := by
        simp only [List.count_cons_self] at hodd
        omega
      simp [oddDownCountAux_eq_zero_iff_evenUp hrest]

private lemma oddDownCountAux_eq_one_iff {l : List DyckStep}
    (heven : l.count .U % 2 = 0) :
    oddDownCountAux false l = 1 ↔
      ∃ L R, IsEvenUpList L ∧ IsEvenUpList R ∧ l = L ++ [.U, .D, .U] ++ R := by
  constructor
  · intro h1
    match l with
    | [] => simp at h1
    | [.U] => simp at heven
    | .D :: rest =>
      have hrest : rest.count .U % 2 = 0 := by simpa using heven
      obtain ⟨L, R, hL, hR, rfl⟩ := (oddDownCountAux_eq_one_iff hrest).mp h1
      exact ⟨.D :: L, R, isEvenUpList_D_cons.mpr hL, hR, rfl⟩
    | .U :: .U :: rest =>
      have hrest : rest.count .U % 2 = 0 := by
        simp only [List.count_cons_self] at heven
        omega
      obtain ⟨L, R, hL, hR, rfl⟩ := (oddDownCountAux_eq_one_iff hrest).mp h1
      exact ⟨.U :: .U :: L, R, isEvenUpList_U_U_cons.mpr hL, hR, rfl⟩
    | .U :: .D :: tail =>
      have htail : tail.count .U % 2 = 1 := by
        simp only [List.count_cons_self,
          List.count_cons_of_ne (by decide : DyckStep.D ≠ DyckStep.U)] at heven
        omega
      have h0 : oddDownCountAux true tail = 0 := by
        change 1 + oddDownCountAux true tail = 1 at h1
        omega
      obtain ⟨R, hR, rfl⟩ := (oddDownCountAux_true_eq_zero_iff htail).mp h0
      exact ⟨[], R, isEvenUpList_nil, hR, rfl⟩
  · rintro ⟨L, R, hL, hR, rfl⟩
    rw [List.append_assoc, oddDownCountAux_evenUp_append hL]
    have hR_even : R.count .U % 2 = 0 := by
      have h2 := two_mul_count_U_reduceEvenSteps hR
      omega
    have hR0 : oddDownCountAux false R = 0 :=
      (oddDownCountAux_eq_zero_iff_evenUp hR_even).mpr hR
    simp [hR0]

private lemma oddDownCountAux_true_eq_one_iff {l : List DyckStep}
    (hodd : l.count .U % 2 = 1) :
    oddDownCountAux true l = 1 ↔
      (∃ R, IsEvenUpList R ∧ l = .D :: .U :: R) ∨
        ∃ L R, IsEvenUpList L ∧ IsEvenUpList R ∧ l = .U :: (L ++ [.U, .D, .U] ++ R) := by
  cases l with
  | nil => simp at hodd
  | cons s tail =>
    cases s with
    | D =>
      have htail : tail.count .U % 2 = 1 := by simpa using hodd
      simp [oddDownCountAux_true_eq_zero_iff htail]
    | U =>
      have htail : tail.count .U % 2 = 0 := by
        simp only [List.count_cons_self] at hodd
        omega
      simp [oddDownCountAux_eq_one_iff htail]

/-- Structural characterization of step lists with an even total number of `.U` steps and exactly
two odd down-steps: either Case A (`L₁ ++ [.U, .D, .U] ++ L₂ ++ [.U, .D, .U] ++ R`, odd down-steps
separated by at least two `.U` steps) or Case B (`P ++ [.U, .D, .D, .U] ++ R`, adjacent odd
down-steps), with all remaining blocks satisfying `IsEvenUpList`. -/
theorem oddDownCountAux_eq_two_iff {l : List DyckStep}
    (heven : l.count .U % 2 = 0) :
    oddDownCountAux false l = 2 ↔
      (∃ L₁ L₂ R, IsEvenUpList L₁ ∧ IsEvenUpList L₂ ∧ IsEvenUpList R ∧
          l = L₁ ++ [.U, .D, .U] ++ L₂ ++ [.U, .D, .U] ++ R) ∨
        ∃ P R, IsEvenUpList P ∧ IsEvenUpList R ∧ l = P ++ [.U, .D, .D, .U] ++ R := by
  constructor
  · intro h2
    match l with
    | [] => simp at h2
    | [.U] => simp at heven
    | .D :: rest =>
      have hrest : rest.count .U % 2 = 0 := by simpa using heven
      rcases (oddDownCountAux_eq_two_iff hrest).mp h2 with
        ⟨L₁, L₂, R, h₁, h₂, hR, rfl⟩ | ⟨P, R, hP, hR, rfl⟩
      · exact Or.inl ⟨.D :: L₁, L₂, R, isEvenUpList_D_cons.mpr h₁, h₂, hR, rfl⟩
      · exact Or.inr ⟨.D :: P, R, isEvenUpList_D_cons.mpr hP, hR, rfl⟩
    | .U :: .U :: rest =>
      have hrest : rest.count .U % 2 = 0 := by
        simp only [List.count_cons_self] at heven
        omega
      rcases (oddDownCountAux_eq_two_iff hrest).mp h2 with
        ⟨L₁, L₂, R, h₁, h₂, hR, rfl⟩ | ⟨P, R, hP, hR, rfl⟩
      · exact Or.inl ⟨.U :: .U :: L₁, L₂, R, isEvenUpList_U_U_cons.mpr h₁, h₂, hR, rfl⟩
      · exact Or.inr ⟨.U :: .U :: P, R, isEvenUpList_U_U_cons.mpr hP, hR, rfl⟩
    | .U :: .D :: tail =>
      have htail : tail.count .U % 2 = 1 := by
        simp only [List.count_cons_self,
          List.count_cons_of_ne (by decide : DyckStep.D ≠ DyckStep.U)] at heven
        omega
      have h1 : oddDownCountAux true tail = 1 := by
        change 1 + oddDownCountAux true tail = 2 at h2
        omega
      rcases (oddDownCountAux_true_eq_one_iff htail).mp h1 with
        ⟨R, hR, rfl⟩ | ⟨L₂, R, h₂, hR, rfl⟩
      · exact Or.inr ⟨[], R, isEvenUpList_nil, hR, rfl⟩
      · exact Or.inl ⟨[], L₂, R, isEvenUpList_nil, h₂, hR, rfl⟩
  · rintro (⟨L₁, L₂, R, h₁, h₂, hR, rfl⟩ | ⟨P, R, hP, hR, rfl⟩)
    · have hR_even : R.count .U % 2 = 0 := by
        have h := two_mul_count_U_reduceEvenSteps hR
        omega
      have hR0 : oddDownCountAux false R = 0 :=
        (oddDownCountAux_eq_zero_iff_evenUp hR_even).mpr hR
      calc oddDownCountAux false (L₁ ++ [.U, .D, .U] ++ L₂ ++ [.U, .D, .U] ++ R)
          = oddDownCountAux false (L₁ ++ ([.U, .D, .U] ++ (L₂ ++ ([.U, .D, .U] ++ R)))) := by
            simp [List.append_assoc]
        _ = 1 + oddDownCountAux false (L₂ ++ ([.U, .D, .U] ++ R)) := by
            rw [oddDownCountAux_evenUp_append h₁]
            rfl
        _ = 2 := by
            rw [oddDownCountAux_evenUp_append h₂]
            simp [hR0]
    · have hR_even : R.count .U % 2 = 0 := by
        have h := two_mul_count_U_reduceEvenSteps hR
        omega
      have hR0 : oddDownCountAux false R = 0 :=
        (oddDownCountAux_eq_zero_iff_evenUp hR_even).mpr hR
      rw [List.append_assoc, oddDownCountAux_evenUp_append hP]
      simp [hR0]

private lemma length_upCountsFrom_eq (c : ℕ) (l : List DyckStep) :
    (GenDyckPath.upCountsFrom c l).length = l.count .D := by
  induction l generalizing c with
  | nil => simp
  | cons s rest ih => cases s <;> simp [ih]

private lemma countP_odd_upCountsFrom (c : ℕ) (l : List DyckStep) :
    (GenDyckPath.upCountsFrom c l).countP (fun u ↦ u % 2 == 1) =
      oddDownCountAux (c % 2 == 1) l := by
  induction l generalizing c with
  | nil => simp
  | cons s rest ih =>
    cases s with
    | U =>
      simp only [GenDyckPath.upCountsFrom_cons_U, oddDownCountAux_cons_U, ih]
      congr 1
      rcases Nat.mod_two_eq_zero_or_one c with hc | hc <;>
        simp [hc, show (c + 1) % 2 = 1 - c % 2 by omega]
    | D =>
      simp only [GenDyckPath.upCountsFrom_cons_D, List.countP_cons, ih]
      cases h : (c % 2 == 1) <;> simp [Nat.add_comm]

private lemma card_fin_filter_mod_two_eq_countP :
    ∀ us : List ℕ,
      #{m : Fin us.length | (us[m.val] : ℤ) ≡ 1 [ZMOD 2]} =
        us.countP (fun u ↦ u % 2 == 1)
  | [] => by simp
  | u :: rest => by
    have hmod_iff (x : ℕ) : ((x : ℤ) ≡ 1 [ZMOD 2]) ↔ x % 2 = 1 := by
      rw [Int.ModEq]
      omega
    rw [← Fintype.card_subtype, List.countP_cons]
    by_cases hu : (u : ℤ) ≡ 1 [ZMOD 2]
    · have hu_mod : u % 2 = 1 := (hmod_iff u).mp hu
      let e : {m : Fin (rest.length + 1) // ((u :: rest)[m.val] : ℤ) ≡ 1 [ZMOD 2]} ≃
          Unit ⊕ {i : Fin rest.length // (rest[i.val] : ℤ) ≡ 1 [ZMOD 2]} :=
        { toFun := fun m ↦ Fin.cases (fun _ ↦ Sum.inl ()) (fun i hi ↦ Sum.inr ⟨i, hi⟩) m.1 m.2
          invFun := fun
            | Sum.inl () => ⟨0, hu⟩
            | Sum.inr i => ⟨i.1.succ, i.2⟩
          left_inv := fun m ↦ by
            rcases m with ⟨m, hm⟩
            refine Fin.cases (fun _ ↦ rfl) (fun _ _ ↦ rfl) m hm
          right_inv := fun
            | Sum.inl () => rfl
            | Sum.inr _ => rfl }
      have hcard :
          Fintype.card {m : Fin (u :: rest).length // ((u :: rest)[m.val] : ℤ) ≡ 1 [ZMOD 2]} =
          Fintype.card (Unit ⊕ {i : Fin rest.length // (rest[i.val] : ℤ) ≡ 1 [ZMOD 2]}) :=
        Fintype.card_congr e
      rw [hcard, Fintype.card_sum, Fintype.card_unit, Fintype.card_subtype,
        card_fin_filter_mod_two_eq_countP rest]
      simp [hu_mod, Nat.add_comm]
    · have hu_mod : u % 2 ≠ 1 := fun h ↦ hu ((hmod_iff u).mpr h)
      let e : {m : Fin (rest.length + 1) // ((u :: rest)[m.val] : ℤ) ≡ 1 [ZMOD 2]} ≃
          {i : Fin rest.length // (rest[i.val] : ℤ) ≡ 1 [ZMOD 2]} :=
        { toFun := fun m ↦ Fin.cases (fun h0 ↦ absurd h0 hu) (fun i hi ↦ ⟨i, hi⟩) m.1 m.2
          invFun := fun i ↦ ⟨i.1.succ, i.2⟩
          left_inv := fun m ↦ by
            rcases m with ⟨m, hm⟩
            refine Fin.cases (fun h0 ↦ absurd h0 hu) (fun _ _ ↦ rfl) m hm
          right_inv := fun _ ↦ rfl }
      have hcard :
          Fintype.card {m : Fin (u :: rest).length // ((u :: rest)[m.val] : ℤ) ≡ 1 [ZMOD 2]} =
          Fintype.card {i : Fin rest.length // (rest[i.val] : ℤ) ≡ 1 [ZMOD 2]} :=
        Fintype.card_congr e
      rw [hcard, Fintype.card_subtype, card_fin_filter_mod_two_eq_countP rest]
      simp [hu_mod]

/-- For any $2_0$-Dyck path `p`, the number `p.downStepCountMod 0` of down-steps ending at odd
height (`1 mod 2`) equals `oddDownCountAux false p.steps`. -/
theorem downStepCountMod_zero_eq_oddDownCountAux {n : ℕ} (p : GenDyckPath 2 0 n) :
    p.downStepCountMod 0 = oddDownCountAux false p.steps := by
  rw [GenDyckPath.downStepCountMod_eq_card_upBeforeDown]
  set us := GenDyckPath.upCountsFrom 0 p.steps
  have hlen : us.length = n := by rw [length_upCountsFrom_eq, p.count_down]
  have hbij : #{m : Fin n | (p.upBeforeDown m : ℤ) ≡ 1 [ZMOD 2]} =
      #{m : Fin us.length | (us[m.val] : ℤ) ≡ 1 [ZMOD 2]} := by
    refine Finset.card_bij (fun m _ ↦ (⟨m.val, hlen.symm ▸ m.isLt⟩ : Fin us.length))
      (fun m hm ↦ ?_) (fun a₁ _ a₂ _ h ↦ ?_) (fun m hm ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
      simpa [GenDyckPath.upBeforeDown_eq_upCountsFrom, us] using hm
    · exact Fin.ext (by simpa using congrArg Fin.val h)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
      refine ⟨⟨m.val, hlen ▸ m.isLt⟩, ?_, rfl⟩
      simpa [GenDyckPath.upBeforeDown_eq_upCountsFrom, us] using hm
  calc #{m : Fin n | (p.upBeforeDown m : ℤ) ≡ (0 + 1 : ℤ) [ZMOD 2]}
      = #{m : Fin us.length | (us[m.val] : ℤ) ≡ 1 [ZMOD 2]} := hbij
    _ = us.countP (fun u ↦ u % 2 == 1) := card_fin_filter_mod_two_eq_countP us
    _ = oddDownCountAux false p.steps := by simpa [us] using countP_odd_upCountsFrom 0 p.steps

/-- For `2 ≤ n`, a $2_0$-Dyck path `p : GenDyckPath 2 0 n` has `p.downStepCountMod = ![2, n - 2]`
if and only if `oddDownCountAux false p.steps = 2`. -/
theorem downStepCountMod_eq_two_sub_two_iff {n : ℕ} (hn : 2 ≤ n)
    (p : GenDyckPath 2 0 n) :
    p.downStepCountMod = ![2, n - 2] ↔ oddDownCountAux false p.steps = 2 := by
  rw [← downStepCountMod_zero_eq_oddDownCountAux]
  constructor
  · intro h
    exact congrFun h 0
  · intro h0
    have hsum := GenDyckPath.sum_downStepCountMod (by decide : 0 < 2) p
    have huniv2 : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
    rw [huniv2, Finset.sum_pair (by decide)] at hsum
    have h1 : p.downStepCountMod 1 = n - 2 := by omega
    ext j
    match j with
    | ⟨0, _⟩ => exact h0
    | ⟨1, _⟩ => exact h1

private def splitFirstOddD : List DyckStep → Option (List DyckStep × List DyckStep)
  | .D :: rest => (splitFirstOddD rest).map fun x ↦ (.D :: x.1, x.2)
  | .U :: .U :: rest => (splitFirstOddD rest).map fun x ↦ (.U :: .U :: x.1, x.2)
  | .U :: .D :: tail => some ([], tail)
  | _ => none

private lemma splitFirstOddD_evenUp_append {L : List DyckStep} (hL : IsEvenUpList L)
    (tail : List DyckStep) :
    splitFirstOddD (L ++ (.U :: .D :: tail)) = some (L, tail) := by
  obtain ⟨l, rfl⟩ := isEvenUpList_iff_exists_expandSteps.mp hL
  induction l with
  | nil => simp [splitFirstOddD]
  | cons s l ih =>
    cases s <;> simp [splitFirstOddD, ih]

/-- Data of the unique Case A / Case B decomposition of a $2_0$-Dyck step list with two odd
down-steps:
- `caseA L₁ L₂ R` represents `L₁ ++ [.U, .D, .U] ++ L₂ ++ [.U, .D, .U] ++ R`;
- `caseB P R` represents `P ++ [.U, .D, .D, .U] ++ R`. -/
inductive OddTwoDecomp : Type
  /-- Case A: two odd down-steps separated by at least two `.U` steps. -/
  | caseA (L₁ L₂ R : List DyckStep)
  /-- Case B: two adjacent odd down-steps. -/
  | caseB (P R : List DyckStep)
  deriving DecidableEq

/-- Computable parser extracting the `OddTwoDecomp` decomposition of a step list with two odd
down-steps. -/
def parseOddTwo (l : List DyckStep) : Option OddTwoDecomp :=
  match splitFirstOddD l with
  | some (L₁, .D :: .U :: R) => some (.caseB L₁ R)
  | some (L₁, .U :: rest) =>
    match splitFirstOddD rest with
    | some (L₂, .U :: R) => some (.caseA L₁ L₂ R)
    | _ => none
  | _ => none

/-- `parseOddTwo` recovers `some (.caseA L₁ L₂ R)` on any Case A step list whose `L₁` and `L₂`
blocks satisfy `IsEvenUpList`. -/
theorem parseOddTwo_caseA {L₁ L₂ R : List DyckStep}
    (h₁ : IsEvenUpList L₁) (h₂ : IsEvenUpList L₂) :
    parseOddTwo (L₁ ++ [.U, .D, .U] ++ L₂ ++ [.U, .D, .U] ++ R) =
      some (.caseA L₁ L₂ R) := by
  have hassoc : L₁ ++ [.U, .D, .U] ++ L₂ ++ [.U, .D, .U] ++ R =
      L₁ ++ (.U :: .D :: (.U :: (L₂ ++ (.U :: .D :: (.U :: R))))) := by
    simp [List.append_assoc]
  rw [hassoc, parseOddTwo, splitFirstOddD_evenUp_append h₁]
  dsimp only
  rw [splitFirstOddD_evenUp_append h₂]

/-- `parseOddTwo` recovers `some (.caseB P R)` on any Case B step list whose `P` block satisfies
`IsEvenUpList`. -/
theorem parseOddTwo_caseB {P R : List DyckStep} (hP : IsEvenUpList P) :
    parseOddTwo (P ++ [.U, .D, .D, .U] ++ R) = some (.caseB P R) := by
  have hassoc : P ++ [.U, .D, .D, .U] ++ R = P ++ (.U :: .D :: (.D :: .U :: R)) := by
    simp [List.append_assoc]
  rw [hassoc, parseOddTwo, splitFirstOddD_evenUp_append hP]

/-- Every $2_0$-Dyck path `p` with `2 ≤ n` and `p.downStepCountMod = ![2, n - 2]` is parsed by
`parseOddTwo` into a valid `OddTwoDecomp` whose blocks satisfy `IsEvenUpList`. -/
theorem parseOddTwo_spec {n : ℕ} (hn : 2 ≤ n)
    (p : {p : GenDyckPath 2 0 n // p.downStepCountMod = ![2, n - 2]}) :
    ∃ d, parseOddTwo p.1.steps = some d ∧
      match d with
      | .caseA L₁ L₂ R =>
        IsEvenUpList L₁ ∧ IsEvenUpList L₂ ∧ IsEvenUpList R ∧
          p.1.steps = L₁ ++ [.U, .D, .U] ++ L₂ ++ [.U, .D, .U] ++ R
      | .caseB P R =>
        IsEvenUpList P ∧ IsEvenUpList R ∧ p.1.steps = P ++ [.U, .D, .D, .U] ++ R := by
  have heven : p.1.steps.count .U % 2 = 0 := by rw [p.1.count_up]; omega
  have h2 : oddDownCountAux false p.1.steps = 2 :=
    (downStepCountMod_eq_two_sub_two_iff hn p.1).mp p.2
  rcases (oddDownCountAux_eq_two_iff heven).mp h2 with
    ⟨L₁, L₂, R, h₁, h₂, hR, heq⟩ | ⟨P, R, hP, hR, heq⟩
  · exact ⟨.caseA L₁ L₂ R, by rw [heq, parseOddTwo_caseA h₁ h₂], h₁, h₂, hR, heq⟩
  · exact ⟨.caseB P R, by rw [heq, parseOddTwo_caseB hP], hP, hR, heq⟩

/-- `parseOddTwo p.1.steps` is always `some` for `p` with `downStepCountMod = ![2, n - 2]`. -/
theorem isSome_parseOddTwo {n : ℕ} (hn : 2 ≤ n)
    (p : {p : GenDyckPath 2 0 n // p.downStepCountMod = ![2, n - 2]}) :
    (parseOddTwo p.1.steps).isSome = true := by
  obtain ⟨d, hd, _⟩ := parseOddTwo_spec hn p
  exact Option.isSome_iff_exists.mpr ⟨d, hd⟩

/-- Soundness of `parseOddTwo` in Case A on `p` with `downStepCountMod = ![2, n - 2]`. -/
theorem of_parseOddTwo_eq_some_caseA {n : ℕ} (hn : 2 ≤ n)
    (p : {p : GenDyckPath 2 0 n // p.downStepCountMod = ![2, n - 2]})
    {L₁ L₂ R : List DyckStep} (h : parseOddTwo p.1.steps = some (.caseA L₁ L₂ R)) :
    IsEvenUpList L₁ ∧ IsEvenUpList L₂ ∧ IsEvenUpList R ∧
      p.1.steps = L₁ ++ [.U, .D, .U] ++ L₂ ++ [.U, .D, .U] ++ R := by
  obtain ⟨d, hd, hspec⟩ := parseOddTwo_spec hn p
  rw [h] at hd
  injection hd with hd
  subst hd
  exact hspec

/-- Soundness of `parseOddTwo` in Case B on `p` with `downStepCountMod = ![2, n - 2]`. -/
theorem of_parseOddTwo_eq_some_caseB {n : ℕ} (hn : 2 ≤ n)
    (p : {p : GenDyckPath 2 0 n // p.downStepCountMod = ![2, n - 2]})
    {P R : List DyckStep} (h : parseOddTwo p.1.steps = some (.caseB P R)) :
    IsEvenUpList P ∧ IsEvenUpList R ∧ p.1.steps = P ++ [.U, .D, .D, .U] ++ R := by
  obtain ⟨d, hd, hspec⟩ := parseOddTwo_spec hn p
  rw [h] at hd
  injection hd with hd
  subst hd
  exact hspec

/-! ### 3. Rightmost return to $y = 0$ and Case B prefix surgery -/

private def lastReturnAux (q : List DyckStep) : ℕ → ℕ
  | 0 => 0
  | j + 1 =>
    if (q.take (j + 1)).count .U = (q.take (j + 1)).count .D then j + 1
    else lastReturnAux q j

/-- Largest prefix length `r ≤ q.length` at which `(q.take r).count .U = (q.take r).count .D`
(the rightmost return of a reduced classical step list `q` to the $x$-axis $y = 0$, defaulting to
`0` at the origin when no positive prefix returns to $y = 0$). -/
def lastReturn (q : List DyckStep) : ℕ :=
  lastReturnAux q q.length

private lemma lastReturnAux_le (q : List DyckStep) : ∀ k, lastReturnAux q k ≤ k
  | 0 => le_rfl
  | j + 1 => by
    simp only [lastReturnAux]
    split_ifs
    · exact le_rfl
    · exact Nat.le_succ_of_le (lastReturnAux_le q j)

private lemma count_U_take_lastReturnAux (q : List DyckStep) :
    ∀ k, (q.take (lastReturnAux q k)).count .U = (q.take (lastReturnAux q k)).count .D
  | 0 => rfl
  | j + 1 => by
    simp only [lastReturnAux]
    split_ifs with h
    · exact h
    · exact count_U_take_lastReturnAux q j

private lemma ne_of_lastReturnAux_lt (q : List DyckStep) :
    ∀ k j, lastReturnAux q k < j → j ≤ k → (q.take j).count .U ≠ (q.take j).count .D
  | 0, _, hlt, hle => by omega
  | k + 1, j, hlt, hle => by
    simp only [lastReturnAux] at hlt
    split_ifs at hlt with hk
    · omega
    · rcases eq_or_lt_of_le hle with rfl | hlt'
      · exact hk
      · exact ne_of_lastReturnAux_lt q k j hlt (Nat.lt_succ_iff.mp hlt')

/-- `lastReturn` of the empty list is `0`. -/
@[simp, grind =]
theorem lastReturn_nil : lastReturn [] = 0 := by rfl

/-- `lastReturn q` never exceeds `q.length`. -/
theorem lastReturn_le (q : List DyckStep) : lastReturn q ≤ q.length :=
  lastReturnAux_le q q.length

/-- The prefix of `q` of length `lastReturn q` has equal `.U` and `.D` counts. -/
theorem count_U_take_lastReturn (q : List DyckStep) :
    (q.take (lastReturn q)).count .U = (q.take (lastReturn q)).count .D :=
  count_U_take_lastReturnAux q q.length

/-- No prefix of `q` strictly longer than `lastReturn q` (up to `q.length`) returns to $y = 0$. -/
theorem ne_of_lastReturn_lt (q : List DyckStep) {j : ℕ}
    (hlt : lastReturn q < j) (hle : j ≤ q.length) :
    (q.take j).count .U ≠ (q.take j).count .D :=
  ne_of_lastReturnAux_lt q q.length j hlt hle

/-- If every prefix of `w₁` stays weakly above $y = 0$, then `.U :: w₁` stays strictly above
$y = 0$ after step `0`, so its rightmost return to $y = 0$ is `0`. -/
theorem lastReturn_cons_U {w₁ : List DyckStep}
    (hw₁ : ∀ i, (w₁.take i).count .D ≤ (w₁.take i).count .U) :
    lastReturn (.U :: w₁) = 0 := by
  set q := DyckStep.U :: w₁
  rcases Nat.eq_zero_or_pos (lastReturn q) with h0 | hpos
  · exact h0
  · exfalso
    obtain ⟨i, hi⟩ : ∃ i, lastReturn q = i + 1 := ⟨lastReturn q - 1, by omega⟩
    have hbal := count_U_take_lastReturn q
    rw [hi] at hbal
    simp only [q, List.take_succ_cons, List.count_cons_self,
      List.count_cons_of_ne (by decide : DyckStep.U ≠ DyckStep.D)] at hbal
    have hle := hw₁ i
    omega

/-- If `w₁` ends on $y = 0$ (`w₁.count .U = w₁.count .D`) and every prefix of `w₂` stays weakly
above $y = 0$, then the rightmost return of `w₁ ++ (.U :: w₂)` to $y = 0$ is `w₁.length`. -/
theorem lastReturn_append_cons_U {w₁ w₂ : List DyckStep}
    (hret : w₁.count .U = w₁.count .D)
    (hw₂ : ∀ i, (w₂.take i).count .D ≤ (w₂.take i).count .U) :
    lastReturn (w₁ ++ (.U :: w₂)) = w₁.length := by
  set q := w₁ ++ (.U :: w₂)
  rcases lt_trichotomy (lastReturn q) w₁.length with hlt | heq | hgt
  · exfalso
    have hle : w₁.length ≤ q.length := by simp [q]
    have hne := ne_of_lastReturn_lt q hlt hle
    have htake : q.take w₁.length = w₁ := List.take_left
    rw [htake] at hne
    exact hne hret
  · exact heq
  · exfalso
    obtain ⟨i, hi⟩ : ∃ i, lastReturn q = w₁.length + (i + 1) :=
      ⟨lastReturn q - w₁.length - 1, by omega⟩
    have hbal := count_U_take_lastReturn q
    have htake : q.take (w₁.length + (i + 1)) = w₁ ++ (.U :: w₂.take i) := by
      rw [List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left,
        List.take_succ_cons]
    rw [hi, htake] at hbal
    simp only [List.count_append, List.count_cons_self,
      List.count_cons_of_ne (by decide : DyckStep.U ≠ DyckStep.D)] at hbal
    have hle := hw₂ i
    omega

/-- Case B prefix surgery: if a reduced prefix `q` stays weakly above $y = 0$ and ends at height
at least `2` (`q.count .D + 2 ≤ q.count .U`), then its rightmost return `r = lastReturn q` satisfies
`r < q.length`, step `r` of `q` is `.U`, and deleting that `.U` step leaves a step list whose
prefixes all stay weakly above $y = 0$. -/
theorem surgery_lastReturn {q : List DyckStep}
    (hq_pre : ∀ j, (q.take j).count .D ≤ (q.take j).count .U)
    (hq_end : q.count .D + 2 ≤ q.count .U) :
    lastReturn q < q.length ∧
      q = q.take (lastReturn q) ++ (.U :: q.drop (lastReturn q + 1)) ∧
      ∀ i, ((q.take (lastReturn q) ++ q.drop (lastReturn q + 1)).take i).count .D ≤
        ((q.take (lastReturn q) ++ q.drop (lastReturn q + 1)).take i).count .U := by
  set r := lastReturn q
  have hr_le : r ≤ q.length := lastReturn_le q
  have hr_bal : (q.take r).count .U = (q.take r).count .D := count_U_take_lastReturn q
  have hr_lt : r < q.length := by
    rcases eq_or_lt_of_le hr_le with heq | hlt
    · exfalso
      rw [heq, List.take_length] at hr_bal
      omega
    · exact hlt
  have hgt_after : ∀ j, r < j → j ≤ q.length →
      (q.take j).count .D + 1 ≤ (q.take j).count .U := by
    intro j hlt hle
    have h1 := hq_pre j
    have h2 := ne_of_lastReturn_lt q hlt hle
    omega
  have hget_U : q[r] = .U := by
    have h1 := hgt_after (r + 1) (Nat.lt_succ_self r) hr_lt
    have htake : q.take (r + 1) = q.take r ++ [q[r]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hr_lt]
      rfl
    rcases DyckStep.dichotomy q[r] with hU | hD
    · exact hU
    · exfalso
      rw [htake, hD] at h1
      simp at h1
      omega
  have hq_split : q = q.take r ++ (.U :: q.drop (r + 1)) := by
    conv_lhs => rw [← List.take_append_drop r q]
    rw [List.drop_eq_getElem_cons hr_lt, hget_U]
  refine ⟨hr_lt, hq_split, fun i ↦ ?_⟩
  have hlen_take : (q.take r).length = r := List.length_take_of_le hr_le
  by_cases hi : i ≤ r
  · rw [List.take_append_of_le_length (by omega), List.take_take, min_eq_left hi]
    exact hq_pre i
  · rw [List.take_append, hlen_take, List.take_of_length_le (by omega)]
    by_cases hi_len : i + 1 ≤ q.length
    · have hq_take : q.take (i + 1) = q.take r ++ (.U :: (q.drop (r + 1)).take (i - r)) := by
        conv_lhs => rw [hq_split]
        rw [List.take_append, hlen_take, List.take_of_length_le (by omega)]
        have hsub : i + 1 - r = (i - r) + 1 := by omega
        rw [hsub, List.take_succ_cons]
      have h1 := hgt_after (i + 1) (by omega) hi_len
      rw [hq_take] at h1
      simp only [List.count_append, List.count_cons_self,
        List.count_cons_of_ne (by decide : DyckStep.U ≠ DyckStep.D)] at h1 ⊢
      omega
    · have hdrop : (q.drop (r + 1)).take (i - r) = q.drop (r + 1) :=
        List.take_of_length_le (by simp; omega)
      rw [hdrop]
      have hcntU : (q.take r ++ q.drop (r + 1)).count .U + 1 = q.count .U := by
        conv_rhs => rw [hq_split]
        simp [Nat.add_assoc]
      have hcntD : (q.take r ++ q.drop (r + 1)).count .D = q.count .D := by
        conv_rhs => rw [hq_split]
        simp
      omega

/-- A vertex `s + 1` in a classical `DyckWord` `w` has height `0` (a return to the $x$-axis) if
and only if step `s` is a down-step `.D` ending at height `0`. -/
theorem dyckHeight_succ_eq_zero_iff_getElem_eq_D (w : DyckWord) {s : ℕ}
    (hs : s < w.toList.length) :
    dyckHeight w (s + 1) = 0 ↔ w.toList[s] = .D ∧ dyckHeight w (s + 1) = 0 := by
  refine ⟨fun h0 ↦ ⟨?_, h0⟩, fun h ↦ h.2⟩
  rcases DyckStep.dichotomy w.toList[s] with hU | hD
  · exfalso
    have hsucc := dyckHeight_succ_of_getElem_eq_U w hs hU
    omega
  · exact hD

end Papers.arxiv_2204_14023
