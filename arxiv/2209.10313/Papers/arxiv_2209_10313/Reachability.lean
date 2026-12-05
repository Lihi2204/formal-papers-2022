module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans de Nivelle, Dina Muktubayeva,
   "Generating Tokenizers with Flat Automata", arXiv:2209.10313,
   https://arxiv.org/abs/2209.10313, DOI: https://doi.org/10.4204/EPTCS.370.5. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Papers.arxiv_2209_10313.Minimization

/-!
# Optimal Reachability Functions for State Minimization

This module formalizes the reachability-based preprocessing strategy of Section 7 (Definition 7.3,
`Def_comp_reachability`) from Hans de Nivelle and Dina Muktubayeva, *Generating Tokenizers with
Flat Automata* (`arXiv:2209.10313`, GandALF 2022).

## Main definitions

* `Classifier.ReachabilityFunc`: total function from states `{0, …, ‖C‖ - 1}` to partial functions
  `T → Option ℕ` (Definition 7.3).
* `Classifier.HasTokenPath`: existence of a deterministic transition path of length `n` from state
  `i` to a non-error state with token `t`.
* `Classifier.IsOptimalReachability`: exact shortest-path specification for a reachability
  function `ρ`.
* `Classifier.computeReachability`: Dijkstra/worklist algorithm computing the optimal reachability
  function (`Def_comp_reachability`).
* `Classifier.minimizeWithReachability`: minimized deterministic classifier initialized with
  `f(r) = ρ*(r)` (`Def_comp_reachability`, Strategy 2).

## Main results

* `Classifier.computeReachability_isOptimal`: `C.computeReachability` satisfies
  `IsOptimalReachability`.
* `Classifier.hopcroftPartition_reachability_sameBlock_iff`: initializing Hopcroft's algorithm
  with `C.computeReachability` yields the exact Myhill–Nerode equivalence `StateEquiv`.
* `Classifier.classify_minimizeWithReachability`: `C.minimizeWithReachability` classifies every
  word identically to `C` and has the same minimal size as `C.minimize`.
-/

namespace Papers.arxiv_2209_10313

namespace Classifier

public section

universe u v

variable {α : Type u} [LinearOrder α] [WellFoundedLT α] [Nonempty α] {T : Type v}

section ReachabilitySpec

/-- A reachability function `ρ` maps each state `i ∈ {0, …, ‖C‖ - 1}` to a partial function from
tokens `T` to natural numbers `ℕ` (Definition 7.3). -/
abbrev ReachabilityFunc (C : Classifier α T) :=
  Fin C.size → T → Option ℕ

/-- There exists a deterministic transition path of length `n` from state `i` to a state `j` with
non-error token `C.token j = t ≠ C.errorToken`. -/
def HasTokenPath (C : Classifier α T) (i : Fin C.size) (t : T) (n : ℕ) : Prop :=
  t ≠ C.errorToken ∧ ∃ w : List α, w.length = n ∧
    ∃ j : Fin C.size, C.runDet i w = some j ∧ C.token j = t

theorem hasTokenPath_iff {C : Classifier α T} {i : Fin C.size} {t : T} {n : ℕ} :
    C.HasTokenPath i t n ↔
      t ≠ C.errorToken ∧ ∃ w : List α, w.length = n ∧
        ∃ j : Fin C.size, C.runDet i w = some j ∧ C.token j = t :=
  Iff.rfl

theorem hasTokenPath_zero_iff (C : Classifier α T) (i : Fin C.size) (t : T) :
    C.HasTokenPath i t 0 ↔ t ≠ C.errorToken ∧ C.token i = t := by
  constructor
  · rintro ⟨hne, w, hlen, j, hrun, htok⟩
    have hw : w = [] := List.eq_nil_of_length_eq_zero hlen
    subst hw
    rw [runDet_nil] at hrun
    have hij : i = j := Option.some_injective _ hrun
    subst hij
    exact ⟨hne, htok⟩
  · rintro ⟨hne, htok⟩
    exact ⟨hne, [], rfl, i, runDet_nil C i, htok⟩

theorem hasTokenPath_succ_iff (C : Classifier α T) (i : Fin C.size) (t : T) (n : ℕ) :
    C.HasTokenPath i t (n + 1) ↔ ∃ u : Fin C.size, i ∈ C.backTrans u ∧ C.HasTokenPath u t n := by
  constructor
  · rintro ⟨hne, w, hlen, j, hrun, htok⟩
    cases w with
    | nil => simp at hlen
    | cons σ w' =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      rw [runDet_cons] at hrun
      cases hstep : C.stepDet i σ with
      | none => rw [hstep] at hrun; simp at hrun
      | some u =>
        rw [hstep, Option.bind_some] at hrun
        exact ⟨u, (C.mem_backTrans_iff u i).2 ⟨σ, hstep⟩, hne, w', hlen, j, hrun, htok⟩
  · rintro ⟨u, hbu, hne, w', hlen, j, hrun, htok⟩
    obtain ⟨σ, hstep⟩ := (C.mem_backTrans_iff u i).1 hbu
    refine ⟨hne, σ :: w', by simp [hlen], j, ?_, htok⟩
    rw [runDet_cons, hstep, Option.bind_some]
    exact hrun

/-- Exact shortest-path specification for an optimal reachability function `ρ`
(`Sect_minimization`, before `Def_comp_reachability`). -/
def IsOptimalReachability (C : Classifier α T) (ρ : ReachabilityFunc C) : Prop :=
  ∀ (i : Fin C.size) (t : T),
    (∀ n, ρ i t = some n → C.HasTokenPath i t n ∧ ∀ m, C.HasTokenPath i t m → n ≤ m) ∧
    (ρ i t = none → ∀ m, ¬ C.HasTokenPath i t m)

theorem isOptimalReachability_iff {C : Classifier α T} {ρ : ReachabilityFunc C} :
    C.IsOptimalReachability ρ ↔
      ∀ (i : Fin C.size) (t : T),
        (∀ n, ρ i t = some n → C.HasTokenPath i t n ∧ ∀ m, C.HasTokenPath i t m → n ≤ m) ∧
        (ρ i t = none → ∀ m, ¬ C.HasTokenPath i t m) :=
  Iff.rfl

/-- Uniqueness of the optimal reachability function. -/
theorem IsOptimalReachability.unique {C : Classifier α T} {ρ₁ ρ₂ : ReachabilityFunc C}
    (h₁ : C.IsOptimalReachability ρ₁) (h₂ : C.IsOptimalReachability ρ₂) : ρ₁ = ρ₂ := by
  funext i t
  cases hv₁ : ρ₁ i t with
  | none =>
    cases hv₂ : ρ₂ i t with
    | none => rfl
    | some n₂ =>
      exact absurd ((h₂ i t).1 n₂ hv₂).1 ((h₁ i t).2 hv₁ n₂)
  | some n₁ =>
    cases hv₂ : ρ₂ i t with
    | none =>
      exact absurd ((h₁ i t).1 n₁ hv₁).1 ((h₂ i t).2 hv₂ n₁)
    | some n₂ =>
      have hle₁ := ((h₁ i t).1 n₁ hv₁).2 n₂ ((h₂ i t).1 n₂ hv₂).1
      have hle₂ := ((h₂ i t).1 n₂ hv₂).2 n₁ ((h₁ i t).1 n₁ hv₁).1
      exact congrArg some (le_antisymm hle₁ hle₂)

/-- Behaviorally equivalent states have the same optimal reachability function values. -/
theorem IsOptimalReachability.eq_of_stateEquiv {C : Classifier α T} {ρ : ReachabilityFunc C}
    (hopt : C.IsOptimalReachability ρ) {i j : Fin C.size} (heq : C.StateEquiv i j) :
    ρ i = ρ j := by
  have hpath : ∀ t m, C.HasTokenPath i t m ↔ C.HasTokenPath j t m := by
    intro t m
    constructor <;> rintro ⟨hne, w, hlen, q, hrun, htok⟩
    · have hw := stateEquiv_iff.1 heq w
      rw [hrun, Option.map_some, htok] at hw
      cases hj : C.runDet j w with
      | none => rw [hj] at hw; simp at hw
      | some q' =>
        rw [hj, Option.map_some] at hw
        exact ⟨hne, w, hlen, q', hj, (Option.some_injective _ hw).symm⟩
    · have hw := stateEquiv_iff.1 heq w
      rw [hrun, Option.map_some, htok] at hw
      cases hi : C.runDet i w with
      | none => rw [hi] at hw; simp at hw
      | some q' =>
        rw [hi, Option.map_some] at hw
        exact ⟨hne, w, hlen, q', hi, Option.some_injective _ hw⟩
  funext t
  cases hi : ρ i t with
  | none =>
    cases hj : ρ j t with
    | none => rfl
    | some n => exact absurd ((hpath t n).2 ((hopt j t).1 n hj).1) ((hopt i t).2 hi n)
  | some n₁ =>
    cases hj : ρ j t with
    | none => exact absurd ((hpath t n₁).1 ((hopt i t).1 n₁ hi).1) ((hopt j t).2 hj n₁)
    | some n₂ =>
      have hle₁ := ((hopt i t).1 n₁ hi).2 n₂ ((hpath t n₂).2 ((hopt j t).1 n₂ hj).1)
      have hle₂ := ((hopt j t).1 n₂ hj).2 n₁ ((hpath t n₁).1 ((hopt i t).1 n₁ hi).1)
      exact congrArg some (le_antisymm hle₁ hle₂)

/-- Equal optimal reachability rows imply equal state tokens. -/
theorem IsOptimalReachability.token_eq {C : Classifier α T} {ρ : ReachabilityFunc C}
    (hopt : C.IsOptimalReachability ρ) {i j : Fin C.size} (heq : ρ i = ρ j) :
    C.token i = C.token j := by
  by_cases hi : C.token i = C.errorToken
  · by_contra hne
    have hjne : C.token j ≠ C.errorToken := by rw [← hi]; exact Ne.symm hne
    have hpathj : C.HasTokenPath j (C.token j) 0 := (hasTokenPath_zero_iff C j _).2 ⟨hjne, rfl⟩
    cases hρj : ρ j (C.token j) with
    | none => exact (hopt j _).2 hρj 0 hpathj
    | some d =>
      have hd0 : d = 0 := Nat.eq_zero_of_le_zero (((hopt j _).1 d hρj).2 0 hpathj)
      subst hd0
      have hρi : ρ i (C.token j) = some 0 := by rw [heq, hρj]
      have hpathi := ((hopt i _).1 0 hρi).1
      exact hne ((hasTokenPath_zero_iff C i _).1 hpathi).2
  · have hpathi : C.HasTokenPath i (C.token i) 0 := (hasTokenPath_zero_iff C i _).2 ⟨hi, rfl⟩
    cases hρi : ρ i (C.token i) with
    | none => exact absurd hpathi ((hopt i _).2 hρi 0)
    | some d =>
      have hd0 : d = 0 := Nat.eq_zero_of_le_zero (((hopt i _).1 d hρi).2 0 hpathi)
      subst hd0
      have hρj : ρ j (C.token i) = some 0 := by rw [← heq, hρi]
      have hpathj := ((hopt j _).1 0 hρj).1
      exact ((hasTokenPath_zero_iff C j _).1 hpathj).2.symm

end ReachabilitySpec

section ReachabilityAlgorithm

/-- Finite set of all non-error tokens occurring on states of `C`. -/
private noncomputable def nonErrTokens (C : Classifier α T) : Finset T :=
  let _ := Classical.propDecidable
  (Finset.univ.image C.token).filter fun t ↦ t ≠ C.errorToken

private theorem mem_nonErrTokens_iff (C : Classifier α T) (t : T) :
    t ∈ nonErrTokens C ↔ (∃ j : Fin C.size, C.token j = t) ∧ t ≠ C.errorToken := by
  classical
  simp [nonErrTokens]

/-- Pointwise partial-order relation on reachability functions: `ρ'` is at least as sharp as `ρ`. -/
private def ReachLe (C : Classifier α T) (ρ' ρ : ReachabilityFunc C) : Prop :=
  ∀ (i : Fin C.size) (t : T) (d : ℕ), ρ i t = some d → ∃ d' ≤ d, ρ' i t = some d'

private theorem ReachLe.refl (C : Classifier α T) (ρ : ReachabilityFunc C) : ReachLe C ρ ρ :=
  fun _ _ d hd ↦ ⟨d, le_rfl, hd⟩

private theorem ReachLe.trans {C : Classifier α T} {ρ₁ ρ₂ ρ₃ : ReachabilityFunc C}
    (h₁ : ReachLe C ρ₁ ρ₂) (h₂ : ReachLe C ρ₂ ρ₃) : ReachLe C ρ₁ ρ₃ := by
  intro i t d h3
  obtain ⟨d₂, hle₂, h2⟩ := h₂ i t d h3
  obtain ⟨d₁, hle₁, h1⟩ := h₁ i t d₂ h2
  exact ⟨d₁, le_trans hle₁ hle₂, h1⟩

/-- Simple-walk invariant certifying that every entry `ρ v t = some d` arises from a vertex-disjoint
walk of length `d` to a non-error state with token `t`, whose vertices all have `ρ`-values bounded
by remaining distance. -/
private def HasSimpleWitness (C : Classifier α T) (ρ : ReachabilityFunc C)
    (v : Fin C.size) (t : T) (d : ℕ) : Prop :=
  ∃ path : List (Fin C.size),
    path.length = d + 1 ∧
    path.Nodup ∧
    path.head? = some v ∧
    (∃ last : Fin C.size, path.getLast? = some last ∧ C.token last = t ∧ t ≠ C.errorToken) ∧
    (∀ k : ℕ, (hk : k + 1 < path.length) → path[k]'(by omega) ∈ C.backTrans path[k + 1]) ∧
    (∀ k : ℕ, (hk : k < path.length) → ∃ dk ≤ d - k, ρ path[k] t = some dk)

private def ReachInv (C : Classifier α T) (ρ : ReachabilityFunc C) : Prop :=
  ∀ (v : Fin C.size) (t : T) (d : ℕ), ρ v t = some d → HasSimpleWitness C ρ v t d

private theorem HasSimpleWitness.lt_size {C : Classifier α T} {ρ : ReachabilityFunc C}
    {v : Fin C.size} {t : T} {d : ℕ} (h : HasSimpleWitness C ρ v t d) : d < C.size := by
  obtain ⟨path, hlen, hnodup, _, _, _, _⟩ := h
  have hle : path.length ≤ Fintype.card (Fin C.size) := by
    rw [← List.toFinset_card_of_nodup hnodup]
    exact Finset.card_le_univ path.toFinset
  rw [Fintype.card_fin] at hle
  omega

private theorem HasSimpleWitness.mem_nonErrTokens {C : Classifier α T} {ρ : ReachabilityFunc C}
    {v : Fin C.size} {t : T} {d : ℕ} (h : HasSimpleWitness C ρ v t d) : t ∈ nonErrTokens C := by
  obtain ⟨_, _, _, _, ⟨last, _, htok, hne⟩, _, _⟩ := h
  exact (mem_nonErrTokens_iff C t).2 ⟨⟨last, htok⟩, hne⟩

private theorem HasSimpleWitness.hasTokenPath {C : Classifier α T} {ρ : ReachabilityFunc C}
    {v : Fin C.size} {t : T} {d : ℕ} (h : HasSimpleWitness C ρ v t d) :
    C.HasTokenPath v t d := by
  have hwalk : ∀ (n : ℕ) (path : List (Fin C.size)) (u : Fin C.size),
      path.length = n + 1 →
      path.head? = some u →
      (∃ last : Fin C.size, path.getLast? = some last ∧ C.token last = t ∧ t ≠ C.errorToken) →
      (∀ k : ℕ, (hk : k + 1 < path.length) → path[k]'(by omega) ∈ C.backTrans path[k + 1]) →
      C.HasTokenPath u t n := by
    intro n
    induction n with
    | zero =>
      intro path u hlen hhead ⟨last, hlast, htok, hne⟩ _
      cases path with
      | nil => simp at hlen
      | cons a l =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        have hl : l = [] := List.eq_nil_of_length_eq_zero hlen
        subst hl
        simp only [List.head?_cons, Option.some.injEq] at hhead
        simp only [List.getLast?_singleton, Option.some.injEq] at hlast
        subst a
        subst last
        exact (hasTokenPath_zero_iff C u t).2 ⟨hne, htok⟩
    | succ n ih =>
      intro path u hlen hhead ⟨last, hlast, htok, hne⟩ hedges
      cases path with
      | nil => simp at hlen
      | cons a rest =>
        cases rest with
        | nil => simp at hlen
        | cons b tl =>
          simp only [List.head?_cons, Option.some.injEq] at hhead
          subst a
          have hedge0 : u ∈ C.backTrans b := by
            have := hedges 0 (by simp)
            simpa using this
          have hsub : C.HasTokenPath b t n := by
            have hblen : (b :: tl).length = n + 1 := by
              simp only [List.length_cons] at hlen ⊢; omega
            refine ih (b :: tl) b hblen rfl
              ⟨last, by simpa using hlast, htok, hne⟩ ?_
            intro k hk
            have hk' : k + 1 + 1 < (u :: b :: tl).length := by
              simp only [List.length_cons] at hk ⊢; omega
            have := hedges (k + 1) hk'
            simpa using this
          exact (hasTokenPath_succ_iff C u t n).2 ⟨b, hedge0, hsub⟩
  obtain ⟨path, hlen, _, hhead, hlast, hedges, _⟩ := h
  exact hwalk d path v hlen hhead hlast hedges

private theorem HasSimpleWitness.mono {C : Classifier α T} {ρ' ρ : ReachabilityFunc C}
    (hle : ReachLe C ρ' ρ) {v : Fin C.size} {t : T} {d : ℕ}
    (h : HasSimpleWitness C ρ v t d) : HasSimpleWitness C ρ' v t d := by
  obtain ⟨path, hlen, hnodup, hhead, hlast, hedges, hvals⟩ := h
  refine ⟨path, hlen, hnodup, hhead, hlast, hedges, fun k hk ↦ ?_⟩
  obtain ⟨dk, hdk, hρ⟩ := hvals k hk
  obtain ⟨dk', hdk', hρ'⟩ := hle path[k] t dk hρ
  exact ⟨dk', le_trans hdk' hdk, hρ'⟩

/-- Weight of a single reachability entry used in the termination potential `Φ(ρ)`. -/
private def cellWeight (C : Classifier α T) : Option ℕ → ℕ
  | none => C.size
  | some d => d

/-- Termination potential `Φ(ρ) = ∑_i ∑_{t ∈ nonErrTokens C} cellWeight C (ρ i t)`. -/
private noncomputable def potential (C : Classifier α T) (ρ : ReachabilityFunc C) : ℕ :=
  ∑ i : Fin C.size, ∑ t ∈ nonErrTokens C, cellWeight C (ρ i t)

/-- Relaxation of a single `(i, t)` cell using `ρ u t` (`Def_comp_reachability`). -/
private def relaxCell (old fromU : Option ℕ) : Option ℕ :=
  match fromU, old with
  | none, _ => old
  | some n, none => some (n + 1)
  | some n, some n' => some (min n' (n + 1))

/-- Relax row `i` from predecessor edge `i ∈ B(u)` (`Def_comp_reachability`). -/
private def relaxRow (C : Classifier α T) (ρ : ReachabilityFunc C) (u i : Fin C.size) :
    ReachabilityFunc C :=
  fun j t ↦ if j = i then relaxCell (ρ i t) (ρ u t) else ρ j t

private theorem reachLe_relaxRow (C : Classifier α T) (ρ : ReachabilityFunc C)
    (u i : Fin C.size) : ReachLe C (relaxRow C ρ u i) ρ := by
  intro j t d hd
  dsimp only [relaxRow]
  split_ifs with hji
  · subst hji
    cases hu : ρ u t with
    | none => exact ⟨d, le_rfl, by simp [relaxCell, hd]⟩
    | some n => exact ⟨min d (n + 1), Nat.min_le_left _ _, by simp [relaxCell, hd]⟩
  · exact ⟨d, le_rfl, hd⟩

private theorem reachInv_relaxRow (C : Classifier α T) {ρ : ReachabilityFunc C}
    (hinv : ReachInv C ρ) {u i : Fin C.size} (hbu : i ∈ C.backTrans u) :
    ReachInv C (relaxRow C ρ u i) := by
  have hle := reachLe_relaxRow C ρ u i
  intro v t d hv
  dsimp only [relaxRow] at hv
  split_ifs at hv with hvi
  · subst v
    cases hru : ρ u t with
    | none =>
      rw [hru] at hv
      exact (hinv i t d hv).mono hle
    | some n =>
      cases hri : ρ i t with
      | none =>
        rw [hru, hri] at hv
        simp only [relaxCell, Option.some.injEq] at hv
        subst hv
        obtain ⟨path, hlen, hnodup, hhead, ⟨last, hlast, htok, hne⟩, hedges, hvals⟩ :=
          hinv u t n hru
        have hinot : i ∉ path := by
          intro hmem
          obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.1 hmem
          obtain ⟨dk, _, hρk⟩ := hvals k hk
          rw [hget, hri] at hρk
          simp at hρk
        refine ⟨i :: path, by simp [hlen], List.nodup_cons.2 ⟨hinot, hnodup⟩, rfl, ?_, ?_, ?_⟩
        · refine ⟨last, ?_, htok, hne⟩
          cases path with
          | nil => simp at hlen
          | cons a l => simpa using hlast
        · intro k hk
          cases k with
          | zero =>
            cases path with
            | nil => simp at hlen
            | cons a l =>
              simp only [List.head?_cons, Option.some.injEq] at hhead
              subst hhead
              simpa using hbu
          | succ k' =>
            have := hedges k' (by simp only [List.length_cons] at hk; omega)
            simpa using this
        · intro k hk
          cases k with
          | zero =>
            refine ⟨n + 1, by omega, ?_⟩
            simp [relaxRow, relaxCell, hru, hri]
          | succ k' =>
            have hk' : k' < path.length := by simp only [List.length_cons] at hk; omega
            obtain ⟨dk, hdk, hρk⟩ := hvals k' hk'
            obtain ⟨dk', hdk', hρk'⟩ := hle (path[k']'hk') t dk hρk
            refine ⟨dk', by omega, ?_⟩
            simpa using hρk'
      | some n' =>
        rw [hru, hri] at hv
        simp only [relaxCell, Option.some.injEq] at hv
        by_cases hlt : n + 1 < n'
        · have hd : d = n + 1 := by omega
          subst hd
          obtain ⟨path, hlen, hnodup, hhead, ⟨last, hlast, htok, hne⟩, hedges, hvals⟩ :=
            hinv u t n hru
          have hinot : i ∉ path := by
            intro hmem
            obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.1 hmem
            obtain ⟨dk, hdk, hρk⟩ := hvals k hk
            rw [hget, hri, Option.some.injEq] at hρk
            omega
          refine ⟨i :: path, by simp [hlen], List.nodup_cons.2 ⟨hinot, hnodup⟩, rfl, ?_, ?_, ?_⟩
          · refine ⟨last, ?_, htok, hne⟩
            cases path with
            | nil => simp at hlen
            | cons a l => simpa using hlast
          · intro k hk
            cases k with
            | zero =>
              cases path with
              | nil => simp at hlen
              | cons a l =>
                simp only [List.head?_cons, Option.some.injEq] at hhead
                subst hhead
                simpa using hbu
            | succ k' =>
              have := hedges k' (by simp only [List.length_cons] at hk; omega)
              simpa using this
          · intro k hk
            cases k with
            | zero =>
              refine ⟨n + 1, by omega, ?_⟩
              simp [relaxRow, relaxCell, hru, hri, Nat.min_eq_right (le_of_lt hlt)]
            | succ k' =>
              have hk' : k' < path.length := by simp only [List.length_cons] at hk; omega
              obtain ⟨dk, hdk, hρk⟩ := hvals k' hk'
              obtain ⟨dk', hdk', hρk'⟩ := hle (path[k']'hk') t dk hρk
              refine ⟨dk', by omega, ?_⟩
              simpa using hρk'
        · have hd : d = n' := by omega
          rw [hd]
          exact (hinv i t n' hri).mono hle
  · exact (hinv v t d hv).mono hle

private theorem potential_relaxRow_lt (C : Classifier α T) {ρ : ReachabilityFunc C}
    (hinv : ReachInv C ρ) {u i : Fin C.size} (hbu : i ∈ C.backTrans u)
    (hchg : ∃ t : T, relaxCell (ρ i t) (ρ u t) ≠ ρ i t) :
    potential C (relaxRow C ρ u i) < potential C ρ := by
  have hinv' := reachInv_relaxRow C hinv hbu
  obtain ⟨t₀, ht₀⟩ := hchg
  have hcell_le : ∀ (j : Fin C.size) (t : T),
      cellWeight C (relaxRow C ρ u i j t) ≤ cellWeight C (ρ j t) := by
    intro j t
    dsimp only [relaxRow]
    split_ifs with hji
    · subst j
      cases hru : ρ u t with
      | none => simp [relaxCell]
      | some n =>
        cases hri : ρ i t with
        | none =>
          have hlt := (hinv' i t (n + 1) (by simp [relaxRow, relaxCell, hru, hri])).lt_size
          simp only [relaxCell, cellWeight]
          omega
        | some n' =>
          simp only [relaxCell, cellWeight]
          exact Nat.min_le_left _ _
    · exact le_rfl
  have ht₀_mem : t₀ ∈ nonErrTokens C := by
    cases hru : ρ u t₀ with
    | none => rw [hru] at ht₀; simp [relaxCell] at ht₀
    | some n => exact (hinv u t₀ n hru).mem_nonErrTokens
  have ht₀_lt : cellWeight C (relaxRow C ρ u i i t₀) < cellWeight C (ρ i t₀) := by
    simp only [relaxRow, ↓reduceIte]
    cases hru : ρ u t₀ with
    | none => rw [hru] at ht₀; simp [relaxCell] at ht₀
    | some n =>
      cases hri : ρ i t₀ with
      | none =>
        have hlt := (hinv' i t₀ (n + 1) (by simp [relaxRow, relaxCell, hru, hri])).lt_size
        simp only [relaxCell, cellWeight]
        omega
      | some n' =>
        rw [hru, hri] at ht₀
        simp only [relaxCell, ne_eq, Option.some.injEq] at ht₀
        simp only [relaxCell, cellWeight]
        omega
  unfold potential
  refine Finset.sum_lt_sum (fun j _ ↦ Finset.sum_le_sum fun t _ ↦ hcell_le j t) ?_
  refine ⟨i, Finset.mem_univ i, Finset.sum_lt_sum (fun t _ ↦ hcell_le i t) ?_⟩
  exact ⟨t₀, ht₀_mem, ht₀_lt⟩

/-- Worklist state `(ρ, U)` of `Def_comp_reachability`. -/
private structure ReachState (C : Classifier α T) where
  rho : ReachabilityFunc C
  unchecked : List (Fin C.size)
  inv : ReachInv C rho

/-- Relax all predecessors `i` in `preds ⊆ B(u)` against `u` (`Def_comp_reachability` inner
loop). -/
private noncomputable def relaxPreds (C : Classifier α T) (u : Fin C.size) :
    (preds : List (Fin C.size)) → (∀ i ∈ preds, i ∈ C.backTrans u) →
    ReachState C → ReachState C
  | [], _, st => st
  | i :: preds, hpreds, st =>
    let _ := Classical.propDecidable
    have hi : i ∈ C.backTrans u := hpreds i (List.mem_cons_self ..)
    let st₁ : ReachState C :=
      if ∃ t : T, relaxCell (st.rho i t) (st.rho u t) ≠ st.rho i t then
        { rho := relaxRow C st.rho u i
          unchecked := i :: st.unchecked
          inv := reachInv_relaxRow C st.inv hi }
      else
        st
    relaxPreds C u preds (fun j hj ↦ hpreds j (List.mem_cons_of_mem _ hj)) st₁

private theorem relaxPreds_props (C : Classifier α T) (u : Fin C.size)
    (preds : List (Fin C.size)) (hpreds : ∀ i ∈ preds, i ∈ C.backTrans u) (st : ReachState C) :
    let st' := relaxPreds C u preds hpreds st
    ReachLe C st'.rho st.rho ∧
    2 * potential C st'.rho + st'.unchecked.length ≤
      2 * potential C st.rho + st.unchecked.length ∧
    (∀ v, v ∈ st.unchecked → v ∈ st'.unchecked) ∧
    (∀ v, v ∉ st'.unchecked → st'.rho v = st.rho v) ∧
    (∀ i ∈ preds, ∀ t n, st.rho u t = some n → ∃ d ≤ n + 1, st'.rho i t = some d) := by
  induction preds generalizing st with
  | nil =>
    exact ⟨ReachLe.refl C st.rho, le_rfl, fun _ h ↦ h, fun _ _ ↦ rfl, fun _ h ↦ nomatch h⟩
  | cons i preds ih =>
    dsimp only [relaxPreds]
    have hi : i ∈ C.backTrans u := hpreds i (List.mem_cons_self ..)
    split_ifs with hchg
    · set st₁ : ReachState C :=
        { rho := relaxRow C st.rho u i
          unchecked := i :: st.unchecked
          inv := reachInv_relaxRow C st.inv hi }
      have hle₁ : ReachLe C st₁.rho st.rho := reachLe_relaxRow C st.rho u i
      have hpot₁ : potential C st₁.rho < potential C st.rho :=
        potential_relaxRow_lt C st.inv hi hchg
      have hlen₁ : st₁.unchecked.length = st.unchecked.length + 1 := rfl
      have hmeas₁ : 2 * potential C st₁.rho + st₁.unchecked.length ≤
          2 * potential C st.rho + st.unchecked.length := by
        omega
      obtain ⟨hle₂, hmeas₂, hsub₂, hunch₂, hdone₂⟩ :=
        ih (fun j hj ↦ hpreds j (List.mem_cons_of_mem _ hj)) st₁
      refine ⟨hle₂.trans hle₁, le_trans hmeas₂ hmeas₁,
        fun v hv ↦ hsub₂ v (List.mem_cons_of_mem _ hv), ?_, ?_⟩
      · intro v hv
        have hv1 : v ∉ i :: st.unchecked := fun h ↦ hv (hsub₂ v h)
        have hvi : v ≠ i := fun h ↦ hv1 (h ▸ List.mem_cons_self ..)
        rw [hunch₂ v hv]
        funext t
        simp [st₁, relaxRow, hvi]
      · intro j hj t n hru
        rcases List.mem_cons.1 hj with hji | hj'
        · subst j
          have h1 : ∃ d₁ ≤ n + 1, st₁.rho i t = some d₁ := by
            simp only [st₁, relaxRow, ↓reduceIte, hru]
            cases hri : st.rho i t with
            | none => exact ⟨n + 1, le_rfl, rfl⟩
            | some n' => exact ⟨min n' (n + 1), Nat.min_le_right _ _, rfl⟩
          obtain ⟨d₁, hd₁, hst₁⟩ := h1
          obtain ⟨d₂, hd₂, hst₂⟩ := hle₂ i t d₁ hst₁
          exact ⟨d₂, le_trans hd₂ hd₁, hst₂⟩
        · obtain ⟨nu, hnu_le, hru₁⟩ := hle₁ u t n hru
          obtain ⟨d, hd, hst₂⟩ := hdone₂ j hj' t nu hru₁
          exact ⟨d, by omega, hst₂⟩
    · obtain ⟨hle₂, hmeas₂, hsub₂, hunch₂, hdone₂⟩ :=
        ih (fun j hj ↦ hpreds j (List.mem_cons_of_mem _ hj)) st
      refine ⟨hle₂, hmeas₂, hsub₂, hunch₂, ?_⟩
      intro j hj t n hru
      rcases List.mem_cons.1 hj with hji | hj'
      · subst j
        have hno : relaxCell (st.rho i t) (st.rho u t) = st.rho i t := by
          by_contra hne
          exact hchg ⟨t, hne⟩
        rw [hru] at hno
        cases hri : st.rho i t with
        | none => rw [hri] at hno; simp [relaxCell] at hno
        | some n' =>
          rw [hri] at hno
          simp only [relaxCell, Option.some.injEq] at hno
          have hle_n : n' ≤ n + 1 := by omega
          obtain ⟨d, hd, hst₂⟩ := hle₂ i t n' hri
          exact ⟨d, le_trans hd hle_n, hst₂⟩
      · exact hdone₂ j hj' t n hru

/-- Worklist optimality invariant maintained across outer iterations of `Def_comp_reachability`. -/
private def WorklistInv (C : Classifier α T) (st : ReachState C) : Prop :=
  (∀ i : Fin C.size, C.token i ≠ C.errorToken → st.rho i (C.token i) = some 0) ∧
  (∀ u : Fin C.size, u ∉ st.unchecked → ∀ i ∈ C.backTrans u, ∀ t n,
    st.rho u t = some n → ∃ d ≤ n + 1, st.rho i t = some d)

/-- One outer iteration of `Def_comp_reachability`, popping `u` from `u :: rest`. -/
private noncomputable def reachStep (C : Classifier α T) (st : ReachState C)
    (u : Fin C.size) (rest : List (Fin C.size)) : ReachState C :=
  let st_pop : ReachState C := { rho := st.rho, unchecked := rest, inv := st.inv }
  let preds := (C.backTrans u).sort (· ≤ ·)
  relaxPreds C u preds (fun _ hi ↦ (Finset.mem_sort (· ≤ ·)).1 hi) st_pop

private theorem reachStep_measure (C : Classifier α T) (st : ReachState C)
    (u : Fin C.size) (rest : List (Fin C.size)) (hun : st.unchecked = u :: rest) :
    2 * potential C (reachStep C st u rest).rho + (reachStep C st u rest).unchecked.length <
      2 * potential C st.rho + st.unchecked.length := by
  let st_pop : ReachState C := { rho := st.rho, unchecked := rest, inv := st.inv }
  let preds := (C.backTrans u).sort (· ≤ ·)
  have hmeas := (relaxPreds_props C u preds (fun _ hi ↦ (Finset.mem_sort (· ≤ ·)).1 hi) st_pop).2.1
  have hrho : st_pop.rho = st.rho := rfl
  have hlen : st_pop.unchecked.length = rest.length := rfl
  rw [hrho, hlen] at hmeas
  change 2 * potential C (relaxPreds C u preds _ st_pop).rho +
      (relaxPreds C u preds _ st_pop).unchecked.length <
    2 * potential C st.rho + st.unchecked.length
  rw [hun, List.length_cons]
  omega

private theorem reachStep_worklistInv (C : Classifier α T) (st : ReachState C)
    (u : Fin C.size) (rest : List (Fin C.size)) (hun : st.unchecked = u :: rest)
    (hwinv : WorklistInv C st) :
    WorklistInv C (reachStep C st u rest) := by
  dsimp only [reachStep]
  set st_pop : ReachState C := { rho := st.rho, unchecked := rest, inv := st.inv }
  set preds := (C.backTrans u).sort (· ≤ ·)
  obtain ⟨hle, _, hsub, hunch, hdone⟩ :=
    relaxPreds_props C u preds (fun i hi ↦ (Finset.mem_sort (· ≤ ·)).1 hi) st_pop
  set st' := relaxPreds C u preds (fun i hi ↦ (Finset.mem_sort (· ≤ ·)).1 hi) st_pop
  refine ⟨?_, ?_⟩
  · intro i hne
    have h0 := hwinv.1 i hne
    obtain ⟨d, hd, hρ'⟩ := hle i (C.token i) 0 h0
    have hd0 : d = 0 := Nat.eq_zero_of_le_zero hd
    rwa [hd0] at hρ'
  · intro v hv i hiv t n hrv
    have hveq : st'.rho v = st.rho v := hunch v hv
    rw [hveq] at hrv
    by_cases hvu : v = u
    · subst hvu
      exact hdone i ((Finset.mem_sort (· ≤ ·)).2 hiv) t n hrv
    · have hv_notin_st : v ∉ st.unchecked := by
        rw [hun]
        intro hmem
        rcases List.mem_cons.1 hmem with rfl | hrest
        · exact hvu rfl
        · exact hv (hsub v hrest)
      obtain ⟨d, hd, hρi⟩ := hwinv.2 v hv_notin_st i hiv t n hrv
      obtain ⟨d', hd', hρi'⟩ := hle i t d hρi
      exact ⟨d', le_trans hd' hd, hρi'⟩

/-- Main worklist loop of `Def_comp_reachability`. -/
private noncomputable def reachLoop (C : Classifier α T) (st : ReachState C) :
    ReachState C :=
  match _hun : st.unchecked with
  | [] => st
  | u :: rest => reachLoop C (reachStep C st u rest)
termination_by 2 * potential C st.rho + st.unchecked.length
decreasing_by
  exact reachStep_measure C st u rest _hun

private theorem reachLoop_done (C : Classifier α T) (st : ReachState C)
    (hwinv : WorklistInv C st) :
    (reachLoop C st).unchecked = [] ∧ WorklistInv C (reachLoop C st) := by
  unfold reachLoop
  split
  · rename_i hnil
    exact ⟨hnil, hwinv⟩
  · rename_i u rest hun
    exact reachLoop_done C (reachStep C st u rest) (reachStep_worklistInv C st u rest hun hwinv)
termination_by 2 * potential C st.rho + st.unchecked.length
decreasing_by
  exact reachStep_measure C st _ _ ‹_›

/-- Initial reachability worklist state (`Def_comp_reachability`): `ρ(i) = { (t_i, 0) }` if
`t_i ≠ t_1` else `∅`, and `U = (0, …, ‖C‖ - 1)`. -/
private noncomputable def reachInit (C : Classifier α T) : ReachState C :=
  let _ := Classical.propDecidable
  let rho0 : ReachabilityFunc C := fun i t ↦
    if C.token i ≠ C.errorToken ∧ C.token i = t then some 0 else none
  { rho := rho0
    unchecked := List.finRange C.size
    inv := fun v t d hd ↦ by
      dsimp only [rho0] at hd
      split_ifs at hd with hcond
      simp only [Option.some.injEq] at hd
      subst hd
      refine ⟨[v], rfl, List.nodup_singleton v, rfl, ⟨v, rfl, hcond.2, hcond.2 ▸ hcond.1⟩,
        fun k hk ↦ by simp at hk, fun k hk ↦ ?_⟩
      cases k with
      | zero =>
        refine ⟨0, le_rfl, ?_⟩
        simp only [List.getElem_cons_zero, rho0]
        split_ifs
        rfl
      | succ k' => simp at hk }

/-- The optimal reachability function computed by `Def_comp_reachability`. -/
noncomputable def computeReachability (C : Classifier α T) : ReachabilityFunc C :=
  (reachLoop C (reachInit C)).rho

/-- Main correctness theorem for `Def_comp_reachability`: `C.computeReachability` satisfies
`IsOptimalReachability` (exact shortest-path distance from every state to every non-error token). -/
theorem computeReachability_isOptimal (C : Classifier α T) :
    C.IsOptimalReachability C.computeReachability := by
  have hwinv0 : WorklistInv C (reachInit C) := by
    refine ⟨fun i hne ↦ ?_, fun u hu ↦ absurd (List.mem_finRange u) hu⟩
    dsimp only [reachInit]
    simp only [hne, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
  obtain ⟨hdone, hwinvF⟩ := reachLoop_done C (reachInit C) hwinv0
  set stF := reachLoop C (reachInit C)
  have hcomplete : ∀ m (i : Fin C.size) (t : T), C.HasTokenPath i t m →
      ∃ d ≤ m, stF.rho i t = some d := by
    intro m
    induction m with
    | zero =>
      intro i t hp
      obtain ⟨hne, htok⟩ := (hasTokenPath_zero_iff C i t).1 hp
      rw [← htok]
      exact ⟨0, le_rfl, hwinvF.1 i (htok.symm ▸ hne)⟩
    | succ m ih =>
      intro i t hp
      obtain ⟨u, hbu, hpu⟩ := (hasTokenPath_succ_iff C i t m).1 hp
      obtain ⟨du, hdu, hρu⟩ := ih u t hpu
      have hu_not : u ∉ stF.unchecked := by rw [hdone]; simp
      obtain ⟨di, hdi, hρi⟩ := hwinvF.2 u hu_not i hbu t du hρu
      exact ⟨di, by omega, hρi⟩
  intro i t
  refine ⟨fun n hn ↦ ⟨(stF.inv i t n hn).hasTokenPath, fun m hm ↦ ?_⟩, fun hnone m hm ↦ ?_⟩
  · change stF.rho i t = some n at hn
    obtain ⟨d, hd, hρ⟩ := hcomplete m i t hm
    rw [hn, Option.some.injEq] at hρ
    omega
  · change stF.rho i t = none at hnone
    obtain ⟨d, _, hρ⟩ := hcomplete m i t hm
    rw [hnone] at hρ
    simp at hρ

end ReachabilityAlgorithm

section MinimizeWithReachability

/-- Initializing Hopcroft's algorithm with the optimal reachability function `computeReachability`
(Strategy 2 of `Sect_minimization`) produces the exact Myhill–Nerode equivalence `StateEquiv`. -/
theorem hopcroftPartition_reachability_sameBlock_iff (C : Classifier α T) (i j : Fin C.size) :
    (C.hopcroftPartition C.computeReachability).SameBlock i j ↔ C.StateEquiv i j :=
  hopcroftPartition_sameBlock_iff C C.computeReachability
    (fun _ _ h ↦ (computeReachability_isOptimal C).token_eq h)
    (fun _ _ h ↦ (computeReachability_isOptimal C).eq_of_stateEquiv h) i j

/-- Deterministic classifier minimized via Hopcroft's algorithm initialized with the optimal
reachability function `computeReachability` (Strategy 2 of `Sect_minimization`). -/
noncomputable def minimizeWithReachability (C : Classifier α T) : Classifier α T :=
  C.quotient (C.hopcroftPartition C.computeReachability)

/-- `C.minimizeWithReachability` is deterministic. -/
theorem isDeterministic_minimizeWithReachability (C : Classifier α T) :
    C.minimizeWithReachability.IsDeterministic :=
  isDeterministic_quotient C _

/-- `C.minimizeWithReachability` is well-formed. -/
theorem wellFormed_minimizeWithReachability (C : Classifier α T) :
    C.minimizeWithReachability.WellFormed :=
  wellFormed_quotient C _

/-- Correctness of Strategy 2 minimization: `C.minimizeWithReachability` classifies every word
identically to `C`. -/
theorem classify_minimizeWithReachability {C : Classifier α T} (hdet : C.IsDeterministic)
    (w : List α) : C.minimizeWithReachability.classify w = C.classify w :=
  classify_quotient hdet
    (isCongruence_hopcroftPartition C C.computeReachability
      (fun _ _ h ↦ (computeReachability_isOptimal C).token_eq h)
      (fun _ _ h ↦ (computeReachability_isOptimal C).eq_of_stateEquiv h)) w

/-- Both initialization strategies (`f(r) = t_r` and `f(r) = ρ*(r)`) produce minimal classifiers
of the exact same size. -/
theorem size_minimizeWithReachability (C : Classifier α T) :
    C.minimizeWithReachability.size = C.minimize.size := by
  have hcong2 : (C.hopcroftPartition C.computeReachability).IsCongruence :=
    isCongruence_hopcroftPartition C C.computeReachability
      (fun _ _ h ↦ (computeReachability_isOptimal C).token_eq h)
      (fun _ _ h ↦ (computeReachability_isOptimal C).eq_of_stateEquiv h)
  apply le_antisymm
  · set P₁ := C.hopcroftPartition C.token
    set P₂ := C.hopcroftPartition C.computeReachability
    rw [minimizeWithReachability, size_quotient, size_minimize]
    let f : Fin P₂.blocks.length → Fin P₁.blocks.length := fun k ↦ P₁.indexOf (P₂.blockMin k)
    have hinj : Function.Injective f := by
      intro k₁ k₂ hfk
      have hsame₁ : P₁.SameBlock (P₂.blockMin k₁) (P₂.blockMin k₂) :=
        (P₁.sameBlock_iff_indexOf_eq _ _).2 hfk
      have hst : C.StateEquiv (P₂.blockMin k₁) (P₂.blockMin k₂) :=
        (hopcroftPartition_token_sameBlock_iff C _ _).1 hsame₁
      have hsame₂ : P₂.SameBlock (P₂.blockMin k₁) (P₂.blockMin k₂) :=
        (hopcroftPartition_reachability_sameBlock_iff C _ _).2 hst
      have hidx := (P₂.sameBlock_iff_indexOf_eq _ _).1 hsame₂
      rw [(P₂.indexOf_eq_iff _ k₁).2 (P₂.blockMin_mem k₁),
        (P₂.indexOf_eq_iff _ k₂).2 (P₂.blockMin_mem k₂)] at hidx
      exact hidx
    have hcard := Fintype.card_le_of_injective f hinj
    simpa using hcard
  · rw [minimizeWithReachability, size_quotient]
    exact minimize_size_le_of_congruence C hcong2

end MinimizeWithReachability

end

end Classifier

end Papers.arxiv_2209_10313
