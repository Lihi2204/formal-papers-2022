module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Masanet, Pascal Moyal, "Perfect
   sampling of stochastic matching models with reneging", arXiv:2202.09341 (v2),
   https://arxiv.org/abs/2202.09341, DOI: https://doi.org/10.1017/apr.2023.62. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.Pi

import Mathlib.Tactic.FinCases

/-!
# Deterministic Patience Word-Profiles and Synchronizing Words (Section 4.3)

This module formalizes Section 4.3.1 and Section 4.3.2 (up to Theorem 3) of Masanet and Moyal
(`arXiv:2202.09341v2`): the finite word-profile buffer representation `(V ∪ {0})^p`, admissible and
compatible-only matching policies, synchronizing and strongly synchronizing words
(Definition 9), a concrete `P_4`, `p = 3` counterexample showing that Theorem 3 fails for
arbitrary Definition 6 admissible policies that inspect incompatible buffer entries, and the
repaired Theorem 3 for compatible-only admissible policies.

## Main declarations

* `Papers.arxiv_2202_09341.emptyBuffer`: the empty `p`-letter buffer `0_p`.
* `Papers.arxiv_2202_09341.IsValidWordPolicy`,
  `Papers.arxiv_2202_09341.CompatibleViewEq`,
  `Papers.arxiv_2202_09341.IsCompatibleOnlyPolicy`: admissible matching policies and
  compatible-only admissible policies.
* `Papers.arxiv_2202_09341.wordStep`, `Papers.arxiv_2202_09341.wordEval`: transition step
  `\tilde f^Φ` and iterated evaluation `W^Φ(x, w)`.
* `Papers.arxiv_2202_09341.IsSynchronizingWord`,
  `Papers.arxiv_2202_09341.IsStronglySynchronizing`: synchronizing and strongly synchronizing
  words (Definition 9).
* `Papers.arxiv_2202_09341.not_thm_sufficient_general_admissible`: explicit `(P_4, p = 3)`
  counterexample refuting Theorem 3 for arbitrary Definition 6 admissible policies.
* `Papers.arxiv_2202_09341.thm_sufficient`,
  `Papers.arxiv_2202_09341.wordEval_eq_emptyBuffer_of_isStronglySynchronizing`: repaired
  Theorem 3 for all compatible-only admissible policies.
* `Papers.arxiv_2202_09341.lcfm_replicate_isSynchronizingWord`,
  `Papers.arxiv_2202_09341.lcfm_replicate_even_isSynchronizingWord`,
  `Papers.arxiv_2202_09341.lcfm_nonStronglySync_isSynchronizingWord_p2`,
  `Papers.arxiv_2202_09341.not_lcfm_exists_sync_floor_three_halves`: formalization and `⌈3p/2⌉`
  parity repair of the `LCFM` synchronizing-word remark (Section 4.3.2, L928), with `(K_2, p = 1)`
  counterexample to `⌊3p/2⌋`.

## Source correspondence

* `Perfect_Sample_Matching_R2_2.tex`:
  * Definition 7 (L717-739): `emptyBuffer`, `wordStep`, `wordEval`.
  * Definition 8 (L749-754): `IsSynchronizingWord`.
  * Definition 9 (L773-778): `IsStronglySynchronizing`.
  * Theorem 3 (L780-793): `not_thm_sufficient_general_admissible`
    (counterexample for general Definition 6 admissible policies) and `thm_sufficient` (repaired
    theorem under `IsCompatibleOnlyPolicy`).
  * Prose remark on `LCFM` (L926-931): `lcfm_replicate_isSynchronizingWord`,
    `lcfm_replicate_even_isSynchronizingWord`, `lcfm_nonStronglySync_isSynchronizingWord_p2`, and
    `not_lcfm_exists_sync_floor_three_halves`.

## Formalization notes

* Theorem 3 (L780-793) is false as literally stated for general
  Definition 6 admissible policies (`not_thm_sufficient_general_admissible` on `P_4`, `p = 3`),
  because the proof assumes matching choices among newly arrived items in `v` cannot depend on the
  presence of incompatible items remaining from `u` in the buffer. Requiring
  `IsCompatibleOnlyPolicy` (which holds for `FCFM`, `LCFM`, `EDF`, `LDF`, and `ML`) repairs the
  theorem cleanly (`thm_sufficient`).
* The remark at `L928` asserts that `LCFM` admits synchronizing words of length `⌊3p/2⌋`. For
  `p = 1` on `K_2`, `⌊3·1/2⌋ = 1` yet no length-`1` word synchronizes `LCFM`
  (`not_lcfm_exists_sync_floor_three_halves`). The general synchronizing length is `⌈3p/2⌉`
  (`= p + (p + 1) / 2`, proved for all `G` and `p` via `lcfm_replicate_isSynchronizingWord`),
  which equals `3p/2` for even `p` (`lcfm_replicate_even_isSynchronizingWord`, witnessed on
  `(K_2, 2)` by the non-strongly-synchronizing length-`4` word `[1, 0, 0, 0]`).
-/

public section

namespace Papers.arxiv_2202_09341

section WordProfiles

variable {V : Type*}

/-- Empty `p`-slot buffer `0_p = (0, …, 0)`, represented by `none` at every slot `i : Fin p`. -/
@[expose] def emptyBuffer (V : Type*) (p : ℕ) : Fin p → Option V :=
  fun _ ↦ none

/-- Evaluation of `emptyBuffer` at any slot. -/
@[simp]
theorem emptyBuffer_apply (V : Type*) (p : ℕ) (i : Fin p) :
    emptyBuffer V p i = none := by
  rfl

/-- Equivalence on buffer profiles relative to an incoming class `v : V` and compatibility graph
`G`: `x` and `y` expose the exact same compatible items in the exact same buffer slots. -/
def CompatibleViewEq (G : SimpleGraph V) {p : ℕ} (v : V) (x y : Fin p → Option V) : Prop :=
  ∀ i : Fin p, ((∃ u : V, x i = some u ∧ G.Adj u v) ∨ (∃ u : V, y i = some u ∧ G.Adj u v)) →
    x i = y i

/-- Definitional unfolding of `CompatibleViewEq`. -/
theorem compatibleViewEq_def (G : SimpleGraph V) {p : ℕ} (v : V) (x y : Fin p → Option V) :
    CompatibleViewEq G v x y =
      ∀ i : Fin p, ((∃ u : V, x i = some u ∧ G.Adj u v) ∨ (∃ u : V, y i = some u ∧ G.Adj u v)) →
        x i = y i := by
  rfl

/-- An admissible word-profile matching policy (`def:admissible`, `subsec:detpatience`): returns a
buffer index containing a compatible item whenever one exists, and `none` otherwise. -/
def IsValidWordPolicy (G : SimpleGraph V) (p : ℕ)
    (Φ : (Fin p → Option V) → V → Option (Fin p)) : Prop :=
  ∀ (x : Fin p → Option V) (v : V),
    (∀ idx : Fin p, Φ x v = some idx → ∃ u : V, x idx = some u ∧ G.Adj u v) ∧
      (Φ x v = none → ∀ (idx : Fin p) (u : V), x idx = some u → ¬ G.Adj u v)

/-- Definitional unfolding of `IsValidWordPolicy`. -/
theorem isValidWordPolicy_def (G : SimpleGraph V) (p : ℕ)
    (Φ : (Fin p → Option V) → V → Option (Fin p)) :
    IsValidWordPolicy G p Φ =
      ∀ (x : Fin p → Option V) (v : V),
        (∀ idx : Fin p, Φ x v = some idx → ∃ u : V, x idx = some u ∧ G.Adj u v) ∧
          (Φ x v = none → ∀ (idx : Fin p) (u : V), x idx = some u → ¬ G.Adj u v) := by
  rfl

/-- Compatible-only admissibility condition: the match choice `Φ x v` depends only on the
compatible entries of `x` relative to `v` (`CompatibleViewEq G v x y`). Satisfied by `FCFM`,
`LCFM`, `EDF`, `LDF`, and `ML`. -/
def IsCompatibleOnlyPolicy (G : SimpleGraph V) (p : ℕ)
    (Φ : (Fin p → Option V) → V → Option (Fin p)) : Prop :=
  ∀ (x y : Fin p → Option V) (v : V), CompatibleViewEq G v x y → Φ x v = Φ y v

/-- Definitional unfolding of `IsCompatibleOnlyPolicy`. -/
theorem isCompatibleOnlyPolicy_def (G : SimpleGraph V) (p : ℕ)
    (Φ : (Fin p → Option V) → V → Option (Fin p)) :
    IsCompatibleOnlyPolicy G p Φ =
      ∀ (x y : Fin p → Option V) (v : V), CompatibleViewEq G v x y → Φ x v = Φ y v := by
  rfl

/-- One-step word-profile transition `\tilde f^Φ(x, v)` (`subsec:detpatience`, L738-739): matches
`v` with `Φ x v` if `some idx` (erasing slot `idx` and discarding `v`), otherwise appends `some v`
at the end, and expires slot `0` by shifting left by one position. -/
@[expose] def wordStep {p : ℕ} (Φ : (Fin p → Option V) → V → Option (Fin p))
    (x : Fin p → Option V) (v : V) : Fin p → Option V :=
  let x' : Fin p → Option V := match Φ x v with
    | some idx => fun i ↦ if i = idx then none else x i
    | none => x
  let tail : Option V := match Φ x v with
    | some _ => none
    | none => some v
  fun i ↦ if h : i.1 + 1 < p then x' ⟨i.1 + 1, h⟩ else tail

/-- Definitional unfolding of `wordStep`. -/
theorem wordStep_def {p : ℕ} (Φ : (Fin p → Option V) → V → Option (Fin p))
    (x : Fin p → Option V) (v : V) :
    wordStep Φ x v =
      let x' : Fin p → Option V := match Φ x v with
        | some idx => fun i ↦ if i = idx then none else x i
        | none => x
      let tail : Option V := match Φ x v with
        | some _ => none
        | none => some v
      fun i ↦ if h : i.1 + 1 < p then x' ⟨i.1 + 1, h⟩ else tail := by
  rfl

/-- Iterated evaluation `W^Φ(x, w)` of a word `w : List V` from initial word-profile `x`. -/
@[expose] def wordEval {p : ℕ} (Φ : (Fin p → Option V) → V → Option (Fin p))
    (x : Fin p → Option V) (w : List V) : Fin p → Option V :=
  w.foldl (wordStep Φ) x

/-- Evaluation on the empty word returns the initial buffer. -/
@[simp]
theorem wordEval_nil {p : ℕ} (Φ : (Fin p → Option V) → V → Option (Fin p))
    (x : Fin p → Option V) :
    wordEval Φ x [] = x := by
  rfl

/-- Evaluation on `a :: w` takes one step with `a` and then evaluates `w`. -/
@[simp]
theorem wordEval_cons {p : ℕ} (Φ : (Fin p → Option V) → V → Option (Fin p))
    (x : Fin p → Option V) (a : V) (w : List V) :
    wordEval Φ x (a :: w) = wordEval Φ (wordStep Φ x a) w := by
  rfl

/-- Cocycle concatenation law for `wordEval`. -/
theorem wordEval_append {p : ℕ} (Φ : (Fin p → Option V) → V → Option (Fin p))
    (x : Fin p → Option V) (u v : List V) :
    wordEval Φ x (u ++ v) = wordEval Φ (wordEval Φ x u) v := by
  simp only [wordEval, List.foldl_append]

/-- Reachability of a word-profile from the empty buffer `0_p`. -/
def IsReachableBuffer {p : ℕ} (Φ : (Fin p → Option V) → V → Option (Fin p))
    (x : Fin p → Option V) : Prop :=
  ∃ w : List V, wordEval Φ (emptyBuffer V p) w = x

/-- A word `w : List V` is synchronizing for `Φ` if `W^Φ(x, w)` is independent of `x`
(`subsec:detpatience`, L749-754). -/
def IsSynchronizingWord {p : ℕ} (Φ : (Fin p → Option V) → V → Option (Fin p))
    (w : List V) : Prop :=
  ∃ z : Fin p → Option V, ∀ x : Fin p → Option V, wordEval Φ x w = z

/-- Definitional unfolding of `IsSynchronizingWord`. -/
@[simp]
theorem isSynchronizingWord_iff {p : ℕ} (Φ : (Fin p → Option V) → V → Option (Fin p))
    (w : List V) :
    IsSynchronizingWord Φ w ↔ ∃ z : Fin p → Option V, ∀ x : Fin p → Option V, wordEval Φ x w = z :=
  by rfl

/-- Strong synchronization condition (Definition 9, L773-778): `w` has length `2 * p` and
for all `i ∈ ⟦0, p - 1⟧` and `j ∈ ⟦0, i⟧`, `w[i]` and `w[p + j]` are not adjacent in `G`. -/
def IsStronglySynchronizing (G : SimpleGraph V) (p : ℕ) (w : List V) : Prop :=
  w.length = 2 * p ∧
    ∀ (i : Fin p) (j : Fin (i.1 + 1)) (hi : i.1 < w.length) (hj : p + j.1 < w.length),
      ¬ G.Adj w[i.1] w[p + j.1]

/-- Equivalence characterization for `IsStronglySynchronizing`. -/
@[simp]
theorem isStronglySynchronizing_iff (G : SimpleGraph V) (p : ℕ) (w : List V) :
    IsStronglySynchronizing G p w ↔
      w.length = 2 * p ∧
        ∀ (i : Fin p) (j : Fin (i.1 + 1)) (hi : i.1 < w.length) (hj : p + j.1 < w.length),
          ¬ G.Adj w[i.1] w[p + j.1] := by
  rfl

end WordProfiles

section RepairedTheorem3

variable {V : Type*}

private lemma wordEval_take_prefix_invariant {p : ℕ}
    (Φ : (Fin p → Option V) → V → Option (Fin p))
    (x : Fin p → Option V) (u : List V) (hu : u.length = p) :
    ∀ k : ℕ, k ≤ p →
      ∀ i : Fin p, p ≤ i.1 + k →
        ∀ hi_len : i.1 + k - p < u.length,
          wordEval Φ x (u.take k) i = some u[i.1 + k - p] ∨
            wordEval Φ x (u.take k) i = none := by
  intro k hk
  induction k with
  | zero =>
    intro i hi _
    have hfalse : False := by omega
    exact hfalse.elim
  | succ k ih =>
    intro i hi hi_len
    have hk_lt : k < u.length := by omega
    have htake : u.take (k + 1) = u.take k ++ [u[k]] := List.take_succ_eq_append_getElem hk_lt
    rw [htake, wordEval_append, wordEval_cons, wordEval_nil]
    set y := wordEval Φ x (u.take k)
    rw [wordStep_def]
    dsimp only
    split_ifs with hlt
    · have hi' : p ≤ (i.1 + 1) + k := by omega
      have hi'_len : (i.1 + 1) + k - p < u.length := by omega
      have hidx_eq : i.1 + (k + 1) - p = (i.1 + 1) + k - p := by omega
      rcases ih (by omega) ⟨i.1 + 1, hlt⟩ hi' hi'_len with hsome | hnone
      · cases hphi : Φ y u[k] with
        | none =>
          left
          simpa [hidx_eq] using hsome
        | some m =>
          by_cases hm : (⟨i.1 + 1, hlt⟩ : Fin p) = m
          · right; simp [hm]
          · left
            simpa [hm, hidx_eq] using hsome
      · cases hphi : Φ y u[k] with
        | none =>
          right; simpa using hnone
        | some m =>
          right
          by_cases hm : (⟨i.1 + 1, hlt⟩ : Fin p) = m <;> simp [hm, hnone]
    · have hik : i.1 + (k + 1) - p = k := by omega
      simp_rw [hik]
      cases hphi : Φ y u[k] with
      | none => left; simp
      | some m => right; simp

private lemma wordEval_prefix_slots {G : SimpleGraph V} {p : ℕ}
    (Φ : (Fin p → Option V) → V → Option (Fin p))
    (hcompat : IsCompatibleOnlyPolicy G p Φ)
    (w : List V) (hs : IsStronglySynchronizing G p w)
    (x : Fin p → Option V) :
    ∀ m : ℕ, m ≤ p →
      ∀ i : Fin p,
        (∀ _him : i.1 + m < p, ∀ _him_len : i.1 + m < w.length,
          (wordEval Φ (wordEval Φ x (w.take p)) ((w.drop p).take m) i = some w[i.1 + m] ∨
            wordEval Φ (wordEval Φ x (w.take p)) ((w.drop p).take m) i = none) ∧
          wordEval Φ (emptyBuffer V p) ((w.drop p).take m) i = none) ∧
        (p ≤ i.1 + m →
          wordEval Φ (wordEval Φ x (w.take p)) ((w.drop p).take m) i =
            wordEval Φ (emptyBuffer V p) ((w.drop p).take m) i) := by
  have hw_len : w.length = 2 * p := hs.1
  have hu_len : (w.take p).length = p := by
    simp only [List.length_take, hw_len]
    omega
  intro m hm
  induction m with
  | zero =>
    intro i
    simp only [Nat.add_zero, List.take_zero, wordEval_nil]
    refine ⟨fun _ hi_len ↦ ⟨?_, rfl⟩, fun hle ↦ (not_le_of_gt i.2 hle).elim⟩
    have hinv := wordEval_take_prefix_invariant Φ x (w.take p) hu_len p le_rfl i (by omega)
      (by omega)
    rw [List.take_take, min_self] at hinv
    simpa [List.getElem_take] using hinv
  | succ m ih =>
    have hm_lt : m < (w.drop p).length := by simp [hw_len]; omega
    have hpm_lt : p + m < w.length := by omega
    have htake : (w.drop p).take (m + 1) = (w.drop p).take m ++ [(w.drop p)[m]] :=
      List.take_succ_eq_append_getElem hm_lt
    have hv_eq : (w.drop p)[m] = w[p + m] := by simp
    set y₁ := wordEval Φ (wordEval Φ x (w.take p)) ((w.drop p).take m)
    set y₂ := wordEval Φ (emptyBuffer V p) ((w.drop p).take m)
    have hview : CompatibleViewEq G w[p + m] y₁ y₂ := by
      intro j hj
      by_cases hjm : j.1 + m < p
      · have hjm_len : j.1 + m < w.length := by omega
        obtain ⟨hy1_or, hj2⟩ := (ih (by omega) j).1 hjm hjm_len
        rcases hy1_or with hy1_some | hy1_none
        · have hnoadj : ¬ G.Adj w[j.1 + m] w[p + m] :=
            hs.2 ⟨j.1 + m, hjm⟩ ⟨m, Nat.lt_succ_of_le (Nat.le_add_left _ _)⟩ hjm_len hpm_lt
          exfalso
          rcases hj with ⟨u, hu, hadj⟩ | ⟨u, hu, hadj⟩
          · rw [hy1_some, Option.some.injEq] at hu
            subst hu
            exact hnoadj hadj
          · rw [hj2] at hu
            simp at hu
        · exact hy1_none.trans hj2.symm
      · exact (ih (by omega) j).2 (not_lt.mp hjm)
    have hphi_eq : Φ y₁ w[p + m] = Φ y₂ w[p + m] := hcompat y₁ y₂ w[p + m] hview
    have hstep_eq : ∀ s : Fin p,
        wordEval Φ (wordEval Φ x (w.take p)) ((w.drop p).take (m + 1)) s =
          wordStep Φ y₁ w[p + m] s ∧
        wordEval Φ (emptyBuffer V p) ((w.drop p).take (m + 1)) s =
          wordStep Φ y₂ w[p + m] s := fun _ ↦ by
      rw [htake, wordEval_append, wordEval_append, wordEval_cons, wordEval_cons, wordEval_nil,
        wordEval_nil, hv_eq]
      exact ⟨rfl, rfl⟩
    intro i
    rw [(hstep_eq i).1, (hstep_eq i).2]
    constructor
    · intro him him_len
      have hlt : i.1 + 1 < p := by omega
      have hidx_eq : (⟨i.1 + 1, hlt⟩ : Fin p).1 + m < p := by dsimp; omega
      have hidx_len : (⟨i.1 + 1, hlt⟩ : Fin p).1 + m < w.length := by dsimp; omega
      obtain ⟨hj1, hj2⟩ := (ih (by omega) ⟨i.1 + 1, hlt⟩).1 hidx_eq hidx_len
      refine ⟨?_, ?_⟩
      · rw [wordStep_def]
        dsimp only
        simp only [hlt, ↓reduceDIte]
        cases hphi : Φ y₁ w[p + m] with
        | none =>
          simpa [Nat.add_assoc, Nat.add_comm 1 m] using hj1
        | some idx =>
          by_cases hmi : (⟨i.1 + 1, hlt⟩ : Fin p) = idx
          · right; simp [hmi]
          · simpa [hmi, Nat.add_assoc, Nat.add_comm 1 m] using hj1
      · rw [wordStep_def]
        dsimp only
        simp only [hlt, ↓reduceDIte]
        cases hphi2 : Φ y₂ w[p + m] with
        | none => simpa using hj2
        | some idx =>
          by_cases hmi : (⟨i.1 + 1, hlt⟩ : Fin p) = idx <;> simp [hmi, hj2]
    · intro him
      rw [wordStep_def, wordStep_def]
      dsimp only
      split_ifs with hlt
      · have hidx_eq : p ≤ (⟨i.1 + 1, hlt⟩ : Fin p).1 + m := by dsimp; omega
        have heq_sub := (ih (by omega) ⟨i.1 + 1, hlt⟩).2 hidx_eq
        rw [← hphi_eq]
        cases hphi1 : Φ y₁ w[p + m] with
        | none => simpa using heq_sub
        | some idx =>
          by_cases hmi : (⟨i.1 + 1, hlt⟩ : Fin p) = idx <;> simp [hmi, heq_sub]
      · rw [← hphi_eq]

/-- **Repaired Theorem 3 (`arXiv:2202.09341v2`)**: for any simple graph `G`,
patience `p : ℕ`, compatible-only admissible matching policy `Φ`, and strongly synchronizing word
`w` of length `2 * p`, feeding `w` from any initial buffer `x` yields the same state as feeding `w`
from the empty buffer `0_p` (and equals `W^Φ(0_p, w.drop p)`). -/
theorem wordEval_eq_emptyBuffer_of_isStronglySynchronizing {G : SimpleGraph V} {p : ℕ}
    {Φ : (Fin p → Option V) → V → Option (Fin p)}
    (hcompat : IsCompatibleOnlyPolicy G p Φ)
    {w : List V} (hs : IsStronglySynchronizing G p w) (x : Fin p → Option V) :
    wordEval Φ x w = wordEval Φ (emptyBuffer V p) (w.drop p) := by
  have hsplit : w = w.take p ++ w.drop p := (List.take_append_drop p w).symm
  have hw_len : w.length = 2 * p := hs.1
  have hdrop : (w.drop p).take p = w.drop p := by
    apply List.take_of_length_le
    simp only [List.length_drop, hw_len]
    omega
  conv_lhs => rw [hsplit, wordEval_append, ← hdrop]
  funext i
  have hres := (wordEval_prefix_slots Φ hcompat w hs x p le_rfl i).2 (by omega)
  rw [hdrop] at hres ⊢
  exact hres

/-- Under `IsCompatibleOnlyPolicy G p Φ`, every strongly synchronizing word `w` is a synchronizing
word (`IsSynchronizingWord Φ w`). -/
theorem thm_sufficient {G : SimpleGraph V} {p : ℕ}
    {Φ : (Fin p → Option V) → V → Option (Fin p)}
    (hcompat : IsCompatibleOnlyPolicy G p Φ)
    {w : List V} (hs : IsStronglySynchronizing G p w) :
    IsSynchronizingWord Φ w := by
  refine ⟨wordEval Φ (emptyBuffer V p) (w.drop p), fun x ↦ ?_⟩
  exact wordEval_eq_emptyBuffer_of_isStronglySynchronizing hcompat hs x

end RepairedTheorem3

section P4Counterexample

/-- Path graph `P_4` on vertices `Fin 4` with edges `0 - 1 - 2 - 3`. -/
@[expose] def p4Graph : SimpleGraph (Fin 4) where
  Adj a b := (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨
    (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) ∨
    (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2)
  symm := ⟨fun _ _ h ↦ by rcases h with h | h | h | h | h | h <;> simp [h]⟩
  loopless := ⟨fun a h ↦ by fin_cases a <;> simp at h⟩

/-- Decidable adjacency for `p4Graph`. -/
scoped instance instDecidableRelP4GraphAdj : DecidableRel p4Graph.Adj := fun a b ↦
  decidable_of_iff
    ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨
      (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) ∨
      (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2))
    Iff.rfl

/-- First compatible index in `Fin p` (the `FCFM` matching rule). -/
@[expose] def fcfmWordPolicy {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℕ)
    (x : Fin p → Option V) (v : V) : Option (Fin p) :=
  (List.finRange p).find? fun i : Fin p ↦
    match x i with
    | some u => decide (G.Adj u v)
    | none => false

/-- Definitional unfolding of `fcfmWordPolicy`. -/
theorem fcfmWordPolicy_def {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℕ)
    (x : Fin p → Option V) (v : V) :
    fcfmWordPolicy G p x v =
      (List.finRange p).find? fun i : Fin p ↦
        match x i with
        | some u => decide (G.Adj u v)
        | none => false :=
  rfl

/-- Last compatible index in `Fin p` (the `LCFM` matching rule). -/
@[expose] def lcfmWordPolicy {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℕ)
    (x : Fin p → Option V) (v : V) : Option (Fin p) :=
  (List.finRange p).reverse.find? fun i : Fin p ↦
    match x i with
    | some u => decide (G.Adj u v)
    | none => false

/-- Definitional unfolding of `lcfmWordPolicy`. -/
theorem lcfmWordPolicy_def {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℕ)
    (x : Fin p → Option V) (v : V) :
    lcfmWordPolicy G p x v =
      (List.finRange p).reverse.find? fun i : Fin p ↦
        match x i with
        | some u => decide (G.Adj u v)
        | none => false :=
  rfl

/-- Distinguished state `(some 3, some 0, some 0)` on `Fin 3 → Option (Fin 4)`. -/
@[expose] def p4TrapBuffer : Fin 3 → Option (Fin 4)
  | 0 => some 3
  | 1 => some 0
  | 2 => some 0

/-- Admissible policy on `(p4Graph, p = 3)` that returns `some 1` on `(p4TrapBuffer, 1)` and
otherwise uses the last compatible slot `lcfmWordPolicy`. -/
@[expose] def p4CounterPolicy (x : Fin 3 → Option (Fin 4)) (v : Fin 4) : Option (Fin 3) :=
  if x 0 = some 3 ∧ x 1 = some 0 ∧ x 2 = some 0 ∧ v = 1 then some 1
  else lcfmWordPolicy p4Graph 3 x v

/-- Counterexample strongly synchronizing word `w = [0, 0, 3, 0, 0, 1]` on `(P_4, p = 3)`. -/
@[expose] def p4CounterWord : List (Fin 4) := [0, 0, 3, 0, 0, 1]

private lemma isValidWordPolicy_lcfm {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj] (p : ℕ) :
    IsValidWordPolicy G p (lcfmWordPolicy G p) := by
  intro x v
  unfold lcfmWordPolicy
  cases h : (List.finRange p).reverse.find? (fun i : Fin p ↦
      match x i with
      | some u => decide (G.Adj u v)
      | none => false) with
  | none =>
    refine ⟨fun _ he ↦ (by simp at he), fun _ idx u hx hadj ↦ ?_⟩
    have hnot := List.find?_eq_none.mp h idx (by simp)
    simp only [hx, decide_eq_true_eq] at hnot
    exact absurd hadj (by simp [hnot])
  | some k =>
    refine ⟨fun idx hidx ↦ ?_, fun hnone ↦ (by simp at hnone)⟩
    have hk := List.find?_some h
    cases hidx
    cases hxk : x k with
    | none => simp [hxk] at hk
    | some u => exact ⟨u, rfl, by simpa [hxk] using hk⟩

/-- `p4CounterPolicy` is a valid Definition 6 admissible matching policy on `(p4Graph, 3)`. -/
theorem isValidWordPolicy_p4CounterPolicy :
    IsValidWordPolicy p4Graph 3 p4CounterPolicy := by
  intro x v
  by_cases hc : x 0 = some 3 ∧ x 1 = some 0 ∧ x 2 = some 0 ∧ v = 1
  · rcases hc with ⟨h0, h1, h2, hv⟩
    subst hv
    simp only [p4CounterPolicy, h0, h1, h2, and_self, ↓reduceIte]
    refine ⟨fun idx hidx ↦ ?_, fun hnone ↦ (by simp at hnone)⟩
    cases hidx
    exact ⟨0, h1, by decide⟩
  · simp only [p4CounterPolicy, hc, ↓reduceIte]
    exact isValidWordPolicy_lcfm 3 x v

/-- `p4CounterWord` is strongly synchronizing for `(p4Graph, 3)`. -/
theorem isStronglySynchronizing_p4CounterWord :
    IsStronglySynchronizing p4Graph 3 p4CounterWord := by
  refine ⟨rfl, fun i j hi hj ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> decide +revert

private lemma wordEval_p4_empty_neq_two :
    wordEval p4CounterPolicy (emptyBuffer (Fin 4) 3) p4CounterWord ≠
      wordEval p4CounterPolicy (wordStep p4CounterPolicy (emptyBuffer (Fin 4) 3) 2)
        p4CounterWord := by
  intro h
  have h1 : wordEval p4CounterPolicy (emptyBuffer (Fin 4) 3) p4CounterWord 1 =
      wordEval p4CounterPolicy (wordStep p4CounterPolicy (emptyBuffer (Fin 4) 3) 2)
        p4CounterWord 1 := congr_fun h 1
  have hv1 : wordEval p4CounterPolicy (emptyBuffer (Fin 4) 3) p4CounterWord 1 ≠
      wordEval p4CounterPolicy (wordStep p4CounterPolicy (emptyBuffer (Fin 4) 3) 2)
        p4CounterWord 1 := by
    decide
  exact hv1 h1

/-- **Refutation of literal Theorem 3 for general Definition 6 admissible
policies**: on `(P_4, p = 3)`, `p4CounterPolicy` is admissible (`isValidWordPolicy_p4CounterPolicy`)
and `p4CounterWord` is strongly synchronizing (`isStronglySynchronizing_p4CounterWord`), yet
`p4CounterWord` produces distinct final buffers from the two reachable initial buffers `emptyBuffer`
and `wordStep p4CounterPolicy (emptyBuffer (Fin 4) 3) 2` (so it is not synchronizing even on
reachable states). -/
theorem not_thm_sufficient_general_admissible :
    IsValidWordPolicy p4Graph 3 p4CounterPolicy ∧
      IsStronglySynchronizing p4Graph 3 p4CounterWord ∧
      ∃ x₁ x₂ : Fin 3 → Option (Fin 4),
        IsReachableBuffer p4CounterPolicy x₁ ∧
        IsReachableBuffer p4CounterPolicy x₂ ∧
        wordEval p4CounterPolicy x₁ p4CounterWord ≠ wordEval p4CounterPolicy x₂ p4CounterWord ∧
        ¬ IsSynchronizingWord p4CounterPolicy p4CounterWord := by
  refine ⟨isValidWordPolicy_p4CounterPolicy, isStronglySynchronizing_p4CounterWord,
    emptyBuffer (Fin 4) 3, wordStep p4CounterPolicy (emptyBuffer (Fin 4) 3) 2,
    ⟨[], rfl⟩, ⟨[2], rfl⟩, wordEval_p4_empty_neq_two, ?_⟩
  rintro ⟨z, hz⟩
  exact wordEval_p4_empty_neq_two ((hz _).trans (hz _).symm)

end P4Counterexample

section LCFMSynchronizingRemark

private lemma lcfmWordPolicy_eq_none_iff {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {p : ℕ} (x : Fin p → Option V) (v : V) :
    lcfmWordPolicy G p x v = none ↔
      ∀ (i : Fin p) (u : V), x i = some u → ¬ G.Adj u v := by
  rw [lcfmWordPolicy_def]
  simp only [List.find?_eq_none, List.mem_reverse, List.mem_finRange, true_implies]
  constructor
  · intro h i u hxi hadj
    have hi := h i
    simp [hxi, hadj] at hi
  · intro h i
    cases hxi : x i with
    | none => simp
    | some u => simp [h i u hxi]

private lemma lcfmWordPolicy_some_spec {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {p : ℕ} (x : Fin p → Option V) (v : V) (idx : Fin p)
    (h : lcfmWordPolicy G p x v = some idx) :
    (∃ u : V, x idx = some u ∧ G.Adj u v) ∧
      ∀ (j : Fin p), idx.1 < j.1 → ∀ u : V, x j = some u → ¬ G.Adj u v := by
  rw [lcfmWordPolicy_def] at h
  obtain ⟨hpred, k, hk, hget, hbefore⟩ := List.find?_eq_some_iff_getElem.mp h
  have hlen : (List.finRange p).length = p := List.length_finRange
  have hrev_len : (List.finRange p).reverse.length = p := by simp
  have hidx_val : idx.1 = p - 1 - k := by
    have hk_lt : k < (List.finRange p).reverse.length := hk
    have h1 := congrArg Fin.val hget
    rw [List.getElem_reverse] at h1
    simp only [List.length_finRange, List.getElem_finRange] at h1
    exact h1.symm
  constructor
  · cases hxi : x idx with
    | none => simp [hxi] at hpred
    | some u => exact ⟨u, rfl, by simpa [hxi] using hpred⟩
  · intro j hj u hxj hadj
    let k' : ℕ := p - 1 - j.1
    have hk'_lt : k' < k := by dsimp [k']; omega
    have hbk := hbefore k' hk'_lt
    have hk'_get : (List.finRange p).reverse[k']'(by rw [hrev_len]; dsimp [k']; omega) = j := by
      ext
      rw [List.getElem_reverse]
      simp only [List.length_finRange, List.getElem_finRange]
      dsimp [k']
      omega
    rw [hk'_get] at hbk
    simp [hxj, hadj] at hbk

private lemma lcfm_replicate_compat_bound {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {p : ℕ} (v₀ : V) (x : Fin p → Option V) :
    ∀ (m : ℕ) (i : Fin p) (u : V),
      wordEval (lcfmWordPolicy G p) x (List.replicate m v₀) i = some u →
      G.Adj u v₀ → i.1 + 2 * m < p := by
  intro m
  induction m with
  | zero =>
    intro i _ _ _
    exact i.2
  | succ m ih =>
    rw [List.replicate_succ', wordEval_append, wordEval_cons, wordEval_nil]
    set y := wordEval (lcfmWordPolicy G p) x (List.replicate m v₀)
    intro i u hi hadj
    rw [wordStep_def] at hi
    dsimp only at hi
    split_ifs at hi with hlt
    · cases hphi : lcfmWordPolicy G p y v₀ with
      | none =>
        rw [hphi] at hi
        exact absurd hadj ((lcfmWordPolicy_eq_none_iff G y v₀).mp hphi ⟨i.1 + 1, hlt⟩ u hi)
      | some idx =>
        rw [hphi] at hi
        dsimp only at hi
        by_cases hidx : (⟨i.1 + 1, hlt⟩ : Fin p) = idx
        · simp [hidx] at hi
        · simp only [hidx, ↓reduceIte] at hi
          obtain ⟨⟨u_idx, hx_idx, hadj_idx⟩, hmax⟩ := lcfmWordPolicy_some_spec G y v₀ idx hphi
          have hj_le : i.1 + 1 ≤ idx.1 := by
            by_contra hgt
            exact absurd hadj (hmax ⟨i.1 + 1, hlt⟩ (Nat.lt_of_not_le hgt) u hi)
          have hj_lt : i.1 + 1 < idx.1 :=
            lt_of_le_of_ne hj_le fun heq ↦ hidx (Fin.ext heq)
          have hrec := ih idx u_idx hx_idx hadj_idx
          omega
    · cases hphi : lcfmWordPolicy G p y v₀ with
      | none =>
        rw [hphi] at hi
        rw [Option.some.injEq] at hi
        subst hi
        exact absurd hadj (G.loopless.irrefl v₀)
      | some idx =>
        rw [hphi] at hi
        cases hi

private lemma lcfm_noCompat_step {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {p : ℕ} (v₀ : V) {z : Fin p → Option V}
    (hz : ∀ (i : Fin p) (u : V), z i = some u → ¬ G.Adj u v₀) :
    ∀ (i : Fin p) (u : V), wordStep (lcfmWordPolicy G p) z v₀ i = some u → ¬ G.Adj u v₀ := by
  have hnone : lcfmWordPolicy G p z v₀ = none := (lcfmWordPolicy_eq_none_iff G z v₀).mpr hz
  intro i u hi
  rw [wordStep_def, hnone] at hi
  dsimp only at hi
  split_ifs at hi with hlt
  · exact hz ⟨i.1 + 1, hlt⟩ u hi
  · rw [Option.some.injEq] at hi
    subst hi
    exact G.loopless.irrefl v₀

private lemma lcfm_noCompat_replicate {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {p : ℕ} (v₀ : V) :
    ∀ (r : ℕ) (z : Fin p → Option V),
      (∀ (i : Fin p) (u : V), z i = some u → ¬ G.Adj u v₀) →
      ∀ (i : Fin p) (u : V),
        wordEval (lcfmWordPolicy G p) z (List.replicate r v₀) i = some u → ¬ G.Adj u v₀ := by
  intro r
  induction r with
  | zero =>
    intro z hz i u hu
    exact hz i u hu
  | succ r ih =>
    intro z hz
    rw [List.replicate_succ, wordEval_cons]
    exact ih (wordStep (lcfmWordPolicy G p) z v₀) (lcfm_noCompat_step G v₀ hz)

private lemma lcfm_noCompat_replicate_eq {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {p : ℕ} (v₀ : V) :
    ∀ (r : ℕ) (z : Fin p → Option V),
      (∀ (i : Fin p) (u : V), z i = some u → ¬ G.Adj u v₀) →
      ∀ i : Fin p, p ≤ i.1 + r →
        wordEval (lcfmWordPolicy G p) z (List.replicate r v₀) i = some v₀ := by
  intro r
  induction r with
  | zero =>
    intro z _ i hi
    exact absurd hi (not_le_of_gt i.2)
  | succ r ih =>
    intro z hz i hi
    rw [List.replicate_succ', wordEval_append, wordEval_cons, wordEval_nil]
    set y := wordEval (lcfmWordPolicy G p) z (List.replicate r v₀)
    have hy : ∀ (j : Fin p) (u : V), y j = some u → ¬ G.Adj u v₀ :=
      lcfm_noCompat_replicate G v₀ r z hz
    have hnone : lcfmWordPolicy G p y v₀ = none := (lcfmWordPolicy_eq_none_iff G y v₀).mpr hy
    rw [wordStep_def, hnone]
    dsimp only
    split_ifs with hlt
    · exact ih z hz ⟨i.1 + 1, hlt⟩ (by dsimp; omega)
    · rfl

/-- **Remark on `LCFM` synchronizing words (`subsec:detpatience`, L928, repaired to `⌈3p/2⌉`)**:
for any simple graph `G`, `p : ℕ`, and `v₀ : V`, the constant word of length `p + (p + 1) / 2`
(`= ⌈3p/2⌉`, which equals `3 * p / 2` for even `p` and is `< 2 * p` for all `p ≥ 2`) is
synchronizing under `lcfmWordPolicy G p` (resetting every buffer to `fun _ ↦ some v₀`). -/
theorem lcfm_replicate_isSynchronizingWord {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : ℕ) (v₀ : V) :
    IsSynchronizingWord (lcfmWordPolicy G p) (List.replicate (p + (p + 1) / 2) v₀) := by
  refine ⟨fun _ ↦ some v₀, fun x ↦ ?_⟩
  rw [Nat.add_comm p ((p + 1) / 2), List.replicate_add, wordEval_append]
  set y := wordEval (lcfmWordPolicy G p) x (List.replicate ((p + 1) / 2) v₀)
  have hy : ∀ (i : Fin p) (u : V), y i = some u → ¬ G.Adj u v₀ := fun i u hi hadj ↦ by
    have hbd := lcfm_replicate_compat_bound G v₀ x ((p + 1) / 2) i u hi hadj
    omega
  funext i
  exact lcfm_noCompat_replicate_eq G v₀ p y hy i (by omega)

/-- Specialization of `lcfm_replicate_isSynchronizingWord` to even patience (`p % 2 = 0`):
`List.replicate (3 * p / 2) v₀` is synchronizing under `LCFM`. -/
theorem lcfm_replicate_even_isSynchronizingWord {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {p : ℕ} (hp : p % 2 = 0) (v₀ : V) :
    IsSynchronizingWord (lcfmWordPolicy G p) (List.replicate (3 * p / 2) v₀) := by
  have hlen : 3 * p / 2 = p + (p + 1) / 2 := by omega
  rw [hlen]
  exact lcfm_replicate_isSynchronizingWord G p v₀

/-- Witness for L928 (`subsec:detpatience`): under `LCFM` on `(K_2, p = 2)`, the length-`4` word
`[1, 0, 0, 0]` fails the strong synchronization condition (`w[0] - w[2]`), yet is synchronizing
because its length-`3` suffix `[0, 0, 0]` synchronizes `LCFM`. -/
theorem lcfm_nonStronglySync_isSynchronizingWord_p2 :
    let G : SimpleGraph (Fin 2) := ⊤
    ¬ IsStronglySynchronizing G 2 [1, 0, 0, 0] ∧
      IsSynchronizingWord (lcfmWordPolicy G 2) [1, 0, 0, 0] := by
  intro G
  refine ⟨?_, ?_⟩
  · intro ⟨_, hcond⟩
    exact hcond 0 0 (by decide) (by decide) (by decide)
  · refine ⟨fun _ ↦ some 0, fun x ↦ ?_⟩
    have hsuf := lcfm_replicate_even_isSynchronizingWord G (p := 2) rfl (0 : Fin 2)
    obtain ⟨z, hz⟩ := hsuf
    have h3 : (List.replicate (3 * 2 / 2) (0 : Fin 2)) = [0, 0, 0] := rfl
    rw [h3] at hz
    have h000 : wordEval (lcfmWordPolicy G 2) (emptyBuffer (Fin 2) 2) [0, 0, 0] =
        fun _ ↦ some (0 : Fin 2) := by
      decide
    rw [show ([1, 0, 0, 0] : List (Fin 2)) = [1] ++ [0, 0, 0] by rfl, wordEval_append]
    exact (hz _).trans ((hz (emptyBuffer (Fin 2) 2)).symm.trans h000)

/-- Counterexample showing why the remark at `L928` requires `⌈3p/2⌉` (`(p + 1) / 2 + p`) rather
than `⌊3p/2⌋` for odd `p`: on `K_2` with `p = 1`, `3 * 1 / 2 = 1`, yet no word of length `1` is
synchronizing under `LCFM`. -/
theorem not_lcfm_exists_sync_floor_three_halves :
    ¬ ∃ w : List (Fin 2), w.length = 3 * 1 / 2 ∧
      IsSynchronizingWord (lcfmWordPolicy (⊤ : SimpleGraph (Fin 2)) 1) w := by
  rintro ⟨w, hlen, z, hz⟩
  cases w with
  | nil => simp at hlen
  | cons a t =>
    cases t with
    | cons _ _ => simp at hlen
    | nil =>
      fin_cases a
      · have h0 := hz (emptyBuffer (Fin 2) 1)
        have h1 := hz (fun _ ↦ some 1)
        have hne : wordEval (lcfmWordPolicy (⊤ : SimpleGraph (Fin 2)) 1)
            (emptyBuffer (Fin 2) 1) [0] 0 ≠
            wordEval (lcfmWordPolicy (⊤ : SimpleGraph (Fin 2)) 1)
              (fun _ ↦ some 1) [0] 0 := by decide
        exact hne (congrFun (h0.trans h1.symm) 0)
      · have h0 := hz (emptyBuffer (Fin 2) 1)
        have h1 := hz (fun _ ↦ some 0)
        have hne : wordEval (lcfmWordPolicy (⊤ : SimpleGraph (Fin 2)) 1)
            (emptyBuffer (Fin 2) 1) [1] 0 ≠
            wordEval (lcfmWordPolicy (⊤ : SimpleGraph (Fin 2)) 1)
              (fun _ ↦ some 0) [1] 0 := by decide
        exact hne (congrFun (h0.trans h1.symm) 0)

end LCFMSynchronizingRemark

end Papers.arxiv_2202_09341
