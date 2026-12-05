module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuo Li, "A note on the Lie complexity and
   beyond", arXiv:2207.05859, https://arxiv.org/abs/2207.05859, DOI:
   https://doi.org/10.1016/j.tcs.2023.114343. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Computability.AutomaticSequence.AutomatonCounting
public import PaperLib.Computability.AutomaticSequence.EffectiveBuchi
public import Papers.arxiv_2207_05859.ExtendedPrefixLie

import PaperLib.Computability.AutomaticSequence.ComplexityDifference
import PaperLib.Computability.RegularSequence.Closure
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Lex
import Mathlib.Data.Nat.Find

/-!
# Automaticity of Extended and Prefix Lie Complexities

Formalization of Section `\ref{sec:automatic}` ("Automaticity", `Few.tex:1-95`) of Shuo Li, *A note
on the Lie complexity and beyond* (`arXiv:2207.05859`), proved under standard Lean axioms strictly
inside `namespace Papers.arxiv_2207_05859`:

1. **Charlier–Rampersad–Shallit decision, compilation, and counting (`Few.tex:14-22`)**:
   - Computable decision procedure `crsDecideSentence` (`crsDecideSentence_eq_true_iff`) for closed
     first-order sentences in `FO(ℕ, +, 0, 1, n ↦ s n)`.
   - Computable finite-automaton compiler `crsCompileAutomaton` (`crsCompileAutomaton_accepts_iff`)
     and general Büchi–Bruyère automaticity (`crsAutomaticRel_of_buchiFormula`) for open formulas.
   - Fiber-counting `k`-regularity (`crsCounting_isRegularSeq`, `crsCounting_isKRegular`).
2. **First-order word predicates (`Few.tex:39-92`)**:
   - `foFactorEq`, `foShift`, `foPrim`, `foPower`, `foPerFac`, `foConj`, `foLessThan`,
     `foLessThanEq`, `foAllConj`, `foAllConjPref`, `foAllPower`, `foLexLeast`, together with the
     canonical `(i, m, n)` representative predicates `foExtLieRep` and `foPrefixLieRep`, their
     combinatorial characterizations, and `IsAutomaticRel k` proofs.
3. **Theorem `auto` (`Few.tex:8-11`)**: for every `k ≥ 2` and every `k`-automatic sequence `w`:
   - `isAutomatic_extLieComplexity`: `extLieComplexity w` is `k`-automatic.
   - `isAutomatic_diffPrefixLieComplexity`: `diffPrefixLieComplexity w` is `k`-automatic.
   - `isRegularSeq_prefixLieComplexity` and `isKRegular_prefixLieComplexity`:
     `n ↦ (prefixLieComplexity w n : ℤ)` is `k$-regular (in both MSD-first linear-representation
     and `(ℤ, k)`-kernel forms).

## Main declarations

* `Papers.arxiv_2207_05859.crsDecideSentence`,
  `Papers.arxiv_2207_05859.crsDecideSentence_eq_true_iff`,
  `Papers.arxiv_2207_05859.crsCompileAutomaton`,
  `Papers.arxiv_2207_05859.crsCompileAutomaton_accepts_iff`,
  `Papers.arxiv_2207_05859.crsCounting_isRegularSeq`,
  `Papers.arxiv_2207_05859.crsCounting_isKRegular`
* `Papers.arxiv_2207_05859.foFactorEq`, `Papers.arxiv_2207_05859.foPrim`,
  `Papers.arxiv_2207_05859.foPower`, `Papers.arxiv_2207_05859.foPerFac`,
  `Papers.arxiv_2207_05859.foShift`, `Papers.arxiv_2207_05859.foConj`,
  `Papers.arxiv_2207_05859.foLessThan`, `Papers.arxiv_2207_05859.foLessThanEq`,
  `Papers.arxiv_2207_05859.foAllConj`, `Papers.arxiv_2207_05859.foAllConjPref`,
  `Papers.arxiv_2207_05859.foAllPower`, `Papers.arxiv_2207_05859.foLexLeast`,
  `Papers.arxiv_2207_05859.foExtLieRep`, `Papers.arxiv_2207_05859.foPrefixLieRep`
* `Papers.arxiv_2207_05859.isAutomatic_extLieComplexity`,
  `Papers.arxiv_2207_05859.isAutomatic_diffPrefixLieComplexity`,
  `Papers.arxiv_2207_05859.isRegularSeq_prefixLieComplexity`,
  `Papers.arxiv_2207_05859.isKRegular_prefixLieComplexity`,
  `Papers.arxiv_2207_05859.automaticity_lieComplexities`

## Source correspondence

* `Few.tex:1-95` (`\label{sec:automatic}`, Theorem `\label{auto}`):
  Charlier–Rampersad–Shallit theorem, first-order predicates, and Theorem `auto` (the Thue–Morse
  Walnut example on lines `97-252` is in `ThueMorseExample.lean`).

## Formalization Notes

None at the theorem level (`Theorem auto` holds unconditionally for all `k ≥ 2`). In the proof's
auxiliary formulas (`Few.tex:24-36, 89, 91-92`), projecting away the period length `m` before
counting `i` can merge distinct classes sharing the same earliest starting position `i` (e.g.
`[0]_2` and `[01]_2` at `i = 0` in Thue–Morse), `allpower` requires `allconj(i, m)`, and `{[]}`
contributes `+1` to `pL_w(n)`; `foExtLieRep` and `foPrefixLieRep` retain `(i, m)` as a 2-track
fiber counted via `IsAutomaticRel.isKRegular_ncard`.
-/

public section

namespace Papers.arxiv_2207_05859

open Computability.AutomaticSequence InfiniteWord TauCeti
open PaperLib.Computability PaperLib.Computability.AutomaticSequence
open List (IsPrimitive isPrimitive_iff)

/-! ### 1. Charlier–Rampersad–Shallit Decision, Compilation, and Counting (`Few.tex:14-22`) -/

section CRS

/-- **Charlier–Rampersad–Shallit Theorem, part (a) (`Few.tex:15-17`)**: computable decision
procedure on closed `FO(ℕ, +, 0, 1, n ↦ s n)` sentences relative to a `DFAO` for `s`. -/
def crsDecideSentence {Δ : Type*} [DecidableEq Δ] {k n_s : ℕ} [NeZero k]
    (M_s : DFAO (Fin k) (Fin n_s) Δ) (φ : EffectiveBuchiFormula Δ 0) : Bool :=
  φ.decideSentence M_s

/-- Soundness and completeness of `crsDecideSentence` (`Few.tex:15-17`). -/
theorem crsDecideSentence_eq_true_iff {Δ : Type*} [DecidableEq Δ] {k n_s : ℕ} [NeZero k]
    (hk : 2 ≤ k) {M_s : DFAO (Fin k) (Fin n_s) Δ} {s : ℕ → Δ}
    (hM_s : ∀ d : List (Fin k), M_s.output (M_s.eval d) = s (Nat.ofDigits k (d.map Fin.val)))
    (φ : EffectiveBuchiFormula Δ 0) :
    crsDecideSentence M_s φ = true ↔ φ.toBuchiFormula.eval s Fin.elim0 :=
  EffectiveBuchiFormula.decideSentence_eq_true_iff hk hM_s φ

/-- **Charlier–Rampersad–Shallit Theorem, part (b) (`Few.tex:18-20`)**: computable construction of
the finite automaton recognizing the base-`k` representations satisfying `φ`. -/
def crsCompileAutomaton {Δ : Type*} [DecidableEq Δ] {k n_s : ℕ} [NeZero k]
    (M_s : DFAO (Fin k) (Fin n_s) Δ) {m : ℕ} (φ : EffectiveBuchiFormula Δ m) :
    FinDFA (Fin m → Fin k) :=
  φ.compileFinDFA M_s

/-- Correctness of `crsCompileAutomaton` (`Few.tex:18-20`). -/
theorem crsCompileAutomaton_accepts_iff {Δ : Type*} [DecidableEq Δ] {k n_s : ℕ} [NeZero k]
    (hk : 2 ≤ k) {M_s : DFAO (Fin k) (Fin n_s) Δ} {s : ℕ → Δ}
    (hM_s : ∀ d : List (Fin k), M_s.output (M_s.eval d) = s (Nat.ofDigits k (d.map Fin.val)))
    {m : ℕ} (φ : EffectiveBuchiFormula Δ m) (w : List (Fin m → Fin k)) :
    w ∈ (crsCompileAutomaton M_s φ).toDFA.accepts ↔
      φ.toBuchiFormula.eval s (tupleOfDigits k w) :=
  EffectiveBuchiFormula.compileFinDFA_accepts_iff hk hM_s φ w

/-- Existential automaticity form of Charlier–Rampersad–Shallit part (b) for any `BuchiFormula`. -/
theorem crsAutomaticRel_of_buchiFormula {k : ℕ} [NeZero k] (hk : 2 ≤ k) {Δ : Type*}
    {s : ℕ → Δ} (hs : IsAutomatic k s) {m : ℕ} (φ : BuchiFormula Δ m) :
    IsAutomaticRel k (φ.eval s) :=
  φ.isAutomaticRel_eval hk hs

/-- **Charlier–Rampersad–Shallit fiber-counting theorem (`Few.tex:21`, MSD-first `IsRegularSeq`
form)**: if a `DFA` accepts the parallel base-`k` representations of pairs `(i, n)` satisfying
`R i n` (with finite `n`-fibers), then `n ↦ ({i : ℕ | R i n}.ncard : ℤ)` is `k`-regular. -/
theorem crsCounting_isRegularSeq {k : ℕ} [NeZero k] (hk : 2 ≤ k) {σ : Type*} [Finite σ]
    (M : DFA (Fin 2 → Fin k) σ) {R : ℕ → ℕ → Prop}
    (hM : ∀ w : List (Fin 2 → Fin k),
      w ∈ M.accepts ↔
        R (Nat.ofDigits k (w.map fun a ↦ (a 0).val))
          (Nat.ofDigits k (w.map fun a ↦ (a 1).val)))
    (hfin : ∀ n, {i : ℕ | R i n}.Finite) :
    IsRegularSeq k fun n ↦ ({i : ℕ | R i n}.ncard : ℤ) :=
  isRegularSeq_ncard_of_dfa hk M hM hfin

/-- **Charlier–Rampersad–Shallit fiber-counting theorem (`Few.tex:21`, `(ℤ, k)`-kernel form)**. -/
theorem crsCounting_isKRegular {k : ℕ} [NeZero k] (hk : 2 ≤ k) {σ : Type*} [Finite σ]
    (M : DFA (Fin 2 → Fin k) σ) {R : ℕ → ℕ → Prop}
    (hM : ∀ w : List (Fin 2 → Fin k),
      w ∈ M.accepts ↔
        R (Nat.ofDigits k (w.map fun a ↦ (a 0).val))
          (Nat.ofDigits k (w.map fun a ↦ (a 1).val)))
    (hfin : ∀ n, {i : ℕ | R i n}.Finite) :
    IsKRegular ℤ k fun n ↦ ({i : ℕ | R i n}.ncard : ℤ) :=
  isKRegular_ncard_of_dfa hk M hM hfin

end CRS

/-! ### 2. First-Order Word Predicates and Automaticity (`Few.tex:39-92`) -/

section FirstOrderPredicates

/-- `factoreq(i, j, n)` (`Few.tex:40, 79`): `w[i..i+n-1] = w[j..j+n-1]`. -/
def foFactorEq {α : Type*} (w : ℕ → α) (i j n : ℕ) : Prop :=
  ∀ u v : ℕ, (i + v = j + u ∧ i ≤ u ∧ u < i + n) → w u = w v

theorem foFactorEq_iff {α : Type*} {w : ℕ → α} {i j n : ℕ} :
    foFactorEq w i j n ↔ infSlice w i n = infSlice w j n := by
  constructor
  · intro h
    refine List.ext_getElem (by simp) fun r hr _ ↦ ?_
    rw [length_infSlice] at hr
    rw [getElem_infSlice, getElem_infSlice]
    exact h (i + r) (j + r) ⟨by omega, by omega, by omega⟩
  · rintro h u v ⟨huv, hiu, hun⟩
    have hr : u - i < n := by omega
    have hc := congrArg (fun l : List α ↦ l[u - i]?) h
    rw [List.getElem?_eq_getElem (by simp [hr]), List.getElem?_eq_getElem (by simp [hr]),
      Option.some.injEq, getElem_infSlice, getElem_infSlice] at hc
    simpa [show i + (u - i) = u by omega, show j + (u - i) = v by omega] using hc

/-- `shift(i, j, n, t)` (`Few.tex:45-46, 83`): `t ≤ n` and `w[j..j+n-1]` is the `t`-shift of
`w[i..i+n-1]`, expressed additively without truncated subtraction. -/
def foShift {α : Type*} (w : ℕ → α) (i j n t : ℕ) : Prop :=
  ∃ d a b : ℕ, t + d = n ∧ i + t = a ∧ j + d = b ∧ foFactorEq w j a d ∧ foFactorEq w i b t

theorem foShift_iff {α : Type*} {w : ℕ → α} {i j n t : ℕ} :
    foShift w i j n t ↔ t ≤ n ∧ infSlice w j n = (infSlice w i n).rotate t := by
  constructor
  · rintro ⟨d, a, b, htd, rfl, rfl, h1, h2⟩
    rw [foFactorEq_iff] at h1 h2
    refine ⟨by omega, ?_⟩
    have hrot : (infSlice w i n).rotate t = infSlice w (i + t) d ++ infSlice w i t := by
      rw [List.rotate_eq_drop_append_take (by simp; omega), infSlice_drop, infSlice_take,
        min_eq_left (by omega), show n - t = d by omega]
    have hsplit : infSlice w j n = infSlice w j d ++ infSlice w (j + d) t := by
      conv_lhs => rw [show n = d + t by omega, infSlice_add]
    rw [hrot, hsplit, h1, h2]
  · rintro ⟨htn, hrot⟩
    refine ⟨n - t, i + t, j + (n - t), by omega, rfl, rfl, foFactorEq_iff.2 ?_, foFactorEq_iff.2 ?_⟩
    · have h1 := congrArg (List.take (n - t)) hrot
      rw [infSlice_take, min_eq_left (by omega),
        List.rotate_eq_drop_append_take (by simp [htn]), infSlice_drop,
        List.take_left' (by simp)] at h1
      exact h1
    · have h2 := congrArg (List.drop (n - t)) hrot
      rw [infSlice_drop, show n - (n - t) = t by omega,
        List.rotate_eq_drop_append_take (by simp [htn]), infSlice_drop, infSlice_take,
        min_eq_left htn, List.drop_left' (by simp)] at h2
      exact h2.symm

/-- `prim(i, m)` (`Few.tex:42, 80`): no `0 < j < m` fixes `w[i..i+m-1]` under rotation by `j`. -/
def foPrim {α : Type*} (w : ℕ → α) (i m : ℕ) : Prop :=
  ¬ ∃ j : ℕ, 0 < j ∧ j < m ∧ foShift w i i m j

theorem foPrim_iff {α : Type*} {w : ℕ → α} {i m : ℕ} (hm : 1 ≤ m) :
    foPrim w i m ↔ IsPrimitive (infSlice w i m) := by
  rw [isPrimitive_iff]
  have hne : infSlice w i m ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
  simp only [foPrim, foShift_iff, length_infSlice]
  constructor
  · intro h
    exact ⟨hne, fun d hd hlt heq ↦ h ⟨d, hd, hlt, hlt.le, heq.symm⟩⟩
  · rintro ⟨_, h⟩ ⟨d, hd, hlt, _, heq⟩
    exact h d hd hlt heq.symm

/-- `power(i, m, n)` (`Few.tex:43, 81`): `w[i..i+n-1] = (w[i..i+m-1])^{n/m}`. -/
def foPower {α : Type*} (w : ℕ → α) (i m n : ℕ) : Prop :=
  1 ≤ m ∧ m ≤ n ∧ ∀ t : ℕ, t + m < n → ∃ a b : ℕ, i + t = a ∧ a + m = b ∧ w a = w b

theorem foPower_iff {α : Type*} {w : ℕ → α} {i m n : ℕ} :
    foPower w i m n ↔ 1 ≤ m ∧ m ≤ n ∧ infSlice w i n = fracPow (infSlice w i m) n := by
  constructor
  · rintro ⟨hm1, hmn, hper⟩
    have hne : infSlice w i m ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
    refine ⟨hm1, hmn,
      List.ext_getElem (by rw [length_infSlice, length_fracPow hne]) fun r hr _ ↦ ?_⟩
    rw [length_infSlice] at hr
    rw [getElem_infSlice, getElem_fracPow hne hr, getElem_infSlice, length_infSlice]
    suffices hmod : ∀ r < n, w (i + r) = w (i + r % m) from hmod r hr
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro hrn
      by_cases hrm : r < m
      · rw [Nat.mod_eq_of_lt hrm]
      · have hstep := hper (r - m) (by omega)
        obtain ⟨_, _, rfl, rfl, heq⟩ := hstep
        have hidx : i + (r - m) + m = i + r := by omega
        have hmod_eq : r % m = (r - m) % m := by
          conv_lhs => rw [show r = (r - m) + m by omega, Nat.add_mod_right]
        rw [← hidx, ← heq, ih (r - m) (by omega) (by omega), hmod_eq]
  · rintro ⟨hm1, hmn, heq⟩
    have hne : infSlice w i m ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
    refine ⟨hm1, hmn, fun t htm ↦ ⟨i + t, i + t + m, rfl, rfl, ?_⟩⟩
    have h1 := congrArg (fun l : List α ↦ l[t]?) heq
    have h2 := congrArg (fun l : List α ↦ l[t + m]?) heq
    rw [List.getElem?_eq_getElem (by simp; omega),
      List.getElem?_eq_getElem (by rw [length_fracPow hne]; omega), Option.some.injEq,
      getElem_infSlice, getElem_fracPow hne (by omega), getElem_infSlice, length_infSlice] at h1
    rw [List.getElem?_eq_getElem (by simp; omega),
      List.getElem?_eq_getElem (by rw [length_fracPow hne]; omega), Option.some.injEq,
      getElem_infSlice, getElem_fracPow hne (by omega), getElem_infSlice, length_infSlice,
      Nat.add_mod_right] at h2
    exact h1.trans (by simpa [Nat.add_assoc] using h2.symm)

/-- `perfac(k, j, m, n)` (`Few.tex:44, 82`): `w[j..j+m-1]` is a period of `w[k..k+n-1]`. -/
def foPerFac {α : Type*} (w : ℕ → α) (k_idx j m n : ℕ) : Prop :=
  1 ≤ m ∧ m ≤ n ∧ foPower w k_idx m n ∧ foFactorEq w j k_idx m

theorem foPerFac_iff {α : Type*} {w : ℕ → α} {k_idx j m n : ℕ} :
    foPerFac w k_idx j m n ↔
      1 ≤ m ∧ m ≤ n ∧ infSlice w k_idx n = fracPow (infSlice w j m) n ∧
        infSlice w j m = infSlice w k_idx m := by
  simp only [foPerFac, foPower_iff, foFactorEq_iff]
  constructor
  · rintro ⟨hm1, hmn, ⟨_, _, hk⟩, hjk⟩
    exact ⟨hm1, hmn, hjk ▸ hk, hjk⟩
  · rintro ⟨hm1, hmn, hk, hjk⟩
    exact ⟨hm1, hmn, ⟨hm1, hmn, hjk.symm ▸ hk⟩, hjk⟩

/-- `conj(i, j, n)` (`Few.tex:47, 84`): `w[i..i+n-1]` and `w[j..j+n-1]` are conjugates. -/
def foConj {α : Type*} (w : ℕ → α) (i j n : ℕ) : Prop :=
  ∃ t : ℕ, t ≤ n ∧ foShift w i j n t

theorem foConj_iff {α : Type*} {w : ℕ → α} {i j n : ℕ} :
    foConj w i j n ↔ IsConjugate (infSlice w i n) (infSlice w j n) := by
  simp only [foConj, foShift_iff, isConjugate_iff_exists_rotate]
  constructor
  · rintro ⟨t, _, _, hrot⟩
    exact ⟨t, hrot.symm⟩
  · rintro ⟨k, hk⟩
    rcases eq_or_ne n 0 with rfl | hn0
    · exact ⟨0, le_rfl, le_rfl, by simp⟩
    · refine ⟨k % n, (Nat.mod_lt k (Nat.pos_of_ne_zero hn0)).le,
        (Nat.mod_lt k (Nat.pos_of_ne_zero hn0)).le, ?_⟩
      set u := infSlice w i n
      have hu : u.length = n := length_infSlice w i n
      have hmod : u.rotate (k % n) = u.rotate k := by
        rw [← hu, List.rotate_mod]
      rw [hmod, hk]

/-- `lessthan(i, j, n)` (`Few.tex:49, 85`): `w[i..i+n-1]` is lexicographically smaller than
`w[j..j+n-1]`. -/
def foLessThan {α : Type*} [LT α] (w : ℕ → α) (i j n : ℕ) : Prop :=
  ∃ t a b : ℕ, t < n ∧ foFactorEq w i j t ∧ i + t = a ∧ j + t = b ∧ w a < w b

private lemma list_lex_iff_exists_take {α : Type*} [LinearOrder α] :
    ∀ {u v : List α}, u.length = v.length →
      (List.Lex (· < ·) u v ↔
        ∃ (t : ℕ) (ht₁ : t < u.length) (ht₂ : t < v.length),
          u.take t = v.take t ∧ u[t]'ht₁ < v[t]'ht₂)
  | [], [], _ => by simp
  | a :: u, b :: v, hlen => by
    have hlen' : u.length = v.length := by simpa using hlen
    constructor
    · intro h
      cases h with
      | rel hlt => exact ⟨0, by simp, by simp, rfl, hlt⟩
      | cons h' =>
        obtain ⟨t, ht₁, ht₂, htake, hlt⟩ := (list_lex_iff_exists_take hlen').1 h'
        exact ⟨t + 1, Nat.succ_lt_succ ht₁, Nat.succ_lt_succ ht₂,
          by simp [htake], by simpa using hlt⟩
    · rintro ⟨t, ht₁, ht₂, htake, hlt⟩
      cases t with
      | zero => exact List.Lex.rel (by simpa using hlt)
      | succ t =>
        simp only [List.take_succ_cons, List.cons.injEq] at htake
        obtain ⟨rfl, htake2⟩ := htake
        exact List.Lex.cons ((list_lex_iff_exists_take hlen').2
          ⟨t, Nat.lt_of_succ_lt_succ ht₁, Nat.lt_of_succ_lt_succ ht₂, htake2,
            by simpa using hlt⟩)

theorem foLessThan_iff {α : Type*} [LinearOrder α] {w : ℕ → α} {i j n : ℕ} :
    foLessThan w i j n ↔ infSlice w i n < infSlice w j n := by
  change foLessThan w i j n ↔ List.Lex (· < ·) (infSlice w i n) (infSlice w j n)
  rw [list_lex_iff_exists_take (by simp)]
  simp only [foLessThan, foFactorEq_iff, length_infSlice]
  constructor
  · rintro ⟨t, _, _, htn, htake, rfl, rfl, hlt⟩
    refine ⟨t, htn, htn, ?_, ?_⟩
    · rw [infSlice_take, infSlice_take, min_eq_left htn.le]
      exact htake
    · simpa [getElem_infSlice] using hlt
  · rintro ⟨t, htn, _, htake, hlt⟩
    rw [infSlice_take, infSlice_take, min_eq_left htn.le] at htake
    exact ⟨t, i + t, j + t, htn, htake, rfl, rfl, by simpa [getElem_infSlice] using hlt⟩

/-- `lessthaneq(i, j, n)` (`Few.tex:51, 86`): `w[i..i+n-1] ≤ w[j..j+n-1]`. -/
def foLessThanEq {α : Type*} [LT α] (w : ℕ → α) (i j n : ℕ) : Prop :=
  foLessThan w i j n ∨ foFactorEq w i j n

theorem foLessThanEq_iff {α : Type*} [LinearOrder α] {w : ℕ → α} {i j n : ℕ} :
    foLessThanEq w i j n ↔ infSlice w i n ≤ infSlice w j n := by
  rw [foLessThanEq, foLessThan_iff, foFactorEq_iff, le_iff_lt_or_eq]

/-- `allconj(i, n)` (`Few.tex:53, 87`): every conjugate of `w[i..i+n-1]` occurs in `w`. -/
def foAllConj {α : Type*} (w : ℕ → α) (i n : ℕ) : Prop :=
  ∀ t : ℕ, t ≤ n → ∃ j : ℕ, foShift w i j n t

theorem foAllConj_iff {α : Type*} {w : ℕ → α} {i n : ℕ} :
    foAllConj w i n ↔ conjClass (infSlice w i n) ⊆ oneSidedWordFactors w := by
  simp only [foAllConj, foShift_iff]
  constructor
  · intro hall u hu
    obtain ⟨k, rfl⟩ := isConjugate_iff_exists_rotate.1 hu
    rcases eq_or_ne n 0 with rfl | hn0
    · simp only [infSlice_zero, List.rotate_nil]
      exact mem_oneSidedWordFactors_iff.2 ⟨0, infSlice_zero w 0⟩
    · have hlt : k % n ≤ n := (Nat.mod_lt k (Nat.pos_of_ne_zero hn0)).le
      obtain ⟨j, _, hj⟩ := hall (k % n) hlt
      have hlen : (infSlice w i n).length = n := length_infSlice w i n
      rw [← List.rotate_mod _ k, hlen, ← hj]
      exact mem_oneSidedWordFactors_iff.2 ⟨j, by rw [length_infSlice]⟩
  · intro hsub t htn
    obtain ⟨j, hj⟩ := mem_oneSidedWordFactors_iff.1
      (hsub (isConjugate_iff_exists_rotate.2 ⟨t, rfl⟩))
    rw [List.length_rotate, length_infSlice] at hj
    exact ⟨j, htn, hj⟩

/-- `allconjpref(i, m, n)` (`Few.tex:55, 88`): every conjugate of `w[i..i+m-1]` occurs in
`wordPrefix w n`. -/
def foAllConjPref {α : Type*} (w : ℕ → α) (i m n : ℕ) : Prop :=
  ∀ t : ℕ, t ≤ m → ∃ j : ℕ, j + m ≤ n ∧ foShift w i j m t

private lemma mem_finiteFactors_prefix_iff {α : Type*} {w : ℕ → α} {u : List α} {n : ℕ} :
    u ∈ finiteFactors (wordPrefix w n) ↔ ∃ j : ℕ, j + u.length ≤ n ∧ infSlice w j u.length = u := by
  simp only [mem_finiteFactors_iff, wordPrefix_def]
  constructor
  · rintro ⟨s, t, hst⟩
    have hlen : s.length + (u.length + t.length) = n := by
      have := congrArg List.length hst
      simpa [List.length_append] using this
    refine ⟨s.length, by omega, ?_⟩
    have htake : ((s ++ u ++ t).drop s.length).take u.length = u := by
      rw [List.append_assoc, List.drop_left, List.take_left]
    rwa [hst, infSlice_drop, infSlice_take, Nat.zero_add, min_eq_left (by omega)] at htake
  · rintro ⟨j, hle, hj⟩
    refine ⟨infSlice w 0 j, infSlice w (j + u.length) (n - (j + u.length)), ?_⟩
    rw [← hj, length_infSlice,
      show infSlice w 0 j ++ infSlice w j u.length = infSlice w 0 (j + u.length) by
        simpa using (infSlice_add w 0 j u.length).symm,
      show infSlice w 0 (j + u.length) ++ infSlice w (j + u.length) (n - (j + u.length)) =
        infSlice w 0 (j + u.length + (n - (j + u.length))) by
        simpa using (infSlice_add w 0 (j + u.length) (n - (j + u.length))).symm,
      Nat.add_sub_cancel' hle]

theorem foAllConjPref_iff {α : Type*} {w : ℕ → α} {i m n : ℕ} :
    foAllConjPref w i m n ↔ conjClass (infSlice w i m) ⊆ finiteFactors (wordPrefix w n) := by
  simp only [foAllConjPref, foShift_iff]
  constructor
  · intro hall u hu
    obtain ⟨k, rfl⟩ := isConjugate_iff_exists_rotate.1 hu
    rcases eq_or_ne m 0 with rfl | hm0
    · obtain ⟨j, hjn, _⟩ := hall 0 le_rfl
      simp only [infSlice_zero, List.rotate_nil]
      exact mem_finiteFactors_prefix_iff.2 ⟨0, by simp, infSlice_zero w 0⟩
    · have hlt : k % m ≤ m := (Nat.mod_lt k (Nat.pos_of_ne_zero hm0)).le
      obtain ⟨j, hjn, _, hj⟩ := hall (k % m) hlt
      have hlen : (infSlice w i m).length = m := length_infSlice w i m
      rw [← List.rotate_mod _ k, hlen, ← hj]
      exact mem_finiteFactors_prefix_iff.2 ⟨j, by simpa using hjn, by simp⟩
  · intro hsub t htm
    obtain ⟨j, hjn, hj⟩ := mem_finiteFactors_prefix_iff.1
      (hsub (isConjugate_iff_exists_rotate.2 ⟨t, rfl⟩))
    rw [List.length_rotate, length_infSlice] at hjn hj
    exact ⟨j, hjn, htm, hj⟩

/-- `allpower(i, m, n)` (`Few.tex:57, 89`): `1 ≤ m ≤ n` and `[w[i..i+m-1]]_n ⊆ Fac(w)`. -/
def foAllPower {α : Type*} (w : ℕ → α) (i m n : ℕ) : Prop :=
  1 ≤ m ∧ m ≤ n ∧ foAllConj w i m ∧ ∀ j : ℕ, foConj w i j m → ∃ k_idx : ℕ, foPerFac w k_idx j m n

theorem foAllPower_iff {α : Type*} {w : ℕ → α} {i m n : ℕ} :
    foAllPower w i m n ↔
      1 ≤ m ∧ m ≤ n ∧ fracPowClass (infSlice w i m) n ⊆ oneSidedWordFactors w := by
  simp only [foAllPower, foAllConj_iff, foConj_iff, foPerFac_iff]
  constructor
  · rintro ⟨hm1, hmn, hconj, hpow⟩
    refine ⟨hm1, hmn, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨j, hj⟩ := mem_oneSidedWordFactors_iff.1 (hconj hv)
    have hv_len : v.length = m := (isConjugate_length_eq hv).symm.trans (length_infSlice w i m)
    rw [hv_len] at hj
    obtain ⟨k_idx, _, _, hk, _⟩ := hpow j (hj.symm ▸ hv)
    dsimp only
    rw [← hj, ← hk]
    exact mem_oneSidedWordFactors_iff.2 ⟨k_idx, by rw [length_infSlice]⟩
  · rintro ⟨hm1, hmn, hsub⟩
    refine ⟨hm1, hmn, fun v hv ↦ ?_, fun j hj ↦ ?_⟩
    · have hv_len : v.length = m := (isConjugate_length_eq hv).symm.trans (length_infSlice w i m)
      have hv_ne : v ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hfp : fracPow v n ∈ oneSidedWordFactors w :=
        hsub (mem_fracPowClass_iff.2 ⟨v, hv, rfl⟩)
      have htake : (fracPow v n).take m = v := by
        rw [take_fracPow v hmn, ← hv_len, fracPow_length]
      have hinf : v <:+: fracPow v n := by
        conv_lhs => rw [← htake]
        exact (List.take_prefix _ _).isInfix
      exact isInfix_mem_oneSidedWordFactors hfp hinf
    · have hj_ne : infSlice w j m ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
      obtain ⟨k_idx, hk⟩ := mem_oneSidedWordFactors_iff.1
        (hsub (mem_fracPowClass_iff.2 ⟨infSlice w j m, hj, rfl⟩))
      rw [length_fracPow hj_ne] at hk
      refine ⟨k_idx, hm1, hmn, hk, ?_⟩
      have ht := congrArg (List.take m) hk
      set u := infSlice w j m
      have hu : u.length = m := length_infSlice w j m
      have hfp_id : fracPow u m = u := by
        rw [← hu, fracPow_length]
      rw [infSlice_take, min_eq_left hmn, take_fracPow _ hmn, hfp_id] at ht
      exact ht.symm

/-- `lexleast(i, n)` (`Few.tex:59, 90`): `w[i..i+n-1]` is lexicographically least among its
conjugates occurring in `w`. -/
def foLexLeast {α : Type*} [LT α] (w : ℕ → α) (i n : ℕ) : Prop :=
  ∀ j : ℕ, foConj w i j n → foLessThanEq w i j n

/-- Canonical 3-variable representative predicate `(i, m, n)` for `extLieClassSet w n`
(`Few.tex:24-29, 91`). -/
def foExtLieRep {α : Type*} [LT α] (w : ℕ → α) (i m n : ℕ) : Prop :=
  1 ≤ m ∧ m ≤ n ∧ foPrim w i m ∧ foAllPower w i m n ∧ foLexLeast w i m ∧
    ∀ j : ℕ, foFactorEq w i j m → i ≤ j

/-- Canonical 3-variable representative predicate `(i, m, n)` for nonempty conjugacy classes in
`prefixLieClassSetFinite (wordPrefix w n)` (`Few.tex:31-36, 92`). -/
def foPrefixLieRep {α : Type*} [LT α] (w : ℕ → α) (i m n : ℕ) : Prop :=
  1 ≤ m ∧ m ≤ n ∧ foAllConjPref w i m n ∧ foLexLeast w i m ∧
    ∀ j : ℕ, foFactorEq w i j m → i ≤ j

/-! #### Automaticity of the first-order predicates -/

private lemma isAutomaticRel_foFactorEq {k : ℕ} [NeZero k] (hk : 2 ≤ k) {α : Type*}
    {w : ℕ → α} (hw : IsAutomatic k w) :
    IsAutomaticRel k (fun x : Fin 3 → ℕ ↦ foFactorEq w (x 0) (x 1) (x 2)) := by
  -- Variables in inner Fin 6 → ℕ: 0=s, 1=u, 2=v, 3=i, 4=j, 5=n
  have heq_sum : IsAutomaticRel k
      (fun z : Fin 5 → ℕ ↦ z 2 + z 1 = z 3 + z 0) := by
    have h := (isAutomaticRel_coord_add (k := k) (m := 6) hk 3 2 0).and
      (isAutomaticRel_coord_add (k := k) (m := 6) hk 4 1 0)
    exact h.exists.congr fun z ↦
      ⟨fun ⟨_, h1, h2⟩ ↦ h1.trans h2.symm, fun h12 ↦ ⟨z 2 + z 1, rfl, h12.symm⟩⟩
  have hlt_sum : IsAutomaticRel k (fun z : Fin 5 → ℕ ↦ z 0 < z 2 + z 4) := by
    have h := (isAutomaticRel_coord_add (k := k) (m := 6) hk 3 5 0).and
      (isAutomaticRel_coord_lt (m := 6) hk 1 0)
    exact h.exists.congr fun z ↦ ⟨fun ⟨_, h1, h2⟩ ↦ h1 ▸ h2, fun h2 ↦ ⟨_, rfl, h2⟩⟩
  have hbody : IsAutomaticRel k (fun z : Fin 5 → ℕ ↦
      (z 2 + z 1 = z 3 + z 0 ∧ z 2 ≤ z 0 ∧ z 0 < z 2 + z 4) → w (z 0) = w (z 1)) :=
    (heq_sum.and ((isAutomaticRel_coord_le hk 2 0).and hlt_sum)).imp
      (isAutomaticRel_coord_seq_eq hk hw 0 1)
  refine (hbody.forall.forall).congr fun x ↦ ?_
  simp only [foFactorEq]
  exact ⟨fun h u v huv ↦ h v u huv, fun h v u huv ↦ h u v huv⟩

private lemma isAutomaticRel_foShift {k : ℕ} [NeZero k] (hk : 2 ≤ k) {α : Type*}
    {w : ℕ → α} (hw : IsAutomatic k w) :
    IsAutomaticRel k (fun x : Fin 4 → ℕ ↦ foShift w (x 0) (x 1) (x 2) (x 3)) := by
  -- Inner Fin 7 → ℕ: 0=d, 1=a, 2=b, 3=i, 4=j, 5=n, 6=t
  have hfeq := isAutomaticRel_foFactorEq hk hw
  have hbody : IsAutomaticRel k (fun z : Fin 7 → ℕ ↦
      z 6 + z 0 = z 5 ∧ z 3 + z 6 = z 1 ∧ z 4 + z 0 = z 2 ∧
        foFactorEq w (z 4) (z 1) (z 0) ∧ foFactorEq w (z 3) (z 2) (z 6)) :=
    (isAutomaticRel_coord_add hk 6 0 5).and
      ((isAutomaticRel_coord_add hk 3 6 1).and
        ((isAutomaticRel_coord_add hk 4 0 2).and
          (((hfeq.comp_reindex ![4, 1, 0]).congr fun _ ↦ Iff.rfl).and
            ((hfeq.comp_reindex ![3, 2, 6]).congr fun _ ↦ Iff.rfl))))
  refine hbody.exists.exists.exists.congr fun x ↦ ?_
  simp only [foShift]
  exact ⟨fun ⟨b, a, d, h⟩ ↦ ⟨d, a, b, h⟩, fun ⟨d, a, b, h⟩ ↦ ⟨b, a, d, h⟩⟩

private lemma isAutomaticRel_foPrim {k : ℕ} [NeZero k] (hk : 2 ≤ k) {α : Type*}
    {w : ℕ → α} (hw : IsAutomatic k w) :
    IsAutomaticRel k (fun x : Fin 2 → ℕ ↦ foPrim w (x 0) (x 1)) := by
  -- Inner Fin 3 → ℕ: 0=j, 1=i, 2=m
  have hsh := isAutomaticRel_foShift hk hw
  have hbody : IsAutomaticRel k (fun z : Fin 3 → ℕ ↦
      1 ≤ z 0 ∧ z 0 < z 2 ∧ foShift w (z 1) (z 1) (z 2) (z 0)) :=
    (isAutomaticRel_coord_const_le hk 1 0).and
      ((isAutomaticRel_coord_lt hk 0 2).and
        ((hsh.comp_reindex ![1, 1, 2, 0]).congr fun _ ↦ Iff.rfl))
  refine hbody.exists.not.congr fun x ↦ not_congr <| exists_congr fun j ↦ ?_
  change (1 ≤ j ∧ j < x 1 ∧ foShift w (x 0) (x 0) (x 1) j) ↔
    (0 < j ∧ j < x 1 ∧ foShift w (x 0) (x 0) (x 1) j)
  exact and_congr_left' (Nat.one_le_iff_ne_zero.trans Nat.pos_iff_ne_zero.symm)

private lemma isAutomaticRel_foPower {k : ℕ} [NeZero k] (hk : 2 ≤ k) {α : Type*}
    {w : ℕ → α} (hw : IsAutomatic k w) :
    IsAutomaticRel k (fun x : Fin 3 → ℕ ↦ foPower w (x 0) (x 1) (x 2)) := by
  -- Forall t (coord 0 of Fin 4 -> 1=i, 2=m, 3=n), inner exists a b (Fin 6: 0=a,1=b,2=t,3=i,4=m,5=n)
  have hex : IsAutomaticRel k (fun y : Fin 4 → ℕ ↦
      ∃ a b : ℕ, y 1 + y 0 = a ∧ a + y 2 = b ∧ w a = w b) := by
    have hin : IsAutomaticRel k (fun z : Fin 6 → ℕ ↦
        z 3 + z 2 = z 0 ∧ z 0 + z 4 = z 1 ∧ w (z 0) = w (z 1)) :=
      (isAutomaticRel_coord_add hk 3 2 0).and
        ((isAutomaticRel_coord_add hk 0 4 1).and (isAutomaticRel_coord_seq_eq hk hw 0 1))
    exact hin.exists.exists.congr fun _ ↦
      ⟨fun ⟨b, a, h⟩ ↦ ⟨a, b, h⟩, fun ⟨a, b, h⟩ ↦ ⟨b, a, h⟩⟩
  have hfor : IsAutomaticRel k (fun x : Fin 3 → ℕ ↦
      ∀ t : ℕ, t + x 1 < x 2 → ∃ a b : ℕ, x 0 + t = a ∧ a + x 1 = b ∧ w a = w b) :=
    ((isAutomaticRel_coord_lt_add hk 0 2 3).imp hex).forall
  exact ((isAutomaticRel_coord_const_le hk 1 1).and
    ((isAutomaticRel_coord_le hk 1 2).and hfor)).congr fun _ ↦ Iff.rfl

private lemma isAutomaticRel_foPerFac {k : ℕ} [NeZero k] (hk : 2 ≤ k) {α : Type*}
    {w : ℕ → α} (hw : IsAutomatic k w) :
    IsAutomaticRel k (fun x : Fin 4 → ℕ ↦ foPerFac w (x 0) (x 1) (x 2) (x 3)) := by
  have hpow := isAutomaticRel_foPower hk hw
  have hfeq := isAutomaticRel_foFactorEq hk hw
  exact ((isAutomaticRel_coord_const_le hk 1 2).and
    ((isAutomaticRel_coord_le hk 2 3).and
      (((hpow.comp_reindex ![0, 2, 3]).congr fun _ ↦ Iff.rfl).and
        ((hfeq.comp_reindex ![1, 0, 2]).congr fun _ ↦ Iff.rfl)))).congr fun _ ↦ Iff.rfl

private lemma isAutomaticRel_foConj {k : ℕ} [NeZero k] (hk : 2 ≤ k) {α : Type*}
    {w : ℕ → α} (hw : IsAutomatic k w) :
    IsAutomaticRel k (fun x : Fin 3 → ℕ ↦ foConj w (x 0) (x 1) (x 2)) := by
  -- Inner Fin 4: 0=t, 1=i, 2=j, 3=n
  have hsh := isAutomaticRel_foShift hk hw
  exact ((isAutomaticRel_coord_le hk 0 3).and
    ((hsh.comp_reindex ![1, 2, 3, 0]).congr fun _ ↦ Iff.rfl)).exists.congr fun _ ↦ Iff.rfl

private lemma isAutomaticRel_foLessThan {k : ℕ} [NeZero k] (hk : 2 ≤ k) {α : Type*} [LT α]
    {w : ℕ → α} (hw : IsAutomatic k w) :
    IsAutomaticRel k (fun x : Fin 3 → ℕ ↦ foLessThan w (x 0) (x 1) (x 2)) := by
  -- Inner Fin 6: 0=t, 1=a, 2=b, 3=i, 4=j, 5=n
  have hfeq := isAutomaticRel_foFactorEq hk hw
  have hin : IsAutomaticRel k (fun z : Fin 6 → ℕ ↦
      z 0 < z 5 ∧ foFactorEq w (z 3) (z 4) (z 0) ∧
        z 3 + z 0 = z 1 ∧ z 4 + z 0 = z 2 ∧ w (z 1) < w (z 2)) :=
    (isAutomaticRel_coord_lt hk 0 5).and
      (((hfeq.comp_reindex ![3, 4, 0]).congr fun _ ↦ Iff.rfl).and
        ((isAutomaticRel_coord_add hk 3 0 1).and
          ((isAutomaticRel_coord_add hk 4 0 2).and
            (isAutomaticRel_coord_seq_rel hk hw (· < ·) 1 2))))
  refine hin.exists.exists.exists.congr fun _ ↦ ?_
  simp only [foLessThan]
  exact ⟨fun ⟨b, a, t, h⟩ ↦ ⟨t, a, b, h⟩, fun ⟨t, a, b, h⟩ ↦ ⟨b, a, t, h⟩⟩

private lemma isAutomaticRel_foLessThanEq {k : ℕ} [NeZero k] (hk : 2 ≤ k) {α : Type*} [LT α]
    {w : ℕ → α} (hw : IsAutomatic k w) :
    IsAutomaticRel k (fun x : Fin 3 → ℕ ↦ foLessThanEq w (x 0) (x 1) (x 2)) :=
  (isAutomaticRel_foLessThan hk hw).or (isAutomaticRel_foFactorEq hk hw)

private lemma isAutomaticRel_foAllConj {k : ℕ} [NeZero k] (hk : 2 ≤ k) {α : Type*}
    {w : ℕ → α} (hw : IsAutomatic k w) :
    IsAutomaticRel k (fun x : Fin 2 → ℕ ↦ foAllConj w (x 0) (x 1)) := by
  -- Outer forall t (Fin 3: 0=t, 1=i, 2=n); inner exists j (Fin 4: 0=j, 1=t, 2=i, 3=n)
  have hsh := isAutomaticRel_foShift hk hw
  have hex : IsAutomaticRel k (fun y : Fin 3 → ℕ ↦ ∃ j : ℕ, foShift w (y 1) j (y 2) (y 0)) :=
    ((hsh.comp_reindex ![2, 0, 3, 1]).congr fun _ ↦ Iff.rfl).exists
  exact ((isAutomaticRel_coord_le hk 0 2).imp hex).forall

private lemma isAutomaticRel_foAllConjPref {k : ℕ} [NeZero k] (hk : 2 ≤ k) {α : Type*}
    {w : ℕ → α} (hw : IsAutomatic k w) :
    IsAutomaticRel k (fun x : Fin 3 → ℕ ↦ foAllConjPref w (x 0) (x 1) (x 2)) := by
  -- Forall t (Fin 4: 0=t, 1=i, 2=m, 3=n); exists j (Fin 5: 0=j, 1=t, 2=i, 3=m, 4=n)
  have hsh := isAutomaticRel_foShift hk hw
  have hex : IsAutomaticRel k (fun y : Fin 4 → ℕ ↦
      ∃ j : ℕ, j + y 2 ≤ y 3 ∧ foShift w (y 1) j (y 2) (y 0)) :=
    ((isAutomaticRel_coord_le_add hk 0 3 4).and
      ((hsh.comp_reindex ![2, 0, 3, 1]).congr fun _ ↦ Iff.rfl)).exists
  exact ((isAutomaticRel_coord_le hk 0 2).imp hex).forall

private lemma isAutomaticRel_foAllPower {k : ℕ} [NeZero k] (hk : 2 ≤ k) {α : Type*}
    {w : ℕ → α} (hw : IsAutomatic k w) :
    IsAutomaticRel k (fun x : Fin 3 → ℕ ↦ foAllPower w (x 0) (x 1) (x 2)) := by
  -- Forall j (Fin 4: 0=j, 1=i, 2=m, 3=n); exists k_idx (Fin 5: 0=k_idx, 1=j, 2=i, 3=m, 4=n)
  have hpf := isAutomaticRel_foPerFac hk hw
  have hcj := isAutomaticRel_foConj hk hw
  have hex : IsAutomaticRel k (fun y : Fin 4 → ℕ ↦
      ∃ k_idx : ℕ, foPerFac w k_idx (y 0) (y 2) (y 3)) :=
    ((hpf.comp_reindex ![0, 1, 3, 4]).congr fun _ ↦ Iff.rfl).exists
  have hfor : IsAutomaticRel k (fun x : Fin 3 → ℕ ↦
      ∀ j : ℕ, foConj w (x 0) j (x 1) → ∃ k_idx : ℕ, foPerFac w k_idx j (x 1) (x 2)) :=
    (((hcj.comp_reindex ![1, 0, 2]).congr fun _ ↦ Iff.rfl).imp hex).forall
  exact (isAutomaticRel_coord_const_le hk 1 1).and
    ((isAutomaticRel_coord_le hk 1 2).and
      ((((isAutomaticRel_foAllConj hk hw).comp_reindex ![0, 1]).congr fun _ ↦ Iff.rfl).and hfor))

private lemma isAutomaticRel_foLexLeast {k : ℕ} [NeZero k] (hk : 2 ≤ k) {α : Type*} [LT α]
    {w : ℕ → α} (hw : IsAutomatic k w) :
    IsAutomaticRel k (fun x : Fin 2 → ℕ ↦ foLexLeast w (x 0) (x 1)) := by
  -- Forall j (Fin 3: 0=j, 1=i, 2=n)
  have hcj := isAutomaticRel_foConj hk hw
  have hlte := isAutomaticRel_foLessThanEq hk hw
  exact (((hcj.comp_reindex ![1, 0, 2]).congr fun _ ↦ Iff.rfl).imp
    ((hlte.comp_reindex ![1, 0, 2]).congr fun _ ↦ Iff.rfl)).forall

private lemma isAutomaticRel_foExtLieRep {k : ℕ} [NeZero k] (hk : 2 ≤ k) {α : Type*} [LT α]
    {w : ℕ → α} (hw : IsAutomatic k w) :
    IsAutomaticRel k (fun x : Fin 3 → ℕ ↦ foExtLieRep w (x 0) (x 1) (x 2)) := by
  have hfeq := isAutomaticRel_foFactorEq hk hw
  have hearliest : IsAutomaticRel k (fun x : Fin 3 → ℕ ↦
      ∀ j : ℕ, foFactorEq w (x 0) j (x 1) → x 0 ≤ j) :=
    (((hfeq.comp_reindex ![1, 0, 2]).congr fun _ ↦ Iff.rfl).imp
      (isAutomaticRel_coord_le hk 1 0)).forall
  exact (isAutomaticRel_coord_const_le hk 1 1).and
    ((isAutomaticRel_coord_le hk 1 2).and
      ((((isAutomaticRel_foPrim hk hw).comp_reindex ![0, 1]).congr fun _ ↦ Iff.rfl).and
        ((isAutomaticRel_foAllPower hk hw).and
          ((((isAutomaticRel_foLexLeast hk hw).comp_reindex ![0, 1]).congr fun _ ↦ Iff.rfl).and
            hearliest))))

private lemma isAutomaticRel_foPrefixLieRep {k : ℕ} [NeZero k] (hk : 2 ≤ k) {α : Type*} [LT α]
    {w : ℕ → α} (hw : IsAutomatic k w) :
    IsAutomaticRel k (fun x : Fin 3 → ℕ ↦ foPrefixLieRep w (x 0) (x 1) (x 2)) := by
  have hfeq := isAutomaticRel_foFactorEq hk hw
  have hearliest : IsAutomaticRel k (fun x : Fin 3 → ℕ ↦
      ∀ j : ℕ, foFactorEq w (x 0) j (x 1) → x 0 ≤ j) :=
    (((hfeq.comp_reindex ![1, 0, 2]).congr fun _ ↦ Iff.rfl).imp
      (isAutomaticRel_coord_le hk 1 0)).forall
  exact (isAutomaticRel_coord_const_le hk 1 1).and
    ((isAutomaticRel_coord_le hk 1 2).and
      ((isAutomaticRel_foAllConjPref hk hw).and
        ((((isAutomaticRel_foLexLeast hk hw).comp_reindex ![0, 1]).congr fun _ ↦ Iff.rfl).and
          hearliest)))

end FirstOrderPredicates

/-! ### 3. Canonical Bijections, Alphabet Transport, and Proof of Theorem `auto` -/

section TheoremAuto

private lemma exists_lexLeast_conjugate {β : Type*} [LinearOrder β] {p : List β} (hp : p ≠ []) :
    ∃ s : List β, IsConjugate p s ∧ ∀ v : List β, IsConjugate p v → s ≤ v := by
  have hp_pos : 0 < p.length := List.length_pos_of_ne_nil hp
  let S : Finset (List β) := (Finset.range p.length).image p.rotate
  have hS_ne : S.Nonempty := ⟨p.rotate 0, Finset.mem_image.2 ⟨0, Finset.mem_range.2 hp_pos, rfl⟩⟩
  refine ⟨S.min' hS_ne, ?_, fun v hv ↦ ?_⟩
  · obtain ⟨r, _, hr⟩ := Finset.mem_image.1 (Finset.min'_mem S hS_ne)
    exact isConjugate_iff_exists_rotate.2 ⟨r, hr⟩
  · obtain ⟨k, rfl⟩ := isConjugate_iff_exists_rotate.1 hv
    rw [← List.rotate_mod p k]
    exact Finset.min'_le S _ (Finset.mem_image.2 ⟨k % p.length,
      Finset.mem_range.2 (Nat.mod_lt k hp_pos), rfl⟩)

private lemma extLieRep_fiber_ncard {β : Type*} [Finite β] [LinearOrder β]
    (w : ℕ → β) (n : ℕ) :
    {u : Fin 2 → ℕ | foExtLieRep w (u 0) (u 1) n}.Finite ∧
      {u : Fin 2 → ℕ | foExtLieRep w (u 0) (u 1) n}.ncard = extLieComplexity w n := by
  classical
  let Fib := {u : Fin 2 → ℕ | foExtLieRep w (u 0) (u 1) n}
  let toClass : Fib → extLieClassSet w n := fun ⟨u, hu⟩ ↦ by
    obtain ⟨hm1, hmn, hprim, hallp, _, _⟩ := hu
    have hp := (foPrim_iff hm1).1 hprim
    have hpow := (foAllPower_iff.1 hallp).2.2
    exact ⟨fracPowClass (infSlice w (u 0) (u 1)) n, infSlice w (u 0) (u 1),
      mem_oneSidedWordFactors_iff.2 ⟨u 0, by simp⟩, hp, by simpa using hmn, rfl, hpow⟩
  have hbij : Function.Bijective toClass := by
    constructor
    · rintro ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ heq
      have hval := congrArg Subtype.val heq
      dsimp only [toClass] at hval
      obtain ⟨hm1₁, hmn₁, hprim₁, hallp₁, hlex₁, hear₁⟩ := hu₁
      obtain ⟨hm1₂, hmn₂, hprim₂, hallp₂, hlex₂, hear₂⟩ := hu₂
      have hp₁ := (foPrim_iff hm1₁).1 hprim₁
      have hp₂ := (foPrim_iff hm1₂).1 hprim₂
      have hconj : IsConjugate (infSlice w (u₁ 0) (u₁ 1)) (infSlice w (u₂ 0) (u₂ 1)) :=
        (fracPowClass_eq_iff_isConjugate_of_le hp₁ hp₂
          (by simpa using hmn₁) (by simpa using hmn₂)).1 hval
      have hm_eq : u₁ 1 = u₂ 1 := by
        simpa using (isConjugate_length_eq hconj)
      have hconj' : IsConjugate (infSlice w (u₁ 0) (u₁ 1)) (infSlice w (u₂ 0) (u₁ 1)) :=
        hm_eq ▸ hconj
      have hle12 : infSlice w (u₁ 0) (u₁ 1) ≤ infSlice w (u₂ 0) (u₁ 1) :=
        foLessThanEq_iff.1 (hlex₁ (u₂ 0) (foConj_iff.2 hconj'))
      have hle21 : infSlice w (u₂ 0) (u₁ 1) ≤ infSlice w (u₁ 0) (u₁ 1) := by
        have hl2 := hlex₂ (u₁ 0)
        rw [← hm_eq] at hl2
        exact foLessThanEq_iff.1 (hl2 (foConj_iff.2 (isConjugate_symm hconj')))
      have hsl_eq : infSlice w (u₁ 0) (u₁ 1) = infSlice w (u₂ 0) (u₁ 1) :=
        le_antisymm hle12 hle21
      have hi12 : u₁ 0 ≤ u₂ 0 := hear₁ (u₂ 0) (foFactorEq_iff.2 hsl_eq)
      have hi21 : u₂ 0 ≤ u₁ 0 := by
        have he2 := hear₂ (u₁ 0)
        rw [← hm_eq] at he2
        exact he2 (foFactorEq_iff.2 hsl_eq.symm)
      have hi_eq : u₁ 0 = u₂ 0 := le_antisymm hi12 hi21
      ext r; fin_cases r <;> assumption
    · rintro ⟨S, p, _, hp_prim, hp_le, rfl, hsub⟩
      have hp_ne : p ≠ [] := (isPrimitive_iff.1 hp_prim).1
      obtain ⟨s, hps, hs_min⟩ := exists_lexLeast_conjugate hp_ne
      have hs_prim : IsPrimitive s := isPrimitive_of_isConjugate hps hp_prim
      have hs_len : s.length = p.length := (isConjugate_length_eq hps).symm
      have hm1 : 1 ≤ s.length := List.length_pos_of_ne_nil (isPrimitive_iff.1 hs_prim).1
      have hmn : s.length ≤ n := hs_len.le.trans hp_le
      have hs_sub : fracPowClass s n ⊆ oneSidedWordFactors w :=
        (fracPowClass_eq_of_isConjugate hps n) ▸ hsub
      have hs_fac : s ∈ oneSidedWordFactors w := by
        have hfp : fracPow s n ∈ oneSidedWordFactors w :=
          hs_sub (mem_fracPowClass_iff.2 ⟨s, isConjugate_refl s, rfl⟩)
        have htake : (fracPow s n).take s.length = s := by
          rw [take_fracPow s hmn, fracPow_length]
        have hinf : s <:+: fracPow s n := by
          conv_lhs => rw [← htake]
          exact (List.take_prefix _ _).isInfix
        exact isInfix_mem_oneSidedWordFactors hfp hinf
      have hex_i : ∃ j : ℕ, infSlice w j s.length = s := mem_oneSidedWordFactors_iff.1 hs_fac
      let i := Nat.find hex_i
      have hi_eq : infSlice w i s.length = s := Nat.find_spec hex_i
      let u : Fin 2 → ℕ := ![i, s.length]
      have hu : foExtLieRep w (u 0) (u 1) n := by
        dsimp only [u, Matrix.cons_val_zero, Matrix.cons_val_one]
        refine ⟨hm1, hmn, (foPrim_iff hm1).2 (hi_eq.symm ▸ hs_prim),
          foAllPower_iff.2 ⟨hm1, hmn, hi_eq.symm ▸ hs_sub⟩,
          fun j hj ↦ foLessThanEq_iff.2 ?_, fun j hj ↦ ?_⟩
        · rw [hi_eq]
          have hcj : IsConjugate s (infSlice w j s.length) := by
            have hc := foConj_iff.1 hj
            rwa [hi_eq] at hc
          exact hs_min _ (isConjugate_trans hps hcj)
        · exact Nat.find_min' hex_i ((foFactorEq_iff.1 hj).symm.trans hi_eq)
      refine ⟨⟨u, hu⟩, Subtype.ext ?_⟩
      dsimp only [toClass, u, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hi_eq]
      exact (fracPowClass_eq_of_isConjugate hps n).symm
  have hfin_cls : Finite (extLieClassSet w n) := (extLieClassSet_finite w n).to_subtype
  have hfin_fib : Finite Fib := Finite.of_injective toClass hbij.1
  refine ⟨Set.toFinite Fib, ?_⟩
  rw [extLieComplexity_def, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (Equiv.ofBijective toClass hbij)

private lemma prefixLieRep_fiber_ncard {β : Type*} [LinearOrder β]
    (w : ℕ → β) (n : ℕ) :
    {u : Fin 2 → ℕ | foPrefixLieRep w (u 0) (u 1) n}.Finite ∧
      {u : Fin 2 → ℕ | foPrefixLieRep w (u 0) (u 1) n}.ncard + 1 = prefixLieComplexity w n := by
  classical
  let Fib := {u : Fin 2 → ℕ | foPrefixLieRep w (u 0) (u 1) n}
  let NonNil := {C ∈ prefixLieClassSetFinite (wordPrefix w n) | C ≠ ({[]} : Set (List β))}
  let toClass : Fib → NonNil := fun ⟨u, hu⟩ ↦ by
    obtain ⟨hm1, _, hallp, _, _⟩ := hu
    have hsub := foAllConjPref_iff.1 hallp
    have hne_cls : conjClass (infSlice w (u 0) (u 1)) ≠ {[]} := fun h ↦ by
      have hmem : infSlice w (u 0) (u 1) ∈ ({[]} : Set (List β)) :=
        h ▸ self_mem_conjClass _
      have := congrArg List.length (Set.mem_singleton_iff.1 hmem)
      simp only [length_infSlice, List.length_nil] at this; omega
    exact ⟨conjClass (infSlice w (u 0) (u 1)), ⟨⟨_, rfl, hsub⟩, hne_cls⟩⟩
  have hbij : Function.Bijective toClass := by
    constructor
    · rintro ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ heq
      have hval := congrArg Subtype.val heq
      dsimp only [toClass] at hval
      obtain ⟨_, _, _, hlex₁, hear₁⟩ := hu₁
      obtain ⟨_, _, _, hlex₂, hear₂⟩ := hu₂
      have hconj : IsConjugate (infSlice w (u₁ 0) (u₁ 1)) (infSlice w (u₂ 0) (u₂ 1)) :=
        conjClass_eq_iff.1 hval
      have hm_eq : u₁ 1 = u₂ 1 := by simpa using isConjugate_length_eq hconj
      have hconj' : IsConjugate (infSlice w (u₁ 0) (u₁ 1)) (infSlice w (u₂ 0) (u₁ 1)) :=
        hm_eq ▸ hconj
      have hle12 : infSlice w (u₁ 0) (u₁ 1) ≤ infSlice w (u₂ 0) (u₁ 1) :=
        foLessThanEq_iff.1 (hlex₁ (u₂ 0) (foConj_iff.2 hconj'))
      have hle21 : infSlice w (u₂ 0) (u₁ 1) ≤ infSlice w (u₁ 0) (u₁ 1) := by
        have hl2 := hlex₂ (u₁ 0)
        rw [← hm_eq] at hl2
        exact foLessThanEq_iff.1 (hl2 (foConj_iff.2 (isConjugate_symm hconj')))
      have hsl_eq : infSlice w (u₁ 0) (u₁ 1) = infSlice w (u₂ 0) (u₁ 1) :=
        le_antisymm hle12 hle21
      have hi12 : u₁ 0 ≤ u₂ 0 := hear₁ (u₂ 0) (foFactorEq_iff.2 hsl_eq)
      have hi21 : u₂ 0 ≤ u₁ 0 := by
        have he2 := hear₂ (u₁ 0)
        rw [← hm_eq] at he2
        exact he2 (foFactorEq_iff.2 hsl_eq.symm)
      have hi_eq : u₁ 0 = u₂ 0 := le_antisymm hi12 hi21
      ext r; fin_cases r <;> assumption
    · rintro ⟨C, ⟨⟨p, rfl, hsub⟩, hne_nil⟩⟩
      have hp_ne : p ≠ [] := fun h0 ↦ hne_nil (by simp [h0])
      obtain ⟨s, hps, hs_min⟩ := exists_lexLeast_conjugate hp_ne
      have hs_sub : conjClass s ⊆ finiteFactors (wordPrefix w n) :=
        (conjClass_eq_iff.2 hps) ▸ hsub
      have hs_mem : s ∈ finiteFactors (wordPrefix w n) := hs_sub (self_mem_conjClass s)
      have hmn : s.length ≤ n :=
        (length_le_of_mem_finiteFactors hs_mem).trans_eq (length_wordPrefix w n)
      have hm1 : 1 ≤ s.length :=
        (isConjugate_length_eq hps) ▸ List.length_pos_of_ne_nil hp_ne
      obtain ⟨j₀, _, hj₀⟩ := mem_finiteFactors_prefix_iff.1 hs_mem
      have hex_i : ∃ j : ℕ, infSlice w j s.length = s := ⟨j₀, hj₀⟩
      let i := Nat.find hex_i
      have hi_eq : infSlice w i s.length = s := Nat.find_spec hex_i
      let u : Fin 2 → ℕ := ![i, s.length]
      have hu : foPrefixLieRep w (u 0) (u 1) n := by
        dsimp only [u, Matrix.cons_val_zero, Matrix.cons_val_one]
        refine ⟨hm1, hmn, foAllConjPref_iff.2 (hi_eq.symm ▸ hs_sub),
          fun j hj ↦ foLessThanEq_iff.2 ?_, fun j hj ↦ ?_⟩
        · rw [hi_eq]
          have hcj : IsConjugate s (infSlice w j s.length) := by
            have hc := foConj_iff.1 hj
            rwa [hi_eq] at hc
          exact hs_min _ (isConjugate_trans hps hcj)
        · exact Nat.find_min' hex_i ((foFactorEq_iff.1 hj).symm.trans hi_eq)
      refine ⟨⟨u, hu⟩, Subtype.ext ?_⟩
      dsimp only [toClass, u, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hi_eq]
      exact (conjClass_eq_iff.2 hps).symm
  have hfin_all : (prefixLieClassSetFinite (wordPrefix w n)).Finite :=
    prefixLieClassSetFinite_finite (wordPrefix w n)
  have hfin_non : NonNil.Finite := hfin_all.subset fun _ h ↦ h.1
  have _ : Finite NonNil := hfin_non.to_subtype
  have _ : Finite Fib := Finite.of_injective toClass hbij.1
  refine ⟨Set.toFinite Fib, ?_⟩
  have hnil_mem : ({[]} : Set (List β)) ∈ prefixLieClassSetFinite (wordPrefix w n) :=
    ⟨[], conjClass_nil.symm, fun t ht ↦ by
      rw [Set.mem_singleton_iff.1 ht]; exact ⟨[], wordPrefix w n, by simp⟩⟩
  have hsplit : prefixLieClassSetFinite (wordPrefix w n) = insert ({[]} : Set (List β)) NonNil := by
    ext C; simp only [NonNil, Set.mem_insert_iff, Set.mem_sep_iff]
    exact ⟨fun h ↦ if h0 : C = {[]} then Or.inl h0 else Or.inr ⟨h, h0⟩,
      fun h ↦ h.elim (fun h0 ↦ h0 ▸ hnil_mem) And.left⟩
  have hnot : ({[]} : Set (List β)) ∉ NonNil := fun h ↦ h.2 rfl
  have hcard_eq : Fib.ncard = NonNil.ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_congr (Equiv.ofBijective toClass hbij)
  rw [prefixLieComplexity_def, hsplit, Set.ncard_insert_of_notMem hnot hfin_non, hcard_eq]

/-! #### Invariance of `extLieComplexity` and `prefixLieComplexity` under injective codings -/

private lemma infSlice_comp_map {β α : Type*} (f : β → α) (w : ℕ → β) (i m : ℕ) :
    infSlice (f ∘ w) i m = (infSlice w i m).map f := by
  refine List.ext_getElem (by simp) fun r hr _ ↦ ?_
  rw [getElem_infSlice, List.getElem_map, getElem_infSlice]
  rfl

private lemma isConjugate_map_iff {β α : Type*} {f : β → α} (hf : Function.Injective f)
    {u v : List β} : IsConjugate (u.map f) (v.map f) ↔ IsConjugate u v := by
  simp only [isConjugate_iff_exists_rotate]
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨k, ?_⟩, fun ⟨k, hk⟩ ↦ ⟨k, by rw [← List.map_rotate, hk]⟩⟩
  rw [← List.map_rotate] at hk
  exact List.map_injective_iff.2 hf hk

private lemma isPrimitive_map_iff {β α : Type*} {f : β → α} (hf : Function.Injective f)
    {u : List β} : IsPrimitive (u.map f) ↔ IsPrimitive u := by
  rw [isPrimitive_iff, isPrimitive_iff, ne_eq, List.map_eq_nil_iff, List.length_map]
  refine and_congr_right fun _ ↦ forall_congr' fun d ↦ imp_congr_right fun _ ↦
    imp_congr_right fun _ ↦ not_congr ?_
  rw [← List.map_rotate]
  exact ⟨fun h ↦ List.map_injective_iff.2 hf h, congrArg (List.map f)⟩

private lemma fracPow_map {β α : Type*} (f : β → α) {u : List β} (hu : u ≠ []) (n : ℕ) :
    fracPow (u.map f) n = (fracPow u n).map f := by
  have huf : u.map f ≠ [] := by simpa using hu
  refine List.ext_getElem (by simp [length_fracPow hu, length_fracPow huf]) fun j hj _ ↦ ?_
  rw [length_fracPow huf] at hj
  rw [getElem_fracPow huf hj, List.getElem_map, List.getElem_map, getElem_fracPow hu hj]
  simp

private lemma mem_factors_map_iff {β α : Type*} (f : β → α)
    {w : ℕ → β} {u : List α} :
    u ∈ oneSidedWordFactors (f ∘ w) ↔ ∃ v ∈ oneSidedWordFactors w, u = v.map f := by
  simp only [mem_oneSidedWordFactors_iff]
  constructor
  · rintro ⟨i, hi⟩
    rw [infSlice_comp_map] at hi
    exact ⟨infSlice w i u.length, ⟨i, by simp⟩, hi.symm⟩
  · rintro ⟨v, ⟨i, hi⟩, rfl⟩
    exact ⟨i, by rw [List.length_map, infSlice_comp_map, hi]⟩

private lemma extLieComplexity_comp_of_injective {β α : Type*} (w : ℕ → β) {f : β → α}
    (hf : Function.Injective f) (n : ℕ) :
    extLieComplexity (f ∘ w) n = extLieComplexity w n := by
  have himg : extLieClassSet (f ∘ w) n =
      (fun S : Set (List β) ↦ List.map f '' S) '' extLieClassSet w n := by
    ext T
    simp only [mem_extLieClassSet_iff, Set.mem_image]
    constructor
    · rintro ⟨p, hp_fac, hp_prim, hp_le, rfl, hsub⟩
      obtain ⟨q, hq_fac, rfl⟩ := (mem_factors_map_iff f).1 hp_fac
      have hq_prim : IsPrimitive q := (isPrimitive_map_iff hf).1 hp_prim
      have hq_ne : q ≠ [] := (isPrimitive_iff.1 hq_prim).1
      have hfp_eq : fracPowClass (q.map f) n = List.map f '' fracPowClass q n := by
        ext x; simp only [mem_fracPowClass_iff, Set.mem_image]
        constructor
        · rintro ⟨v, hv, rfl⟩
          obtain ⟨k, rfl⟩ := isConjugate_iff_exists_rotate.1 hv
          rw [← List.map_rotate, fracPow_map f (by simpa using hq_ne)]
          exact ⟨fracPow (q.rotate k) n,
            ⟨q.rotate k, isConjugate_iff_exists_rotate.2 ⟨k, rfl⟩, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
          have hu_ne : u ≠ [] := List.ne_nil_of_length_pos
            ((isConjugate_length_eq hu).symm ▸ List.length_pos_of_ne_nil hq_ne)
          exact ⟨u.map f, (isConjugate_map_iff hf).2 hu, fracPow_map f hu_ne n⟩
      refine ⟨fracPowClass q n, ⟨q, hq_fac, hq_prim, by simpa using hp_le, rfl, ?_⟩, hfp_eq.symm⟩
      intro y hy
      obtain ⟨z, hz_fac, hzy⟩ := (mem_factors_map_iff f).1
        (hsub (hfp_eq.symm ▸ Set.mem_image_of_mem _ hy))
      exact (List.map_injective_iff.2 hf hzy.symm) ▸ hz_fac
    · rintro ⟨_, ⟨q, hq_fac, hq_prim, hq_le, rfl, hsub⟩, rfl⟩
      have hq_ne : q ≠ [] := (isPrimitive_iff.1 hq_prim).1
      have hfp_eq : List.map f '' fracPowClass q n = fracPowClass (q.map f) n := by
        ext x; simp only [Set.mem_image, mem_fracPowClass_iff]
        constructor
        · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
          have hu_ne : u ≠ [] := List.ne_nil_of_length_pos
            ((isConjugate_length_eq hu).symm ▸ List.length_pos_of_ne_nil hq_ne)
          exact ⟨u.map f, (isConjugate_map_iff hf).2 hu, fracPow_map f hu_ne n⟩
        · rintro ⟨v, hv, rfl⟩
          obtain ⟨k, rfl⟩ := isConjugate_iff_exists_rotate.1 hv
          rw [← List.map_rotate, fracPow_map f (by simpa using hq_ne)]
          exact ⟨_, ⟨q.rotate k, isConjugate_iff_exists_rotate.2 ⟨k, rfl⟩, rfl⟩, rfl⟩
      refine ⟨q.map f, (mem_factors_map_iff f).2 ⟨q, hq_fac, rfl⟩,
        (isPrimitive_map_iff hf).2 hq_prim, by simpa using hq_le, hfp_eq, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      exact (mem_factors_map_iff f).2 ⟨y, hsub hy, rfl⟩
  rw [extLieComplexity_def, extLieComplexity_def, himg]
  exact Set.ncard_image_of_injective _ (Set.image_injective.2 (List.map_injective_iff.2 hf))

private lemma prefixLieComplexity_comp_of_injective {β α : Type*} (w : ℕ → β) {f : β → α}
    (hf : Function.Injective f) (n : ℕ) :
    prefixLieComplexity (f ∘ w) n = prefixLieComplexity w n := by
  have hw_pref : wordPrefix (f ∘ w) n = (wordPrefix w n).map f := infSlice_comp_map f w 0 n
  have hconj_map : ∀ q : List β, conjClass (q.map f) = List.map f '' conjClass q := fun q ↦ by
    ext x; simp only [mem_conjClass_iff, isConjugate_iff_exists_rotate, Set.mem_image]
    constructor
    · rintro ⟨k, rfl⟩; exact ⟨q.rotate k, ⟨k, rfl⟩, List.map_rotate f q k⟩
    · rintro ⟨_, ⟨k, rfl⟩, rfl⟩; exact ⟨k, (List.map_rotate f q k).symm⟩
  have himg : prefixLieClassSetFinite (wordPrefix (f ∘ w) n) =
      (fun C : Set (List β) ↦ List.map f '' C) '' prefixLieClassSetFinite (wordPrefix w n) := by
    ext T; simp only [mem_prefixLieClassSetFinite_iff, Set.mem_image]
    constructor
    · rintro ⟨p, rfl, hsub⟩
      obtain ⟨j₀, _, hj₀⟩ := mem_finiteFactors_prefix_iff.1 (hsub (self_mem_conjClass p))
      rw [infSlice_comp_map] at hj₀
      set q := infSlice w j₀ p.length
      refine ⟨conjClass q, ⟨q, rfl, fun y hy ↦ ?_⟩, ?_⟩
      · obtain ⟨j, hjn, hj⟩ := mem_finiteFactors_prefix_iff.1
          (hsub (hj₀ ▸ (isConjugate_map_iff hf).2 hy))
        rw [List.length_map] at hjn hj
        rw [infSlice_comp_map] at hj
        exact mem_finiteFactors_prefix_iff.2 ⟨j, hjn, List.map_injective_iff.2 hf hj⟩
      · rw [← hconj_map q, hj₀]
    · rintro ⟨_, ⟨q, rfl, hsub⟩, rfl⟩
      refine ⟨q.map f, (hconj_map q).symm, ?_⟩
      rw [hw_pref]
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨s, t, hst⟩ := hsub hy
      exact ⟨s.map f, t.map f, by simp [← List.map_append, hst]⟩
  rw [prefixLieComplexity_def, prefixLieComplexity_def, himg]
  exact Set.ncard_image_of_injective _ (Set.image_injective.2 (List.map_injective_iff.2 hf))

/-! #### Theorem `auto` over `[Finite β] [LinearOrder β]` and over arbitrary `{α : Type*}` -/

private lemma theorem_auto_fintype_linearOrder {k : ℕ} [NeZero k] (hk : 2 ≤ k)
    {β : Type*} [Finite β] [LinearOrder β] {w : ℕ → β} (hw : IsAutomatic k w) :
    IsAutomatic k (extLieComplexity w) ∧
      IsAutomatic k (diffPrefixLieComplexity w) ∧
      IsKRegular ℤ k (fun n ↦ (prefixLieComplexity w n : ℤ)) ∧
      IsRegularSeq k (fun n ↦ (prefixLieComplexity w n : ℤ)) := by
  -- 1. Extended Lie complexity is k-regular and bounded, hence k-automatic
  have hrel_ext : IsAutomaticRel k (fun x : Fin 3 → ℕ ↦ foExtLieRep w (x 0) (x 1) (x 2)) :=
    isAutomaticRel_foExtLieRep hk hw
  have hsnoc_ext : ∀ (u : Fin 2 → ℕ) (n : ℕ),
      foExtLieRep w ((Fin.snoc u n : Fin 3 → ℕ) 0) ((Fin.snoc u n : Fin 3 → ℕ) 1)
        ((Fin.snoc u n : Fin 3 → ℕ) 2) ↔ foExtLieRep w (u 0) (u 1) n := fun u n ↦ by
    have h0 : (Fin.snoc u n : Fin 3 → ℕ) 0 = u 0 := by simp [Fin.snoc]
    have h1 : (Fin.snoc u n : Fin 3 → ℕ) 1 = u 1 := by simp [Fin.snoc]
    have h2 : (Fin.snoc u n : Fin 3 → ℕ) 2 = n := by simp [Fin.snoc]
    rw [h0, h1, h2]
  have hfin_ext : ∀ n, {u : Fin 2 → ℕ |
      foExtLieRep w ((Fin.snoc u n : Fin 3 → ℕ) 0) ((Fin.snoc u n : Fin 3 → ℕ) 1)
        ((Fin.snoc u n : Fin 3 → ℕ) 2)}.Finite := fun n ↦ by
    simpa only [hsnoc_ext] using (extLieRep_fiber_ncard w n).1
  have hreg_ext : IsRegularSeq k (fun n ↦ (extLieComplexity w n : ℤ)) := by
    have hr := hrel_ext.isRegularSeq_ncard hk hfin_ext
    have heq : (fun n ↦ ({u : Fin 2 → ℕ |
          foExtLieRep w ((Fin.snoc u n : Fin 3 → ℕ) 0) ((Fin.snoc u n : Fin 3 → ℕ) 1)
            ((Fin.snoc u n : Fin 3 → ℕ) 2)}.ncard : ℤ)) =
        fun n ↦ (extLieComplexity w n : ℤ) := by
      funext n; simp only [hsnoc_ext, (extLieRep_fiber_ncard w n).2]
    exact heq ▸ hr
  obtain ⟨B, hB⟩ := oneSidedComplexity_sub_bdd_of_isAutomatic hw
  have hbdd_ext : (Set.range fun n ↦ (extLieComplexity w n : ℤ)).Finite := by
    refine ((Set.finite_le_nat (B + 1)).image (Nat.cast : ℕ → ℤ)).subset ?_
    rintro _ ⟨n, rfl⟩
    refine ⟨extLieComplexity w n, ?_, rfl⟩
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
      have h1 := extLieComplexity_le_complexity_sub_add_one w hn1
      have h2 := hB (n - 1)
      rw [Nat.sub_add_cancel hn1] at h2
      change extLieComplexity w n ≤ B + 1
      omega
  have hauto_ext_int : IsAutomatic k (fun n ↦ (extLieComplexity w n : ℤ)) :=
    hreg_ext.isAutomatic_of_finite_range hk hbdd_ext
  have hauto_ext : IsAutomatic k (extLieComplexity w) := by
    have hmap := hauto_ext_int.map Int.toNat
    simpa using hmap
  -- 2. Prefix Lie complexity is (ℤ, k)-regular and k-regular
  have hrel_pref : IsAutomaticRel k (fun x : Fin 3 → ℕ ↦ foPrefixLieRep w (x 0) (x 1) (x 2)) :=
    isAutomaticRel_foPrefixLieRep hk hw
  have hsnoc_pref : ∀ (u : Fin 2 → ℕ) (n : ℕ),
      foPrefixLieRep w ((Fin.snoc u n : Fin 3 → ℕ) 0) ((Fin.snoc u n : Fin 3 → ℕ) 1)
        ((Fin.snoc u n : Fin 3 → ℕ) 2) ↔ foPrefixLieRep w (u 0) (u 1) n := fun u n ↦ by
    have h0 : (Fin.snoc u n : Fin 3 → ℕ) 0 = u 0 := by simp [Fin.snoc]
    have h1 : (Fin.snoc u n : Fin 3 → ℕ) 1 = u 1 := by simp [Fin.snoc]
    have h2 : (Fin.snoc u n : Fin 3 → ℕ) 2 = n := by simp [Fin.snoc]
    rw [h0, h1, h2]
  have hfin_pref : ∀ n, {u : Fin 2 → ℕ |
      foPrefixLieRep w ((Fin.snoc u n : Fin 3 → ℕ) 0) ((Fin.snoc u n : Fin 3 → ℕ) 1)
        ((Fin.snoc u n : Fin 3 → ℕ) 2)}.Finite := fun n ↦ by
    simpa only [hsnoc_pref] using (prefixLieRep_fiber_ncard w n).1
  have hreg_pref_sub : IsRegularSeq k
      (fun n ↦ ({u : Fin 2 → ℕ | foPrefixLieRep w (u 0) (u 1) n}.ncard : ℤ)) := by
    have hr := hrel_pref.isRegularSeq_ncard hk hfin_pref
    have heq : (fun n ↦ ({u : Fin 2 → ℕ |
          foPrefixLieRep w ((Fin.snoc u n : Fin 3 → ℕ) 0) ((Fin.snoc u n : Fin 3 → ℕ) 1)
            ((Fin.snoc u n : Fin 3 → ℕ) 2)}.ncard : ℤ)) =
        fun n ↦ ({u : Fin 2 → ℕ | foPrefixLieRep w (u 0) (u 1) n}.ncard : ℤ) := by
      funext n; simp only [hsnoc_pref]
    exact heq ▸ hr
  have hreg_pref : IsRegularSeq k (fun n ↦ (prefixLieComplexity w n : ℤ)) := by
    have h1 := hreg_pref_sub.add (isRegularSeq_const k (1 : ℤ))
    have heq : (fun n ↦ ({u : Fin 2 → ℕ | foPrefixLieRep w (u 0) (u 1) n}.ncard : ℤ)) +
        (fun _ ↦ (1 : ℤ)) = fun n ↦ (prefixLieComplexity w n : ℤ) := by
      funext n
      change ({u : Fin 2 → ℕ | foPrefixLieRep w (u 0) (u 1) n}.ncard : ℤ) + 1 =
        (prefixLieComplexity w n : ℤ)
      exact_mod_cast (prefixLieRep_fiber_ncard w n).2
    exact heq ▸ h1
  have hkreg_pref : IsKRegular ℤ k (fun n ↦ (prefixLieComplexity w n : ℤ)) :=
    (isKRegular_int_iff_isRegularSeq hk).2 hreg_pref
  -- 3. ΔpL_w is (ℤ, k)-regular and {0, 1}-valued, hence k-automatic
  have hkreg_diff : IsKRegular ℤ k (fun n ↦ (diffPrefixLieComplexity w n : ℤ)) := by
    have hd :=
      hkreg_pref.comp_add_one_of_isNoetherianRing.sub_of_isNoetherianRing hkreg_pref
    have heq : (fun n ↦ (prefixLieComplexity w (n + 1) : ℤ)) -
        (fun n ↦ (prefixLieComplexity w n : ℤ)) =
        fun n ↦ (diffPrefixLieComplexity w n : ℤ) := by
      funext n
      change (prefixLieComplexity w (n + 1) : ℤ) - (prefixLieComplexity w n : ℤ) =
        (diffPrefixLieComplexity w n : ℤ)
      rw [diffPrefixLieComplexity_def, Nat.cast_sub (prefixLieComplexity_mono w n)]
    exact heq ▸ hd
  have hreg_diff : IsRegularSeq k (fun n ↦ (diffPrefixLieComplexity w n : ℤ)) :=
    (isKRegular_int_iff_isRegularSeq hk).1 hkreg_diff
  have hbdd_diff : (Set.range fun n ↦ (diffPrefixLieComplexity w n : ℤ)).Finite := by
    refine ((Set.finite_singleton (0 : ℤ)).insert 1).subset ?_
    rintro _ ⟨n, rfl⟩
    rcases diffPrefixLieComplexity_eq_zero_or_one w n with h0 | h1
    · simp [h0]
    · simp [h1]
  have hauto_diff : IsAutomatic k (diffPrefixLieComplexity w) := by
    have hmap := (hreg_diff.isAutomatic_of_finite_range hk hbdd_diff).map Int.toNat
    simpa using hmap
  exact ⟨hauto_ext, hauto_diff, hkreg_pref, hreg_pref⟩

private lemma exists_fin_coding_of_isAutomatic {k : ℕ} [NeZero k] {α : Type*}
    {w : ℕ → α} (hw : IsAutomatic k w) :
    ∃ (N : ℕ) (wFin : ℕ → Fin N) (f : Fin N → α),
      IsAutomatic k wFin ∧ Function.Injective f ∧ w = f ∘ wFin := by
  classical
  have _ : Finite (Set.range w) := hw.finite_range.to_subtype
  obtain ⟨N, ⟨e⟩⟩ := Finite.exists_equiv_fin (Set.range w)
  let g : α → Fin N := fun a ↦ if ha : a ∈ Set.range w then e ⟨a, ha⟩ else e ⟨w 0, 0, rfl⟩
  refine ⟨N, g ∘ w, Subtype.val ∘ e.symm, hw.map g,
    Subtype.val_injective.comp e.symm.injective, ?_⟩
  funext i; simp [g]

/-- **Theorem `auto`, first conclusion (`Few.tex:8-11`)**: if `w` is a `k`-automatic sequence
(`2 ≤ k`), then its extended Lie complexity sequence `extLieComplexity w` is `k`-automatic. -/
theorem isAutomatic_extLieComplexity {k : ℕ} [NeZero k] (hk : 2 ≤ k) {α : Type*}
    {w : ℕ → α} (hw : IsAutomatic k w) :
    IsAutomatic k (extLieComplexity w) := by
  obtain ⟨_, wFin, f, hwFin, hf_inj, hw_eq⟩ := exists_fin_coding_of_isAutomatic hw
  have hcomp : extLieComplexity w = extLieComplexity wFin := by
    funext n
    rw [hw_eq, extLieComplexity_comp_of_injective wFin hf_inj n]
  rw [hcomp]
  exact (theorem_auto_fintype_linearOrder hk hwFin).1

/-- **Theorem `auto`, second conclusion (`Few.tex:8-11`)**: if `w` is a `k`-automatic sequence
(`2 ≤ k`), then its first-difference prefix Lie complexity sequence `diffPrefixLieComplexity w` is
`k`-automatic. -/
theorem isAutomatic_diffPrefixLieComplexity {k : ℕ} [NeZero k] (hk : 2 ≤ k) {α : Type*}
    {w : ℕ → α} (hw : IsAutomatic k w) :
    IsAutomatic k (diffPrefixLieComplexity w) := by
  obtain ⟨_, wFin, f, hwFin, hf_inj, hw_eq⟩ := exists_fin_coding_of_isAutomatic hw
  have hcomp : diffPrefixLieComplexity w = diffPrefixLieComplexity wFin := by
    funext n
    rw [diffPrefixLieComplexity_def, diffPrefixLieComplexity_def, hw_eq,
      prefixLieComplexity_comp_of_injective wFin hf_inj (n + 1),
      prefixLieComplexity_comp_of_injective wFin hf_inj n]
  rw [hcomp]
  exact (theorem_auto_fintype_linearOrder hk hwFin).2.1

/-- **Theorem `auto`, third conclusion in MSD-first matrix form (`Few.tex:8-11`)**: if `w` is a
`k`-automatic sequence (`2 ≤ k`), then `n ↦ (prefixLieComplexity w n : ℤ)` is `k`-regular. -/
theorem isRegularSeq_prefixLieComplexity {k : ℕ} [NeZero k] (hk : 2 ≤ k) {α : Type*}
    {w : ℕ → α} (hw : IsAutomatic k w) :
    IsRegularSeq k (fun n ↦ (prefixLieComplexity w n : ℤ)) := by
  obtain ⟨_, wFin, f, hwFin, hf_inj, hw_eq⟩ := exists_fin_coding_of_isAutomatic hw
  have hcomp : (fun n ↦ (prefixLieComplexity w n : ℤ)) =
      fun n ↦ (prefixLieComplexity wFin n : ℤ) := by
    funext n; rw [hw_eq, prefixLieComplexity_comp_of_injective wFin hf_inj n]
  rw [hcomp]
  exact (theorem_auto_fintype_linearOrder hk hwFin).2.2.2

/-- **Theorem `auto`, third conclusion in `(ℤ, k)`-kernel form (`Few.tex:8-11`)**: if `w` is a
`k`-automatic sequence (`2 ≤ k`), then `n ↦ (prefixLieComplexity w n : ℤ)` satisfies
`TauCeti.IsKRegular ℤ k`. -/
theorem isKRegular_prefixLieComplexity {k : ℕ} [NeZero k] (hk : 2 ≤ k) {α : Type*}
    {w : ℕ → α} (hw : IsAutomatic k w) :
    IsKRegular ℤ k (fun n ↦ (prefixLieComplexity w n : ℤ)) :=
  (isKRegular_int_iff_isRegularSeq hk).2 (isRegularSeq_prefixLieComplexity hk hw)

/-- **Combined statement of Theorem `auto` (`Few.tex:8-11`)**. -/
theorem automaticity_lieComplexities {k : ℕ} [NeZero k] (hk : 2 ≤ k) {α : Type*}
    {w : ℕ → α} (hw : IsAutomatic k w) :
    IsAutomatic k (extLieComplexity w) ∧
      IsAutomatic k (diffPrefixLieComplexity w) ∧
      IsRegularSeq k (fun n ↦ (prefixLieComplexity w n : ℤ)) ∧
      IsKRegular ℤ k (fun n ↦ (prefixLieComplexity w n : ℤ)) :=
  ⟨isAutomatic_extLieComplexity hk hw, isAutomatic_diffPrefixLieComplexity hk hw,
    isRegularSeq_prefixLieComplexity hk hw, isKRegular_prefixLieComplexity hk hw⟩

end TheoremAuto

end Papers.arxiv_2207_05859
