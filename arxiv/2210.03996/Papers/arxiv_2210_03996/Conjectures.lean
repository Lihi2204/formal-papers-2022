module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Shallit, "Some Tribonacci
   Conjectures", arXiv:2210.03996v1, https://arxiv.org/abs/2210.03996v1. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.TribonacciWord
public import Mathlib.Computability.DFA
public import Papers.arxiv_2210_03996.Defs
public import Papers.arxiv_2210_03996.SynchronizedAutomata

import Mathlib.Basic.Finite.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 3.1 Equivalence Index and Section 4 Tribonacci Conjectures

This module formalizes Section 3.1 (the synchronized languages `L` and `L'`, the bounded-length
equivalence relation `≡_i`, and finiteness of its equivalence classes) and all three Section 4
conjectures from Jeffrey Shallit, *Some Tribonacci Conjectures* (`arXiv:2210.03996v1`,
2022-10-08):

* **Section 3.1 & Remark 2**: `tribSyncLanguage`, `tribSyncLanguageNo111`,
  `boundedRightCongruence`, and `finite_quotient_boundedRightCongruence`.
* **Conjecture 3 (Fokkink)**: for all `n ≥ 1`, either `X(Y(n)) = X(n) + Y(n)` or
  `X(Y(n)) = X(n) + Y(n) - 1`.
* **Conjecture 4 (Cassaigne)**: for all `n ≥ 1`:
  1. either `X(Y(n)) = X(n) + Y(n)` or `Y(X(n)) = X(n) + Y(n)`; and
  2. `Y(X(n)) ≤ X(n) + Y(n)` and `X(n) + Y(n) - Y(X(n)) ∈ {0, 1, 2}`.
* **Conjecture 5 (Rust disproof)**: `¬ rustProp 20`, `¬ ∀ n ≥ 1, rustProp n`, and infinitely many
  counterexamples `∀ m, ∃ n > m, ¬ rustProp n`, constructed explicitly from the `No111` family
  `1 0^k 10110 + 1` (`k ≥ 3`).

## Main declarations

* `Papers.arxiv_2210_03996.tribSyncLanguage`,
  `Papers.arxiv_2210_03996.tribSyncLanguageNo111`: Section 3.1 and Remark 2 languages.
* `Papers.arxiv_2210_03996.boundedRightCongruence`,
  `Papers.arxiv_2210_03996.finite_quotient_boundedRightCongruence`: bounded-horizon Myhill–Nerode
  equivalence relation `≡_i` and finiteness of its quotient.
* `Papers.arxiv_2210_03996.fokkink_cassaigne_trichotomy`: exact `(X(Y(n)), Y(X(n)))` trichotomy
  derived from `tribState_sub_opX_cases`.
* `Papers.arxiv_2210_03996.conjecture3_fokkink`: proof of Fokkink's conjecture.
* `Papers.arxiv_2210_03996.conjecture4_cassaigne_part1`,
  `Papers.arxiv_2210_03996.conjecture4_cassaigne_part2`: proofs of Cassaigne's two conjectures.
* `Papers.arxiv_2210_03996.rustProp_20_false`, `Papers.arxiv_2210_03996.not_forall_rustProp`,
  `Papers.arxiv_2210_03996.rustProp_infinitely_many_counterexamples`: refutation of Rust's
  conjecture.

## Source correspondence

Corresponds to Section 3.1 & Remark 2 (lines 225–269) and Section 4 (lines 341–407) of Jeffrey
Shallit, *Some Tribonacci Conjectures*, `arXiv:2210.03996v1` (2022-10-08).

## Formalization Notes

None (in Section 3.1, the decoding `[·]_T` in `L` and `L'` uses the repaired definition
`paperBracketRepaired = List.tribVal`).
-/

@[expose] public section

namespace Papers.arxiv_2210_03996

/-! ### 1. Section 3.1: Synchronized languages `L`, `L'`, and finite-index `≡_i` -/

private lemma zip_map_fst_snd {α β : Type*} (p : List (α × β)) :
    (p.map Prod.fst).zip (p.map Prod.snd) = p := by
  induction p with
  | nil => rfl
  | cons ab p ih => simp [ih]

/-- The Section 3.1 synchronized language `L` associated with a sequence `x : ℕ → ℕ`: equal-length
pairs `(w, z)` (encoded as `w.zip z : List (Bool × Bool)`) with `[w]_T = n` and `[z]_T = x n`. -/
def tribSyncLanguage (x : ℕ → ℕ) : Language (Bool × Bool) :=
  { p | ∃ (w z : List Bool) (n : ℕ),
    w.length = z.length ∧ p = w.zip z ∧
      paperBracketRepaired w = n ∧ paperBracketRepaired z = x n }

/-- Remark 2 alternative language `L'`, additionally requiring `w.No111` and `z.No111`. -/
def tribSyncLanguageNo111 (x : ℕ → ℕ) : Language (Bool × Bool) :=
  { p | p ∈ tribSyncLanguage x ∧ (p.map Prod.fst).No111 ∧ (p.map Prod.snd).No111 }

/-- Membership characterization for `tribSyncLanguage`. -/
@[simp]
theorem mem_tribSyncLanguage_iff {x : ℕ → ℕ} {p : List (Bool × Bool)} :
    p ∈ tribSyncLanguage x ↔ (p.map Prod.snd).tribVal = x (p.map Prod.fst).tribVal := by
  constructor
  · rintro ⟨w, z, n, hlen, rfl, rfl, hzx⟩
    rw [List.map_fst_zip hlen.le, List.map_snd_zip hlen.symm.le]
    exact hzx
  · intro h
    refine ⟨p.map Prod.fst, p.map Prod.snd, (p.map Prod.fst).tribVal, by simp, ?_, rfl, h⟩
    exact (zip_map_fst_snd p).symm

/-- Membership characterization for `tribSyncLanguageNo111`. -/
@[simp]
theorem mem_tribSyncLanguageNo111_iff {x : ℕ → ℕ} {p : List (Bool × Bool)} :
    p ∈ tribSyncLanguageNo111 x ↔
      (p.map Prod.fst).No111 ∧ (p.map Prod.snd).No111 ∧
        (p.map Prod.snd).tribVal = x (p.map Prod.fst).tribVal := by
  change (p ∈ tribSyncLanguage x ∧ (p.map Prod.fst).No111 ∧ (p.map Prod.snd).No111) ↔ _
  rw [mem_tribSyncLanguage_iff]
  tauto

/-- On canonical padded representations, `tribSyncLanguage x` tests `y = x n`. -/
theorem mem_tribSyncLanguage_tribPadPair_iff (x : ℕ → ℕ) (n y : ℕ) :
    tribPadPair n y ∈ tribSyncLanguage x ↔ y = x n := by
  have ⟨_, _, hvn, hvy⟩ := tribPadPair_spec n y
  rw [mem_tribSyncLanguage_iff, hvn, hvy]

/-- On canonical padded representations, `tribSyncLanguageNo111 x` tests `y = x n`. -/
theorem mem_tribSyncLanguageNo111_tribPadPair_iff (x : ℕ → ℕ) (n y : ℕ) :
    tribPadPair n y ∈ tribSyncLanguageNo111 x ↔ y = x n := by
  have ⟨hw, hz, hvn, hvy⟩ := tribPadPair_spec n y
  rw [mem_tribSyncLanguageNo111_iff, hvn, hvy]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hw, hz, h⟩⟩

/-- Exact language equality `xautDFA.accepts = tribSyncLanguageNo111 gameX`. -/
theorem xautDFA_accepts_eq_tribSyncLanguageNo111 :
    xautDFA.accepts = tribSyncLanguageNo111 gameX := by
  ext p
  exact (mem_accepts_xautDFA_iff p).trans mem_tribSyncLanguageNo111_iff.symm

/-- Exact language equality `yautDFA.accepts = tribSyncLanguageNo111 gameY`. -/
theorem yautDFA_accepts_eq_tribSyncLanguageNo111 :
    yautDFA.accepts = tribSyncLanguageNo111 gameY := by
  ext p
  exact (mem_accepts_yautDFA_iff p).trans mem_tribSyncLanguageNo111_iff.symm

/-- The Section 3.1 depth-`i` equivalence relation `r ≡_i s` relative to language `L`:
`r ++ t ∈ L ↔ s ++ t ∈ L` for all `t` with `|t| ≤ i`. -/
def boundedRightCongruence {α : Type*} (L : Language α) (i : ℕ) (r s : List α) : Prop :=
  ∀ t : List α, t.length ≤ i → (r ++ t ∈ L ↔ s ++ t ∈ L)

/-- Definitional expansion of `boundedRightCongruence`. -/
theorem boundedRightCongruence_def {α : Type*} (L : Language α) (i : ℕ) (r s : List α) :
    boundedRightCongruence L i r s = ∀ t : List α, t.length ≤ i → (r ++ t ∈ L ↔ s ++ t ∈ L) :=
  rfl

/-- `boundedRightCongruence L i` is an equivalence relation on `List α`. -/
theorem boundedRightCongruence_equivalence {α : Type*} (L : Language α) (i : ℕ) :
    Equivalence (boundedRightCongruence L i) where
  refl _ _ _ := Iff.rfl
  symm h t ht := (h t ht).symm
  trans h₁ h₂ t ht := (h₁ t ht).trans (h₂ t ht)

/-- Setoid associated with `boundedRightCongruence L i`. -/
def boundedRightCongruenceSetoid {α : Type*} (L : Language α) (i : ℕ) : Setoid (List α) :=
  ⟨boundedRightCongruence L i, boundedRightCongruence_equivalence L i⟩

/-- Section 3.1 claim (lines 241–242): for any finite alphabet `α`, any language `L : Language α`,
and any horizon `i : ℕ`, `≡_i` partitions `List α` into finitely many equivalence classes. -/
theorem finite_quotient_boundedRightCongruence {α : Type*} [Finite α]
    (L : Language α) (i : ℕ) :
    Finite (Quotient (boundedRightCongruenceSetoid L i)) := by
  classical
  have hfinWords : Finite { t : List α // t.length ≤ i } := by
    let encode : { t : List α // t.length ≤ i } → Σ k : Fin (i + 1), Fin k → α :=
      fun t ↦ ⟨⟨t.1.length, Nat.lt_succ_of_le t.2⟩, fun j ↦ t.1[j]⟩
    refine Finite.of_injective encode fun a b hab ↦ ?_
    rcases a with ⟨wa, ha⟩
    rcases b with ⟨wb, hb⟩
    have hlen : wa.length = wb.length := by
      have hf := congrArg Sigma.fst hab
      exact congrArg Fin.val hf
    apply Subtype.ext
    apply List.ext_getElem hlen
    intro k hk1 hk2
    have hk_eq := Sigma.ext_iff.mp hab
    have hfun : HEq (fun j : Fin wa.length ↦ wa[j]) (fun j : Fin wb.length ↦ wb[j]) := hk_eq.2
    have heq_apply :
        ∀ {m n : ℕ} (hmn : m = n) (f : Fin m → α) (g : Fin n → α),
          HEq f g → ∀ (j : ℕ) (hjm : j < m) (hjn : j < n), f ⟨j, hjm⟩ = g ⟨j, hjn⟩ := by
      intro m n hmn f g hfg j hjm hjn
      subst hmn
      have hfg' : f = g := eq_of_heq hfg
      subst hfg'
      rfl
    exact heq_apply hlen _ _ hfun k hk1 hk2
  let signature : Quotient (boundedRightCongruenceSetoid L i) →
      ({ t : List α // t.length ≤ i } → Bool) :=
    Quotient.lift (fun r t ↦ decide (r ++ t.1 ∈ L)) fun r s hrs ↦ by
      funext t
      exact decide_eq_decide.mpr (hrs t.1 t.2)
  refine Finite.of_injective signature fun q₁ q₂ hq ↦ ?_
  induction q₁ using Quotient.inductionOn with
  | h r =>
    induction q₂ using Quotient.inductionOn with
    | h s =>
      apply Quotient.sound
      intro t ht
      have hsig := congrFun hq ⟨t, ht⟩
      simpa [signature] using hsig

/-- Specialization of Section 3.1 to `tribSyncLanguage x`: `≡_i` has finitely many classes. -/
theorem finite_quotient_tribSyncLanguage (x : ℕ → ℕ) (i : ℕ) :
    Finite (Quotient (boundedRightCongruenceSetoid (tribSyncLanguage x) i)) :=
  finite_quotient_boundedRightCongruence (tribSyncLanguage x) i

/-- Specialization of Remark 2 to `tribSyncLanguageNo111 x`: `≡_i` has finitely many classes. -/
theorem finite_quotient_tribSyncLanguageNo111 (x : ℕ → ℕ) (i : ℕ) :
    Finite (Quotient (boundedRightCongruenceSetoid (tribSyncLanguageNo111 x) i)) :=
  finite_quotient_boundedRightCongruence (tribSyncLanguageNo111 x) i

/-! ### 2. Section 4: Fokkink's and Cassaigne's Conjectures (Conjectures 3 & 4) -/

private lemma tribShift_eq_tribValDot_step {w : List Bool} (hw : w.No111) :
    (Nat.tribShift w.tribVal : ℤ) = tribValDot (List.tribStep (List.tribState w) false) := by
  rw [Nat.tribShift_eq_tribState, List.tribState_tribRep_tribVal hw, tribValDot_def,
    List.tribStep_def]
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
  ring

private lemma tribShift_succ_of_tribWord_eq_one {k : ℕ} (hk : List.tribWord k = 1) :
    Nat.tribShift (k + 1) = Nat.tribShift k + 2 := by
  rw [List.tribShift_eq_add_tribZeroCount_tribOneCount,
    List.tribShift_eq_add_tribZeroCount_tribOneCount, List.tribZeroCount_succ,
    List.tribOneCount_succ, hk]
  have h0 : (1 : Fin 3) ≠ 0 := by decide
  simp [h0]
  omega

/-- Exact trichotomy for `(X(Y(n)), Y(X(n)))` relative to `X(n) + Y(n)` for all `n ≥ 1`. -/
theorem fokkink_cassaigne_trichotomy {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ gameX n + gameY n ∧
      ((gameX (gameY n) = gameX n + gameY n - 1 ∧ gameY (gameX n) = gameX n + gameY n) ∨
       (gameX (gameY n) = gameX n + gameY n ∧ 1 ≤ gameX n + gameY n ∧
          gameY (gameX n) = gameX n + gameY n - 1) ∨
       (gameX (gameY n) = gameX n + gameY n ∧ 2 ≤ gameX n + gameY n ∧
          gameY (gameX n) = gameX n + gameY n - 2)) := by
  have hXY_pos : 1 ≤ gameX n + gameY n := by
    have := (gameX_pos_and_lt_gameY hn).1
    omega
  refine ⟨hXY_pos, ?_⟩
  let m := n - 1
  let k := m + List.tribZeroCount m
  have hm1 : m + 1 = n := Nat.sub_add_cancel hn
  have hXn : gameX n = k + 1 := by
    rw [theorem9_formula hn]
    change List.tribZeroCount m + n = m + List.tribZeroCount m + 1
    omega
  have hYn : gameY n = Nat.tribShift m + m + 2 := by
    rw [theorem8_formula hn, List.tribZeroPos_eq_tribShift,
      ite_eq_right_iff.mpr (fun h ↦ by omega)]
    change Nat.tribShift m + 1 + n = Nat.tribShift m + m + 2
    omega
  have hk_pos : 1 ≤ gameX n := by omega
  have hYXn : gameY (gameX n) = Nat.tribShift k + k + 2 := by
    rw [theorem8_formula hk_pos, List.tribZeroPos_eq_tribShift,
      ite_eq_right_iff.mpr (fun h ↦ by omega), hXn, Nat.add_sub_cancel]
    omega
  have hYn_pos : 1 ≤ gameY n := by omega
  have hXYn : gameX (gameY n) = List.tribZeroCount (Nat.tribShift m + m + 1) + gameY n := by
    rw [theorem9_formula hYn_pos, hYn, show Nat.tribShift m + m + 2 - 1 = Nat.tribShift m + m + 1
      by omega]
  let p := tribPadPair m k
  let w := p.map Prod.fst
  let z := p.map Prod.snd
  have ⟨hw, hz, hvw, hvz⟩ := tribPadPair_spec m k
  have hsk : (Nat.tribShift k : ℤ) = tribValDot (List.tribStep (List.tribState z) false) := by
    rw [← hvz]
    exact tribShift_eq_tribValDot_step hz
  have hsm : (Nat.tribShift m : ℤ) =
      4 * (List.tribState w).1 + 2 * (List.tribState w).2.1 + (List.tribState w).2.2 := by
    rw [← hvw, tribShift_eq_tribValDot_step hw, tribValDot_def, List.tribStep_def]
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
    ring
  have hsopY : (Nat.tribShift m + m : ℤ) = tribValDot (opY (List.tribState w)) := by
    rw [tribValDot_opY, tribValDot_def, ← List.tribVal_eq_tribState, hvw, hsm]
  have hopXY : List.tribStep (opX (List.tribState w)) false = opY (List.tribState w) := by
    rw [opX_def, opY_def, tribStep_add, tribStep_invTribStep_false]
  have hdiff_int :
      ((gameX n + gameY n : ℕ) : ℤ) - (gameY (gameX n) : ℕ) =
        1 - tribValDot (List.tribStep (List.tribState z - opX (List.tribState w)) false) := by
    rw [tribStep_sub, hopXY, tribValDot_sub, ← hsk, ← hsopY, hYXn, hXn, hYn]
    push_cast
    omega
  rcases tribState_sub_opX_cases m with (h0 | h1 | h2) | ⟨h3, htw3⟩
  · have hstep0 : tribValDot (List.tribStep (List.tribState z - opX (List.tribState w)) false) =
        0 := by
      rw [h0]; decide
    rw [hstep0] at hdiff_int
    have hYX : gameY (gameX n) = gameX n + gameY n - 1 := by omega
    have hsh_eq : Nat.tribShift m + m + 1 = Nat.tribShift k + 1 := by omega
    have hD : List.tribZeroCount (Nat.tribShift m + m + 1) = k + 1 := by
      rw [hsh_eq, List.tribZeroCount_succ, List.tribWord_tribShift,
        ite_eq_left_iff.mpr (by intro h; contradiction), List.tribZeroCount_tribShift]
    have hXY : gameX (gameY n) = gameX n + gameY n := by
      rw [hXYn, hD, hXn]
    exact Or.inr (Or.inl ⟨hXY, hXY_pos, hYX⟩)
  · have hstep1 : tribValDot (List.tribStep (List.tribState z - opX (List.tribState w)) false) =
        1 := by
      rw [h1]; decide
    rw [hstep1] at hdiff_int
    have hYX : gameY (gameX n) = gameX n + gameY n := by omega
    have hsh_eq : Nat.tribShift m + m + 1 = Nat.tribShift k := by omega
    have hD : List.tribZeroCount (Nat.tribShift m + m + 1) = k := by
      rw [hsh_eq, List.tribZeroCount_tribShift]
    have hXY : gameX (gameY n) = gameX n + gameY n - 1 := by
      rw [hXYn, hD, hXn]
      omega
    exact Or.inl ⟨hXY, hYX⟩
  · have hstep2 : tribValDot (List.tribStep (List.tribState z - opX (List.tribState w)) false) =
        1 := by
      rw [h2]; decide
    rw [hstep2] at hdiff_int
    have hYX : gameY (gameX n) = gameX n + gameY n := by omega
    have hsh_eq : Nat.tribShift m + m + 1 = Nat.tribShift k := by omega
    have hD : List.tribZeroCount (Nat.tribShift m + m + 1) = k := by
      rw [hsh_eq, List.tribZeroCount_tribShift]
    have hXY : gameX (gameY n) = gameX n + gameY n - 1 := by
      rw [hXYn, hD, hXn]
      omega
    exact Or.inl ⟨hXY, hYX⟩
  · have hstep3 : tribValDot (List.tribStep (List.tribState z - opX (List.tribState w)) false) =
        -1 := by
      rw [h3]; decide
    rw [hstep3] at hdiff_int
    have hge2 : 2 ≤ gameX n + gameY n := by omega
    have hYX : gameY (gameX n) = gameX n + gameY n - 2 := by omega
    have hdiff_nat : gameX n + gameY n = gameY (gameX n) + 2 := by omega
    rw [hYXn, hXn, hYn] at hdiff_nat
    have hs2 : Nat.tribShift (k + 1) = Nat.tribShift k + 2 :=
      tribShift_succ_of_tribWord_eq_one htw3
    have hsh_eq : Nat.tribShift m + m + 1 = Nat.tribShift (k + 1) := by
      omega
    have hD : List.tribZeroCount (Nat.tribShift m + m + 1) = k + 1 := by
      rw [hsh_eq, List.tribZeroCount_tribShift]
    have hXY : gameX (gameY n) = gameX n + gameY n := by
      rw [hXYn, hD, hXn]
    exact Or.inr (Or.inr ⟨hXY, hge2, hYX⟩)

/-- **Conjecture 3 (Fokkink)**: for all `n ≥ 1`, either `X(Y(n)) = X(n) + Y(n)` or
`X(Y(n)) = X(n) + Y(n) - 1`. -/
theorem conjecture3_fokkink :
    ∀ n : ℕ, 1 ≤ n →
      gameX (gameY n) = gameX n + gameY n ∨ gameX (gameY n) = gameX n + gameY n - 1 := by
  intro n hn
  rcases (fokkink_cassaigne_trichotomy hn).2 with ⟨hxy, _⟩ | ⟨hxy, _, _⟩ | ⟨hxy, _, _⟩
  · exact Or.inr hxy
  · exact Or.inl hxy
  · exact Or.inl hxy

/-- **Conjecture 4(1) (Cassaigne)**: for all `n ≥ 1`, either `X(Y(n)) = X(n) + Y(n)` or
`Y(X(n)) = X(n) + Y(n)`. -/
theorem conjecture4_cassaigne_part1 :
    ∀ n : ℕ, 1 ≤ n →
      gameX (gameY n) = gameX n + gameY n ∨ gameY (gameX n) = gameX n + gameY n := by
  intro n hn
  rcases (fokkink_cassaigne_trichotomy hn).2 with ⟨_, hyx⟩ | ⟨hxy, _, _⟩ | ⟨hxy, _, _⟩
  · exact Or.inr hyx
  · exact Or.inl hxy
  · exact Or.inl hxy

/-- **Conjecture 4(2) (Cassaigne)**: for all `n ≥ 1`, `Y(X(n)) ≤ X(n) + Y(n)` and
`X(n) + Y(n) - Y(X(n)) ∈ {0, 1, 2}`. -/
theorem conjecture4_cassaigne_part2 :
    ∀ n : ℕ, 1 ≤ n →
      gameY (gameX n) ≤ gameX n + gameY n ∧
        (gameX n + gameY n - gameY (gameX n) = 0 ∨
          gameX n + gameY n - gameY (gameX n) = 1 ∨
          gameX n + gameY n - gameY (gameX n) = 2) := by
  intro n hn
  rcases (fokkink_cassaigne_trichotomy hn).2 with ⟨_, hyx⟩ | ⟨_, h1, hyx⟩ | ⟨_, h2, hyx⟩
  · refine ⟨hyx.le, Or.inl (by omega)⟩
  · refine ⟨by omega, Or.inr (Or.inl (by omega))⟩
  · refine ⟨by omega, Or.inr (Or.inr (by omega))⟩

/-! ### 3. Section 4: Disproof of Rust's Conjecture (Conjecture 5) -/

private lemma gameX_le_add_gameY {n : ℕ} (hn : 1 ≤ n) : gameX (gameY n) ≤ gameX n + gameY n := by
  rcases conjecture3_fokkink n hn with h | h <;> omega

private lemma rustProp_false_of_diff_two {n : ℕ} (hn : 1 ≤ n)
    (hdiff : (gameX n + gameY n : ℤ) - gameY (gameX n) = 2) :
    ¬ rustProp n := by
  intro hr
  rw [rustProp_def] at hr
  have hxy : gameX (gameY n) ≤ gameX n + gameY n := gameX_le_add_gameY hn
  have hpos : 1 ≤ gameX n + gameY n := by
    have := (gameX_pos_and_lt_gameY hn).1
    omega
  omega

/-- Witness `n = 20` refuting Rust's conjecture: `X(20) = 30`, `Y(20) = 56`, `X(56) = 86`,
`Y(30) = 84`, so `X(Y(20)) + Y(X(20)) = 170 ≠ 171`. -/
theorem rustProp_20_false : ¬ rustProp 20 := by
  have h19rep : (19 : ℕ).tribRep = [true, false, true, true, false] := by decide
  have h19D : List.tribZeroCount 19 = 10 := by
    have h := List.tribZeroCount_int_eq_tribState 19
    rw [h19rep] at h
    have hs : List.tribState [true, false, true, true, false] = (6, 4, 3) := by decide
    rw [hs] at h
    dsimp only at h
    omega
  have h19sh : Nat.tribShift 19 = 35 := by
    have h := Nat.tribShift_eq_tribState 19
    rw [h19rep] at h
    have hs : List.tribState [true, false, true, true, false] = (6, 4, 3) := by decide
    rw [hs] at h
    dsimp only at h
    omega
  have hX20 : gameX 20 = 30 := by
    rw [theorem9_formula (by decide), show (20 : ℕ) - 1 = 19 by rfl, h19D]
  have hY20 : gameY 20 = 56 := by
    rw [theorem8_formula (by decide), List.tribZeroPos_eq_tribShift,
      ite_eq_right_iff.mpr (by decide), show (20 : ℕ) - 1 = 19 by rfl, h19sh]
  have h29rep : (29 : ℕ).tribRep = [true, false, false, true, false, true] := by decide
  have h29sh : Nat.tribShift 29 = 53 := by
    have h := Nat.tribShift_eq_tribState 29
    rw [h29rep] at h
    have hs : List.tribState [true, false, false, true, false, true] = (8, 8, 5) := by decide
    rw [hs] at h
    dsimp only at h
    omega
  have hY30 : gameY 30 = 84 := by
    rw [theorem8_formula (by decide), List.tribZeroPos_eq_tribShift,
      ite_eq_right_iff.mpr (by decide), show (30 : ℕ) - 1 = 29 by rfl, h29sh]
  apply rustProp_false_of_diff_two (by decide)
  rw [hX20, hY20, hY30]
  norm_num

/-- **Conjecture 5 disproof (`testrust1`)**: Rust's claim `∀ n ≥ 1, rustProp n` is false. -/
theorem not_forall_rustProp : ¬ (∀ n : ℕ, 1 ≤ n → rustProp n) :=
  fun h ↦ rustProp_20_false (h 20 (by decide))

private lemma no111_true_append_replicate_false (k : ℕ) :
    ([true] ++ List.replicate k false).No111 := by
  simpa using (List.isTribRep_true_append_replicate_false k).1

private lemma no111_true_true_append_replicate_false (k : ℕ) :
    ([true, true] ++ List.replicate (k + 1) false).No111 := by
  change (true :: true :: false :: List.replicate k false).No111
  rw [List.no111_cons_true_true_false]
  exact List.no111_replicate_false k

private lemma no111_append_false_head {u v : List Bool} (hu : u.No111) (hv : v.No111) :
    (u ++ false :: v).No111 :=
  (List.no111_append_false_append u v).2 ⟨hu, hv⟩

private lemma opX_true_append_replicate_false (k : ℕ) :
    opX (List.tribState ([true] ++ List.replicate (k + 2) false)) =
      List.tribState ([true, true] ++ List.replicate (k + 1) false) := by
  have h1 : [true] ++ List.replicate (k + 2) false =
      [true, false, false] ++ List.replicate k false := by
    rw [show k + 2 = 2 + k by omega, List.replicate_add]
    rfl
  have h2 : [true, true] ++ List.replicate (k + 1) false =
      [true, true, false] ++ List.replicate k false := by
    rw [show k + 1 = 1 + k by omega, List.replicate_add]
    rfl
  have hrep0 : List.tribState (List.replicate k false) = 0 := by
    rw [← List.append_nil (List.replicate k false), List.tribState_replicate_false_append,
      List.tribState_nil]
    rfl
  rw [h1, h2, tribState_append_eq_iterate, tribState_append_eq_iterate, hrep0]
  simp only [List.length_replicate, add_zero]
  have hbase : opX (List.tribState [true, false, false]) = List.tribState [true, true, false] := by
    decide
  clear h1 h2 hrep0
  induction k with
  | zero => simpa using hbase
  | succ k ih =>
    rw [Function.iterate_succ_apply', opX_tribStep_false, ih, Function.iterate_succ_apply']

private lemma nat_le_trib_add_two (n : ℕ) : n ≤ Nat.trib (n + 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hpos : 0 < Nat.trib (n + 1) := Nat.trib_pos (by omega)
    have hrec := Nat.trib_add_three n
    have hstep : Nat.trib (n + 2) < Nat.trib (n + 3) := Nat.trib_lt_succ (by omega)
    rw [show (n + 1) + 2 = n + 3 from rfl]
    omega

/-- **Conjecture 5 disproof (`testrust3`)**: there exist infinitely many counterexamples `n > m`
satisfying `¬ rustProp n`, via the explicit infinite family `tribVal (1 0^{m+3} 10110) + 1`. -/
theorem rustProp_infinitely_many_counterexamples :
    ∀ m : ℕ, ∃ n : ℕ, m < n ∧ ¬ rustProp n := by
  intro m
  let k := m + 3
  let u₀ := [true] ++ List.replicate (k - 1) false
  let w := u₀ ++ [false, true, false, true, true, false]
  let z₀ := [true, true] ++ List.replicate (k - 2) false
  let z := z₀ ++ [true, false, false, true, false, true]
  have hu₀_no : u₀.No111 := no111_true_append_replicate_false (k - 1)
  have hw_no : w.No111 := by
    have htail : [true, false, true, true, false].No111 := by decide
    simpa [w, List.append_assoc] using no111_append_false_head hu₀_no htail
  have hw_rep : w.IsTribRep := ⟨hw_no, by simp [w, u₀]⟩
  have hz₀_no : z₀.No111 := by
    simpa [z₀, show k - 2 = (k - 3) + 1 by omega] using
      no111_true_true_append_replicate_false (k - 3)
  have hz_no : z.No111 := by
    have hsplit : z = ([true, true] ++ List.replicate (k - 3) false) ++
        false :: [true, false, false, true, false, true] := by
      simp [z, z₀, show k - 2 = (k - 3) + 1 by omega, List.replicate_succ', List.append_assoc]
    have hpre : ([true, true] ++ List.replicate (k - 3) false).No111 := by
      cases hkm : k - 3 with
      | zero => decide
      | succ d => simpa [hkm] using no111_true_true_append_replicate_false d
    have htail : [true, false, false, true, false, true].No111 := by decide
    rw [hsplit]
    exact no111_append_false_head hpre htail
  have hz_rep : z.IsTribRep := ⟨hz_no, by simp [z, z₀]⟩
  have hprefix_opX : opX (List.tribState u₀) = List.tribState z₀ := by
    simpa [u₀, z₀, show k - 1 = (k - 3) + 2 by omega, show k - 2 = (k - 3) + 1 by omega] using
      opX_true_append_replicate_false (k - 3)
  have hcomm_iter : ∀ (j : ℕ) (s : ℤ × ℤ × ℤ),
      opX ((fun x ↦ List.tribStep x false)^[j] s) =
        (fun x ↦ List.tribStep x false)^[j] (opX s) := by
    intro j s
    induction j generalizing s with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', opX_tribStep_false, ih]
  have hdiff_state : List.tribState z - opX (List.tribState w) = (-1, 1, 1) := by
    have hsw : List.tribState w =
        (fun x ↦ List.tribStep x false)^[6] (List.tribState u₀) +
          List.tribState [false, true, false, true, true, false] := by
      simpa [w] using tribState_append_eq_iterate u₀ [false, true, false, true, true, false]
    have hsz : List.tribState z =
        (fun x ↦ List.tribStep x false)^[6] (List.tribState z₀) +
          List.tribState [true, false, false, true, false, true] := by
      simpa [z] using tribState_append_eq_iterate z₀ [true, false, false, true, false, true]
    rw [hsz, hsw, opX_add, hcomm_iter, hprefix_opX]
    have hconst :
        List.tribState [true, false, false, true, false, true] -
            opX (List.tribState [false, true, false, true, true, false]) = (-1, 1, 1) := by
      decide
    rw [← hconst]
    abel
  let mw := w.tribVal
  let n := mw + 1
  refine ⟨n, ?_, ?_⟩
  · have hlen_w : w.length = k + 6 := by simp [w, u₀]; omega
    have hle_trib : Nat.trib (w.length + 1) ≤ mw :=
      List.trib_length_add_one_le_tribVal hw_rep (by simp [w, u₀])
    have hm_le : m ≤ Nat.trib (m + 2) := nat_le_trib_add_two m
    have hmono : Nat.trib (m + 2) ≤ Nat.trib (w.length + 1) := Nat.trib_mono (by omega)
    omega
  · have hmz : z.tribVal = mw + List.tribZeroCount mw := by
      have hN0 : tribValDot (List.tribState z - opX (List.tribState w)) = 0 := by
        rw [hdiff_state]; decide
      have hsub := tribValDot_sub (List.tribState z) (opX (List.tribState w))
      rw [hN0, tribValDot_opX, tribValDot_def, tribValDot_def,
        ← List.tribVal_eq_tribState z, ← List.tribVal_eq_tribState w,
        ← List.tribZeroCount_tribVal_of_no111 hw_no] at hsub
      have hzeq : (z.tribVal : ℤ) = (w.tribVal : ℤ) + (List.tribZeroCount w.tribVal : ℤ) := by
        omega
      exact_mod_cast hzeq
    have hn1 : 1 ≤ n := by omega
    have hnsub : n - 1 = mw := rfl
    have hXn : gameX n = z.tribVal + 1 := by
      rw [theorem9_formula hn1, hnsub, hmz]
      change List.tribZeroCount mw + (mw + 1) = mw + List.tribZeroCount mw + 1
      omega
    have hYn : gameY n = Nat.tribShift mw + mw + 2 := by
      rw [theorem8_formula hn1, List.tribZeroPos_eq_tribShift, ite_eq_right_iff.mpr (by omega),
        hnsub]
      change Nat.tribShift mw + 1 + (mw + 1) = Nat.tribShift mw + mw + 2
      omega
    have hYXn : gameY (gameX n) = Nat.tribShift z.tribVal + z.tribVal + 2 := by
      rw [hXn, theorem8_formula (by omega), List.tribZeroPos_eq_tribShift,
        ite_eq_right_iff.mpr (by omega), Nat.add_sub_cancel]
      omega
    have hsk : (Nat.tribShift z.tribVal : ℤ) =
        tribValDot (List.tribStep (List.tribState z) false) := by
      rw [Nat.tribShift_eq_tribState, Nat.tribRep_tribVal hz_rep, tribValDot_def, List.tribStep_def]
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      ring
    have hsm : (Nat.tribShift mw : ℤ) =
        4 * (List.tribState w).1 + 2 * (List.tribState w).2.1 + (List.tribState w).2.2 := by
      rw [Nat.tribShift_eq_tribState, Nat.tribRep_tribVal hw_rep]
    have hsopY : (Nat.tribShift mw + mw : ℤ) = tribValDot (opY (List.tribState w)) := by
      rw [tribValDot_opY, tribValDot_def, ← List.tribVal_eq_tribState w, hsm]
    have hopXY : List.tribStep (opX (List.tribState w)) false = opY (List.tribState w) := by
      rw [opX_def, opY_def, tribStep_add, tribStep_invTribStep_false]
    have hdiff_int : (gameX n + gameY n : ℤ) - gameY (gameX n) = 2 := by
      have hsub := tribValDot_sub (List.tribStep (List.tribState z) false) (opY (List.tribState w))
      rw [← hsopY, ← hopXY, ← tribStep_sub, hdiff_state, ← hsk] at hsub
      have hstep : tribValDot (List.tribStep (-1, 1, 1) false) = -1 := by decide
      rw [hstep] at hsub
      rw [hYXn, hXn, hYn]
      push_cast
      omega
    exact rustProp_false_of_diff_two hn1 hdiff_int

end Papers.arxiv_2210_03996
