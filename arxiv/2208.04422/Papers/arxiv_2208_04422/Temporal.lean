module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sophia Knight, Pavel Naumov, Qi Shi,
   Vigasan Suntharraj, "Truth Set Algebra: A New Way to Prove Undefinability", arXiv:2208.04422
   (v1), https://arxiv.org/abs/2208.04422. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Logic.Temporal.Syntax
public import Mathlib.Data.Set.Basic
public import Mathlib.Order.Interval.Set.Defs

import Mathlib.Tactic.IntervalCases

/-!
# Linear Temporal Logic Modality Undefinability

This module formalizes Section 3 (Temporal Logic) of Sophia Knight, Pavel Naumov, Qi Shi, and
Vigasan Suntharraj, *"Truth Set Algebra: A New Way to Prove Undefinability"* (`arXiv:2208.04422v2`),
proving two classical undefinability results in discrete-time linear temporal logic via truth set
algebra:

1. Neither until (`U`) nor weak until (`W`) is definable through eventually (`F`) and Boolean
   connectives (`¬`, `∨`), using the modulo-4 valuation `piMod4` (`π(p) = {n | n % 2 = 1}`,
   `π(q) = {n | n % 4 = 0}`) and its 8-element truth-set family `temporalFamily8`.
2. Eventually (`F`) is not definable through next (`X`) and Boolean connectives (`¬`, `∨`), using
   the singleton valuation `piSingleton T` (`π(p) = {T}`) and the finite-horizon hierarchy
   `alphaSet T (T - k) ∪ betaSet T (T - k)` indexed by the number `k` of `X` occurrences.

## Main declarations

- Syntax & embedding: `TemporalFormula`, `TemporalFormula.bind`, `temporalTop`, `temporalBot`,
  `toLTLFormula`.
- Semantics & equivalence: `TemporalSatisfies`, `temporalSatisfies_weakUntil_iff`,
  `temporalSatisfies_iff_ltl_satisfies`, `temporalTruthSet`, `temporalSatisfies_bind`,
  `TemporalSemEquiv`.
- Undefinability of `U` and `W` via `F`: `piMod4`, `temporalFamily8`,
  `mem_temporalFamily8_eventually`, `OnlyNegOrF`, `mem_temporalFamily8_of_onlyNegOrF`,
  `temporalTruthSet_untilOp_eq_weakUntil`, `untilOp_not_mem_temporalFamily8`,
  `weakUntil_not_mem_temporalFamily8`, `not_temporalSemEquiv_untilOp_fin2`,
  `not_temporalSemEquiv_weakUntil_fin2`, `not_temporalSemEquiv_untilOp_of_onlyNegOrF`,
  `not_temporalSemEquiv_weakUntil_of_onlyNegOrF`.
- Undefinability of `F` via `X`: `piSingleton`, `alphaSet`, `betaSet`, `alphaSet_subset`,
  `betaSet_subset`, `alphaSet_ssubset`, `betaSet_ssubset`, `mem_alphaBeta_or`, `mem_alphaBeta_neg`,
  `mem_alphaBeta_next`, `OnlyNegOrX`, `nextCount`, `mem_alphaBeta_of_nextCount_le`,
  `zero_mem_eventually_piSingleton`, `succ_not_mem_eventually_piSingleton`,
  `eventually_not_mem_alphaBeta_one`, `not_temporalSemEquiv_eventually_unit`,
  `not_temporalSemEquiv_eventually_of_onlyNegOrX`.

## Source correspondence

- `main.tex` (Section 3, lines 183–380) and Figures 3–4
  (`Images/temporal-U-W-via-F.pdf`, `Images/temporal-F-via-X.pdf`):
  - Language `\Phi_2` (line 189): `TemporalFormula`, `TemporalFormula.bind`, `temporalTop`,
    `temporalBot`, `toLTLFormula`.
  -  (Definition 2),  (Definition 3),
    and  (Definition 4): `TemporalSatisfies`,
    `temporalSatisfies_weakUntil_iff`, `temporalSatisfies_iff_ltl_satisfies`, `temporalTruthSet`,
    `temporalSatisfies_bind`, `TemporalSemEquiv`.
  -  (Subsection 3.1) and
    (`Images/temporal-U-W-via-F.pdf`): `piMod4`, `temporalFamily8`.
  -  (Lemma 4) and Lemma 5 (line 260):
    `mem_temporalFamily8_eventually`, `OnlyNegOrF`, `mem_temporalFamily8_of_onlyNegOrF`.
  - Lemma 6 (line 274) and Theorem 2 (line 284): `temporalTruthSet_untilOp_eq_weakUntil`,
    `untilOp_not_mem_temporalFamily8`, `weakUntil_not_mem_temporalFamily8`,
    `not_temporalSemEquiv_untilOp_fin2`, `not_temporalSemEquiv_weakUntil_fin2`,
    `not_temporalSemEquiv_untilOp_of_onlyNegOrF`, `not_temporalSemEquiv_weakUntil_of_onlyNegOrF`.
  - ,
    (`Images/temporal-F-via-X.pdf`), and  (Equation 2): `piSingleton`,
    `alphaSet`, `betaSet`, `alphaSet_subset`, `betaSet_subset`, `alphaSet_ssubset`,
    `betaSet_ssubset`.
  -  (Lemma 7),  (Lemma 8),
    and  (Lemma 9): `mem_alphaBeta_or`, `mem_alphaBeta_neg`,
    `mem_alphaBeta_next`, `OnlyNegOrX`, `nextCount`, `mem_alphaBeta_of_nextCount_le`.
  -  (Lemma 10) and
     (Theorem 3): `zero_mem_eventually_piSingleton`,
    `succ_not_mem_eventually_piSingleton`, `eventually_not_mem_alphaBeta_one`,
    `not_temporalSemEquiv_eventually_unit`, `not_temporalSemEquiv_eventually_of_onlyNegOrX`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_04422

/-! ### Temporal logic syntax and discrete-time semantics -/

/-- Temporal logic formulas in the language `\Phi_2` over propositional variables `V`, generated
by atomic variables, negation, disjunction, eventually (`F`), next (`X`), until (`U`), and
weak until (`W`). -/
inductive TemporalFormula (V : Type*) : Type _ where
  /-- Propositional variable `p`. -/
  | var : V → TemporalFormula V
  /-- Negation `¬ φ`. -/
  | neg : TemporalFormula V → TemporalFormula V
  /-- Disjunction `φ ∨ ψ`. -/
  | or : TemporalFormula V → TemporalFormula V → TemporalFormula V
  /-- Eventually `F φ`. -/
  | eventually : TemporalFormula V → TemporalFormula V
  /-- Next `X φ`. -/
  | next : TemporalFormula V → TemporalFormula V
  /-- Until `φ U ψ`. -/
  | untilOp : TemporalFormula V → TemporalFormula V → TemporalFormula V
  /-- Weak until `φ W ψ`. -/
  | weakUntil : TemporalFormula V → TemporalFormula V → TemporalFormula V
  deriving DecidableEq, Repr

/-- Default temporal formula `.var default` whenever `V` is inhabited. -/
instance instInhabitedTemporalFormula {V : Type*} [Inhabited V] :
    Inhabited (TemporalFormula V) :=
  ⟨.var default⟩

section SyntaxAndSemantics

variable {V W : Type*}

/-- Simultaneous substitution of temporal formulas `σ : V → TemporalFormula W` for variables in
`φ : TemporalFormula V`. -/
def TemporalFormula.bind : TemporalFormula V → (V → TemporalFormula W) → TemporalFormula W
  | .var p, σ => σ p
  | .neg φ, σ => .neg (φ.bind σ)
  | .or φ ψ, σ => .or (φ.bind σ) (ψ.bind σ)
  | .eventually φ, σ => .eventually (φ.bind σ)
  | .next φ, σ => .next (φ.bind σ)
  | .untilOp φ ψ, σ => .untilOp (φ.bind σ) (ψ.bind σ)
  | .weakUntil φ ψ, σ => .weakUntil (φ.bind σ) (ψ.bind σ)

@[simp, grind =] theorem TemporalFormula.bind_var (p : V) (σ : V → TemporalFormula W) :
    (TemporalFormula.var p).bind σ = σ p := rfl
@[simp, grind =] theorem TemporalFormula.bind_neg (φ : TemporalFormula V)
    (σ : V → TemporalFormula W) : φ.neg.bind σ = (φ.bind σ).neg := rfl
@[simp, grind =] theorem TemporalFormula.bind_or (φ ψ : TemporalFormula V)
    (σ : V → TemporalFormula W) : (φ.or ψ).bind σ = (φ.bind σ).or (ψ.bind σ) := rfl
@[simp, grind =] theorem TemporalFormula.bind_eventually (φ : TemporalFormula V)
    (σ : V → TemporalFormula W) : φ.eventually.bind σ = (φ.bind σ).eventually := rfl
@[simp, grind =] theorem TemporalFormula.bind_next (φ : TemporalFormula V)
    (σ : V → TemporalFormula W) : φ.next.bind σ = (φ.bind σ).next := rfl
@[simp, grind =] theorem TemporalFormula.bind_untilOp (φ ψ : TemporalFormula V)
    (σ : V → TemporalFormula W) : (φ.untilOp ψ).bind σ = (φ.bind σ).untilOp (ψ.bind σ) := rfl
@[simp, grind =] theorem TemporalFormula.bind_weakUntil (φ ψ : TemporalFormula V)
    (σ : V → TemporalFormula W) :
    (φ.weakUntil ψ).bind σ = (φ.bind σ).weakUntil (ψ.bind σ) := rfl

/-- Tautology `⊤` encoded as `p ∨ ¬ p` using a witness propositional variable `p`. -/
def temporalTop (p : V) : TemporalFormula V := .or (.var p) (.neg (.var p))

/-- Definitional unfolding of `temporalTop`. -/
lemma temporalTop_def (p : V) : temporalTop p = .or (.var p) (.neg (.var p)) := rfl

/-- Contradiction `⊥` encoded as `¬ ⊤` using a witness propositional variable `p`. -/
def temporalBot (p : V) : TemporalFormula V := .neg (temporalTop p)

/-- Definitional unfolding of `temporalBot`. -/
lemma temporalBot_def (p : V) : temporalBot p = .neg (temporalTop p) := rfl

/-- Translation from `TemporalFormula V` into `LTL.Formula V`, expanding weak until `φ W ψ`
as `(φ U ψ) ∨ □ φ`. -/
def toLTLFormula : TemporalFormula V → LTL.Formula V
  | .var p => .atom p
  | .neg φ => (toLTLFormula φ).neg
  | .or φ ψ => (toLTLFormula φ).or (toLTLFormula ψ)
  | .eventually φ => (toLTLFormula φ).eventually
  | .next φ => (toLTLFormula φ).next
  | .untilOp φ ψ => (toLTLFormula φ).untilOp (toLTLFormula ψ)
  | .weakUntil φ ψ => ((toLTLFormula φ).untilOp (toLTLFormula ψ)).or (toLTLFormula φ).always

@[simp, grind =] theorem toLTLFormula_var (p : V) : toLTLFormula (.var p) = .atom p := rfl
@[simp, grind =] theorem toLTLFormula_neg (φ : TemporalFormula V) :
    toLTLFormula φ.neg = (toLTLFormula φ).neg := rfl
@[simp, grind =] theorem toLTLFormula_or (φ ψ : TemporalFormula V) :
    toLTLFormula (φ.or ψ) = (toLTLFormula φ).or (toLTLFormula ψ) := rfl
@[simp, grind =] theorem toLTLFormula_eventually (φ : TemporalFormula V) :
    toLTLFormula φ.eventually = (toLTLFormula φ).eventually := rfl
@[simp, grind =] theorem toLTLFormula_next (φ : TemporalFormula V) :
    toLTLFormula φ.next = (toLTLFormula φ).next := rfl
@[simp, grind =] theorem toLTLFormula_untilOp (φ ψ : TemporalFormula V) :
    toLTLFormula (φ.untilOp ψ) = (toLTLFormula φ).untilOp (toLTLFormula ψ) := rfl
@[simp, grind =] theorem toLTLFormula_weakUntil (φ ψ : TemporalFormula V) :
    toLTLFormula (φ.weakUntil ψ) =
      ((toLTLFormula φ).untilOp (toLTLFormula ψ)).or (toLTLFormula φ).always := rfl

/-- Discrete-time satisfaction relation `n ⊩ φ` at moment `n : ℕ` under valuation
`π : V → Set ℕ`. -/
def TemporalSatisfies (π : V → Set ℕ) : ℕ → TemporalFormula V → Prop
  | n, .var p => n ∈ π p
  | n, .neg φ => ¬ TemporalSatisfies π n φ
  | n, .or φ ψ => TemporalSatisfies π n φ ∨ TemporalSatisfies π n ψ
  | n, .eventually φ => ∃ m ≥ n, TemporalSatisfies π m φ
  | n, .next φ => TemporalSatisfies π (n + 1) φ
  | n, .untilOp φ ψ =>
      ∃ m ≥ n, TemporalSatisfies π m ψ ∧ ∀ i, n ≤ i → i < m → TemporalSatisfies π i φ
  | n, .weakUntil φ ψ =>
      ∀ m ≥ n, ¬ TemporalSatisfies π m φ →
        ∃ m' ≥ n, TemporalSatisfies π m' ψ ∧ ∀ i, n ≤ i → i < m' → TemporalSatisfies π i φ

@[simp, grind =] theorem temporalSatisfies_var (π : V → Set ℕ) (n : ℕ) (p : V) :
    TemporalSatisfies π n (.var p) ↔ n ∈ π p := Iff.rfl
@[simp, grind =] theorem temporalSatisfies_neg (π : V → Set ℕ) (n : ℕ) (φ : TemporalFormula V) :
    TemporalSatisfies π n (.neg φ) ↔ ¬ TemporalSatisfies π n φ := Iff.rfl
@[simp, grind =] theorem temporalSatisfies_or (π : V → Set ℕ) (n : ℕ) (φ ψ : TemporalFormula V) :
    TemporalSatisfies π n (.or φ ψ) ↔ TemporalSatisfies π n φ ∨ TemporalSatisfies π n ψ := Iff.rfl
@[simp, grind =] theorem temporalSatisfies_eventually (π : V → Set ℕ) (n : ℕ)
    (φ : TemporalFormula V) :
    TemporalSatisfies π n (.eventually φ) ↔ ∃ m ≥ n, TemporalSatisfies π m φ := Iff.rfl
@[simp, grind =] theorem temporalSatisfies_next (π : V → Set ℕ) (n : ℕ) (φ : TemporalFormula V) :
    TemporalSatisfies π n (.next φ) ↔ TemporalSatisfies π (n + 1) φ := Iff.rfl
@[simp, grind =] theorem temporalSatisfies_untilOp (π : V → Set ℕ) (n : ℕ)
    (φ ψ : TemporalFormula V) :
    TemporalSatisfies π n (.untilOp φ ψ) ↔
      ∃ m ≥ n, TemporalSatisfies π m ψ ∧ ∀ i, n ≤ i → i < m → TemporalSatisfies π i φ := Iff.rfl
@[simp, grind =] theorem temporalSatisfies_weakUntil (π : V → Set ℕ) (n : ℕ)
    (φ ψ : TemporalFormula V) :
    TemporalSatisfies π n (.weakUntil φ ψ) ↔
      ∀ m ≥ n, ¬ TemporalSatisfies π m φ →
        ∃ m' ≥ n, TemporalSatisfies π m' ψ ∧ ∀ i, n ≤ i → i < m' → TemporalSatisfies π i φ :=
  Iff.rfl

@[simp, grind =]
theorem temporalSatisfies_top (π : V → Set ℕ) (n : ℕ) (p : V) :
    TemporalSatisfies π n (temporalTop p) ↔ True := by
  classical
  simp only [temporalTop, temporalSatisfies_or, temporalSatisfies_var, temporalSatisfies_neg,
    iff_true]
  exact Classical.em (n ∈ π p)

@[simp, grind =]
theorem temporalSatisfies_bot (π : V → Set ℕ) (n : ℕ) (p : V) :
    TemporalSatisfies π n (temporalBot p) ↔ False := by
  simp only [temporalBot, temporalSatisfies_neg, temporalSatisfies_top, not_true]

/-- Equivalence between the weak until satisfaction clause and the disjunction of strong until
and invariant persistence. -/
theorem temporalSatisfies_weakUntil_iff (π : V → Set ℕ) (n : ℕ) (φ ψ : TemporalFormula V) :
    TemporalSatisfies π n (.weakUntil φ ψ) ↔
      (∃ m ≥ n, TemporalSatisfies π m ψ ∧ ∀ i, n ≤ i → i < m → TemporalSatisfies π i φ) ∨
        (∀ m ≥ n, TemporalSatisfies π m φ) := by
  classical
  simp only [temporalSatisfies_weakUntil]
  constructor
  · intro h
    by_cases hall : ∀ m ≥ n, TemporalSatisfies π m φ
    · exact Or.inr hall
    · push Not at hall
      obtain ⟨m, hmn, hm⟩ := hall
      exact Or.inl (h m hmn hm)
  · rintro (hex | hall) m hmn hm
    · exact hex
    · exact False.elim (hm (hall m hmn))

private lemma until_shift_iff (n : ℕ) (P Q : ℕ → Prop) :
    (∃ m ≥ n, Q m ∧ ∀ k, n ≤ k → k < m → P k) ↔
      (∃ i : ℕ, Q (n + i) ∧ ∀ j < i, P (n + j)) := by
  constructor
  · rintro ⟨m, hmn, hq, hp⟩
    exact ⟨m - n, by rwa [Nat.add_sub_cancel' hmn], fun j hj ↦
      hp (n + j) (Nat.le_add_right n j) (by omega)⟩
  · rintro ⟨i, hq, hp⟩
    refine ⟨n + i, Nat.le_add_right n i, hq, fun k hnk hki ↦ ?_⟩
    have hk := hp (k - n) (by omega)
    rwa [Nat.add_sub_cancel' hnk] at hk

/-- Bridge between discrete-time satisfaction `TemporalSatisfies π n φ` and infinite-trace LTL
satisfaction `LTL.Formula.Satisfies` along the `n`-th suffix of the powerset trace
`k ↦ {p | k ∈ π p}`. -/
theorem temporalSatisfies_iff_ltl_satisfies (π : V → Set ℕ) (n : ℕ) (φ : TemporalFormula V) :
    TemporalSatisfies π n φ ↔
      LTL.Formula.Satisfies (fun s p ↦ p ∈ s)
        (LTL.suffix (fun k ↦ {p | k ∈ π p}) n) (toLTLFormula φ) := by
  induction φ generalizing n with
  | var p => simp
  | neg φ ih => simp [ih n]
  | or φ ψ ih₁ ih₂ => simp [ih₁ n, ih₂ n]
  | eventually φ ih =>
    simp only [temporalSatisfies_eventually, toLTLFormula_eventually,
      LTL.Formula.satisfies_eventually, LTL.suffix_add, ih]
    exact ⟨fun ⟨m, hmn, hm⟩ ↦ ⟨m - n, by rwa [Nat.add_sub_cancel' hmn]⟩,
      fun ⟨i, hi⟩ ↦ ⟨n + i, Nat.le_add_right n i, hi⟩⟩
  | next φ ih =>
    simp only [temporalSatisfies_next, toLTLFormula_next, LTL.Formula.satisfies_next,
      LTL.suffix_add]
    exact ih (n + 1)
  | untilOp φ ψ ih₁ ih₂ =>
    simp only [temporalSatisfies_untilOp, toLTLFormula_untilOp, LTL.Formula.satisfies_untilOp,
      LTL.suffix_add, ih₁, ih₂]
    exact until_shift_iff n _ _
  | weakUntil φ ψ ih₁ ih₂ =>
    rw [temporalSatisfies_weakUntil_iff]
    simp only [toLTLFormula_weakUntil, LTL.Formula.satisfies_or, LTL.Formula.satisfies_untilOp,
      LTL.Formula.satisfies_always, LTL.suffix_add, ih₁, ih₂, until_shift_iff n]
    refine or_congr_right ⟨fun hall i ↦ hall (n + i) (Nat.le_add_right n i), fun hall m hmn ↦ ?_⟩
    have hm := hall (m - n)
    rwa [Nat.add_sub_cancel' hmn] at hm

/-- Truth set `⟦φ⟧ = {n ∈ ℕ | n ⊩ φ}` of a temporal formula `φ` under valuation `π`. -/
def temporalTruthSet (π : V → Set ℕ) (φ : TemporalFormula V) : Set ℕ :=
  {n | TemporalSatisfies π n φ}

/-- Definitional unfolding of `temporalTruthSet`. -/
lemma temporalTruthSet_def (π : V → Set ℕ) (φ : TemporalFormula V) :
    temporalTruthSet π φ = {n | TemporalSatisfies π n φ} := rfl

@[simp, grind =] theorem mem_temporalTruthSet_iff (π : V → Set ℕ) (φ : TemporalFormula V)
    (n : ℕ) : n ∈ temporalTruthSet π φ ↔ TemporalSatisfies π n φ := Iff.rfl
@[simp, grind =] theorem temporalTruthSet_neg (π : V → Set ℕ) (φ : TemporalFormula V) :
    temporalTruthSet π (.neg φ) = (temporalTruthSet π φ)ᶜ := rfl
@[simp, grind =] theorem temporalTruthSet_or (π : V → Set ℕ) (φ ψ : TemporalFormula V) :
    temporalTruthSet π (.or φ ψ) = temporalTruthSet π φ ∪ temporalTruthSet π ψ := rfl
@[simp, grind =] theorem temporalTruthSet_top (π : V → Set ℕ) (p : V) :
    temporalTruthSet π (temporalTop p) = Set.univ := by ext n; simp
@[simp, grind =] theorem temporalTruthSet_bot (π : V → Set ℕ) (p : V) :
    temporalTruthSet π (temporalBot p) = ∅ := by ext n; simp

/-- Satisfaction of a substituted formula `φ.bind σ` equals satisfaction of `φ` under the
induced valuation `v ↦ temporalTruthSet π (σ v)`. -/
theorem temporalSatisfies_bind (π : W → Set ℕ) (n : ℕ) (φ : TemporalFormula V)
    (σ : V → TemporalFormula W) :
    TemporalSatisfies π n (φ.bind σ) ↔
      TemporalSatisfies (fun v ↦ temporalTruthSet π (σ v)) n φ := by
  induction φ generalizing n with
  | var _ => rfl
  | neg _ ih => simp [ih n]
  | or _ _ ih₁ ih₂ => simp [ih₁ n, ih₂ n]
  | eventually _ ih => simp [ih]
  | next _ ih => simp [ih (n + 1)]
  | untilOp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | weakUntil _ _ ih₁ ih₂ => simp [ih₁, ih₂]

/-- Semantic equivalence of temporal formulas: `φ` and `ψ` have identical truth sets under
every valuation `π : V → Set ℕ`. -/
def TemporalSemEquiv (φ ψ : TemporalFormula V) : Prop :=
  ∀ π : V → Set ℕ, temporalTruthSet π φ = temporalTruthSet π ψ

/-- Definitional unfolding of `TemporalSemEquiv`. -/
lemma temporalSemEquiv_def (φ ψ : TemporalFormula V) :
    TemporalSemEquiv φ ψ ↔ ∀ π : V → Set ℕ, temporalTruthSet π φ = temporalTruthSet π ψ :=
  Iff.rfl

end SyntaxAndSemantics

/-! ### Undefinability of `U` and `W` through `F` -/

/-- Periodic modulo-4 valuation on two variables (`0` for `p`, `1` for `q`):
`π(p) = {n | n % 2 = 1}` and `π(q) = {n | n % 4 = 0}`. -/
def piMod4 : Fin 2 → Set ℕ
  | 0 => {n | n % 2 = 1}
  | 1 => {n | n % 4 = 0}

/-- The eight-element family of truth sets under `piMod4` closed under `¬`, `∨`, and `F`:
`{⟦¬(p ∨ q)⟧, ⟦p⟧, ⟦p ∨ q⟧, ⟦⊤⟧, ⟦¬q⟧, ⟦¬p⟧, ⟦q⟧, ⟦⊥⟧}`. -/
def temporalFamily8 : Set (Set ℕ) :=
  { temporalTruthSet piMod4 (.neg (.or (.var 0) (.var 1))),
    temporalTruthSet piMod4 (.var 0),
    temporalTruthSet piMod4 (.or (.var 0) (.var 1)),
    temporalTruthSet piMod4 (temporalTop 0),
    temporalTruthSet piMod4 (.neg (.var 1)),
    temporalTruthSet piMod4 (.neg (.var 0)),
    temporalTruthSet piMod4 (.var 1),
    temporalTruthSet piMod4 (temporalBot 0) }

private def mod4Set (b₀ b₁ b₂ b₃ : Bool) : Set ℕ :=
  {n | if n % 4 = 0 then b₀ = true else if n % 4 = 1 then b₁ = true
       else if n % 4 = 2 then b₂ = true else b₃ = true}

private lemma mem_mod4Set_of_mod_eq {b₀ b₁ b₂ b₃ : Bool} {n : ℕ} :
    (n % 4 = 0 → (n ∈ mod4Set b₀ b₁ b₂ b₃ ↔ b₀ = true)) ∧
    (n % 4 = 1 → (n ∈ mod4Set b₀ b₁ b₂ b₃ ↔ b₁ = true)) ∧
    (n % 4 = 2 → (n ∈ mod4Set b₀ b₁ b₂ b₃ ↔ b₂ = true)) ∧
    (n % 4 = 3 → (n ∈ mod4Set b₀ b₁ b₂ b₃ ↔ b₃ = true)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> simp [mod4Set, h]

private lemma mod4Set_compl (b₀ b₁ b₂ b₃ : Bool) :
    (mod4Set b₀ b₁ b₂ b₃)ᶜ = mod4Set (!b₀) (!b₁) (!b₂) (!b₃) := by
  ext n; have hlt : n % 4 < 4 := Nat.mod_lt n (by omega)
  simp only [Set.mem_compl_iff, mod4Set, Set.mem_ofPred_eq]; interval_cases h : n % 4 <;> simp

private lemma mod4Set_union (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : Bool) :
    mod4Set a₀ a₁ a₂ a₃ ∪ mod4Set b₀ b₁ b₂ b₃ =
      mod4Set (a₀ || b₀) (a₁ || b₁) (a₂ || b₂) (a₃ || b₃) := by
  ext n; have hlt : n % 4 < 4 := Nat.mod_lt n (by omega)
  simp only [Set.mem_union, mod4Set, Set.mem_ofPred_eq]; interval_cases h : n % 4 <;> simp

private lemma truthSet_var0_eq :
    temporalTruthSet piMod4 (.var 0) = mod4Set false true false true := by
  ext n; have hlt : n % 4 < 4 := Nat.mod_lt n (by omega)
  simp only [temporalTruthSet, TemporalSatisfies, piMod4, mod4Set, Set.mem_ofPred_eq]
  interval_cases h : n % 4 <;> simp <;> omega

private lemma truthSet_var1_eq :
    temporalTruthSet piMod4 (.var 1) = mod4Set true false false false := by
  ext n; have hlt : n % 4 < 4 := Nat.mod_lt n (by omega)
  simp only [temporalTruthSet, TemporalSatisfies, piMod4, mod4Set, Set.mem_ofPred_eq]
  interval_cases h : n % 4 <;> simp

private lemma truthSet_neg_var0_eq :
    temporalTruthSet piMod4 (.neg (.var 0)) = mod4Set true false true false := by
  rw [temporalTruthSet_neg, truthSet_var0_eq, mod4Set_compl]; rfl
private lemma truthSet_neg_var1_eq :
    temporalTruthSet piMod4 (.neg (.var 1)) = mod4Set false true true true := by
  rw [temporalTruthSet_neg, truthSet_var1_eq, mod4Set_compl]; rfl
private lemma truthSet_or_eq :
    temporalTruthSet piMod4 (.or (.var 0) (.var 1)) = mod4Set true true false true := by
  rw [temporalTruthSet_or, truthSet_var0_eq, truthSet_var1_eq, mod4Set_union]; rfl
private lemma truthSet_neg_or_eq :
    temporalTruthSet piMod4 (.neg (.or (.var 0) (.var 1))) = mod4Set false false true false := by
  rw [temporalTruthSet_neg, truthSet_or_eq, mod4Set_compl]; rfl
private lemma truthSet_top_eq :
    temporalTruthSet piMod4 (temporalTop 0) = mod4Set true true true true := by
  rw [temporalTop_def, temporalTruthSet_or, truthSet_var0_eq, truthSet_neg_var0_eq,
    mod4Set_union]; rfl
private lemma truthSet_bot_eq :
    temporalTruthSet piMod4 (temporalBot 0) = mod4Set false false false false := by
  rw [temporalBot_def, temporalTruthSet_neg, truthSet_top_eq, mod4Set_compl]; rfl

private lemma mem_temporalFamily8_iff (S : Set ℕ) :
    S ∈ temporalFamily8 ↔ ∃ b₀ b₁ b₂ : Bool, S = mod4Set b₀ b₁ b₂ b₁ := by
  simp only [temporalFamily8, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨false, false, true, truthSet_neg_or_eq⟩
    · exact ⟨false, true, false, truthSet_var0_eq⟩
    · exact ⟨true, true, false, truthSet_or_eq⟩
    · exact ⟨true, true, true, truthSet_top_eq⟩
    · exact ⟨false, true, true, truthSet_neg_var1_eq⟩
    · exact ⟨true, false, true, truthSet_neg_var0_eq⟩
    · exact ⟨true, false, false, truthSet_var1_eq⟩
    · exact ⟨false, false, false, truthSet_bot_eq⟩
  · rintro ⟨b₀, b₁, b₂, rfl⟩
    simp only [truthSet_neg_or_eq, truthSet_var0_eq, truthSet_or_eq, truthSet_top_eq,
      truthSet_neg_var1_eq, truthSet_neg_var0_eq, truthSet_var1_eq, truthSet_bot_eq]
    cases b₀ <;> cases b₁ <;> cases b₂ <;> simp

private lemma eventually_mod4Set_of_true {b₀ b₁ b₂ : Bool}
    (h : b₀ = true ∨ b₁ = true ∨ b₂ = true) :
    {n | ∃ m ≥ n, m ∈ mod4Set b₀ b₁ b₂ b₁} = temporalTruthSet piMod4 (temporalTop 0) := by
  rw [temporalTruthSet_top]; ext n
  simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  rcases h with rfl | rfl | rfl
  · exact ⟨4 * (n + 1), by omega,
      ((mem_mod4Set_of_mod_eq (n := 4 * (n + 1))).1 (by omega)).mpr rfl⟩
  · exact ⟨4 * (n + 1) + 1, by omega,
      ((mem_mod4Set_of_mod_eq (n := 4 * (n + 1) + 1)).2.1 (by omega)).mpr rfl⟩
  · exact ⟨4 * (n + 1) + 2, by omega,
      ((mem_mod4Set_of_mod_eq (n := 4 * (n + 1) + 2)).2.2.1 (by omega)).mpr rfl⟩

private lemma eventually_mod4Set_eq (b₀ b₁ b₂ : Bool) :
    {n | ∃ m ≥ n, m ∈ mod4Set b₀ b₁ b₂ b₁} = temporalTruthSet piMod4 (temporalTop 0) ∨
    {n | ∃ m ≥ n, m ∈ mod4Set b₀ b₁ b₂ b₁} = temporalTruthSet piMod4 (temporalBot 0) := by
  by_cases h : b₀ = true ∨ b₁ = true ∨ b₂ = true
  · exact Or.inl (eventually_mod4Set_of_true h)
  · have hfalse : b₀ = false ∧ b₁ = false ∧ b₂ = false := by
      cases b₀ <;> cases b₁ <;> cases b₂ <;> simp at h ⊢
    rcases hfalse with ⟨rfl, rfl, rfl⟩
    right; rw [temporalTruthSet_bot]; ext n
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro m _ hm; have hlt : m % 4 < 4 := Nat.mod_lt m (by omega)
    simp only [mod4Set, Set.mem_ofPred_eq] at hm; interval_cases h' : m % 4 <;> simp at hm

/-- Closure of `temporalFamily8` under the eventually modality `F`. -/
theorem mem_temporalFamily8_eventually (φ : TemporalFormula (Fin 2))
    (hφ : temporalTruthSet piMod4 φ ∈ temporalFamily8) :
    temporalTruthSet piMod4 (.eventually φ) ∈
      ({temporalTruthSet piMod4 (temporalTop 0),
        temporalTruthSet piMod4 (temporalBot 0)} : Set (Set ℕ)) := by
  obtain ⟨b₀, b₁, b₂, hmod⟩ := (mem_temporalFamily8_iff _).mp hφ
  have hset : temporalTruthSet piMod4 (.eventually φ) =
      {n | ∃ m ≥ n, m ∈ mod4Set b₀ b₁ b₂ b₁} := by
    ext n; simp only [temporalTruthSet, TemporalSatisfies, Set.mem_ofPred_eq, ← hmod]
  rw [hset]
  exact eventually_mod4Set_eq b₀ b₁ b₂

/-- Predicate characterizing temporal formulas built solely from propositional variables,
negation (`¬`), disjunction (`∨`), and eventually (`F`). -/
inductive OnlyNegOrF {V : Type*} : TemporalFormula V → Prop where
  /-- Propositional variable. -/
  | var (p : V) : OnlyNegOrF (.var p)
  /-- Negation of an `OnlyNegOrF` formula. -/
  | neg {φ : TemporalFormula V} : OnlyNegOrF φ → OnlyNegOrF (.neg φ)
  /-- Disjunction of two `OnlyNegOrF` formulas. -/
  | or {φ ψ : TemporalFormula V} : OnlyNegOrF φ → OnlyNegOrF ψ → OnlyNegOrF (.or φ ψ)
  /-- Eventually applied to an `OnlyNegOrF` formula. -/
  | eventually {φ : TemporalFormula V} : OnlyNegOrF φ → OnlyNegOrF (.eventually φ)

section OnlyNegOrFSimp
variable {V : Type*}
@[simp] theorem onlyNegOrF_var (p : V) : OnlyNegOrF (.var p) := OnlyNegOrF.var p
@[simp] theorem onlyNegOrF_neg_iff (φ : TemporalFormula V) :
    OnlyNegOrF (.neg φ) ↔ OnlyNegOrF φ :=
  ⟨fun h ↦ by cases h with | neg h => exact h, OnlyNegOrF.neg⟩
@[simp] theorem onlyNegOrF_or_iff (φ ψ : TemporalFormula V) :
    OnlyNegOrF (.or φ ψ) ↔ OnlyNegOrF φ ∧ OnlyNegOrF ψ :=
  ⟨fun h ↦ by cases h with | or h₁ h₂ => exact ⟨h₁, h₂⟩, fun ⟨h₁, h₂⟩ ↦ OnlyNegOrF.or h₁ h₂⟩
@[simp] theorem onlyNegOrF_eventually_iff (φ : TemporalFormula V) :
    OnlyNegOrF (.eventually φ) ↔ OnlyNegOrF φ :=
  ⟨fun h ↦ by cases h with | eventually h => exact h, OnlyNegOrF.eventually⟩
@[simp] theorem not_onlyNegOrF_next (φ : TemporalFormula V) : ¬ OnlyNegOrF (.next φ) := by
  intro h; cases h
@[simp] theorem not_onlyNegOrF_untilOp (φ ψ : TemporalFormula V) :
    ¬ OnlyNegOrF (.untilOp φ ψ) := by intro h; cases h
@[simp] theorem not_onlyNegOrF_weakUntil (φ ψ : TemporalFormula V) :
    ¬ OnlyNegOrF (.weakUntil φ ψ) := by intro h; cases h
end OnlyNegOrFSimp

/-- Every temporal formula over `Fin 2` without `X`, `U`, and `W` evaluates under `piMod4` into
`temporalFamily8`. -/
theorem mem_temporalFamily8_of_onlyNegOrF (φ : TemporalFormula (Fin 2)) (hφ : OnlyNegOrF φ) :
    temporalTruthSet piMod4 φ ∈ temporalFamily8 := by
  induction hφ with
  | var i =>
    rcases i with ⟨_ | _ | n, hn⟩
    · exact (mem_temporalFamily8_iff _).mpr ⟨false, true, false, truthSet_var0_eq⟩
    · exact (mem_temporalFamily8_iff _).mpr ⟨true, false, false, truthSet_var1_eq⟩
    · omega
  | neg _ ih =>
    obtain ⟨b₀, b₁, b₂, hmod⟩ := (mem_temporalFamily8_iff _).mp ih
    rw [temporalTruthSet_neg, hmod, mod4Set_compl]
    exact (mem_temporalFamily8_iff _).mpr ⟨!b₀, !b₁, !b₂, rfl⟩
  | or _ _ ih₁ ih₂ =>
    obtain ⟨a₀, a₁, a₂, hmod₁⟩ := (mem_temporalFamily8_iff _).mp ih₁
    obtain ⟨b₀, b₁, b₂, hmod₂⟩ := (mem_temporalFamily8_iff _).mp ih₂
    rw [temporalTruthSet_or, hmod₁, hmod₂, mod4Set_union]
    exact (mem_temporalFamily8_iff _).mpr ⟨a₀ || b₀, a₁ || b₁, a₂ || b₂, rfl⟩
  | eventually _ ih =>
    have hev := mem_temporalFamily8_eventually _ ih
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hev
    rcases hev with heq | heq <;> rw [heq]
    · exact (mem_temporalFamily8_iff _).mpr ⟨true, true, true, truthSet_top_eq⟩
    · exact (mem_temporalFamily8_iff _).mpr ⟨false, false, false, truthSet_bot_eq⟩

private lemma mem_untilOp_piMod4_iff (n : ℕ) :
    n ∈ temporalTruthSet piMod4 (.untilOp (.var 0) (.var 1)) ↔ n % 4 = 0 ∨ n % 4 = 3 := by
  simp only [temporalTruthSet, TemporalSatisfies, piMod4, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨m, hmn, hm1, hall⟩
    have hlt : n % 4 < 4 := Nat.mod_lt n (by omega)
    interval_cases h : n % 4
    · exact Or.inl rfl
    · have h1 := hall (n + 1) (by omega) (by omega); omega
    · have h0 := hall n (le_refl n) (by omega); omega
    · exact Or.inr rfl
  · rintro (h0 | h3)
    · exact ⟨n, le_refl n, h0, fun i hni hin ↦ by omega⟩
    · refine ⟨n + 1, by omega, by omega, fun i hni hin ↦ ?_⟩
      have hi : i = n := by omega
      subst hi; omega

private lemma mem_weakUntil_piMod4_iff (n : ℕ) :
    n ∈ temporalTruthSet piMod4 (.weakUntil (.var 0) (.var 1)) ↔ n % 4 = 0 ∨ n % 4 = 3 := by
  rw [mem_temporalTruthSet_iff, temporalSatisfies_weakUntil_iff]
  have hu : (∃ m ≥ n, TemporalSatisfies piMod4 m (.var 1) ∧
      ∀ i, n ≤ i → i < m → TemporalSatisfies piMod4 i (.var 0)) ↔ n % 4 = 0 ∨ n % 4 = 3 :=
    mem_untilOp_piMod4_iff n
  rw [hu]
  constructor
  · rintro (h | hall)
    · exact h
    · have h2 := hall (2 * (n + 1)) (by omega)
      simp only [TemporalSatisfies, piMod4, Set.mem_ofPred_eq] at h2; omega
  · exact Or.inl

/-- Under `piMod4`, the formulas `p U q` and `p W q` have the exact same truth set
`{n | n % 4 = 0 ∨ n % 4 = 3}`. -/
theorem temporalTruthSet_untilOp_eq_weakUntil :
    temporalTruthSet piMod4 (.untilOp (.var 0) (.var 1)) =
      temporalTruthSet piMod4 (.weakUntil (.var 0) (.var 1)) := by
  ext n; rw [mem_untilOp_piMod4_iff, mem_weakUntil_piMod4_iff]

/-- Under `piMod4`, the truth set of `p U q` does not belong to `temporalFamily8`. -/
theorem untilOp_not_mem_temporalFamily8 :
    temporalTruthSet piMod4 (.untilOp (.var 0) (.var 1)) ∉ temporalFamily8 := by
  intro hmem
  obtain ⟨b₀, b₁, b₂, hmod⟩ := (mem_temporalFamily8_iff _).mp hmem
  have h1 : 1 ∈ temporalTruthSet piMod4 (.untilOp (.var 0) (.var 1)) ↔ b₁ = true := by
    rw [hmod]; exact (mem_mod4Set_of_mod_eq (n := 1)).2.1 (by omega)
  have h3 : 3 ∈ temporalTruthSet piMod4 (.untilOp (.var 0) (.var 1)) ↔ b₁ = true := by
    rw [hmod]; exact (mem_mod4Set_of_mod_eq (n := 3)).2.2.2 (by omega)
  rw [mem_untilOp_piMod4_iff] at h1 h3
  have hb1 : b₁ = true := h3.mp (Or.inr rfl)
  have h1' := h1.mpr hb1
  omega

/-- Under `piMod4`, the truth set of `p W q` does not belong to `temporalFamily8`. -/
theorem weakUntil_not_mem_temporalFamily8 :
    temporalTruthSet piMod4 (.weakUntil (.var 0) (.var 1)) ∉ temporalFamily8 := by
  rw [← temporalTruthSet_untilOp_eq_weakUntil]
  exact untilOp_not_mem_temporalFamily8

/-- Over two propositional variables `Fin 2`, `p U q` is not semantically equivalent to any
formula built solely from `¬`, `∨`, and `F`. -/
theorem not_temporalSemEquiv_untilOp_fin2 (φ : TemporalFormula (Fin 2)) (hφ : OnlyNegOrF φ) :
    ¬ TemporalSemEquiv (.untilOp (.var 0) (.var 1)) φ := by
  intro heq
  have hmem := mem_temporalFamily8_of_onlyNegOrF φ hφ
  rw [← heq piMod4] at hmem
  exact untilOp_not_mem_temporalFamily8 hmem

/-- Over two propositional variables `Fin 2`, `p W q` is not semantically equivalent to any
formula built solely from `¬`, `∨`, and `F`. -/
theorem not_temporalSemEquiv_weakUntil_fin2 (φ : TemporalFormula (Fin 2)) (hφ : OnlyNegOrF φ) :
    ¬ TemporalSemEquiv (.weakUntil (.var 0) (.var 1)) φ := by
  intro heq
  have hmem := mem_temporalFamily8_of_onlyNegOrF φ hφ
  rw [← heq piMod4] at hmem
  exact weakUntil_not_mem_temporalFamily8 hmem

private lemma onlyNegOrF_bind {V W : Type*} {φ : TemporalFormula V} (hφ : OnlyNegOrF φ)
    {σ : V → TemporalFormula W} (hσ : ∀ v, OnlyNegOrF (σ v)) : OnlyNegOrF (φ.bind σ) := by
  induction hφ with
  | var v => exact hσ v
  | neg _ ih => exact OnlyNegOrF.neg ih
  | or _ _ ih₁ ih₂ => exact OnlyNegOrF.or ih₁ ih₂
  | eventually _ ih => exact OnlyNegOrF.eventually ih

private lemma not_temporalSemEquiv_of_onlyNegOrF_aux {V : Type*} (π : V → Set ℕ)
    (σ : V → TemporalFormula (Fin 2)) (hσ : ∀ v, temporalTruthSet piMod4 (σ v) = π v)
    (lhs : TemporalFormula V)
    (hlhs : lhs.bind σ = .untilOp (.var 0) (.var 1) ∨
      lhs.bind σ = .weakUntil (.var 0) (.var 1))
    (φ : TemporalFormula V) (hφ' : OnlyNegOrF (φ.bind σ)) :
    ¬ TemporalSemEquiv lhs φ := by
  intro heq
  have hpi := heq π
  have hlift : ∀ ψ : TemporalFormula V,
      temporalTruthSet π ψ = temporalTruthSet piMod4 (ψ.bind σ) := by
    intro ψ; ext n
    simp only [mem_temporalTruthSet_iff, temporalSatisfies_bind]
    have hfun : (fun v ↦ temporalTruthSet piMod4 (σ v)) = π := funext hσ
    rw [hfun]
  rw [hlift lhs, hlift φ] at hpi
  rcases hlhs with hbind | hbind <;> rw [hbind] at hpi
  · exact untilOp_not_mem_temporalFamily8 (hpi ▸ mem_temporalFamily8_of_onlyNegOrF _ hφ')
  · exact weakUntil_not_mem_temporalFamily8 (hpi ▸ mem_temporalFamily8_of_onlyNegOrF _ hφ')

/-- For any distinct propositional variables `p ≠ q`, `p U q` is not semantically equivalent to
any formula built solely from `¬`, `∨`, and `F`. -/
theorem not_temporalSemEquiv_untilOp_of_onlyNegOrF {V : Type*} (p q : V) (hpq : p ≠ q)
    (φ : TemporalFormula V) (hφ : OnlyNegOrF φ) :
    ¬ TemporalSemEquiv (.untilOp (.var p) (.var q)) φ := by
  classical
  let σ : V → TemporalFormula (Fin 2) := fun v ↦ if v = p then .var 0 else .var 1
  exact not_temporalSemEquiv_of_onlyNegOrF_aux
    (fun v ↦ if v = p then piMod4 0 else piMod4 1) σ
    (fun v ↦ by dsimp [σ]; split_ifs <;> rfl)
    (.untilOp (.var p) (.var q)) (Or.inl (by simp [σ, hpq.symm])) φ
    (onlyNegOrF_bind hφ (fun v ↦ by dsimp [σ]; split_ifs <;> exact OnlyNegOrF.var _))

/-- For any distinct propositional variables `p ≠ q`, `p W q` is not semantically equivalent to
any formula built solely from `¬`, `∨`, and `F`. -/
theorem not_temporalSemEquiv_weakUntil_of_onlyNegOrF {V : Type*} (p q : V) (hpq : p ≠ q)
    (φ : TemporalFormula V) (hφ : OnlyNegOrF φ) :
    ¬ TemporalSemEquiv (.weakUntil (.var p) (.var q)) φ := by
  classical
  let σ : V → TemporalFormula (Fin 2) := fun v ↦ if v = p then .var 0 else .var 1
  exact not_temporalSemEquiv_of_onlyNegOrF_aux
    (fun v ↦ if v = p then piMod4 0 else piMod4 1) σ
    (fun v ↦ by dsimp [σ]; split_ifs <;> rfl)
    (.weakUntil (.var p) (.var q)) (Or.inr (by simp [σ, hpq.symm])) φ
    (onlyNegOrF_bind hφ (fun v ↦ by dsimp [σ]; split_ifs <;> exact OnlyNegOrF.var _))

/-! ### Undefinability of `F` through `X` -/

/-- Singleton valuation on a single variable `Unit` concentrated at moment `T : ℕ`:
`π(p) = {T}`. -/
def piSingleton (T : ℕ) : Unit → Set ℕ := fun _ ↦ {T}

/-- Family `α_t = {X ⊆ ℕ | X ⊆ {t, ..., T}}` of subsets contained in `[t, T]`. -/
def alphaSet (T t : ℕ) : Set (Set ℕ) := {X : Set ℕ | X ⊆ Set.Icc t T}

/-- Family `β_t = {{0, ..., t - 1} ∪ X ∪ {T + 1, ...} | X ⊆ {t, ..., T}}` of complements of sets
in `alphaSet T t`. -/
def betaSet (T t : ℕ) : Set (Set ℕ) := {Set.Iio t ∪ X ∪ Set.Ioi T | X ⊆ Set.Icc t T}

/-- Monotonicity of `alphaSet T t` under decrementing `t` when `1 ≤ t`. -/
theorem alphaSet_subset {T t : ℕ} (ht : 1 ≤ t) : alphaSet T t ⊆ alphaSet T (t - 1) := by
  intro X hX n hn
  have hmem := hX hn
  simp only [Set.mem_Icc] at hmem ⊢
  omega

/-- Monotonicity of `betaSet T t` under decrementing `t` when `1 ≤ t`. -/
theorem betaSet_subset {T t : ℕ} (ht : 1 ≤ t) : betaSet T t ⊆ betaSet T (t - 1) := by
  rintro S ⟨X, hX, rfl⟩
  obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, (Nat.sub_add_cancel ht).symm⟩
  simp only [Nat.add_sub_cancel]
  by_cases htT : t ≤ T
  · refine ⟨{t} ∪ X, ?_, ?_⟩
    · intro n hn
      simp only [Set.mem_union, Set.mem_singleton_iff] at hn
      rcases hn with rfl | hn
      · simp only [Set.mem_Icc]; omega
      · have hmem := hX hn; simp only [Set.mem_Icc] at hmem ⊢; omega
    · ext n
      by_cases hnX : n ∈ X
      · simp only [Set.mem_union, Set.mem_Iio, Set.mem_Ioi, Set.mem_singleton_iff, hnX,
          true_or, or_true]
      · simp only [Set.mem_union, Set.mem_Iio, Set.mem_Ioi, Set.mem_singleton_iff, hnX,
          or_false]
        omega
  · refine ⟨∅, Set.empty_subset _, ?_⟩
    ext n
    by_cases hnX : n ∈ X
    · have hmem := hX hnX; simp only [Set.mem_Icc] at hmem; omega
    · simp only [Set.mem_union, Set.mem_Iio, Set.mem_empty_iff_false, Set.mem_Ioi, hnX,
        or_false]
      omega

/-- Strict inclusion `alphaSet T t ⊂ alphaSet T (t - 1)` for `2 ≤ t` and `t ≤ T`. -/
theorem alphaSet_ssubset {T t : ℕ} (ht : 2 ≤ t) (htT : t ≤ T) :
    alphaSet T t ⊂ alphaSet T (t - 1) := by
  rw [Set.ssubset_def]
  refine ⟨alphaSet_subset (by omega), fun hsub ↦ ?_⟩
  have hmem : ({t - 1} : Set ℕ) ∈ alphaSet T (t - 1) := by
    intro n hn; rw [Set.mem_singleton_iff.mp hn]; simp only [Set.mem_Icc]; omega
  have hbad := hsub hmem (Set.mem_singleton (t - 1))
  simp only [Set.mem_Icc] at hbad; omega

/-- Strict inclusion `betaSet T t ⊂ betaSet T (t - 1)` for `2 ≤ t` and `t ≤ T`. -/
theorem betaSet_ssubset {T t : ℕ} (ht : 2 ≤ t) (htT : t ≤ T) :
    betaSet T t ⊂ betaSet T (t - 1) := by
  rw [Set.ssubset_def]
  refine ⟨betaSet_subset (by omega), fun hsub ↦ ?_⟩
  have hmem : Set.Iio (t - 1) ∪ ∅ ∪ Set.Ioi T ∈ betaSet T (t - 1) :=
    ⟨∅, Set.empty_subset _, rfl⟩
  obtain ⟨X, _, hXeq⟩ := hsub hmem
  have hin : t - 1 ∈ Set.Iio t ∪ X ∪ Set.Ioi T := by
    left; left; simp only [Set.mem_Iio]; omega
  rw [hXeq] at hin
  simp only [Set.mem_union, Set.mem_Iio, Set.mem_empty_iff_false, or_false, Set.mem_Ioi] at hin
  omega

private lemma union_mem_alphaBeta (T t : ℕ) {A B : Set ℕ}
    (hA : A ∈ alphaSet T t ∪ betaSet T t) (hB : B ∈ alphaSet T t ∪ betaSet T t) :
    A ∪ B ∈ alphaSet T t ∪ betaSet T t := by
  rcases hA with hA | ⟨X, hX, rfl⟩ <;> rcases hB with hB | ⟨Y, hY, rfl⟩
  · exact Or.inl (Set.union_subset hA hB)
  · exact Or.inr ⟨A ∪ Y, Set.union_subset hA hY, by ext n; simp only [Set.mem_union]; tauto⟩
  · exact Or.inr ⟨X ∪ B, Set.union_subset hX hB, by ext n; simp only [Set.mem_union]; tauto⟩
  · exact Or.inr ⟨X ∪ Y, Set.union_subset hX hY, by ext n; simp only [Set.mem_union]; tauto⟩

private lemma compl_mem_alphaBeta (T t : ℕ) {A : Set ℕ}
    (hA : A ∈ alphaSet T t ∪ betaSet T t) :
    Aᶜ ∈ alphaSet T t ∪ betaSet T t := by
  rcases hA with hA | ⟨X, _, rfl⟩
  · refine Or.inr ⟨Set.Icc t T \ A, Set.sdiff_subset, ?_⟩
    ext n
    by_cases hnA : n ∈ A
    · have hmem := hA hnA
      simp only [Set.mem_union, Set.mem_Iio, Set.mem_sdiff, Set.mem_Icc, Set.mem_Ioi,
        Set.mem_compl_iff, hnA, not_true_eq_false, and_false, or_false, iff_false] at *
      omega
    · simp only [Set.mem_union, Set.mem_Iio, Set.mem_sdiff, Set.mem_Icc, Set.mem_Ioi,
        Set.mem_compl_iff, hnA, not_false_eq_true, and_true, iff_true]
      omega
  · left
    intro n hn
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_Iio, Set.mem_Ioi, not_or] at hn
    simp only [Set.mem_Icc]; omega

/-- Closure of `alphaSet T t ∪ betaSet T t` under disjunction `∨` for any `t : ℕ`. -/
theorem mem_alphaBeta_or {T t : ℕ} (φ ψ : TemporalFormula Unit)
    (hφ : temporalTruthSet (piSingleton T) φ ∈ alphaSet T t ∪ betaSet T t)
    (hψ : temporalTruthSet (piSingleton T) ψ ∈ alphaSet T t ∪ betaSet T t) :
    temporalTruthSet (piSingleton T) (.or φ ψ) ∈ alphaSet T t ∪ betaSet T t := by
  rw [temporalTruthSet_or]; exact union_mem_alphaBeta T t hφ hψ

/-- Closure of `alphaSet T t ∪ betaSet T t` under negation `¬` for any `t : ℕ`. -/
theorem mem_alphaBeta_neg {T t : ℕ} (φ : TemporalFormula Unit)
    (hφ : temporalTruthSet (piSingleton T) φ ∈ alphaSet T t ∪ betaSet T t) :
    temporalTruthSet (piSingleton T) (.neg φ) ∈ alphaSet T t ∪ betaSet T t := by
  rw [temporalTruthSet_neg]; exact compl_mem_alphaBeta T t hφ

/-- Shift closure of `alphaSet T t ∪ betaSet T t` under the next-moment operator `X` for `1 ≤ t`. -/
theorem mem_alphaBeta_next {T t : ℕ} (ht : 1 ≤ t) (φ : TemporalFormula Unit)
    (hφ : temporalTruthSet (piSingleton T) φ ∈ alphaSet T t ∪ betaSet T t) :
    temporalTruthSet (piSingleton T) (.next φ) ∈ alphaSet T (t - 1) ∪ betaSet T (t - 1) := by
  obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, (Nat.sub_add_cancel ht).symm⟩
  simp only [Nat.add_sub_cancel]
  have hshift : temporalTruthSet (piSingleton T) (.next φ) =
      {i | i + 1 ∈ temporalTruthSet (piSingleton T) φ} := rfl
  rw [hshift]
  rcases hφ with hα | ⟨X, hX, hXeq⟩
  · left
    intro i hi; have hmem := hα hi; simp only [Set.mem_Icc] at hmem ⊢; omega
  · right
    by_cases htT : t ≤ T
    · refine ⟨{i | i + 1 ∈ X} ∪ {T}, ?_, ?_⟩
      · intro i hi
        simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff] at hi
        rcases hi with hi | rfl
        · have hmem := hX hi; simp only [Set.mem_Icc] at hmem ⊢; omega
        · simp only [Set.mem_Icc]; omega
      · ext i; rw [← hXeq]
        simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iio, Set.mem_singleton_iff,
          Set.mem_Ioi]
        by_cases hiX : i + 1 ∈ X
        · simp only [hiX, true_or, or_true]
        · simp only [hiX, or_false, false_or]; omega
    · refine ⟨∅, Set.empty_subset _, ?_⟩
      ext i; rw [← hXeq]
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iio, Set.mem_empty_iff_false,
        or_false, Set.mem_Ioi]
      omega

/-- Predicate characterizing temporal formulas built solely from propositional variables,
negation (`¬`), disjunction (`∨`), and next (`X`). -/
inductive OnlyNegOrX {V : Type*} : TemporalFormula V → Prop where
  /-- Propositional variable. -/
  | var (p : V) : OnlyNegOrX (.var p)
  /-- Negation of an `OnlyNegOrX` formula. -/
  | neg {φ : TemporalFormula V} : OnlyNegOrX φ → OnlyNegOrX (.neg φ)
  /-- Disjunction of two `OnlyNegOrX` formulas. -/
  | or {φ ψ : TemporalFormula V} : OnlyNegOrX φ → OnlyNegOrX ψ → OnlyNegOrX (.or φ ψ)
  /-- Next applied to an `OnlyNegOrX` formula. -/
  | next {φ : TemporalFormula V} : OnlyNegOrX φ → OnlyNegOrX (.next φ)

section OnlyNegOrXSimp
variable {V : Type*}
@[simp] theorem onlyNegOrX_var (p : V) : OnlyNegOrX (.var p) := OnlyNegOrX.var p
@[simp] theorem onlyNegOrX_neg_iff (φ : TemporalFormula V) :
    OnlyNegOrX (.neg φ) ↔ OnlyNegOrX φ :=
  ⟨fun h ↦ by cases h with | neg h => exact h, OnlyNegOrX.neg⟩
@[simp] theorem onlyNegOrX_or_iff (φ ψ : TemporalFormula V) :
    OnlyNegOrX (.or φ ψ) ↔ OnlyNegOrX φ ∧ OnlyNegOrX ψ :=
  ⟨fun h ↦ by cases h with | or h₁ h₂ => exact ⟨h₁, h₂⟩, fun ⟨h₁, h₂⟩ ↦ OnlyNegOrX.or h₁ h₂⟩
@[simp] theorem not_onlyNegOrX_eventually (φ : TemporalFormula V) :
    ¬ OnlyNegOrX (.eventually φ) := by intro h; cases h
@[simp] theorem onlyNegOrX_next_iff (φ : TemporalFormula V) :
    OnlyNegOrX (.next φ) ↔ OnlyNegOrX φ :=
  ⟨fun h ↦ by cases h with | next h => exact h, OnlyNegOrX.next⟩
@[simp] theorem not_onlyNegOrX_untilOp (φ ψ : TemporalFormula V) :
    ¬ OnlyNegOrX (.untilOp φ ψ) := by intro h; cases h
@[simp] theorem not_onlyNegOrX_weakUntil (φ ψ : TemporalFormula V) :
    ¬ OnlyNegOrX (.weakUntil φ ψ) := by intro h; cases h

/-- Number of occurrences of the next-moment operator `X` in a temporal formula `φ`. -/
def nextCount : TemporalFormula V → ℕ
  | .var _ => 0
  | .neg φ => nextCount φ
  | .or φ ψ => nextCount φ + nextCount ψ
  | .eventually φ => nextCount φ
  | .next φ => nextCount φ + 1
  | .untilOp φ ψ => nextCount φ + nextCount ψ
  | .weakUntil φ ψ => nextCount φ + nextCount ψ

@[simp, grind =] theorem nextCount_var (p : V) : nextCount (.var p) = 0 := rfl
@[simp, grind =] theorem nextCount_neg (φ : TemporalFormula V) :
    nextCount φ.neg = nextCount φ := rfl
@[simp, grind =] theorem nextCount_or (φ ψ : TemporalFormula V) :
    nextCount (φ.or ψ) = nextCount φ + nextCount ψ := rfl
@[simp, grind =] theorem nextCount_eventually (φ : TemporalFormula V) :
    nextCount φ.eventually = nextCount φ := rfl
@[simp, grind =] theorem nextCount_next (φ : TemporalFormula V) :
    nextCount φ.next = nextCount φ + 1 := rfl
@[simp, grind =] theorem nextCount_untilOp (φ ψ : TemporalFormula V) :
    nextCount (φ.untilOp ψ) = nextCount φ + nextCount ψ := rfl
@[simp, grind =] theorem nextCount_weakUntil (φ ψ : TemporalFormula V) :
    nextCount (φ.weakUntil ψ) = nextCount φ + nextCount ψ := rfl
end OnlyNegOrXSimp

/-- Any formula `φ` over `Unit` built from `¬`, `∨`, and at most `k ≤ T` occurrences of `X`
has truth set in `alphaSet T (T - k) ∪ betaSet T (T - k)` under `piSingleton T`. -/
theorem mem_alphaBeta_of_nextCount_le {T k : ℕ} (hkT : k ≤ T) (φ : TemporalFormula Unit)
    (hφ : OnlyNegOrX φ) (hk : nextCount φ ≤ k) :
    temporalTruthSet (piSingleton T) φ ∈ alphaSet T (T - k) ∪ betaSet T (T - k) := by
  induction hφ generalizing k with
  | var _ =>
    left; intro n hn
    simp only [temporalTruthSet, TemporalSatisfies, piSingleton, Set.mem_ofPred_eq,
      Set.mem_singleton_iff] at hn
    subst hn; simp only [Set.mem_Icc]; omega
  | neg _ ih =>
    rw [temporalTruthSet_neg]
    exact compl_mem_alphaBeta T (T - k) (ih hkT hk)
  | or _ _ ih₁ ih₂ =>
    rw [temporalTruthSet_or]; simp only [nextCount] at hk
    exact union_mem_alphaBeta T (T - k) (ih₁ hkT (by omega)) (ih₂ hkT (by omega))
  | next _ ih =>
    simp only [nextCount] at hk
    have hsub := ih (k := k - 1) (by omega) (by omega)
    have hstep := mem_alphaBeta_next (T := T) (t := T - (k - 1)) (by omega) _ hsub
    have heq : T - (k - 1) - 1 = T - k := by omega
    rwa [heq] at hstep

/-- Moment `0` belongs to the truth set of `F p` under `piSingleton T`. -/
theorem zero_mem_eventually_piSingleton (T : ℕ) :
    0 ∈ temporalTruthSet (piSingleton T) (.eventually (.var ())) :=
  ⟨T, Nat.zero_le T, Set.mem_singleton T⟩

/-- Moment `T + 1` does not belong to the truth set of `F p` under `piSingleton T`. -/
theorem succ_not_mem_eventually_piSingleton (T : ℕ) :
    T + 1 ∉ temporalTruthSet (piSingleton T) (.eventually (.var ())) := by
  rintro ⟨m, hm, hmT⟩
  have hEq : m = T := Set.mem_singleton_iff.mp hmT
  omega

/-- For `1 ≤ T`, the truth set of `F p` under `piSingleton T` lies outside
`alphaSet T 1 ∪ betaSet T 1`. -/
theorem eventually_not_mem_alphaBeta_one {T : ℕ} (hT : 1 ≤ T) :
    temporalTruthSet (piSingleton T) (.eventually (.var ())) ∉ alphaSet T 1 ∪ betaSet T 1 := by
  obtain ⟨T', rfl⟩ : ∃ T', T = T' + 1 := ⟨T - 1, (Nat.sub_add_cancel hT).symm⟩
  rintro (hα | ⟨X, _, hX⟩)
  · have h0 := hα (zero_mem_eventually_piSingleton (T' + 1))
    simp only [Set.mem_Icc] at h0; omega
  · have hT1 : (T' + 1) + 1 ∈ Set.Iio 1 ∪ X ∪ Set.Ioi (T' + 1) := by
      right; simp only [Set.mem_Ioi]; omega
    rw [hX] at hT1
    exact succ_not_mem_eventually_piSingleton (T' + 1) hT1

/-- Over a single propositional variable `Unit`, `F p` is not semantically equivalent to any
formula built solely from `¬`, `∨`, and `X`. -/
theorem not_temporalSemEquiv_eventually_unit (φ : TemporalFormula Unit) (hφ : OnlyNegOrX φ) :
    ¬ TemporalSemEquiv (.eventually (.var ())) φ := by
  intro heq
  let k := nextCount φ
  have hmem := mem_alphaBeta_of_nextCount_le (T := k + 1) (k := k) (by omega) φ hφ (le_refl k)
  have hsub : k + 1 - k = 1 := by omega
  rw [hsub, ← heq (piSingleton (k + 1))] at hmem
  exact eventually_not_mem_alphaBeta_one (by omega) hmem

private lemma onlyNegOrX_bind {V W : Type*} {φ : TemporalFormula V} (hφ : OnlyNegOrX φ)
    {σ : V → TemporalFormula W} (hσ : ∀ v, OnlyNegOrX (σ v)) : OnlyNegOrX (φ.bind σ) := by
  induction hφ with
  | var v => exact hσ v
  | neg _ ih => exact OnlyNegOrX.neg ih
  | or _ _ ih₁ ih₂ => exact OnlyNegOrX.or ih₁ ih₂
  | next _ ih => exact OnlyNegOrX.next ih

/-- For any propositional variable `p : V`, `F p` is not semantically equivalent to any formula
built solely from `¬`, `∨`, and `X`. -/
theorem not_temporalSemEquiv_eventually_of_onlyNegOrX {V : Type*} (p : V)
    (φ : TemporalFormula V) (hφ : OnlyNegOrX φ) :
    ¬ TemporalSemEquiv (.eventually (.var p)) φ := by
  intro heq
  apply not_temporalSemEquiv_eventually_unit (φ.bind (fun _ ↦ .var ()))
    (onlyNegOrX_bind hφ (fun _ ↦ OnlyNegOrX.var ()))
  intro π₀
  have hlift : ∀ ψ : TemporalFormula V,
      temporalTruthSet π₀ (ψ.bind (fun _ ↦ .var ())) = temporalTruthSet (fun _ ↦ π₀ ()) ψ := by
    intro ψ; ext n; simp only [mem_temporalTruthSet_iff, temporalSatisfies_bind]; rfl
  rw [hlift φ, ← heq (fun _ ↦ π₀ ()), ← hlift (.eventually (.var p))]
  rfl

end Papers.arxiv_2208_04422
