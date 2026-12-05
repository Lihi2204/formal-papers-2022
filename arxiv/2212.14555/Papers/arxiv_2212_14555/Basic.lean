module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Max Sklar, "Relative Probability on Finite Outcome Spaces: A Systematic Examination of its
Axiomatization, Properties, and Applications", arXiv:2212.14555 (v1),
https://arxiv.org/abs/2212.14555. Original paper copyright (c) 2022 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2212_14555.Magnitude
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.Distributions.Binomial
public import PaperLib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Categorical Distributions, Relative Probability Functions, and Examples (`arXiv:2212.14555v1`)

Formalization of Section 3, Section 4, and Section 5.1 of Max Sklar, *Relative Probability on
Finite Outcome Spaces: A Systematic Examination of its Axiomatization, Properties, and
Applications* (`main.tex`, `arXiv:2212.14555v1`).

## Main declarations

- `RelProbFun`, `RelProbFun.Comparable`, `RelProbFun.path_comp_matchedBy_fin`,
  `RelProbFun.path_comp_matchedBy_list`: RPF axioms,
  comparability, and path composition.
- `pmfEventProb`, `pmfEventRatio`, `RelProbFun.ofPMF`: event ratios and
  RPF embedding of `PMF Ω`.
- `stdSimplexEquivIsProbDist`, `stdSimplexEquivPMF`, `stdSimplex_fin_three_eq_convexHull`,
  `loseInfoPMF`: simplex equivalences and boundary loss-of-information
  example.
- `RelProbFun.uniform`, `RelProbFun.indeterminate`, `RelProbFun.IsCertain`,
  `RelProbFun.extendCertain`, `RelProbFun.empty`, `RelProbFun.unit`,
  `RelProbFun.IsFiniteGeometric`, `RelProbFun.finiteGeometric`, `RelProbFun.binomial`: standard
  RPF examples (`\label{def:uniform_rpf}`–`\label{def:binomial_rpf}`); `RelProbFun.binomial` is
  connected to `ProbabilityTheory.binomial` via `RelProbFun.binomial_eq_ofPMF_binomial` and
  `RelProbFun.binomial_apply_eq_measure_div`.

## Source correspondence

- `main.tex` (`arXiv:2212.14555v1`):
  - Section 3 (`main.tex:249–344`): `stdSimplexEquivIsProbDist`,
    `stdSimplexEquivPMF`, `stdSimplex_fin_three_eq_convexHull`, `pmfEventProb`, `pmfEventRatio`,
    `loseInfoPMF`, `ofPMF_loseInfoPMF_one_two`, `ofPMF_loseInfoPMF_at_zero_one_two`.
  - Section 4.1 (`main.tex:350–381`): `RelProbFun`,
    `RelProbFun.Comparable`, `RelProbFun.path_comp_matchedBy_fin`,
    `RelProbFun.path_comp_matchedBy_ne_nil`.
  - Section 4.2 (`main.tex:382–428`, `\label{def:uniform_rpf}`–`\label{def:binomial_rpf}`):
    `RelProbFun.uniform`, `RelProbFun.indeterminate`, `RelProbFun.IsCertain`,
    `RelProbFun.extendCertain`, `RelProbFun.empty`, `RelProbFun.unit`,
    `RelProbFun.IsFiniteGeometric`, `RelProbFun.finiteGeometric`, `RelProbFun.binomial`,
    `RelProbFun.binomial_eq_ofPMF_binomial`, `RelProbFun.binomial_apply_eq_measure_div`.
  - Section 5.1 (`main.tex:520–537`): `RelProbFun.ofPMF`.

## Formalization Notes

- In `\label{def:indeterminate_rpf}` (`main.tex:391–394`), setting $P(h_1, h_2) = \ast$ on the
  diagonal $h_1 = h_2$ conflicts with the identity axiom $P(h, h) = 1$
  (`\label{def:fundamental_laws}`, `main.tex:357`); `RelProbFun.indeterminate` sets $P(h, h) = 1$
  and $P(h_1, h_2) = \ast$ for $h_1 \neq h_2$ (counterexample in
  `Papers/arxiv_2212_14555/Errata.lean`; see `README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2212_14555

open scoped ENNReal NNReal BigOperators

/-! ### Relative Probability Functions and Comparability -/

/-- A relative probability function (RPF) on an outcome space `Ω`: a pairwise ratio map
`Ω → Ω → WildcardMagnitude` satisfying the identity, inverse, and composition axioms. -/
@[ext]
structure RelProbFun (Ω : Type*) where
  /-- Underlying pairwise relative probability function `Ω → Ω → WildcardMagnitude`. -/
  toFun : Ω → Ω → WildcardMagnitude
  /-- Identity axiom: every outcome has relative probability `1` with respect to itself. -/
  id_axiom : ∀ h : Ω, toFun h h = 1
  /-- Inverse axiom: reversing arguments inverts the relative probability. -/
  inv_axiom : ∀ h₁ h₂ : Ω, toFun h₁ h₂ = (toFun h₂ h₁)⁻¹
  /-- Composition axiom: `P(h₁, h₃)` is matched by `P(h₁, h₂) * P(h₂, h₃)`. -/
  comp_axiom : ∀ h₁ h₂ h₃ : Ω, toFun h₁ h₃ :≅ toFun h₁ h₂ * toFun h₂ h₃

namespace RelProbFun

section Core

variable {Ω : Type*}

/-- Coercion from `RelProbFun Ω` to its underlying function `Ω → Ω → WildcardMagnitude`. -/
instance : CoeFun (RelProbFun Ω) (fun _ ↦ Ω → Ω → WildcardMagnitude) := ⟨RelProbFun.toFun⟩

/-- Evaluating a constructed `RelProbFun` recovers the underlying function. -/
@[simp]
theorem coe_mk (f : Ω → Ω → WildcardMagnitude) (hid : ∀ h : Ω, f h h = 1)
    (hinv : ∀ h₁ h₂ : Ω, f h₁ h₂ = (f h₂ h₁)⁻¹)
    (hcomp : ∀ h₁ h₂ h₃ : Ω, f h₁ h₃ :≅ f h₁ h₂ * f h₂ h₃) :
    ((⟨f, hid, hinv, hcomp⟩ : RelProbFun Ω) : Ω → Ω → WildcardMagnitude) = f := rfl

/-- Every outcome has relative probability `1` with respect to itself. -/
@[simp]
theorem apply_self (P : RelProbFun Ω) (h : Ω) : P h h = 1 := P.id_axiom h

/-- Reversing the arguments of a relative probability function inverts the value. -/
theorem apply_inv (P : RelProbFun Ω) (h₁ h₂ : Ω) : P h₁ h₂ = (P h₂ h₁)⁻¹ := P.inv_axiom h₁ h₂

/-- Inversion of `P h₁ h₂` equals `P h₂ h₁`. -/
theorem inv_apply (P : RelProbFun Ω) (h₁ h₂ : Ω) : (P h₁ h₂)⁻¹ = P h₂ h₁ := (P.inv_axiom h₂ h₁).symm

/-- Composition law for `RelProbFun`: `P h₁ h₃` is matched by `P h₁ h₂ * P h₂ h₃`. -/
theorem apply_comp (P : RelProbFun Ω) (h₁ h₂ h₃ : Ω) : P h₁ h₃ :≅ P h₁ h₂ * P h₂ h₃ :=
  P.comp_axiom h₁ h₂ h₃

/-- `P h₁ h₂ = .wildcard` if and only if `P h₂ h₁ = .wildcard`. -/
theorem eq_wildcard_symm_iff (P : RelProbFun Ω) (h₁ h₂ : Ω) :
    P h₁ h₂ = .wildcard ↔ P h₂ h₁ = .wildcard := by
  rw [P.inv_axiom h₁ h₂, WildcardMagnitude.inv_eq_wildcard_iff]

/-- `P h₁ h₂ = 0` if and only if `P h₂ h₁ = ⊤`. -/
theorem eq_zero_iff_symm_eq_top (P : RelProbFun Ω) (h₁ h₂ : Ω) : P h₁ h₂ = 0 ↔ P h₂ h₁ = ⊤ := by
  rw [P.inv_axiom h₁ h₂, WildcardMagnitude.inv_eq_zero_iff]

/-- `P h₁ h₂ = ⊤` if and only if `P h₂ h₁ = 0`. -/
theorem eq_top_iff_symm_eq_zero (P : RelProbFun Ω) (h₁ h₂ : Ω) : P h₁ h₂ = ⊤ ↔ P h₂ h₁ = 0 := by
  rw [P.inv_axiom h₁ h₂, WildcardMagnitude.inv_eq_top_iff]

/-- `0 < P h₁ h₂` if and only if `P h₂ h₁ < ⊤`. -/
theorem pos_iff_symm_lt_top (P : RelProbFun Ω) (h₁ h₂ : Ω) : 0 < P h₁ h₂ ↔ P h₂ h₁ < ⊤ := by
  rw [P.inv_axiom h₁ h₂, WildcardMagnitude.inv_pos_iff]

/-- `P h₁ h₂ < ⊤` if and only if `0 < P h₂ h₁`. -/
theorem lt_top_iff_symm_pos (P : RelProbFun Ω) (h₁ h₂ : Ω) : P h₁ h₂ < ⊤ ↔ 0 < P h₂ h₁ := by
  rw [P.inv_axiom h₁ h₂, WildcardMagnitude.inv_lt_top_iff]

/-- Whenever `P h₁ h₂ * P h₂ h₃ ≠ .wildcard`, composition holds with strict equality. -/
theorem eq_mul_of_ne_wildcard (P : RelProbFun Ω) {h₁ h₂ h₃ : Ω}
    (h : P h₁ h₂ * P h₂ h₃ ≠ .wildcard) : P h₁ h₃ = P h₁ h₂ * P h₂ h₃ :=
  WildcardMagnitude.eq_of_matchedBy_of_ne_wildcard (P.comp_axiom h₁ h₂ h₃) h

/-- Outcomes `h₁` and `h₂` are comparable under `P` when `P h₁ h₂ ≠ .wildcard`. -/
def Comparable (P : RelProbFun Ω) (h₁ h₂ : Ω) : Prop := P h₁ h₂ ≠ .wildcard

/-- Unfolding formula for `RelProbFun.Comparable`. -/
theorem comparable_def (P : RelProbFun Ω) (h₁ h₂ : Ω) :
    P.Comparable h₁ h₂ = (P h₁ h₂ ≠ .wildcard) := rfl

/-- Characterization of `RelProbFun.Comparable`. -/
@[simp, grind =] theorem comparable_iff (P : RelProbFun Ω) (h₁ h₂ : Ω) :
    P.Comparable h₁ h₂ ↔ P h₁ h₂ ≠ .wildcard := Iff.rfl

/-- Every outcome is comparable to itself. -/
theorem comparable_self (P : RelProbFun Ω) (h : Ω) : P.Comparable h h := by simp

/-- Comparability is symmetric. -/
theorem comparable_symm {P : RelProbFun Ω} {h₁ h₂ : Ω} (h : P.Comparable h₁ h₂) :
    P.Comparable h₂ h₁ := by
  rw [comparable_iff] at h ⊢; exact (P.eq_wildcard_symm_iff h₁ h₂).not.mp h

/-- Comparability is symmetric as an equivalence. -/
theorem comparable_comm (P : RelProbFun Ω) (h₁ h₂ : Ω) :
    P.Comparable h₁ h₂ ↔ P.Comparable h₂ h₁ := ⟨comparable_symm, comparable_symm⟩

/-- Path composition for finite chains indexed by `Fin (n + 1)`:
$P(f(0), f(n)) :\cong \prod_{k=0}^{n-1} P(f(k), f(k+1))$. -/
theorem path_comp_matchedBy_fin (P : RelProbFun Ω) :
    ∀ {n : ℕ} (f : Fin (n + 1) → Ω),
      P (f 0) (f ⟨n, Nat.lt_succ_self n⟩) :≅ ∏ k : Fin n, P (f k.castSucc) (f k.succ)
  | 0, f => by simp
  | n + 1, f => by
    have ih := path_comp_matchedBy_fin P (fun k : Fin (n + 1) ↦ f k.castSucc)
    have hcomp := P.comp_axiom (f 0) (f (Fin.last n).castSucc) (f ⟨n + 1, Nat.lt_succ_self _⟩)
    rw [Fin.prod_univ_castSucc]
    have hid : (Fin.last n).succ = ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ := by ext; rfl
    have hmul : P (f 0) (f (Fin.last n).castSucc) *
        P (f (Fin.last n).castSucc) (f ⟨n + 1, Nat.lt_succ_self (n + 1)⟩) :≅
        (∏ k : Fin n, P (f k.castSucc.castSucc) (f k.castSucc.succ)) *
          P (f (Fin.last n).castSucc) (f (Fin.last n).succ) := by
      rw [hid]; exact WildcardMagnitude.matchedBy.mul ih (WildcardMagnitude.matchedBy_refl _)
    exact WildcardMagnitude.matchedBy_trans hcomp hmul

/-- Path composition along a list `h₀ :: l`: `P h₀ (l.getLastD h₀)` is matched by the
product of consecutive transition ratios. -/
theorem path_comp_matchedBy_list (P : RelProbFun Ω) :
    ∀ (h₀ : Ω) (l : List Ω),
      P h₀ (l.getLastD h₀) :≅ (List.zipWith (fun a b ↦ P a b) (h₀ :: l) l).prod
  | h₀, [] => by simp
  | h₀, h₁ :: t => by
    have ih := path_comp_matchedBy_list P h₁ t
    have hcomp := P.comp_axiom h₀ h₁ (t.getLastD h₁)
    rw [List.getLastD_cons, List.zipWith_cons_cons, List.prod_cons]
    exact WildcardMagnitude.matchedBy_trans hcomp
      (WildcardMagnitude.matchedBy.mul (WildcardMagnitude.matchedBy_refl _) ih)

private theorem getLast_cons_eq_getLastD (h₀ : Ω) :
    ∀ (t : List Ω) (ht : h₀ :: t ≠ []), (h₀ :: t).getLast ht = t.getLastD h₀
  | [], _ => rfl
  | h₁ :: t', _ => by
    rw [List.getLast_cons (List.cons_ne_nil h₁ t'), List.getLastD_cons]
    exact getLast_cons_eq_getLastD h₁ t' (List.cons_ne_nil h₁ t')

/-- Path composition for any nonempty list `l` of outcomes:
$P(l_0, l_{\mathrm{last}}) :\cong \prod_{k=0}^{|l|-2} P(l_k, l_{k+1})$. -/
theorem path_comp_matchedBy_ne_nil (P : RelProbFun Ω) :
    ∀ {l : List Ω} (hl : l ≠ []),
      P (l.head hl) (l.getLast hl) :≅ (List.zipWith (fun a b ↦ P a b) l l.tail).prod
  | [], hl => absurd rfl hl
  | h₀ :: t, _ => by
    rw [List.head_cons, getLast_cons_eq_getLastD h₀ t (List.cons_ne_nil h₀ t), List.tail_cons]
    exact path_comp_matchedBy_list P h₀ t

end Core

end RelProbFun

/-! ### Categorical Distributions, Events, and Standard Simplex -/

section Categorical

variable {Ω : Type*}

private theorem val_div_zero_mul_zero_div_val (a b : ℝ≥0∞) (ha : a ≠ ⊤) (hb : b ≠ ⊤) :
    (WildcardMagnitude.val a / 0) * (0 / WildcardMagnitude.val b) = .wildcard := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp [WildcardMagnitude.div_eq_mul_inv]
  · rcases eq_or_ne b 0 with rfl | hb0
    · simp [WildcardMagnitude.div_eq_mul_inv]
    · rw [WildcardMagnitude.div_eq_mul_inv, WildcardMagnitude.div_eq_mul_inv,
        WildcardMagnitude.inv_zero, ← WildcardMagnitude.val_top,
        WildcardMagnitude.val_mul_val_of_ne (by simp [ha0]), ENNReal.mul_top ha0,
        WildcardMagnitude.val_top, WildcardMagnitude.inv_val, ← WildcardMagnitude.val_zero,
        WildcardMagnitude.val_mul_val_of_ne (by simp [ENNReal.inv_eq_top, hb0]),
        zero_mul, WildcardMagnitude.val_zero, WildcardMagnitude.top_mul_zero]

/-- Probability of a finite event `e : Finset Ω` under a categorical distribution `P : PMF Ω`,
defined as $P(e) = \sum_{h \in e} P(h)$. -/
noncomputable def pmfEventProb (P : PMF Ω) (e : Finset Ω) : ℝ≥0∞ := ∑ h ∈ e, P h

/-- Unfolding formula for `pmfEventProb`. -/
theorem pmfEventProb_def (P : PMF Ω) (e : Finset Ω) : pmfEventProb P e = ∑ h ∈ e, P h := rfl

/-- `pmfEventProb` agrees with `P.toOuterMeasure` on finite sets. -/
theorem pmfEventProb_eq_toOuterMeasure (P : PMF Ω) (e : Finset Ω) :
    pmfEventProb P e = P.toOuterMeasure e := (P.toOuterMeasure_apply_finset e).symm

/-- The empty event has probability zero. -/
@[simp, grind =] theorem pmfEventProb_empty (P : PMF Ω) : pmfEventProb P ∅ = 0 := by
  simp [pmfEventProb]

/-- Event probability of a singleton `{h}` equals `P h`. -/
@[simp, grind =] theorem pmfEventProb_singleton (P : PMF Ω) (h : Ω) :
    pmfEventProb P {h} = P h := by simp [pmfEventProb]

/-- The universal event `Finset.univ` has probability `1`. -/
@[simp, grind =] theorem pmfEventProb_univ [Fintype Ω] (P : PMF Ω) :
    pmfEventProb P Finset.univ = 1 := by
  rw [pmfEventProb_eq_toOuterMeasure, Finset.coe_univ, PMF.toOuterMeasure_apply_eq_one_iff]
  exact Set.subset_univ _

/-- Event probability is at most `1`. -/
theorem pmfEventProb_le_one (P : PMF Ω) (e : Finset Ω) : pmfEventProb P e ≤ 1 := by
  rw [pmfEventProb_eq_toOuterMeasure]
  exact ((PMF.toOuterMeasure_apply_eq_one_iff P Set.univ).mpr (Set.subset_univ _)) ▸
    P.toOuterMeasure.mono (Set.subset_univ _)

/-- Event probability is never `⊤`. -/
theorem pmfEventProb_ne_top (P : PMF Ω) (e : Finset Ω) : pmfEventProb P e ≠ ⊤ :=
  (lt_of_le_of_lt (pmfEventProb_le_one P e) ENNReal.one_lt_top).ne

/-- Event probability is strictly less than `⊤`. -/
theorem pmfEventProb_lt_top (P : PMF Ω) (e : Finset Ω) : pmfEventProb P e < ⊤ :=
  Ne.lt_top (pmfEventProb_ne_top P e)

/-- Relative probability of events `e₁` and `e₂` derived from a categorical distribution `P`,
defined as $P(e_1, e_2) = P(e_1) / P(e_2) \in \mathbb{M}^*$. -/
noncomputable def pmfEventRatio (P : PMF Ω) (e₁ e₂ : Finset Ω) : WildcardMagnitude :=
  .val (pmfEventProb P e₁) / .val (pmfEventProb P e₂)

/-- Unfolding formula for `pmfEventRatio`. -/
theorem pmfEventRatio_def (P : PMF Ω) (e₁ e₂ : Finset Ω) :
    pmfEventRatio P e₁ e₂ = .val (pmfEventProb P e₁) / .val (pmfEventProb P e₂) := rfl

/-- `pmfEventRatio` evaluates to `.wildcard` iff both events have probability zero. -/
theorem pmfEventRatio_eq_wildcard_iff (P : PMF Ω) (e₁ e₂ : Finset Ω) :
    pmfEventRatio P e₁ e₂ = .wildcard ↔ pmfEventProb P e₁ = 0 ∧ pmfEventProb P e₂ = 0 := by
  rw [pmfEventRatio_def, WildcardMagnitude.div_eq_wildcard_iff]
  simp [pmfEventProb_ne_top P e₁, pmfEventProb_ne_top P e₂]

/-- Reversing the events in `pmfEventRatio` inverts the ratio. -/
theorem pmfEventRatio_inv (P : PMF Ω) (e₁ e₂ : Finset Ω) :
    pmfEventRatio P e₁ e₂ = (pmfEventRatio P e₂ e₁)⁻¹ := (inv_div _ _).symm

/-- Composition matching law for `pmfEventRatio`. -/
theorem pmfEventRatio_comp (P : PMF Ω) (e₁ e₂ e₃ : Finset Ω) :
    pmfEventRatio P e₁ e₃ :≅ pmfEventRatio P e₁ e₂ * pmfEventRatio P e₂ e₃ := by
  rcases eq_or_ne (pmfEventProb P e₂) 0 with h0 | hne
  · simp only [pmfEventRatio_def]
    rw [h0, WildcardMagnitude.val_zero,
      val_div_zero_mul_zero_div_val _ _ (pmfEventProb_ne_top P e₁) (pmfEventProb_ne_top P e₃)]
    exact WildcardMagnitude.matchedBy_wildcard _
  · simp only [pmfEventRatio_def]
    rw [WildcardMagnitude.div_mul_div_of_pos_of_lt_top _ _
      (WildcardMagnitude.zero_lt_val.mpr hne.bot_lt)
      (WildcardMagnitude.val_lt_top.mpr (pmfEventProb_lt_top P e₂))]

/-- Self-ratio of a positive-probability event equals `1`. -/
theorem pmfEventRatio_self_of_ne_zero (P : PMF Ω) {e : Finset Ω} (he : pmfEventProb P e ≠ 0) :
    pmfEventRatio P e e = 1 :=
  (pmfEventRatio_def P e e).symm ▸ WildcardMagnitude.div_eq_mul_inv _ _ ▸
    WildcardMagnitude.mul_inv_cancel_of_pos_of_lt_top
      (WildcardMagnitude.zero_lt_val.mpr he.bot_lt)
      (WildcardMagnitude.val_lt_top.mpr (pmfEventProb_lt_top P e))

/-- Event ratio on singletons equals the quotient of point masses. -/
theorem pmfEventRatio_singleton (P : PMF Ω) (h₁ h₂ : Ω) :
    pmfEventRatio P {h₁} {h₂} = .val (P h₁) / .val (P h₂) := by simp [pmfEventRatio]

/-- Relative probability function derived from a categorical distribution `P : PMF Ω`:
`P(h₁, h₂) = P(h₁) / P(h₂)` for distinct outcomes, and `1` on the diagonal `h₁ = h₂`. -/
noncomputable def RelProbFun.ofPMF (P : PMF Ω) : RelProbFun Ω where
  toFun h₁ h₂ := @ite _ (h₁ = h₂) (Classical.propDecidable _) 1 (.val (P h₁) / .val (P h₂))
  id_axiom h := by classical simp
  inv_axiom h₁ h₂ := by classical by_cases h : h₁ = h₂ <;> simp [h, eq_comm]
  comp_axiom h₁ h₂ h₃ := by
    classical
    by_cases h13 : h₁ = h₃
    · subst h13
      by_cases h12 : h₁ = h₂
      · subst h12; simp
      · simp only [↓reduceIte, h12, Ne.symm h12]
        rw [← inv_div (WildcardMagnitude.val (P h₁)) (WildcardMagnitude.val (P h₂))]
        exact WildcardMagnitude.one_matchedBy_mul_inv _
    · by_cases h12 : h₁ = h₂
      · subst h12; simp [h13]
      · by_cases h23 : h₂ = h₃
        · subst h23; simp [h13]
        · simp only [h13, ↓reduceIte, h12, h23]
          rcases eq_or_ne (P h₂) 0 with h20 | h20
          · rw [h20, WildcardMagnitude.val_zero,
              val_div_zero_mul_zero_div_val _ _ (P.apply_ne_top h₁) (P.apply_ne_top h₃)]
            exact WildcardMagnitude.matchedBy_wildcard _
          · rw [WildcardMagnitude.div_mul_div_of_pos_of_lt_top _ _
              (WildcardMagnitude.zero_lt_val.mpr h20.bot_lt)
              (WildcardMagnitude.val_lt_top.mpr (P.apply_lt_top h₂))]

/-- Pointwise evaluation formula for `RelProbFun.ofPMF`. -/
theorem RelProbFun.ofPMF_apply (P : PMF Ω) (h₁ h₂ : Ω) :
    RelProbFun.ofPMF P h₁ h₂ =
      @ite _ (h₁ = h₂) (Classical.propDecidable _) 1 (.val (P h₁) / .val (P h₂)) := rfl

/-- Evaluating `RelProbFun.ofPMF P` on the diagonal gives `1`. -/
theorem RelProbFun.ofPMF_apply_self (P : PMF Ω) (h : Ω) : RelProbFun.ofPMF P h h = 1 :=
  (RelProbFun.ofPMF P).id_axiom h

/-- Evaluating `RelProbFun.ofPMF P` on distinct outcomes gives `.val (P h₁) / .val (P h₂)`. -/
@[simp] theorem RelProbFun.ofPMF_apply_of_ne (P : PMF Ω) {h₁ h₂ : Ω} (hne : h₁ ≠ h₂) :
    RelProbFun.ofPMF P h₁ h₂ = .val (P h₁) / .val (P h₂) :=
  RelProbFun.ofPMF_apply P h₁ h₂ ▸
    (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ absurd h hne

/-- `RelProbFun.ofPMF P h₁ h₂` agrees with `pmfEventRatio P {h₁} {h₂}` whenever `h₁ ≠ h₂` or
`P h₁ ≠ 0`. -/
theorem RelProbFun.ofPMF_apply_eq_pmfEventRatio (P : PMF Ω) {h₁ h₂ : Ω}
    (h : h₁ ≠ h₂ ∨ P h₁ ≠ 0) : RelProbFun.ofPMF P h₁ h₂ = pmfEventRatio P {h₁} {h₂} := by
  rcases h with hne | h0
  · rw [RelProbFun.ofPMF_apply_of_ne P hne, pmfEventRatio_singleton]
  · rcases eq_or_ne h₁ h₂ with rfl | hne
    · rw [RelProbFun.ofPMF_apply_self, pmfEventRatio_self_of_ne_zero P (by simpa using h0)]
    · rw [RelProbFun.ofPMF_apply_of_ne P hne, pmfEventRatio_singleton]

/-- `RelProbFun.ofPMF P h₁ h₂ = .val (P h₁ / P h₂)` whenever at least one of `P h₁` or `P h₂` is
nonzero. -/
theorem RelProbFun.ofPMF_apply_eq_val_div (P : PMF Ω) {h₁ h₂ : Ω} (h : P h₁ ≠ 0 ∨ P h₂ ≠ 0) :
    RelProbFun.ofPMF P h₁ h₂ = .val (P h₁ / P h₂) := by
  rcases eq_or_ne h₁ h₂ with rfl | hne
  · have h0 : P h₁ ≠ 0 := by rcases h with h0 | h0 <;> exact h0
    rw [RelProbFun.ofPMF_apply_self, ENNReal.div_self h0 (P.apply_ne_top h₁),
      WildcardMagnitude.val_one]
  · rw [RelProbFun.ofPMF_apply_of_ne P hne, WildcardMagnitude.div_val]
    have hcond : ¬((P h₁ = 0 ∧ P h₂ = 0) ∨ (P h₁ = ⊤ ∧ P h₂ = ⊤)) := by
      rintro (⟨h1, h2⟩ | ⟨h1, _⟩)
      · rcases h with h' | h' <;> exact h' (by assumption)
      · exact P.apply_ne_top h₁ h1
    simp [hcond]

/-! ### Standard Simplex and `IsProbDist` Equivalences -/

/-- Canonical equivalence between the standard simplex `Convexity.StdSimplex ℝ Ω` and finite
probability distributions `{p : Ω → ℝ // ProbabilityTheory.IsProbDist p}`. -/
noncomputable def stdSimplexEquivIsProbDist (Ω : Type*) [Fintype Ω] :
    Convexity.StdSimplex ℝ Ω ≃ {p : Ω → ℝ // ProbabilityTheory.IsProbDist p} where
  toFun t := ⟨(t.weights : Ω → ℝ), ProbabilityTheory.isProbDist_weights t⟩
  invFun p :=
    { weights := Finsupp.equivFunOnFinite.symm p.1
      nonneg := fun i ↦ by simpa using p.2.nonneg i
      total := by simpa [Finsupp.sum_fintype] using p.2.sum_eq_one }
  left_inv t := by ext i; simp
  right_inv p := by ext i; simp

/-- Forward evaluation of `stdSimplexEquivIsProbDist`. -/
@[simp] theorem stdSimplexEquivIsProbDist_apply [Fintype Ω] (t : Convexity.StdSimplex ℝ Ω) :
    (stdSimplexEquivIsProbDist Ω t).1 = (t.weights : Ω → ℝ) := rfl

/-- Inverse evaluation of `stdSimplexEquivIsProbDist`. -/
@[simp] theorem stdSimplexEquivIsProbDist_symm_apply [Fintype Ω]
    (p : {p : Ω → ℝ // ProbabilityTheory.IsProbDist p}) (i : Ω) :
    ((stdSimplexEquivIsProbDist Ω).symm p).weights i = p.1 i := rfl

/-- Canonical equivalence between `Convexity.StdSimplex ℝ Ω` and `PMF Ω` on a finite type `Ω`. -/
noncomputable def stdSimplexEquivPMF (Ω : Type*) [Fintype Ω] : Convexity.StdSimplex ℝ Ω ≃ PMF Ω :=
  (stdSimplexEquivIsProbDist Ω).trans (ProbabilityTheory.probDistEquivPMF Ω)

/-- Forward evaluation of `stdSimplexEquivPMF`. -/
@[simp] theorem stdSimplexEquivPMF_apply [Fintype Ω] (t : Convexity.StdSimplex ℝ Ω) (x : Ω) :
    stdSimplexEquivPMF Ω t x = ENNReal.ofReal (t.weights x) := rfl

/-- Inverse evaluation of `stdSimplexEquivPMF`. -/
@[simp] theorem stdSimplexEquivPMF_symm_apply [Fintype Ω] (P : PMF Ω) (x : Ω) :
    ((stdSimplexEquivPMF Ω).symm P).weights x = (P x).toReal := rfl

/-- The weight-vector image of `Convexity.StdSimplex ℝ Ω` equals the convex hull of the standard
basis vectors `Pi.single i 1`. -/
theorem stdSimplex_range_eq_convexHull (Ω : Type*) [Finite Ω] [DecidableEq Ω] :
    Set.range (fun t : Convexity.StdSimplex ℝ Ω ↦ (t.weights : Ω → ℝ)) =
      convexHull ℝ (Set.range fun i : Ω ↦ Pi.single i (1 : ℝ)) := by
  have := Fintype.ofFinite Ω
  ext x
  conv_rhs => rw [← Set.image_univ]
  rw [TauCeti.mem_convexHull_pi_single_iff, Convexity.StdSimplex.mem_range_toFun_comp_weights_iff]
  simp

/-- For $K = 3$, the weight-vector image of `Convexity.StdSimplex ℝ (Fin 3)` is the triangle
connecting `(1, 0, 0)`, `(0, 1, 0)`, and `(0, 0, 1)`. -/
theorem stdSimplex_fin_three_eq_convexHull :
    Set.range (fun t : Convexity.StdSimplex ℝ (Fin 3) ↦ (t.weights : Fin 3 → ℝ)) =
      convexHull ℝ ({![(1 : ℝ), 0, 0], ![0, 1, 0], ![0, 0, 1]} : Set (Fin 3 → ℝ)) := by
  rw [stdSimplex_range_eq_convexHull (Fin 3)]
  congr 1; ext v
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> [left; (right; left); (right; right)] <;> ext j <;> fin_cases j <;> simp
  · rintro (rfl | rfl | rfl)
    exacts [⟨0, by ext j; fin_cases j <;> simp⟩, ⟨1, by ext j; fin_cases j <;> simp⟩,
      ⟨2, by ext j; fin_cases j <;> simp⟩]

/-! ### Loss of Information at Simplex Boundaries -/

/-- Probability weight vector on `Fin 3` given by `(1 - ε, (2/3) * ε, (1/3) * ε)`. -/
noncomputable def loseInfoWeights (ε : ℝ) : Fin 3 → ℝ :=
  ![1 - ε, (2 / 3 : ℝ) * ε, (1 / 3 : ℝ) * ε]

/-- For `0 ≤ ε ≤ 1`, `loseInfoWeights ε` is a finite probability distribution on `Fin 3`. -/
theorem isProbDist_loseInfoWeights {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ProbabilityTheory.IsProbDist (loseInfoWeights ε) := by
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun i ↦ ?_, by simp [Fin.sum_univ_three, loseInfoWeights]; ring⟩
  fin_cases i <;> simp [loseInfoWeights] <;> linarith

/-- Categorical distribution on `Fin 3` given by `P(0) = 1 - ε`, `P(1) = (2/3) * ε`, and
`P(2) = (1/3) * ε`. -/
noncomputable def loseInfoPMF {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) : PMF (Fin 3) :=
  (isProbDist_loseInfoWeights hε0 hε1).toPMF

/-- Mass of `loseInfoPMF` at outcome `0`. -/
@[simp] theorem loseInfoPMF_zero {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    loseInfoPMF hε0 hε1 0 = ENNReal.ofReal (1 - ε) := rfl

/-- Mass of `loseInfoPMF` at outcome `1`. -/
@[simp] theorem loseInfoPMF_one {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    loseInfoPMF hε0 hε1 1 = ENNReal.ofReal ((2 / 3 : ℝ) * ε) := rfl

/-- Mass of `loseInfoPMF` at outcome `2`. -/
@[simp] theorem loseInfoPMF_two {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    loseInfoPMF hε0 hε1 2 = ENNReal.ofReal ((1 / 3 : ℝ) * ε) := rfl

/-- For `0 < ε ≤ 1`, the relative probability of outcome `1` to `2` in `loseInfoPMF` is `2`. -/
theorem ofPMF_loseInfoPMF_one_two {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    RelProbFun.ofPMF (loseInfoPMF hε0.le hε1) 1 2 = .val 2 := by
  have hne0 : ENNReal.ofReal ((1 / 3 : ℝ) * ε) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  have h1 : ENNReal.ofReal ((2 / 3 : ℝ) * ε) = 2 * ENNReal.ofReal ((1 / 3 : ℝ) * ε) := by
    rw [show (2 / 3 : ℝ) * ε = 2 * ((1 / 3 : ℝ) * ε) by ring,
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  rw [RelProbFun.ofPMF_apply_of_ne _ (by decide), loseInfoPMF_one, loseInfoPMF_two,
    WildcardMagnitude.div_val, h1, ite_eq_right_iff.mpr (fun hc ↦ absurd hc (by
      rintro (⟨_, h⟩ | ⟨_, h⟩); exacts [hne0 h, ENNReal.ofReal_ne_top h])),
    ENNReal.mul_div_cancel_right hne0 ENNReal.ofReal_ne_top]

/-- At `ε = 0`, `loseInfoPMF` degenerates to the point mass `PMF.pure 0`. -/
theorem loseInfoPMF_at_zero : loseInfoPMF (le_refl (0 : ℝ)) zero_le_one = PMF.pure 0 := by
  ext i; fin_cases i <;> simp [loseInfoPMF, loseInfoWeights]

/-- Under `PMF.pure (0 : Fin 3)`, outcomes `1` and `2` are incomparable (ratio `.wildcard`). -/
theorem ofPMF_pure_zero_one_two : RelProbFun.ofPMF (PMF.pure (0 : Fin 3)) 1 2 = .wildcard := by
  rw [RelProbFun.ofPMF_apply_of_ne _ (by decide)]; simp

/-- At the boundary `ε = 0`, `loseInfoPMF` loses the relative ratio between `1` and `2`, giving
`.wildcard`. -/
theorem ofPMF_loseInfoPMF_at_zero_one_two :
    RelProbFun.ofPMF (loseInfoPMF (le_refl (0 : ℝ)) zero_le_one) 1 2 = .wildcard := by
  rw [loseInfoPMF_at_zero, ofPMF_pure_zero_one_two]

end Categorical

/-! ### Common Examples of Relative Probability Functions -/

namespace RelProbFun

section Examples

variable {Ω : Type*}

/-- The uniform RPF on `Ω`: every pair of outcomes has relative probability `1`. -/
noncomputable def uniform (Ω : Type*) : RelProbFun Ω where
  toFun _ _ := 1
  id_axiom _ := rfl
  inv_axiom _ _ := WildcardMagnitude.inv_one.symm
  comp_axiom _ _ _ := by simp

/-- Evaluating `RelProbFun.uniform Ω` at any pair returns `1`. -/
@[simp, grind =]
theorem uniform_apply (Ω : Type*) (h₁ h₂ : Ω) : uniform Ω h₁ h₂ = 1 := rfl

/-- The indeterminate RPF on `Ω`: `1` on the diagonal `h₁ = h₂` (as required by `id_axiom`) and
`.wildcard` off the diagonal. -/
noncomputable def indeterminate (Ω : Type*) : RelProbFun Ω where
  toFun h₁ h₂ := @ite _ (h₁ = h₂) (Classical.propDecidable _) 1 .wildcard
  id_axiom h := by classical simp
  inv_axiom h₁ h₂ := by classical by_cases h : h₁ = h₂ <;> simp [h, eq_comm]
  comp_axiom h₁ h₂ h₃ := by
    classical
    by_cases h13 : h₁ = h₃ <;> by_cases h12 : h₁ = h₂ <;> by_cases h23 : h₂ = h₃ <;>
      simp_all [eq_comm]

/-- Evaluating `RelProbFun.indeterminate Ω` on the diagonal returns `1`. -/
theorem indeterminate_apply_self (Ω : Type*) (h : Ω) : indeterminate Ω h h = 1 :=
  (indeterminate Ω).id_axiom h

/-- Evaluating `RelProbFun.indeterminate Ω` on distinct outcomes returns `.wildcard`. -/
@[simp] theorem indeterminate_apply_of_ne (Ω : Type*) {h₁ h₂ : Ω} (hne : h₁ ≠ h₂) :
    indeterminate Ω h₁ h₂ = .wildcard :=
  (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ absurd h hne

/-- An RPF `P` is certain if some outcome `hC` has infinite relative probability `⊤` against every
other outcome `h ≠ hC`. -/
def IsCertain (P : RelProbFun Ω) : Prop := ∃ hC : Ω, ∀ h : Ω, h ≠ hC → P hC h = ⊤

/-- Unfolding formula for `RelProbFun.IsCertain`. -/
theorem isCertain_def (P : RelProbFun Ω) :
    P.IsCertain = ∃ hC : Ω, ∀ h : Ω, h ≠ hC → P hC h = ⊤ := rfl

/-- Characterization of `RelProbFun.IsCertain`. -/
@[simp, grind =] theorem isCertain_iff (P : RelProbFun Ω) :
    P.IsCertain ↔ ∃ hC : Ω, ∀ h : Ω, h ≠ hC → P hC h = ⊤ := Iff.rfl

/-- Adjoins a certain outcome `hC` to any RPF `P₀` on `{h : Ω // h ≠ hC}`, assigning `P hC h = ⊤`
and `P h hC = 0` for all `h ≠ hC` and preserving `P₀` on `{h ≠ hC}`. -/
noncomputable def extendCertain (hC : Ω) (P₀ : RelProbFun {h : Ω // h ≠ hC}) : RelProbFun Ω where
  toFun h₁ h₂ :=
    @dite _ (h₁ = hC) (Classical.propDecidable _)
      (fun _ ↦ @ite _ (h₂ = hC) (Classical.propDecidable _) 1 ⊤)
      (fun h1 ↦ @dite _ (h₂ = hC) (Classical.propDecidable _)
        (fun _ ↦ 0) (fun h2 ↦ P₀ ⟨h₁, h1⟩ ⟨h₂, h2⟩))
  id_axiom h := by classical by_cases hhc : h = hC <;> simp [hhc]
  inv_axiom h₁ h₂ := by
    classical
    by_cases h1 : h₁ = hC <;> by_cases h2 : h₂ = hC
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
    · simp only [h1, ↓reduceDIte, h2]; exact P₀.inv_axiom ⟨h₁, h1⟩ ⟨h₂, h2⟩
  comp_axiom h₁ h₂ h₃ := by
    classical
    by_cases h1 : h₁ = hC <;> by_cases h2 : h₂ = hC <;> by_cases h3 : h₃ = hC
    · simp [h1, h2, h3]
    · simp [h1, h2, h3]
    · simp [h1, h2, h3]
    · simp only [h1, ↓reduceDIte, h3, ↓reduceIte, h2]
      cases hval : P₀ ⟨h₂, h2⟩ ⟨h₃, h3⟩ with
      | wildcard => simp
      | val x =>
        rcases eq_or_ne x 0 with rfl | hx0
        · simp
        · rw [← WildcardMagnitude.val_top,
            WildcardMagnitude.val_mul_val_of_ne (by simp [hx0]), ENNReal.top_mul hx0]
    · simp [h1, h2, h3]
    · simp [h1, h2, h3]
    · simp only [h1, ↓reduceDIte, h3, h2]
      cases hval : P₀ ⟨h₁, h1⟩ ⟨h₂, h2⟩ with
      | wildcard => simp
      | val x =>
        rcases eq_or_ne x ⊤ with rfl | hxt
        · simp
        · rw [← WildcardMagnitude.val_zero,
            WildcardMagnitude.val_mul_val_of_ne (by simp [hxt]), mul_zero,
            WildcardMagnitude.val_zero]
    · simp only [h1, ↓reduceDIte, h3, h2]; exact P₀.comp_axiom ⟨h₁, h1⟩ ⟨h₂, h2⟩ ⟨h₃, h3⟩

/-- Evaluating `extendCertain hC P₀` on `(hC, hC)` yields `1`. -/
theorem extendCertain_apply_certain_self (hC : Ω) (P₀ : RelProbFun {h : Ω // h ≠ hC}) :
    extendCertain hC P₀ hC hC = 1 := (extendCertain hC P₀).id_axiom hC

/-- Evaluating `extendCertain hC P₀` on `(hC, h)` for `h ≠ hC` yields `⊤`. -/
@[simp] theorem extendCertain_apply_certain_left (hC : Ω) (P₀ : RelProbFun {h : Ω // h ≠ hC})
    {h : Ω} (hne : h ≠ hC) : extendCertain hC P₀ hC h = ⊤ := by
  classical
  change @dite WildcardMagnitude (hC = hC) (Classical.propDecidable _)
    (fun _ ↦ @ite _ (h = hC) (Classical.propDecidable _) 1 ⊤) _ = ⊤; simp [hne]

/-- Evaluating `extendCertain hC P₀` on `(h, hC)` for `h ≠ hC` yields `0`. -/
@[simp] theorem extendCertain_apply_certain_right (hC : Ω) (P₀ : RelProbFun {h : Ω // h ≠ hC})
    {h : Ω} (hne : h ≠ hC) : extendCertain hC P₀ h hC = 0 := by
  classical
  change @dite WildcardMagnitude (h = hC) (Classical.propDecidable _) _ _ = 0; simp [hne]

/-- Evaluating `extendCertain hC P₀` off `hC` agrees with `P₀`. -/
@[simp] theorem extendCertain_apply_of_ne (hC : Ω) (P₀ : RelProbFun {h : Ω // h ≠ hC})
    {h₁ h₂ : Ω} (h1 : h₁ ≠ hC) (h2 : h₂ ≠ hC) :
    extendCertain hC P₀ h₁ h₂ = P₀ ⟨h₁, h1⟩ ⟨h₂, h2⟩ := by
  classical
  change @dite WildcardMagnitude (h₁ = hC) (Classical.propDecidable _) _ _ = _; simp [h1, h2]

/-- Every `extendCertain hC P₀` is a certain RPF. -/
theorem isCertain_extendCertain (hC : Ω) (P₀ : RelProbFun {h : Ω // h ≠ hC}) :
    (extendCertain hC P₀).IsCertain :=
  ⟨hC, fun _ hne ↦ extendCertain_apply_certain_left hC P₀ hne⟩

/-- Every certain RPF is of the form `extendCertain hC P₀` for some `P₀` on `{h // h ≠ hC}`. -/
theorem exists_extendCertain_of_isCertain {P : RelProbFun Ω} (hP : P.IsCertain) :
    ∃ (hC : Ω) (P₀ : RelProbFun {h : Ω // h ≠ hC}), P = extendCertain hC P₀ := by
  rcases hP with ⟨hC, hhC⟩
  let P₀ : RelProbFun {h : Ω // h ≠ hC} :=
    { toFun := fun a b ↦ P a.1 b.1
      id_axiom := fun a ↦ P.id_axiom a.1
      inv_axiom := fun a b ↦ P.inv_axiom a.1 b.1
      comp_axiom := fun a b c ↦ P.comp_axiom a.1 b.1 c.1 }
  refine ⟨hC, P₀, ?_⟩
  ext h₁ h₂
  by_cases h1 : h₁ = hC <;> by_cases h2 : h₂ = hC
  · simp [h1, h2]
  · simp [h1, h2, hhC h₂ h2]
  · have hrev : P h₁ hC = 0 := (P.eq_zero_iff_symm_eq_top h₁ hC).mpr (hhC h₁ h1)
    simp [h1, h2, hrev]
  · simp [h1, h2, P₀]

/-- The empty RPF on an empty outcome type `Ω`. -/
def empty (Ω : Type*) [IsEmpty Ω] : RelProbFun Ω where
  toFun h₁ _ := IsEmpty.elim ‹IsEmpty Ω› h₁
  id_axiom h := IsEmpty.elim ‹IsEmpty Ω› h
  inv_axiom h₁ _ := IsEmpty.elim ‹IsEmpty Ω› h₁
  comp_axiom h₁ _ _ := IsEmpty.elim ‹IsEmpty Ω› h₁

/-- On an empty outcome type `Ω`, any two RPFs are equal. -/
theorem subsingleton_of_isEmpty [IsEmpty Ω] (P Q : RelProbFun Ω) : P = Q := by
  ext h₁ _; exact IsEmpty.elim ‹IsEmpty Ω› h₁

/-- `RelProbFun Ω` is a subsingleton when `Ω` is empty. -/
instance instSubsingletonRelProbFunOfIsEmpty [IsEmpty Ω] : Subsingleton (RelProbFun Ω) :=
  ⟨subsingleton_of_isEmpty⟩

/-- `RelProbFun Ω` has a unique inhabitant when `Ω` is empty. -/
instance instUniqueRelProbFunOfIsEmpty [IsEmpty Ω] : Unique (RelProbFun Ω) where
  default := empty Ω; uniq P := subsingleton_of_isEmpty P (empty Ω)

/-- The unit RPF on a unique-element outcome type `Ω`, adjoining the single outcome `default` to
the empty RPF on `{h : Ω // h ≠ default}`. -/
noncomputable def unit (Ω : Type*) [Unique Ω] : RelProbFun Ω :=
  extendCertain (default : Ω)
    (@empty {h : Ω // h ≠ default} ⟨fun x ↦ x.2 (Unique.eq_default x.1)⟩)

/-- On a unique-element outcome type `Ω`, every RPF equals `RelProbFun.unit Ω`. -/
theorem eq_unit [Unique Ω] (P : RelProbFun Ω) : P = unit Ω := by
  ext h₁ h₂; rw [Subsingleton.elim h₁ h₂, P.id_axiom, (unit Ω).id_axiom]

/-- `RelProbFun Ω` has a unique inhabitant when `Ω` is `Unique`. -/
noncomputable instance instUniqueRelProbFunOfUnique [Unique Ω] : Unique (RelProbFun Ω) where
  default := unit Ω; uniq := eq_unit

/-- The unit RPF coincides with the uniform RPF. -/
theorem unit_eq_uniform (Ω : Type*) [Unique Ω] : unit Ω = uniform Ω := by
  ext h₁ h₂
  rw [Subsingleton.elim h₁ default, Subsingleton.elim h₂ default, unit,
    extendCertain_apply_certain_self, uniform_apply]

/-- The unit RPF is certain. -/
theorem unit_isCertain (Ω : Type*) [Unique Ω] : (unit Ω).IsCertain :=
  isCertain_extendCertain _ _

/-- An RPF `P` on `Fin K` is finite geometric with ratio `r : ℝ≥0∞` if every adjacent step
`P (i + 1) i` equals `.val r`. -/
def IsFiniteGeometric {K : ℕ} (P : RelProbFun (Fin K)) (r : ℝ≥0∞) : Prop :=
  ∀ i : ℕ, (hi : i + 1 < K) → P ⟨i + 1, hi⟩ ⟨i, Nat.lt_of_succ_lt hi⟩ = .val r

/-- Unfolding formula for `RelProbFun.IsFiniteGeometric`. -/
theorem isFiniteGeometric_def {K : ℕ} (P : RelProbFun (Fin K)) (r : ℝ≥0∞) :
    P.IsFiniteGeometric r =
      (∀ i : ℕ, (hi : i + 1 < K) → P ⟨i + 1, hi⟩ ⟨i, Nat.lt_of_succ_lt hi⟩ = .val r) := rfl

/-- Characterization of `RelProbFun.IsFiniteGeometric`. -/
@[simp, grind =] theorem isFiniteGeometric_iff {K : ℕ} (P : RelProbFun (Fin K)) (r : ℝ≥0∞) :
    P.IsFiniteGeometric r ↔
      ∀ i : ℕ, (hi : i + 1 < K) → P ⟨i + 1, hi⟩ ⟨i, Nat.lt_of_succ_lt hi⟩ = .val r := Iff.rfl

/-- The finite geometric RPF on `Fin K` with ratio `r : ℝ≥0∞`: `P i j = (.val r) ^ (i - j)`. -/
noncomputable def finiteGeometric (K : ℕ) (r : ℝ≥0∞) : RelProbFun (Fin K) where
  toFun i j := (.val r : WildcardMagnitude) ^ ((i : ℤ) - (j : ℤ))
  id_axiom i := by simp
  inv_axiom i j := by rw [← _root_.zpow_neg, neg_sub]
  comp_axiom i j k := by
    rw [show (i : ℤ) - (k : ℤ) = ((i : ℤ) - (j : ℤ)) + ((j : ℤ) - (k : ℤ)) by ring]
    exact WildcardMagnitude.zpow_add_matchedBy (.val r) _ _

/-- Evaluation formula for `RelProbFun.finiteGeometric`. -/
@[simp] theorem finiteGeometric_apply (K : ℕ) (r : ℝ≥0∞) (i j : Fin K) :
    finiteGeometric K r i j = (.val r : WildcardMagnitude) ^ ((i : ℤ) - (j : ℤ)) := rfl

/-- Adjacent steps of `RelProbFun.finiteGeometric K r` equal `.val r`. -/
theorem finiteGeometric_apply_succ (K : ℕ) (r : ℝ≥0∞) {i : ℕ} (hi : i + 1 < K) :
    finiteGeometric K r ⟨i + 1, hi⟩ ⟨i, Nat.lt_of_succ_lt hi⟩ = .val r := by
  simp [finiteGeometric_apply]

/-- `RelProbFun.finiteGeometric K r` is finite geometric with ratio `r`. -/
theorem isFiniteGeometric_finiteGeometric (K : ℕ) (r : ℝ≥0∞) :
    (finiteGeometric K r).IsFiniteGeometric r := fun _ hi ↦ finiteGeometric_apply_succ K r hi

private theorem apply_eq_finiteGeometric_of_gt {K : ℕ} {P : RelProbFun (Fin K)} {r : ℝ≥0∞}
    (hP : P.IsFiniteGeometric r) {i j : Fin K} (hij : (j : ℕ) < (i : ℕ)) :
    P i j = (.val r : WildcardMagnitude) ^ ((i : ℤ) - (j : ℤ)) := by
  set d : ℕ := (i : ℕ) - (j : ℕ)
  have hd : 0 < d := Nat.sub_pos_of_lt hij
  let f : Fin (d + 1) → Fin K := fun k ↦ ⟨(i : ℕ) - (k : ℕ), by omega⟩
  have hf0 : f 0 = i := by ext; simp [f]
  have hfd : f ⟨d, Nat.lt_succ_self d⟩ = j := by ext; simp [f, d]; omega
  have hpath := P.path_comp_matchedBy_fin f; rw [hf0, hfd] at hpath
  have hprod : (∏ k : Fin d, P (f k.castSucc) (f k.succ)) = (.val r : WildcardMagnitude) ^ d := by
    have hpt : ∀ k : Fin d, P (f k.castSucc) (f k.succ) = .val r := fun k ↦ by
      have hk : (k : ℕ) < d := k.isLt
      have hidx : (i : ℕ) - ((k : ℕ) + 1) + 1 = (i : ℕ) - (k : ℕ) := by omega
      have hlt : (i : ℕ) - ((k : ℕ) + 1) + 1 < K := by
        rw [hidx]; exact lt_of_le_of_lt (Nat.sub_le _ _) i.isLt
      convert hP ((i : ℕ) - ((k : ℕ) + 1)) hlt using 2
      · ext; exact hidx.symm
      · ext; rfl
    simp [hpt]
  rw [hprod, WildcardMagnitude.pow_val] at hpath
  have heq := WildcardMagnitude.eq_of_matchedBy_of_ne_wildcard hpath
    (WildcardMagnitude.val_ne_wildcard (r ^ d))
  rw [heq, show (i : ℤ) - (j : ℤ) = (d : ℤ) by omega, _root_.zpow_natCast,
    WildcardMagnitude.pow_val]

/-- Every finite geometric RPF on `Fin K` with ratio `r` equals `RelProbFun.finiteGeometric K r`,
including the limit cases `r = 0` and `r = ⊤`. -/
theorem eq_finiteGeometric_of_isFiniteGeometric {K : ℕ} {P : RelProbFun (Fin K)} {r : ℝ≥0∞}
    (hP : P.IsFiniteGeometric r) : P = finiteGeometric K r := by
  ext i j; rw [finiteGeometric_apply]
  rcases lt_trichotomy (i : ℕ) (j : ℕ) with hij | hij | hij
  · rw [P.inv_axiom i j, apply_eq_finiteGeometric_of_gt hP hij, ← _root_.zpow_neg, neg_sub]
  · have hij' : i = j := Fin.ext hij; subst hij'; simp
  · exact apply_eq_finiteGeometric_of_gt hP hij

private theorem natCast_factorial_mul_pos (n k : ℕ) :
    (0 : ℝ≥0∞) < ((Nat.factorial k * Nat.factorial (n - k) : ℕ) : ℝ≥0∞) :=
  Nat.cast_pos.mpr (Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos (n - k)))

private theorem natCast_factorial_mul_lt_top (n k : ℕ) :
    ((Nat.factorial k * Nat.factorial (n - k) : ℕ) : ℝ≥0∞) < ⊤ := ENNReal.natCast_lt_top _

/-- The relative binomial distribution on `Fin (n + 1)` with parameter `p : unitInterval`,
defined by
$P(h_1, h_2) = \frac{h_2!(n - h_2)!}{h_1!(n - h_1)!} \left(\frac{p}{1 - p}\right)^{h_1 - h_2}$. -/
noncomputable def binomial (n : ℕ) (p : unitInterval) : RelProbFun (Fin (n + 1)) where
  toFun h₁ h₂ :=
    (WildcardMagnitude.val ((Nat.factorial h₂ * Nat.factorial (n - h₂) : ℕ) : ℝ≥0∞) /
      WildcardMagnitude.val ((Nat.factorial h₁ * Nat.factorial (n - h₁) : ℕ) : ℝ≥0∞)) *
      (WildcardMagnitude.val (ENNReal.ofReal (p : ℝ) / ENNReal.ofReal (1 - (p : ℝ)))) ^
        ((h₁ : ℤ) - (h₂ : ℤ))
  id_axiom h := by
    rw [sub_self, _root_.zpow_zero, mul_one, WildcardMagnitude.div_eq_mul_inv]
    exact WildcardMagnitude.mul_inv_cancel_of_pos_of_lt_top
      (WildcardMagnitude.zero_lt_val.mpr (natCast_factorial_mul_pos n h))
      (WildcardMagnitude.val_lt_top.mpr (natCast_factorial_mul_lt_top n h))
  inv_axiom h₁ h₂ := by rw [WildcardMagnitude.mul_inv, _root_.inv_div, ← _root_.zpow_neg, neg_sub]
  comp_axiom h₁ h₂ h₃ := by
    let w := fun k : Fin (n + 1) ↦
      WildcardMagnitude.val ((Nat.factorial k * Nat.factorial (n - k) : ℕ) : ℝ≥0∞)
    have hz := WildcardMagnitude.zpow_add_matchedBy
      (WildcardMagnitude.val (ENNReal.ofReal (p : ℝ) / ENNReal.ofReal (1 - (p : ℝ))))
      ((h₁ : ℤ) - (h₂ : ℤ)) ((h₂ : ℤ) - (h₃ : ℤ))
    rw [show ((h₁ : ℤ) - (h₂ : ℤ)) + ((h₂ : ℤ) - (h₃ : ℤ)) = (h₁ : ℤ) - (h₃ : ℤ) by ring] at hz
    have hw : w h₃ / w h₁ = (w h₂ / w h₁) * (w h₃ / w h₂) := by
      rw [_root_.mul_comm (w h₂ / w h₁)]
      exact (WildcardMagnitude.div_mul_div_of_pos_of_lt_top _ _
        (WildcardMagnitude.zero_lt_val.mpr (natCast_factorial_mul_pos n h₂))
        (WildcardMagnitude.val_lt_top.mpr (natCast_factorial_mul_lt_top n h₂))).symm
    have hm := WildcardMagnitude.matchedBy.mul (WildcardMagnitude.matchedBy_refl (w h₃ / w h₁)) hz
    convert hm using 1; rw [hw]; ac_rfl

/-- Evaluation formula for `RelProbFun.binomial`. -/
@[simp] theorem binomial_apply (n : ℕ) (p : unitInterval) (h₁ h₂ : Fin (n + 1)) :
    binomial n p h₁ h₂ =
      (WildcardMagnitude.val ((Nat.factorial h₂ * Nat.factorial (n - h₂) : ℕ) : ℝ≥0∞) /
        WildcardMagnitude.val ((Nat.factorial h₁ * Nat.factorial (n - h₁) : ℕ) : ℝ≥0∞)) *
        (WildcardMagnitude.val (ENNReal.ofReal (p : ℝ) / ENNReal.ofReal (1 - (p : ℝ)))) ^
          ((h₁ : ℤ) - (h₂ : ℤ)) := rfl

private theorem map_ofNat_binomial_toPMF_apply (n : ℕ) (p : unitInterval) (i : Fin (n + 1)) :
    ((ProbabilityTheory.binomial n p).map (Fin.ofNat (n + 1))).toPMF i =
      ProbabilityTheory.binomial n p {(i : ℕ)} := by
  rw [MeasureTheory.Measure.toPMF_apply,
    MeasureTheory.Measure.map_apply Measurable.of_discrete (.singleton i)]
  refine (MeasureTheory.measure_eq_measure_of_null_sdiff ?_ ?_).symm
  · intro k hk
    rw [Set.mem_singleton_iff.mp hk, Set.mem_preimage, Set.mem_singleton_iff]
    exact Fin.ext (Nat.mod_eq_of_lt i.isLt)
  · rw [MeasureTheory.measure_eq_zero_iff_ae_notMem, MeasureTheory.ae_iff_of_countable]
    intro k hk hmem
    have hle : k ≤ n := by
      by_contra hgt
      push Not at hgt
      rw [ProbabilityTheory.binomial_singleton, Nat.choose_eq_zero_of_lt hgt] at hk
      simp at hk
    have hmod : k % (n + 1) = k := Nat.mod_eq_of_lt (Nat.lt_succ_of_le hle)
    have hki : k = (i : ℕ) := by
      have h1 : Fin.ofNat (n + 1) k = i := hmem.1
      simpa [Fin.ext_iff, hmod] using h1
    exact hmem.2 hki

private theorem binomial_ratio_nnreal (n : ℕ) (p : ℝ≥0) (hp0 : 0 < p) (hp1 : p < 1)
    (h₁ h₂ : Fin (n + 1)) :
    ((n.choose (h₁ : ℕ) : ℝ≥0) * p ^ (h₁ : ℕ) * (1 - p) ^ (n - (h₁ : ℕ))) /
        ((n.choose (h₂ : ℕ) : ℝ≥0) * p ^ (h₂ : ℕ) * (1 - p) ^ (n - (h₂ : ℕ))) =
      ((Nat.factorial h₂ * Nat.factorial (n - h₂) : ℕ) /
          (Nat.factorial h₁ * Nat.factorial (n - h₁) : ℕ) : ℝ≥0) *
        (p / (1 - p)) ^ ((h₁ : ℤ) - (h₂ : ℤ)) := by
  let W : ℕ → ℝ≥0 := fun k ↦ ((Nat.factorial k * Nat.factorial (n - k) : ℕ) : ℝ≥0)
  have h1p : (1 - p : ℝ≥0) ≠ 0 := (tsub_pos_of_lt hp1).ne'
  have hW : ∀ k, W k ≠ 0 := fun k ↦
    Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (Nat.factorial_ne_zero k) (Nat.factorial_ne_zero _))
  have hc : ∀ h : Fin (n + 1), (n.choose (h : ℕ) : ℝ≥0) = (Nat.factorial n : ℝ≥0) / W h :=
    fun h ↦ eq_div_of_mul_eq (hW h) (by
      have hfac := Nat.choose_mul_factorial_mul_factorial (Nat.lt_succ_iff.mp h.isLt)
      rw [mul_assoc] at hfac; dsimp only [W]; exact_mod_cast hfac)
  have hq : ∀ h : Fin (n + 1), (1 - p) ^ (n - (h : ℕ)) = (1 - p) ^ n / (1 - p) ^ (h : ℕ) :=
    fun h ↦ eq_div_of_mul_eq (pow_ne_zero _ h1p)
      (by rw [mul_comm, ← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp h.isLt)])
  rw [zpow_sub₀ (div_ne_zero hp0.ne' h1p), zpow_natCast, zpow_natCast, div_pow, div_pow,
    hc h₁, hc h₂, hq h₁, hq h₂]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  have hfn : (Nat.factorial n : ℝ≥0) * (Nat.factorial n : ℝ≥0)⁻¹ = 1 :=
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  have hqn : (1 - p) ^ n * ((1 - p) ^ n)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero n h1p)
  calc _ = ((Nat.factorial n : ℝ≥0) * (Nat.factorial n : ℝ≥0)⁻¹) *
        ((1 - p) ^ n * ((1 - p) ^ n)⁻¹) *
        (W h₂ * (W h₁)⁻¹ * (p ^ (h₁ : ℕ) * ((1 - p) ^ (h₁ : ℕ))⁻¹ *
          ((p ^ (h₂ : ℕ))⁻¹ * (1 - p) ^ (h₂ : ℕ)))) := by ring
    _ = _ := by rw [hfn, hqn, one_mul, one_mul]

/-- When $0 < p < 1$, `RelProbFun.binomial n p` agrees with `RelProbFun.ofPMF` of the `Fin (n + 1)`
probability mass function induced by `ProbabilityTheory.binomial n p`. -/
theorem binomial_eq_ofPMF_binomial (n : ℕ) (p : unitInterval) (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) :
    binomial n p =
      RelProbFun.ofPMF ((ProbabilityTheory.binomial n p).map (Fin.ofNat (n + 1))).toPMF := by
  let Q : PMF (Fin (n + 1)) := ((ProbabilityTheory.binomial n p).map (Fin.ofNat (n + 1))).toPMF
  let pnn : ℝ≥0 := ⟨p.1, p.2.1⟩
  have hp_coe : ENNReal.ofReal (p : ℝ) = (pnn : ℝ≥0∞) := ENNReal.ofReal_eq_coe_nnreal p.2.1
  have hsub : 1 - (p : ℝ) = ((1 - pnn : ℝ≥0) : ℝ) :=
    (NNReal.coe_sub (show pnn ≤ 1 from p.2.2)).symm
  have h1p_coe : ENNReal.ofReal (1 - (p : ℝ)) = ((1 - pnn : ℝ≥0) : ℝ≥0∞) := by
    rw [hsub, ENNReal.ofReal_coe_nnreal]
  have hpmf : ∀ h : Fin (n + 1), Q h =
      (((n.choose (h : ℕ) : ℝ≥0) * pnn ^ (h : ℕ) * (1 - pnn) ^ (n - (h : ℕ)) : ℝ≥0) : ℝ≥0∞) := by
    intro h
    rw [show Q h = ProbabilityTheory.binomial n p {(h : ℕ)} from
        map_ofNat_binomial_toPMF_apply n p h,
      ProbabilityTheory.binomial_singleton, show (n.choose (h : ℕ) : ℝ) * (p : ℝ) ^ (h : ℕ) *
        (1 - (p : ℝ)) ^ (n - (h : ℕ)) =
        ((n.choose (h : ℕ) : ℝ≥0) * pnn ^ (h : ℕ) * (1 - pnn) ^ (n - (h : ℕ)) : ℝ≥0) from by
      rw [hsub]; rfl, ENNReal.ofReal_coe_nnreal]
  have hpmf_ne : ∀ h : Fin (n + 1),
      ((n.choose (h : ℕ) : ℝ≥0) * pnn ^ (h : ℕ) * (1 - pnn) ^ (n - (h : ℕ)) : ℝ≥0) ≠ 0 :=
    fun h ↦ mul_ne_zero (mul_ne_zero
      (Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp h.isLt)).ne')
      (pow_ne_zero _ (show 0 < pnn from hp0).ne'))
      (pow_ne_zero _ (tsub_pos_of_lt (show pnn < 1 from hp1)).ne')
  ext h₁ h₂
  rw [RelProbFun.ofPMF_apply_eq_val_div Q
    (Or.inl (by rw [hpmf h₁, ENNReal.coe_ne_zero]; exact hpmf_ne h₁)), binomial_apply]
  have hp_div : 0 < (pnn / (1 - pnn) : ℝ≥0) := div_pos hp0 (tsub_pos_of_lt hp1)
  have hpow : (WildcardMagnitude.val (ENNReal.ofReal (p : ℝ) / ENNReal.ofReal (1 - (p : ℝ)))) ^
        ((h₁ : ℤ) - (h₂ : ℤ)) =
      .val ((((pnn / (1 - pnn) : ℝ≥0) ^ ((h₁ : ℤ) - (h₂ : ℤ)) : ℝ≥0) : ℝ≥0∞)) := by
    rw [hp_coe, h1p_coe, ← ENNReal.coe_div (tsub_pos_of_lt (show pnn < 1 from hp1)).ne',
      WildcardMagnitude.zpow_val (ENNReal.coe_pos.mpr hp_div) ENNReal.coe_lt_top,
      ENNReal.coe_zpow hp_div.ne']
  have hW1 : ((Nat.factorial h₁ * Nat.factorial (n - h₁) : ℕ) : ℝ≥0) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
  have hw_div : (WildcardMagnitude.val ((Nat.factorial h₂ * Nat.factorial (n - h₂) : ℕ) : ℝ≥0∞) /
      WildcardMagnitude.val ((Nat.factorial h₁ * Nat.factorial (n - h₁) : ℕ) : ℝ≥0∞)) =
      .val (((((Nat.factorial h₂ * Nat.factorial (n - h₂) : ℕ) : ℝ≥0) /
        ((Nat.factorial h₁ * Nat.factorial (n - h₁) : ℕ) : ℝ≥0) : ℝ≥0) : ℝ≥0∞)) := by
    rw [WildcardMagnitude.div_val, ite_eq_right_iff.mpr (fun hc ↦ absurd hc (by
        rintro (⟨_, h0⟩ | ⟨h0, _⟩)
        · exact (natCast_factorial_mul_pos n h₁).ne' h0
        · exact (natCast_factorial_mul_lt_top n h₂).ne h0)),
      ← ENNReal.coe_natCast, ← ENNReal.coe_natCast, ← ENNReal.coe_div hW1]
  rw [hw_div, hpow, WildcardMagnitude.val_mul_val_of_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top,
    hpmf h₁, hpmf h₂, ← ENNReal.coe_div (hpmf_ne h₂), ← ENNReal.coe_mul,
    binomial_ratio_nnreal n pnn hp0 hp1 h₁ h₂]

/-- When $0 < p < 1$, `RelProbFun.binomial` evaluates on distinct outcomes to the ratio of singleton
measures of `ProbabilityTheory.binomial n p`. -/
theorem binomial_apply_eq_measure_div (n : ℕ) (p : unitInterval) (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) {h₁ h₂ : Fin (n + 1)} (hne : h₁ ≠ h₂) :
    binomial n p h₁ h₂ =
      .val (ProbabilityTheory.binomial n p {(h₁ : ℕ)}) /
        .val (ProbabilityTheory.binomial n p {(h₂ : ℕ)}) := by
  rw [binomial_eq_ofPMF_binomial n p hp0 hp1, RelProbFun.ofPMF_apply_of_ne _ hne,
    map_ofNat_binomial_toPMF_apply, map_ofNat_binomial_toPMF_apply]

end Examples

end RelProbFun

end Papers.arxiv_2212_14555
