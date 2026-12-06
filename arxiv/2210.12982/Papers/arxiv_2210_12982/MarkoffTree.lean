module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Perling, "Unfocused notes on the
   Markoff equation and T-Singularities", arXiv:2210.12982, https://arxiv.org/abs/2210.12982.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Markoff.Coprime
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.List.Lex
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.Rat.Cast.Order
public import TauCeti.NumberTheory.Markoff.Tree

import Mathlib.Basic.Countable.Basic
import Mathlib.Logic.Encodable.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Oriented Markoff Tree, Stern-Brocot Bijection, and Fibonacci/Pell Branches

Formalization of Section 2, Section 3.2 (Stern-Brocot
bijection and Frobenius uniqueness equivalence), and Section 4 (path spaces) of
Markus Perling, *Unfocused notes on the Markoff equation and T-Singularities*
(`arXiv:2210.12982v1`).

## Main declarations & source correspondence

- Section 2: `TreeDir`, `InMarkoffTree`, `inMarkoffTree_xor_swap`,
  `RegularMarkoffTriple`, `markoffAt`, `pathOfTriple`, `markoffEquiv`,
  `existsUnique_markoffAt_perm`, `markoffAt_f_eq_five_iff`, `pell`, `markoffAt_replicate_L`,
  `markoffAt_replicate_R`.
- Section 3.2: `SBTriple`, `sbAt`, `sbAt_cons`, `sbEquiv`, `sbAt_map_flip`,
  `sbEquiv_map_flip`, `markoffUniquenessConjecture_iff_injective_g`.
- Section 4: `TreePath`, `countable_treePath`, `InfPath`,
  `InfPath.IsEventuallyConst`, `InfPath.instCountableEventuallyConst`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_12982

/-! ### 1. Binary tree paths and countability -/

/-- Direction of a step in the binary Markoff and Stern-Brocot trees. -/
inductive TreeDir | L | R deriving DecidableEq, Repr, Inhabited

namespace TreeDir
/-- Swap left and right directions. -/
@[expose] def flip : TreeDir → TreeDir | L => R | R => L
@[simp] theorem flip_L : flip L = R := rfl
@[simp] theorem flip_R : flip R = L := rfl
@[simp] theorem flip_flip (d : TreeDir) : flip (flip d) = d := by cases d <;> rfl
/-- Boolean encoding sending `L ↦ false` and `R ↦ true`. -/
@[expose] def toBool : TreeDir → Bool | L => false | R => true
/-- Inverse decoding from `Bool` to `TreeDir`. -/
@[expose] def ofBool : Bool → TreeDir | false => L | true => R
/-- Canonical equivalence between `TreeDir` and `Bool`. -/
@[expose] def equivBool : TreeDir ≃ Bool :=
  ⟨toBool, ofBool, fun d ↦ by cases d <;> rfl, fun b ↦ by cases b <;> rfl⟩
/-- `Encodable` instance on `TreeDir` transported from `Bool`. -/
instance instEncodable : Encodable TreeDir := Encodable.ofEquiv Bool equivBool
/-- Linear order on `TreeDir` with `L < R`. -/
instance instLinearOrder : LinearOrder TreeDir :=
  LinearOrder.lift' toBool equivBool.injective
@[simp] theorem lt_iff (a b : TreeDir) : a < b ↔ a = L ∧ b = R := by cases a <;> cases b <;> decide
/-- Strict inequality `L < R` in `TreeDir`. -/
theorem L_lt_R : (L : TreeDir) < R := by decide
end TreeDir
/-- Finite path in the binary tree from the root. -/
abbrev TreePath := List TreeDir
/-- The type of finite binary tree paths is countable. -/
theorem countable_treePath : Countable TreePath := inferInstance
/-- Infinite path in the binary tree from the root. -/
abbrev InfPath := ℕ → TreeDir

namespace InfPath
/-- Finite prefix of length `k` of an infinite path. -/
def prefixPath (p : InfPath) (k : ℕ) : TreePath := (List.range k).map p
/-- Defining equation for `InfPath.prefixPath`. -/
theorem prefixPath_def (p : InfPath) (k : ℕ) : p.prefixPath k = (List.range k).map p := by rfl
/-- Infinite path obtained by extending a finite path `p` with constant direction `d`. -/
def repeatTail (p : TreePath) (d : TreeDir) : InfPath := fun k ↦ p.getD k d
/-- An infinite path is eventually constant if it has the form `repeatTail q d`. -/
@[expose] def IsEventuallyConst (p : InfPath) : Prop :=
  ∃ (q : TreePath) (d : TreeDir), p = repeatTail q d
@[simp] theorem isEventuallyConst_iff (p : InfPath) :
    p.IsEventuallyConst ↔ ∃ (q : TreePath) (d : TreeDir), p = repeatTail q d := Iff.rfl
@[simp] theorem prefixPath_zero (p : InfPath) : p.prefixPath 0 = [] := by rfl
/-- Extending `prefixPath p k` by one step appends `[p k]`. -/
theorem prefixPath_succ (p : InfPath) (k : ℕ) :
    p.prefixPath (k + 1) = p.prefixPath k ++ [p k] := by simp [prefixPath, List.range_succ]
/-- On indices `k < p.length`, `repeatTail p d` agrees with `p[k]`. -/
theorem repeatTail_lt {p : TreePath} {d : TreeDir} {k : ℕ} (hk : k < p.length) :
    repeatTail p d k = p[k] := by simp [repeatTail, List.getD_eq_getElem?_getD, hk]
/-- On indices `p.length ≤ k`, `repeatTail p d` equals `d`. -/
theorem repeatTail_ge {p : TreePath} {d : TreeDir} {k : ℕ} (hk : p.length ≤ k) :
    repeatTail p d k = d := by simp [repeatTail, List.getD_eq_getElem?_getD, hk]
/-- Explicit map sending a nonempty finite path `X₁ ⋯ Xₙ` to `X₁ ⋯ Xₙ₋₁ X̄ₙ`. -/
def eventuallyConstOfNonempty (p : {p : TreePath // p ≠ []}) :
    {p : InfPath // p.IsEventuallyConst} :=
  ⟨repeatTail p.1.dropLast (p.1.getLast p.2), p.1.dropLast, p.1.getLast p.2, rfl⟩
/-- Underlying infinite path of `eventuallyConstOfNonempty p`. -/
@[simp] theorem eventuallyConstOfNonempty_coe (p : {p : TreePath // p ≠ []}) :
    (eventuallyConstOfNonempty p : InfPath) = repeatTail p.1.dropLast (p.1.getLast p.2) := by
  rfl
private lemma surjective_eventuallyConstOfNonempty :
    Function.Surjective eventuallyConstOfNonempty := fun ⟨_, q, d, h⟩ ↦
  ⟨⟨q ++ [d], List.append_ne_nil_of_right_ne_nil q (List.cons_ne_nil d [])⟩,
    Subtype.ext (by subst h; simp [eventuallyConstOfNonempty])⟩
/-- The subtype of eventually constant infinite paths is countable. -/
instance instCountableEventuallyConst : Countable {p : InfPath // p.IsEventuallyConst} :=
  surjective_eventuallyConstOfNonempty.countable
end InfPath
/-! ### 2. Unoriented Markoff triple inequalities and `InMarkoffTree` -/

private lemma mem_positiveMarkoffTriples_of_markoff {e g f : ℤ} (he : 0 < e) (hf : 0 < f)
    (heg : e < g) (heq : e ^ 2 + g ^ 2 + f ^ 2 = 3 * e * g * f) :
    (![e, g, f] : Fin 3 → ℤ) ∈ TauCeti.positiveMarkoffTriples := by
  refine TauCeti.mem_positiveMarkoffTriples.mpr ⟨TauCeti.mem_markoffSet.mpr (by simpa using heq),
    fun i ↦ ?_⟩
  fin_cases i <;> [exact he; exact he.trans heg; exact hf]
private lemma not_isSingular_of_markoff {e g f : ℤ} (hg2 : 2 < g) :
    ¬ TauCeti.IsSingularMarkoffTriple ![e, g, f] := fun hs ↦ by
  have h1 : (![e, g, f] : Fin 3 → ℤ) 1 ≤ 2 := (TauCeti.isSingularMarkoffTriple_iff.mp hs).2 1
  dsimp at h1; omega
private lemma e_ne_f_of_markoff {e g f : ℤ} (he : 0 < e) (hf : 0 < f) (heg : e < g) (hg2 : 2 < g)
    (heq : e ^ 2 + g ^ 2 + f ^ 2 = 3 * e * g * f) : e ≠ f := fun h ↦
  absurd ((TauCeti.injective_of_mem_positiveMarkoffTriples_of_not_isSingular
    (mem_positiveMarkoffTriples_of_markoff he hf heg heq) (not_isSingular_of_markoff hg2))
    (by simpa using h) : (0 : Fin 3) = 2) (by decide)
private lemma isCoprime_of_markoff {e g f : ℤ} (he : 0 < e) (hf : 0 < f) (heg : e < g)
    (heq : e ^ 2 + g ^ 2 + f ^ 2 = 3 * e * g * f) :
    IsCoprime e f ∧ IsCoprime e g ∧ IsCoprime g f := by
  have hm := mem_positiveMarkoffTriples_of_markoff he hf heg heq
  exact ⟨by simpa using
      TauCeti.isCoprime_of_mem_positiveMarkoffTriples hm (i := 0) (j := 2) (by decide),
    by simpa using TauCeti.isCoprime_of_mem_positiveMarkoffTriples hm (i := 0) (j := 1) (by decide),
    by simpa using TauCeti.isCoprime_of_mem_positiveMarkoffTriples hm (i := 1) (j := 2) (by decide)⟩
/-- Any positive Markoff triple `(e, g, f)` with `e, f < g` and `2 < g` satisfies `5 ≤ g`. -/
theorem five_le_g_of_markoff {e g f : ℤ} (he : 0 < e) (hf : 0 < f) (heg : e < g)
    (hfg : f < g) (hg2 : 2 < g) (heq : e ^ 2 + g ^ 2 + f ^ 2 = 3 * e * g * f) : 5 ≤ g := by
  by_contra hlt; push Not at hlt; have hg : g ≤ 4 := by omega
  interval_cases g <;> interval_cases e <;> interval_cases f <;> norm_num at heq
/-- Vieta product and bounds on `G = 3ef - g` for any unoriented regular Markoff triple. -/
theorem parentG_bounds_of_markoff {e g f : ℤ} (he : 0 < e) (hf : 0 < f) (heg : e < g)
    (hfg : f < g) (hg2 : 2 < g) (heq : e ^ 2 + g ^ 2 + f ^ 2 = 3 * e * g * f) :
    g * (3 * e * f - g) = e ^ 2 + f ^ 2 ∧ 0 < 3 * e * f - g ∧ 3 * e * f - g < max e f := by
  have hprod : g * (3 * e * f - g) = e ^ 2 + f ^ 2 := by linear_combination -heq
  have hpos : 0 < 3 * e * f - g := pos_of_mul_pos_right (by nlinarith [hprod]) (he.trans heg).le
  have haux : ∀ {a b : ℤ}, 0 < a → a ≤ b → b < g → a ^ 2 + g ^ 2 + b ^ 2 = 3 * a * g * b →
      3 * a * b - g < b := fun {a b} ha hab hbg hm ↦
    (TauCeti.three_mul_mul_sub_le_of_markoff (by linear_combination hm) ha hab hbg.le
      fun ⟨_, _, h⟩ ↦ by omega).lt_of_ne fun hEq ↦ by
      have ⟨_, _, _⟩ := (TauCeti.three_mul_mul_sub_eq_iff_of_markoff
        (by linear_combination hm) ha hab).mp hEq; omega
  refine ⟨hprod, hpos, ?_⟩
  rcases le_total e f with h | h
  · rw [max_eq_right h]; exact haux he h hfg heq
  · rw [max_eq_left h, show 3 * e * f = 3 * f * e by ring]
    exact haux hf h heg (by linear_combination heq)
/-- Sharp linear bound `5ef ≤ 2g` for any unoriented regular Markoff triple. -/
theorem five_mul_ef_le_two_g_of_markoff {e g f : ℤ} (he : 0 < e) (hf : 0 < f) (heg : e < g)
    (hfg : f < g) (hg2 : 2 < g) (heq : e ^ 2 + g ^ 2 + f ^ 2 = 3 * e * g * f) :
    5 * e * f ≤ 2 * g := by
  have hne := e_ne_f_of_markoff he hf heg hg2 heq
  obtain ⟨hprod, _, hGmax⟩ := parentG_bounds_of_markoff he hf heg hfg hg2 heq
  have hquad : 4 * (e ^ 2 + f ^ 2) - 5 * e ^ 2 * f ^ 2 ≤ 0 := by
    rcases eq_or_lt_of_le (show 1 ≤ e from he) with h1 | h1 <;>
      rcases eq_or_lt_of_le (show 1 ≤ f from hf) with h2 | h2
    · exact absurd (h1.symm.trans h2) hne
    · rw [← h1]; nlinarith
    · rw [← h2]; nlinarith
    · nlinarith [show 4 ≤ e ^ 2 by nlinarith, show 4 ≤ f ^ 2 by nlinarith]
  have hp : (2 * g - 5 * e * f) * (2 * (3 * e * f - g) - 5 * e * f) ≤ 0 := by
    linear_combination hquad + 4 * hprod
  nlinarith [hGmax.trans (max_lt heg hfg)]

/-- Inductive membership in the oriented binary Markoff tree rooted at `(1, 5, 2)`. -/
inductive InMarkoffTree : ℤ → ℤ → ℤ → Prop
  | root : InMarkoffTree 1 5 2
  | left {e g f : ℤ} : InMarkoffTree e g f → InMarkoffTree e (3 * e * g - f) g
  | right {e g f : ℤ} : InMarkoffTree e g f → InMarkoffTree g (3 * g * f - e) f
/-- Every triple in `InMarkoffTree` satisfies positivity, maximality of `g`, and Markoff's law. -/
theorem InMarkoffTree.bounds {e g f : ℤ} (h : InMarkoffTree e g f) :
    0 < e ∧ 0 < f ∧ e < g ∧ f < g ∧ 2 < g ∧ e ^ 2 + g ^ 2 + f ^ 2 = 3 * e * g * f := by
  induction h with
  | root => decide
  | left _ ih => rcases ih with ⟨he, _, heg, _, _, heq⟩
                 exact ⟨he, he.trans heg, by nlinarith, by nlinarith, by nlinarith,
                   by linear_combination heq⟩
  | right _ ih => rcases ih with ⟨he, hf, heg, _, _, heq⟩
                  exact ⟨he.trans heg, hf, by nlinarith, by nlinarith, by nlinarith,
                    by linear_combination heq⟩
private lemma InMarkoffTree.invert {e g f : ℤ} (h : InMarkoffTree e g f) :
    (e = 1 ∧ g = 5 ∧ f = 2) ∨ (5 < g ∧ e < f ∧ InMarkoffTree e f (3 * e * f - g)) ∨
    (5 < g ∧ f < e ∧ InMarkoffTree (3 * e * f - g) e f) := by
  cases h with
  | root => exact Or.inl ⟨rfl, rfl, rfl⟩
  | left h' =>
    rename_i f₀; obtain ⟨he, hf, heg, hfg, hg2, heq⟩ := h'.bounds
    have := five_le_g_of_markoff he hf heg hfg hg2 heq
    exact Or.inr (Or.inl ⟨by nlinarith, heg,
      (show 3 * e * f - (3 * e * f - f₀) = f₀ by ring).symm ▸ h'⟩)
  | right h' =>
    rename_i e₀; obtain ⟨he, hf, heg, hfg, hg2, heq⟩ := h'.bounds
    have := five_le_g_of_markoff he hf heg hfg hg2 heq
    exact Or.inr (Or.inr ⟨by nlinarith, hfg,
      (show 3 * e * f - (3 * e * f - e₀) = e₀ by ring).symm ▸ h'⟩)
private lemma not_inMarkoffTree_and_swap {e g f : ℤ} (h1 : InMarkoffTree e g f)
    (h2 : InMarkoffTree f g e) : False := by
  induction hn : g.toNat using Nat.strong_induction_on generalizing e g f with
  | _ n ih =>
    obtain ⟨he, _, heg, hfg, _, _⟩ := h1.bounds
    rcases h1.invert with ⟨rfl, rfl, rfl⟩ | ⟨_, _, hp1⟩ | ⟨_, _, hp1⟩
    · rcases h2.invert with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> omega
    · rcases h2.invert with ⟨_, rfl, _⟩ | ⟨_, _, _⟩ | ⟨_, _, hp2⟩ <;>
        [omega; (have := hp1.bounds.2.2.1; omega); skip]
      rw [show 3 * f * e - g = 3 * e * f - g by ring] at hp2
      exact ih f.toNat (hn ▸ (Int.toNat_lt_toNat (he.trans heg)).mpr hfg) hp1 hp2 rfl
    · rcases h2.invert with ⟨_, rfl, _⟩ | ⟨_, _, hp2⟩ | ⟨_, _, _⟩ <;>
        [omega; skip; (have := hp1.bounds.2.2.2.1; omega)]
      rw [show 3 * f * e - g = 3 * e * f - g by ring] at hp2
      exact ih e.toNat (hn ▸ (Int.toNat_lt_toNat (he.trans heg)).mpr heg) hp2 hp1 rfl
/-- Every unoriented regular Markoff triple `(e, g, f)` lies in `InMarkoffTree` up to swap. -/
theorem inMarkoffTree_or_swap {e g f : ℤ} (he : 0 < e) (hf : 0 < f) (heg : e < g)
    (hfg : f < g) (hg2 : 2 < g) (heq : e ^ 2 + g ^ 2 + f ^ 2 = 3 * e * g * f) :
    InMarkoffTree e g f ∨ InMarkoffTree f g e := by
  induction hn : g.toNat using Nat.strong_induction_on generalizing e g f with
  | _ n ih =>
    by_cases hg5 : g = 5
    · subst hg5; interval_cases e <;> interval_cases f <;> norm_num at heq
      · exact Or.inl .root
      · exact Or.inr .root
    · have hg_gt5 := lt_of_le_of_ne (five_le_g_of_markoff he hf heg hfg hg2 heq) (Ne.symm hg5)
      have hne := e_ne_f_of_markoff he hf heg hg2 heq
      obtain ⟨_, hGpos, hGmax⟩ := parentG_bounds_of_markoff he hf heg hfg hg2 heq
      let a := min e f; let b := max e f; let G := 3 * e * f - g
      have ha_lt_b : a < b := by cases le_total e f <;> simp [a, b, *] <;> omega
      have hb_gt2 : 2 < b := by
        by_contra hle; push Not at hle
        have : e ≤ 2 := (le_max_left e f).trans hle; have : f ≤ 2 := (le_max_right e f).trans hle
        interval_cases e <;> interval_cases f <;> first | exact absurd rfl hne | nlinarith
      have h_eq' : a ^ 2 + b ^ 2 + G ^ 2 = 3 * a * b * G := by
        rcases le_total e f with h | h <;> simp only [a, b, G, min_eq_left, min_eq_right,
          max_eq_left, max_eq_right, h] <;> linear_combination heq
      have hstep : 3 * a * b - G = g := by dsimp [a, b, G]; rw [mul_assoc, min_mul_max]; ring
      have hlt : b.toNat < n := hn ▸ (Int.toNat_lt_toNat (he.trans heg)).mpr (max_lt heg hfg)
      rcases ih b.toNat hlt (lt_min he hf) hGpos ha_lt_b hGmax hb_gt2 h_eq' rfl with hL | hR
      · have hc : InMarkoffTree a g b := hstep ▸ hL.left
        rcases le_total e f with h | h <;> [left; right] <;>
          simpa [a, b, min_eq_left, min_eq_right, max_eq_left, max_eq_right, h] using hc
      · have hstep' : 3 * b * a - G = g := by linear_combination hstep
        have hc : InMarkoffTree b g a := hstep' ▸ hR.right
        rcases le_total e f with h | h <;> [right; left] <;>
          simpa [a, b, min_eq_left, min_eq_right, max_eq_left, max_eq_right, h] using hc
/-- Exclusive orientation dichotomy: for any unoriented regular Markoff triple `(e, g, f)`,
exactly one of `(e, g, f)` and `(f, g, e)` lies in `InMarkoffTree`. -/
theorem inMarkoffTree_xor_swap {e g f : ℤ} (he : 0 < e) (hf : 0 < f) (heg : e < g)
    (hfg : f < g) (hg2 : 2 < g) (heq : e ^ 2 + g ^ 2 + f ^ 2 = 3 * e * g * f) :
    (InMarkoffTree e g f ∧ ¬ InMarkoffTree f g e) ∨
    (InMarkoffTree f g e ∧ ¬ InMarkoffTree e g f) := by
  rcases inMarkoffTree_or_swap he hf heg hfg hg2 heq with h | h
  · exact Or.inl ⟨h, not_inMarkoffTree_and_swap h⟩
  · exact Or.inr ⟨h, fun h' ↦ not_inMarkoffTree_and_swap h' h⟩
private lemma InMarkoffTree.outer_bounds {e g f : ℤ} (h : InMarkoffTree e g f) :
    (e = 1 ∨ 5 ≤ e) ∧ (f = 2 ∨ 5 ≤ f) := by
  induction h with
  | root => decide
  | left h' ih => obtain ⟨he, hf, heg, hfg, hg2, heq⟩ := h'.bounds
                  exact ⟨ih.1, Or.inr (five_le_g_of_markoff he hf heg hfg hg2 heq)⟩
  | right h' ih => obtain ⟨he, hf, heg, hfg, hg2, heq⟩ := h'.bounds
                   exact ⟨Or.inr (five_le_g_of_markoff he hf heg hfg hg2 heq), ih.2⟩

/-! ### 3. Oriented `RegularMarkoffTriple` and bijection with `TreePath` -/

/-- A regular Markoff triple `(e, g, f)` in the canonical tree orientation rooted at `(1, 5, 2)`. -/
@[ext]
structure RegularMarkoffTriple where
  /-- Left outer coordinate. -/
  e : ℤ
  /-- Largest middle coordinate. -/
  g : ℤ
  /-- Right outer coordinate. -/
  f : ℤ
  /-- Positivity of `e`. -/
  e_pos : 0 < e
  /-- Positivity of `f`. -/
  f_pos : 0 < f
  /-- `e < g`. -/
  e_lt_g : e < g
  /-- `f < g`. -/
  f_lt_g : f < g
  /-- `2 < g`. -/
  two_lt_g : 2 < g
  /-- Markoff equation `e² + g² + f² = 3egf`. -/
  markoff_eq : e ^ 2 + g ^ 2 + f ^ 2 = 3 * e * g * f
  /-- Canonical orientation in the binary Markoff tree rooted at `(1, 5, 2)`. -/
  in_tree : InMarkoffTree e g f

namespace RegularMarkoffTriple
/-- Construct a `RegularMarkoffTriple` directly from an `InMarkoffTree` proof. -/
@[expose] def ofInMarkoffTree {e g f : ℤ} (h : InMarkoffTree e g f) : RegularMarkoffTriple :=
  ⟨e, g, f, h.bounds.1, h.bounds.2.1, h.bounds.2.2.1, h.bounds.2.2.2.1,
    h.bounds.2.2.2.2.1, h.bounds.2.2.2.2.2, h⟩
@[simp] theorem ofInMarkoffTree_e {e g f : ℤ} (h : InMarkoffTree e g f) :
    (ofInMarkoffTree h).e = e := rfl
@[simp] theorem ofInMarkoffTree_g {e g f : ℤ} (h : InMarkoffTree e g f) :
    (ofInMarkoffTree h).g = g := rfl
@[simp] theorem ofInMarkoffTree_f {e g f : ℤ} (h : InMarkoffTree e g f) :
    (ofInMarkoffTree h).f = f := rfl
/-- View a `RegularMarkoffTriple` as an ordered triple `Fin 3 → ℤ` via `![e, g, f]`. -/
def toFin3 (T : RegularMarkoffTriple) : Fin 3 → ℤ := ![T.e, T.g, T.f]
section
variable (T : RegularMarkoffTriple)
@[simp] theorem toFin3_zero : T.toFin3 0 = T.e := by rfl
@[simp] theorem toFin3_one : T.toFin3 1 = T.g := by rfl
@[simp] theorem toFin3_two : T.toFin3 2 = T.f := by rfl
/-- Positivity `0 < g` of the middle coordinate. -/
theorem g_pos : 0 < T.g := T.e_pos.trans T.e_lt_g
/-- `T.toFin3` belongs to `TauCeti.positiveMarkoffTriples`. -/
theorem mem_positiveMarkoffTriples : T.toFin3 ∈ TauCeti.positiveMarkoffTriples :=
  mem_positiveMarkoffTriples_of_markoff T.e_pos T.f_pos T.e_lt_g T.markoff_eq
/-- `T.toFin3` is not a singular Markoff triple `(1, 1, 1)` or `(1, 1, 2)`. -/
theorem not_isSingularMarkoffTriple : ¬ TauCeti.IsSingularMarkoffTriple T.toFin3 :=
  not_isSingular_of_markoff T.two_lt_g
/-- Every regular Markoff triple satisfies `5 ≤ g`. -/
theorem five_le_g : 5 ≤ T.g :=
  five_le_g_of_markoff T.e_pos T.f_pos T.e_lt_g T.f_lt_g T.two_lt_g T.markoff_eq
/-- Left outer coordinate `e` satisfies `e = 1` or `5 ≤ e`. -/
theorem e_eq_one_or_five_le : T.e = 1 ∨ 5 ≤ T.e := T.in_tree.outer_bounds.1
/-- Right outer coordinate `f` satisfies `f = 2` or `5 ≤ f`. -/
theorem f_eq_two_or_five_le : T.f = 2 ∨ 5 ≤ T.f := T.in_tree.outer_bounds.2
/-- Every `RegularMarkoffTriple` in the tree satisfies `2 ≤ f`. -/
theorem two_le_f : 2 ≤ T.f := by rcases T.f_eq_two_or_five_le with h | h <;> omega
/-- Every `RegularMarkoffTriple` in the tree satisfies `1 < f`. -/
theorem one_lt_f : 1 < T.f := by have := T.two_le_f; omega
/-- Swapping `e` and `f` exits `InMarkoffTree`. -/
theorem not_inMarkoffTree_swap : ¬ InMarkoffTree T.f T.g T.e := not_inMarkoffTree_and_swap T.in_tree
/-- Outer coordinates `e` and `f` are distinct. -/
theorem e_ne_f : T.e ≠ T.f := e_ne_f_of_markoff T.e_pos T.f_pos T.e_lt_g T.two_lt_g T.markoff_eq
/-- Coprimality of `e` and `f`. -/
theorem isCoprime_ef : IsCoprime T.e T.f :=
  (isCoprime_of_markoff T.e_pos T.f_pos T.e_lt_g T.markoff_eq).1
/-- Coprimality of `e` and `g`. -/
theorem isCoprime_eg : IsCoprime T.e T.g :=
  (isCoprime_of_markoff T.e_pos T.f_pos T.e_lt_g T.markoff_eq).2.1
/-- Coprimality of `g` and `f`. -/
theorem isCoprime_gf : IsCoprime T.g T.f :=
  (isCoprime_of_markoff T.e_pos T.f_pos T.e_lt_g T.markoff_eq).2.2
/-- `3` does not divide `e`. -/
theorem not_three_dvd_e : ¬ (3 : ℤ) ∣ T.e :=
  TauCeti.not_three_dvd_of_mem_positiveMarkoffTriples T.mem_positiveMarkoffTriples 0
/-- `3` does not divide `g`. -/
theorem not_three_dvd_g : ¬ (3 : ℤ) ∣ T.g :=
  TauCeti.not_three_dvd_of_mem_positiveMarkoffTriples T.mem_positiveMarkoffTriples 1
/-- `3` does not divide `f`. -/
theorem not_three_dvd_f : ¬ (3 : ℤ) ∣ T.f :=
  TauCeti.not_three_dvd_of_mem_positiveMarkoffTriples T.mem_positiveMarkoffTriples 2
/-- The opposite root `G = 3ef - g` obtained by mutating `g`. -/
def parentG : ℤ := 3 * T.e * T.f - T.g
theorem parentG_def : T.parentG = 3 * T.e * T.f - T.g := by rfl
/-- Vieta product identity `g * (3ef - g) = e² + f²`. -/
theorem g_mul_parentG : T.g * T.parentG = T.e ^ 2 + T.f ^ 2 :=
  (parentG_bounds_of_markoff T.e_pos T.f_pos T.e_lt_g T.f_lt_g T.two_lt_g T.markoff_eq).1
/-- Positivity `0 < 3ef - g` of the parent root. -/
theorem parentG_pos : 0 < T.parentG :=
  (parentG_bounds_of_markoff T.e_pos T.f_pos T.e_lt_g T.f_lt_g T.two_lt_g T.markoff_eq).2.1
/-- Descent inequality `3ef - g < max e f`. -/
theorem parentG_lt_max : T.parentG < max T.e T.f :=
  (parentG_bounds_of_markoff T.e_pos T.f_pos T.e_lt_g T.f_lt_g T.two_lt_g T.markoff_eq).2.2
/-- Strict inequality `3ef - g < g`. -/
theorem parentG_lt_g : T.parentG < T.g := T.parentG_lt_max.trans (max_lt T.e_lt_g T.f_lt_g)
/-- Sharp linear bound `5ef ≤ 2g`. -/
theorem five_mul_ef_le_two_g : 5 * T.e * T.f ≤ 2 * T.g :=
  five_mul_ef_le_two_g_of_markoff T.e_pos T.f_pos T.e_lt_g T.f_lt_g T.two_lt_g T.markoff_eq
end
/-- Root triple `(1, 5, 2)` of the regular Markoff tree. -/
@[expose] def rootTriple : RegularMarkoffTriple := ofInMarkoffTree .root
/-- Left mutation `(e, g, f) ↦ (e, 3eg - f, g)`. -/
@[expose] def leftMut (T : RegularMarkoffTriple) : RegularMarkoffTriple :=
  ofInMarkoffTree T.in_tree.left
/-- Right mutation `(e, g, f) ↦ (g, 3gf - e, f)`. -/
@[expose] def rightMut (T : RegularMarkoffTriple) : RegularMarkoffTriple :=
  ofInMarkoffTree T.in_tree.right
/-- Step along a `TreeDir` in the Markoff tree. -/
@[expose] def stepMut (T : RegularMarkoffTriple) : TreeDir → RegularMarkoffTriple
  | .L => T.leftMut | .R => T.rightMut
@[simp] theorem stepMut_L (T : RegularMarkoffTriple) : T.stepMut .L = T.leftMut := rfl
@[simp] theorem stepMut_R (T : RegularMarkoffTriple) : T.stepMut .R = T.rightMut := rfl
@[simp] theorem rootTriple_e : rootTriple.e = 1 := rfl
@[simp] theorem rootTriple_g : rootTriple.g = 5 := rfl
@[simp] theorem rootTriple_f : rootTriple.f = 2 := rfl
@[simp] theorem leftMut_e (T : RegularMarkoffTriple) : T.leftMut.e = T.e := rfl
@[simp] theorem leftMut_g (T : RegularMarkoffTriple) : T.leftMut.g = 3 * T.e * T.g - T.f := rfl
@[simp] theorem leftMut_f (T : RegularMarkoffTriple) : T.leftMut.f = T.g := rfl
@[simp] theorem rightMut_e (T : RegularMarkoffTriple) : T.rightMut.e = T.g := rfl
@[simp] theorem rightMut_g (T : RegularMarkoffTriple) : T.rightMut.g = 3 * T.g * T.f - T.e := rfl
@[simp] theorem rightMut_f (T : RegularMarkoffTriple) : T.rightMut.f = T.f := rfl
end RegularMarkoffTriple

/-- Top-level alias of `RegularMarkoffTriple.not_inMarkoffTree_swap`. -/
theorem not_inMarkoffTree_swap (T : RegularMarkoffTriple) : ¬ InMarkoffTree T.f T.g T.e :=
  T.not_inMarkoffTree_swap
/-- Regular Markoff triple at path `p : TreePath` in the binary Markoff tree. -/
@[expose] def markoffAt (p : TreePath) : RegularMarkoffTriple :=
  p.foldl RegularMarkoffTriple.stepMut RegularMarkoffTriple.rootTriple
@[simp] theorem markoffAt_nil : markoffAt [] = RegularMarkoffTriple.rootTriple := rfl
private lemma markoffAt_append (p q : TreePath) :
    markoffAt (p ++ q) = q.foldl RegularMarkoffTriple.stepMut (markoffAt p) := by
  simp [markoffAt, List.foldl_append]
@[simp] theorem markoffAt_snoc_L (p : TreePath) :
    markoffAt (p ++ [.L]) = (markoffAt p).leftMut := by simp [markoffAt_append]
@[simp] theorem markoffAt_snoc_R (p : TreePath) :
    markoffAt (p ++ [.R]) = (markoffAt p).rightMut := by simp [markoffAt_append]
/-- Left children satisfy `e < f`. -/
theorem markoffAt_snoc_L_e_lt_f (p : TreePath) :
    (markoffAt (p ++ [.L])).e < (markoffAt (p ++ [.L])).f := by simpa using (markoffAt p).e_lt_g
/-- Right children satisfy `f < e`. -/
theorem markoffAt_snoc_R_f_lt_e (p : TreePath) :
    (markoffAt (p ++ [.R])).f < (markoffAt (p ++ [.R])).e := by simpa using (markoffAt p).f_lt_g

private lemma InMarkoffTree.exists_markoffAt {e g f : ℤ} (h : InMarkoffTree e g f) :
    ∃ p : TreePath, markoffAt p = RegularMarkoffTriple.ofInMarkoffTree h := by
  induction h with
  | root => exact ⟨[], rfl⟩
  | left _ ih => obtain ⟨p, hp⟩ := ih; exact ⟨p ++ [.L], by rw [markoffAt_snoc_L, hp]; rfl⟩
  | right _ ih => obtain ⟨p, hp⟩ := ih; exact ⟨p ++ [.R], by rw [markoffAt_snoc_R, hp]; rfl⟩
/-- Every `RegularMarkoffTriple` lies in the range of `markoffAt`. -/
theorem RegularMarkoffTriple.mem_range_markoffAt (T : RegularMarkoffTriple) :
    T ∈ Set.range markoffAt := by
  obtain ⟨p, hp⟩ := T.in_tree.exists_markoffAt; exact ⟨p, hp.trans (by ext <;> rfl)⟩
/-- Coordinate-level path recovery ascending by Vieta descent to `(1, 5, 2)`. -/
def pathOfCoords (e g f : ℤ) : TreePath :=
  if g ≤ 5 ∨ e ≤ 0 ∨ f ≤ 0 ∨ g ≤ e ∨ g ≤ f then []
  else if e < f then pathOfCoords e f (3 * e * f - g) ++ [.L]
  else pathOfCoords (3 * e * f - g) e f ++ [.R]
termination_by g.toNat
decreasing_by all_goals (apply (Int.toNat_lt_toNat (by omega)).mpr; omega)
/-- Recover the unique `TreePath` of a `RegularMarkoffTriple` by ascending to `(1, 5, 2)`. -/
def pathOfTriple (T : RegularMarkoffTriple) : TreePath := pathOfCoords T.e T.g T.f
private lemma pathOfTriple_leftMut (T : RegularMarkoffTriple) :
    pathOfTriple T.leftMut = pathOfTriple T ++ [.L] := by
  have := T.five_le_g; have := T.e_pos; have := T.f_pos; have := T.e_lt_g; have := T.f_lt_g
  have h1 : 5 < 3 * T.e * T.g - T.f ∧ T.e < 3 * T.e * T.g - T.f ∧ T.g < 3 * T.e * T.g - T.f :=
    ⟨by nlinarith, by nlinarith, by nlinarith⟩
  change pathOfCoords T.e (3 * T.e * T.g - T.f) T.g = pathOfCoords T.e T.g T.f ++ [.L]
  conv_lhs => rw [pathOfCoords]
  split_ifs <;> [omega; rw [show 3 * T.e * T.g - (3 * T.e * T.g - T.f) = T.f by ring]]
private lemma pathOfTriple_rightMut (T : RegularMarkoffTriple) :
    pathOfTriple T.rightMut = pathOfTriple T ++ [.R] := by
  have := T.five_le_g; have := T.e_pos; have := T.f_pos; have := T.e_lt_g; have := T.f_lt_g
  have h1 : 5 < 3 * T.g * T.f - T.e ∧ T.g < 3 * T.g * T.f - T.e ∧ T.f < 3 * T.g * T.f - T.e :=
    ⟨by nlinarith, by nlinarith, by nlinarith⟩
  change pathOfCoords T.g (3 * T.g * T.f - T.e) T.f = pathOfCoords T.e T.g T.f ++ [.R]
  conv_lhs => rw [pathOfCoords]
  split_ifs <;> [omega; omega; rw [show 3 * T.g * T.f - (3 * T.g * T.f - T.e) = T.e by ring]]
@[simp] theorem pathOfTriple_markoffAt (p : TreePath) : pathOfTriple (markoffAt p) = p := by
  induction p using List.reverseRecOn with
  | nil => simp [pathOfTriple, pathOfCoords]
  | append_singleton p d ih => cases d <;> simp [pathOfTriple_leftMut, pathOfTriple_rightMut, ih]
@[simp] theorem markoffAt_pathOfTriple (T : RegularMarkoffTriple) :
    markoffAt (pathOfTriple T) = T := by
  obtain ⟨p, rfl⟩ := T.mem_range_markoffAt; rw [pathOfTriple_markoffAt]
/-- Canonical equivalence between finite binary paths `TreePath` and `RegularMarkoffTriple`. -/
def markoffEquiv : TreePath ≃ RegularMarkoffTriple :=
  ⟨markoffAt, pathOfTriple, pathOfTriple_markoffAt, markoffAt_pathOfTriple⟩
@[simp] theorem markoffEquiv_apply (p : TreePath) : markoffEquiv p = markoffAt p := by rfl
@[simp] theorem markoffEquiv_symm_apply (T : RegularMarkoffTriple) :
    markoffEquiv.symm T = pathOfTriple T := by rfl
/-- `markoffAt` is bijective onto `RegularMarkoffTriple`. -/
theorem markoffAt_bijective : Function.Bijective markoffAt := markoffEquiv.bijective
/-- `RegularMarkoffTriple` is countable. -/
instance instCountableRegularMarkoffTriple : Countable RegularMarkoffTriple :=
  markoffEquiv.symm.injective.countable

/-- `markoffAt` surjects onto all unordered non-singular positive Markoff triples. -/
theorem markoffAt_surjective {x : Fin 3 → ℤ} (hx : x ∈ TauCeti.positiveMarkoffTriples)
    (hns : ¬ TauCeti.IsSingularMarkoffTriple x) :
    ∃ p : TreePath, ∃ σ : Equiv.Perm (Fin 3), (markoffAt p).toFin3 ∘ σ = x := by
  obtain ⟨k, ⟨hkmax, hgt2⟩, -⟩ := TauCeti.existsUnique_max_gt_two_of_not_isSingular hx hns
  have hpos := (TauCeti.mem_positiveMarkoffTriples.mp hx).2
  have hinj := TauCeti.injective_of_mem_positiveMarkoffTriples_of_not_isSingular hx hns
  have hset := TauCeti.mem_markoffSet.mp (TauCeti.mem_positiveMarkoffTriples.mp hx).1
  let i : Fin 3 := k + 1; let j : Fin 3 := k + 2
  have hik : i ≠ k := by fin_cases k <;> decide
  have hjk : j ≠ k := by fin_cases k <;> decide
  have heq : x i ^ 2 + x k ^ 2 + x j ^ 2 = 3 * x i * x k * x j := by
    fin_cases k <;> simp [i, j] <;> linear_combination hset
  rcases inMarkoffTree_or_swap (hpos i) (hpos j) ((hkmax i).lt_of_ne fun h ↦ hik (hinj h))
      ((hkmax j).lt_of_ne fun h ↦ hjk (hinj h)) hgt2 heq with ht | ht <;>
    obtain ⟨p, hp⟩ := ht.exists_markoffAt
  · refine ⟨p, ⟨fun m ↦ if m = k then 1 else if m = i then 0 else 2, ![i, k, j],
      fun m ↦ by fin_cases k <;> fin_cases m <;> rfl,
      fun m ↦ by fin_cases k <;> fin_cases m <;> rfl⟩, funext fun m ↦ ?_⟩
    fin_cases k <;> fin_cases m <;> simp [i, j, RegularMarkoffTriple.toFin3, hp]
  · refine ⟨p, ⟨fun m ↦ if m = k then 1 else if m = j then 0 else 2, ![j, k, i],
      fun m ↦ by fin_cases k <;> fin_cases m <;> rfl,
      fun m ↦ by fin_cases k <;> fin_cases m <;> rfl⟩, funext fun m ↦ ?_⟩
    fin_cases k <;> fin_cases m <;> simp [i, j, RegularMarkoffTriple.toFin3, hp]
/-- Every non-singular positive Markoff triple is represented by a unique `TreePath` up to `S₃`. -/
theorem existsUnique_markoffAt_perm {x : Fin 3 → ℤ} (hx : x ∈ TauCeti.positiveMarkoffTriples)
    (hns : ¬ TauCeti.IsSingularMarkoffTriple x) :
    ∃! p : TreePath, ∃ σ : Equiv.Perm (Fin 3), (markoffAt p).toFin3 ∘ σ = x := by
  obtain ⟨p, hσ⟩ := markoffAt_surjective hx hns; refine ⟨p, hσ, fun q ⟨τ, hq⟩ ↦ ?_⟩
  obtain ⟨σ, hp⟩ := hσ; let ρ : Equiv.Perm (Fin 3) := σ.symm.trans τ
  have hρ : ∀ m : Fin 3, (markoffAt q).toFin3 (ρ m) = (markoffAt p).toFin3 m := fun m ↦ by
    simpa [ρ, Function.comp_apply] using congrFun (hq.trans hp.symm) (σ.symm m)
  have hmax : ∀ T : RegularMarkoffTriple, ∀ m : Fin 3, T.toFin3 m ≤ T.g := fun T m ↦ by
    fin_cases m <;> simp [T.e_lt_g.le, T.f_lt_g.le]
  have hgeq : (markoffAt q).g = (markoffAt p).g := le_antisymm
    (by have h1 := hρ (ρ.symm 1); simp only [Equiv.apply_symm_apply,
        RegularMarkoffTriple.toFin3_one] at h1; linarith [hmax (markoffAt p) (ρ.symm 1)])
    (by have h1 := hρ 1; rw [RegularMarkoffTriple.toFin3_one] at h1
        linarith [hmax (markoffAt q) (ρ 1)])
  have hρ1 : ρ 1 = 1 := by
    have h1 := hρ 1; rw [RegularMarkoffTriple.toFin3_one, ← hgeq] at h1
    have := (markoffAt q).e_lt_g; have := (markoffAt q).f_lt_g
    rcases (by decide : ∀ m : Fin 3, m = 0 ∨ m = 1 ∨ m = 2) (ρ 1) with h | h | h <;>
      [((rw [h, RegularMarkoffTriple.toFin3_zero] at h1); omega); exact h;
        ((rw [h, RegularMarkoffTriple.toFin3_two] at h1); omega)]
  have h0_ne1 : ρ 0 ≠ 1 := fun h ↦ absurd (ρ.injective (h.trans hρ1.symm)) (by decide)
  have h2_ne1 : ρ 2 ≠ 1 := fun h ↦ absurd (ρ.injective (h.trans hρ1.symm)) (by decide)
  have h02 : ρ 0 ≠ ρ 2 := fun h ↦ absurd (ρ.injective h) (by decide)
  rcases (by decide : ∀ a b : Fin 3, a ≠ 1 → b ≠ 1 → a ≠ b → (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0))
      (ρ 0) (ρ 2) h0_ne1 h2_ne1 h02 with ⟨h0, h2⟩ | ⟨h0, h2⟩
  · exact markoffEquiv.injective
      (RegularMarkoffTriple.ext (by simpa [h0] using hρ 0) hgeq (by simpa [h2] using hρ 2))
  · exfalso; have hin := (markoffAt q).in_tree
    rw [show (markoffAt q).e = (markoffAt p).f by simpa [h2] using hρ 2, hgeq,
        show (markoffAt q).f = (markoffAt p).e by simpa [h0] using hρ 0] at hin
    exact (markoffAt p).not_inMarkoffTree_swap hin
/-- Frobenius's Markoff uniqueness conjecture holds iff `T ↦ T.g` is injective on
`RegularMarkoffTriple`. -/
theorem markoffUniquenessConjecture_iff_injective_g :
    TauCeti.MarkoffUniquenessConjecture ↔
      Function.Injective (fun T : RegularMarkoffTriple ↦ T.g) := by
  constructor
  · intro hconj T₁ T₂ hg; dsimp only at hg
    have hmax : ∀ T : RegularMarkoffTriple, ∀ i, T.toFin3 i ≤ T.toFin3 1 := fun T i ↦ by
      fin_cases i <;> simp [T.e_lt_g.le, T.f_lt_g.le]
    rcases hconj T₁.g T₁.mem_positiveMarkoffTriples T₂.mem_positiveMarkoffTriples
        (hmax T₁) (hmax T₂) rfl hg.symm with ⟨he, hf⟩ | ⟨he, hf⟩
    · exact RegularMarkoffTriple.ext he hg hf
    · exfalso; have hin := T₂.in_tree
      simp only [RegularMarkoffTriple.toFin3_zero, RegularMarkoffTriple.toFin3_two] at he hf
      rw [← hf, ← hg, ← he] at hin; exact T₁.not_inMarkoffTree_swap hin
  · intro hinj; rw [TauCeti.markoffUniquenessConjecture_iff]; intro q
    rcases (by omega : q ≤ 0 ∨ q = 1 ∨ q = 2 ∨ 2 < q) with hq | rfl | rfl | hq
    · exact TauCeti.markoffUniquenessAt_of_not_isMarkoffNumber
        (TauCeti.not_isMarkoffNumber_of_nonpos hq)
    · exact TauCeti.markoffUniquenessAt_one
    · exact TauCeti.markoffUniquenessAt_two
    · rw [TauCeti.markoffUniquenessAt_iff_ordered]
      intro a₁ b₁ a₂ b₂ ha₁ hab₁ hbq₁ ha₂ hab₂ hbq₂ heq₁ heq₂
      have mkT : ∀ {a b : ℤ}, 0 < a → a ≤ b → b ≤ q → a ^ 2 + b ^ 2 + q ^ 2 = 3 * a * b * q →
          ∃ T : RegularMarkoffTriple, T.g = q ∧ min T.e T.f = a ∧ max T.e T.f = b :=
        fun {a b} ha hab hbq heq ↦ by
          have hbq' : b < q := hbq.lt_of_ne fun h ↦ by subst h; nlinarith [sq_nonneg (b - a)]
          have hab' : a < b := hab.lt_of_ne (e_ne_f_of_markoff ha (ha.trans_le hab)
            (hab.trans_lt hbq') hq (by linear_combination heq))
          rcases inMarkoffTree_or_swap ha (ha.trans hab') (hab'.trans hbq') hbq' hq
              (by linear_combination heq) with ht | ht
          · exact ⟨RegularMarkoffTriple.ofInMarkoffTree ht, rfl, min_eq_left hab, max_eq_right hab⟩
          · exact ⟨RegularMarkoffTriple.ofInMarkoffTree ht, rfl, min_eq_right hab, max_eq_left hab⟩
      obtain ⟨T₁, hg₁, hmin₁, hmax₁⟩ := mkT ha₁ hab₁ hbq₁ heq₁
      obtain ⟨T₂, hg₂, hmin₂, hmax₂⟩ := mkT ha₂ hab₂ hbq₂ heq₂
      obtain rfl : T₁ = T₂ := hinj (hg₁.trans hg₂.symm)
      exact ⟨hmin₁.symm.trans hmin₂, hmax₁.symm.trans hmax₂⟩
private lemma markoffAt_g_eq_five_iff (p : TreePath) : (markoffAt p).g = 5 ↔ p = [] := by
  cases p using List.reverseRecOn with
  | nil => simp
  | append_singleton q d =>
    have hg5 := (markoffAt q).five_le_g
    cases d <;> simp only [markoffAt_snoc_L, markoffAt_snoc_R, RegularMarkoffTriple.leftMut_g,
      RegularMarkoffTriple.rightMut_g, List.append_eq_nil_iff, List.cons_ne_nil, and_false,
      iff_false] <;> nlinarith [(markoffAt q).e_pos, (markoffAt q).f_pos, (markoffAt q).e_lt_g,
        (markoffAt q).f_lt_g]
/-- `(markoffAt p).f = 5` holds iff `p = .L :: List.replicate k .R` for some `k : ℕ`. -/
theorem markoffAt_f_eq_five_iff (p : TreePath) :
    (markoffAt p).f = 5 ↔ ∃ k : ℕ, p = .L :: List.replicate k .R := by
  induction p using List.reverseRecOn with
  | nil => simp
  | append_singleton q d ih =>
    cases d
    · simp only [markoffAt_snoc_L, RegularMarkoffTriple.leftMut_f, markoffAt_g_eq_five_iff]
      refine ⟨fun hq ↦ ⟨0, by simp [hq]⟩, fun ⟨k, hk⟩ ↦ ?_⟩
      cases k with
      | zero => simpa using hk
      | succ k => rw [List.replicate_succ', ← List.cons_append] at hk
                  have := List.append_inj_right' hk rfl; simp at this
    · simp only [markoffAt_snoc_R, RegularMarkoffTriple.rightMut_f, ih]
      refine ⟨fun ⟨k, hk⟩ ↦ ⟨k + 1, by rw [hk, List.replicate_succ', List.cons_append]⟩,
        fun ⟨k, hk⟩ ↦ ?_⟩
      rcases k with _ | k
      · cases q using List.reverseRecOn with
        | nil => simp at hk
        | append_singleton r d' => have hlen := congrArg List.length hk; simp at hlen
      · rw [List.replicate_succ', ← List.cons_append] at hk; exact ⟨k, (List.append_inj' hk rfl).1⟩

/-! ### 4. Stern-Brocot tree -/

/-- A triple of formal fraction pairs `(left, mid, right)` in the Stern-Brocot tree. -/
@[ext]
structure SBTriple where
  /-- Left ancestor pair `(λ, λ')`. -/
  left : ℕ × ℕ
  /-- Middle pair `(ν, ν')`. -/
  mid : ℕ × ℕ
  /-- Right ancestor pair `(μ, μ')`. -/
  right : ℕ × ℕ
  deriving DecidableEq, Repr
/-- Root `((1, 0), (1, 1), (0, 1))` of the Stern-Brocot tree. -/
@[expose] def sbRoot : SBTriple := ⟨(1, 0), (1, 1), (0, 1)⟩
/-- Left child in the Stern-Brocot tree. -/
@[expose] def sbLeft (S : SBTriple) : SBTriple :=
  ⟨S.left, (S.left.1 + S.mid.1, S.left.2 + S.mid.2), S.mid⟩
/-- Right child in the Stern-Brocot tree. -/
@[expose] def sbRight (S : SBTriple) : SBTriple :=
  ⟨S.mid, (S.mid.1 + S.right.1, S.mid.2 + S.right.2), S.right⟩
/-- Step in the Stern-Brocot tree along `TreeDir`. -/
@[expose] def sbStep (S : SBTriple) : TreeDir → SBTriple | .L => sbLeft S | .R => sbRight S
/-- Stern-Brocot triple at finite path `p`. -/
@[expose] def sbAt (p : TreePath) : SBTriple := p.foldl sbStep sbRoot
@[simp] theorem sbAt_nil : sbAt [] = sbRoot := rfl
private lemma sbAt_append (p q : TreePath) : sbAt (p ++ q) = q.foldl sbStep (sbAt p) := by
  simp [sbAt, List.foldl_append]
@[simp] theorem sbAt_snoc_L (p : TreePath) : sbAt (p ++ [.L]) = sbLeft (sbAt p) := by
  simp [sbAt_append, sbStep]
@[simp] theorem sbAt_snoc_R (p : TreePath) : sbAt (p ++ [.R]) = sbRight (sbAt p) := by
  simp [sbAt_append, sbStep]
/-- Unimodular determinant invariants of `sbAt p` in `ℤ`. -/
theorem sbAt_unimodular (p : TreePath) :
    ((sbAt p).left.1 : ℤ) * (sbAt p).mid.2 - (sbAt p).left.2 * (sbAt p).mid.1 = 1 ∧
    ((sbAt p).mid.1 : ℤ) * (sbAt p).right.2 - (sbAt p).mid.2 * (sbAt p).right.1 = 1 ∧
    ((sbAt p).left.1 : ℤ) * (sbAt p).right.2 - (sbAt p).left.2 * (sbAt p).right.1 = 1 := by
  induction p using List.reverseRecOn with
  | nil => decide
  | append_singleton p d ih =>
    rcases ih with ⟨h1, h2, _⟩; cases d
    · simp only [sbAt_snoc_L, sbLeft, Nat.cast_add]; exact ⟨by linarith, by linarith, by linarith⟩
    · simp only [sbAt_snoc_R, sbRight, Nat.cast_add]; exact ⟨by linarith, by linarith, by linarith⟩
/-- Numerator and denominator of `(sbAt p).mid` are strictly positive. -/
theorem sbAt_mid_pos (p : TreePath) : 0 < (sbAt p).mid.1 ∧ 0 < (sbAt p).mid.2 := by
  induction p using List.reverseRecOn with
  | nil => decide
  | append_singleton p d ih => cases d <;> simp [sbLeft, sbRight, ih.1, ih.2]
/-- Numerator and denominator of `(sbAt p).mid` are coprime. -/
theorem sbAt_mid_coprime (p : TreePath) : Nat.Coprime (sbAt p).mid.1 (sbAt p).mid.2 :=
  Nat.isCoprime_iff_coprime.mp
    ⟨-(sbAt p).left.2, (sbAt p).left.1, by linear_combination (sbAt_unimodular p).1⟩
/-- Left/right linear action on `SBTriple` induced by prepending a direction at the root. -/
def sbMap : TreeDir → SBTriple → SBTriple
  | .L, S => ⟨(S.left.1 + S.left.2, S.left.2), (S.mid.1 + S.mid.2, S.mid.2),
      (S.right.1 + S.right.2, S.right.2)⟩
  | .R, S => ⟨(S.left.1, S.left.1 + S.left.2), (S.mid.1, S.mid.1 + S.mid.2),
      (S.right.1, S.right.1 + S.right.2)⟩
/-- Explicit coordinates of `sbMap .L S`. -/
theorem sbMap_L (S : SBTriple) : sbMap .L S =
    ⟨(S.left.1 + S.left.2, S.left.2), (S.mid.1 + S.mid.2, S.mid.2),
      (S.right.1 + S.right.2, S.right.2)⟩ := by rfl
/-- Explicit coordinates of `sbMap .R S`. -/
theorem sbMap_R (S : SBTriple) : sbMap .R S =
    ⟨(S.left.1, S.left.1 + S.left.2), (S.mid.1, S.mid.1 + S.mid.2),
      (S.right.1, S.right.1 + S.right.2)⟩ := by rfl
/-- Prepending `d` at the head of `p` acts on `sbAt p` via `sbMap d`. -/
theorem sbAt_cons (d : TreeDir) (p : TreePath) : sbAt (d :: p) = sbMap d (sbAt p) := by
  have hstep : ∀ S d', sbMap d (sbStep S d') = sbStep (sbMap d S) d' := fun S d' ↦ by
    cases d <;> cases d' <;> ext <;> simp [sbStep, sbLeft, sbRight, sbMap] <;> ring
  change p.foldl sbStep (sbStep sbRoot d) = sbMap d (p.foldl sbStep sbRoot)
  rw [show sbStep sbRoot d = sbMap d sbRoot from by cases d <;> rfl]; generalize sbRoot = S
  induction p generalizing S with
  | nil => rfl
  | cons d' p ih =>
    change p.foldl sbStep (sbStep (sbMap d S) d') = sbMap d (p.foldl sbStep (sbStep S d'))
    rw [← hstep]; exact ih (sbStep S d')
/-- Recover the Stern-Brocot path from a pair of positive coprime natural numbers. -/
def pathOfPair (a b : ℕ) : TreePath :=
  if a = 0 ∨ b = 0 ∨ a = b then []
  else if b < a then .L :: pathOfPair (a - b) b else .R :: pathOfPair a (b - a)
termination_by a + b
private lemma pathOfPair_sbAt (p : TreePath) : pathOfPair (sbAt p).mid.1 (sbAt p).mid.2 = p := by
  induction p with
  | nil => simp [sbAt, sbRoot, pathOfPair]
  | cons d p ih =>
    obtain ⟨h1, h2⟩ := sbAt_mid_pos p
    cases d <;> rw [sbAt_cons, sbMap, pathOfPair] <;>
      simp only [Nat.add_eq_zero_iff, h1.ne', h2.ne', and_self, false_or]
    · split_ifs <;> [omega; exact congrArg (_ :: ·) (by simpa [Nat.add_sub_cancel] using ih); omega]
    · split_ifs <;>
        [omega; omega; exact congrArg (_ :: ·) (by simpa [Nat.add_sub_cancel_left] using ih)]
private lemma sbAt_mid_pathOfPair :
    ∀ {a b : ℕ}, 0 < a → 0 < b → Nat.Coprime a b → (sbAt (pathOfPair a b)).mid = (a, b) := by
  intro a b ha hb hcop
  induction hsum : a + b using Nat.strong_induction_on generalizing a b with
  | _ s ih =>
    rw [pathOfPair]; simp only [ha.ne', hb.ne', false_or]
    split_ifs with heq hgt
    · subst heq; simp only [Nat.coprime_self] at hcop; simp [hcop, sbAt, sbRoot]
    · have hmid := ih ((a - b) + b) (by omega) (by omega) hb
        (by rwa [Nat.coprime_sub_self_left hgt.le]) rfl
      rw [sbAt_cons, sbMap, hmid]; ext <;> simp; omega
    · have hmid := ih (a + (b - a)) (by omega) ha (by omega)
        (by rwa [Nat.coprime_sub_self_right (show a ≤ b by omega)]) rfl
      rw [sbAt_cons, sbMap, hmid]; ext <;> simp; omega
/-- Equivalence between `TreePath` and positive rationals via the Stern-Brocot tree. -/
def sbEquiv : TreePath ≃ {q : ℚ // 0 < q} where
  toFun p := ⟨((sbAt p).mid.1 : ℚ) / (sbAt p).mid.2,
    div_pos (Nat.cast_pos.mpr (sbAt_mid_pos p).1) (Nat.cast_pos.mpr (sbAt_mid_pos p).2)⟩
  invFun q := pathOfPair q.1.num.natAbs q.1.den
  left_inv p := by
    let a := (sbAt p).mid.1; let b := (sbAt p).mid.2; let q : ℚ := (a : ℚ) / b
    obtain ⟨ha, hb⟩ := sbAt_mid_pos p
    have hnum_pos : 0 < q.num := Rat.num_pos.mpr (div_pos (by positivity) (by positivity))
    have hcross : (a : ℤ) * q.den = q.num * b := by
      exact_mod_cast (div_eq_div_iff (Nat.cast_ne_zero.mpr hb.ne')
        (Nat.cast_ne_zero.mpr q.den_nz)).mp q.num_div_den.symm
    have hnat : a * q.den = q.num.natAbs * b := by zify; rw [abs_of_pos hnum_pos]; exact hcross
    have ha_eq : a = q.num.natAbs := Nat.dvd_antisymm
      ((sbAt_mid_coprime p).dvd_of_dvd_mul_right ⟨q.den, hnat.symm⟩)
      (q.reduced.dvd_of_dvd_mul_right ⟨b, hnat⟩)
    have hb_eq := (mul_left_cancel₀ ha.ne' (by rw [hnat, ← ha_eq] : a * q.den = a * b)).symm
    change pathOfPair q.num.natAbs q.den = p; rw [← ha_eq, ← hb_eq]; exact pathOfPair_sbAt p
  right_inv q := by
    ext1; have hnum_pos : 0 < q.1.num := Rat.num_pos.mpr q.2
    have hmid := sbAt_mid_pathOfPair (Int.natAbs_pos.mpr hnum_pos.ne') q.1.den_pos q.1.reduced
    change ((sbAt (pathOfPair q.1.num.natAbs q.1.den)).mid.1 : ℚ) /
      (sbAt (pathOfPair q.1.num.natAbs q.1.den)).mid.2 = q.1
    rw [hmid]; dsimp only
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnum_pos.le]; exact q.1.num_div_den
@[simp] theorem sbEquiv_apply (p : TreePath) :
    (sbEquiv p : ℚ) = ((sbAt p).mid.1 : ℚ) / (sbAt p).mid.2 := by rfl
/-- Explicit formula for `sbEquiv.symm q`. -/
theorem sbEquiv_symm_apply (q : {q : ℚ // 0 < q}) :
    sbEquiv.symm q = pathOfPair q.1.num.natAbs q.1.den := by rfl
private def sbFlip (S : SBTriple) : SBTriple := ⟨S.right.swap, S.mid.swap, S.left.swap⟩
/-- Flipping every direction in `p` swaps the numerator and denominator of `sbAt p`. -/
theorem sbAt_map_flip (p : TreePath) :
    sbAt (p.map TreeDir.flip) = ⟨(sbAt p).right.swap, (sbAt p).mid.swap, (sbAt p).left.swap⟩ := by
  have hstep : ∀ S d, sbFlip (sbStep S d) = sbStep (sbFlip S) d.flip := fun S d ↦ by
    cases d <;> ext <;> simp [sbStep, sbLeft, sbRight, sbFlip, add_comm]
  change (p.map TreeDir.flip).foldl sbStep sbRoot = sbFlip (sbAt p)
  conv_lhs => rw [show sbRoot = sbFlip sbRoot from by decide]
  induction p using List.reverseRecOn with
  | nil => rfl
  | append_singleton p d ih =>
    simp only [List.map_append, List.map_cons, List.map_nil, List.foldl_append,
      List.foldl_cons, List.foldl_nil]; rw [ih, ← hstep, sbAt_append]; rfl
/-- Flip symmetry in `ℚ`: `sbEquiv (p.map flip) = (sbEquiv p)⁻¹`. -/
theorem sbEquiv_map_flip (p : TreePath) :
    (sbEquiv (p.map TreeDir.flip) : ℚ) = (sbEquiv p : ℚ)⁻¹ := by
  simp [sbEquiv_apply, sbAt_map_flip, inv_div]

/-! ### 5. Fibonacci and Pell branches -/

/-- The Pell sequence `P₀ = 0`, `P₁ = 1`, `P_{n+2} = 2 P_{n+1} + P_n`. -/
@[expose] def pell : ℕ → ℕ | 0 => 0 | 1 => 1 | n + 2 => 2 * pell (n + 1) + pell n
@[simp] theorem pell_zero : pell 0 = 0 := rfl
@[simp] theorem pell_one : pell 1 = 1 := rfl
/-- Defining two-step recurrence `P_{n+2} = 2 P_{n+1} + P_n`. -/
theorem pell_add_two (n : ℕ) : pell (n + 2) = 2 * pell (n + 1) + pell n := rfl
/-- Even-step Fibonacci recurrence `F_{k+4} = 3 F_{k+2} - F_k`. -/
theorem fib_add_four (k : ℕ) : Nat.fib (k + 4) = 3 * Nat.fib (k + 2) - Nat.fib k := by
  have h1 := Nat.fib_add_two (n := k); have h2 := Nat.fib_add_two (n := k + 1)
  have h3 := Nat.fib_add_two (n := k + 2)
  rw [show k + 1 + 2 = k + 3 by rfl, show k + 1 + 1 = k + 2 by rfl] at h2
  rw [show k + 2 + 2 = k + 4 by rfl, show k + 2 + 1 = k + 3 by rfl] at h3; omega
/-- Even-step Pell recurrence `P_{k+4} = 6 P_{k+2} - P_k`. -/
theorem pell_add_four (k : ℕ) : pell (k + 4) = 6 * pell (k + 2) - pell k := by
  have h1 := pell_add_two k; have h2 := pell_add_two (k + 1); have h3 := pell_add_two (k + 2)
  rw [show k + 1 + 2 = k + 3 by rfl, show k + 1 + 1 = k + 2 by rfl] at h2
  rw [show k + 2 + 2 = k + 4 by rfl, show k + 2 + 1 = k + 3 by rfl] at h3; omega
/-- The leftmost (Fibonacci) branch `L^n` yields `(1, F_{2n+5}, F_{2n+3})`. -/
theorem markoffAt_replicate_L (n : ℕ) :
    (markoffAt (List.replicate n .L)).e = 1 ∧
    (markoffAt (List.replicate n .L)).g = (Nat.fib (2 * n + 5) : ℤ) ∧
    (markoffAt (List.replicate n .L)).f = (Nat.fib (2 * n + 3) : ℤ) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [List.replicate_succ', markoffAt_snoc_L]; rcases ih with ⟨ihe, ihg, ihf⟩
    refine ⟨by simpa using ihe, ?_, by simpa [Nat.mul_add] using ihg⟩
    simp only [RegularMarkoffTriple.leftMut_g, ihe, ihg, ihf, mul_one]
    have h4 := fib_add_four (2 * n + 3); have := Nat.fib_mono (show 2 * n + 3 ≤ 2 * n + 5 by omega)
    rw [show 2 * n + 3 + 4 = 2 * (n + 1) + 5 by rfl, show 2 * n + 3 + 2 = 2 * n + 5 by rfl] at h4
    omega
/-- The rightmost (Pell) branch `R^n` yields `(P_{2n+1}, P_{2n+3}, 2)`. -/
theorem markoffAt_replicate_R (n : ℕ) :
    (markoffAt (List.replicate n .R)).e = (pell (2 * n + 1) : ℤ) ∧
    (markoffAt (List.replicate n .R)).g = (pell (2 * n + 3) : ℤ) ∧
    (markoffAt (List.replicate n .R)).f = 2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [List.replicate_succ', markoffAt_snoc_R]; rcases ih with ⟨ihe, ihg, ihf⟩
    refine ⟨by simpa [Nat.mul_add] using ihg, ?_, by simpa using ihf⟩
    simp only [RegularMarkoffTriple.rightMut_g, ihe, ihg, ihf]
    have h4 := pell_add_four (2 * n + 1); have h1 := pell_add_two (2 * n + 1)
    have h2 := pell_add_two (2 * n + 2)
    rw [show 2 * n + 1 + 4 = 2 * (n + 1) + 3 by rfl, show 2 * n + 1 + 2 = 2 * n + 3 by rfl] at h4
    rw [show 2 * n + 1 + 2 = 2 * n + 3 by rfl, show 2 * n + 1 + 1 = 2 * n + 2 by rfl] at h1
    rw [show 2 * n + 2 + 2 = 2 * n + 4 by rfl, show 2 * n + 2 + 1 = 2 * n + 3 by rfl] at h2; omega

end Papers.arxiv_2210_12982
