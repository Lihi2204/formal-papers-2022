module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shudi Liang, Xue-ping Wang, "Constructing
   2-uninorms on bounded lattices by using additive generators", arXiv:2211.17105,
   https://arxiv.org/abs/2211.17105. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_17105.Defs
public import Papers.arxiv_2211_17105.IncreasingGen

import Mathlib.Tactic.Linarith

/-!
# Decreasing Additive Generators of 2-Uninorms on Bounded Lattices

This module formalizes the decreasing-generator construction of 2-uninorms on bounded lattices
from Section 3 of Shudi Liang and Xue-ping Wang, "Constructing 2-uninorms on
bounded lattices by using additive generators" (`arXiv:2211.17105v1`), under standard Lean
axioms.

## Main declarations

- **Incomparability image**: `decIncompImage` ($\mathcal{G}_a$), its membership API
  (`mem_decIncompImage_iff`, `mem_decIncompImage_of_inj`, `neg_of_mem_decIncompImage`,
  `gt_of_mem_decIncompImage`, `mem_range_of_mem_decIncompImage`), the duality equivalence
  `decIncompImage_eq_neg_incIncompImage`, and `mem_incompSet_of_le_of_apply_ge`.
- **Generator predicates**: `IsDecTwoUninormGen` (sharp guarded hypotheses) and
  `IsLiteralDecTwoUninormGen` (literal hypotheses of Theorem `\label{thm-2}`), together with
  projection APIs, `IsDecTwoUninormGen.neg_isIncTwoUninormGen`, and
  `IsDecTwoUninormGen.of_repaired_iii`.
- **Constructed 2-uninorm**: `decTwoUninorm`, with branch-evaluation and symmetry
  lemmas (`decTwoUninorm_comm`, `decTwoUninorm_of_nonneg`, `decTwoUninorm_of_nonpos_ge`,
  `decTwoUninorm_of_branch_a`, `decTwoUninorm_of_branch_min`, `decTwoUninorm_of_branch_max`,
  `decTwoUninorm_of_pos_neg`, `decTwoUninorm_of_neg_pos`, `decTwoUninorm_of_ge_e₂_lt_a`), the
  negation-duality theorem `decTwoUninorm_eq_incTwoUninorm_neg`, and the main theorems
  `decTwoUninorm_isTwoUninorm` and `decTwoUninorm_isTwoUninorm_of_repaired_iii`.
- **Counterexamples**: `exists_literalDecTwoUninormGen_not_isTwoUninorm` on the 5-element
  pentagon lattice $N_5$ (showing that literal condition (iii) fails without the $y < e_1$ fix),
  and `exists_repairedIII_decGen_not_isTwoUninorm_of_e₁_eq_a` and
  `exists_literalDecTwoUninormGen_not_isTwoUninorm_of_a_eq_e₂` on the four-element diamond lattice
  (`Bool × Bool`).

## Source correspondence

From `main.tex` (`arXiv:2211.17105v1`, Section `\label{sec3}`):
- Incomparability image $\mathcal{G}_a$: `decIncompImage`.
- Theorem `\label{thm-2}` and Equation `\label{eq-2}`: `IsLiteralDecTwoUninormGen`,
  `IsDecTwoUninormGen`, `decTwoUninorm`, `decTwoUninorm_eq_incTwoUninorm_neg`,
  `decTwoUninorm_isTwoUninorm`, `decTwoUninorm_isTwoUninorm_of_repaired_iii`.

## Formalization Notes

- **Condition (iii) index typo (`arXiv:2211.17105v1`, Theorem `\label{thm-2}`)**: Literal
  condition (iii) requires $f(a) \le f(x) < 0 < f(y)$ and $e_1 < y \implies x \nparallel y$.
  Since $f$ is antitone with $f(e_1) = 0$, $e_1 < y$ implies $f(y) \le 0$, making literal (iii)
  vacuously true for every antitone generator. On the 5-element pentagon lattice $N_5$, all
  literal conditions hold while monotonicity of `\eqref{eq-2}` fails
  (`exists_literalDecTwoUninormGen_not_isTwoUninorm`). Replacing $e_1 < y$ by $y < e_1$ restores
  duality with Theorem `\label{thm-1}`.
- **Lower boundary `e₁ = a` (`arXiv:2211.17105v1`, Theorem `\label{thm-2}`)**: Literal condition
  (iv) includes $f(x) \le f(a) < 0 < f(y) \implies x \nparallel y$. When $e_1 = a$, $f(a) = 0$
  makes $f(a) < 0$ false and that clause vacuous, so monotonicity fails even with repaired (iii)
  (`exists_repairedIII_decGen_not_isTwoUninorm_of_e₁_eq_a`). Omitting $f(a) < 0$ in
  `IsDecTwoUninormGen` (or assuming $e_1 < a$) repairs the theorem.
- **Upper boundary `a = e₂` (`arXiv:2211.17105v1`, Theorem `\label{thm-2}`)**: When $a = e_2$ and
  $a \neq \top$, any $x > a$ satisfies $f(x) < f(a) \le f(e_2) \le 0$, placing $(e_2, x)$ in the
  constant-$a$ branch of `\eqref{eq-2}` so $\mathbb{U}_d(e_2, x) = a \neq x$
  (`exists_literalDecTwoUninormGen_not_isTwoUninorm_of_a_eq_e₂`). Assuming
  $a < e_2 \lor a = \top$ makes the neutral-element law above $a$ hold.
- **Incomparability guard in condition (ii)**: Restricting the $[f(a), 0]^2$ clause of (ii) to
  $x, y \notin I_a$ (`IsDecTwoUninormGen`) suffices for the duality reduction to Theorem
  `\label{thm-1}` while generalizing literal (ii).
-/

@[expose] public section

namespace Papers.arxiv_2211_17105

/-! ### Incomparability image and duality -/

section DecIncompImage

/-- The image `decIncompImage f a = {f x | x ∈ incompSet a ∧ f a < f x ∧ f x < 0}` of elements
incomparable with `a` whose values lie strictly between `f a` and `0`. -/
def decIncompImage {L : Type*} [LE L] (f : L → EReal) (a : L) : Set EReal :=
  {y | ∃ x ∈ incompSet a, f x = y ∧ f a < y ∧ y < 0}

/-- Definitional equality for `decIncompImage`. -/
lemma decIncompImage_def {L : Type*} [LE L] (f : L → EReal) (a : L) :
    decIncompImage f a = {y | ∃ x ∈ incompSet a, f x = y ∧ f a < y ∧ y < 0} := rfl

/-- Membership characterization for `decIncompImage`. -/
@[simp, grind =]
lemma mem_decIncompImage_iff {L : Type*} [LE L] {f : L → EReal} {a : L} {y : EReal} :
    y ∈ decIncompImage f a ↔ ∃ x ∈ incompSet a, f x = y ∧ f a < y ∧ y < 0 := Iff.rfl

/-- Membership of `f x` in `decIncompImage f a` when `f` is injective. -/
lemma mem_decIncompImage_of_inj {L : Type*} [LE L] {f : L → EReal}
    (hf_inj : Function.Injective f) {a x : L} :
    f x ∈ decIncompImage f a ↔ x ∈ incompSet a ∧ f a < f x ∧ f x < 0 := by
  constructor
  · rintro ⟨z, hz, hfz, hfa, h0⟩
    obtain rfl : z = x := hf_inj hfz
    exact ⟨hz, hfa, h0⟩
  · rintro ⟨hx, hfa, h0⟩
    exact ⟨x, hx, rfl, hfa, h0⟩

/-- Every element of `decIncompImage f a` is strictly negative. -/
lemma neg_of_mem_decIncompImage {L : Type*} [LE L] {f : L → EReal} {a : L} {y : EReal}
    (hy : y ∈ decIncompImage f a) : y < 0 :=
  let ⟨_, _, _, _, h0⟩ := hy
  h0

/-- Every element of `decIncompImage f a` is strictly above `f a`. -/
lemma gt_of_mem_decIncompImage {L : Type*} [LE L] {f : L → EReal} {a : L} {y : EReal}
    (hy : y ∈ decIncompImage f a) : f a < y :=
  let ⟨_, _, _, hfa, _⟩ := hy
  hfa

/-- Every element of `decIncompImage f a` lies in `Set.range f`. -/
lemma mem_range_of_mem_decIncompImage {L : Type*} [LE L] {f : L → EReal} {a : L} {y : EReal}
    (hy : y ∈ decIncompImage f a) : y ∈ Set.range f :=
  let ⟨x, _, hfx, _, _⟩ := hy
  ⟨x, hfx⟩

/-- Negation duality between `decIncompImage f a` and `incIncompImage (fun x ↦ -f x) a`. -/
lemma decIncompImage_eq_neg_incIncompImage {L : Type*} [LE L] {f : L → EReal} {a : L}
    {y : EReal} :
    y ∈ decIncompImage f a ↔ -y ∈ incIncompImage (fun x ↦ -f x) a := by
  simp only [mem_decIncompImage_iff, mem_incIncompImage_iff]
  constructor
  · rintro ⟨x, hx, rfl, hfa, h0⟩
    exact ⟨x, hx, rfl, EReal.neg_pos.mpr h0, EReal.neg_lt_neg_iff.mpr hfa⟩
  · rintro ⟨x, hx, hfx, h0, hfa⟩
    exact ⟨x, hx, neg_inj.mp hfx, EReal.neg_lt_neg_iff.mp hfa, EReal.neg_pos.mp h0⟩

/-- If `f` is injective and antitone, `x ≤ y`, `f a ≤ f y`, and `x ∈ incompSet a`, then
`y ∈ incompSet a`. -/
lemma mem_incompSet_of_le_of_apply_ge {L : Type*} [PartialOrder L] {f : L → EReal}
    (hf_inj : Function.Injective f) (hf_anti : Antitone f) {a x y : L}
    (hxy : x ≤ y) (hfay : f a ≤ f y) (hx : x ∈ incompSet a) :
    y ∈ incompSet a := by
  have hneg_inj : Function.Injective (fun z ↦ -f z) := neg_injective.comp hf_inj
  have hneg_mono : Monotone (fun z ↦ -f z) := fun _ _ h ↦ EReal.neg_le_neg_iff.mpr (hf_anti h)
  exact mem_incompSet_of_le_of_apply_le hneg_inj hneg_mono hxy (EReal.neg_le_neg_iff.mpr hfay) hx

end DecIncompImage

/-! ### Decreasing additive generator predicates -/

section DecGeneratorPredicates

variable {L : Type*} [Lattice L] [BoundedOrder L]

/-- Sharp sufficient conditions for an injective antitone function `f : L → EReal` with
`f e₁ = 0` to be a decreasing additive generator of a 2-uninorm with parameters `e₁ ≤ a ≤ e₂`
and `a < e₂ ∨ a = ⊤`. -/
def IsDecTwoUninormGen (f : L → EReal) (e₁ a e₂ : L) : Prop :=
  e₁ ≤ a ∧ a ≤ e₂ ∧ (a < e₂ ∨ a = ⊤) ∧ Function.Injective f ∧ Antitone f ∧ f e₁ = 0 ∧
  (∀ x y, ((f a ≤ f x ∧ f x ≤ 0 ∧ f a ≤ f y ∧ f y ≤ 0) ∨ (0 ≤ f x ∧ 0 ≤ f y)) →
    max (f x + f y) (f a) ∈ Set.range f ∪ Set.Ioi (f ⊥)) ∧
  (∀ x y, ((0 ≤ f x ∧ 0 ≤ f y) ∨ (f a ≤ f x ∧ f x ≤ 0 ∧ f a ≤ f y ∧ f y ≤ 0 ∧
      x ∉ incompSet a ∧ y ∉ incompSet a)) →
    (∃ z, IsSummand (Set.range f) (f x) (f z) ∧ IsSummand (Set.range f) (f y) (f z)) →
    AreComparable x y) ∧
  (∀ x y, f a ≤ f x → f x < 0 → 0 < f y → y < e₁ → AreComparable x y) ∧
  ((∀ x y, f y < f x → f x ≤ f a → AreComparable x y) ∧
    (∀ x y, f x ≤ f a → 0 < f y → AreComparable x y)) ∧
  (∀ x y, f a < f x → f x < 0 → f a < f y → f y < 0 → f x + f y ∈ Set.range f →
    f a ≤ f x + f y → f x + f y < 0 → AreComparable (decPseudoInv f (f x + f y)) a)

/-- Definitional equality for `IsDecTwoUninormGen`. -/
lemma isDecTwoUninormGen_def (f : L → EReal) (e₁ a e₂ : L) :
    IsDecTwoUninormGen f e₁ a e₂ =
      (e₁ ≤ a ∧ a ≤ e₂ ∧ (a < e₂ ∨ a = ⊤) ∧ Function.Injective f ∧ Antitone f ∧ f e₁ = 0 ∧
      (∀ x y, ((f a ≤ f x ∧ f x ≤ 0 ∧ f a ≤ f y ∧ f y ≤ 0) ∨ (0 ≤ f x ∧ 0 ≤ f y)) →
        max (f x + f y) (f a) ∈ Set.range f ∪ Set.Ioi (f ⊥)) ∧
      (∀ x y, ((0 ≤ f x ∧ 0 ≤ f y) ∨ (f a ≤ f x ∧ f x ≤ 0 ∧ f a ≤ f y ∧ f y ≤ 0 ∧
          x ∉ incompSet a ∧ y ∉ incompSet a)) →
        (∃ z, IsSummand (Set.range f) (f x) (f z) ∧ IsSummand (Set.range f) (f y) (f z)) →
        AreComparable x y) ∧
      (∀ x y, f a ≤ f x → f x < 0 → 0 < f y → y < e₁ → AreComparable x y) ∧
      ((∀ x y, f y < f x → f x ≤ f a → AreComparable x y) ∧
        (∀ x y, f x ≤ f a → 0 < f y → AreComparable x y)) ∧
      (∀ x y, f a < f x → f x < 0 → f a < f y → f y < 0 → f x + f y ∈ Set.range f →
        f a ≤ f x + f y → f x + f y < 0 → AreComparable (decPseudoInv f (f x + f y)) a)) := rfl

/-- Characterization of `IsDecTwoUninormGen`. -/
@[simp, grind =]
lemma isDecTwoUninormGen_iff {f : L → EReal} {e₁ a e₂ : L} :
    IsDecTwoUninormGen f e₁ a e₂ ↔
      e₁ ≤ a ∧ a ≤ e₂ ∧ (a < e₂ ∨ a = ⊤) ∧ Function.Injective f ∧ Antitone f ∧ f e₁ = 0 ∧
      (∀ x y, ((f a ≤ f x ∧ f x ≤ 0 ∧ f a ≤ f y ∧ f y ≤ 0) ∨ (0 ≤ f x ∧ 0 ≤ f y)) →
        max (f x + f y) (f a) ∈ Set.range f ∪ Set.Ioi (f ⊥)) ∧
      (∀ x y, ((0 ≤ f x ∧ 0 ≤ f y) ∨ (f a ≤ f x ∧ f x ≤ 0 ∧ f a ≤ f y ∧ f y ≤ 0 ∧
          x ∉ incompSet a ∧ y ∉ incompSet a)) →
        (∃ z, IsSummand (Set.range f) (f x) (f z) ∧ IsSummand (Set.range f) (f y) (f z)) →
        AreComparable x y) ∧
      (∀ x y, f a ≤ f x → f x < 0 → 0 < f y → y < e₁ → AreComparable x y) ∧
      ((∀ x y, f y < f x → f x ≤ f a → AreComparable x y) ∧
        (∀ x y, f x ≤ f a → 0 < f y → AreComparable x y)) ∧
      (∀ x y, f a < f x → f x < 0 → f a < f y → f y < 0 → f x + f y ∈ Set.range f →
        f a ≤ f x + f y → f x + f y < 0 → AreComparable (decPseudoInv f (f x + f y)) a) := Iff.rfl

/-- Parameter ordering `e₁ ≤ a`. -/
lemma IsDecTwoUninormGen.e₁_le_a {f : L → EReal} {e₁ a e₂ : L}
    (h : IsDecTwoUninormGen f e₁ a e₂) : e₁ ≤ a := h.1

/-- Parameter ordering `a ≤ e₂`. -/
lemma IsDecTwoUninormGen.a_le_e₂ {f : L → EReal} {e₁ a e₂ : L}
    (h : IsDecTwoUninormGen f e₁ a e₂) : a ≤ e₂ := h.2.1

/-- Boundary condition `a < e₂ ∨ a = ⊤`. -/
lemma IsDecTwoUninormGen.a_lt_e₂_or_top {f : L → EReal} {e₁ a e₂ : L}
    (h : IsDecTwoUninormGen f e₁ a e₂) : a < e₂ ∨ a = ⊤ := h.2.2.1

/-- Injectivity of a decreasing additive generator. -/
lemma IsDecTwoUninormGen.injective {f : L → EReal} {e₁ a e₂ : L}
    (h : IsDecTwoUninormGen f e₁ a e₂) : Function.Injective f := h.2.2.2.1

/-- Antitonicity of a decreasing additive generator. -/
lemma IsDecTwoUninormGen.antitone {f : L → EReal} {e₁ a e₂ : L}
    (h : IsDecTwoUninormGen f e₁ a e₂) : Antitone f := h.2.2.2.2.1

/-- Strict antitonicity of a decreasing additive generator. -/
lemma IsDecTwoUninormGen.strictAnti {f : L → EReal} {e₁ a e₂ : L}
    (h : IsDecTwoUninormGen f e₁ a e₂) : StrictAnti f :=
  fun _ _ hlt ↦ lt_of_le_of_ne (h.antitone hlt.le) fun hEq ↦ hlt.ne (h.injective hEq).symm

/-- Normalization `f e₁ = 0`. -/
lemma IsDecTwoUninormGen.map_e₁ {f : L → EReal} {e₁ a e₂ : L}
    (h : IsDecTwoUninormGen f e₁ a e₂) : f e₁ = 0 := h.2.2.2.2.2.1

/-- Range-or-above-`f ⊥` closure condition (i). -/
lemma IsDecTwoUninormGen.cond_i {f : L → EReal} {e₁ a e₂ : L}
    (h : IsDecTwoUninormGen f e₁ a e₂) {x y : L}
    (hxy : (f a ≤ f x ∧ f x ≤ 0 ∧ f a ≤ f y ∧ f y ≤ 0) ∨ (0 ≤ f x ∧ 0 ≤ f y)) :
    max (f x + f y) (f a) ∈ Set.range f ∪ Set.Ioi (f ⊥) := h.2.2.2.2.2.2.1 x y hxy

/-- Guarded common-summand comparability condition (ii'). -/
lemma IsDecTwoUninormGen.cond_ii' {f : L → EReal} {e₁ a e₂ : L}
    (h : IsDecTwoUninormGen f e₁ a e₂) {x y : L}
    (hxy : (0 ≤ f x ∧ 0 ≤ f y) ∨ (f a ≤ f x ∧ f x ≤ 0 ∧ f a ≤ f y ∧ f y ≤ 0 ∧
      x ∉ incompSet a ∧ y ∉ incompSet a))
    (hs : ∃ z, IsSummand (Set.range f) (f x) (f z) ∧ IsSummand (Set.range f) (f y) (f z)) :
    AreComparable x y := h.2.2.2.2.2.2.2.1 x y hxy hs

/-- Cross-zero comparability condition (iii) for `y < e₁`. -/
lemma IsDecTwoUninormGen.cond_iii {f : L → EReal} {e₁ a e₂ : L}
    (h : IsDecTwoUninormGen f e₁ a e₂) {x y : L}
    (hax : f a ≤ f x) (hx0 : f x < 0) (hy0 : 0 < f y) (hye₁ : y < e₁) :
    AreComparable x y := h.2.2.2.2.2.2.2.2.1 x y hax hx0 hy0 hye₁

/-- Lower comparability condition (iv) below `f a`. -/
lemma IsDecTwoUninormGen.cond_iv_bot {f : L → EReal} {e₁ a e₂ : L}
    (h : IsDecTwoUninormGen f e₁ a e₂) {x y : L} (hyx : f y < f x) (hxa : f x ≤ f a) :
    AreComparable x y := h.2.2.2.2.2.2.2.2.2.1.1 x y hyx hxa

/-- Mixed comparability condition (iv) between values `≤ f a` and positive values. -/
lemma IsDecTwoUninormGen.cond_iv_mix {f : L → EReal} {e₁ a e₂ : L}
    (h : IsDecTwoUninormGen f e₁ a e₂) {x y : L} (hx : f x ≤ f a) (hy : 0 < f y) :
    AreComparable x y := h.2.2.2.2.2.2.2.2.2.1.2 x y hx hy

/-- Comparability condition (v) with `a` for interior negative sums. -/
lemma IsDecTwoUninormGen.cond_v {f : L → EReal} {e₁ a e₂ : L}
    (h : IsDecTwoUninormGen f e₁ a e₂) {x y : L}
    (hax : f a < f x) (hx0 : f x < 0) (hay : f a < f y) (hy0 : f y < 0)
    (hr : f x + f y ∈ Set.range f) (hle : f a ≤ f x + f y) (hneg : f x + f y < 0) :
    AreComparable (decPseudoInv f (f x + f y)) a :=
  h.2.2.2.2.2.2.2.2.2.2 x y hax hx0 hay hy0 hr hle hneg

/-- Zero belongs to `Set.range f`. -/
lemma IsDecTwoUninormGen.zero_mem_range {f : L → EReal} {e₁ a e₂ : L}
    (h : IsDecTwoUninormGen f e₁ a e₂) : (0 : EReal) ∈ Set.range f := ⟨e₁, h.map_e₁⟩

/-- Nonpositivity `f a ≤ 0`. -/
lemma IsDecTwoUninormGen.nonpos_map_a {f : L → EReal} {e₁ a e₂ : L}
    (h : IsDecTwoUninormGen f e₁ a e₂) : f a ≤ 0 := by
  rw [← h.map_e₁]; exact h.antitone h.e₁_le_a

/-- Ordering `f e₂ ≤ f a`. -/
lemma IsDecTwoUninormGen.map_e₂_le_map_a {f : L → EReal} {e₁ a e₂ : L}
    (h : IsDecTwoUninormGen f e₁ a e₂) : f e₂ ≤ f a := h.antitone h.a_le_e₂

/-- Nonnegativity `0 ≤ f ⊥`. -/
lemma IsDecTwoUninormGen.nonneg_map_bot {f : L → EReal} {e₁ a e₂ : L}
    (h : IsDecTwoUninormGen f e₁ a e₂) : 0 ≤ f ⊥ := by
  rw [← h.map_e₁]; exact h.antitone bot_le

private lemma ereal_neg_nonpos_iff {a : EReal} : -a ≤ 0 ↔ 0 ≤ a := by
  rw [← EReal.neg_nonneg, neg_neg]

private lemma ereal_neg_add_of_nonpos {a b : EReal} (ha : a ≤ 0) (hb : b ≤ 0) :
    -a + -b = -(a + b) := by
  cases a with
  | bot => cases b with
    | bot => rfl
    | coe _ => simp
    | top => simp at hb
  | coe r => cases b with
    | bot => simp
    | coe s =>
      rw [← EReal.coe_neg, ← EReal.coe_neg, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_neg,
        neg_add]
    | top => simp at hb
  | top => simp at ha

private lemma ereal_neg_add_of_nonneg {a b : EReal} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    -a + -b = -(a + b) := by
  cases a with
  | bot => simp at ha
  | coe r => cases b with
    | bot => simp at hb
    | coe s =>
      rw [← EReal.coe_neg, ← EReal.coe_neg, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_neg,
        neg_add]
    | top => simp
  | top => cases b with
    | bot => simp at hb
    | coe _ => simp
    | top => rfl

private lemma ereal_neg_add_of_same_sign {a b : EReal}
    (h : (a ≤ 0 ∧ b ≤ 0) ∨ (0 ≤ a ∧ 0 ≤ b)) : -a + -b = -(a + b) :=
  h.elim (fun ⟨ha, hb⟩ ↦ ereal_neg_add_of_nonpos ha hb)
    (fun ⟨ha, hb⟩ ↦ ereal_neg_add_of_nonneg ha hb)

private lemma ereal_min_neg_neg (u v : EReal) : min (-u) (-v) = -(max u v) := by
  rcases le_total u v with h | h
  · rw [max_eq_right h, min_eq_right (EReal.neg_le_neg_iff.mpr h)]
  · rw [max_eq_left h, min_eq_left (EReal.neg_le_neg_iff.mpr h)]

private lemma ereal_max_neg_neg (u v : EReal) : max (-u) (-v) = -(min u v) := by
  rcases le_total u v with h | h
  · rw [min_eq_left h, max_eq_left (EReal.neg_le_neg_iff.mpr h)]
  · rw [min_eq_right h, max_eq_right (EReal.neg_le_neg_iff.mpr h)]

private lemma set_range_neg {α : Type*} (f : α → EReal) :
    Set.range (fun x ↦ -f x) = Neg.neg '' Set.range f := by
  ext y
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨f x, ⟨x, rfl⟩, hx⟩, fun ⟨_, ⟨x, rfl⟩, hx⟩ ↦ ⟨x, hx⟩⟩

/-- Negation duality: if `f` satisfies `IsDecTwoUninormGen f e₁ a e₂`, then `fun x ↦ -f x`
satisfies `IsIncTwoUninormGen (fun x ↦ -f x) e₁ a e₂`. -/
lemma IsDecTwoUninormGen.neg_isIncTwoUninormGen {f : L → EReal} {e₁ a e₂ : L}
    (h : IsDecTwoUninormGen f e₁ a e₂) :
    IsIncTwoUninormGen (fun x ↦ -f x) e₁ a e₂ := by
  have hneg_inj : Function.Injective (fun x ↦ -f x) := neg_injective.comp h.injective
  have hneg_mono : Monotone (fun x ↦ -f x) :=
    fun _ _ hxy ↦ EReal.neg_le_neg_iff.mpr (h.antitone hxy)
  have hneg_e₁ : -f e₁ = 0 := by rw [h.map_e₁, neg_zero]
  refine ⟨h.e₁_le_a, h.a_le_e₂, h.a_lt_e₂_or_top, hneg_inj, hneg_mono, hneg_e₁, ?_, ?_, ?_,
    ⟨?_, ?_⟩, ?_⟩
  · intro x y hxy
    have hxy' : (f a ≤ f x ∧ f x ≤ 0 ∧ f a ≤ f y ∧ f y ≤ 0) ∨ (0 ≤ f x ∧ 0 ≤ f y) := by
      rcases hxy with ⟨hx0, hxa, hy0, hya⟩ | ⟨hx0, hy0⟩
      · exact Or.inl ⟨EReal.neg_le_neg_iff.mp hxa, EReal.neg_nonneg.mp hx0,
          EReal.neg_le_neg_iff.mp hya, EReal.neg_nonneg.mp hy0⟩
      · exact Or.inr ⟨ereal_neg_nonpos_iff.mp hx0, ereal_neg_nonpos_iff.mp hy0⟩
    have hsame : (f x ≤ 0 ∧ f y ≤ 0) ∨ (0 ≤ f x ∧ 0 ≤ f y) :=
      hxy'.elim (fun ⟨_, hx0, _, hy0⟩ ↦ Or.inl ⟨hx0, hy0⟩) Or.inr
    rw [ereal_neg_add_of_same_sign hsame, ereal_min_neg_neg]
    rcases h.cond_i hxy' with ⟨z, hz⟩ | hbot
    · left; exact ⟨z, by simp [hz]⟩
    · right; exact EReal.neg_lt_neg_iff.mpr hbot
  · intro x y hxy ⟨z, hz₁, hz₂⟩
    have hxy' : (0 ≤ f x ∧ 0 ≤ f y) ∨ (f a ≤ f x ∧ f x ≤ 0 ∧ f a ≤ f y ∧ f y ≤ 0 ∧
        x ∉ incompSet a ∧ y ∉ incompSet a) := by
      rcases hxy with ⟨hx0, hy0⟩ | ⟨hx0, hxa, hy0, hya, hxI, hyI⟩
      · exact Or.inl ⟨ereal_neg_nonpos_iff.mp hx0, ereal_neg_nonpos_iff.mp hy0⟩
      · exact Or.inr ⟨EReal.neg_le_neg_iff.mp hxa, EReal.neg_nonneg.mp hx0,
          EReal.neg_le_neg_iff.mp hya, EReal.neg_nonneg.mp hy0, hxI, hyI⟩
    rw [set_range_neg, isSummand_neg_iff] at hz₁ hz₂
    exact h.cond_ii' hxy' ⟨z, hz₁, hz₂⟩
  · intro x y hx0 hy0 hya hxe₁
    exact (h.cond_iii (EReal.neg_le_neg_iff.mp hya) (EReal.neg_pos.mp hy0)
      (EReal.neg_lt_zero.mp hx0) hxe₁).symm
  · intro x y hx hxy
    exact h.cond_iv_bot (EReal.neg_lt_neg_iff.mp hxy) (EReal.neg_le_neg_iff.mp hx)
  · intro x y hx hy
    exact (h.cond_iv_mix (EReal.neg_le_neg_iff.mp hy) (EReal.neg_lt_zero.mp hx)).symm
  · intro x y hx0 hxa hy0 hya hr hpos hle
    have hfx0 : f x < 0 := EReal.neg_pos.mp hx0
    have hfy0 : f y < 0 := EReal.neg_pos.mp hy0
    have hsum_eq : -f x + -f y = -(f x + f y) := ereal_neg_add_of_nonpos hfx0.le hfy0.le
    rw [hsum_eq] at hr hpos hle ⊢
    obtain ⟨w, hw⟩ := hr
    have hrf : f x + f y ∈ Set.range f := ⟨w, neg_inj.mp hw⟩
    rw [← decPseudoInv_eq_incPseudoInv_neg h.injective h.antitone (Or.inl (Or.inl hrf))]
    exact h.cond_v (EReal.neg_lt_neg_iff.mp hxa) hfx0 (EReal.neg_lt_neg_iff.mp hya) hfy0
      hrf (EReal.neg_le_neg_iff.mp hle) (EReal.neg_pos.mp hpos)

/-- Literal conditions from the source paper for a decreasing additive generator. -/
def IsLiteralDecTwoUninormGen (f : L → EReal) (e₁ a e₂ : L) : Prop :=
  e₁ ≤ a ∧ a ≤ e₂ ∧ Function.Injective f ∧ Antitone f ∧ f e₁ = 0 ∧
  (∀ x y, ((f a ≤ f x ∧ f x ≤ 0 ∧ f a ≤ f y ∧ f y ≤ 0) ∨ (0 ≤ f x ∧ 0 ≤ f y)) →
    max (f x + f y) (f a) ∈ Set.range f ∪ Set.Ioi (f ⊥)) ∧
  (∀ x y, ((f a ≤ f x ∧ f x ≤ 0 ∧ f a ≤ f y ∧ f y ≤ 0) ∨ (0 ≤ f x ∧ 0 ≤ f y)) →
    (∃ z, IsSummand (Set.range f) (f x) (f z) ∧ IsSummand (Set.range f) (f y) (f z)) →
    AreComparable x y) ∧
  (∀ x y, f a ≤ f x → f x < 0 → 0 < f y → e₁ < y → AreComparable x y) ∧
  ((∀ x y, f y < f x → f x ≤ f a → AreComparable x y) ∧
    (∀ x y, f x ≤ f a → f a < 0 → 0 < f y → AreComparable x y)) ∧
  (∀ x y, f a < f x → f x < 0 → f a < f y → f y < 0 → f x + f y ∈ Set.range f →
    f a ≤ f x + f y → f x + f y < 0 → AreComparable (decPseudoInv f (f x + f y)) a)

/-- Definitional equality for `IsLiteralDecTwoUninormGen`. -/
lemma isLiteralDecTwoUninormGen_def (f : L → EReal) (e₁ a e₂ : L) :
    IsLiteralDecTwoUninormGen f e₁ a e₂ =
      (e₁ ≤ a ∧ a ≤ e₂ ∧ Function.Injective f ∧ Antitone f ∧ f e₁ = 0 ∧
      (∀ x y, ((f a ≤ f x ∧ f x ≤ 0 ∧ f a ≤ f y ∧ f y ≤ 0) ∨ (0 ≤ f x ∧ 0 ≤ f y)) →
        max (f x + f y) (f a) ∈ Set.range f ∪ Set.Ioi (f ⊥)) ∧
      (∀ x y, ((f a ≤ f x ∧ f x ≤ 0 ∧ f a ≤ f y ∧ f y ≤ 0) ∨ (0 ≤ f x ∧ 0 ≤ f y)) →
        (∃ z, IsSummand (Set.range f) (f x) (f z) ∧ IsSummand (Set.range f) (f y) (f z)) →
        AreComparable x y) ∧
      (∀ x y, f a ≤ f x → f x < 0 → 0 < f y → e₁ < y → AreComparable x y) ∧
      ((∀ x y, f y < f x → f x ≤ f a → AreComparable x y) ∧
        (∀ x y, f x ≤ f a → f a < 0 → 0 < f y → AreComparable x y)) ∧
      (∀ x y, f a < f x → f x < 0 → f a < f y → f y < 0 → f x + f y ∈ Set.range f →
        f a ≤ f x + f y → f x + f y < 0 → AreComparable (decPseudoInv f (f x + f y)) a)) := rfl

/-- Characterization of `IsLiteralDecTwoUninormGen`. -/
@[simp, grind =]
lemma isLiteralDecTwoUninormGen_iff {f : L → EReal} {e₁ a e₂ : L} :
    IsLiteralDecTwoUninormGen f e₁ a e₂ ↔
      e₁ ≤ a ∧ a ≤ e₂ ∧ Function.Injective f ∧ Antitone f ∧ f e₁ = 0 ∧
      (∀ x y, ((f a ≤ f x ∧ f x ≤ 0 ∧ f a ≤ f y ∧ f y ≤ 0) ∨ (0 ≤ f x ∧ 0 ≤ f y)) →
        max (f x + f y) (f a) ∈ Set.range f ∪ Set.Ioi (f ⊥)) ∧
      (∀ x y, ((f a ≤ f x ∧ f x ≤ 0 ∧ f a ≤ f y ∧ f y ≤ 0) ∨ (0 ≤ f x ∧ 0 ≤ f y)) →
        (∃ z, IsSummand (Set.range f) (f x) (f z) ∧ IsSummand (Set.range f) (f y) (f z)) →
        AreComparable x y) ∧
      (∀ x y, f a ≤ f x → f x < 0 → 0 < f y → e₁ < y → AreComparable x y) ∧
      ((∀ x y, f y < f x → f x ≤ f a → AreComparable x y) ∧
        (∀ x y, f x ≤ f a → f a < 0 → 0 < f y → AreComparable x y)) ∧
      (∀ x y, f a < f x → f x < 0 → f a < f y → f y < 0 → f x + f y ∈ Set.range f →
        f a ≤ f x + f y → f x + f y < 0 → AreComparable (decPseudoInv f (f x + f y)) a) := Iff.rfl

/-- Parameter ordering `e₁ ≤ a` for a literal decreasing generator. -/
lemma IsLiteralDecTwoUninormGen.e₁_le_a {f : L → EReal} {e₁ a e₂ : L}
    (h : IsLiteralDecTwoUninormGen f e₁ a e₂) : e₁ ≤ a := h.1

/-- Parameter ordering `a ≤ e₂` for a literal decreasing generator. -/
lemma IsLiteralDecTwoUninormGen.a_le_e₂ {f : L → EReal} {e₁ a e₂ : L}
    (h : IsLiteralDecTwoUninormGen f e₁ a e₂) : a ≤ e₂ := h.2.1

/-- Injectivity of a literal decreasing additive generator. -/
lemma IsLiteralDecTwoUninormGen.injective {f : L → EReal} {e₁ a e₂ : L}
    (h : IsLiteralDecTwoUninormGen f e₁ a e₂) : Function.Injective f := h.2.2.1

/-- Antitonicity of a literal decreasing additive generator. -/
lemma IsLiteralDecTwoUninormGen.antitone {f : L → EReal} {e₁ a e₂ : L}
    (h : IsLiteralDecTwoUninormGen f e₁ a e₂) : Antitone f := h.2.2.2.1

/-- Strict antitonicity of a literal decreasing additive generator. -/
lemma IsLiteralDecTwoUninormGen.strictAnti {f : L → EReal} {e₁ a e₂ : L}
    (h : IsLiteralDecTwoUninormGen f e₁ a e₂) : StrictAnti f :=
  fun _ _ hlt ↦ lt_of_le_of_ne (h.antitone hlt.le) fun hEq ↦ hlt.ne (h.injective hEq).symm

/-- Normalization `f e₁ = 0` for a literal decreasing generator. -/
lemma IsLiteralDecTwoUninormGen.map_e₁ {f : L → EReal} {e₁ a e₂ : L}
    (h : IsLiteralDecTwoUninormGen f e₁ a e₂) : f e₁ = 0 := h.2.2.2.2.1

/-- Condition (i) for a literal decreasing generator. -/
lemma IsLiteralDecTwoUninormGen.cond_i {f : L → EReal} {e₁ a e₂ : L}
    (h : IsLiteralDecTwoUninormGen f e₁ a e₂) {x y : L}
    (hxy : (f a ≤ f x ∧ f x ≤ 0 ∧ f a ≤ f y ∧ f y ≤ 0) ∨ (0 ≤ f x ∧ 0 ≤ f y)) :
    max (f x + f y) (f a) ∈ Set.range f ∪ Set.Ioi (f ⊥) := h.2.2.2.2.2.1 x y hxy

/-- Literal condition (ii) without incomparability exclusion. -/
lemma IsLiteralDecTwoUninormGen.cond_ii {f : L → EReal} {e₁ a e₂ : L}
    (h : IsLiteralDecTwoUninormGen f e₁ a e₂) {x y : L}
    (hxy : (f a ≤ f x ∧ f x ≤ 0 ∧ f a ≤ f y ∧ f y ≤ 0) ∨ (0 ≤ f x ∧ 0 ≤ f y))
    (hs : ∃ z, IsSummand (Set.range f) (f x) (f z) ∧ IsSummand (Set.range f) (f y) (f z)) :
    AreComparable x y := h.2.2.2.2.2.2.1 x y hxy hs

/-- Literal condition (iii) with the `e₁ < y` hypothesis. -/
lemma IsLiteralDecTwoUninormGen.cond_iii {f : L → EReal} {e₁ a e₂ : L}
    (h : IsLiteralDecTwoUninormGen f e₁ a e₂) {x y : L}
    (hax : f a ≤ f x) (hx0 : f x < 0) (hy0 : 0 < f y) (he₁y : e₁ < y) :
    AreComparable x y := h.2.2.2.2.2.2.2.1 x y hax hx0 hy0 he₁y

/-- Lower condition (iv) for a literal decreasing generator. -/
lemma IsLiteralDecTwoUninormGen.cond_iv_bot {f : L → EReal} {e₁ a e₂ : L}
    (h : IsLiteralDecTwoUninormGen f e₁ a e₂) {x y : L} (hyx : f y < f x) (hxa : f x ≤ f a) :
    AreComparable x y := h.2.2.2.2.2.2.2.2.1.1 x y hyx hxa

/-- Mixed condition (iv) with explicit `f a < 0` for a literal decreasing generator. -/
lemma IsLiteralDecTwoUninormGen.cond_iv_mix {f : L → EReal} {e₁ a e₂ : L}
    (h : IsLiteralDecTwoUninormGen f e₁ a e₂) {x y : L}
    (hx : f x ≤ f a) (hfa : f a < 0) (hy : 0 < f y) :
    AreComparable x y := h.2.2.2.2.2.2.2.2.1.2 x y hx hfa hy

/-- Condition (v) for a literal decreasing generator. -/
lemma IsLiteralDecTwoUninormGen.cond_v {f : L → EReal} {e₁ a e₂ : L}
    (h : IsLiteralDecTwoUninormGen f e₁ a e₂) {x y : L}
    (hax : f a < f x) (hx0 : f x < 0) (hay : f a < f y) (hy0 : f y < 0)
    (hr : f x + f y ∈ Set.range f) (hle : f a ≤ f x + f y) (hneg : f x + f y < 0) :
    AreComparable (decPseudoInv f (f x + f y)) a :=
  h.2.2.2.2.2.2.2.2.2 x y hax hx0 hay hy0 hr hle hneg

/-- Every literal decreasing generator satisfying repaired (iii) (`y < e₁`), `e₁ < a`, and
`a < e₂ ∨ a = ⊤` satisfies `IsDecTwoUninormGen`. -/
lemma IsDecTwoUninormGen.of_repaired_iii {f : L → EReal} {e₁ a e₂ : L}
    (h : IsLiteralDecTwoUninormGen f e₁ a e₂)
    (hiii : ∀ x y, f a ≤ f x → f x < 0 → 0 < f y → y < e₁ → AreComparable x y)
    (he₁ : e₁ < a) (he₂ : a < e₂ ∨ a = ⊤) :
    IsDecTwoUninormGen f e₁ a e₂ := by
  have hfa : f a < 0 := by rw [← h.map_e₁]; exact h.strictAnti he₁
  refine ⟨h.e₁_le_a, h.a_le_e₂, he₂, h.injective, h.antitone, h.map_e₁,
    (fun _ _ hxy ↦ h.cond_i hxy), ?_, hiii,
    ⟨(fun _ _ hyx hxa ↦ h.cond_iv_bot hyx hxa), (fun _ _ hx hy ↦ h.cond_iv_mix hx hfa hy)⟩,
    (fun _ _ hax hx0 hay hy0 hr hle hneg ↦ h.cond_v hax hx0 hay hy0 hr hle hneg)⟩
  intro x y hxy hs
  refine h.cond_ii ?_ hs
  rcases hxy with hpos | ⟨hax, hx0, hay, hy0, _, _⟩
  · exact Or.inr hpos
  · exact Or.inl ⟨hax, hx0, hay, hy0⟩

end DecGeneratorPredicates

/-- Literal condition (iii) holds vacuously for every antitone function satisfying `f e₁ = 0`. -/
lemma IsLiteralDecTwoUninormGen.cond_iii_vacuous {L : Type*} [Preorder L] {f : L → EReal}
    {e₁ a : L} (hf_anti : Antitone f) (hfe₁ : f e₁ = 0) :
    ∀ x y, f a ≤ f x → f x < 0 → 0 < f y → e₁ < y → AreComparable x y := by
  intro _ y _ _ hy0 he₁y
  exact False.elim (hy0.not_ge ((hf_anti he₁y.le).trans_eq hfe₁))

/-! ### The decreasing-generator 2-uninorm construction and branch API -/

section DecTwoUninormDef

variable {L : Type*} [Lattice L] [BoundedOrder L]

/-- Binary operation on a bounded lattice `L` constructed from a decreasing additive generator
`f : L → EReal` with parameters `a` and `e₂`. -/
noncomputable def decTwoUninorm (f : L → EReal) (a e₂ : L) (x y : L) : L := by
  classical
  exact if 0 ≤ f x ∧ 0 ≤ f y then decPseudoInv f (f x + f y)
  else if f a ≤ f x ∧ f x ≤ 0 ∧ f a ≤ f y ∧ f y ≤ 0 ∧ x ∉ incompSet a ∧ y ∉ incompSet a then
    decPseudoInv f (max (f x + f y) (f a))
  else if (f x < f a ∧ f a ≤ f y ∧ f y ≤ 0) ∨ (f a ≤ f x ∧ f x ≤ 0 ∧ f y < f a) ∨
      (f a ≤ f x ∧ f x ≤ 0 ∧ f y ∈ decIncompImage f a) ∨
      (f x ∈ decIncompImage f a ∧ f a ≤ f y ∧ f y ≤ 0) then a
  else if (f x < f e₂ ∧ f y < f e₂) ∨ (f x < f e₂ ∧ f e₂ ≤ f y ∧ f y < f a) ∨
      (f e₂ ≤ f x ∧ f x < f a ∧ f y < f e₂) then decPseudoInv f (min (f x) (f y))
  else decPseudoInv f (max (f x) (f y))

/-- Definitional expansion of `decTwoUninorm`. -/
lemma decTwoUninorm_def (f : L → EReal) (a e₂ : L) (x y : L) :
    decTwoUninorm f a e₂ x y = (by
      classical
      exact if 0 ≤ f x ∧ 0 ≤ f y then decPseudoInv f (f x + f y)
      else if f a ≤ f x ∧ f x ≤ 0 ∧ f a ≤ f y ∧ f y ≤ 0 ∧
          x ∉ incompSet a ∧ y ∉ incompSet a then decPseudoInv f (max (f x + f y) (f a))
      else if (f x < f a ∧ f a ≤ f y ∧ f y ≤ 0) ∨ (f a ≤ f x ∧ f x ≤ 0 ∧ f y < f a) ∨
          (f a ≤ f x ∧ f x ≤ 0 ∧ f y ∈ decIncompImage f a) ∨
          (f x ∈ decIncompImage f a ∧ f a ≤ f y ∧ f y ≤ 0) then a
      else if (f x < f e₂ ∧ f y < f e₂) ∨ (f x < f e₂ ∧ f e₂ ≤ f y ∧ f y < f a) ∨
          (f e₂ ≤ f x ∧ f x < f a ∧ f y < f e₂) then decPseudoInv f (min (f x) (f y))
      else decPseudoInv f (max (f x) (f y))) := rfl

private lemma branch_a_dec_cond_comm {L : Type*} [LE L] (f : L → EReal) (a x y : L) :
    ((f x < f a ∧ f a ≤ f y ∧ f y ≤ 0) ∨ (f a ≤ f x ∧ f x ≤ 0 ∧ f y < f a) ∨
      (f a ≤ f x ∧ f x ≤ 0 ∧ f y ∈ decIncompImage f a) ∨
      (f x ∈ decIncompImage f a ∧ f a ≤ f y ∧ f y ≤ 0)) ↔
    ((f y < f a ∧ f a ≤ f x ∧ f x ≤ 0) ∨ (f a ≤ f y ∧ f y ≤ 0 ∧ f x < f a) ∨
      (f a ≤ f y ∧ f y ≤ 0 ∧ f x ∈ decIncompImage f a) ∨
      (f y ∈ decIncompImage f a ∧ f a ≤ f x ∧ f x ≤ 0)) := by
  constructor <;>
  · rintro (h | h | h | h)
    · exact Or.inr (Or.inl ⟨h.2.1, h.2.2, h.1⟩)
    · exact Or.inl ⟨h.2.2, h.1, h.2.1⟩
    · exact Or.inr (Or.inr (Or.inr ⟨h.2.2, h.1, h.2.1⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨h.2.1, h.2.2, h.1⟩))

private lemma branch_min_dec_cond_comm {L : Type*} (f : L → EReal) (a e₂ x y : L) :
    ((f x < f e₂ ∧ f y < f e₂) ∨ (f x < f e₂ ∧ f e₂ ≤ f y ∧ f y < f a) ∨
      (f e₂ ≤ f x ∧ f x < f a ∧ f y < f e₂)) ↔
    ((f y < f e₂ ∧ f x < f e₂) ∨ (f y < f e₂ ∧ f e₂ ≤ f x ∧ f x < f a) ∨
      (f e₂ ≤ f y ∧ f y < f a ∧ f x < f e₂)) := by
  constructor <;>
  · rintro (h | h | h)
    · exact Or.inl ⟨h.2, h.1⟩
    · exact Or.inr (Or.inr ⟨h.2.1, h.2.2, h.1⟩)
    · exact Or.inr (Or.inl ⟨h.2.2, h.1, h.2.1⟩)

/-- Unconditional commutativity of `decTwoUninorm`. -/
lemma decTwoUninorm_comm (f : L → EReal) (a e₂ x y : L) :
    decTwoUninorm f a e₂ x y = decTwoUninorm f a e₂ y x := by
  classical
  rw [decTwoUninorm_def f a e₂ x y, decTwoUninorm_def f a e₂ y x]
  by_cases h1 : 0 ≤ f x ∧ 0 ≤ f y
  · rw [ite_eq_left h1, ite_eq_left ⟨h1.2, h1.1⟩, add_comm]
  · have h1' : ¬ (0 ≤ f y ∧ 0 ≤ f x) := fun h ↦ h1 ⟨h.2, h.1⟩
    rw [ite_eq_right h1, ite_eq_right h1']
    by_cases h2 : f a ≤ f x ∧ f x ≤ 0 ∧ f a ≤ f y ∧ f y ≤ 0 ∧
        x ∉ incompSet a ∧ y ∉ incompSet a
    · rw [ite_eq_left h2,
        ite_eq_left ⟨h2.2.2.1, h2.2.2.2.1, h2.1, h2.2.1, h2.2.2.2.2.2, h2.2.2.2.2.1⟩, add_comm]
    · have h2' : ¬ (f a ≤ f y ∧ f y ≤ 0 ∧ f a ≤ f x ∧ f x ≤ 0 ∧
          y ∉ incompSet a ∧ x ∉ incompSet a) :=
        fun h ↦ h2 ⟨h.2.2.1, h.2.2.2.1, h.1, h.2.1, h.2.2.2.2.2, h.2.2.2.2.1⟩
      rw [ite_eq_right h2, ite_eq_right h2']
      by_cases h3 : (f x < f a ∧ f a ≤ f y ∧ f y ≤ 0) ∨
          (f a ≤ f x ∧ f x ≤ 0 ∧ f y < f a) ∨
          (f a ≤ f x ∧ f x ≤ 0 ∧ f y ∈ decIncompImage f a) ∨
          (f x ∈ decIncompImage f a ∧ f a ≤ f y ∧ f y ≤ 0)
      · rw [ite_eq_left h3, ite_eq_left ((branch_a_dec_cond_comm f a x y).mp h3)]
      · rw [ite_eq_right h3, ite_eq_right (mt (branch_a_dec_cond_comm f a x y).mpr h3)]
        by_cases h4 : (f x < f e₂ ∧ f y < f e₂) ∨
            (f x < f e₂ ∧ f e₂ ≤ f y ∧ f y < f a) ∨
            (f e₂ ≤ f x ∧ f x < f a ∧ f y < f e₂)
        · rw [ite_eq_left h4, ite_eq_left ((branch_min_dec_cond_comm f a e₂ x y).mp h4), min_comm]
        · rw [ite_eq_right h4, ite_eq_right (mt (branch_min_dec_cond_comm f a e₂ x y).mpr h4),
            max_comm]

/-- Evaluation of `decTwoUninorm` in the nonnegative branch (`0 ≤ f x` and `0 ≤ f y`). -/
lemma decTwoUninorm_of_nonneg {f : L → EReal} {a e₂ x y : L}
    (hx : 0 ≤ f x) (hy : 0 ≤ f y) :
    decTwoUninorm f a e₂ x y = decPseudoInv f (f x + f y) := by
  classical
  rw [decTwoUninorm_def]
  exact ite_eq_left ⟨hx, hy⟩

/-- Evaluation of `decTwoUninorm` in the comparable nonpositive branch `[f a, 0]²`. -/
lemma decTwoUninorm_of_nonpos_ge {f : L → EReal} {a e₂ x y : L}
    (hfa : f a ≤ 0) (hax : f a ≤ f x) (hx0 : f x ≤ 0) (hay : f a ≤ f y) (hy0 : f y ≤ 0)
    (hxI : x ∉ incompSet a) (hyI : y ∉ incompSet a) :
    decTwoUninorm f a e₂ x y = decPseudoInv f (max (f x + f y) (f a)) := by
  classical
  rw [decTwoUninorm_def]
  by_cases h1 : 0 ≤ f x ∧ 0 ≤ f y
  · have hfx0 : f x = 0 := le_antisymm hx0 h1.1
    have hfy0 : f y = 0 := le_antisymm hy0 h1.2
    rw [ite_eq_left h1, hfx0, hfy0, zero_add, max_eq_left hfa]
  · rw [ite_eq_right h1, ite_eq_left ⟨hax, hx0, hay, hy0, hxI, hyI⟩]

/-- Evaluation of `decTwoUninorm` in the constant-`a` branch. -/
lemma decTwoUninorm_of_branch_a {f : L → EReal} {a e₂ x y : L}
    (hf_inj : Function.Injective f) (hfa : f a ≤ 0)
    (hbranch : (f x < f a ∧ f a ≤ f y ∧ f y ≤ 0) ∨
      (f a ≤ f x ∧ f x ≤ 0 ∧ f y < f a) ∨
      (f a ≤ f x ∧ f x ≤ 0 ∧ f y ∈ decIncompImage f a) ∨
      (f x ∈ decIncompImage f a ∧ f a ≤ f y ∧ f y ≤ 0)) :
    decTwoUninorm f a e₂ x y = a := by
  classical
  rw [decTwoUninorm_def]
  have h1 : ¬ (0 ≤ f x ∧ 0 ≤ f y) := by
    rintro ⟨hx0, hy0⟩
    rcases hbranch with ⟨hxa, _, _⟩ | ⟨_, _, hya⟩ | ⟨_, _, hyG⟩ | ⟨hxG, _, _⟩
    · exact hxa.not_ge (hfa.trans hx0)
    · exact hya.not_ge (hfa.trans hy0)
    · exact (neg_of_mem_decIncompImage hyG).not_ge hy0
    · exact (neg_of_mem_decIncompImage hxG).not_ge hx0
  have h2 : ¬ (f a ≤ f x ∧ f x ≤ 0 ∧ f a ≤ f y ∧ f y ≤ 0 ∧
      x ∉ incompSet a ∧ y ∉ incompSet a) := by
    rintro ⟨hax, _, hay, _, hxI, hyI⟩
    rcases hbranch with ⟨hxa, _, _⟩ | ⟨_, _, hya⟩ | ⟨_, _, hyG⟩ | ⟨hxG, _, _⟩
    · exact hxa.not_ge hax
    · exact hya.not_ge hay
    · exact hyI ((mem_decIncompImage_of_inj hf_inj).mp hyG).1
    · exact hxI ((mem_decIncompImage_of_inj hf_inj).mp hxG).1
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left hbranch]

/-- Evaluation of `decTwoUninorm` when `f x < f a` and `f a ≤ f y ≤ 0`. -/
lemma decTwoUninorm_of_lt_a_of_nonpos {f : L → EReal} {a e₂ x y : L}
    (hf_inj : Function.Injective f) (hfa : f a ≤ 0)
    (hx : f x < f a) (hay : f a ≤ f y) (hy0 : f y ≤ 0) :
    decTwoUninorm f a e₂ x y = a :=
  decTwoUninorm_of_branch_a hf_inj hfa (Or.inl ⟨hx, hay, hy0⟩)

/-- Evaluation of `decTwoUninorm` when `f a ≤ f x ≤ 0` and `f y < f a`. -/
lemma decTwoUninorm_of_nonpos_of_lt_a {f : L → EReal} {a e₂ x y : L}
    (hf_inj : Function.Injective f) (hfa : f a ≤ 0)
    (hax : f a ≤ f x) (hx0 : f x ≤ 0) (hy : f y < f a) :
    decTwoUninorm f a e₂ x y = a :=
  decTwoUninorm_of_branch_a hf_inj hfa (Or.inr (Or.inl ⟨hax, hx0, hy⟩))

/-- Evaluation of `decTwoUninorm` when `f a ≤ f x ≤ 0` and `y ∈ incompSet a` with
`f a < f y < 0`. -/
lemma decTwoUninorm_of_nonpos_of_mem_incompSet {f : L → EReal} {a e₂ x y : L}
    (hf_inj : Function.Injective f) (hfa : f a ≤ 0)
    (hax : f a ≤ f x) (hx0 : f x ≤ 0)
    (hyI : y ∈ incompSet a) (hay : f a < f y) (hy0 : f y < 0) :
    decTwoUninorm f a e₂ x y = a :=
  decTwoUninorm_of_branch_a hf_inj hfa
    (Or.inr (Or.inr (Or.inl ⟨hax, hx0, (mem_decIncompImage_of_inj hf_inj).mpr ⟨hyI, hay, hy0⟩⟩)))

/-- Evaluation of `decTwoUninorm` when `x ∈ incompSet a` with `f a < f x < 0` and
`f a ≤ f y ≤ 0`. -/
lemma decTwoUninorm_of_mem_incompSet_of_nonpos {f : L → EReal} {a e₂ x y : L}
    (hf_inj : Function.Injective f) (hfa : f a ≤ 0)
    (hxI : x ∈ incompSet a) (hax : f a < f x) (hx0 : f x < 0)
    (hay : f a ≤ f y) (hy0 : f y ≤ 0) :
    decTwoUninorm f a e₂ x y = a :=
  decTwoUninorm_of_branch_a hf_inj hfa
    (Or.inr (Or.inr (Or.inr ⟨(mem_decIncompImage_of_inj hf_inj).mpr ⟨hxI, hax, hx0⟩, hay, hy0⟩)))

/-- Evaluation of `decTwoUninorm` in the `min` branch below `f e₂`. -/
lemma decTwoUninorm_of_branch_min {f : L → EReal} {a e₂ x y : L}
    (hfa : f a ≤ 0) (he₂a : f e₂ ≤ f a)
    (hbranch : (f x < f e₂ ∧ f y < f e₂) ∨
      (f x < f e₂ ∧ f e₂ ≤ f y ∧ f y < f a) ∨
      (f e₂ ≤ f x ∧ f x < f a ∧ f y < f e₂)) :
    decTwoUninorm f a e₂ x y = decPseudoInv f (min (f x) (f y)) := by
  classical
  rw [decTwoUninorm_def]
  have hxy : f x < f a ∧ f y < f a := by
    rcases hbranch with ⟨hx, hy⟩ | ⟨hx, _, hy⟩ | ⟨_, hx, hy⟩
    · exact ⟨hx.trans_le he₂a, hy.trans_le he₂a⟩
    · exact ⟨hx.trans_le he₂a, hy⟩
    · exact ⟨hx, hy.trans_le he₂a⟩
  have h1 : ¬ (0 ≤ f x ∧ 0 ≤ f y) := fun ⟨hx, _⟩ ↦ hxy.1.not_ge (hfa.trans hx)
  have h2 : ¬ (f a ≤ f x ∧ f x ≤ 0 ∧ f a ≤ f y ∧ f y ≤ 0 ∧
      x ∉ incompSet a ∧ y ∉ incompSet a) := fun ⟨hax, _⟩ ↦ hxy.1.not_ge hax
  have h3 : ¬ ((f x < f a ∧ f a ≤ f y ∧ f y ≤ 0) ∨
      (f a ≤ f x ∧ f x ≤ 0 ∧ f y < f a) ∨
      (f a ≤ f x ∧ f x ≤ 0 ∧ f y ∈ decIncompImage f a) ∨
      (f x ∈ decIncompImage f a ∧ f a ≤ f y ∧ f y ≤ 0)) := by
    rintro (⟨_, hay, _⟩ | ⟨hax, _, _⟩ | ⟨hax, _, _⟩ | ⟨hxG, _, _⟩)
    · exact hxy.2.not_ge hay
    · exact hxy.1.not_ge hax
    · exact hxy.1.not_ge hax
    · exact hxy.1.not_ge (gt_of_mem_decIncompImage hxG).le
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left hbranch]

/-- Evaluation of `decTwoUninorm` in the fallback `max` branch. -/
lemma decTwoUninorm_of_branch_max {f : L → EReal} {a e₂ x y : L}
    (h1 : ¬ (0 ≤ f x ∧ 0 ≤ f y))
    (h2 : ¬ (f a ≤ f x ∧ f x ≤ 0 ∧ f a ≤ f y ∧ f y ≤ 0 ∧
      x ∉ incompSet a ∧ y ∉ incompSet a))
    (h3 : ¬ ((f x < f a ∧ f a ≤ f y ∧ f y ≤ 0) ∨
      (f a ≤ f x ∧ f x ≤ 0 ∧ f y < f a) ∨
      (f a ≤ f x ∧ f x ≤ 0 ∧ f y ∈ decIncompImage f a) ∨
      (f x ∈ decIncompImage f a ∧ f a ≤ f y ∧ f y ≤ 0)))
    (h4 : ¬ ((f x < f e₂ ∧ f y < f e₂) ∨
      (f x < f e₂ ∧ f e₂ ≤ f y ∧ f y < f a) ∨
      (f e₂ ≤ f x ∧ f x < f a ∧ f y < f e₂))) :
    decTwoUninorm f a e₂ x y = decPseudoInv f (max (f x) (f y)) := by
  classical
  rw [decTwoUninorm_def, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4]

/-- Evaluation when `0 < f x` and `f y < 0`. -/
lemma decTwoUninorm_of_pos_neg {f : L → EReal} {a e₂ x y : L}
    (hf_inj : Function.Injective f) (hfa : f a ≤ 0) (he₂a : f e₂ ≤ f a)
    (hx : 0 < f x) (hy : f y < 0) :
    decTwoUninorm f a e₂ x y = x := by
  have hfe₂ : f e₂ ≤ 0 := he₂a.trans hfa
  have h1 : ¬ (0 ≤ f x ∧ 0 ≤ f y) := fun ⟨_, hy0⟩ ↦ hy.not_ge hy0
  have h2 : ¬ (f a ≤ f x ∧ f x ≤ 0 ∧ f a ≤ f y ∧ f y ≤ 0 ∧
      x ∉ incompSet a ∧ y ∉ incompSet a) := fun ⟨_, hx0, _⟩ ↦ hx.not_ge hx0
  have h3 : ¬ ((f x < f a ∧ f a ≤ f y ∧ f y ≤ 0) ∨ (f a ≤ f x ∧ f x ≤ 0 ∧ f y < f a) ∨
      (f a ≤ f x ∧ f x ≤ 0 ∧ f y ∈ decIncompImage f a) ∨
      (f x ∈ decIncompImage f a ∧ f a ≤ f y ∧ f y ≤ 0)) := by
    rintro (⟨hxa, _⟩ | ⟨_, hx0, _⟩ | ⟨_, hx0, _⟩ | ⟨hxG, _⟩) <;>
      first | exact hx.not_ge (hxa.le.trans hfa) | exact hx.not_ge hx0 |
        exact hx.not_ge (neg_of_mem_decIncompImage hxG).le
  have h4 : ¬ ((f x < f e₂ ∧ f y < f e₂) ∨ (f x < f e₂ ∧ f e₂ ≤ f y ∧ f y < f a) ∨
      (f e₂ ≤ f x ∧ f x < f a ∧ f y < f e₂)) := by
    rintro (⟨hxe₂, _⟩ | ⟨hxe₂, _⟩ | ⟨_, hxa, _⟩) <;>
      first | exact hx.not_ge (hxe₂.le.trans hfe₂) | exact hx.not_ge (hxa.le.trans hfa)
  rw [decTwoUninorm_of_branch_max h1 h2 h3 h4, max_eq_left (hy.trans hx).le,
    decPseudoInv_apply hf_inj]

/-- Evaluation when `f x < 0` and `0 < f y`. -/
lemma decTwoUninorm_of_neg_pos {f : L → EReal} {a e₂ x y : L}
    (hf_inj : Function.Injective f) (hfa : f a ≤ 0) (he₂a : f e₂ ≤ f a)
    (hx : f x < 0) (hy : 0 < f y) :
    decTwoUninorm f a e₂ x y = y := by
  rw [decTwoUninorm_comm]; exact decTwoUninorm_of_pos_neg hf_inj hfa he₂a hy hx

/-- Evaluation when both `f x` and `f y` lie in `[f e₂, f a)`. -/
lemma decTwoUninorm_of_ge_e₂_lt_a {f : L → EReal} {a e₂ x y : L}
    (hfa : f a ≤ 0) (hx1 : f e₂ ≤ f x) (hx2 : f x < f a) (hy1 : f e₂ ≤ f y) (hy2 : f y < f a) :
    decTwoUninorm f a e₂ x y = decPseudoInv f (max (f x) (f y)) := by
  have h1 : ¬ (0 ≤ f x ∧ 0 ≤ f y) := fun ⟨hx0, _⟩ ↦ hx2.not_ge (hfa.trans hx0)
  have h2 : ¬ (f a ≤ f x ∧ f x ≤ 0 ∧ f a ≤ f y ∧ f y ≤ 0 ∧
      x ∉ incompSet a ∧ y ∉ incompSet a) := fun ⟨hax, _⟩ ↦ hx2.not_ge hax
  have h3 : ¬ ((f x < f a ∧ f a ≤ f y ∧ f y ≤ 0) ∨ (f a ≤ f x ∧ f x ≤ 0 ∧ f y < f a) ∨
      (f a ≤ f x ∧ f x ≤ 0 ∧ f y ∈ decIncompImage f a) ∨
      (f x ∈ decIncompImage f a ∧ f a ≤ f y ∧ f y ≤ 0)) := by
    rintro (⟨_, hay, _⟩ | ⟨hax, _, _⟩ | ⟨hax, _, _⟩ | ⟨hxG, _, _⟩) <;>
      first | exact hy2.not_ge hay | exact hx2.not_ge hax |
        exact hx2.not_ge (gt_of_mem_decIncompImage hxG).le
  have h4 : ¬ ((f x < f e₂ ∧ f y < f e₂) ∨ (f x < f e₂ ∧ f e₂ ≤ f y ∧ f y < f a) ∨
      (f e₂ ≤ f x ∧ f x < f a ∧ f y < f e₂)) := by
    rintro (⟨hxe₂, _⟩ | ⟨hxe₂, _⟩ | ⟨_, _, hye₂⟩) <;>
      first | exact hxe₂.not_ge hx1 | exact hye₂.not_ge hy1
  exact decTwoUninorm_of_branch_max h1 h2 h3 h4

end DecTwoUninormDef

/-! ### Duality theorem and proof of Theorem 3.2 -/

section Theorem3_2

variable {L : Type*} [Lattice L] [BoundedOrder L]

/-- Exact duality between `decTwoUninorm f a e₂` and `incTwoUninorm (fun z ↦ -f z) a e₂`. -/
lemma decTwoUninorm_eq_incTwoUninorm_neg {f : L → EReal} {e₁ a e₂ : L}
    (hf_inj : Function.Injective f) (hf_anti : Antitone f)
    (he₁a : e₁ ≤ a) (hfe₁ : f e₁ = 0)
    (hcond_i : ∀ x y, ((f a ≤ f x ∧ f x ≤ 0 ∧ f a ≤ f y ∧ f y ≤ 0) ∨ (0 ≤ f x ∧ 0 ≤ f y)) →
      max (f x + f y) (f a) ∈ Set.range f ∪ Set.Ioi (f ⊥))
    (x y : L) :
    decTwoUninorm f a e₂ x y = incTwoUninorm (fun z ↦ -f z) a e₂ x y := by
  classical
  have hfa : f a ≤ 0 := by rw [← hfe₁]; exact hf_anti he₁a
  rw [decTwoUninorm_def, incTwoUninorm_def]
  have h1_iff : (0 ≤ f x ∧ 0 ≤ f y) ↔ (-f x ≤ 0 ∧ -f y ≤ 0) := by
    rw [ereal_neg_nonpos_iff, ereal_neg_nonpos_iff]
  have h2_iff : (f a ≤ f x ∧ f x ≤ 0 ∧ f a ≤ f y ∧ f y ≤ 0 ∧
        x ∉ incompSet a ∧ y ∉ incompSet a) ↔
      (0 ≤ -f x ∧ -f x ≤ -f a ∧ 0 ≤ -f y ∧ -f y ≤ -f a ∧
        x ∉ incompSet a ∧ y ∉ incompSet a) := by
    rw [EReal.neg_nonneg, EReal.neg_nonneg, EReal.neg_le_neg_iff, EReal.neg_le_neg_iff]
    constructor <;> rintro ⟨h1, h2, h3, h4, h5, h6⟩ <;> exact ⟨h2, h1, h4, h3, h5, h6⟩
  have h3_iff : ((f x < f a ∧ f a ≤ f y ∧ f y ≤ 0) ∨ (f a ≤ f x ∧ f x ≤ 0 ∧ f y < f a) ∨
        (f a ≤ f x ∧ f x ≤ 0 ∧ f y ∈ decIncompImage f a) ∨
        (f x ∈ decIncompImage f a ∧ f a ≤ f y ∧ f y ≤ 0)) ↔
      ((-f a < -f x ∧ 0 ≤ -f y ∧ -f y ≤ -f a) ∨ (0 ≤ -f x ∧ -f x ≤ -f a ∧ -f a < -f y) ∨
        (0 ≤ -f x ∧ -f x ≤ -f a ∧ -f y ∈ incIncompImage (fun z ↦ -f z) a) ∨
        (-f x ∈ incIncompImage (fun z ↦ -f z) a ∧ 0 ≤ -f y ∧ -f y ≤ -f a)) := by
    rw [EReal.neg_lt_neg_iff, EReal.neg_lt_neg_iff, EReal.neg_nonneg, EReal.neg_nonneg,
      EReal.neg_le_neg_iff, EReal.neg_le_neg_iff,
      ← decIncompImage_eq_neg_incIncompImage (f := f) (a := a) (y := f y),
      ← decIncompImage_eq_neg_incIncompImage (f := f) (a := a) (y := f x)]
    constructor <;> rintro (h | h | h | h)
    · exact Or.inl ⟨h.1, h.2.2, h.2.1⟩
    · exact Or.inr (Or.inl ⟨h.2.1, h.1, h.2.2⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h.2.1, h.1, h.2.2⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h.1, h.2.2, h.2.1⟩))
    · exact Or.inl ⟨h.1, h.2.2, h.2.1⟩
    · exact Or.inr (Or.inl ⟨h.2.1, h.1, h.2.2⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h.2.1, h.1, h.2.2⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h.1, h.2.2, h.2.1⟩))
  have h4_iff : ((f x < f e₂ ∧ f y < f e₂) ∨ (f x < f e₂ ∧ f e₂ ≤ f y ∧ f y < f a) ∨
        (f e₂ ≤ f x ∧ f x < f a ∧ f y < f e₂)) ↔
      ((-f e₂ < -f x ∧ -f e₂ < -f y) ∨ (-f e₂ < -f x ∧ -f a < -f y ∧ -f y ≤ -f e₂) ∨
        (-f a < -f x ∧ -f x ≤ -f e₂ ∧ -f e₂ < -f y)) := by
    rw [EReal.neg_lt_neg_iff, EReal.neg_lt_neg_iff, EReal.neg_lt_neg_iff, EReal.neg_lt_neg_iff,
      EReal.neg_le_neg_iff, EReal.neg_le_neg_iff]
    constructor <;> rintro (h | h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨h.1, h.2.2, h.2.1⟩)
    · exact Or.inr (Or.inr ⟨h.2.1, h.1, h.2.2⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨h.1, h.2.2, h.2.1⟩)
    · exact Or.inr (Or.inr ⟨h.2.1, h.1, h.2.2⟩)
  by_cases h1 : 0 ≤ f x ∧ 0 ≤ f y
  · rw [ite_eq_left h1, ite_eq_left (h1_iff.mp h1), ereal_neg_add_of_nonneg h1.1 h1.2]
    have hmem := hcond_i x y (Or.inr h1)
    rw [max_eq_left (hfa.trans (add_nonneg h1.1 h1.2))] at hmem
    exact decPseudoInv_eq_incPseudoInv_neg hf_inj hf_anti (Or.inl hmem)
  · rw [ite_eq_right h1, ite_eq_right (mt h1_iff.mpr h1)]
    by_cases h2 : f a ≤ f x ∧ f x ≤ 0 ∧ f a ≤ f y ∧ f y ≤ 0 ∧
        x ∉ incompSet a ∧ y ∉ incompSet a
    · rw [ite_eq_left h2, ite_eq_left (h2_iff.mp h2),
        ereal_neg_add_of_nonpos h2.2.1 h2.2.2.2.1, ereal_min_neg_neg]
      have hmem := hcond_i x y (Or.inl ⟨h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1⟩)
      exact decPseudoInv_eq_incPseudoInv_neg hf_inj hf_anti (Or.inl hmem)
    · rw [ite_eq_right h2, ite_eq_right (mt h2_iff.mpr h2)]
      by_cases h3 : (f x < f a ∧ f a ≤ f y ∧ f y ≤ 0) ∨ (f a ≤ f x ∧ f x ≤ 0 ∧ f y < f a) ∨
          (f a ≤ f x ∧ f x ≤ 0 ∧ f y ∈ decIncompImage f a) ∨
          (f x ∈ decIncompImage f a ∧ f a ≤ f y ∧ f y ≤ 0)
      · rw [ite_eq_left h3, ite_eq_left (h3_iff.mp h3)]
      · rw [ite_eq_right h3, ite_eq_right (mt h3_iff.mpr h3)]
        by_cases h4 : (f x < f e₂ ∧ f y < f e₂) ∨ (f x < f e₂ ∧ f e₂ ≤ f y ∧ f y < f a) ∨
            (f e₂ ≤ f x ∧ f x < f a ∧ f y < f e₂)
        · rw [ite_eq_left h4, ite_eq_left (h4_iff.mp h4), ereal_max_neg_neg]
          have hmem : min (f x) (f y) ∈ Set.range f := by
            rcases le_total (f x) (f y) with hle | hle
            · rw [min_eq_left hle]; exact ⟨x, rfl⟩
            · rw [min_eq_right hle]; exact ⟨y, rfl⟩
          exact decPseudoInv_eq_incPseudoInv_neg hf_inj hf_anti (Or.inl (Or.inl hmem))
        · rw [ite_eq_right h4, ite_eq_right (mt h4_iff.mpr h4), ereal_min_neg_neg]
          have hmem : max (f x) (f y) ∈ Set.range f := by
            rcases le_total (f x) (f y) with hle | hle
            · rw [max_eq_right hle]; exact ⟨y, rfl⟩
            · rw [max_eq_left hle]; exact ⟨x, rfl⟩
          exact decPseudoInv_eq_incPseudoInv_neg hf_inj hf_anti (Or.inl (Or.inl hmem))

/-- Every decreasing additive generator `f` satisfying `IsDecTwoUninormGen f e₁ a e₂` induces a
2-uninorm `decTwoUninorm f a e₂` with parameters `e₁ ≤ a ≤ e₂`. -/
theorem decTwoUninorm_isTwoUninorm {f : L → EReal} {e₁ a e₂ : L}
    (hf : IsDecTwoUninormGen f e₁ a e₂) :
    IsTwoUninorm (decTwoUninorm f a e₂) e₁ a e₂ := by
  have hEq : decTwoUninorm f a e₂ = incTwoUninorm (fun z ↦ -f z) a e₂ :=
    funext fun x ↦ funext fun y ↦ decTwoUninorm_eq_incTwoUninorm_neg
      hf.injective hf.antitone hf.e₁_le_a hf.map_e₁ (fun _ _ hxy ↦ hf.cond_i hxy) x y
  rw [hEq]
  exact incTwoUninorm_isTwoUninorm hf.neg_isIncTwoUninormGen

/-- Every literal decreasing additive generator satisfying repaired (iii) (`y < e₁`), `e₁ < a`,
and `a < e₂ ∨ a = ⊤` induces a 2-uninorm `decTwoUninorm f a e₂` with parameters `e₁ ≤ a ≤ e₂`. -/
theorem decTwoUninorm_isTwoUninorm_of_repaired_iii {f : L → EReal} {e₁ a e₂ : L}
    (hf : IsLiteralDecTwoUninormGen f e₁ a e₂)
    (hiii : ∀ x y, f a ≤ f x → f x < 0 → 0 < f y → y < e₁ → AreComparable x y)
    (he₁ : e₁ < a) (he₂ : a < e₂ ∨ a = ⊤) :
    IsTwoUninorm (decTwoUninorm f a e₂) e₁ a e₂ :=
  decTwoUninorm_isTwoUninorm (IsDecTwoUninormGen.of_repaired_iii hf hiii he₁ he₂)

end Theorem3_2

/-! ### Counterexamples on bounded lattices -/

section Counterexamples

private lemma ereal_coe_le_zero_iff {r : ℝ} : ((r : ℝ) : EReal) ≤ 0 ↔ r ≤ 0 :=
  (EReal.coe_zero ▸ EReal.coe_le_coe_iff)

private lemma ereal_zero_lt_coe_iff {r : ℝ} : 0 < ((r : ℝ) : EReal) ↔ 0 < r :=
  (EReal.coe_zero ▸ EReal.coe_lt_coe_iff)

private lemma ereal_zero_le_coe_iff {r : ℝ} : 0 ≤ ((r : ℝ) : EReal) ↔ 0 ≤ r :=
  (EReal.coe_zero ▸ EReal.coe_le_coe_iff)

private lemma ereal_coe_lt_zero_iff {r : ℝ} : ((r : ℝ) : EReal) < 0 ↔ r < 0 :=
  (EReal.coe_zero ▸ EReal.coe_lt_coe_iff)

private lemma ereal_coe_max (r s : ℝ) : max (r : EReal) (s : EReal) = ((max r s : ℝ) : EReal) := by
  rcases le_total r s with h | h
  · rw [max_eq_right h, max_eq_right (EReal.coe_le_coe_iff.mpr h)]
  · rw [max_eq_left h, max_eq_left (EReal.coe_le_coe_iff.mpr h)]

private inductive Pentagon5 : Type
  | bot | x | e1 | z | top
  deriving DecidableEq, Repr

private def pentagon5LeBool : Pentagon5 → Pentagon5 → Bool
  | .bot, _ => true
  | _, .top => true
  | .x, .x => true
  | .x, .e1 => true
  | .e1, .e1 => true
  | .z, .z => true
  | _, _ => false

private def pentagon5Sup : Pentagon5 → Pentagon5 → Pentagon5
  | .bot, y => y
  | u, .bot => u
  | .top, _ => .top
  | _, .top => .top
  | .x, .x => .x
  | .x, .e1 => .e1
  | .e1, .x => .e1
  | .e1, .e1 => .e1
  | .z, .z => .z
  | _, _ => .top

private def pentagon5Inf : Pentagon5 → Pentagon5 → Pentagon5
  | .top, y => y
  | u, .top => u
  | .bot, _ => .bot
  | _, .bot => .bot
  | .x, .x => .x
  | .x, .e1 => .x
  | .e1, .x => .x
  | .e1, .e1 => .e1
  | .z, .z => .z
  | _, _ => .bot

private instance : LE Pentagon5 where
  le a b := pentagon5LeBool a b = true

private instance : DecidableRel (· ≤ · : Pentagon5 → Pentagon5 → Prop) :=
  fun a b ↦ inferInstanceAs (Decidable (pentagon5LeBool a b = true))

private instance : PartialOrder Pentagon5 where
  le_refl a := by cases a <;> rfl
  le_trans a b c := by cases a <;> cases b <;> cases c <;> decide
  le_antisymm a b := by cases a <;> cases b <;> decide

private instance : DecidableRel (· < · : Pentagon5 → Pentagon5 → Prop) :=
  decidableLTOfDecidableLE

private instance : Lattice Pentagon5 where
  sup := pentagon5Sup
  inf := pentagon5Inf
  le_sup_left a b := by cases a <;> cases b <;> decide
  le_sup_right a b := by cases a <;> cases b <;> decide
  sup_le a b c := by cases a <;> cases b <;> cases c <;> decide
  inf_le_left a b := by cases a <;> cases b <;> decide
  inf_le_right a b := by cases a <;> cases b <;> decide
  le_inf a b c := by cases a <;> cases b <;> cases c <;> decide

private instance : BoundedOrder Pentagon5 where
  top := .top
  bot := .bot
  le_top a := by cases a <;> decide
  bot_le a := by cases a <;> decide

/-- The literal decreasing-generator conditions fail on the 5-element pentagon lattice `N₅`
because literal condition (iii) uses `e₁ < y` instead of `y < e₁`, making it vacuous while
monotonicity of `decTwoUninorm` fails. -/
theorem exists_literalDecTwoUninormGen_not_isTwoUninorm :
    ∃ (L : Type) (_ : Lattice L) (_ : BoundedOrder L) (f : L → EReal) (e₁ a e₂ : L),
      IsLiteralDecTwoUninormGen f e₁ a e₂ ∧
      ¬ IsTwoUninorm (decTwoUninorm f a e₂) e₁ a e₂ := by
  let f : Pentagon5 → EReal
    | .bot => ((10 : ℝ) : EReal) | .x => ((6 : ℝ) : EReal) | .e1 => ((0 : ℝ) : EReal)
    | .z => ((-1 : ℝ) : EReal) | .top => ((-2 : ℝ) : EReal)
  have hinj : Function.Injective f := by
    rintro (_ | _ | _ | _ | _) (_ | _ | _ | _ | _) hEq <;>
      first | rfl | (dsimp only [f] at hEq; simp only [EReal.coe_eq_coe_iff] at hEq; linarith)
  have hanti : Antitone f := by
    rintro (_ | _ | _ | _ | _) (_ | _ | _ | _ | _) hle <;>
      first
      | exact absurd hle (by decide)
      | (dsimp only [f]; exact EReal.coe_le_coe_iff.mpr (by linarith))
  refine ⟨Pentagon5, inferInstance, inferInstance, f, .e1, .top, .top, ?_, ?_⟩
  · refine ⟨by decide, le_rfl, hinj, hanti, rfl, ?_, ?_,
      IsLiteralDecTwoUninormGen.cond_iii_vacuous hanti rfl, ⟨?_, ?_⟩, ?_⟩
    · rintro (_ | _ | _ | _ | _) (_ | _ | _ | _ | _) h <;>
        rcases h with ⟨_, hx0, _, hy0⟩ | ⟨hx0, hy0⟩ <;> dsimp only [f] at hx0 hy0 ⊢ <;>
        simp only [ereal_coe_le_zero_iff, ereal_zero_le_coe_iff] at hx0 hy0 <;> try linarith
      all_goals
        rw [← EReal.coe_add, ereal_coe_max]
        first
        | (left; refine ⟨.e1, ?_⟩; dsimp only [f]; rw [EReal.coe_eq_coe_iff];
            simp only [max_def]; split_ifs <;> linarith)
        | (left; refine ⟨.z, ?_⟩; dsimp only [f]; rw [EReal.coe_eq_coe_iff];
            simp only [max_def]; split_ifs <;> linarith)
        | (left; refine ⟨.top, ?_⟩; dsimp only [f]; rw [EReal.coe_eq_coe_iff];
            simp only [max_def]; split_ifs <;> linarith)
        | (left; refine ⟨.x, ?_⟩; dsimp only [f]; rw [EReal.coe_eq_coe_iff];
            simp only [max_def]; split_ifs <;> linarith)
        | (left; refine ⟨.bot, ?_⟩; dsimp only [f]; rw [EReal.coe_eq_coe_iff];
            simp only [max_def]; split_ifs <;> linarith)
        | (right; rw [Set.mem_Ioi, EReal.coe_lt_coe_iff]; simp only [max_def];
            split_ifs <;> linarith)
    · rintro (_ | _ | _ | _ | _) (_ | _ | _ | _ | _) h ⟨_, hz₁, hz₂⟩ <;>
        rcases h with ⟨_, hx0, _, hy0⟩ | ⟨hx0, hy0⟩ <;> dsimp only [f] at hx0 hy0 <;>
        simp only [ereal_coe_le_zero_iff, ereal_zero_le_coe_iff] at hx0 hy0 <;> try linarith
      all_goals
        first
        | exact False.elim (not_isSummand_zero _ _ hz₁)
        | exact False.elim (not_isSummand_zero _ _ hz₂)
        | exact Or.inl (by decide)
        | exact Or.inr (by decide)
    · rintro (_ | _ | _ | _ | _) (_ | _ | _ | _ | _) hyx hxa <;> dsimp only [f] at hyx hxa <;>
        simp only [EReal.coe_lt_coe_iff, EReal.coe_le_coe_iff] at hyx hxa <;> linarith
    · rintro (_ | _ | _ | _ | _) v hu _ _ <;> dsimp only [f] at hu
      · rw [EReal.coe_le_coe_iff] at hu; linarith
      · rw [EReal.coe_le_coe_iff] at hu; linarith
      · rw [EReal.coe_le_coe_iff] at hu; linarith
      · rw [EReal.coe_le_coe_iff] at hu; linarith
      · exact Or.inr le_top
    · intro _ _ _ _ _ _ _ _ _; exact Or.inl le_top
  · intro hU
    have hxe₁ : (Pentagon5.x : Pentagon5) ≤ .e1 := by decide
    have hmono := hU.mono_left hxe₁ .z
    have hfa0 : f .top ≤ 0 := ereal_coe_le_zero_iff.mpr (by linarith)
    have hfxpos : 0 < f .x := ereal_zero_lt_coe_iff.mpr (by linarith)
    have hfzneg : f .z < 0 := ereal_coe_lt_zero_iff.mpr (by linarith)
    have hL : decTwoUninorm f .top .top .x .z = .x :=
      decTwoUninorm_of_pos_neg hinj hfa0 le_rfl hfxpos hfzneg
    have hR : decTwoUninorm f .top .top .e1 .z = .z := by
      have hte₁ : f .top ≤ f .e1 := EReal.coe_le_coe_iff.mpr (by linarith)
      have hfe₁0 : f .e1 ≤ 0 := le_rfl
      have htz : f .top ≤ f .z := EReal.coe_le_coe_iff.mpr (by linarith)
      have he₁I : (Pentagon5.e1 : Pentagon5) ∉ incompSet .top := not_mem_incompSet_of_le le_top
      have hzI : (Pentagon5.z : Pentagon5) ∉ incompSet .top := not_mem_incompSet_of_le le_top
      rw [decTwoUninorm_of_nonpos_ge (f := f) (a := .top) (e₂ := .top) (x := .e1) (y := .z)
          hfa0 hte₁ hfe₁0 htz hfzneg.le he₁I hzI,
        show f .e1 + f .z = f .z by dsimp [f]; rw [zero_add], max_eq_left htz]
      exact decPseudoInv_apply hinj .z
    rw [hL, hR] at hmono
    exact absurd hmono (by decide)

private lemma diamond_inj_and_anti_of_chain {f : Bool × Bool → EReal}
    (h1 : f (false, true) < f (false, false)) (h2 : f (true, false) < f (false, true))
    (h3 : f (true, true) < f (true, false)) : Function.Injective f ∧ Antitone f := by
  refine ⟨?_, ?_⟩
  · rintro ⟨_ | _, _ | _⟩ ⟨_ | _, _ | _⟩ hEq <;> first
      | rfl | exact absurd hEq h1.ne | exact absurd hEq (h2.trans h1).ne
      | exact absurd hEq (h3.trans (h2.trans h1)).ne | exact absurd hEq h2.ne
      | exact absurd hEq (h3.trans h2).ne | exact absurd hEq h3.ne | exact absurd hEq h1.ne'
      | exact absurd hEq (h2.trans h1).ne' | exact absurd hEq (h3.trans (h2.trans h1)).ne'
      | exact absurd hEq h2.ne' | exact absurd hEq (h3.trans h2).ne' | exact absurd hEq h3.ne'
  · rintro ⟨_ | _, _ | _⟩ ⟨_ | _, _ | _⟩ hle <;> simp_all only [Prod.le_def, Bool.le_iff_imp] <;>
      first | exact le_rfl | exact h1.le | exact (h2.trans h1).le |
        exact (h3.trans (h2.trans h1)).le | exact (h3.trans h2).le | exact h3.le

/-- Even with repaired condition (iii) (`y < e₁`), the literal decreasing-generator conditions
fail when `e₁ = a` (even when `a < e₂ ∨ a = ⊤`), because the second clause of literal condition
(iv) becomes vacuous when `f a = 0`. -/
theorem exists_repairedIII_decGen_not_isTwoUninorm_of_e₁_eq_a :
    ∃ (L : Type) (_ : Lattice L) (_ : BoundedOrder L) (f : L → EReal) (e₁ a e₂ : L),
      e₁ = a ∧ (a < e₂ ∨ a = ⊤) ∧
      IsLiteralDecTwoUninormGen f e₁ a e₂ ∧
      (∀ x y, f a ≤ f x → f x < 0 → 0 < f y → y < e₁ → AreComparable x y) ∧
      ¬ IsTwoUninorm (decTwoUninorm f a e₂) e₁ a e₂ := by
  let f : Bool × Bool → EReal
    | (false, false) => ((2 : ℝ) : EReal) | (false, true) => ((1 : ℝ) : EReal)
    | (true, false) => ((0 : ℝ) : EReal) | (true, true) => ((-1 : ℝ) : EReal)
  obtain ⟨hinj, hanti⟩ := diamond_inj_and_anti_of_chain (f := f)
    (EReal.coe_lt_coe_iff.mpr (by linarith))
    (EReal.coe_lt_coe_iff.mpr (by linarith))
    (EReal.coe_lt_coe_iff.mpr (by linarith))
  have hxy_nonneg : ∀ {x y}, ((f (true, false) ≤ f x ∧ f x ≤ 0 ∧ f (true, false) ≤ f y ∧
      f y ≤ 0) ∨ (0 ≤ f x ∧ 0 ≤ f y)) → 0 ≤ f x ∧ 0 ≤ f y := by
    rintro x y (⟨hx, _, hy, _⟩ | hpos)
    · exact ⟨hx, hy⟩
    · exact hpos
  refine ⟨Bool × Bool, inferInstance, inferInstance, f, (true, false), (true, false),
    (true, true), rfl, Or.inl (lt_iff_le_not_ge.mpr ⟨by decide, by decide⟩), ?_, ?_, ?_⟩
  · refine ⟨le_rfl, by decide, hinj, hanti, rfl, ?_, ?_,
      IsLiteralDecTwoUninormGen.cond_iii_vacuous hanti rfl, ⟨?_, ?_⟩, ?_⟩
    · intro x y h; have hxy := hxy_nonneg h
      have hfa0 : f (true, false) = 0 := rfl
      rw [hfa0, max_eq_left (add_nonneg hxy.1 hxy.2)]
      rcases x with ⟨_ | _, _ | _⟩ <;> rcases y with ⟨_ | _, _ | _⟩ <;> dsimp only [f] at hxy ⊢
      all_goals
        first
        | exact False.elim (by simp only [ereal_zero_le_coe_iff] at hxy; linarith)
        | (right; rw [← EReal.coe_add]; exact EReal.coe_lt_coe_iff.mpr (by linarith))
        | (left; refine ⟨(false, false), ?_⟩; dsimp only [f]; rw [← EReal.coe_add];
            congr 1; linarith)
        | (left; refine ⟨(false, true), ?_⟩; dsimp only [f]; rw [← EReal.coe_add];
            congr 1; linarith)
        | (left; refine ⟨(true, false), ?_⟩; dsimp only [f]; rw [← EReal.coe_add];
            congr 1; linarith)
    · rintro x y h ⟨z, hz₁, hz₂⟩; have hxy := hxy_nonneg h
      have hnx : x ≠ (true, false) := fun hEq ↦ not_isSummand_zero _ _ (hEq ▸ hz₁)
      have hny : y ≠ (true, false) := fun hEq ↦ not_isSummand_zero _ _ (hEq ▸ hz₂)
      rcases x with ⟨_ | _, _ | _⟩ <;> rcases y with ⟨_ | _, _ | _⟩
      all_goals
        first
        | exact absurd (rfl : _ = (true, false)) hnx
        | exact absurd (rfl : _ = (true, false)) hny
        | (dsimp only [f] at hxy; simp only [ereal_zero_le_coe_iff] at hxy; exfalso; linarith)
        | exact AreComparable.refl _
        | exact Or.inl (by decide)
        | exact Or.inr (by decide)
    · rintro ⟨_ | _, _ | _⟩ ⟨_ | _, _ | _⟩ hyx hx <;> dsimp only [f] at hyx hx <;>
        simp only [EReal.coe_lt_coe_iff, EReal.coe_le_coe_iff] at hyx hx <;>
        first | exact Or.inl (by decide) | linarith
    · intro x y _ hfa _; exact False.elim (lt_irrefl (0 : EReal) hfa)
    · rintro ⟨_ | _, _ | _⟩ y hax hx0 _ _ _ _ _ <;> dsimp only [f] at hax hx0 <;>
        simp only [EReal.coe_lt_coe_iff, ereal_coe_lt_zero_iff] at hax hx0 <;> linarith
  · rintro ⟨_ | _, _ | _⟩ y hax hx0 _ _ <;> dsimp only [f] at hax hx0 <;>
      simp only [EReal.coe_le_coe_iff, ereal_coe_lt_zero_iff] at hax hx0 <;> linarith
  · intro hU
    have hle : (false, true) ≤ (true, true) := by decide
    have hmono := hU.mono_left hle (true, false)
    have hL : decTwoUninorm f (true, false) (true, true) (false, true) (true, false) =
        (false, true) := by
      rw [decTwoUninorm_of_nonneg (f := f) (x := (false, true)) (y := (true, false))
          (ereal_zero_le_coe_iff.mpr (by linarith)) le_rfl,
        show f (false, true) + f (true, false) = f (false, true) by dsimp [f]; rw [add_zero]]
      exact decPseudoInv_apply hinj (false, true)
    have hR : decTwoUninorm f (true, false) (true, true) (true, true) (true, false) =
        (true, false) := decTwoUninorm_of_lt_a_of_nonpos (e₂ := (true, true)) hinj
      (le_rfl : f (true, false) ≤ 0) (EReal.coe_lt_coe_iff.mpr (by linarith)) le_rfl le_rfl
    rw [hL, hR] at hmono; exact absurd hmono (by decide)

/-- The literal decreasing-generator conditions fail when `a = e₂` and `a ≠ ⊤` (even when
`e₁ < a`), because pairs `(e₂, x)` with `x > a` fall in the constant-`a` branch of
`decTwoUninorm`. -/
theorem exists_literalDecTwoUninormGen_not_isTwoUninorm_of_a_eq_e₂ :
    ∃ (L : Type) (_ : Lattice L) (_ : BoundedOrder L) (f : L → EReal) (e₁ a e₂ : L),
      e₁ < a ∧ a = e₂ ∧ a ≠ ⊤ ∧
      IsLiteralDecTwoUninormGen f e₁ a e₂ ∧
      ¬ IsTwoUninorm (decTwoUninorm f a e₂) e₁ a e₂ := by
  let f : Bool × Bool → EReal
    | (false, false) => ((0 : ℝ) : EReal) | (false, true) => ((-2 : ℝ) : EReal)
    | (true, false) => ((-3 : ℝ) : EReal) | (true, true) => ((-4 : ℝ) : EReal)
  obtain ⟨hinj, hanti⟩ := diamond_inj_and_anti_of_chain (f := f)
    (EReal.coe_lt_coe_iff.mpr (by linarith))
    (EReal.coe_lt_coe_iff.mpr (by linarith))
    (EReal.coe_lt_coe_iff.mpr (by linarith))
  refine ⟨Bool × Bool, inferInstance, inferInstance, f, (false, false), (true, false),
    (true, false), lt_iff_le_not_ge.mpr ⟨by decide, by decide⟩, rfl, by decide, ?_, ?_⟩
  · refine ⟨by decide, le_rfl, hinj, hanti, rfl, ?_, ?_,
      IsLiteralDecTwoUninormGen.cond_iii_vacuous hanti rfl, ⟨?_, ?_⟩, ?_⟩
    · rintro x y h
      have hxy : ((-3 : ℝ) : EReal) ≤ f x ∧ ((-3 : ℝ) : EReal) ≤ f y := by
        rcases h with ⟨hx, _, hy, _⟩ | ⟨hx, hy⟩
        · exact ⟨hx, hy⟩
        · exact ⟨(EReal.coe_le_coe_iff.mpr (by linarith)).trans hx,
            (EReal.coe_le_coe_iff.mpr (by linarith)).trans hy⟩
      rcases x with ⟨_ | _, _ | _⟩ <;> rcases y with ⟨_ | _, _ | _⟩ <;> dsimp only [f] at hxy ⊢ <;>
        simp only [EReal.coe_le_coe_iff] at hxy <;> try linarith
      all_goals
        rw [← EReal.coe_add, ereal_coe_max]
        first
        | (left; refine ⟨(false, false), ?_⟩; dsimp only [f]; rw [EReal.coe_eq_coe_iff];
            simp only [max_def]; split_ifs <;> linarith)
        | (left; refine ⟨(false, true), ?_⟩; dsimp only [f]; rw [EReal.coe_eq_coe_iff];
            simp only [max_def]; split_ifs <;> linarith)
        | (left; refine ⟨(true, false), ?_⟩; dsimp only [f]; rw [EReal.coe_eq_coe_iff];
            simp only [max_def]; split_ifs <;> linarith)
    · intro x y h ⟨z, hz₁, hz₂⟩
      have hsummand_eq : ∀ u : Bool × Bool, ((-3 : ℝ) : EReal) ≤ f u →
          IsSummand (Set.range f) (f u) (f z) → f z = f u := by
        intro u hu hsu; rcases hsu with ⟨_, _, _, hz0, b, ⟨w, rfl⟩, hadd, _⟩
        have hw : w = (false, false) := by
          by_contra hwne
          have h2w : f w ≤ ((-2 : ℝ) : EReal) := by
            rcases w with ⟨_ | _, _ | _⟩ <;>
              first | exact absurd (rfl : _ = (false, false)) hwne |
                exact EReal.coe_le_coe_iff.mpr (by linarith)
          have h2z : f z ≤ ((-2 : ℝ) : EReal) := by
            rcases z with ⟨_ | _, _ | _⟩
            · exact absurd rfl hz0
            all_goals exact EReal.coe_le_coe_iff.mpr (by linarith)
          have h4 : f z + f w ≤ ((-4 : ℝ) : EReal) :=
            (show ((-4 : ℝ) : EReal) = ((-2 : ℝ) : EReal) + ((-2 : ℝ) : EReal) by
              rw [← EReal.coe_add]; congr 1; linarith) ▸ add_le_add h2z h2w
          exact ((EReal.coe_lt_coe_iff.mpr (by linarith)).trans_le hu).not_ge (hadd ▸ h4)
        rw [hw] at hadd; dsimp only [f] at hadd; rw [EReal.coe_zero, add_zero] at hadd
        exact hadd.symm
      have hxu : ((-3 : ℝ) : EReal) ≤ f x := by rcases h with ⟨hx, _⟩ | ⟨hx, _⟩ <;>
        first | exact hx | exact (EReal.coe_le_coe_iff.mpr (by linarith)).trans hx
      have hyu : ((-3 : ℝ) : EReal) ≤ f y := by rcases h with ⟨_, _, hy, _⟩ | ⟨_, hy⟩ <;>
        first | exact hy | exact (EReal.coe_le_coe_iff.mpr (by linarith)).trans hy
      exact (hinj ((hsummand_eq x hxu hz₁).symm.trans (hsummand_eq y hyu hz₂))) ▸
        AreComparable.refl x
    · rintro ⟨_ | _, _ | _⟩ ⟨_ | _, _ | _⟩ hyx hx <;> dsimp only [f] at hyx hx <;>
        simp only [EReal.coe_lt_coe_iff, EReal.coe_le_coe_iff] at hyx hx <;>
        first | exact Or.inl (by decide) | linarith
    · rintro _ ⟨_ | _, _ | _⟩ _ _ hy <;> dsimp only [f] at hy <;>
        rw [ereal_zero_lt_coe_iff] at hy <;> linarith
    · rintro ⟨_ | _, _ | _⟩ ⟨_ | _, _ | _⟩ hax hx0 hay hy0 _ hle _ <;>
        dsimp only [f] at hax hx0 hay hy0 hle <;>
        simp only [EReal.coe_lt_coe_iff, ereal_coe_lt_zero_iff] at hax hx0 hay hy0 <;> try linarith
      rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hle; linarith
  · intro hU
    have hge : (true, false) ≤ (true, true) := by decide
    have hneut := hU.neutral_left_of_ge hge
    have hval : decTwoUninorm f (true, false) (true, false) (true, false) (true, true) =
        (true, false) := decTwoUninorm_of_nonpos_of_lt_a hinj
      (ereal_coe_le_zero_iff.mpr (by linarith)) le_rfl
      (ereal_coe_le_zero_iff.mpr (by linarith)) (EReal.coe_lt_coe_iff.mpr (by linarith))
    rw [hval] at hneut; exact absurd hneut (by decide)

end Counterexamples

end Papers.arxiv_2211_17105
